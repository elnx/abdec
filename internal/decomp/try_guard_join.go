package decomp

import "slices"

import "strings"

// guardArmJoin recognizes a conditional guard whose fallthrough arm is a
// closed structured region that rejoins the branch target. This generalizes
// tryGuardJoin to guards whose arm holds multiple statements and nested tries
// (for example an optional load wrapped in try/catch followed by another
// guarded try), which the suspend/throw blocks keep from having a usable
// immediate postdominator.
//
// The proof is deliberately conservative: every reachable block in [f,t) must
// be owned by the arm, no normal edge may enter from outside (except the guard
// at i), no normal edge may leave except to t (terminal blocks have no
// successors), every contained try and its handlers must lie inside the arm
// and be structured, and the arm must actually reach t. Anything else fails
// closed with -1 so the existing diagnostic fallback stays in charge.
func (d *dctx) guardArmJoin(i, t, f, hi int) int {
	if d == nil || d.cfg == nil {
		return -1
	}
	if f != i+1 || t <= f || t >= len(d.cfg.blocks) {
		return -1
	}
	if !d.cfg.reachable[t] || d.emitted[t] {
		return -1
	}
	// Guards inside compiler-generated catch/close handlers belong to the
	// iterator-close protocol; structuring them changes the handler shape
	// that for-of recovery recognizes. Leave handler code to the existing
	// try/for-of cleanup.
	for _, h := range d.cfg.handlers {
		end := d.cfg.handlerBodyEnd(h)
		if i >= h.start && i < end {
			return -1
		}
	}
	if t > hi {
		// A nested try start may have split the enclosing try body range just
		// before the guard arm. The arm may still claim its full span only
		// when the enclosing range owns t as well.
		if len(d.ranges) < 2 {
			return -1
		}
		outer := d.ranges[len(d.ranges)-2]
		if t <= outer.lo || t > outer.hi {
			return -1
		}
	}
	sawTry := false
	var enclosing []*tryRegion
	for ti := range d.cfg.tries {
		reg := &d.cfg.tries[ti]
		if reg.blockStart >= f && reg.blockStart < t {
			sawTry = true
			if reg.blockEnd <= reg.blockStart || reg.blockEnd > t || len(reg.catches) == 0 {
				return -1
			}
			if !d.structuredTry(reg, t) {
				return -1
			}
			for _, h := range reg.catches {
				if d.handlerSharedWithNormal(h, reg) {
					return -1
				}
				end := d.cfg.handlerBodyEnd(h)
				if h.start < reg.blockEnd || h.start >= t || end <= h.start || end > t {
					return -1
				}
				if !d.guardArmHandlerClosed(h.start, end, f, t) {
					return -1
				}
			}
			continue
		}
		if reg.blockStart < f && reg.blockEnd > f {
			if reg.blockEnd < t {
				// The guard sits inside the protected body of an enclosing try
				// and jumps to that try's normal continuation. Falling out of
				// the try body reaches the same continuation, so the guard can
				// be structured as an if whose arm stays in the protected body
				// while the handler spans are excluded from the arm.
				if !d.guardArmTryContinuation(reg, i, f, t) {
					return -1
				}
				sawTry = true
				enclosing = append(enclosing, reg)
				continue
			}
			// An enclosing try must cover the whole arm. If it places a
			// handler in the arm, the guard boundary cuts a try range.
			for _, h := range reg.catches {
				if h.start >= f && h.start < t {
					return -1
				}
			}
			continue
		}
		for _, h := range reg.catches {
			if h.start >= f && h.start < t {
				return -1
			}
		}
	}
	if !sawTry {
		return -1
	}
	handlerBlocks := d.guardArmHandlerBlocks(f, t)
	for _, reg := range enclosing {
		for _, h := range reg.catches {
			end := d.cfg.handlerBodyEnd(h)
			for b := h.start; b < end; b++ {
				if b >= f && b < t {
					handlerBlocks[b] = true
				}
			}
		}
	}
	seen := map[int]bool{f: true}
	stack := []int{f}
	reachesT := false
	for len(stack) > 0 {
		x := stack[len(stack)-1]
		stack = stack[:len(stack)-1]
		for _, s := range d.cfg.blocks[x].succ {
			if s == t {
				reachesT = true
				continue
			}
			if s < f || s >= t {
				return -1
			}
			if !d.cfg.reachable[s] {
				continue
			}
			if d.emitted[s] {
				return -1
			}
			if !handlerBlocks[s] && !seen[s] {
				seen[s] = true
				stack = append(stack, s)
			}
		}
	}
	if !reachesT {
		return -1
	}
	for b := f; b < t; b++ {
		if !d.cfg.reachable[b] {
			continue
		}
		if d.emitted[b] {
			return -1
		}
		if !seen[b] && !handlerBlocks[b] {
			return -1
		}
		if l := d.cfg.loops[b]; l != nil && l.header == b && l.end > t {
			return -1
		}
	}
	return t
}

// tryContinuationGuardRegion returns the enclosing try region whose protected
// body contains the guard at i and whose normal continuation is t, when the
// guard arm [f,t) can skip the handler spans and rejoin after the try.
func (d *dctx) tryContinuationGuardRegion(i, f, t int) *tryRegion {
	if d == nil || d.cfg == nil {
		return nil
	}
	for ti := range d.cfg.tries {
		reg := &d.cfg.tries[ti]
		if d.guardArmTryContinuation(reg, i, f, t) {
			return reg
		}
	}
	return nil
}

// guardArmTryContinuation reports whether reg is an enclosing try whose
// protected body contains the guard at i, ends before the guard target t, and
// places every handler and completion block before t in a closed region that
// either stays inside itself or continues at t. The guard arm [f,t) may then
// skip those handler blocks and rejoin the post-try continuation.
func (d *dctx) guardArmTryContinuation(reg *tryRegion, i, f, t int) bool {
	n := len(d.cfg.blocks)
	if d == nil || d.cfg == nil || reg == nil || t <= f || t > n {
		return false
	}
	if i < reg.blockStart || i >= reg.blockEnd || reg.blockEnd <= f || reg.blockEnd >= t {
		return false
	}
	if len(reg.catches) == 0 {
		return false
	}
	insideHandler := map[int]bool{}
	for _, h := range reg.catches {
		end := d.cfg.handlerBodyEnd(h)
		if h.start < reg.blockEnd || h.start >= t || end <= h.start || end > t {
			return false
		}
		for b := h.start; b < end; b++ {
			if b < 0 || b >= n || !d.cfg.reachable[b] || d.emitted[b] || insideHandler[b] {
				return false
			}
			insideHandler[b] = true
			for _, p := range d.cfg.blocks[b].pred {
				if p >= h.start && p < end {
					continue
				}
				if p >= 0 && p < len(d.cfg.reachable) && d.cfg.reachable[p] {
					return false
				}
			}
			for _, s := range d.cfg.blocks[b].succ {
				if s >= h.start && s < end {
					continue
				}
				if s == t {
					continue
				}
				return false
			}
		}
	}
	// Every block between the protected body and the continuation must be a
	// handler block or a straight completion block that can only reach t.
	for b := reg.blockEnd; b < t; b++ {
		if insideHandler[b] {
			continue
		}
		if b < 0 || b >= n || !d.cfg.reachable[b] {
			continue
		}
		if d.emitted[b] {
			return false
		}
		if _, ok := d.cfg.tryAt[b]; ok {
			return false
		}
		if _, ok := d.cfg.handlerAt[b]; ok {
			return false
		}
		if d.cfg.blockEndsConditional(b) {
			return false
		}
		for _, s := range d.cfg.blocks[b].succ {
			if s != b+1 && s != t {
				return false
			}
		}
	}
	// The continuation must be reachable from the try: either the body tail
	// or one of the handlers continues there.
	reaches := false
	for b := reg.blockStart; b < t && !reaches; b++ {
		if !d.cfg.reachable[b] || (b >= reg.blockEnd && !insideHandler[b]) {
			continue
		}
		if slices.Contains(d.cfg.blocks[b].succ, t) {
			reaches = true
		}
	}
	return reaches
}

// guardArmHandlerClosed verifies that a catch handler body lies inside the
// guard arm and cannot escape except to the arm itself or its join target.
func (d *dctx) guardArmHandlerClosed(lo, hi, f, t int) bool {
	for b := lo; b < hi; b++ {
		if !d.cfg.reachable[b] {
			continue
		}
		if d.emitted[b] {
			return false
		}
		for _, p := range d.cfg.blocks[b].pred {
			if p < f || p >= t {
				if p >= 0 && p < len(d.cfg.reachable) && d.cfg.reachable[p] {
					return false
				}
			}
		}
		for _, s := range d.cfg.blocks[b].succ {
			if s == t || (s >= f && s < t) {
				continue
			}
			return false
		}
	}
	return true
}

// guardArmHandlerBlocks marks the reachable blocks owned by handlers of tries
// contained in the guard arm, so the reachability check can distinguish them
// from stray arm blocks with no normal entry.
func (d *dctx) guardArmHandlerBlocks(f, t int) map[int]bool {
	out := map[int]bool{}
	for ti := range d.cfg.tries {
		reg := &d.cfg.tries[ti]
		if reg.blockStart < f || reg.blockStart >= t {
			continue
		}
		for _, h := range reg.catches {
			end := d.cfg.handlerBodyEnd(h)
			for b := h.start; b < end && b < t; b++ {
				if b >= f {
					out[b] = true
				}
			}
		}
	}
	return out
}

// guardArmCondUnsafe reports condition shapes that belong to compiler
// iterator-close protocol rather than a user guard around a try. The close
// flag is a boolean compiler temporary tested with one or two negations, and
// the optional .return existence test mentions .return directly.
func guardArmCondUnsafe(cond Expr) bool {
	if cond == nil || isIteratorCloseGuard(cond) {
		return true
	}
	e := cond
	for {
		u, ok := e.(*Un)
		if !ok || (u.Op != "!" && u.Op != "!!") {
			break
		}
		e = u.X
	}
	switch x := e.(type) {
	case *Const:
		return true
	case *Var:
		if forLooksLikeTemp(x.Name) || strings.HasPrefix(x.Name, "$") {
			return true
		}
	}
	return false
}
