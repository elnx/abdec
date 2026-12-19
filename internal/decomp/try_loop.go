package decomp

import "slices"

// recoverExceptionLoops augments cfg.loops with natural loops whose latch is
// only dominated when exception-table edges are part of the flow graph. A try
// inside a loop whose catch/finally path continues the loop (or whose
// protected body contains the loop's only return/throw exits) otherwise looks
// irreducible: handler entry blocks are reachability roots with no normal
// predecessor, so the loop header does not appear to dominate its own latch.
//
// Recovery is deliberately conservative. The candidate must be a natural loop
// under the augmented graph, its header must be a conditional guard whose
// loop exit is the block immediately after the loop span, every reachable block
// in the span must be dominated by the header, and the whole construct must
// occupy one contiguous block range. Ambiguous or irreducible shapes stay
// unrecognized so the explicit fallback keeps the original flow visible.
func (c *cfg) recoverExceptionLoops() {
	if c == nil || len(c.blocks) == 0 || len(c.tries) == 0 || len(c.exceptions) == 0 {
		return
	}
	n := len(c.blocks)
	augPred := c.exceptionPredecessors()
	dom := augmentedDominators(c, augPred)
	cands := map[int]*loop{}
	for latch := range n {
		if !c.reachable[latch] {
			continue
		}
		for _, header := range c.blocks[latch].succ {
			if header < 0 || header >= latch || header >= n || !c.reachable[header] {
				continue
			}
			// A loop already found by the normal CFG analysis keeps its
			// established metadata.
			if c.loops[header] != nil {
				continue
			}
			if !dom[latch].has(header) {
				continue
			}
			body := c.naturalLoopBody(header, latch, augPred)
			cand := cands[header]
			if cand == nil {
				cand = &loop{header: header, latch: latch, body: body}
				cands[header] = cand
				continue
			}
			cand.body.or(body)
			if latch > cand.latch {
				cand.latch = latch
			}
		}
	}
	for header := range n {
		cand := cands[header]
		if cand == nil {
			continue
		}
		if l := c.validateExceptionLoop(cand, dom); l != nil {
			c.loops[header] = l
		}
	}
	// Existing loops whose body contains try-protected blocks also need their
	// exception handlers counted as loop-local. Normal natural-loop discovery
	// cannot traverse out of an exception-only handler, so handler jumps were
	// misclassified as loop breaks once handler code is emitted with loop
	// context.
	for _, l := range c.loops {
		c.expandLoopBodyOverHandlers(l, dom)
	}
}

// expandLoopBodyOverHandlers adds reachable blocks in [header,end) dominated by
// the loop header to the loop body. Handler blocks are reached only through
// exception edges, which normal dominance analysis ignores, so the augmented
// dominator sets are required to prove they are loop-local.
func (c *cfg) expandLoopBodyOverHandlers(l *loop, dom []bitset) {
	if l == nil || l.header < 0 || l.end <= l.header || l.end > len(c.blocks) || len(dom) != len(c.blocks) {
		return
	}
	for b := l.header; b < l.end; b++ {
		if c.reachable[b] && dom[b].has(l.header) {
			l.body.set(b)
		}
	}
}

// exceptionPredecessors augments the normal predecessor lists with the
// exception-table edges from protected blocks to handler entry blocks. Only
// reachable endpoints participate in loop dominance.
func (c *cfg) exceptionPredecessors() [][]int {
	n := len(c.blocks)
	preds := make([][]int, n)
	for i := range n {
		if !c.reachable[i] {
			continue
		}
		for _, p := range c.blocks[i].pred {
			if p >= 0 && p < n && c.reachable[p] {
				preds[i] = append(preds[i], p)
			}
		}
	}
	for _, e := range c.exceptions {
		if e.from < 0 || e.from >= n || e.to < 0 || e.to >= n {
			continue
		}
		if !c.reachable[e.from] || !c.reachable[e.to] {
			continue
		}
		preds[e.to] = append(preds[e.to], e.from)
	}
	for i := range preds {
		if len(preds[i]) < 2 {
			continue
		}
		slices.Sort(preds[i])
		preds[i] = dedupeSortedInts(preds[i])
	}
	return preds
}

// augmentedDominators computes dominance over the normal CFG plus exception
// edges. Adding edges can only shrink the dominator sets, so a loop proven
// natural here remains valid when any protected instruction throws.
func augmentedDominators(c *cfg, augPred [][]int) []bitset {
	n := len(c.blocks)
	all := newBitset(n)
	for i := range n {
		if c.reachable[i] {
			all.set(i)
		}
	}
	dom := make([]bitset, n)
	for i := range n {
		dom[i] = all.clone()
	}
	if n > 0 {
		dom[0] = newBitset(n)
		dom[0].set(0)
	}
	for changed := true; changed; {
		changed = false
		for i := range n {
			if i == 0 || !c.reachable[i] {
				continue
			}
			var next bitset
			for _, p := range augPred[i] {
				if p < 0 || p >= n || !c.reachable[p] {
					continue
				}
				if next == nil {
					next = dom[p].clone()
				} else {
					next.and(dom[p])
				}
			}
			if next == nil {
				next = newBitset(n)
			}
			next.set(i)
			if !equalBits(next, dom[i]) {
				dom[i] = next
				changed = true
			}
		}
	}
	return dom
}

// naturalLoopBody collects the blocks that can reach latch without passing
// through header, following exception edges as well as normal predecessors.
func (c *cfg) naturalLoopBody(header, latch int, augPred [][]int) bitset {
	n := len(c.blocks)
	body := newBitset(n)
	body.set(header)
	body.set(latch)
	stack := []int{latch}
	for len(stack) > 0 {
		x := stack[len(stack)-1]
		stack = stack[:len(stack)-1]
		for _, p := range augPred[x] {
			if p == header || body.has(p) {
				continue
			}
			body.set(p)
			stack = append(stack, p)
		}
	}
	return body
}

// extendExceptionLoopEnd extends a recovered loop from its normal back-edge body
// end to its canonical exit target when the blocks in between are only the
// exception handlers (and their straight control flow) of tries protected by
// blocks inside the loop. The augmented dominator set proves the header is the
// only normal or exception entry to that handler tail, and every normal
// predecessor and successor stays inside the extended span or reaches the
// loop exit directly.
func (c *cfg) extendExceptionLoopEnd(header, end, exit int, dom []bitset) (int, bool) {
	n := len(c.blocks)
	if header < 0 || end < header || exit <= end || exit > n || len(dom) != n {
		return 0, false
	}
	seen := map[int]bool{}
	var stack []int
	for _, h := range c.handlers {
		if h.start < end || h.start >= exit || !c.reachable[h.start] {
			continue
		}
		if !seen[h.start] {
			seen[h.start] = true
			stack = append(stack, h.start)
		}
	}
	if len(stack) == 0 {
		return 0, false
	}
	for len(stack) > 0 {
		x := stack[len(stack)-1]
		stack = stack[:len(stack)-1]
		check := func(s int) bool {
			if s == exit {
				return true
			}
			if s < header || s >= exit {
				return false
			}
			if c.reachable[s] && !seen[s] {
				seen[s] = true
				stack = append(stack, s)
			}
			return true
		}
		for _, s := range c.blocks[x].succ {
			if !check(s) {
				return 0, false
			}
		}
		for _, s := range c.exceptionSuccessors(x) {
			if !check(s) {
				return 0, false
			}
		}
	}
	for b := end; b < exit; b++ {
		if !c.reachable[b] {
			continue
		}
		if !seen[b] || !dom[b].has(header) {
			return 0, false
		}
		for _, p := range c.blocks[b].pred {
			if p >= header && p < exit {
				continue
			}
			if p >= 0 && p < n && c.reachable[p] {
				return 0, false
			}
		}
	}
	return exit, true
}

// validateExceptionLoop checks that a natural-loop candidate has the canonical
// contiguous guard-loop shape and refines its span. It returns nil to fail
// closed when the header is not a conditional guard, the loop exit is not the
// next block after the span, or any reachable block in the span can be entered
// from outside the loop.
func (c *cfg) validateExceptionLoop(cand *loop, dom []bitset) *loop {
	n := len(c.blocks)
	header := cand.header
	if header < 0 || header >= n || !c.reachable[header] {
		return nil
	}
	end := header
	for b := range n {
		if cand.body.has(b) && b+1 > end {
			end = b + 1
		}
	}
	if end <= header || end > n {
		return nil
	}
	blk := c.blocks[header]
	if len(blk.insts) == 0 {
		return nil
	}
	last := blk.insts[len(blk.insts)-1]
	if last.Insn == nil || !last.Insn.Jump || !last.Insn.Cond {
		return nil
	}
	target := c.blockAtOffset(last.Target)
	fall := header + 1
	if target < 0 || fall >= n {
		return nil
	}
	inBody := func(b int) bool { return b >= header && b < end && cand.body.has(b) }
	entry, exit := -1, -1
	switch {
	case inBody(target) && !inBody(fall):
		entry, exit = target, fall
	case !inBody(target) && inBody(fall):
		entry, exit = fall, target
	default:
		return nil
	}
	if entry < header || entry >= end || exit < end {
		return nil
	}
	if exit > end {
		// Exception-only handlers of tries inside the loop may be laid out
		// between the last loop block and the loop's normal exit. Extend the
		// lexical span over that handler tail when every block in it is
		// reachable from a handler root inside the tail, stays within the
		// span, and is dominated by the loop header under the augmented
		// exception-edge dominance relation.
		ext, ok := c.extendExceptionLoopEnd(header, end, exit, dom)
		if !ok || ext != exit {
			return nil
		}
		end = ext
	}
	if exit != end {
		return nil
	}
	// Every reachable block in the loop span must belong to the loop and be
	// dominated by the header; an external entry would make the span partly
	// shared with code outside the loop.
	for b := header; b < end; b++ {
		if !c.reachable[b] {
			continue
		}
		if !dom[b].has(header) {
			return nil
		}
	}
	// The stored body is the full lexical span: side exits inside the span
	// (return/throw branches of the protected range) are still loop-local for
	// break/continue classification.
	body := newBitset(n)
	for b := header; b < end; b++ {
		if c.reachable[b] {
			body.set(b)
		}
	}
	return &loop{header: header, latch: cand.latch, end: end, body: body}
}

// tryBodyEnd returns the exclusive end of a protected range's emitted body.
// ArkTS places the latch block of a loop wrapped by a try/catch immediately
// after the recorded protected range, before the handler: the latch is a
// single unconditional jump back to a header inside the protected body. The
// block cannot throw, so including it in the try body is observationally
// equivalent and lets the loop be emitted as a structured statement instead
// of splitting its back edge outside the try. Every condition fails closed to
// the recorded range.
func (c *cfg) tryBodyEnd(reg *tryRegion, limit int) int {
	if c == nil || reg == nil {
		return 0
	}
	end := reg.blockEnd
	if end <= reg.blockStart || end >= len(c.blocks) || len(reg.catches) == 0 {
		return end
	}
	if limit > 0 && end+1 > limit {
		return end
	}
	// A handler at or before the candidate latch is not an out-of-line catch
	// after the loop; leave the recorded range untouched.
	for _, h := range reg.catches {
		if h.start <= end {
			return end
		}
	}
	lb := c.blocks[end]
	if lb == nil || !c.reachable[end] || len(lb.insts) != 1 {
		return end
	}
	in := lb.insts[0]
	if in.Insn == nil || !in.Insn.Jump || in.Insn.Cond {
		return end
	}
	if _, ok := c.tryAt[end]; ok {
		return end
	}
	if _, ok := c.handlerAt[end]; ok {
		return end
	}
	target := c.blockAtOffset(in.Target)
	if target < reg.blockStart || target >= end {
		return end
	}
	l := c.loops[target]
	if l == nil || l.header != target || l.latch != end || l.end != end+1 {
		return end
	}
	if !loopBodyInRange(l, reg.blockStart, end+1) {
		return end
	}
	for _, p := range lb.pred {
		if p >= reg.blockStart && p < end {
			continue
		}
		if p >= 0 && p < len(c.reachable) && c.reachable[p] {
			return end
		}
	}
	return end + 1
}

// loopCrossesSplitTry reports whether a loop header inside the current
// emission range extends past its boundary because emitTryBody split at a
// nested try start inside the loop body. Loops whose body contains a try are
// otherwise cut off at the nested range boundary, so their back edge is never
// seen with loop context and the header condition collapses to constants plus
// an unstructured goto. The expansion is allowed only when the boundary is a
// pending try start whose protected range lies inside the loop span, every
// handler either lies inside the loop span or is a closed exception-only
// region laid out after the loop, and the loop end stays within the enclosing
// emission range.
func (d *dctx) loopCrossesSplitTry(l *loop, hi int) bool {
	if d == nil || d.cfg == nil || l == nil || l.header < 0 || hi <= l.header || hi >= l.end || l.end > len(d.cfg.blocks) {
		return false
	}
	if len(d.ranges) < 2 {
		return false
	}
	outer := d.ranges[len(d.ranges)-2]
	if l.header < outer.lo || l.end > outer.hi {
		return false
	}
	for ti := range d.cfg.tries {
		reg := &d.cfg.tries[ti]
		if reg.blockStart != hi || d.tryEmitted[ti] || len(reg.catches) == 0 {
			continue
		}
		if reg.blockEnd <= hi || reg.blockEnd > l.end {
			continue
		}
		ok := true
		for _, h := range reg.catches {
			end := d.handlerEnd(h)
			if h.start < hi || end <= h.start {
				ok = false
				break
			}
			if h.start < l.end {
				if end > l.end && !d.handlerSharedWithNormal(h, reg) {
					ok = false
					break
				}
				continue
			}
			// The handler is laid out after the loop. It can still be emitted
			// with the try when it is an exception-only closed region that no
			// normal path outside itself enters or leaves.
			if end > outer.hi || end > len(d.cfg.blocks) || !d.handlerClosedOutsideLoop(h.start, end) {
				ok = false
				break
			}
		}
		if ok {
			return true
		}
	}
	return false
}

// handlerClosedOutsideLoop reports whether [lo,hi) is reached only through
// the exception table and stays entirely within itself: every block is
// reachable, unemitted, has no normal predecessor from outside the span, and
// only has successors inside the span (terminal blocks have none).
func (d *dctx) handlerClosedOutsideLoop(lo, hi int) bool {
	if d == nil || d.cfg == nil || lo < 0 || hi <= lo || hi > len(d.cfg.blocks) {
		return false
	}
	if _, ok := d.cfg.handlerAt[lo]; !ok {
		return false
	}
	for b := lo; b < hi; b++ {
		if !d.cfg.reachable[b] || d.emitted[b] {
			return false
		}
		for _, p := range d.cfg.blocks[b].pred {
			if p >= lo && p < hi {
				continue
			}
			if p >= 0 && p < len(d.cfg.reachable) && d.cfg.reachable[p] {
				return false
			}
		}
		for _, s := range d.cfg.blocks[b].succ {
			if s >= lo && s < hi {
				continue
			}
			return false
		}
	}
	return true
}
