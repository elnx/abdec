package decomp

// emitTry emits a structured try/catch when the exception-table block ranges
// line up with normal control flow, and falls back to emitting the protected
// code followed by explicit unstructured catch handlers otherwise. It returns
// the block index to continue from.
//
// A compiler may record several protected ranges that start at the same block
// (for example an inner try feeding an outer catch-all). Only one of them can
// be keyed in cfg.tryAt, so emitTry selects the outermost pending range here
// and emitTryBody nests the remaining ranges inside its body.
func (d *dctx) emitTry(start, ti, hi int, lp *loop) int {
	if best := d.pendingTryAt(start, hi); best >= 0 {
		ti = best
	}
	reg := &d.cfg.tries[ti]
	d.tryEmitted[ti] = true
	if !d.structuredTry(reg, hi) {
		return d.emitUnstructuredTry(start, reg, hi, lp)
	}
	// A catch may be entered at any point in the protected range, so each
	// handler starts from the environment captured at try entry.
	base := d.env.clone()
	body := d.capture(func() {
		d.emitTryBody(reg.blockStart, reg.blockEnd, lp)
	})
	normal := d.env.clone()
	if len(body) == 0 {
		// Nothing inside the protected range produced a statement. That is
		// expected for class definitions and lexical-environment plumbing,
		// which are modelled elsewhere, and for values folded into the
		// following statement. A bare try would be empty, but dropping an
		// executable handler would lose audit-relevant code. Keep the handler
		// under a comment-only protected body unless every catch just
		// rethrows the exception, in which case plain propagation is
		// equivalent and the marker is enough.
		if d.allRethrow(reg) {
			d.emitEmptyTryHandlers(reg)
		} else {
			catches := d.buildCatches(reg, base)
			d.emit(&Try{
				Body:    []Stmt{&Comment{Text: "protected range folded into following statement"}},
				Catches: catches,
			})
		}
		d.env = normal
		next := reg.blockEnd
		if next <= start {
			next = start + 1
		}
		return next
	}
	catches := d.buildCatches(reg, base)
	d.env = normal
	d.emit(&Try{Body: body, Catches: catches})
	next := reg.blockEnd
	if next <= start {
		next = start + 1
	}
	return next
}

// buildCatches emits the handler ranges of a structured try and returns the
// catch clauses. A catch may be entered at any point in the protected range,
// so every handler starts from the environment captured at try entry.
func (d *dctx) buildCatches(reg *tryRegion, base *env) []Catch {
	catches := make([]Catch, 0, len(reg.catches))
	for _, h := range reg.catches {
		if d.handlerSharedWithNormal(h, reg) {
			// The compiler reused the normal continuation as the exception
			// handler entry (for example a per-instruction try table whose
			// handler is the next statement). The handler code belongs to the
			// normal walk, not to the catch body; an empty catch keeps the
			// guarded instruction while leaving the continuation once.
			d.handled[h.start] = true
			catches = append(catches, Catch{Type: h.typeName, Param: "$exception"})
			continue
		}
		end := d.handlerEnd(h)
		// Different catch types may share one handler body. Re-emit the body
		// for each clause so both catch blocks stay visible.
		if d.emitted[h.start] {
			for b := h.start; b < end && b < len(d.cfg.blocks); b++ {
				delete(d.emitted, b)
			}
		}
		d.handled[h.start] = true
		d.env = base.clone()
		d.env.acc = varExpr("$exception")
		hb := d.capture(func() {
			d.emitRange(h.start, end, nil)
		})
		catches = append(catches, Catch{Type: h.typeName, Param: "$exception", Body: hb})
	}
	return catches
}

// emitTryBody emits blocks [lo,hi) as the protected body of a try. Try
// regions that begin inside the range are emitted as nested try statements
// before the surrounding range is flattened, which keeps their handlers
// attached to their own lexical try instead of leaking into the outer body as
// unstructured catches.
func (d *dctx) emitTryBody(lo, hi int, lp *loop) {
	for lo < hi {
		if ti := d.pendingTryAt(lo, hi); ti >= 0 {
			if next := d.emitTry(lo, ti, hi, lp); next > lo {
				lo = next
				continue
			}
		}
		j := d.nextTryStart(lo, hi)
		if j < 0 {
			j = hi
		}
		if j <= lo {
			j = lo + 1
		}
		d.emitRange(lo, j, lp)
		lo = j
	}
}

// pendingTryAt returns the outermost try region that starts at block and has
// not been emitted yet, preferring ranges contained in hi.
func (d *dctx) pendingTryAt(block, hi int) int {
	best := -1
	for ti := range d.cfg.tries {
		reg := &d.cfg.tries[ti]
		if reg.blockStart != block || d.tryEmitted[ti] || len(reg.catches) == 0 {
			continue
		}
		if hi > 0 && reg.blockEnd > hi {
			continue
		}
		if best < 0 || reg.blockEnd > d.cfg.tries[best].blockEnd {
			best = ti
		}
	}
	return best
}

// nextTryStart returns the first block after lo (and before hi) where a
// pending try region starts, or -1.
func (d *dctx) nextTryStart(lo, hi int) int {
	next := -1
	for ti := range d.cfg.tries {
		reg := &d.cfg.tries[ti]
		if d.tryEmitted[ti] || len(reg.catches) == 0 {
			continue
		}
		if reg.blockStart <= lo || reg.blockStart >= hi {
			continue
		}
		if next < 0 || reg.blockStart < next {
			next = reg.blockStart
		}
	}
	return next
}

// structuredTry reports whether the handler ranges are disjoint from the
// protected range and all boundaries are still available for emission.
func (d *dctx) structuredTry(reg *tryRegion, hi int) bool {
	n := len(d.cfg.blocks)
	if reg.blockStart < 0 || reg.blockEnd <= reg.blockStart || reg.blockEnd > n || reg.blockEnd > hi {
		return false
	}
	if d.emitted[reg.blockStart] || len(reg.catches) == 0 {
		return false
	}
	for _, h := range reg.catches {
		if h.start < 0 || h.start >= n {
			return false
		}
		if d.emitted[h.start] {
			return false
		}
		if d.handlerSharedWithNormal(h, reg) {
			if h.start < reg.blockEnd {
				return false // shared continuation overlaps protected code
			}
			continue
		}
		if h.end <= h.start || h.end > n {
			return false
		}
		end := d.handlerEnd(h)
		if end <= h.start || end > n {
			return false
		}
		if h.start < reg.blockEnd && reg.blockStart < end {
			return false // handler overlaps protected code
		}
	}
	return true
}

// handlerSharedWithNormal reports whether a handler entry block is also
// reachable from outside the protected range through normal control flow. Such
// a block is shared continuation code, not a distinct catch body; consuming it
// as a catch would swallow the statements that follow the protected range.
func (d *dctx) handlerSharedWithNormal(h tryCatch, reg *tryRegion) bool {
	if h.start < 0 || h.start >= len(d.cfg.blocks) {
		return false
	}
	for _, p := range d.cfg.blocks[h.start].pred {
		if p >= 0 && p < len(d.cfg.reachable) && d.cfg.reachable[p] && (reg == nil || p < reg.blockStart || p >= reg.blockEnd) {
			return true
		}
	}
	return false
}

// handlerEnd extends a handler's recorded end through blocks that are reached
// only from the handler itself. ArkTS writers sometimes store only the
// exception-binding prologue as the handler size; the rest of the handler then
// falls through (or branches) into blocks after the recorded range. Blocks
// that another reachable path can enter are shared code, not handler code, so
// they are left for the normal control flow.
func (d *dctx) handlerEnd(h tryCatch) int {
	n := len(d.cfg.blocks)
	if h.start < 0 || h.end <= h.start || h.end > n {
		return h.end
	}
	start, end := h.start, h.end
	for end < n {
		next := end
		for b := start; b < end; b++ {
			for _, s := range d.cfg.blocks[b].succ {
				if s >= end && s < n && s+1 > next && d.handlerOnly(s, start, s+1) {
					next = s + 1
				}
			}
		}
		if next <= end {
			break
		}
		ok := true
		for b := end; b < next; b++ {
			if !d.handlerOnly(b, start, next) {
				ok = false
				break
			}
		}
		if !ok {
			break
		}
		end = next
	}
	return end
}

// handlerOnly reports whether block b can be treated as part of the handler
// spanning [lo,hi). Another handler entry or a pending try start never
// qualifies, and a reachable predecessor from outside the span means the block
// is shared with normal control flow.
func (d *dctx) handlerOnly(b, lo, hi int) bool {
	if b < 0 || b >= len(d.cfg.blocks) {
		return false
	}
	if _, ok := d.cfg.handlerAt[b]; ok {
		return false
	}
	for ti := range d.cfg.tries {
		if d.cfg.tries[ti].blockStart == b {
			return false
		}
	}
	for _, p := range d.cfg.blocks[b].pred {
		if p >= lo && p < hi {
			continue
		}
		if p >= 0 && p < len(d.cfg.reachable) && d.cfg.reachable[p] {
			return false
		}
	}
	return true
}

func (d *dctx) emitUnstructuredTry(start int, reg *tryRegion, hi int, lp *loop) int {
	end := reg.blockEnd
	if end <= start || end > hi {
		end = hi
	}
	if end > start {
		d.emitRange(start, end, lp)
	}
	for _, h := range reg.catches {
		d.emitUnstructuredCatch(h)
	}
	next := reg.blockEnd
	if next <= start {
		next = start + 1
	}
	if next > hi {
		next = hi
	}
	return next
}

// allRethrow reports whether every handler of a region merely rethrows the
// caught exception and therefore needs no protected body to be meaningful.
func (d *dctx) allRethrow(reg *tryRegion) bool {
	for _, h := range reg.catches {
		if !d.rethrowOnly(h) {
			return false
		}
	}
	return len(reg.catches) > 0
}

// rethrowOnly reports whether a handler merely binds the caught exception and
// rethrows it, with no other side effect.
func (d *dctx) rethrowOnly(h tryCatch) bool {
	if h.start < 0 || h.end <= h.start || h.end > len(d.cfg.blocks) {
		return false
	}
	sawThrow := false
	for b := h.start; b < h.end; b++ {
		for _, in := range d.cfg.blocks[b].insts {
			if in.Unknown || in.Insn == nil {
				return false
			}
			if sawThrow {
				return false
			}
			switch in.Insn.Mnemonic {
			case "throw":
				sawThrow = true
			case "sta", "mov", "lda", "ldai", "ldundefined", "ldhole", "ldnull",
				"lda.str", "poplexenv", "newlexenv", "stlexvar", "ldlexvar":
			default:
				return false
			}
		}
	}
	return sawThrow
}

// emitEmptyTryHandlers marks the handlers of a protected range that produced
// no statements when every handler merely rethrows. Without the try the
// exception propagates the same way, so the try is dropped, the handler is
// kept as a marker, and its blocks are consumed so they are not emitted as
// unconditional code.
func (d *dctx) emitEmptyTryHandlers(reg *tryRegion) {
	for _, h := range reg.catches {
		if h.start < 0 || h.end <= h.start {
			continue
		}
		if !d.handled[h.start] {
			d.handled[h.start] = true
			d.emit(&Comment{Text: "catch (" + catchTypeLabel(h) + ") elided: protected range emitted no statements"})
		}
		for b := h.start; b < d.handlerEnd(h); b++ {
			d.emitted[b] = true
		}
	}
}

func catchTypeLabel(h tryCatch) string {
	if h.typeName == "" {
		return "any"
	}
	return h.typeName
}

// emitUnstructuredCatch preserves a handler that could not be attached to a
// lexical try statement. The handler code is still emitted, with an explicit
// marker and a bound $exception variable.
func (d *dctx) emitUnstructuredCatch(h tryCatch) {
	if h.start < 0 || h.start >= len(d.cfg.blocks) {
		return
	}
	if d.handled[h.start] {
		return
	}
	d.handled[h.start] = true
	if d.emitted[h.start] {
		return
	}
	d.need["$exception"] = true
	d.emit(&Comment{Text: "unstructured catch"})
	if h.typeName != "" && h.typeName != "any" {
		d.emit(&Comment{Text: "catch type " + h.typeName})
	}
	saved := d.env
	base := d.env.clone()
	base.acc = varExpr("$exception")
	d.env = base
	d.emitRange(h.start, d.handlerEnd(h), nil)
	d.env = saved
}
