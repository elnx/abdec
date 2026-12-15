package decomp

// emitRegionLoop emits a loop through its region node. The loop statement
// itself, the body walk, register writeback, labels, generator guards, and the
// for/for-of recovery all stay in emitLoop: the region node only supplies the
// verified loop span and body, so the claim cannot duplicate or lose the state
// emitLoop owns.
//
// The body region is consulted before the claim. Every leaf the body owns must
// stay inside the loop span, and every natural-loop block bit must do the same;
// a body that escapes its span means the region tree does not describe this
// loop yet, so the walk keeps the existing fallback in charge.
func (d *dctx) emitRegionLoop(r *region, i, hi int, lp *loop) (int, bool) {
	if d == nil || d.cfg == nil || r == nil || r.kind != regionLoop || r.loop == nil {
		return 0, false
	}
	l := r.loop
	if l.header != i || l.end <= i || l.end > hi || l.end > len(d.cfg.blocks) {
		return 0, false
	}
	// emitLoop walks the body with the loop itself as the enclosing lp. A
	// second region claim from that walk would emit the same loop again, so a
	// loop already in charge declines and the loop-aware conditional handling
	// in emitRange keeps its guard and back edge structured.
	if lp == l || d.loop == l {
		return 0, false
	}
	if !regionLoopBodyInRange(r.body, i, l.end) {
		return 0, false
	}
	if !loopBodyInRange(l, i, len(d.cfg.blocks)) {
		return 0, false
	}
	d.emitLoop(l)
	return l.end, true
}

// regionLoopBodyInRange reports whether every block owned by a loop body
// region lies in the loop span [header,end). Structured construct nodes carry
// no leaves of their own, so only basic-block and opaque leaves are checked.
func regionLoopBodyInRange(body *region, header, end int) bool {
	if body == nil {
		return false
	}
	if body.lo < header || body.hi > end {
		return false
	}
	ok := true
	body.walk(func(r *region) {
		if !ok {
			return
		}
		switch r.kind {
		case regionBlock:
			if r.lo < header || r.lo >= end {
				ok = false
			}
		case regionOpaque:
			for _, b := range r.blocks {
				if b < header || b >= end {
					ok = false
					return
				}
			}
		}
	})
	return ok
}

// loopBodyInRange reports whether the natural-loop block set is well formed for
// the span the loop claims. The bitset must cover the CFG and may only contain
// blocks inside [header,end); anything else means the loop metadata contradicts
// its own span and the region emitter declines.
func loopBodyInRange(l *loop, header, n int) bool {
	if l == nil || n < 0 || len(l.body) < (n+63)/64 {
		return false
	}
	for b := range n {
		if l.body.has(b) && (b < header || b >= l.end) {
			return false
		}
	}
	return true
}
