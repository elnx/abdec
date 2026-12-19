package decomp

// emitRegionTry emits a try/catch/finally directly from its region node. It
// only accepts the region the block walk is positioned on, and hands the
// actual structuring to emitTry so nested pending ranges, finally dispatchers,
// and unrelated falls back to the explicit catch path keep their existing
// behavior. A shape that does not describe a live, non-empty protected range is
// declined so the regular walk keeps ownership of its blocks.
func (d *dctx) emitRegionTry(r *region, i, hi int, lp *loop) (int, bool) {
	if d == nil || d.cfg == nil || r == nil || r.kind != regionTry {
		return 0, false
	}
	ti := r.tryIndex
	if r.lo != i || r.try == nil || ti < 0 || ti >= len(d.cfg.tries) {
		return 0, false
	}
	tr := &d.cfg.tries[ti]
	// A stale region must not claim a different protected range than the one
	// its metadata names.
	bodyEnd := d.cfg.tryBodyEnd(tr, hi)
	if r.try != tr || tr.blockStart != i || tr.blockEnd <= tr.blockStart || bodyEnd > hi || r.hi != bodyEnd {
		return 0, false
	}
	if len(tr.catches) == 0 {
		return 0, false
	}
	// Overlapping or degenerate handler spans cannot be attached to a
	// structured try wrapper; leave them to the existing fallback emitters.
	for _, h := range tr.catches {
		if h.start < tr.blockEnd || h.end <= h.start {
			return 0, false
		}
	}
	if ti < len(d.tryEmitted) && d.tryEmitted[ti] {
		return 0, false
	}
	next := d.emitTry(i, ti, hi, lp)
	if next <= i {
		// emitTry always advances by at least one block; a non-advancing
		// result would loop the caller forever, so decline instead.
		return 0, false
	}
	return next, true
}
