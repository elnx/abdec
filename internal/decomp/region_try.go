package decomp

// emitRegionTry emits a try/catch/finally directly from its region node. The
// default declines so the existing try emitter remains in charge until the
// region wrapper has been validated for this shape.
func (d *dctx) emitRegionTry(r *region, i, hi int, lp *loop) (int, bool) {
	return 0, false
}
