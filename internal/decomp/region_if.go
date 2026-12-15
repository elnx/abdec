package decomp

// emitRegionIf emits a structured conditional from its region node. The
// default declines so the existing conditional emitter remains in charge until
// the region emitter has been validated for this shape.
func (d *dctx) emitRegionIf(r *region, i, hi int, lp *loop) (int, bool) {
	return 0, false
}
