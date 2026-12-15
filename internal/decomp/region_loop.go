package decomp

// emitRegionLoop emits a loop directly from its region node. The default
// declines so the existing loop emitter remains in charge until the region
// emitter has been validated for this shape.
func (d *dctx) emitRegionLoop(r *region, i, hi int, lp *loop) (int, bool) {
	return 0, false
}
