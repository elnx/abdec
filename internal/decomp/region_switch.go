package decomp

// emitRegionSwitch emits a switch from its region node. The default declines
// so the existing switch recovery remains in charge until the region emitter
// has been validated for this shape.
func (d *dctx) emitRegionSwitch(r *region, i, hi int, lp *loop) (int, bool) {
	return 0, false
}
