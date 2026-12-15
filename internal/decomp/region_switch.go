package decomp

// emitRegionSwitch emits a switch directly from a conditional region node. A
// switch is invisible to the region parser: its comparison chain looks like a
// conditional whose arms are the case bodies, so the node arrives as an if
// region. The emitter therefore re-plans the chain and only claims the node
// when the proven switch consumes the whole region and resumes at its join.
// Loop headers and opaque fallbacks decline, leaving their specialized
// emitters and the explicit fallback in charge.
func (d *dctx) emitRegionSwitch(r *region, i, hi int, lp *loop) (int, bool) {
	if r == nil || r.kind != regionIf || r.cond != i || r.lo != i {
		return 0, false
	}
	if r.join <= i || r.join > hi {
		return 0, false
	}
	plan, ok := d.planSwitchRegion(i, hi, lp, r)
	if !ok {
		return 0, false
	}
	// A region emitter consumes exactly the node it was dispatched for. A plan
	// that resumes before or after the region's join (for example a loop join
	// that the parser split differently) must fall back to the block walk.
	if plan.join != r.join || plan.resume != r.join {
		return 0, false
	}
	return d.emitSwitchPlan(plan, i, lp)
}
