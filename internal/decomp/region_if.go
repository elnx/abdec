package decomp

import "fmt"

// emitRegionIf emits a structured conditional from its region node. The node
// owns the condition block and both arms; emission mirrors the conditional
// emitter's environment handling (materialize written registers, capture each
// arm from a cloned base, write non-terminal arms back) but takes the arm
// boundaries from the region tree instead of the postdominator alone.
//
// The emitter is deliberately conservative: regionIfEmittable declines every
// shape that the specialized emitters own (short-circuit conditions, loop
// guards, switch dispatch, try/catch and generator guards, externally entered
// arms). A declined node returns (0,false) so emitConditional or the explicit
// fallback keeps ownership of its blocks.
func (d *dctx) emitRegionIf(r *region, i, hi int, lp *loop) (int, bool) {
	if !d.regionIfEmittable(r, i, hi, lp) {
		return 0, false
	}
	defer d.restoreGeneratorRegWrites()

	b := d.cfg.blocks[i]
	last := b.insts[len(b.insts)-1]
	d.emitBlock(b, true)
	d.emitted[i] = true
	cond := d.branchCond(&last)
	t := d.cfg.blockAtOffset(last.Target)
	f := i + 1

	// A single terminal fallthrough arm is the early-exit guard shape. The
	// existing emitter handles it without materializing registers or an
	// accumulator temporary because nothing merges at the join; keep that
	// shape so the guard does not gain bookkeeping locals.
	if t == r.join && r.then == nil && d.regionArmIsTerminal(r.els, f) {
		saved := d.env.clone()
		body := d.capture(func() { d.emitBlock(d.cfg.blocks[f], false) })
		d.env = saved
		d.emitted[f] = true
		d.emit(&If{Cond: negate(cond), Then: body})
		d.setAcc(undefinedExpr())
		return r.join, true
	}

	// A fallthrough arm that can reach the target arm means the target is a
	// shared continuation, not an exclusive then-branch.
	if next, ok := d.emitSharedTargetArm(cond, i, t, f, r.join, hi, lp); ok {
		return next, true
	}

	// Materialize branch-written registers and the accumulator exactly like
	// emitConditional, then capture each arm from the same base state. The
	// materialization stays complete, while only registers the join still
	// observes need an arm writeback.
	regs := d.cfg.writtenRegs(i+1, r.join)
	d.materialize(regs)
	writeback := d.liveRegsAt(r.join, regs)
	accName := ""
	if d.accLiveAt(r.join) {
		accName = fmt.Sprintf("$acc%d", d.tempN)
		d.tempN++
		d.setLet(accName, d.acc())
	}
	base := d.env.clone()
	if accName != "" {
		base.acc = varExpr(accName)
	}

	emitArm := func(child *region) []Stmt {
		if child == nil {
			return nil
		}
		// Walk each arm to the join, not just to its own child boundary. A
		// block that jumps straight to the join is a normal merge there;
		// stopping at the arm boundary would turn that edge into a goto. The
		// first arm already claimed the shared [t,join) blocks, so the second
		// walk skips them.
		return d.captureBranch(writeback, accName, base, func() {
			d.emitRange(child.lo, r.join, lp)
		})
	}

	switch {
	case t == r.join && r.then == nil:
		// The taken edge lands on the join; only the fallthrough arm has a
		// body.
		body := emitArm(r.els)
		if len(body) == 0 {
			break
		}
		d.emit(&If{Cond: negate(cond), Then: body})
	case f == r.join && r.els == nil:
		body := emitArm(r.then)
		if len(body) == 0 {
			break
		}
		d.emit(&If{Cond: cond, Then: body})
	default:
		thenStmts := emitArm(r.then)
		elseStmts := emitArm(r.els)
		d.emit(&If{Cond: cond, Then: thenStmts, Else: elseStmts})
	}

	for rr := range regs {
		name := d.regName(rr)
		d.declare(name)
		d.env.reg[rr] = varExpr(name)
	}
	if accName != "" {
		d.env.acc = varExpr(accName)
	} else {
		// The join never reads the accumulator before overwriting it.
		d.setAcc(undefinedExpr())
	}
	return r.join, true
}

// regionIfEmittable reports whether the region-driven emitter can own this
// node without duplicating blocks or changing the semantics of a shape a
// specialized emitter already handles.
func (d *dctx) regionIfEmittable(r *region, i, hi int, lp *loop) bool {
	if d == nil || d.cfg == nil || r == nil || r.kind != regionIf {
		return false
	}
	if r.cond != i || r.lo != i || r.join <= i || r.join > hi || r.join > len(d.cfg.blocks) {
		return false
	}
	if i < 0 || i >= len(d.cfg.blocks) || !d.cfg.reachable[i] || d.emitted[i] {
		return false
	}
	// Generator and async bodies carry resume-mode guards with dedicated
	// recovery; leave every conditional in them to the existing emitter.
	if d.isGeneratorMethod() || d.isAsyncMethod() {
		return false
	}
	// A loop header may become a for/while condition in emitLoop. Its guard
	// must keep going through the loop emitter.
	if d.cfg.loops[i] != nil {
		return false
	}
	b := d.cfg.blocks[i]
	if len(b.insts) == 0 {
		return false
	}
	last := b.insts[len(b.insts)-1]
	if last.Insn == nil || !last.Insn.Jump || !last.Insn.Cond {
		return false
	}
	t := d.cfg.blockAtOffset(last.Target)
	f := i + 1
	if t <= i || t == f || t > r.join {
		return false
	}
	// The node must have been built from this branch, not just start here.
	switch {
	case r.then == nil && r.els == nil:
		return false
	case r.then == nil:
		if t != r.join || r.els == nil || r.els.lo != f || r.els.hi != r.join {
			return false
		}
	case r.els == nil:
		if f != r.join || r.then.lo != t || r.then.hi != r.join {
			return false
		}
	default:
		if r.els.lo != f || r.els.hi != t || r.then.lo != t || r.then.hi != r.join {
			return false
		}
	}
	if lp != nil {
		// Loop guards keep break/continue shaping in emitConditional: any
		// branch that leaves the body is a loop exit or a back edge, not an
		// arm of a local if/else.
		if i == lp.header || t < lp.header || t >= lp.end || f < lp.header || f >= lp.end {
			return false
		}
	}
	// The second test of a short-circuit chain sits at i+1; short-circuit
	// recovery must see the whole chain before the region emitter consumes
	// the head. A conditional else arm is therefore left to emitConditional.
	if f < r.join && d.cfg.reachable[f] && d.cfg.blockEndsConditional(f) {
		return false
	}
	// Try-protected starts, handler entries, and nested construct starts have
	// their own emitters; claiming any of them inside a plain if would bypass
	// the try/switch recovery. A node wholly contained in one catch handler or
	// one protected range may still be structured locally: buildCatches and
	// emitTryBody already walk those ranges, so the ownership check only has to
	// keep the node inside its single owner and away from foreign entries.
	owner := regionOwner{}
	ownerKnown := false
	for blk := i; blk < r.join; blk++ {
		if blk < 0 || blk >= len(d.cfg.blocks) || !d.cfg.reachable[blk] {
			continue
		}
		if !ownerKnown && d.cfg.inProtectedRange(blk) {
			owner = d.cfg.regionRangeOwner(i, r.join)
			ownerKnown = true
			if owner.kind == regionOwnerNone {
				return false
			}
		}
		if _, ok := d.cfg.tryAt[blk]; ok {
			return false
		}
		if hidx, ok := d.cfg.handlerAt[blk]; ok {
			// Only the owning handler's own entry may start the node; a
			// second handler inside the node belongs to another catch.
			if owner.kind != regionOwnerHandler || owner.index != hidx || blk != owner.lo {
				return false
			}
		}
		// Every block the node owns must still be unclaimed and its normal
		// predecessors must come from inside the node. An externally entered
		// arm cannot move inside the if without changing its meaning.
		if d.emitted[blk] {
			return false
		}
		if blk == i {
			continue
		}
		for _, p := range d.cfg.blocks[blk].pred {
			if p < i || p >= r.join {
				return false
			}
		}
	}
	// All leaves of the node, not just the branch targets, must stay inside
	// the emitted range and unclaimed.
	return d.regionIfLeavesOwned(r, i, r.join)
}

// regionArmIsTerminal reports whether child is exactly the single block arm
// starting at f and that block ends in a return, throw, or rethrow.
func (d *dctx) regionArmIsTerminal(child *region, f int) bool {
	if child == nil || child.kind != regionBlock || child.lo != f || child.hi != f+1 {
		return false
	}
	return d.cfg.blockEndsTerminal(f)
}

// regionIfLeavesOwned verifies that every leaf below r is a reachable block in
// [lo,hi) that no previous emission claimed. It is the coverage guard for the
// region emitter: emitted arms must not overlap the enclosing walk.
func (d *dctx) regionIfLeavesOwned(r *region, lo, hi int) bool {
	ok := true
	r.walk(func(x *region) {
		if !ok {
			return
		}
		switch x.kind {
		case regionBlock:
			if x.lo < lo || x.lo >= hi || !d.cfg.reachable[x.lo] || d.emitted[x.lo] {
				ok = false
			}
		case regionOpaque:
			// emitRegion cannot render an opaque fallback; claim the node
			// only when every leaf is structured.
			ok = false
		}
	})
	return ok
}
