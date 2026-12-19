package decomp

// This file is the IR code generator. It walks the CFG-derived region tree
// only: sequences, block leaves, conditionals and loops (see ir_loop.go). Try
// regions and opaque fallbacks are rejected by irCheckCFG before emission, so a
// node the IR backend cannot render fails closed instead of guessing.
//
// A join block's Phi writes are emitted on the edge that reaches it: at the end
// of a leaf's statement list, or at the start of the arm the edge selects. The
// condition block's own edge to the join is an implicit arm, so its writes are
// placed in that arm or, when the other arm is terminal, immediately after the
// guard.

import "slices"

// planPhiSeeds reserves the accumulator Phi of each conditional join for a
// seed binding. The outermost conditional that owns a join gets it, so the
// binding is declared in the scope that contains every read and a nested
// conditional can never shadow it. The seeded binding lets the existing
// short-circuit post pass recognize the merged accumulator shape.
func (e *irEmitter) planPhiSeeds(root *region) {
	e.seedFor = map[*region]*irPhi{}
	e.seedDone = map[*irPhi]bool{}
	reserved := map[*irPhi]bool{}
	root.walk(func(r *region) {
		if r.kind != regionIf {
			return
		}
		phi := e.accPhiAt(r.join)
		if phi == nil || reserved[phi] {
			return
		}
		reserved[phi] = true
		e.seedFor[r] = phi
	})
}

// accPhiAt returns the accumulator Phi owned by block i, or nil.
func (e *irEmitter) accPhiAt(i int) *irPhi {
	if i < 0 || i >= len(e.meth.Blocks) {
		return nil
	}
	for _, phi := range e.meth.Blocks[i].Phis {
		if phi.Acc {
			return phi
		}
	}
	return nil
}

// emitSeed emits the pre-branch seed binding of a conditional. The binding
// declares the accumulator Phi in the current statement list, immediately
// before the conditional, and initializes it with the condition value. It is
// only emitted for a pure condition, so duplicating the expression cannot
// repeat an effect.
func (e *irEmitter) emitSeed(r *region, head *irBlock) {
	phi := e.seedFor[r]
	if phi == nil || phi.Result == nil || e.seedDone[phi] {
		return
	}
	value := e.expr(head.Cond)
	if !tempSafe(value) {
		// Duplicating an ordered property/index read or an effectful call in
		// the seed would evaluate it twice when the branch shape is not
		// folded back; only seed provably safe expressions.
		return
	}
	e.seedDone[phi] = true
	delete(e.d.need, phi.Result.name)
	e.d.declare(phi.Result.name)
	e.d.recordScopeDecl(phi.Result.name)
	e.d.emit(&Let{Name: phi.Result.name, Value: value, Decl: true})
}

// emitRegion renders r. next is the block index that follows r in its enclosing
// sequence; a leaf's single successor must continue there, which is what makes a
// forward jmp a structured arm exit.
func (e *irEmitter) emitRegion(r *region, next int) bool {
	if r == nil {
		return true
	}
	switch r.kind {
	case regionSeq:
		for k, child := range r.children {
			childNext := next
			if k+1 < len(r.children) {
				childNext = r.children[k+1].lo
			}
			if !e.emitRegion(child, childNext) {
				return false
			}
		}
		return true
	case regionBlock:
		return e.emitLeaf(r.lo, next)
	case regionIf:
		return e.emitIf(r, next)
	case regionLoop:
		return e.emitLoop(r, next)
	case regionTry:
		return e.emitTryRegion(r, next)
	case regionShortIf:
		return e.emitShortIf(r, next)
	}
	return false
}

// emitLeaf renders one block without control flow and then the Phi writes of
// its outgoing edge.
func (e *irEmitter) emitLeaf(i, next int) bool {
	if i < 0 || i >= len(e.meth.Blocks) {
		return false
	}
	b := e.meth.Blocks[i]
	if e.bridge[i] {
		// Compiler finalizer completion bridge: local sentinel bookkeeping
		// only, with no source statements and no control-flow continuation.
		if b.Cond != nil {
			return false
		}
		return !slices.ContainsFunc(b.Insns, e.insnNeedsStmt)
	}
	for _, in := range b.Insns {
		if !e.emitInsn(in) {
			return false
		}
	}
	if b.Cond != nil {
		// A conditional block must be owned by a regionIf node.
		return false
	}
	switch len(b.Succ) {
	case 0:
		return true
	case 1:
		s := b.Succ[0]
		if s.Index == next {
			e.emitPhiWrites(b, s)
			return true
		}
		if e.canFallThroughToOuter(b, s, next) {
			e.emitPhiWrites(b, s)
			return true
		}
		if e.loop != nil {
			switch s.Index {
			case e.loop.header:
				// A branch arm that jumps back to the header is a continue.
				e.emitPhiWrites(b, s)
				e.d.emit(&Continue{})
				return true
			case e.loop.exit:
				// A branch arm that leaves the loop is a break.
				e.emitPhiWrites(b, s)
				e.d.emit(&Break{})
				return true
			}
		}
		return false
	}
	return false
}

// emitIf renders a conditional region: the condition block, the true-target
// arm and the fallthrough arm. Whichever edge lands directly on the join is an
// arm with no blocks of its own; it may still carry the condition block's Phi
// writes.
func (e *irEmitter) emitIf(r *region, next int) bool {
	i := r.cond
	if i < 0 || i >= len(e.meth.Blocks) {
		return false
	}
	head := e.meth.Blocks[i]
	for _, in := range head.Insns {
		if !e.emitInsn(in) {
			return false
		}
	}
	if head.Cond == nil {
		return false
	}
	t := head.Target
	f := i + 1
	if t < 0 || t >= len(e.meth.Blocks) || f >= len(e.meth.Blocks) || t == f {
		return false
	}
	cond := e.expr(head.Cond)
	// A conditional inside a loop whose join is the loop exit or header turns
	// its edge to that join into a break/continue guard; the other arm is the
	// remaining body continuation and stays outside the guard.
	if e.loop != nil && r.lo == i && (r.join == e.loop.exit || r.join == e.loop.header) {
		target := r.join
		if r.then == nil && r.els != nil && t == target {
			if !e.emitLoopJumpGuard(cond, i, target, e.loop) {
				return false
			}
			return e.emitRegion(r.els, next)
		}
		if r.els == nil && r.then != nil && f == target {
			if !e.emitLoopJumpGuard(negate(cond), i, target, e.loop) {
				return false
			}
			return e.emitRegion(r.then, next)
		}
	}
	// The seed binding declares the join's accumulator temporary in this
	// statement list; it must be inserted before the arms are captured so
	// nested conditionals cannot emit a shadowing declaration first.
	e.emitSeed(r, head)
	thenBody, ok := e.emitArm(r.then, head, e.meth.Blocks[t], r.join)
	if !ok {
		return false
	}
	elseBody, ok := e.emitArm(r.els, head, e.meth.Blocks[f], r.join)
	if !ok {
		return false
	}

	switch {
	case r.then == nil && r.els == nil:
		return false
	case r.then == nil:
		// The taken edge lands on the join: its Phi writes are the arm.
		if len(thenBody) == 0 {
			if len(elseBody) == 0 {
				return true
			}
			e.d.emit(&If{Cond: negate(cond), Then: elseBody})
			return true
		}
		if len(elseBody) > 0 && endsTerminal(elseBody) {
			// The fallthrough arm cannot reach the join, so the taken edge's
			// writes stay visible right after the guard.
			e.d.emit(&If{Cond: negate(cond), Then: elseBody})
			e.emitStmts(thenBody)
			return true
		}
		e.d.emit(&If{Cond: cond, Then: thenBody, Else: elseBody})
	case r.els == nil:
		// The fallthrough edge lands on the join.
		if len(elseBody) == 0 {
			if len(thenBody) == 0 {
				return true
			}
			e.d.emit(&If{Cond: cond, Then: thenBody})
			return true
		}
		if len(thenBody) > 0 && endsTerminal(thenBody) {
			e.d.emit(&If{Cond: cond, Then: thenBody})
			e.emitStmts(elseBody)
			return true
		}
		e.d.emit(&If{Cond: cond, Then: thenBody, Else: elseBody})
	default:
		e.d.emit(&If{Cond: cond, Then: thenBody, Else: elseBody})
	}
	return true
}

// emitArm captures one arm of a conditional. The Phi writes for the edge from
// pred into target run before the arm's own blocks, on that path only. A nil
// child region means the edge lands on the join and the arm has no blocks.
func (e *irEmitter) emitArm(child *region, pred, target *irBlock, join int) ([]Stmt, bool) {
	if target == nil {
		return nil, false
	}
	if child != nil && child.lo != target.Index {
		return nil, false
	}
	saved := e.d.stmts
	e.d.stmts = nil
	e.emitPhiWrites(pred, target)
	ok := true
	if child != nil {
		ok = e.emitRegion(child, join)
	}
	out := e.d.stmts
	e.d.stmts = saved
	return out, ok
}

// emitLoopJumpGuard emits if (cond) { phi writes; break/continue; } for an edge
// from the conditional block pred to a loop boundary target. The guard body is
// captured so the Phi writes and jump stay on that path only.
func (e *irEmitter) emitLoopJumpGuard(cond Expr, pred, target int, lp *irLoopCtx) bool {
	if e == nil || lp == nil || cond == nil || pred < 0 || pred >= len(e.meth.Blocks) {
		return false
	}
	saved := e.d.stmts
	e.d.stmts = nil
	var jump Stmt
	switch target {
	case lp.header:
		if target < 0 || target >= len(e.meth.Blocks) {
			e.d.stmts = saved
			return false
		}
		e.emitPhiWrites(e.meth.Blocks[pred], e.meth.Blocks[target])
		jump = &Continue{}
	case lp.exit:
		if target >= 0 && target < len(e.meth.Blocks) {
			e.emitPhiWrites(e.meth.Blocks[pred], e.meth.Blocks[target])
		}
		jump = &Break{}
	default:
		e.d.stmts = saved
		return false
	}
	e.d.emit(jump)
	body := e.d.stmts
	e.d.stmts = saved
	e.d.emit(&If{Cond: cond, Then: body})
	return true
}

// emitPhiWrites assigns every Phi of succ from the value flowing along the
// pred edge. An incoming value that is already the Phi's variable needs no
// assignment: the merged register or accumulator still holds it on that path.
// A loop-header Phi initialized on its preheader edge is declared inline with
// setLet so the loop variable is scoped at its initialization point; backedge
// and acyclic join writes stay assignments to the entry-declared variable.
func (e *irEmitter) emitPhiWrites(pred, succ *irBlock) {
	if pred == nil || succ == nil || len(succ.Phis) == 0 {
		return
	}
	idx := succ.predIndex(pred)
	if idx < 0 {
		return
	}
	preheader := e.isLoopPreheaderEdge(pred, succ)
	for _, phi := range succ.Phis {
		if phi.Result == nil || idx >= len(phi.Incoming) {
			continue
		}
		name := phi.Result.name
		if name == "" {
			continue
		}
		value := e.expr(phi.Incoming[idx])
		if v, ok := value.(*Var); ok && v.Name == name {
			continue
		}
		if preheader {
			e.d.setLet(name, value)
			delete(e.d.need, name)
			continue
		}
		e.d.emit(&Assign{Target: varExpr(name), Value: value})
	}
}

// emitStmts appends captured statements to the current output.
func (e *irEmitter) emitStmts(stmts []Stmt) {
	for _, s := range stmts {
		e.d.emit(s)
	}
}
