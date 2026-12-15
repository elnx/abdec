package decomp

// This file owns loop support in the value IR: natural-loop metadata, the
// loop-header SSA construction (Phis for live-in registers and the
// accumulator, with preheader and backedge incoming values), and the loop
// region code generator (while/for with break/continue edges).

// irPendingLoopPhi records one header Phi while its backedge incoming values
// are still unknown. Preheader incoming values are filled immediately from the
// already lifted entry edge; backedges are filled once every block exit state
// exists.
type irPendingLoopPhi struct {
	header int
	phi    *irPhi
	reg    uint32
	acc    bool
}

// buildIRLoopInfo converts cfg.loops into IR block-indexed metadata. It fails
// on a malformed natural loop, a header without any preheader (an entry edge
// outside the loop), or a backedge predecessor that the loop body does not
// contain, so the lifter and emitter can reject shapes they cannot materialize.
func buildIRLoopInfo(c *cfg) (map[int]*irLoopInfo, bool) {
	out := make(map[int]*irLoopInfo)
	if c == nil {
		return out, true
	}
	n := len(c.blocks)
	for h, l := range c.loops {
		if l == nil || l.header != h || h < 0 || h >= n || l.end <= h || l.end > n {
			return nil, false
		}
		if !c.reachable[h] {
			return nil, false
		}
		info := &irLoopInfo{Header: h, End: l.end, Backedges: map[int]bool{}}
		info.Body = make([]bool, n)
		for i := range n {
			if l.body.has(i) {
				info.Body[i] = true
			}
		}
		preheaders := 0
		for _, p := range c.blocks[h].pred {
			if p < 0 || p >= n || !c.reachable[p] {
				return nil, false
			}
			if p == h || irCfgDominates(c, h, p) {
				if !l.body.has(p) {
					return nil, false
				}
				info.Backedges[p] = true
				continue
			}
			preheaders++
		}
		if len(info.Backedges) == 0 || (preheaders == 0 && h != 0) {
			return nil, false
		}
		out[h] = info
	}
	return out, true
}

// irCfgDominates reports whether from dominates to in c.
func irCfgDominates(c *cfg, from, to int) bool {
	if c == nil || from < 0 || to < 0 || to >= len(c.dom) || from >= len(c.blocks) {
		return false
	}
	d := c.dom[to]
	return len(d) > 0 && from < len(d)*64 && d.has(from)
}

// loopHeaderState builds the entry state of a natural-loop header. Every
// live-in register and the live accumulator gets a header Phi before the loop
// body is lifted; the preheader incoming values come from the already lifted
// entry edges while backedge slots stay nil until fillLoopPhis runs. A loop
// whose backedge predecessor was not lifted before the header (an irreducible
// or malformed shape) fails closed.
func (l *irLifter) loopHeaderState(bi int, exits []*irState, info *irLoopInfo) (*irState, bool) {
	preds := l.d.cfg.blocks[bi].pred
	if len(preds) == 0 {
		return nil, false
	}
	model := l.d.liveness()
	live := model.liveIn(bi)
	nregs := model.regCount()
	out := &irState{regs: map[uint32]*irValue{}}
	header := l.meth.Blocks[bi]
	loopWritesReg := func(reg uint32) bool {
		for b, inLoop := range info.Body {
			if !inLoop || b >= len(model.def) {
				continue
			}
			if model.def[b].has(int(reg)) {
				return true
			}
		}
		return false
	}
	loopWritesAcc := func() bool {
		for b, inLoop := range info.Body {
			if inLoop && b < len(model.defAcc) && model.defAcc[b] {
				return true
			}
		}
		return false
	}
	for r := range nregs {
		reg := uint32(r)
		if !live.liveReg(reg) {
			continue
		}
		incoming := make([]*irValue, len(preds))
		var first *irValue
		same := true
		for k, p := range preds {
			if info.Backedges[p] {
				continue
			}
			state := exits[p]
			if state == nil {
				return nil, false
			}
			var v *irValue
			if x, ok := state.regs[reg]; ok {
				v = x
			} else {
				v = l.implicitReg(reg)
			}
			incoming[k] = v
			if first == nil {
				first = v
			} else if v != first {
				same = false
			}
		}
		// A live-in register the loop never writes is invariant: with one
		// common preheader value it needs no Phi and keeps its source name. A
		// header at block 0 has no preheader block; its entry value is the
		// source register at method entry.
		if !loopWritesReg(reg) && same {
			if first != nil {
				out.regs[reg] = first
			} else {
				out.regs[reg] = l.implicitReg(reg)
			}
			continue
		}
		v := l.meth.newValue()
		phi := &irPhi{Result: v, Incoming: incoming, Reg: reg}
		header.Phis = append(header.Phis, phi)
		l.loopPhis = append(l.loopPhis, irPendingLoopPhi{header: bi, phi: phi, reg: reg})
		out.regs[reg] = v
	}
	if live.acc {
		incoming := make([]*irValue, len(preds))
		var first *irValue
		same := true
		for k, p := range preds {
			if info.Backedges[p] {
				continue
			}
			state := exits[p]
			if state == nil {
				return nil, false
			}
			var v *irValue
			if state.acc != nil {
				v = state.acc
			} else {
				v = l.undefinedValue()
			}
			incoming[k] = v
			if first == nil {
				first = v
			} else if v != first {
				same = false
			}
		}
		if !loopWritesAcc() && same {
			if first != nil {
				out.acc = first
			} else {
				out.acc = l.undefinedValue()
			}
			return out, true
		}
		v := l.meth.newValue()
		phi := &irPhi{Result: v, Incoming: incoming, Acc: true}
		header.Phis = append(header.Phis, phi)
		l.loopPhis = append(l.loopPhis, irPendingLoopPhi{header: bi, phi: phi, acc: true})
		out.acc = v
	}
	return out, true
}

// fillLoopPhis completes every loop-header Phi from the lifted backedge
// predecessor exit states and records the shared Phi use marker afterwards, so
// materialization planning sees the whole incoming set.
func (l *irLifter) fillLoopPhis(exits []*irState) bool {
	for _, pend := range l.loopPhis {
		if pend.header < 0 || pend.header >= len(l.meth.Blocks) {
			return false
		}
		info := l.meth.Loops[pend.header]
		if info == nil {
			return false
		}
		header := l.meth.Blocks[pend.header]
		if len(pend.phi.Incoming) != len(header.Pred) {
			return false
		}
		for k, pred := range header.Pred {
			if pend.phi.Incoming[k] != nil {
				if info.Backedges[pred.Index] {
					return false
				}
				continue
			}
			if !info.Backedges[pred.Index] {
				return false
			}
			state := exits[pred.Index]
			if state == nil {
				return false
			}
			var v *irValue
			if pend.acc {
				if state.acc != nil {
					v = state.acc
				} else {
					v = l.undefinedValue()
				}
			} else if x, ok := state.regs[pend.reg]; ok {
				v = x
			} else {
				v = l.implicitReg(pend.reg)
			}
			pend.phi.Incoming[k] = v
		}
		for _, v := range pend.phi.Incoming {
			if v == nil {
				return false
			}
		}
		l.meth.phiUse(pend.phi.Incoming)
	}
	return true
}

// irLoopCtx is the active loop during region code generation. It lets leaf and
// conditional emission turn edges back to the header into continue/backedge
// writes and edges leaving to the loop exit into break writes.
type irLoopCtx struct {
	info   *irLoopInfo
	header int
	exit   int // block index of the loop exit; len(Blocks) if the loop never exits
	parent *irLoopCtx
	region *region
}

// loopInfoAt returns the loop metadata for a header block, or nil.
func (e *irEmitter) loopInfoAt(i int) *irLoopInfo {
	if e == nil || e.meth == nil || e.meth.Loops == nil {
		return nil
	}
	return e.meth.Loops[i]
}

// isLoopPreheaderEdge reports whether pred -> succ enters a natural-loop
// header from outside the loop. Those Phi writes initialize the loop variable
// before the loop and may declare it as a Let; backedge writes are updates.
func (e *irEmitter) isLoopPreheaderEdge(pred, succ *irBlock) bool {
	if pred == nil || succ == nil {
		return false
	}
	info := e.loopInfoAt(succ.Index)
	if info == nil || info.Header != succ.Index {
		return false
	}
	if _, ok := info.Backedges[pred.Index]; ok {
		return false
	}
	return true
}

// insnNeedsStmt reports whether emitting in would append a statement. A loop
// header condition may only contain inlineable value computations; calls,
// stores, returns and materialized temporaries are rejected so the condition
// can be rendered as a while/for header instead of being hoisted out of the
// loop.
func (e *irEmitter) insnNeedsStmt(in *irInsn) bool {
	if in == nil {
		return false
	}
	switch in.op {
	case irOpStoreProp, irOpStoreIndex, irOpStoreGlobal, irOpStoreModule,
		irOpLexStore, irOpThrow, irOpReturn, irOpEffect:
		return true
	}
	if in.effect {
		return true
	}
	if in.result != nil && in.result.materialize {
		return true
	}
	return false
}

// loopHeaderInline reports whether every instruction of a loop header block
// can stay in the condition expression without emitting a statement.
func (e *irEmitter) loopHeaderInline(head *irBlock) bool {
	if head == nil {
		return false
	}
	for _, in := range head.Insns {
		if e.insnNeedsStmt(in) {
			return false
		}
	}
	return true
}

// loopExitEdgeTrivial reports whether the loop-header exit edge carries no
// non-trivial Phi write into the exit join. A trivial register Phi reuses the
// register name, so its value is already visible after the loop; a real join
// write would need to run only on the normal exit edge and would be overwritten
// on break paths, so the shape fails closed instead of guessing.
func (e *irEmitter) loopExitEdgeTrivial(header, exit int) bool {
	if exit < 0 || exit >= len(e.meth.Blocks) {
		return true
	}
	b := e.meth.Blocks[exit]
	if len(b.Phis) == 0 {
		return true
	}
	h := e.meth.Blocks[header]
	if h == nil {
		return false
	}
	idx := b.predIndex(h)
	if idx < 0 {
		return true
	}
	for _, phi := range b.Phis {
		if phi == nil || phi.Result == nil || idx >= len(phi.Incoming) {
			return false
		}
		name := phi.Result.name
		v := e.expr(phi.Incoming[idx])
		if x, ok := v.(*Var); ok && x.Name == name {
			continue
		}
		return false
	}
	return true
}

// emitLoop renders a regionLoop node. Supported shapes are:
//
//   - a header test whose taken edge leaves the loop (while/for form), with the
//     test expression rendered in the loop header and the loop-carried Phi
//     writes emitted on the backedge;
//   - an infinite loop whose header test (if any) stays inside the body and
//     exits through break edges, rendered as while (true).
//
// A simple counting loop is rewritten to a For when the condition and trailing
// backedge updates prove the init/cond/post pattern. Any shape whose region
// cannot be rendered fails closed.
func (e *irEmitter) emitLoop(r *region, next int) bool {
	if e == nil || r == nil || r.kind != regionLoop || r.loop == nil {
		return false
	}
	l := r.loop
	h, end := l.header, l.end
	if h < 0 || h >= len(e.meth.Blocks) || end <= h || end > len(e.meth.Blocks) || next != end {
		return false
	}
	info := e.loopInfoAt(h)
	if info == nil || info.Header != h || info.End != end {
		return false
	}
	head := e.meth.Blocks[h]
	if head == nil {
		return false
	}
	if r.lo != h || r.hi != end || r.body == nil {
		return false
	}
	// The loop exit block is the next block after the loop region. Require it
	// to exist for any edge that leaves the loop.
	exit := next
	if exit < 0 || exit > len(e.meth.Blocks) {
		return false
	}

	whileBody := (*region)(nil)
	var cond Expr
	isWhile := false
	ifNode := r.body
	if ifNode != nil && ifNode.kind == regionIf && ifNode.cond == h && ifNode.lo == h &&
		ifNode.then == nil && ifNode.els != nil && ifNode.join == exit &&
		head.Cond != nil && head.Target == exit && h+1 < len(e.meth.Blocks) &&
		ifNode.els.lo == h+1 {
		if !e.loopHeaderInline(head) {
			return false
		}
		if !e.loopExitEdgeTrivial(h, exit) {
			return false
		}
		// head.Cond is true when the jump to the loop exit is taken, so the
		// source-level loop condition is its negation.
		cond = negate(e.expr(head.Cond))
		whileBody = ifNode.els
		isWhile = true
	} else {
		// Infinite/body-guarded loop: the header block is owned by the body
		// region and emits its own condition as a normal conditional.
		if r.body.lo != h || r.body.hi != end || r.body.kind == regionOpaque {
			return false
		}
	}

	savedLoop := e.loop
	loopCtx := &irLoopCtx{info: info, header: h, exit: exit, parent: savedLoop, region: r}
	e.loop = loopCtx
	savedStmts := e.d.stmts
	e.d.stmts = nil
	var ok bool
	if isWhile {
		// The header condition's fallthrough edge enters the first body block.
		// If that block is itself a join or an inner loop header, its Phis
		// must be initialized on every iteration before the body runs.
		e.emitPhiWrites(head, e.meth.Blocks[h+1])
		ok = e.emitRegion(whileBody, h)
	} else {
		ok = e.emitRegion(r.body, h)
	}
	body := e.d.stmts
	e.d.stmts = savedStmts
	e.loop = savedLoop
	if !ok {
		return false
	}

	if isWhile {
		if f, ok := e.buildForLoop(h, cond, body); ok {
			e.d.emit(f)
		} else {
			e.d.emit(&While{Cond: cond, Body: body})
		}
		return true
	}
	e.d.emit(&While{Body: body})
	return true
}

// buildForLoop recognizes a canonical counting loop from the already emitted
// while condition and body. The trailing statements are the backedge Phi
// updates; the last statement that self-updates a condition variable is the
// counter update. Moving it (and any loop-carried Phi updates after it) into
// the post clause and the immediate preceding initializer into init produces a
// source-level For without re-parsing text. The transformation is declined for
// anything that does not prove this shape, leaving the While intact.
func (e *irEmitter) buildForLoop(h int, cond Expr, body []Stmt) (*For, bool) {
	bin, ok := cond.(*Bin)
	if !ok || !forCompareOp(bin.Op) {
		return nil, false
	}
	if hasLoopContinue(body) {
		return nil, false
	}
	if len(body) == 0 {
		return nil, false
	}
	header := e.meth.Blocks[h]
	if header == nil || len(header.Phis) == 0 {
		return nil, false
	}
	phiNames := map[string]bool{}
	for _, phi := range header.Phis {
		if phi == nil || phi.Acc || phi.Result == nil || phi.Result.name == "" {
			continue
		}
		phiNames[phi.Result.name] = true
	}
	if len(phiNames) == 0 {
		return nil, false
	}
	condVars := map[string]int{}
	addUses(bin, condVars)
	if len(condVars) == 0 {
		return nil, false
	}
	// Trailing backedge Phi writes are assignments to header Phi variables.
	tailStart := len(body)
	for tailStart > 0 {
		a, ok := body[tailStart-1].(*Assign)
		if !ok {
			break
		}
		tv, ok := a.Target.(*Var)
		if !ok || !phiNames[tv.Name] {
			break
		}
		tailStart--
	}
	if tailStart == len(body) {
		return nil, false
	}
	upd := -1
	loopVar := ""
	for i := len(body) - 1; i >= tailStart; i-- {
		a := body[i].(*Assign)
		tv := a.Target.(*Var)
		if _, inCond := condVars[tv.Name]; inCond && forExprUpdates(a.Value, tv.Name) {
			upd, loopVar = i, tv.Name
			break
		}
	}
	if upd < 0 {
		return nil, false
	}
	if forHasUpdate(body[:upd], loopVar) || irAssignsVar(body[upd+1:], loopVar) {
		return nil, false
	}
	post := append([]Stmt(nil), body[upd:]...)
	rest := body[:upd]

	var init []Stmt
	i := len(e.d.stmts) - 1
	for i >= 0 {
		if l, ok := e.d.stmts[i].(*Let); ok && l.Value == nil {
			i--
			continue
		}
		break
	}
	if i >= 0 {
		switch s := e.d.stmts[i].(type) {
		case *Let:
			if s.Name == loopVar && s.Value != nil {
				e.d.stmts[i] = &Let{Name: s.Name, Type: s.Type, Decl: true}
				init = []Stmt{&Assign{Target: varExpr(loopVar), Value: s.Value}}
			}
		case *Assign:
			if tv, ok := s.Target.(*Var); ok && tv.Name == loopVar {
				e.d.stmts = append(append([]Stmt(nil), e.d.stmts[:i]...), e.d.stmts[i+1:]...)
				init = []Stmt{s}
			}
		}
	}
	return &For{Init: init, Cond: cond, Post: post, Body: rest}, true
}

// irAssignsVar reports whether stmts contains an assignment to a bare variable
// with the given name.
func irAssignsVar(stmts []Stmt, name string) bool {
	found := false
	forEachStmt(stmts, func(s Stmt) {
		if found {
			return
		}
		if a, ok := s.(*Assign); ok {
			if tv, ok := a.Target.(*Var); ok && tv.Name == name {
				found = true
			}
		}
	})
	return found
}

// irInsnEmitsStmt mirrors irEmitter.insnNeedsStmt for materialization
// planning: an instruction emits a statement when it is effectful or when its
// result is materialized.
func irInsnEmitsStmt(in *irInsn) bool {
	if in == nil {
		return false
	}
	switch in.op {
	case irOpStoreProp, irOpStoreIndex, irOpStoreGlobal, irOpStoreModule,
		irOpLexStore, irOpThrow, irOpReturn, irOpEffect:
		return true
	}
	if in.effect {
		return true
	}
	return in.result != nil && in.result.materialize
}

// irOrderedLoopPhiSafe reports whether ordered value v can stay inline at its
// definition instead of being materialized. It is safe only when every use is
// a Phi use, every Phi edge carrying v is a natural-loop backedge, and v is
// defined in that backedge predecessor block with no statement-generating
// instruction after it on the path to the edge.
func irOrderedLoopPhiSafe(meth *irMethod, v *irValue, def *irInsn) bool {
	if meth == nil || v == nil || def == nil || len(v.Uses) == 0 {
		return false
	}
	for _, u := range v.Uses {
		if u == nil || u.op != irOpPhi {
			return false
		}
	}
	owner := -1
	for _, b := range meth.Blocks {
		for _, in := range b.Insns {
			if in == def {
				owner = b.Index
				break
			}
		}
		if owner >= 0 {
			break
		}
	}
	if owner < 0 || owner >= len(meth.Blocks) {
		return false
	}
	ownerBlock := meth.Blocks[owner]
	found := false
	for _, b := range meth.Blocks {
		info := meth.Loops[b.Index]
		if info == nil || info.Header != b.Index {
			continue
		}
		for _, phi := range b.Phis {
			has := false
			for _, incoming := range phi.Incoming {
				if incoming == v {
					has = true
					break
				}
			}
			if !has {
				continue
			}
			found = true
			for k, incoming := range phi.Incoming {
				if incoming != v {
					continue
				}
				if k >= len(b.Pred) {
					return false
				}
				pred := b.Pred[k].Index
				if !info.Backedges[pred] || pred != owner {
					return false
				}
			}
		}
	}
	if !found {
		return false
	}
	for _, other := range ownerBlock.Insns {
		if other == def || other.index <= def.index {
			continue
		}
		if irInsnEmitsStmt(other) {
			return false
		}
	}
	return true
}
