package decomp

// dead_store.go implements backward liveness analysis over the source AST and
// removes stores whose assigned value cannot be observed. It backs both the
// temporary store cleanup in reduceTemps and the source-local cleanup in
// dropDeadLocalStores.
//
// The analysis is deliberately conservative:
//
//   - names mentioned in opaque Raw/Protocol text, captured by an arrow, used
//     as a catch parameter or for-of binding are never candidates;
//   - methods with unstructured control flow (labels, gotos or raw statements)
//     are left untouched;
//   - try/catch/finally bodies protect every candidate read by a handler or
//     live after the try, because an exception can skip an overwriting store;
//   - loops solve a monotone liveness fixed point, so a store is dropped only
//     when the value is dead on the next iteration, on every exit and on the
//     loop condition;
//   - switch cases are walked in source order with fallthrough, break targets
//     after the switch, and continue targets the enclosing loop.
//
// A dead pure store is removed. A dead effectful store keeps its value as an
// expression statement at the same position, preserving evaluation order and
// throws. Removing the initializer of a declaration keeps a bare declaration
// while the name is still referenced.

import "slices"

type liveSet map[string]bool

func newLiveSet() liveSet { return make(liveSet) }

func cloneLiveSet(s liveSet) liveSet {
	out := make(liveSet, len(s))
	for k := range s {
		out[k] = true
	}
	return out
}

func unionLiveSets(parts ...liveSet) liveSet {
	out := newLiveSet()
	for _, p := range parts {
		for k := range p {
			out[k] = true
		}
	}
	return out
}

func unionLiveInto(dst liveSet, src liveSet) {
	for k := range src {
		dst[k] = true
	}
}

func liveSetsEqual(a, b liveSet) bool {
	if len(a) != len(b) {
		return false
	}
	for k := range a {
		if !b[k] {
			return false
		}
	}
	return true
}

type deadFlowCtx struct {
	breakLive    liveSet
	continueLive liveSet
	avoid        map[string]bool
}

type deadStoreAnalyzer struct {
	eligible    func(string) bool
	rawNames    map[string]bool
	captured    map[string]bool
	excluded    map[string]bool
	universe    liveSet
	createdBare map[*Let]bool
}

// dropDeadStores runs the liveness-based dead-store pass for every name
// accepted by eligible.
func dropDeadStores(stmts []Stmt, eligible func(string) bool) []Stmt {
	if len(stmts) == 0 || eligible == nil {
		return stmts
	}
	if deadStoresUnstructured(stmts) {
		return stmts
	}
	a := &deadStoreAnalyzer{
		eligible:    eligible,
		rawNames:    map[string]bool{},
		captured:    map[string]bool{},
		excluded:    map[string]bool{},
		universe:    newLiveSet(),
		createdBare: map[*Let]bool{},
	}
	for _, tok := range identTokens(cleanupOpaqueText(stmts)) {
		a.rawNames[tok] = true
	}
	collectArrowCaptures(stmts, a.captured)
	collectDeadStoreExclusions(stmts, a.excluded)
	collectDeadStoreUniverse(stmts, a)
	if len(a.universe) == 0 {
		return stmts
	}
	out, _ := a.eliminateList(stmts, newLiveSet(), deadFlowCtx{})
	return a.pruneCreatedBare(out)
}

func (a *deadStoreAnalyzer) candidate(name string) bool {
	if name == "" || !a.eligible(name) {
		return false
	}
	if a.excluded[name] || a.captured[name] || a.rawNames[name] {
		return false
	}
	return true
}

func (a *deadStoreAnalyzer) fullLive() liveSet {
	return cloneLiveSet(a.universe)
}

// deadStoresUnstructured reports whether the statement tree contains control
// flow the linear liveness walk cannot model. Arrows are separate functions
// and are handled through capture exclusion instead.
func deadStoresUnstructured(stmts []Stmt) bool {
	found := false
	forEachStmt(stmts, func(s Stmt) {
		switch s.(type) {
		case *Label, *Goto, *RawStmt:
			found = true
		}
	})
	return found
}

// collectDeadStoreExclusions marks names whose binding is written by control
// constructs rather than an Assign/Let the pass can rewrite.
func collectDeadStoreExclusions(stmts []Stmt, out map[string]bool) {
	var walkExpr func(Expr)
	walkExpr = func(e Expr) {
		switch x := e.(type) {
		case nil, *Const, *Var, *Raw:
		case *Prop:
			walkExpr(x.Obj)
		case *Index:
			walkExpr(x.Obj)
			walkExpr(x.Idx)
		case *Call:
			walkExpr(x.Callee)
			for _, a := range x.Args {
				walkExpr(a)
			}
		case *New:
			walkExpr(x.Callee)
			for _, a := range x.Args {
				walkExpr(a)
			}
		case *Bin:
			walkExpr(x.L)
			walkExpr(x.R)
		case *Un:
			walkExpr(x.X)
		case *Ternary:
			walkExpr(x.Cond)
			walkExpr(x.Then)
			walkExpr(x.Else)
		case *ObjectLit:
			for _, f := range x.Fields {
				walkExpr(f.Value)
			}
		case *ArrayLit:
			for _, el := range x.Elems {
				walkExpr(el)
			}
		case *Await:
			walkExpr(x.X)
		case *Cast:
			walkExpr(x.X)
		case *ProtocolExpr:
			// opaque; mentions already excluded
		case *Arrow:
			// Arrow-local bindings are not part of this function's flow.
		}
	}
	var walk func([]Stmt)
	walk = func(list []Stmt) {
		for _, s := range list {
			switch x := s.(type) {
			case *Let:
				walkExpr(x.Value)
			case *Assign:
				walkExpr(x.Target)
				walkExpr(x.Value)
			case *ExprStmt:
				walkExpr(x.Value)
			case *Return:
				walkExpr(x.Value)
			case *Throw:
				walkExpr(x.Value)
			case *If:
				walkExpr(x.Cond)
				walk(x.Then)
				walk(x.Else)
			case *While:
				walkExpr(x.Cond)
				walk(x.Body)
			case *DoWhile:
				walk(x.Body)
				walkExpr(x.Cond)
			case *For:
				walk(x.Init)
				walkExpr(x.Cond)
				walk(x.Post)
				walk(x.Body)
			case *ForOf:
				if x.Decl != "" {
					out[x.Decl] = true
				}
				walkExpr(x.Iterable)
				walk(x.Body)
			case *Switch:
				walkExpr(x.Discriminant)
				for i := range x.Cases {
					walkExpr(x.Cases[i].Value)
					walk(x.Cases[i].Body)
				}
			case *Try:
				walk(x.Body)
				for i := range x.Catches {
					if x.Catches[i].Param != "" {
						out[x.Catches[i].Param] = true
					}
					walk(x.Catches[i].Body)
				}
				walk(x.Finally)
			}
		}
	}
	walk(stmts)
}

// collectArrowCaptures records every identifier referenced inside an arrow
// body. A store to such a name could be observed through the closure, so the
// name is not eligible for dead-store removal.
func collectArrowCaptures(stmts []Stmt, out map[string]bool) {
	collect := func(e Expr) {
		switch x := e.(type) {
		case *Var:
			out[x.Name] = true
		case *Raw:
			for _, tok := range identTokens(x.Text) {
				out[tok] = true
			}
		case *ProtocolExpr:
			for _, tok := range identTokens(exprString(x)) {
				out[tok] = true
			}
		}
	}
	raw := func(text string) {
		for _, tok := range identTokens(text) {
			out[tok] = true
		}
	}
	walkBody(stmts, func(e Expr) {
		if a, ok := e.(*Arrow); ok {
			if a.Result != nil {
				walkBody([]Stmt{&ExprStmt{Value: a.Result}}, collect, raw)
			}
			walkBody(a.Body, collect, raw)
		}
	}, nil)
}

// collectDeadStoreUniverse gathers every candidate name that appears in the
// tree; RawStmt uses it as a conservative all-live set.
func collectDeadStoreUniverse(stmts []Stmt, a *deadStoreAnalyzer) {
	var walkExpr func(Expr)
	walkExpr = func(e Expr) {
		switch x := e.(type) {
		case nil, *Const, *Raw, *ProtocolExpr, *Arrow:
		case *Var:
			if a.candidate(x.Name) {
				a.universe[x.Name] = true
			}
		case *Prop:
			walkExpr(x.Obj)
		case *Index:
			walkExpr(x.Obj)
			walkExpr(x.Idx)
		case *Call:
			walkExpr(x.Callee)
			for _, arg := range x.Args {
				walkExpr(arg)
			}
		case *New:
			walkExpr(x.Callee)
			for _, arg := range x.Args {
				walkExpr(arg)
			}
		case *Bin:
			walkExpr(x.L)
			walkExpr(x.R)
		case *Un:
			walkExpr(x.X)
		case *Ternary:
			walkExpr(x.Cond)
			walkExpr(x.Then)
			walkExpr(x.Else)
		case *ObjectLit:
			for _, f := range x.Fields {
				walkExpr(f.Value)
			}
		case *ArrayLit:
			for _, el := range x.Elems {
				walkExpr(el)
			}
		case *Await:
			walkExpr(x.X)
		case *Cast:
			walkExpr(x.X)
		}
	}
	var walk func([]Stmt)
	walk = func(list []Stmt) {
		for _, s := range list {
			switch x := s.(type) {
			case *Let:
				if x.Name != "" && a.candidate(x.Name) {
					a.universe[x.Name] = true
				}
				walkExpr(x.Value)
			case *Assign:
				if v, ok := x.Target.(*Var); ok && a.candidate(v.Name) {
					a.universe[v.Name] = true
				}
				walkExpr(x.Target)
				walkExpr(x.Value)
			case *ExprStmt:
				walkExpr(x.Value)
			case *Return:
				walkExpr(x.Value)
			case *Throw:
				walkExpr(x.Value)
			case *If:
				walkExpr(x.Cond)
				walk(x.Then)
				walk(x.Else)
			case *While:
				walkExpr(x.Cond)
				walk(x.Body)
			case *DoWhile:
				walk(x.Body)
				walkExpr(x.Cond)
			case *For:
				walk(x.Init)
				walkExpr(x.Cond)
				walk(x.Post)
				walk(x.Body)
			case *ForOf:
				walkExpr(x.Iterable)
				walk(x.Body)
			case *Switch:
				walkExpr(x.Discriminant)
				for i := range x.Cases {
					walkExpr(x.Cases[i].Value)
					walk(x.Cases[i].Body)
				}
			case *Try:
				walk(x.Body)
				for i := range x.Catches {
					walk(x.Catches[i].Body)
				}
				walk(x.Finally)
			}
		}
	}
	walk(stmts)
}

// addExprReads adds the candidate variables read while evaluating e.
func (a *deadStoreAnalyzer) addExprReads(e Expr, out liveSet) {
	switch x := e.(type) {
	case nil, *Const, *Raw, *ProtocolExpr:
	case *Var:
		if a.candidate(x.Name) {
			out[x.Name] = true
		}
	case *Prop:
		a.addExprReads(x.Obj, out)
	case *Index:
		a.addExprReads(x.Obj, out)
		a.addExprReads(x.Idx, out)
	case *Call:
		a.addExprReads(x.Callee, out)
		for _, arg := range x.Args {
			a.addExprReads(arg, out)
		}
	case *New:
		a.addExprReads(x.Callee, out)
		for _, arg := range x.Args {
			a.addExprReads(arg, out)
		}
	case *Bin:
		a.addExprReads(x.L, out)
		a.addExprReads(x.R, out)
	case *Un:
		a.addExprReads(x.X, out)
	case *Ternary:
		a.addExprReads(x.Cond, out)
		a.addExprReads(x.Then, out)
		a.addExprReads(x.Else, out)
	case *ObjectLit:
		for _, f := range x.Fields {
			a.addExprReads(f.Value, out)
		}
	case *ArrayLit:
		for _, el := range x.Elems {
			a.addExprReads(el, out)
		}
	case *Await:
		a.addExprReads(x.X, out)
	case *Cast:
		a.addExprReads(x.X, out)
	case *Arrow:
		// Captured names are excluded; the arrow body runs later.
	}
}

func (a *deadStoreAnalyzer) exprReads(e Expr) liveSet {
	out := newLiveSet()
	a.addExprReads(e, out)
	return out
}

// addAllReadsStmts adds every candidate read in the statement tree without
// accounting for kills. Try/catch protection uses it to find every name a
// handler or finalizer may observe.
func (a *deadStoreAnalyzer) addAllReadsStmts(stmts []Stmt, out liveSet) {
	for _, s := range stmts {
		switch x := s.(type) {
		case *Let:
			a.addExprReads(x.Value, out)
		case *Assign:
			a.addExprReads(x.Target, out)
			a.addExprReads(x.Value, out)
		case *ExprStmt:
			a.addExprReads(x.Value, out)
		case *Return:
			a.addExprReads(x.Value, out)
		case *Throw:
			a.addExprReads(x.Value, out)
		case *If:
			a.addExprReads(x.Cond, out)
			a.addAllReadsStmts(x.Then, out)
			a.addAllReadsStmts(x.Else, out)
		case *While:
			a.addExprReads(x.Cond, out)
			a.addAllReadsStmts(x.Body, out)
		case *DoWhile:
			a.addAllReadsStmts(x.Body, out)
			a.addExprReads(x.Cond, out)
		case *For:
			a.addAllReadsStmts(x.Init, out)
			a.addExprReads(x.Cond, out)
			a.addAllReadsStmts(x.Post, out)
			a.addAllReadsStmts(x.Body, out)
		case *ForOf:
			a.addExprReads(x.Iterable, out)
			a.addAllReadsStmts(x.Body, out)
		case *Switch:
			a.addExprReads(x.Discriminant, out)
			for i := range x.Cases {
				a.addExprReads(x.Cases[i].Value, out)
				a.addAllReadsStmts(x.Cases[i].Body, out)
			}
		case *Try:
			a.addAllReadsStmts(x.Body, out)
			for i := range x.Catches {
				a.addAllReadsStmts(x.Catches[i].Body, out)
			}
			a.addAllReadsStmts(x.Finally, out)
		}
	}
}

func (a *deadStoreAnalyzer) readsStmts(stmts []Stmt) liveSet {
	out := newLiveSet()
	a.addAllReadsStmts(stmts, out)
	return out
}

func (a *deadStoreAnalyzer) maxIterations() int {
	if n := len(a.universe) + 2; n > 4 {
		return n
	}
	return 4
}

// liveInStmt is the backward transfer function without elimination.
func (a *deadStoreAnalyzer) liveInStmt(s Stmt, live liveSet, ctx deadFlowCtx) liveSet {
	switch x := s.(type) {
	case *Comment:
		return cloneLiveSet(live)
	case *RawStmt:
		return unionLiveSets(live, a.fullLive())
	case *Label, *Goto:
		return a.fullLive()
	case *Break:
		if ctx.breakLive == nil {
			return a.fullLive()
		}
		return cloneLiveSet(ctx.breakLive)
	case *Continue:
		if ctx.continueLive == nil {
			return a.fullLive()
		}
		return cloneLiveSet(ctx.continueLive)
	case *Let:
		out := cloneLiveSet(live)
		if x.Name != "" && a.candidate(x.Name) {
			delete(out, x.Name)
		}
		a.addExprReads(x.Value, out)
		return out
	case *Assign:
		out := cloneLiveSet(live)
		if target, ok := x.Target.(*Var); ok {
			if a.candidate(target.Name) {
				delete(out, target.Name)
			}
		} else {
			a.addExprReads(x.Target, out)
		}
		a.addExprReads(x.Value, out)
		return out
	case *ExprStmt:
		out := cloneLiveSet(live)
		a.addExprReads(x.Value, out)
		return out
	case *Return, *Throw:
		var value Expr
		if r, ok := s.(*Return); ok {
			value = r.Value
		} else {
			value = s.(*Throw).Value
		}
		return a.exprReads(value)
	case *If:
		thenIn := a.liveInList(x.Then, live, ctx)
		elseIn := a.liveInList(x.Else, live, ctx)
		out := unionLiveSets(thenIn, elseIn)
		a.addExprReads(x.Cond, out)
		return out
	case *While:
		return a.whileLiveIn(x, live, ctx)
	case *DoWhile:
		return a.doWhileLiveIn(x, live, ctx)
	case *For:
		return a.forLiveIn(x, live, ctx)
	case *ForOf:
		return a.forOfLiveIn(x, live, ctx)
	case *Switch:
		out, _ := a.switchLiveIn(x, live, ctx)
		return out
	case *Try:
		return a.tryLiveIn(x, live, ctx)
	}
	return cloneLiveSet(live)
}

// switchLiveIn computes the live-in set of a switch statement and the live-in
// set of every case body. Case bodies execute in source order and fall through
// into the next case body when they complete normally, so both liveness and
// elimination walk cases backwards. Case labels are evaluated in order until
// one matches, so every case value read is conservatively live at entry; a
// switch without a default can also fall through to after the switch, so the
// outgoing set is included.
func (a *deadStoreAnalyzer) switchLiveIn(x *Switch, liveOut liveSet, ctx deadFlowCtx) (liveSet, []liveSet) {
	caseCtx := ctx
	caseCtx.breakLive = cloneLiveSet(liveOut)
	caseIn := make([]liveSet, len(x.Cases))
	nextOut := cloneLiveSet(liveOut)
	for i := len(x.Cases) - 1; i >= 0; i-- {
		in := a.liveInList(x.Cases[i].Body, nextOut, caseCtx)
		caseIn[i] = in
		nextOut = cloneLiveSet(in)
	}
	before := cloneLiveSet(liveOut)
	a.addExprReads(x.Discriminant, before)
	for i := range x.Cases {
		a.addExprReads(x.Cases[i].Value, before)
		unionLiveInto(before, caseIn[i])
	}
	return before, caseIn
}

func (a *deadStoreAnalyzer) liveInList(stmts []Stmt, liveOut liveSet, ctx deadFlowCtx) liveSet {
	live := cloneLiveSet(liveOut)
	for _, stmt := range slices.Backward(stmts) {
		live = a.liveInStmt(stmt, live, ctx)
	}
	return live
}

func (a *deadStoreAnalyzer) whileLiveIn(x *While, liveOut liveSet, ctx deadFlowCtx) liveSet {
	condReads := a.exprReads(x.Cond)
	live := unionLiveSets(condReads, liveOut)
	for range a.maxIterations() {
		bodyCtx := ctx
		bodyCtx.breakLive = cloneLiveSet(liveOut)
		bodyCtx.continueLive = cloneLiveSet(live)
		bodyIn := a.liveInList(x.Body, live, bodyCtx)
		next := unionLiveSets(condReads, liveOut, bodyIn)
		if liveSetsEqual(next, live) {
			return live
		}
		live = next
	}
	return a.fullLive()
}

func (a *deadStoreAnalyzer) doWhileLiveIn(x *DoWhile, liveOut liveSet, ctx deadFlowCtx) liveSet {
	condReads := a.exprReads(x.Cond)
	atCond := unionLiveSets(condReads, liveOut)
	var bodyIn liveSet
	for range a.maxIterations() {
		bodyCtx := ctx
		bodyCtx.breakLive = cloneLiveSet(liveOut)
		bodyCtx.continueLive = cloneLiveSet(atCond)
		bodyIn = a.liveInList(x.Body, atCond, bodyCtx)
		next := unionLiveSets(condReads, liveOut, bodyIn)
		if liveSetsEqual(next, atCond) {
			return bodyIn
		}
		atCond = next
	}
	return a.fullLive()
}

func (a *deadStoreAnalyzer) forLiveIn(x *For, liveOut liveSet, ctx deadFlowCtx) liveSet {
	condReads := a.exprReads(x.Cond)
	atCond := unionLiveSets(condReads, liveOut)
	var postIn liveSet
	for range a.maxIterations() {
		postIn = a.liveInList(x.Post, atCond, ctx)
		bodyCtx := ctx
		bodyCtx.breakLive = cloneLiveSet(liveOut)
		bodyCtx.continueLive = cloneLiveSet(postIn)
		bodyIn := a.liveInList(x.Body, postIn, bodyCtx)
		next := unionLiveSets(condReads, liveOut, bodyIn)
		if liveSetsEqual(next, atCond) {
			return a.liveInList(x.Init, atCond, ctx)
		}
		atCond = next
	}
	return a.fullLive()
}

func (a *deadStoreAnalyzer) forOfLiveIn(x *ForOf, liveOut liveSet, ctx deadFlowCtx) liveSet {
	iterReads := a.exprReads(x.Iterable)
	header := cloneLiveSet(liveOut)
	var bodyIn liveSet
	for range a.maxIterations() {
		bodyCtx := ctx
		bodyCtx.breakLive = cloneLiveSet(liveOut)
		bodyCtx.continueLive = cloneLiveSet(header)
		bodyIn = a.liveInList(x.Body, header, bodyCtx)
		next := unionLiveSets(liveOut, bodyIn)
		if liveSetsEqual(next, header) {
			return unionLiveSets(iterReads, header)
		}
		header = next
	}
	return a.fullLive()
}

func (a *deadStoreAnalyzer) tryLiveIn(x *Try, live liveSet, ctx deadFlowCtx) liveSet {
	catchReads := newLiveSet()
	for i := range x.Catches {
		a.addAllReadsStmts(x.Catches[i].Body, catchReads)
	}
	finallyReads := a.readsStmts(x.Finally)
	bodyOut := unionLiveSets(live, catchReads, finallyReads)
	bodyIn := a.liveInList(x.Body, bodyOut, ctx)
	catchOut := unionLiveSets(live, finallyReads)
	catchIn := newLiveSet()
	for i := range x.Catches {
		unionLiveInto(catchIn, a.liveInList(x.Catches[i].Body, catchOut, ctx))
	}
	finallyIn := a.liveInList(x.Finally, live, ctx)
	return unionLiveSets(live, bodyIn, catchIn, catchReads, finallyReads, finallyIn)
}

// eliminateStmt rewrites one statement and returns the replacement sequence
// plus the live set before it.
func (a *deadStoreAnalyzer) eliminateStmt(s Stmt, live liveSet, ctx deadFlowCtx) ([]Stmt, liveSet) {
	switch x := s.(type) {
	case *Let:
		if x.Value != nil && x.Name != "" && a.candidate(x.Name) {
			return a.eliminateStore(s, x.Name, x.Value, x.Type, x.Decl, live, ctx)
		}
		return []Stmt{s}, a.liveInStmt(s, live, ctx)
	case *Assign:
		if target, ok := x.Target.(*Var); ok && a.candidate(target.Name) {
			return a.eliminateStore(s, target.Name, x.Value, "", false, live, ctx)
		}
		return []Stmt{s}, a.liveInStmt(s, live, ctx)
	case *If:
		thenRepl, thenIn := a.eliminateList(x.Then, live, ctx)
		elseRepl, elseIn := a.eliminateList(x.Else, live, ctx)
		x.Then = thenRepl
		x.Else = elseRepl
		before := unionLiveSets(thenIn, elseIn)
		a.addExprReads(x.Cond, before)
		return []Stmt{x}, before
	case *While:
		loopLive := a.whileLiveIn(x, live, ctx)
		bodyCtx := ctx
		bodyCtx.breakLive = cloneLiveSet(live)
		bodyCtx.continueLive = cloneLiveSet(loopLive)
		bodyRepl, _ := a.eliminateList(x.Body, loopLive, bodyCtx)
		x.Body = bodyRepl
		bodyIn := a.liveInList(x.Body, loopLive, bodyCtx)
		before := unionLiveSets(a.exprReads(x.Cond), live, bodyIn)
		return []Stmt{x}, before
	case *DoWhile:
		atCond := unionLiveSets(a.exprReads(x.Cond), live, a.doWhileLiveIn(x, live, ctx))
		bodyCtx := ctx
		bodyCtx.breakLive = cloneLiveSet(live)
		bodyCtx.continueLive = cloneLiveSet(atCond)
		bodyRepl, _ := a.eliminateList(x.Body, atCond, bodyCtx)
		x.Body = bodyRepl
		return []Stmt{x}, a.liveInList(x.Body, atCond, bodyCtx)
	case *For:
		atCond := a.forCondLive(x, live, ctx)
		postRepl, postInActual := a.eliminateList(x.Post, atCond, ctx)
		x.Post = postRepl
		bodyCtx := ctx
		bodyCtx.breakLive = cloneLiveSet(live)
		bodyCtx.continueLive = cloneLiveSet(postInActual)
		bodyRepl, _ := a.eliminateList(x.Body, postInActual, bodyCtx)
		x.Body = bodyRepl
		initRepl, initIn := a.eliminateList(x.Init, atCond, ctx)
		x.Init = initRepl
		return []Stmt{x}, initIn
	case *ForOf:
		iterReads := a.exprReads(x.Iterable)
		header := a.forOfHeaderLive(x, live, ctx)
		bodyCtx := ctx
		bodyCtx.breakLive = cloneLiveSet(live)
		bodyCtx.continueLive = cloneLiveSet(header)
		bodyRepl, _ := a.eliminateList(x.Body, header, bodyCtx)
		x.Body = bodyRepl
		bodyIn := a.liveInList(x.Body, header, bodyCtx)
		return []Stmt{x}, unionLiveSets(iterReads, live, bodyIn)
	case *Switch:
		return a.eliminateSwitch(x, live, ctx)
	case *Try:
		return a.eliminateTry(x, live, ctx)
	default:
		return []Stmt{s}, a.liveInStmt(s, live, ctx)
	}
}

// forCondLive returns the converged live-at-condition set for a for loop.
func (a *deadStoreAnalyzer) forCondLive(x *For, liveOut liveSet, ctx deadFlowCtx) liveSet {
	condReads := a.exprReads(x.Cond)
	atCond := unionLiveSets(condReads, liveOut)
	for range a.maxIterations() {
		postIn := a.liveInList(x.Post, atCond, ctx)
		bodyCtx := ctx
		bodyCtx.breakLive = cloneLiveSet(liveOut)
		bodyCtx.continueLive = cloneLiveSet(postIn)
		bodyIn := a.liveInList(x.Body, postIn, bodyCtx)
		next := unionLiveSets(condReads, liveOut, bodyIn)
		if liveSetsEqual(next, atCond) {
			return atCond
		}
		atCond = next
	}
	return a.fullLive()
}

// forOfHeaderLive returns the converged live set at the for-of header.
func (a *deadStoreAnalyzer) forOfHeaderLive(x *ForOf, liveOut liveSet, ctx deadFlowCtx) liveSet {
	header := cloneLiveSet(liveOut)
	for range a.maxIterations() {
		bodyCtx := ctx
		bodyCtx.breakLive = cloneLiveSet(liveOut)
		bodyCtx.continueLive = cloneLiveSet(header)
		bodyIn := a.liveInList(x.Body, header, bodyCtx)
		next := unionLiveSets(liveOut, bodyIn)
		if liveSetsEqual(next, header) {
			return header
		}
		header = next
	}
	return a.fullLive()
}

func (a *deadStoreAnalyzer) eliminateStore(s Stmt, name string, value Expr, typ string, decl bool, live liveSet, ctx deadFlowCtx) ([]Stmt, liveSet) {
	liveName := live[name]
	avoid := ctx.avoid[name]
	if liveName || avoid {
		out := cloneLiveSet(live)
		delete(out, name)
		a.addExprReads(value, out)
		return []Stmt{s}, out
	}
	// The value of the store is unobservable on every path. Preserve any
	// effect or throw by keeping the evaluation as a statement in place.
	if tempSafe(value) || tempDeadLiteralSafe(value) {
		if decl {
			bare := &Let{Name: name, Type: typ, Decl: true}
			a.createdBare[bare] = true
			return []Stmt{bare}, cloneLiveSet(live)
		}
		return nil, cloneLiveSet(live)
	}
	if tempDeadExprStmt(value) {
		stmt := &ExprStmt{Value: value}
		out := cloneLiveSet(live)
		a.addExprReads(value, out)
		if decl {
			bare := &Let{Name: name, Type: typ, Decl: true}
			a.createdBare[bare] = true
			return []Stmt{bare, stmt}, out
		}
		return []Stmt{stmt}, out
	}
	// Identity-bearing literals and other values that cannot be written as a
	// standalone statement keep their binding.
	out := cloneLiveSet(live)
	delete(out, name)
	a.addExprReads(value, out)
	return []Stmt{s}, out
}

// eliminateSwitch eliminates dead stores inside the switch cases while
// preserving source-order fallthrough. A break inside a case targets the
// statement after the switch, and continue keeps the enclosing loop target.
func (a *deadStoreAnalyzer) eliminateSwitch(x *Switch, liveOut liveSet, ctx deadFlowCtx) ([]Stmt, liveSet) {
	caseCtx := ctx
	caseCtx.breakLive = cloneLiveSet(liveOut)
	caseIn := make([]liveSet, len(x.Cases))
	nextOut := cloneLiveSet(liveOut)
	for i := len(x.Cases) - 1; i >= 0; i-- {
		repl, before := a.eliminateList(x.Cases[i].Body, nextOut, caseCtx)
		x.Cases[i].Body = repl
		caseIn[i] = before
		nextOut = cloneLiveSet(before)
	}
	before := cloneLiveSet(liveOut)
	a.addExprReads(x.Discriminant, before)
	for i := range x.Cases {
		a.addExprReads(x.Cases[i].Value, before)
		unionLiveInto(before, caseIn[i])
	}
	return []Stmt{x}, before
}

func (a *deadStoreAnalyzer) eliminateTry(x *Try, live liveSet, ctx deadFlowCtx) ([]Stmt, liveSet) {
	catchReads := newLiveSet()
	for i := range x.Catches {
		a.addAllReadsStmts(x.Catches[i].Body, catchReads)
	}
	finallyReads := a.readsStmts(x.Finally)
	bodyAvoid := unionAvoid(ctx.avoid, live, catchReads, finallyReads)
	bodyCtx := ctx
	bodyCtx.avoid = bodyAvoid
	bodyOut := unionLiveSets(live, catchReads, finallyReads)
	bodyRepl, _ := a.eliminateList(x.Body, bodyOut, bodyCtx)
	x.Body = bodyRepl

	catchOut := unionLiveSets(live, finallyReads)
	catchCtx := ctx
	catchCtx.avoid = unionAvoid(ctx.avoid, finallyReads)
	for i := range x.Catches {
		repl, _ := a.eliminateList(x.Catches[i].Body, catchOut, catchCtx)
		x.Catches[i].Body = repl
	}
	finallyRepl, _ := a.eliminateList(x.Finally, live, ctx)
	x.Finally = finallyRepl
	return []Stmt{x}, a.tryLiveIn(x, live, ctx)
}

func unionAvoid(base map[string]bool, sets ...liveSet) map[string]bool {
	out := make(map[string]bool, len(base))
	for k := range base {
		out[k] = true
	}
	for _, s := range sets {
		for k := range s {
			out[k] = true
		}
	}
	return out
}

func (a *deadStoreAnalyzer) eliminateList(stmts []Stmt, liveOut liveSet, ctx deadFlowCtx) ([]Stmt, liveSet) {
	repls := make([][]Stmt, len(stmts))
	live := cloneLiveSet(liveOut)
	for i := len(stmts) - 1; i >= 0; i-- {
		repl, before := a.eliminateStmt(stmts[i], live, ctx)
		repls[i] = repl
		live = before
	}
	out := make([]Stmt, 0, len(stmts))
	for i := range stmts {
		out = append(out, repls[i]...)
	}
	return out, live
}

// pruneCreatedBare removes bare declarations introduced by dead-store
// replacement when no remaining statement references the name.
func (a *deadStoreAnalyzer) pruneCreatedBare(stmts []Stmt) []Stmt {
	if len(a.createdBare) == 0 {
		return stmts
	}
	counts := map[string]int{}
	a.countNames(stmts, counts)
	drop := map[*Let]bool{}
	for l := range a.createdBare {
		if counts[l.Name] == 0 {
			drop[l] = true
		}
	}
	if len(drop) > 0 {
		return pruneMarkedLets(stmts, drop)
	}
	return stmts
}

func (a *deadStoreAnalyzer) countNames(stmts []Stmt, counts map[string]int) {
	var walkExpr func(Expr)
	walkExpr = func(e Expr) {
		switch x := e.(type) {
		case nil, *Const, *Raw, *ProtocolExpr, *Arrow:
		case *Var:
			counts[x.Name]++
		case *Prop:
			walkExpr(x.Obj)
		case *Index:
			walkExpr(x.Obj)
			walkExpr(x.Idx)
		case *Call:
			walkExpr(x.Callee)
			for _, arg := range x.Args {
				walkExpr(arg)
			}
		case *New:
			walkExpr(x.Callee)
			for _, arg := range x.Args {
				walkExpr(arg)
			}
		case *Bin:
			walkExpr(x.L)
			walkExpr(x.R)
		case *Un:
			walkExpr(x.X)
		case *Ternary:
			walkExpr(x.Cond)
			walkExpr(x.Then)
			walkExpr(x.Else)
		case *ObjectLit:
			for _, f := range x.Fields {
				walkExpr(f.Value)
			}
		case *ArrayLit:
			for _, el := range x.Elems {
				walkExpr(el)
			}
		case *Await:
			walkExpr(x.X)
		case *Cast:
			walkExpr(x.X)
		}
	}
	var walk func([]Stmt)
	walk = func(list []Stmt) {
		for _, s := range list {
			switch x := s.(type) {
			case *Let:
				if !a.createdBare[x] {
					counts[x.Name]++
				}
				walkExpr(x.Value)
			case *Assign:
				if v, ok := x.Target.(*Var); ok {
					counts[v.Name]++
				} else {
					walkExpr(x.Target)
				}
				walkExpr(x.Value)
			case *ExprStmt:
				walkExpr(x.Value)
			case *Return:
				walkExpr(x.Value)
			case *Throw:
				walkExpr(x.Value)
			case *If:
				walkExpr(x.Cond)
				walk(x.Then)
				walk(x.Else)
			case *While:
				walkExpr(x.Cond)
				walk(x.Body)
			case *DoWhile:
				walk(x.Body)
				walkExpr(x.Cond)
			case *For:
				walk(x.Init)
				walkExpr(x.Cond)
				walk(x.Post)
				walk(x.Body)
			case *ForOf:
				if x.Decl != "" {
					counts[x.Decl]++
				}
				walkExpr(x.Iterable)
				walk(x.Body)
			case *Switch:
				walkExpr(x.Discriminant)
				for i := range x.Cases {
					walkExpr(x.Cases[i].Value)
					walk(x.Cases[i].Body)
				}
			case *Try:
				walk(x.Body)
				for i := range x.Catches {
					walk(x.Catches[i].Body)
				}
				walk(x.Finally)
			}
		}
	}
	walk(stmts)
}

func pruneMarkedLets(stmts []Stmt, drop map[*Let]bool) []Stmt {
	out := make([]Stmt, 0, len(stmts))
	for _, s := range stmts {
		switch x := s.(type) {
		case *Let:
			if drop[x] {
				continue
			}
		case *If:
			x.Then = pruneMarkedLets(x.Then, drop)
			x.Else = pruneMarkedLets(x.Else, drop)
		case *While:
			x.Body = pruneMarkedLets(x.Body, drop)
		case *DoWhile:
			x.Body = pruneMarkedLets(x.Body, drop)
		case *For:
			x.Init = pruneMarkedLets(x.Init, drop)
			x.Post = pruneMarkedLets(x.Post, drop)
			x.Body = pruneMarkedLets(x.Body, drop)
		case *ForOf:
			x.Body = pruneMarkedLets(x.Body, drop)
		case *Switch:
			for i := range x.Cases {
				x.Cases[i].Body = pruneMarkedLets(x.Cases[i].Body, drop)
			}
		case *Try:
			x.Body = pruneMarkedLets(x.Body, drop)
			for i := range x.Catches {
				x.Catches[i].Body = pruneMarkedLets(x.Catches[i].Body, drop)
			}
			x.Finally = pruneMarkedLets(x.Finally, drop)
		}
		out = append(out, s)
	}
	return out
}
