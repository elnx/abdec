package decomp

import "strings"

// deadValueReduce removes compiler temporary bindings whose stored value can
// never be observed.
//
// The pass runs after tempFreshen, which rewrites the tree and leaves the use
// summary collected by tempCollect stale. It therefore recomputes the summary
// once and then walks the tree bottom-up: nested statement lists are reduced
// before their parent so the load counts the parent sees exclude bindings that
// the children already removed.
//
// Two shapes are handled for a temporary that is stored exactly once:
//
//   - never loaded and pure: the binding is dropped;
//   - never loaded but effectful: the binding becomes an expression statement,
//     which keeps the evaluation order, the calls and any throw.
//
// A copy of a plain variable with exactly one load is propagated instead: the
// load is replaced by the source variable and the binding is dropped. The
// search for the load is deliberately local and stops at any control-flow
// statement, label, goto, raw statement or terminator, and it refuses to
// propagate when the source is reassigned first.
func deadValueReduce(stmts []Stmt) []Stmt {
	if len(stmts) == 0 {
		return stmts
	}
	stmts = dropDeadStores(stmts, tempName)
	stats := make(map[string]*tempInfo)
	var opaque strings.Builder
	tempCollect(stmts, stats, &opaque)
	return deadValueList(stmts, stats, opaque.String())
}

// deadValueList reduces nested statement lists and then the list itself, so
// the summary stays consistent while the parent is processed.
func deadValueList(stmts []Stmt, stats map[string]*tempInfo, raw string) []Stmt {
	for _, s := range stmts {
		switch x := s.(type) {
		case *If:
			x.Then = deadValueList(x.Then, stats, raw)
			x.Else = deadValueList(x.Else, stats, raw)
		case *While:
			x.Body = deadValueList(x.Body, stats, raw)
		case *DoWhile:
			x.Body = deadValueList(x.Body, stats, raw)
		case *For:
			x.Init = deadValueList(x.Init, stats, raw)
			x.Post = deadValueList(x.Post, stats, raw)
			x.Body = deadValueList(x.Body, stats, raw)
		case *ForOf:
			x.Body = deadValueList(x.Body, stats, raw)
		case *Switch:
			for i := range x.Cases {
				x.Cases[i].Body = deadValueList(x.Cases[i].Body, stats, raw)
			}
		case *Try:
			x.Body = deadValueList(x.Body, stats, raw)
			for i := range x.Catches {
				x.Catches[i].Body = deadValueList(x.Catches[i].Body, stats, raw)
			}
			x.Finally = deadValueList(x.Finally, stats, raw)
		}
	}
	for i := 0; i < len(stmts); {
		if next, ok := deadValueStore(stmts, i, stats, raw); ok {
			if len(next) < len(stmts) {
				// Dropping the value lowered the load count of the
				// temporaries it read, which may be bound earlier in the
				// list. Rescan so their bindings collapse in the same walk;
				// every drop removes a statement, so this terminates.
				stmts = next
				i = 0
				continue
			}
			stmts = next
			continue
		}
		if next, ok := deadValueAlias(stmts, i, stats, raw); ok {
			stmts = next
			continue
		}
		i++
	}
	return stmts
}

// deadValueStore rewrites one temporary store that is never loaded. A pure
// value is dropped because evaluating it cannot be observed; an effectful
// value keeps its evaluation as an expression statement in place of the
// binding, which preserves both evaluation order and any throw.
func deadValueStore(stmts []Stmt, i int, stats map[string]*tempInfo, raw string) ([]Stmt, bool) {
	name, value, ok := deadValueBinding(stmts[i])
	if !ok {
		return stmts, false
	}
	info := stats[name]
	if info == nil || info.loads != 0 || mentionsIdent(raw, name) {
		return stmts, false
	}
	// A temporary that is never read can have any number of stores: each
	// store is independently dead and only its evaluation effect must stay.
	if tempSafe(value) || tempDeadLiteralSafe(value) {
		info.loads, info.stores = 0, 0
		deadValueDropLoads(stats, value)
		return append(stmts[:i], stmts[i+1:]...), true
	}
	switch value.(type) {
	case *ObjectLit, *ArrayLit:
		// An identity-bearing literal is not a statement on its own, so the
		// binding stays. Its fields keep their original evaluation order.
		return stmts, false
	}
	if !tempDeadExprStmt(value) {
		return stmts, false
	}
	info.loads = 0
	if info.stores > 0 {
		info.stores--
	}
	stmts[i] = &ExprStmt{Value: value}
	return stmts, true
}

// tempDeadLiteralSafe reports whether an object or array literal is a pure
// allocation whose evaluation cannot throw or call user code.
func tempDeadLiteralSafe(e Expr) bool {
	switch x := e.(type) {
	case *ObjectLit:
		for _, f := range x.Fields {
			if !tempSafe(f.Value) && !tempDeadLiteralSafe(f.Value) {
				return false
			}
		}
		return true
	case *ArrayLit:
		for i := range x.Elems {
			if i < len(x.Spread) && x.Spread[i] {
				return false
			}
			if !tempSafe(x.Elems[i]) && !tempDeadLiteralSafe(x.Elems[i]) {
				return false
			}
		}
		return true
	case *Cast:
		return tempSafe(x.X) || tempDeadLiteralSafe(x.X)
	}
	return false
}

// tempDeadExprStmt reports whether an effectful value can be preserved as a
// standalone expression statement when its temporary binding is removed.
func tempDeadExprStmt(e Expr) bool {
	switch x := e.(type) {
	case *Call, *New, *Await, *Prop, *Index, *Bin, *Ternary, *Raw, *ProtocolExpr:
		return true
	case *Un:
		return true
	case *Cast:
		return tempDeadExprStmt(x.X)
	}
	return false
}

// deadValueAlias propagates a temporary that copies a plain variable into its
// single load. Reading a variable has no effect, so the only hazard is a
// reassignment of the source between the binding and the load; the search
// stops at anything that could hide such a write or change control flow. Uses
// in a short-circuit operand or ternary arm are refused as well: moving the
// read there would make it conditional.
func deadValueAlias(stmts []Stmt, i int, stats map[string]*tempInfo, raw string) ([]Stmt, bool) {
	name, value, ok := deadValueBinding(stmts[i])
	if !ok {
		return stmts, false
	}
	src, ok := value.(*Var)
	if !ok || src.Name == name {
		return stmts, false
	}
	info := stats[name]
	if info == nil || info.loads != 1 || info.stores != 1 || mentionsIdent(raw, name) {
		return stmts, false
	}
	for j := i + 1; j < len(stmts); j++ {
		s := stmts[j]
		if !deadValueCopyBarrier(s) {
			return stmts, false
		}
		uses := deadValueLoads(s, name)
		if uses == 0 {
			if deadValueWrites(s, src.Name) {
				return stmts, false
			}
			continue
		}
		if uses != 1 || deadValueWrites(s, src.Name) || deadValueConditionalUse(s, name) {
			return stmts, false
		}
		stmts[j] = substStmt(s, name, varExpr(src.Name))
		info.loads, info.stores = 0, 0
		return append(stmts[:i], stmts[i+1:]...), true
	}
	return stmts, false
}

// deadValueBinding returns the temporary name and value of a declaration or a
// bare-variable assignment.
func deadValueBinding(s Stmt) (string, Expr, bool) {
	switch x := s.(type) {
	case *Let:
		if tempName(x.Name) {
			return x.Name, x.Value, true
		}
	case *Assign:
		if v, ok := x.Target.(*Var); ok && tempName(v.Name) {
			return v.Name, x.Value, true
		}
	}
	return "", nil, false
}

// deadValueCopyBarrier reports whether alias propagation may scan past s. Every
// compound statement, opaque raw text, jump, and terminator is a barrier.
func deadValueCopyBarrier(s Stmt) bool {
	switch s.(type) {
	case *Let, *Assign, *ExprStmt, *Return, *Throw, *Comment:
		return true
	}
	return false
}

// deadValueWrites reports whether s assigns the bare variable name.
func deadValueWrites(s Stmt, name string) bool {
	switch x := s.(type) {
	case *Let:
		return x.Name == name
	case *Assign:
		v, ok := x.Target.(*Var)
		return ok && v.Name == name
	}
	return false
}

// deadValueLoads counts the reads of name inside one simple statement.
func deadValueLoads(s Stmt, name string) int {
	switch x := s.(type) {
	case *Let:
		return countUsesInExpr(x.Value, name)
	case *Assign:
		return countUsesInExpr(x.Target, name) + countUsesInExpr(x.Value, name)
	case *ExprStmt:
		return countUsesInExpr(x.Value, name)
	case *Return:
		return countUsesInExpr(x.Value, name)
	case *Throw:
		return countUsesInExpr(x.Value, name)
	}
	return 0
}

// deadValueConditionalUse reports whether the single load of name sits in a
// position that is only evaluated for some values of the surrounding
// expression.
func deadValueConditionalUse(s Stmt, name string) bool {
	switch x := s.(type) {
	case *Let:
		return conditionalUse(x.Value, name)
	case *Assign:
		return conditionalUse(x.Target, name) || conditionalUse(x.Value, name)
	case *ExprStmt:
		return conditionalUse(x.Value, name)
	case *Return:
		return conditionalUse(x.Value, name)
	case *Throw:
		return conditionalUse(x.Value, name)
	}
	return false
}

// deadValueDropLoads removes the reads made by a dropped value from the
// summary, so a chain of dead stores collapses in the same walk.
func deadValueDropLoads(stats map[string]*tempInfo, value Expr) {
	tempWalkVars(value, func(name string) {
		if info := stats[name]; info != nil && info.loads > 0 {
			info.loads--
		}
	})
}
