package decomp

import "strings"

// foldSingleUseTemps inlines single-use compiler temporaries ($tN and $awaitN)
// into a later statement in the same straight-line list. The base passes only
// fold into the immediately following statement; this late pass also folds
// across intervening statements when doing so cannot reorder an observable
// effect, throw, or variable read, and never crosses a control-flow boundary,
// label, goto, or raw statement.
//
// The value is classified conservatively:
//
//   - an independent literal (constants and object/array literals whose fields
//     are independent) has no reads, effects or throws, so it may move past
//     any straight-line statement;
//   - a non-throwing pure value may move past straight-line statements that do
//     not call or write any variable it reads;
//   - an effectful or potentially throwing value may only move past comments,
//     inert pure expression statements, and initializations of compiler
//     temporaries, because moving it past anything observable would change
//     evaluation order or exception timing.
//
// The unique read must be unconditional and, unless the value is independent,
// sit in a leading position of an Assign/ExprStmt/Return/Let/If statement so
// that the moved value is still evaluated before the rest of that statement.
func foldSingleUseTemps(stmts []Stmt) []Stmt {
	if len(stmts) < 2 {
		return stmts
	}
	uses := map[string]int{}
	for _, s := range stmts {
		collectReadUses(s, uses)
	}
	stores := foldableTempStoreCounts(stmts)
	raw := cleanupOpaqueText(stmts)
	return foldSingleUseTempList(stmts, uses, stores, raw)
}

func foldableTempName(name string) bool {
	return strings.HasPrefix(name, "$t") || strings.HasPrefix(name, "$await")
}

func foldableAccName(name string) bool { return strings.HasPrefix(name, "$acc") }

// foldableTempStoreCounts counts value stores of $t/$await names in the whole
// method. A declaration without a value is not a store.
func foldableTempStoreCounts(stmts []Stmt) map[string]int {
	counts := map[string]int{}
	forEachStmt(stmts, func(s Stmt) {
		switch x := s.(type) {
		case *Let:
			if foldableTempName(x.Name) && x.Value != nil {
				counts[x.Name]++
			}
		case *Assign:
			if v, ok := x.Target.(*Var); ok && foldableTempName(v.Name) {
				counts[v.Name]++
			}
		}
	})
	return counts
}

func foldSingleUseTempList(stmts []Stmt, uses, stores map[string]int, raw string) []Stmt {
	for _, s := range stmts {
		switch x := s.(type) {
		case *If:
			x.Then = foldSingleUseTempList(x.Then, uses, stores, raw)
			x.Else = foldSingleUseTempList(x.Else, uses, stores, raw)
		case *While:
			x.Body = foldSingleUseTempList(x.Body, uses, stores, raw)
		case *DoWhile:
			x.Body = foldSingleUseTempList(x.Body, uses, stores, raw)
		case *For:
			x.Init = foldSingleUseTempList(x.Init, uses, stores, raw)
			x.Post = foldSingleUseTempList(x.Post, uses, stores, raw)
			x.Body = foldSingleUseTempList(x.Body, uses, stores, raw)
		case *ForOf:
			x.Body = foldSingleUseTempList(x.Body, uses, stores, raw)
		case *Switch:
			for i := range x.Cases {
				x.Cases[i].Body = foldSingleUseTempList(x.Cases[i].Body, uses, stores, raw)
			}
		case *Try:
			x.Body = foldSingleUseTempList(x.Body, uses, stores, raw)
			for i := range x.Catches {
				x.Catches[i].Body = foldSingleUseTempList(x.Catches[i].Body, uses, stores, raw)
			}
			x.Finally = foldSingleUseTempList(x.Finally, uses, stores, raw)
		}
	}
	for i := 0; i < len(stmts); {
		l, ok := stmts[i].(*Let)
		if !ok || l.Value == nil || !foldableTempName(l.Name) || l.Name == "" {
			i++
			continue
		}
		name := l.Name
		if uses[name] != 1 || stores[name] != 1 ||
			mentionsIdent(raw, name) || countUsesInExpr(l.Value, name) > 0 ||
			!tempFoldValueAllowed(l.Value) {
			i++
			continue
		}
		j := i + 1
		for ; j < len(stmts); j++ {
			if optStmtUses(stmts[j], name) > 0 {
				break
			}
			if !tempCrossableStmt(stmts[j], name, l.Value) {
				j = -1
				break
			}
		}
		if j <= i || j >= len(stmts) {
			i++
			continue
		}
		next := stmts[j]
		if optStmtUses(next, name) != 1 {
			i++
			continue
		}
		repl, ok := substSingleUseTemp(next, name, l.Value)
		if !ok {
			i++
			continue
		}
		stmts[j] = repl
		uses[name] = 0
		stores[name] = 0
		stmts = append(stmts[:i], stmts[i+1:]...)
		// Process the statement that moved into position i next; this also
		// collapses chains such as let $t0 = f(); let $t1 = g($t0); return $t1.
	}
	return stmts
}

// tempCrossableStmt reports whether V may be evaluated after s when moving it
// down the same straight-line list.
func tempCrossableStmt(s Stmt, name string, V Expr) bool {
	switch x := s.(type) {
	case *Let:
		if x.Name == name {
			return false
		}
		if independentExpr(V) {
			return true
		}
	case *Assign:
		if v, ok := x.Target.(*Var); ok && v.Name == name {
			return false
		}
		if independentExpr(V) {
			return true
		}
	case *ExprStmt:
		if independentExpr(V) {
			return true
		}
	case *Comment:
		return true
	default:
		return false
	}
	if stablePureExpr(V) {
		return tempCrossablePureStmt(s, V)
	}
	// Effectful or potentially throwing values may only cross a compiler
	// temporary's pure initialization or a pure expression statement whose
	// result is unused.
	switch x := s.(type) {
	case *Let:
		if x.Name == name || !(foldableTempName(x.Name) || foldableAccName(x.Name)) {
			return false
		}
		return x.Value == nil || independentExpr(x.Value)
	case *Assign:
		v, ok := x.Target.(*Var)
		if !ok || v.Name == name || !(foldableTempName(v.Name) || foldableAccName(v.Name)) {
			return false
		}
		return x.Value == nil || independentExpr(x.Value)
	case *ExprStmt:
		return pureNonCallExpr(x.Value)
	}
	return false
}

// tempCrossablePureStmt reports whether a non-throwing pure value V may move
// past a pure straight-line statement without changing any variable it reads.
func tempCrossablePureStmt(s Stmt, V Expr) bool {
	reads := map[string]bool{}
	tempWalkVars(V, func(name string) { reads[name] = true })
	switch x := s.(type) {
	case *Let:
		if reads[x.Name] {
			return false
		}
		if x.Value == nil {
			return true
		}
		return pureNonCallExpr(x.Value)
	case *Assign:
		v, ok := x.Target.(*Var)
		if !ok || reads[v.Name] || x.Value == nil {
			return false
		}
		return pureNonCallExpr(x.Value)
	case *ExprStmt:
		return pureNonCallExpr(x.Value)
	}
	return false
}

// pureNonCallExpr reports whether e contains no calls, allocations, awaits,
// raw nodes, or property reads.
func pureNonCallExpr(e Expr) bool {
	switch x := e.(type) {
	case nil, *Const, *Var:
		return true
	case *Bin:
		if x.Op == "in" || x.Op == "instanceof" {
			return false
		}
		return pureNonCallExpr(x.L) && pureNonCallExpr(x.R)
	case *Un:
		switch strings.TrimSpace(x.Op) {
		case "delete", "await", "++", "--", "yield":
			return false
		}
		return pureNonCallExpr(x.X)
	case *Ternary:
		return pureNonCallExpr(x.Cond) && pureNonCallExpr(x.Then) && pureNonCallExpr(x.Else)
	case *Cast:
		return pureNonCallExpr(x.X)
	}
	return false
}

// independentExpr reports whether e has no variable reads, effects, or
// possible throws: constants and literals built only from them.
func independentExpr(e Expr) bool {
	switch x := e.(type) {
	case nil, *Const:
		return true
	case *Cast:
		return independentExpr(x.X)
	case *Un:
		switch strings.TrimSpace(x.Op) {
		case "delete", "await", "++", "--", "yield":
			return false
		}
		return independentExpr(x.X)
	case *Bin:
		if x.Op == "in" || x.Op == "instanceof" {
			return false
		}
		return independentExpr(x.L) && independentExpr(x.R)
	case *ObjectLit:
		for _, f := range x.Fields {
			if !independentExpr(f.Value) {
				return false
			}
		}
		return true
	case *ArrayLit:
		for _, el := range x.Elems {
			if !independentExpr(el) {
				return false
			}
		}
		return true
	}
	return false
}

// stablePureExpr reports whether e is a non-throwing pure expression (possibly
// reading variables) under the decompiler's read model.
func stablePureExpr(e Expr) bool {
	return tempSafe(e) && pureNonCallExpr(e)
}

// tempFoldValueAllowed excludes opaque or delayed expression forms that cannot
// be moved into another statement's syntax.
func tempFoldValueAllowed(e Expr) bool {
	switch e.(type) {
	case *Raw, *ProtocolExpr, *Arrow:
		return false
	}
	return true
}

// substSingleUseTemp substitutes the unique read of name in next with value.
func substSingleUseTemp(next Stmt, name string, value Expr) (Stmt, bool) {
	independent := independentExpr(value)
	check := func(e Expr) bool {
		if e == nil || countUsesInExpr(e, name) != 1 || conditionalUse(e, name) {
			return false
		}
		if substExprUnsafeForValue(e, name, value) {
			return false
		}
		if independent {
			return true
		}
		return accLeadingUse(e, name)
	}
	switch x := next.(type) {
	case *Let:
		if x.Name == name || !check(x.Value) {
			return nil, false
		}
		x.Value = substExprOpt(x.Value, name, value)
		return x, true
	case *Assign:
		if x.Value == nil || countUsesInExpr(x.Target, name) > 0 {
			return nil, false
		}
		if !tempAssignTargetSafe(x.Target, value) {
			return nil, false
		}
		if !check(x.Value) {
			return nil, false
		}
		x.Value = substExprOpt(x.Value, name, value)
		return x, true
	case *ExprStmt:
		if !check(x.Value) {
			return nil, false
		}
		x.Value = substExprOpt(x.Value, name, value)
		return x, true
	case *Return:
		if !check(x.Value) {
			return nil, false
		}
		x.Value = substExprOpt(x.Value, name, value)
		return x, true
	case *If:
		if !check(x.Cond) {
			return nil, false
		}
		x.Cond = substExprOpt(x.Cond, name, value)
		return x, true
	}
	return nil, false
}

// tempAssignTargetSafe keeps the moved value from altering assignment-target
// evaluation order. Bare variables are safe. A property/index target rooted at
// `this` or a compiler temporary does not read user state, and an independent
// value can be delayed past any target evaluation because it cannot throw or
// observe.
func tempAssignTargetSafe(target Expr, value Expr) bool {
	independent := independentExpr(value)
	switch x := target.(type) {
	case *Var:
		return true
	case *Prop:
		v, ok := x.Obj.(*Var)
		if !ok {
			return false
		}
		if v.Name == "this" {
			return true
		}
		if strings.HasPrefix(v.Name, "$") {
			return countUsesInExpr(value, v.Name) == 0
		}
		return independent
	case *Index:
		v, ok := x.Obj.(*Var)
		if !ok {
			return false
		}
		if _, ok := x.Idx.(*Const); !ok {
			return false
		}
		if v.Name == "this" {
			return true
		}
		if strings.HasPrefix(v.Name, "$") {
			return countUsesInExpr(value, v.Name) == 0
		}
		return independent
	}
	return false
}
