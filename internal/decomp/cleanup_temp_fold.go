package decomp

import "strings"

// foldSingleUseTemps inlines single-use compiler temporaries ($tN, $awaitN and
// $accN) into a later statement in the same straight-line list. The base passes
// only fold into the immediately following statement; this late pass also folds
// across intervening statements when doing so cannot reorder an observable
// effect, throw, or variable read, and never crosses a control-flow boundary,
// label, goto, or raw statement.
//
// It also folds two adjacent lowering shapes that leave temporaries behind
// after a branch or shared use:
//
//   - the default-initializer helper `let $t = read; if ($t) { v = $t } else
//     { $u = {}; target = $u; v = $u }` becomes `v = read; if (!v) { v = {};
//     target = v }`, keeping the single read and allocation;
//   - a two-read temporary `let $t = V; use($t); v = $t` becomes `v = V;
//     use(v)`, keeping V at its original position and moving only the local
//     binding store ahead of the consumer.
//
// The value is classified conservatively:
//
//   - an independent literal (constants and object/array literals whose fields
//     are independent) has no reads, effects or throws, so it may move past
//     any straight-line statement;
//   - a non-throwing pure value may move past straight-line statements that do
//     not call or write any variable it reads;
//   - an effectful or potentially throwing value may only move past comments,
//     inert pure expression statements, initializations of compiler
//     temporaries, and bare/independent declarations of methods locals that it
//     cannot observe, because moving it past anything observable would change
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
	captures := map[string]bool{}
	collectArrowCaptures(stmts, captures)
	return foldSingleUseTempList(stmts, uses, stores, raw, captures, false)
}

func foldableTempName(name string) bool {
	return strings.HasPrefix(name, "$t") || strings.HasPrefix(name, "$await") || strings.HasPrefix(name, "$acc")
}

func foldableAccName(name string) bool { return strings.HasPrefix(name, "$acc") }

// foldableTempStoreCounts counts value stores of compiler temporary names in
// the whole method. A declaration without a value is not a store.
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

func foldSingleUseTempList(stmts []Stmt, uses, stores map[string]int, raw string, captures map[string]bool, inTry bool) []Stmt {
	// Fold adjacent lowering shapes before descending so the parent shape is
	// still intact when the default-initializer helper is recognized.
	for i := 0; i < len(stmts); {
		if repl, consumed, ok := foldDefaultInitHelperAt(stmts, i, uses, stores, raw, captures, inTry); ok {
			stmts = replaceStmtSpan(stmts, i, consumed, repl)
			continue
		}
		if repl, consumed, ok := foldForwardTempAt(stmts, i, uses, stores, raw, captures, inTry); ok {
			stmts = replaceStmtSpan(stmts, i, consumed, repl)
			i++
			continue
		}
		i++
	}
	for _, s := range stmts {
		switch x := s.(type) {
		case *If:
			x.Then = foldSingleUseTempList(x.Then, uses, stores, raw, captures, inTry)
			x.Else = foldSingleUseTempList(x.Else, uses, stores, raw, captures, inTry)
		case *While:
			x.Body = foldSingleUseTempList(x.Body, uses, stores, raw, captures, inTry)
		case *DoWhile:
			x.Body = foldSingleUseTempList(x.Body, uses, stores, raw, captures, inTry)
		case *For:
			x.Init = foldSingleUseTempList(x.Init, uses, stores, raw, captures, inTry)
			x.Post = foldSingleUseTempList(x.Post, uses, stores, raw, captures, inTry)
			x.Body = foldSingleUseTempList(x.Body, uses, stores, raw, captures, inTry)
		case *ForOf:
			x.Body = foldSingleUseTempList(x.Body, uses, stores, raw, captures, inTry)
		case *Switch:
			for i := range x.Cases {
				x.Cases[i].Body = foldSingleUseTempList(x.Cases[i].Body, uses, stores, raw, captures, inTry)
			}
		case *Try:
			x.Body = foldSingleUseTempList(x.Body, uses, stores, raw, captures, true)
			for i := range x.Catches {
				x.Catches[i].Body = foldSingleUseTempList(x.Catches[i].Body, uses, stores, raw, captures, true)
			}
			x.Finally = foldSingleUseTempList(x.Finally, uses, stores, raw, captures, true)
		}
	}
	for i := 0; i < len(stmts); {
		if repl, consumed, ok := foldDefaultInitHelperAt(stmts, i, uses, stores, raw, captures, inTry); ok {
			stmts = replaceStmtSpan(stmts, i, consumed, repl)
			continue
		}
		if repl, consumed, ok := foldForwardTempAt(stmts, i, uses, stores, raw, captures, inTry); ok {
			stmts = replaceStmtSpan(stmts, i, consumed, repl)
			i++
			continue
		}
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
			if !tempCrossableStmt(stmts[j], name, l.Value, raw, captures, !inTry) {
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

func replaceStmtSpan(stmts []Stmt, i, consumed int, repl []Stmt) []Stmt {
	out := make([]Stmt, 0, len(stmts)-consumed+len(repl))
	out = append(out, stmts[:i]...)
	out = append(out, repl...)
	out = append(out, stmts[i+consumed:]...)
	return out
}

// foldDefaultInitHelperAt recognizes the compiler's default-initializer helper:
//
//	let $t = read;
//	if ($t) { v = $t } else { let $u = {}; target = $u; v = $u }
//
// It becomes `v = read; if (!v) { v = {}; target = v }`. The first read is
// evaluated in the same place as before, and the empty literal allocation stays
// one object shared by the target and the value. Reordering the local store
// before the target write is only permitted outside try/catch/finally and when
// v is a method register not captured by a closure or mentioned by opaque text.
func foldDefaultInitHelperAt(stmts []Stmt, i int, uses, stores map[string]int, raw string, captures map[string]bool, inTry bool) ([]Stmt, int, bool) {
	if inTry || i+1 >= len(stmts) {
		return nil, 0, false
	}
	tLet, ok := stmts[i].(*Let)
	if !ok || tLet.Value == nil || !strings.HasPrefix(tLet.Name, "$t") || tLet.Name == "" {
		return nil, 0, false
	}
	tName := tLet.Name
	if uses[tName] != 2 || stores[tName] != 1 || mentionsIdent(raw, tName) || captures[tName] ||
		countUsesInExpr(tLet.Value, tName) > 0 || !tempFoldValueAllowed(tLet.Value) {
		return nil, 0, false
	}
	ifStmt, ok := stmts[i+1].(*If)
	if !ok || ifStmt.Cond == nil || len(ifStmt.Then) != 1 || len(ifStmt.Else) != 3 {
		return nil, 0, false
	}
	condVar, ok := ifStmt.Cond.(*Var)
	if !ok || condVar.Name != tName {
		return nil, 0, false
	}
	thenAssign, ok := ifStmt.Then[0].(*Assign)
	if !ok || thenAssign.Value == nil {
		return nil, 0, false
	}
	v, ok := thenAssign.Target.(*Var)
	if !ok || !isRegisterName(v.Name) || v.Name == tName {
		return nil, 0, false
	}
	valVar, ok := thenAssign.Value.(*Var)
	if !ok || valVar.Name != tName {
		return nil, 0, false
	}
	if captures[v.Name] || mentionsIdent(raw, v.Name) || countUsesInExpr(tLet.Value, v.Name) > 0 {
		return nil, 0, false
	}
	litLet, ok := ifStmt.Else[0].(*Let)
	if !ok || litLet.Value == nil || !strings.HasPrefix(litLet.Name, "$t") || litLet.Name == "" {
		return nil, 0, false
	}
	uName := litLet.Name
	if uName == tName || uses[uName] != 2 || stores[uName] != 1 ||
		mentionsIdent(raw, uName) || captures[uName] ||
		countUsesInExpr(litLet.Value, uName) > 0 ||
		countUsesInExpr(litLet.Value, tName) > 0 ||
		countUsesInExpr(litLet.Value, v.Name) > 0 ||
		!independentExpr(litLet.Value) || !tempFoldValueAllowed(litLet.Value) {
		return nil, 0, false
	}
	targetAssign, ok := ifStmt.Else[1].(*Assign)
	if !ok || targetAssign.Value == nil || countUsesInExpr(targetAssign.Target, v.Name) > 0 {
		return nil, 0, false
	}
	uRef, ok := targetAssign.Value.(*Var)
	if !ok || uRef.Name != uName {
		return nil, 0, false
	}
	finalAssign, ok := ifStmt.Else[2].(*Assign)
	if !ok || finalAssign.Value == nil {
		return nil, 0, false
	}
	finalTarget, ok := finalAssign.Target.(*Var)
	if !ok || finalTarget.Name != v.Name {
		return nil, 0, false
	}
	finalVal, ok := finalAssign.Value.(*Var)
	if !ok || finalVal.Name != uName {
		return nil, 0, false
	}
	initAssign := &Assign{Target: varExpr(v.Name), Value: tLet.Value}
	newIf := &If{
		Cond: &Un{Op: "!", X: varExpr(v.Name)},
		Then: []Stmt{
			&Assign{Target: varExpr(v.Name), Value: litLet.Value},
			&Assign{Target: targetAssign.Target, Value: varExpr(v.Name)},
		},
	}
	delete(uses, tName)
	delete(uses, uName)
	delete(stores, tName)
	delete(stores, uName)
	uses[v.Name]++
	return []Stmt{initAssign, newIf}, 2, true
}

// foldForwardTempAt recognizes a temporary whose value is used by one consumer
// statement and then stored into a method register:
//
//	let $t = V;
//	consumer($t);
//	v = $t;
//
// It becomes `v = V; consumer(v)`. V is still evaluated at the same position,
// the consumer receives the same value, and the local store is moved before the
// consumer only when v is a method register, not captured, not mentioned in the
// consumer, and not inside a try region. The consumer must be a simple
// statement whose only read of the temporary is substituted.
func foldForwardTempAt(stmts []Stmt, i int, uses, stores map[string]int, raw string, captures map[string]bool, inTry bool) ([]Stmt, int, bool) {
	if inTry || i+2 >= len(stmts) {
		return nil, 0, false
	}
	l, ok := stmts[i].(*Let)
	if !ok || l.Value == nil || !foldableTempName(l.Name) || l.Name == "" {
		return nil, 0, false
	}
	name := l.Name
	if uses[name] != 2 || stores[name] != 1 || mentionsIdent(raw, name) ||
		countUsesInExpr(l.Value, name) > 0 || !tempFoldValueAllowed(l.Value) ||
		captures[name] {
		return nil, 0, false
	}
	consume := stmts[i+1]
	if !forwardConsumerStmt(consume) || optStmtUses(consume, name) != 1 ||
		conditionalUseStmt(consume, name) {
		return nil, 0, false
	}
	final, ok := stmts[i+2].(*Assign)
	if !ok || final.Value == nil {
		return nil, 0, false
	}
	vTarget, ok := final.Target.(*Var)
	if !ok || !isRegisterName(vTarget.Name) || vTarget.Name == name {
		return nil, 0, false
	}
	vName := vTarget.Name
	finalVal, ok := final.Value.(*Var)
	if !ok || finalVal.Name != name {
		return nil, 0, false
	}
	if captures[vName] || mentionsIdent(raw, vName) || deadValueWrites(consume, vName) ||
		optStmtUses(consume, vName) > 0 ||
		mentionsIdent(cleanupOpaqueText([]Stmt{consume}), vName) ||
		mentionsIdent(cleanupOpaqueText([]Stmt{consume}), name) {
		return nil, 0, false
	}
	modified := substStmt(consume, name, varExpr(vName))
	assign := &Assign{Target: varExpr(vName), Value: l.Value}
	delete(uses, name)
	delete(stores, name)
	uses[vName]++
	return []Stmt{assign, modified}, 3, true
}

// forwardConsumerStmt reports whether s is a simple statement whose variable
// read can be replaced by an already-bound local without changing control flow
// or declaration scope.
func forwardConsumerStmt(s Stmt) bool {
	switch x := s.(type) {
	case *Assign:
		return x.Value != nil
	case *ExprStmt:
		return x.Value != nil
	}
	return false
}

// tempCrossableStmt reports whether V may be evaluated after s when moving it
// down the same straight-line list. allowSource permits crossing a local
// declaration of a method register when its initializer is absent or
// independent and neither opaque text nor a closure can observe the name.
func tempCrossableStmt(s Stmt, name string, V Expr, raw string, captures map[string]bool, allowSource bool) bool {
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
	// temporary's pure initialization, a safe method-local declaration, or a
	// pure expression statement whose result is unused.
	switch x := s.(type) {
	case *Let:
		if x.Name == name {
			return false
		}
		if foldableTempName(x.Name) {
			return x.Value == nil || independentExpr(x.Value)
		}
		if allowSource && x.Value == nil && x.Decl && !captures[x.Name] &&
			!mentionsIdent(raw, x.Name) && countUsesInExpr(V, x.Name) == 0 &&
			(isRegisterName(x.Name) || isLocalBindingName(x.Name)) {
			return true
		}
		return false
	case *Assign:
		v, ok := x.Target.(*Var)
		if !ok || v.Name == name {
			return false
		}
		if foldableTempName(v.Name) {
			return x.Value == nil || independentExpr(x.Value)
		}
		return false
	case *ExprStmt:
		return pureNonCallExpr(x.Value)
	}
	return false
}

// isLocalBindingName reports whether name is a plausible method-local source
// binding rather than a global or special identifier.
func isLocalBindingName(name string) bool {
	if name == "" || strings.HasPrefix(name, "$") {
		return false
	}
	switch name {
	case "this", "super", "arguments", "eval", "exports", "globalThis", "undefined", "NaN", "Infinity":
		return false
	}
	return true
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
		return pureNonCallExpr(x.Value) || independentExpr(x.Value)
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

// valueLeadingUse reports whether the single read of name is evaluated before
// any observable part of e. It extends accLeadingUse to the leading argument of
// a call/new whose callee is an inert variable or constant: the original
// value was computed before resolving that inert callee, and the leading
// argument still evaluates it before any other argument.
func valueLeadingUse(e Expr, name string) bool {
	if accLeadingUse(e, name) {
		return true
	}
	switch x := e.(type) {
	case *Call:
		return leadingArgumentUse(x.Callee, x.Args, name)
	case *New:
		return leadingArgumentUse(x.Callee, x.Args, name)
	}
	return false
}

func leadingArgumentUse(callee Expr, args []Expr, name string) bool {
	if len(args) == 0 || countUsesInExpr(callee, name) > 0 {
		return false
	}
	switch callee.(type) {
	case *Var, *Const:
	default:
		return false
	}
	return accLeadingUse(args[0], name)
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
		return valueLeadingUse(e, name)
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
