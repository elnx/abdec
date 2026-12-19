package decomp

import "slices"

import "strings"

// foldOrderedAccDiamonds folds the accumulator diamond shape when the seed
// value repeats the branch condition:
//
//	let $acc = cond;
//	if (cond) { $acc = a; } else { $acc = b; }
//
// becomes
//
//	let $acc = cond ? a : b;
//
// The generic temp pass only folds initializers that cannot throw, because an
// unrelated condition drops the initializer. Here the condition is the
// initializer itself (or reads the accumulator), so the value is evaluated
// once as the ternary condition and nothing is dropped. That also removes the
// duplicated property read the seed binding used to emit for ordered
// conditions.
func foldOrderedAccDiamonds(stmts []Stmt) []Stmt {
	if len(stmts) == 0 {
		return stmts
	}
	uses := map[string]int{}
	for _, s := range stmts {
		collectReadUses(s, uses)
	}
	raw := cleanupOpaqueText(stmts)
	return foldOrderedAccList(stmts, uses, raw)
}

func foldOrderedAccList(stmts []Stmt, uses map[string]int, raw string) []Stmt {
	for _, s := range stmts {
		switch x := s.(type) {
		case *If:
			x.Then = foldOrderedAccList(x.Then, uses, raw)
			x.Else = foldOrderedAccList(x.Else, uses, raw)
		case *While:
			x.Body = foldOrderedAccList(x.Body, uses, raw)
		case *DoWhile:
			x.Body = foldOrderedAccList(x.Body, uses, raw)
		case *For:
			x.Init = foldOrderedAccList(x.Init, uses, raw)
			x.Post = foldOrderedAccList(x.Post, uses, raw)
			x.Body = foldOrderedAccList(x.Body, uses, raw)
		case *ForOf:
			x.Body = foldOrderedAccList(x.Body, uses, raw)
		case *Switch:
			for i := range x.Cases {
				x.Cases[i].Body = foldOrderedAccList(x.Cases[i].Body, uses, raw)
			}
		case *Try:
			x.Body = foldOrderedAccList(x.Body, uses, raw)
			for i := range x.Catches {
				x.Catches[i].Body = foldOrderedAccList(x.Catches[i].Body, uses, raw)
			}
			x.Finally = foldOrderedAccList(x.Finally, uses, raw)
		}
	}
	out := stmts[:0]
	for i := 0; i < len(stmts); {
		if i+1 < len(stmts) {
			if l, ok := stmts[i].(*Let); ok && l.Value != nil &&
				(strings.HasPrefix(l.Name, "$acc") || !strings.HasPrefix(l.Name, "$")) &&
				optExprUses(l.Value, l.Name) == 0 {
				if ifStmt, ok := stmts[i+1].(*If); ok && ifStmt.Cond != nil {
					if tern, ok := orderedAccDiamondTernary(l, ifStmt); ok {
						remaining := uses[l.Name]
						if v, ok := ifStmt.Cond.(*Var); ok && v.Name == l.Name {
							remaining--
						}
						uses[l.Name] = remaining
						if remaining == 0 && tempSafe(tern) && !strings.Contains(raw, l.Name) {
							i += 2
							continue
						}
						out = append(out, tempStore(l.Name, l.Decl, tern))
						i += 2
						continue
					}
				}
			}
		}
		out = append(out, stmts[i])
		i++
	}
	return foldAccBoolList(out, uses, raw)
}

// foldAccBoolBranches folds a hoisted boolean accumulator whose only stores
// are the two constant arms of an if:
//
//	let $acc: any;
//	if (cond) { $acc = true; } else { $acc = false; }
//	if ($acc) { body }
//
// into `if (cond) { body }`, and similarly for inverted constant arms. The
// condition is evaluated exactly once in place of the accumulator read; the
// following if is adjacent, so evaluation order and side effects are
// unchanged. Loops are not folded because a condition that is reevaluated on
// each iteration would change behavior.
func foldAccBoolBranches(stmts []Stmt) []Stmt {
	if len(stmts) < 2 {
		return stmts
	}
	uses := map[string]int{}
	for _, s := range stmts {
		collectReadUses(s, uses)
	}
	return foldAccBoolList(stmts, uses, cleanupOpaqueText(stmts))
}

func foldAccBoolList(stmts []Stmt, uses map[string]int, raw string) []Stmt {
	if len(stmts) < 2 {
		return stmts
	}
	out := make([]Stmt, 0, len(stmts))
	for i := 0; i < len(stmts); {
		if i+2 < len(stmts) {
			if l, ok := stmts[i].(*Let); ok && l.Value == nil && strings.HasPrefix(l.Name, "$acc") {
				if branch, ok := stmts[i+1].(*If); ok {
					if nextIf, ok := stmts[i+2].(*If); ok {
						if uses[l.Name] == 1 && !strings.Contains(raw, l.Name) {
							if repl, ok := foldAccBoolBranch(l.Name, branch, nextIf, raw); ok &&
								countTempLets(stmts, l.Name, l) == 0 {
								uses[l.Name] = 0
								out = append(out, repl)
								i += 3
								continue
							}
						}
					}
				}
			}
		}
		if i+1 < len(stmts) {
			if branch, ok := stmts[i].(*If); ok {
				if nextIf, ok := stmts[i+1].(*If); ok {
					if name, ok := accBoolBranchName(branch); ok && uses[name] == 1 &&
						countTempLets(stmts, name, nil) == 0 {
						if repl, ok := foldAccBoolBranch(name, branch, nextIf, raw); ok {
							uses[name] = 0
							out = append(out, repl)
							i += 2
							continue
						}
					}
				}
			}
		}
		out = append(out, stmts[i])
		i++
	}
	return out
}

// accBoolBranchName returns the accumulator assigned by both constant arms of
// branch, when each arm is a single boolean-literal store.
func accBoolBranchName(branch *If) (string, bool) {
	if branch == nil || branch.Cond == nil || len(branch.Then) != 1 || len(branch.Else) != 1 {
		return "", false
	}
	a, ok := branch.Then[0].(*Assign)
	if !ok {
		return "", false
	}
	v, ok := a.Target.(*Var)
	if !ok || !strings.HasPrefix(v.Name, "$acc") {
		return "", false
	}
	thenVal, ok := accBoolAssign(branch.Then, v.Name)
	if !ok {
		return "", false
	}
	elseVal, ok := accBoolAssign(branch.Else, v.Name)
	if !ok || thenVal == elseVal {
		return "", false
	}
	return v.Name, true
}

// countTempLets counts declarations of name in the statement tree, ignoring
// skip when it is one of them.
func countTempLets(stmts []Stmt, name string, skip *Let) int {
	n := 0
	forEachStmt(stmts, func(s Stmt) {
		if l, ok := s.(*Let); ok && l.Name == name && l != skip {
			n++
		}
	})
	return n
}

func foldAccBoolBranch(name string, branch, nextIf *If, raw string) (Stmt, bool) {
	thenVal, ok := accBoolAssign(branch.Then, name)
	if !ok {
		return nil, false
	}
	elseVal, ok := accBoolAssign(branch.Else, name)
	if !ok || thenVal == elseVal {
		return nil, false
	}
	if branch.Cond == nil || nextIf.Cond == nil {
		return nil, false
	}
	if optExprUses(branch.Cond, name) > 0 {
		return nil, false
	}
	negated := false
	condVar, ok := nextIf.Cond.(*Var)
	if !ok || condVar.Name != name {
		un, ok := nextIf.Cond.(*Un)
		if !ok || un.Op != "!" {
			return nil, false
		}
		v, ok := un.X.(*Var)
		if !ok || v.Name != name {
			return nil, false
		}
		negated = true
	}
	if mentionsIdent(raw, name) {
		return nil, false
	}
	// acc is true when branch.Cond is truthy (thenVal true) or falsy
	// (thenVal false). The consumer possibly negates the read.
	wantCond := thenVal
	if negated {
		wantCond = !wantCond
	}
	cond := branch.Cond
	if !wantCond {
		cond = &Un{Op: "!", X: cond}
	}
	return &If{Cond: cond, Then: nextIf.Then, Else: nextIf.Else}, true
}

// accBoolAssign accepts a single-statement arm storing a boolean literal into
// the accumulator register.
func accBoolAssign(stmts []Stmt, name string) (bool, bool) {
	if len(stmts) != 1 {
		return false, false
	}
	a, ok := stmts[0].(*Assign)
	if !ok {
		return false, false
	}
	v, ok := a.Target.(*Var)
	if !ok || v.Name != name {
		return false, false
	}
	c, ok := a.Value.(*Const)
	if !ok {
		return false, false
	}
	switch strings.TrimSpace(c.Text) {
	case "true":
		return true, true
	case "false":
		return false, true
	}
	return false, false
}

// orderedAccDiamondTernary recognizes an if/else whose arms only assign the
// accumulator. It returns the merged ternary when the condition either equals
// the seed value or reads the accumulator; an unrelated condition is accepted
// only when dropping the seed value is provably safe.
func orderedAccDiamondTernary(l *Let, ifStmt *If) (Expr, bool) {
	thenVal, ok := accDiamondAssign(ifStmt.Then, l.Name)
	if !ok {
		return nil, false
	}
	elseVal, ok := accDiamondAssign(ifStmt.Else, l.Name)
	if !ok {
		return nil, false
	}
	if optExprUses(thenVal, l.Name) > 0 || optExprUses(elseVal, l.Name) > 0 {
		return nil, false
	}
	if exprEqual(thenVal, elseVal) {
		if !tempSafe(ifStmt.Cond) && !tempSafe(l.Value) {
			return nil, false
		}
		cond := ifStmt.Cond
		if v, ok := ifStmt.Cond.(*Var); ok && v.Name == l.Name {
			cond = l.Value
		} else if exprEqual(ifStmt.Cond, l.Value) && tempSafe(l.Value) {
			cond = l.Value
		} else if !tempSafe(l.Value) || !tempPure(ifStmt.Cond) || optExprUses(ifStmt.Cond, l.Name) != 0 {
			return nil, false
		}
		if !tempSafe(cond) {
			return nil, false
		}
		return thenVal, true
	}
	var cond Expr
	named := !strings.HasPrefix(l.Name, "$")
	if v, ok := ifStmt.Cond.(*Var); ok && v.Name == l.Name {
		cond = l.Value
	} else if exprEqual(ifStmt.Cond, l.Value) && (!named || tempSafe(l.Value)) {
		cond = l.Value
	} else if tempSafe(l.Value) && tempPure(ifStmt.Cond) && optExprUses(ifStmt.Cond, l.Name) == 0 {
		cond = ifStmt.Cond
	} else {
		return nil, false
	}
	return &Ternary{Cond: cond, Then: thenVal, Else: elseVal}, true
}

// accDiamondAssign accepts an arm that only assigns the accumulator.
func accDiamondAssign(stmts []Stmt, name string) (Expr, bool) {
	if len(stmts) != 1 {
		return nil, false
	}
	a, ok := stmts[0].(*Assign)
	if !ok {
		return nil, false
	}
	v, ok := a.Target.(*Var)
	if !ok || v.Name != name {
		return nil, false
	}
	return a.Value, true
}

// countUsesInListExcept counts references to name in every statement of list
// except the two statement indexes skipped (pass -1 to skip only one).
func countUsesInListExcept(list []Stmt, name string, skipA, skipB int) int {
	total := 0
	for i, s := range list {
		if i == skipA || i == skipB {
			continue
		}
		total += optStmtUses(s, name)
	}
	return total
}

// optExprUses counts references to name in e, including the Cast node the
// generic cleanup helpers treat as opaque.
func optExprUses(e Expr, name string) int {
	switch x := e.(type) {
	case *Cast:
		return optExprUses(x.X, name)
	case *Var:
		if x.Name == name {
			return 1
		}
		return 0
	case *Prop:
		return optExprUses(x.Obj, name)
	case *Index:
		return optExprUses(x.Obj, name) + optExprUses(x.Idx, name)
	case *Call:
		n := optExprUses(x.Callee, name)
		for _, a := range x.Args {
			n += optExprUses(a, name)
		}
		return n
	case *New:
		n := optExprUses(x.Callee, name)
		for _, a := range x.Args {
			n += optExprUses(a, name)
		}
		return n
	case *Bin:
		return optExprUses(x.L, name) + optExprUses(x.R, name)
	case *Un:
		return optExprUses(x.X, name)
	case *Ternary:
		return optExprUses(x.Cond, name) + optExprUses(x.Then, name) + optExprUses(x.Else, name)
	case *ObjectLit:
		n := 0
		for _, f := range x.Fields {
			n += optExprUses(f.Value, name)
		}
		return n
	case *ArrayLit:
		n := 0
		for _, el := range x.Elems {
			n += optExprUses(el, name)
		}
		return n
	case *Await:
		return optExprUses(x.X, name)
	case *ProtocolExpr:
		return optExprUses(x.Target, name)
	case *Arrow:
		return arrowCountUses(x, name)
	}
	return 0
}

// optStmtUses counts references to name in s, using optExprUses for casts.
func optStmtUses(s Stmt, name string) int {
	switch x := s.(type) {
	case *Let:
		return optExprUses(x.Value, name)
	case *Assign:
		return optExprUses(x.Target, name) + optExprUses(x.Value, name)
	case *ExprStmt:
		return optExprUses(x.Value, name)
	case *Return:
		return optExprUses(x.Value, name)
	case *Throw:
		return optExprUses(x.Value, name)
	case *If:
		n := optExprUses(x.Cond, name)
		for _, st := range x.Then {
			n += optStmtUses(st, name)
		}
		for _, st := range x.Else {
			n += optStmtUses(st, name)
		}
		return n
	case *While:
		n := optExprUses(x.Cond, name)
		for _, st := range x.Body {
			n += optStmtUses(st, name)
		}
		return n
	case *DoWhile:
		n := optExprUses(x.Cond, name)
		for _, st := range x.Body {
			n += optStmtUses(st, name)
		}
		return n
	case *For:
		n := optExprUses(x.Cond, name)
		for _, st := range x.Init {
			n += optStmtUses(st, name)
		}
		for _, st := range x.Post {
			n += optStmtUses(st, name)
		}
		for _, st := range x.Body {
			n += optStmtUses(st, name)
		}
		return n
	case *ForOf:
		n := optExprUses(x.Iterable, name)
		for _, st := range x.Body {
			n += optStmtUses(st, name)
		}
		return n
	case *Switch:
		n := optExprUses(x.Discriminant, name)
		for _, c := range x.Cases {
			n += optExprUses(c.Value, name)
			for _, st := range c.Body {
				n += optStmtUses(st, name)
			}
		}
		return n
	case *Try:
		n := 0
		for _, st := range x.Body {
			n += optStmtUses(st, name)
		}
		for _, c := range x.Catches {
			for _, st := range c.Body {
				n += optStmtUses(st, name)
			}
		}
		for _, st := range x.Finally {
			n += optStmtUses(st, name)
		}
		return n
	}
	return 0
}

// inlineMovableTemps inlines a single-use temporary into the immediately
// following statement when its value is ordered (a property/index read chain,
// usually a ternary condition) rather than an unconditional effect. The value
// is only moved past expressions that contain no effectful call/new/await, so
// the evaluation order of side effects is unchanged; reads may move past other
// reads, which the value IR already allows within a straight-line region.
// Control flow, nested lists and RawStmt text are never crossed.
func inlineMovableTemps(stmts []Stmt) []Stmt {
	if len(stmts) == 0 {
		return stmts
	}
	uses := map[string]int{}
	for _, s := range stmts {
		collectReadUses(s, uses)
	}
	raw := cleanupOpaqueText(stmts)
	return inlineMovableTempsList(stmts, uses, raw)
}

func inlineMovableTempsList(stmts []Stmt, uses map[string]int, raw string) []Stmt {
	if len(stmts) == 0 {
		return stmts
	}
	for _, s := range stmts {
		switch x := s.(type) {
		case *If:
			x.Then = inlineMovableTempsList(x.Then, uses, raw)
			x.Else = inlineMovableTempsList(x.Else, uses, raw)
		case *While:
			x.Body = inlineMovableTempsList(x.Body, uses, raw)
		case *DoWhile:
			x.Body = inlineMovableTempsList(x.Body, uses, raw)
		case *For:
			x.Init = inlineMovableTempsList(x.Init, uses, raw)
			x.Post = inlineMovableTempsList(x.Post, uses, raw)
			x.Body = inlineMovableTempsList(x.Body, uses, raw)
		case *ForOf:
			x.Body = inlineMovableTempsList(x.Body, uses, raw)
		case *Switch:
			for i := range x.Cases {
				x.Cases[i].Body = inlineMovableTempsList(x.Cases[i].Body, uses, raw)
			}
		case *Try:
			x.Body = inlineMovableTempsList(x.Body, uses, raw)
			for i := range x.Catches {
				x.Catches[i].Body = inlineMovableTempsList(x.Catches[i].Body, uses, raw)
			}
			x.Finally = inlineMovableTempsList(x.Finally, uses, raw)
		}
	}
	out := stmts[:0]
	for i := 0; i < len(stmts); {
		if i+1 < len(stmts) {
			if l, ok := stmts[i].(*Let); ok && l.Value != nil && tempName(l.Name) &&
				!strings.Contains(raw, l.Name) && optExprUses(l.Value, l.Name) == 0 &&
				movableTempExpr(l.Value) {
				next := stmts[i+1]
				if optStmtUses(next, l.Name) == 1 && !conditionalUseStmt(next, l.Name) &&
					!strings.Contains(cleanupOpaqueText([]Stmt{next}), l.Name) &&
					uses[l.Name] == 1 {
					found, safe := optStmtUseSafe(next, l.Name)
					if found && safe {
						used := optStmtUses(next, l.Name)
						out = append(out, substStmtOpt(next, l.Name, l.Value))
						uses[l.Name] -= used
						if uses[l.Name] <= 0 {
							delete(uses, l.Name)
						}
						i += 2
						continue
					}
				}
			}
		}
		out = append(out, stmts[i])
		i++
	}
	return out
}

// conditionalUseStmt reports whether name is used conditionally in s. It
// reuses the cleanup helper on the expression-bearing statements our pass can
// inline into.
func conditionalUseStmt(s Stmt, name string) bool {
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
	case *If:
		return conditionalUse(x.Cond, name)
	}
	return true
}

// movableTempExpr reports whether e consists only of ordered/pure expression
// nodes. Calls, allocations, awaits and raw text keep their effect position and
// are handled by cleanup instead, not moved here.
func movableTempExpr(e Expr) bool {
	switch x := e.(type) {
	case nil, *Const, *Var:
		return true
	case *Prop:
		return movableTempExpr(x.Obj)
	case *Index:
		return movableTempExpr(x.Obj) && movableTempExpr(x.Idx)
	case *Bin:
		return movableTempExpr(x.L) && movableTempExpr(x.R)
	case *Un:
		switch strings.TrimSpace(x.Op) {
		case "delete", "await", "++", "--", "yield":
			return false
		}
		return movableTempExpr(x.X)
	case *Ternary:
		return movableTempExpr(x.Cond) && movableTempExpr(x.Then) && movableTempExpr(x.Else)
	case *Cast:
		return movableTempExpr(x.X)
	case *ObjectLit:
		for _, f := range x.Fields {
			if !movableTempExpr(f.Value) {
				return false
			}
		}
		return true
	case *ArrayLit:
		for _, el := range x.Elems {
			if !movableTempExpr(el) {
				return false
			}
		}
		return true
	}
	return false
}

// optStmtUseSafe reports whether the unique use of name in s is reached before
// any effectful expression in s. The found flag is false when s does not use
// name in a supported position.
func optStmtUseSafe(s Stmt, name string) (found, safe bool) {
	switch x := s.(type) {
	case *Let:
		return optExprUseSafe(x.Value, name)
	case *Return:
		return optExprUseSafe(x.Value, name)
	case *Throw:
		return optExprUseSafe(x.Value, name)
	case *ExprStmt:
		return optExprUseSafe(x.Value, name)
	case *Assign:
		if optExprUses(x.Target, name) > 0 {
			// Moving a value into an assignment target can change identity or
			// produce invalid syntax ({}.x = ...); keep the binding.
			return false, false
		}
		ft, st := optExprUseSafe(x.Target, name)
		if ft {
			return ft, st
		}
		fv, sv := optExprUseSafe(x.Value, name)
		if !fv {
			return false, false
		}
		if exprHasEffect(x.Target) {
			return true, false
		}
		return true, sv
	case *If:
		return optExprUseSafe(x.Cond, name)
	}
	return false, false
}

// optExprUseSafe finds the use of name in e in evaluation order and reports
// whether no effectful expression is evaluated before it.
func optExprUseSafe(e Expr, name string) (found, safe bool) {
	switch x := e.(type) {
	case nil, *Const:
		return false, false
	case *Var:
		return x.Name == name, true
	case *Prop:
		return optExprUseSafe(x.Obj, name)
	case *Index:
		if f, s := optExprUseSafe(x.Obj, name); f {
			return f, s
		}
		f, s := optExprUseSafe(x.Idx, name)
		if f && exprHasEffect(x.Obj) {
			return true, false
		}
		return f, s
	case *Cast:
		return optExprUseSafe(x.X, name)
	case *Un:
		return optExprUseSafe(x.X, name)
	case *Bin:
		if strings.TrimSpace(x.Op) == "&&" || strings.TrimSpace(x.Op) == "||" || strings.TrimSpace(x.Op) == "??" {
			return optExprUseSafe(x.L, name)
		}
		if f, s := optExprUseSafe(x.L, name); f {
			return f, s
		}
		f, s := optExprUseSafe(x.R, name)
		if f && exprHasEffect(x.L) {
			return true, false
		}
		return f, s
	case *Ternary:
		if f, s := optExprUseSafe(x.Cond, name); f {
			return f, s
		}
		return false, false
	case *Call:
		if optExprUses(x.Callee, name) > 0 {
			// Replacing a callee variable with a property expression changes
			// the call receiver (f() vs obj.f()).
			return false, false
		}
		return optExprSeqUseSafe(x.Callee, x.Args, name)
	case *New:
		if optExprUses(x.Callee, name) > 0 {
			return false, false
		}
		return optExprSeqUseSafe(x.Callee, x.Args, name)
	case *Await:
		return optExprUseSafe(x.X, name)
	case *ObjectLit:
		blocked := false
		for _, f := range x.Fields {
			if fu, su := optExprUseSafe(f.Value, name); fu {
				return true, su && !blocked
			}
			if exprHasEffect(f.Value) {
				blocked = true
			}
		}
		return false, false
	case *ArrayLit:
		blocked := false
		for _, el := range x.Elems {
			if fu, su := optExprUseSafe(el, name); fu {
				return true, su && !blocked
			}
			if exprHasEffect(el) {
				blocked = true
			}
		}
		return false, false
	}
	return false, false
}

// optExprSeqUseSafe walks one leading expression followed by arguments in
// evaluation order.
func optExprSeqUseSafe(first Expr, rest []Expr, name string) (found, safe bool) {
	blocked := false
	if f, s := optExprUseSafe(first, name); f {
		return true, s
	}
	if exprHasEffect(first) {
		blocked = true
	}
	for _, a := range rest {
		if f, s := optExprUseSafe(a, name); f {
			return true, s && !blocked
		}
		if exprHasEffect(a) {
			blocked = true
		}
	}
	return false, false
}

// exprHasEffect reports whether evaluating e can have a side effect before any
// nested subexpression is considered. Property/index reads are ordered reads,
// not effects, matching the value IR's distinction.
func exprHasEffect(e Expr) bool {
	switch x := e.(type) {
	case nil, *Const, *Var:
		return false
	case *Prop:
		return exprHasEffect(x.Obj)
	case *Index:
		return exprHasEffect(x.Obj) || exprHasEffect(x.Idx)
	case *Call, *New, *Await:
		return true
	case *Raw, *ProtocolExpr:
		return true
	case *Bin:
		return exprHasEffect(x.L) || exprHasEffect(x.R)
	case *Un:
		switch strings.TrimSpace(x.Op) {
		case "delete", "await", "++", "--", "yield":
			return true
		}
		return exprHasEffect(x.X)
	case *Ternary:
		return exprHasEffect(x.Cond) || exprHasEffect(x.Then) || exprHasEffect(x.Else)
	case *Cast:
		return exprHasEffect(x.X)
	case *ObjectLit:
		for _, f := range x.Fields {
			if exprHasEffect(f.Value) {
				return true
			}
		}
		return false
	case *ArrayLit:
		return slices.ContainsFunc(x.Elems, exprHasEffect)
	}
	return false
}

// substStmtOpt substitutes name with repl in s, including casts.
func substStmtOpt(s Stmt, name string, repl Expr) Stmt {
	switch x := s.(type) {
	case *Let:
		x.Value = substExprOpt(x.Value, name, repl)
	case *Assign:
		x.Target = substExprOpt(x.Target, name, repl)
		x.Value = substExprOpt(x.Value, name, repl)
	case *ExprStmt:
		x.Value = substExprOpt(x.Value, name, repl)
	case *Return:
		x.Value = substExprOpt(x.Value, name, repl)
	case *Throw:
		x.Value = substExprOpt(x.Value, name, repl)
	case *If:
		x.Cond = substExprOpt(x.Cond, name, repl)
	}
	return s
}

func substExprOpt(e Expr, name string, repl Expr) Expr {
	switch x := e.(type) {
	case nil:
		return nil
	case *Var:
		if x.Name == name {
			return repl
		}
	case *Prop:
		x.Obj = substExprOpt(x.Obj, name, repl)
	case *Index:
		x.Obj = substExprOpt(x.Obj, name, repl)
		x.Idx = substExprOpt(x.Idx, name, repl)
	case *Call:
		x.Callee = substExprOpt(x.Callee, name, repl)
		for i := range x.Args {
			x.Args[i] = substExprOpt(x.Args[i], name, repl)
		}
	case *New:
		x.Callee = substExprOpt(x.Callee, name, repl)
		for i := range x.Args {
			x.Args[i] = substExprOpt(x.Args[i], name, repl)
		}
	case *Bin:
		x.L = substExprOpt(x.L, name, repl)
		x.R = substExprOpt(x.R, name, repl)
	case *Un:
		x.X = substExprOpt(x.X, name, repl)
	case *Ternary:
		x.Cond = substExprOpt(x.Cond, name, repl)
		x.Then = substExprOpt(x.Then, name, repl)
		x.Else = substExprOpt(x.Else, name, repl)
	case *Cast:
		x.X = substExprOpt(x.X, name, repl)
	case *ObjectLit:
		for i := range x.Fields {
			x.Fields[i].Value = substExprOpt(x.Fields[i].Value, name, repl)
		}
	case *ArrayLit:
		for i := range x.Elems {
			x.Elems[i] = substExprOpt(x.Elems[i], name, repl)
		}
	case *Await:
		x.X = substExprOpt(x.X, name, repl)
	case *ProtocolExpr:
		x.Target = substExprOpt(x.Target, name, repl)
	case *Arrow:
		if arrowBoundNames(x)[name] {
			return e
		}
		cp := *x
		if x.Result != nil {
			cp.Result = substExprOpt(x.Result, name, repl)
		} else {
			cp.Body = make([]Stmt, len(x.Body))
			for i, s := range x.Body {
				cp.Body[i] = substStmtOpt(s, name, repl)
			}
		}
		return &cp
	}
	return e
}
