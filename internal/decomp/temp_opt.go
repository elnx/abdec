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
	for _, s := range stmts {
		switch x := s.(type) {
		case *If:
			x.Then = foldOrderedAccDiamonds(x.Then)
			x.Else = foldOrderedAccDiamonds(x.Else)
		case *While:
			x.Body = foldOrderedAccDiamonds(x.Body)
		case *DoWhile:
			x.Body = foldOrderedAccDiamonds(x.Body)
		case *For:
			x.Init = foldOrderedAccDiamonds(x.Init)
			x.Post = foldOrderedAccDiamonds(x.Post)
			x.Body = foldOrderedAccDiamonds(x.Body)
		case *ForOf:
			x.Body = foldOrderedAccDiamonds(x.Body)
		case *Switch:
			for i := range x.Cases {
				x.Cases[i].Body = foldOrderedAccDiamonds(x.Cases[i].Body)
			}
		case *Try:
			x.Body = foldOrderedAccDiamonds(x.Body)
			for i := range x.Catches {
				x.Catches[i].Body = foldOrderedAccDiamonds(x.Catches[i].Body)
			}
			x.Finally = foldOrderedAccDiamonds(x.Finally)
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
						if countUsesInListExcept(stmts, l.Name, i, i+1) == 0 && tempSafe(tern) {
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
	return out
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
	for _, s := range stmts {
		switch x := s.(type) {
		case *If:
			x.Then = inlineMovableTemps(x.Then)
			x.Else = inlineMovableTemps(x.Else)
		case *While:
			x.Body = inlineMovableTemps(x.Body)
		case *DoWhile:
			x.Body = inlineMovableTemps(x.Body)
		case *For:
			x.Init = inlineMovableTemps(x.Init)
			x.Post = inlineMovableTemps(x.Post)
			x.Body = inlineMovableTemps(x.Body)
		case *ForOf:
			x.Body = inlineMovableTemps(x.Body)
		case *Switch:
			for i := range x.Cases {
				x.Cases[i].Body = inlineMovableTemps(x.Cases[i].Body)
			}
		case *Try:
			x.Body = inlineMovableTemps(x.Body)
			for i := range x.Catches {
				x.Catches[i].Body = inlineMovableTemps(x.Catches[i].Body)
			}
			x.Finally = inlineMovableTemps(x.Finally)
		}
	}
	raw := rawText(stmts)
	out := stmts[:0]
	for i := 0; i < len(stmts); {
		if i+1 < len(stmts) {
			if l, ok := stmts[i].(*Let); ok && l.Value != nil && tempName(l.Name) &&
				!strings.Contains(raw, l.Name) && optExprUses(l.Value, l.Name) == 0 &&
				movableTempExpr(l.Value) {
				next := stmts[i+1]
				if optStmtUses(next, l.Name) == 1 && !conditionalUseStmt(next, l.Name) &&
					!strings.Contains(rawText([]Stmt{next}), l.Name) &&
					countUsesInListExcept(stmts, l.Name, i, -1) == 1 {
					found, safe := optStmtUseSafe(next, l.Name)
					if found && safe {
						out = append(out, substStmtOpt(next, l.Name, l.Value))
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
