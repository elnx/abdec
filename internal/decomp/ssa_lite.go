package decomp

import "strings"

// foldBranchValues merges branch-only assignments of one variable into a
// single ternary assignment. It complements the accumulator diamond folding in
// reduceTemps: this pass works on ordinary local variables and, when the value
// being overwritten is pure, on the declaration that precedes the branch.
//
// The pass is local and conservative. It never moves a statement across a
// label or goto, it only rewrites an if statement whose two arms each contain
// exactly one assignment to the same bare variable, and it skips opaque (Raw)
// or unknown expressions.
func foldBranchValues(stmts []Stmt) []Stmt {
	if len(stmts) == 0 {
		return stmts
	}
	foldBranchValueChildren(stmts)
	return foldBranchValueMerge(stmts)
}

// foldBranchValueChildren recurses into every nested statement list. Recursing
// before matching lets an inner if fold into an assignment, which can in turn
// allow the enclosing if to fold.
func foldBranchValueChildren(stmts []Stmt) {
	for _, s := range stmts {
		switch x := s.(type) {
		case *If:
			x.Then = foldBranchValues(x.Then)
			x.Else = foldBranchValues(x.Else)
		case *While:
			x.Body = foldBranchValues(x.Body)
		case *DoWhile:
			x.Body = foldBranchValues(x.Body)
		case *For:
			x.Init = foldBranchValues(x.Init)
			x.Post = foldBranchValues(x.Post)
			x.Body = foldBranchValues(x.Body)
		case *ForOf:
			x.Body = foldBranchValues(x.Body)
		case *Switch:
			for i := range x.Cases {
				x.Cases[i].Body = foldBranchValues(x.Cases[i].Body)
			}
		case *Try:
			x.Body = foldBranchValues(x.Body)
			for i := range x.Catches {
				x.Catches[i].Body = foldBranchValues(x.Catches[i].Body)
			}
			x.Finally = foldBranchValues(x.Finally)
		}
	}
}

// foldBranchValueMerge rewrites adjacent let/if and standalone if shapes. The
// output reuses the input backing array; folded pairs only shrink the list and
// the scan never reads an index that has already been overwritten.
func foldBranchValueMerge(stmts []Stmt) []Stmt {
	out := stmts[:0]
	for i := 0; i < len(stmts); {
		if i+1 < len(stmts) {
			if l, ok := stmts[i].(*Let); ok {
				if ifStmt, ok := stmts[i+1].(*If); ok {
					if merged, ok := foldBranchValueLet(l, ifStmt); ok {
						out = append(out, merged)
						i += 2
						continue
					}
				}
			}
		}
		if ifStmt, ok := stmts[i].(*If); ok {
			if merged, ok := foldBranchValueIf(ifStmt); ok {
				out = append(out, merged)
				i++
				continue
			}
		}
		out = append(out, stmts[i])
		i++
	}
	return out
}

// foldBranchValueIf folds "if (cond) { x = a; } else { x = b; }" into
// "x = cond ? a : b". Both arms are evaluated exactly as before, so the merge
// preserves conditional evaluation and any effects in the values.
func foldBranchValueIf(ifStmt *If) (Stmt, bool) {
	name, thenVal, ok := foldBranchValueTarget(ifStmt)
	if !ok {
		return nil, false
	}
	elseName, elseVal, ok := foldBranchValueAssign(ifStmt.Else)
	if !ok || elseName != name {
		return nil, false
	}
	if exprEqual(thenVal, elseVal) {
		if !tempSafe(ifStmt.Cond) {
			return nil, false
		}
		return &Assign{Target: varExpr(name), Value: thenVal}, true
	}
	return &Assign{
		Target: varExpr(name),
		Value:  &Ternary{Cond: ifStmt.Cond, Then: thenVal, Else: elseVal},
	}, true
}

// foldBranchValueLet folds a pure declaration that is immediately overwritten
// by both arms of an if:
//
//	let x = v;
//	if (cond) { x = a; } else { x = b; }
//
// becomes "let x = ternCond ? a : b". When the condition reads x or equals v,
// v supplies the condition because it is the value x holds at the branch. An
// unrelated condition replaces v; that is only safe when v cannot have an
// effect or throw, which tempSafe guarantees.
func foldBranchValueLet(l *Let, ifStmt *If) (Stmt, bool) {
	if l.Value == nil || l.Name == "" || strings.HasPrefix(l.Name, "$acc") {
		return nil, false
	}
	name, thenVal, ok := foldBranchValueTarget(ifStmt)
	if !ok || name != l.Name {
		return nil, false
	}
	elseName, elseVal, ok := foldBranchValueAssign(ifStmt.Else)
	if !ok || elseName != name {
		return nil, false
	}
	if !foldableBranchValue(l.Value) || optExprUses(l.Value, l.Name) > 0 {
		return nil, false
	}
	// When the arms read the variable, merging them into the initializer
	// would observe the outer/TDZ binding instead of the value just assigned.
	if optExprUses(thenVal, l.Name) > 0 || optExprUses(elseVal, l.Name) > 0 {
		return nil, false
	}
	if exprEqual(thenVal, elseVal) {
		// Identical arms make the branch result unconditional. Drop the
		// condition only when evaluating it cannot throw or run accessors;
		// otherwise keep the original if statement so its evaluation stays.
		if !tempSafe(ifStmt.Cond) || optExprUses(ifStmt.Cond, l.Name) > 0 {
			return nil, false
		}
		return &Let{Name: l.Name, Type: l.Type, Value: thenVal, Decl: l.Decl}, true
	}
	ternCond := ifStmt.Cond
	condFromSeed := false
	if v, ok := ifStmt.Cond.(*Var); ok && v.Name == l.Name {
		// The condition only reads the freshly bound variable, so the seed
		// value itself can supply the condition without re-evaluating it.
		ternCond = l.Value
		condFromSeed = true
	} else if exprEqual(ifStmt.Cond, l.Value) && tempSafe(l.Value) {
		// A structurally repeated condition evaluated the value twice in the
		// original statements. Only drop one evaluation when it is provably
		// free of effects and cannot throw.
		ternCond = l.Value
		condFromSeed = true
	}
	if !condFromSeed {
		if !tempSafe(l.Value) || optExprUses(ifStmt.Cond, l.Name) > 0 {
			return nil, false
		}
	}
	return &Let{
		Name:  l.Name,
		Type:  l.Type,
		Value: &Ternary{Cond: ternCond, Then: thenVal, Else: elseVal},
		Decl:  l.Decl,
	}, true
}

// foldBranchValueTarget validates the then arm of an if and returns the shared
// target name and value. The else arm is validated separately by
// foldBranchValueAssign.
func foldBranchValueTarget(ifStmt *If) (string, Expr, bool) {
	if ifStmt == nil || ifStmt.Cond == nil {
		return "", nil, false
	}
	name, thenVal, ok := foldBranchValueAssign(ifStmt.Then)
	if !ok {
		return "", nil, false
	}
	if !foldableBranchValue(ifStmt.Cond) || !foldableBranchValue(thenVal) {
		return "", nil, false
	}
	return name, thenVal, true
}

// foldBranchValueAssign accepts an arm that is exactly one assignment to a
// plain local variable and returns its target name and value.
func foldBranchValueAssign(stmts []Stmt) (string, Expr, bool) {
	if len(stmts) != 1 {
		return "", nil, false
	}
	a, ok := stmts[0].(*Assign)
	if !ok || a.Value == nil {
		return "", nil, false
	}
	v, ok := a.Target.(*Var)
	if !ok || v.Name == "" || strings.HasPrefix(v.Name, "$acc") {
		return "", nil, false
	}
	if !foldableBranchValue(a.Value) {
		return "", nil, false
	}
	return v.Name, a.Value, true
}

// foldableBranchValue reports whether e is a fully structured expression with
// no opaque or unknown node. Raw text cannot be inspected, so folding around
// it could drop or duplicate an effect the pass cannot see.
func foldableBranchValue(e Expr) bool {
	switch x := e.(type) {
	case *Const, *Var:
		return true
	case *Prop:
		return foldableBranchValue(x.Obj)
	case *Index:
		return foldableBranchValue(x.Obj) && foldableBranchValue(x.Idx)
	case *Call:
		if !foldableBranchValue(x.Callee) {
			return false
		}
		return foldableBranchValueList(x.Args)
	case *New:
		if !foldableBranchValue(x.Callee) {
			return false
		}
		return foldableBranchValueList(x.Args)
	case *Bin:
		return foldableBranchValue(x.L) && foldableBranchValue(x.R)
	case *Un:
		return foldableBranchValue(x.X)
	case *Ternary:
		return foldableBranchValue(x.Cond) && foldableBranchValue(x.Then) && foldableBranchValue(x.Else)
	case *ObjectLit:
		for _, f := range x.Fields {
			if !foldableBranchValue(f.Value) {
				return false
			}
		}
		return true
	case *ArrayLit:
		return foldableBranchValueList(x.Elems)
	case *Await:
		return foldableBranchValue(x.X)
	case *ProtocolExpr:
		return foldableBranchValue(x.Target)
	}
	return false
}

func foldableBranchValueList(exprs []Expr) bool {
	for _, e := range exprs {
		if !foldableBranchValue(e) {
			return false
		}
	}
	return true
}
