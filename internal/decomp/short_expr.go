package decomp

import "strings"

// recoverShortCircuit folds expression-level short-circuit branches back into
// && / ||. The compiler lowers `a && b` to a temporary accumulator,
//
//	let $acc0 = !a;
//	if (!a) { $acc0 = a; } else { $acc0 = b; }
//	return $acc0;
//
// which is semantically the same as `return a && b;`. The pass only rewrites
// the exact accumulator shape and declines whenever a branch carries extra
// effects, so ordinary conditionals are left alone.
func (d *dctx) recoverShortCircuit(stmts []Stmt) []Stmt {
	return scExprVisit(stmts)
}

// scExprVisit folds short-circuit patterns in nested statement lists and
// then in the list itself, bottom-up.
func scExprVisit(stmts []Stmt) []Stmt {
	for _, s := range stmts {
		switch x := s.(type) {
		case *If:
			x.Then = scExprVisit(x.Then)
			x.Else = scExprVisit(x.Else)
		case *While:
			x.Body = scExprVisit(x.Body)
		case *DoWhile:
			x.Body = scExprVisit(x.Body)
		case *For:
			x.Init = scExprVisit(x.Init)
			x.Post = scExprVisit(x.Post)
			x.Body = scExprVisit(x.Body)
		case *ForOf:
			x.Body = scExprVisit(x.Body)
		case *Switch:
			for i := range x.Cases {
				x.Cases[i].Body = scExprVisit(x.Cases[i].Body)
			}
		case *Try:
			x.Body = scExprVisit(x.Body)
			for i := range x.Catches {
				x.Catches[i].Body = scExprVisit(x.Catches[i].Body)
			}
			x.Finally = scExprVisit(x.Finally)
		}
	}
	stmts = scExprFoldList(stmts)
	return scExprPrune(stmts)
}

// scExprFoldList rewrites accumulator patterns in one statement list.
func scExprFoldList(stmts []Stmt) []Stmt {
	for i := 0; i+1 < len(stmts); {
		l, ok := stmts[i].(*Let)
		if !ok || l.Value == nil || (strings.HasPrefix(l.Name, "$") && !strings.HasPrefix(l.Name, "$acc")) {
			i++
			continue
		}
		named := !strings.HasPrefix(l.Name, "$")
		if named && !tempSafe(l.Value) {
			i++
			continue
		}
		cond, ok := stmts[i+1].(*If)
		if !ok || !scExprSameExpr(l.Value, cond.Cond) {
			i++
			continue
		}
		thenVal, ok := scExprBranchValue(cond.Then, l.Name)
		if !ok {
			i++
			continue
		}
		elseVal, dead, ok := scExprElseValue(cond.Else, l.Name)
		if !ok {
			i++
			continue
		}
		bin, ok := scExprCombine(cond.Cond, thenVal, elseVal)
		if !ok {
			i++
			continue
		}
		rest := make([]Stmt, 0, len(stmts)-2)
		rest = append(rest, stmts[:i]...)
		rest = append(rest, stmts[i+2:]...)

		uses := 0
		for _, s := range rest {
			uses += countUses(s, l.Name)
		}
		// Keep the statement if its value is never read: dropping it could
		// also drop a conditional call in one of the branches. Replacing an
		// assignment target with an expression would produce invalid source.
		if uses == 0 || scExprAssignsTo(rest, l.Name) {
			i++
			continue
		}
		// Ordered reads, calls and other effectful values must be evaluated
		// exactly as often and at the same point as before: only sink them
		// once into the immediately following statement when that statement
		// evaluates its value first and has a plain assignment target. A
		// value that is safe to duplicate still cannot be moved past a write
		// to any variable it reads.
		safe := tempSafe(bin)
		if !safe {
			if uses != 1 || i+2 >= len(stmts) || !scExprSink(stmts[i+2], l.Name) {
				i++
				continue
			}
		}
		reads := map[string]int{}
		addUses(bin, reads)
		if scExprClobbersReads(rest, reads) {
			i++
			continue
		}
		raw := rawText(stmts)
		if !scExprDeadSafe(dead, cond.Cond, bin, rest, raw) {
			i++
			continue
		}
		for j := range rest {
			rest[j] = substStmt(rest[j], l.Name, bin)
		}
		stmts = rest
		// Retry the same index: several patterns may follow each other.
	}
	return stmts
}

// scExprBranchValue accepts a branch that only assigns the accumulator.
func scExprBranchValue(stmts []Stmt, name string) (Expr, bool) {
	if len(stmts) != 1 {
		return nil, false
	}
	return scExprAccValue(stmts[0], name)
}

// scExprElseValue folds the else branch. Besides the accumulator
// assignment it allows dead spills that the compiler inserted for the branch
// value: a single-use `$t = expr` binding and pure materialization
// assignments. It returns the names of removed materialization assignments so
// the caller can verify they are not read anywhere else.
func scExprElseValue(stmts []Stmt, name string) (Expr, []string, bool) {
	if len(stmts) == 0 {
		return nil, nil, false
	}
	last, ok := scExprAccValue(stmts[len(stmts)-1], name)
	if !ok {
		return nil, nil, false
	}
	bindings := map[string]Expr{}
	var dead []string
	type assignPair struct {
		name string
		expr Expr
	}
	var spilled []assignPair
	for _, s := range stmts[:len(stmts)-1] {
		switch x := s.(type) {
		case *Let:
			if !strings.HasPrefix(x.Name, "$t") || x.Value == nil {
				return nil, nil, false
			}
			if _, dup := bindings[x.Name]; dup {
				return nil, nil, false
			}
			bindings[x.Name] = x.Value
		case *Assign:
			target, ok := x.Target.(*Var)
			if !ok || !pureExpr(x.Value) {
				return nil, nil, false
			}
			dead = append(dead, target.Name)
			spilled = append(spilled, assignPair{name: target.Name, expr: x.Value})
		default:
			return nil, nil, false
		}
	}
	value, used, ok := scExprResolve(last, bindings)
	if !ok {
		return nil, nil, false
	}
	for n, v := range bindings {
		if !pureExpr(v) && used[n] != 1 {
			return nil, nil, false
		}
	}
	for _, sp := range spilled {
		if countUsesInExpr(value, sp.name) > 0 || countUsesInExpr(sp.expr, sp.name) > 0 {
			return nil, nil, false
		}
	}
	return value, dead, true
}

// scExprAccValue matches `name = value` or `let name = value`.
func scExprAccValue(s Stmt, name string) (Expr, bool) {
	switch x := s.(type) {
	case *Assign:
		target, ok := x.Target.(*Var)
		if !ok || target.Name != name {
			return nil, false
		}
		return x.Value, true
	case *Let:
		if x.Name != name || x.Value == nil {
			return nil, false
		}
		return x.Value, true
	}
	return nil, false
}

// scExprResolve replaces direct references to branch temporaries with
// their values. Nested references are rejected conservatively.
func scExprResolve(e Expr, bindings map[string]Expr) (Expr, map[string]int, bool) {
	used := map[string]int{}
	var resolve func(Expr) (Expr, bool)
	resolve = func(e Expr) (Expr, bool) {
		v, ok := e.(*Var)
		if !ok {
			return e, true
		}
		val, ok := bindings[v.Name]
		if !ok {
			return e, true
		}
		if used[v.Name] != 0 {
			// The temporary is read twice; substituting it would duplicate
			// its initializer.
			return nil, false
		}
		used[v.Name]++
		return resolve(val)
	}
	out, ok := resolve(e)
	if !ok {
		return nil, nil, false
	}
	for name := range bindings {
		if countUsesInExpr(out, name) > 0 {
			return nil, nil, false
		}
	}
	return out, used, true
}

// scExprCombine turns the branch values into the matching binary
// operator. The condition must be a truthy test of one of the branch values.
func scExprCombine(cond, thenVal, elseVal Expr) (Expr, bool) {
	target, positive := scExprTestTarget(cond)
	if target == nil {
		return nil, false
	}
	// The tested value is evaluated again by the taken branch, so it must be
	// pure for the fold to preserve its evaluation count.
	if scExprSameExpr(target, thenVal) && pureExpr(target) {
		op := "||"
		if !positive {
			op = "&&"
		}
		return &Bin{Op: op, L: thenVal, R: elseVal}, true
	}
	if scExprSameExpr(target, elseVal) && pureExpr(target) {
		op := "&&"
		if !positive {
			op = "||"
		}
		return &Bin{Op: op, L: elseVal, R: thenVal}, true
	}
	return nil, false
}

// scExprTestTarget peels `!` prefixes and reports the tested expression
// and whether the test is positive (`x` / `!!x`).
func scExprTestTarget(e Expr) (Expr, bool) {
	positive := true
	for {
		u, ok := e.(*Un)
		if !ok {
			break
		}
		switch u.Op {
		case "!":
			positive = !positive
			e = u.X
		case "!!":
			e = u.X
		default:
			return e, positive
		}
	}
	if e == nil {
		return nil, false
	}
	return e, positive
}

func scExprSameExpr(a, b Expr) bool {
	if a == nil || b == nil {
		return a == nil && b == nil
	}
	return exprString(a) == exprString(b)
}

// scExprAssignsTo reports whether name is used as an assignment target,
// where substituting an expression would be invalid.
func scExprAssignsTo(stmts []Stmt, name string) bool {
	for _, s := range stmts {
		switch x := s.(type) {
		case *Assign:
			if v, ok := x.Target.(*Var); ok && v.Name == name {
				return true
			}
		case *Let:
			if x.Name == name {
				return true
			}
		case *If:
			if scExprAssignsTo(x.Then, name) || scExprAssignsTo(x.Else, name) {
				return true
			}
		case *While:
			if scExprAssignsTo(x.Body, name) {
				return true
			}
		case *DoWhile:
			if scExprAssignsTo(x.Body, name) {
				return true
			}
		case *For:
			if scExprAssignsTo(x.Init, name) || scExprAssignsTo(x.Post, name) ||
				scExprAssignsTo(x.Body, name) {
				return true
			}
		case *ForOf:
			if x.Decl == name || scExprAssignsTo(x.Body, name) {
				return true
			}
		case *Switch:
			for _, c := range x.Cases {
				if scExprAssignsTo(c.Body, name) {
					return true
				}
			}
		case *Try:
			if scExprAssignsTo(x.Body, name) {
				return true
			}
			for _, c := range x.Catches {
				if scExprAssignsTo(c.Body, name) {
					return true
				}
			}
			if scExprAssignsTo(x.Finally, name) {
				return true
			}
		}
	}
	return false
}

// scExprSink reports whether s uses name as its whole value, which is
// the only position where an effectful replacement is evaluated exactly once.
func scExprSink(s Stmt, name string) bool {
	var value Expr
	switch x := s.(type) {
	case *Assign:
		// Evaluating an assignment target before its value can reorder side
		// effects or receiver lookups relative to the folded expression.
		if _, ok := x.Target.(*Var); !ok {
			return false
		}
		value = x.Value
	case *ExprStmt:
		value = x.Value
	case *Return:
		value = x.Value
	case *Let:
		value = x.Value
	default:
		return false
	}
	v, ok := value.(*Var)
	return ok && v.Name == name
}

// scExprClobbersReads reports whether any variable read by the folded value is
// assigned somewhere in the remaining statements or mentioned in opaque raw
// text. Substituting past such a write would observe the new value.
func scExprClobbersReads(stmts []Stmt, reads map[string]int) bool {
	if len(reads) == 0 {
		return false
	}
	writes := map[string]bool{}
	scStmtWrites(stmts, writes)
	for name := range reads {
		if writes[name] {
			return true
		}
	}
	if raw := rawText(stmts); raw != "" {
		for name := range reads {
			if mentionsIdent(raw, name) {
				return true
			}
		}
	}
	return false
}

func scStmtWrites(stmts []Stmt, out map[string]bool) {
	for _, s := range stmts {
		switch x := s.(type) {
		case *Let:
			if x.Name != "" {
				out[x.Name] = true
			}
			scExprWrites(x.Value, out)
		case *Assign:
			if v, ok := x.Target.(*Var); ok && v.Name != "" {
				out[v.Name] = true
			} else {
				scExprWrites(x.Target, out)
			}
			scExprWrites(x.Value, out)
		case *ExprStmt:
			scExprWrites(x.Value, out)
		case *Return:
			scExprWrites(x.Value, out)
		case *Throw:
			scExprWrites(x.Value, out)
		case *If:
			scExprWrites(x.Cond, out)
			scStmtWrites(x.Then, out)
			scStmtWrites(x.Else, out)
		case *While:
			scExprWrites(x.Cond, out)
			scStmtWrites(x.Body, out)
		case *DoWhile:
			scExprWrites(x.Cond, out)
			scStmtWrites(x.Body, out)
		case *For:
			scStmtWrites(x.Init, out)
			scExprWrites(x.Cond, out)
			scStmtWrites(x.Post, out)
			scStmtWrites(x.Body, out)
		case *ForOf:
			if x.Decl != "" {
				out[x.Decl] = true
			}
			scExprWrites(x.Iterable, out)
			scStmtWrites(x.Body, out)
		case *Switch:
			scExprWrites(x.Discriminant, out)
			for _, c := range x.Cases {
				scExprWrites(c.Value, out)
				scStmtWrites(c.Body, out)
			}
		case *Try:
			scStmtWrites(x.Body, out)
			for _, c := range x.Catches {
				if c.Param != "" {
					out[c.Param] = true
				}
				scStmtWrites(c.Body, out)
			}
			scStmtWrites(x.Finally, out)
		}
	}
}

func scExprWrites(e Expr, out map[string]bool) {
	switch x := e.(type) {
	case nil, *Const, *Var, *Raw:
	case *Prop:
		scExprWrites(x.Obj, out)
	case *Index:
		scExprWrites(x.Obj, out)
		scExprWrites(x.Idx, out)
	case *Call:
		scExprWrites(x.Callee, out)
		for _, a := range x.Args {
			scExprWrites(a, out)
		}
	case *New:
		scExprWrites(x.Callee, out)
		for _, a := range x.Args {
			scExprWrites(a, out)
		}
	case *Bin:
		scExprWrites(x.L, out)
		scExprWrites(x.R, out)
	case *Un:
		if x.Op == "++" || x.Op == "--" {
			if v, ok := x.X.(*Var); ok && v.Name != "" {
				out[v.Name] = true
			}
		}
		scExprWrites(x.X, out)
	case *Ternary:
		scExprWrites(x.Cond, out)
		scExprWrites(x.Then, out)
		scExprWrites(x.Else, out)
	case *ObjectLit:
		for _, f := range x.Fields {
			scExprWrites(f.Value, out)
		}
	case *ArrayLit:
		for _, el := range x.Elems {
			scExprWrites(el, out)
		}
	case *Await:
		scExprWrites(x.X, out)
	case *Cast:
		scExprWrites(x.X, out)
	case *Arrow:
		if x.Result != nil {
			scExprWrites(x.Result, out)
		} else {
			scStmtWrites(x.Body, out)
		}
	case *ProtocolExpr:
		scExprWrites(x.Target, out)
	}
}

// scExprDeadSafe verifies that the materialization targets removed from
// the else branch are not read by the condition, the folded value, or the
// statements that follow.
func scExprDeadSafe(dead []string, cond, bin Expr, rest []Stmt, raw string) bool {
	for _, name := range dead {
		if countUsesInExpr(cond, name) > 0 || countUsesInExpr(bin, name) > 0 {
			return false
		}
		if strings.Contains(raw, name) {
			return false
		}
		for _, s := range rest {
			if countUses(s, name) > 0 {
				return false
			}
		}
	}
	return true
}

// scExprPrune drops locals that became unused after folding. It mirrors
// cleanup's unused-declaration rule so the pass does not retain spills such as
// `let v7;` that only fed the removed branch.
func scExprPrune(stmts []Stmt) []Stmt {
	uses := map[string]int{}
	for _, s := range stmts {
		collectUses(s, uses)
	}
	raw := rawText(stmts)
	for i := 0; i < len(stmts); {
		l, ok := stmts[i].(*Let)
		if !ok || l.Name == "" || strings.HasPrefix(l.Name, "$") {
			i++
			continue
		}
		if uses[l.Name] == 0 && !strings.Contains(raw, l.Name) &&
			(l.Value == nil || pureExpr(l.Value)) {
			delete(uses, l.Name)
			stmts = append(stmts[:i], stmts[i+1:]...)
			continue
		}
		i++
	}
	return stmts
}
