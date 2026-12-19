package decomp

import "strings"

// fuseBoolAccDiamonds folds the hoisted boolean accumulator diamond emitted
// for a short-circuit condition:
//
//	let $acc;
//	if (cond) { $acc = true; } else { $acc = false; }
//	if ($acc || other) { ... }
//
// into
//
//	if (cond || other) { ... }
//
// The diamond must be the statement immediately before the use, so evaluating
// the condition at the use site preserves the original order relative to every
// enclosing statement. The accumulator may have only that single read; its
// declaration is then dropped by deadValueReduce once the branches are gone.
func fuseBoolAccDiamonds(stmts []Stmt, raw string) []Stmt {
	if len(stmts) < 2 {
		return stmts
	}
	uses := map[string]int{}
	for _, s := range stmts {
		collectReadUses(s, uses)
	}
	return fuseBoolAccList(stmts, uses, raw)
}

func fuseBoolAccList(stmts []Stmt, uses map[string]int, raw string) []Stmt {
	for _, s := range stmts {
		switch x := s.(type) {
		case *If:
			x.Then = fuseBoolAccList(x.Then, uses, raw)
			x.Else = fuseBoolAccList(x.Else, uses, raw)
		case *While:
			x.Body = fuseBoolAccList(x.Body, uses, raw)
		case *DoWhile:
			x.Body = fuseBoolAccList(x.Body, uses, raw)
		case *For:
			x.Init = fuseBoolAccList(x.Init, uses, raw)
			x.Post = fuseBoolAccList(x.Post, uses, raw)
			x.Body = fuseBoolAccList(x.Body, uses, raw)
		case *ForOf:
			x.Body = fuseBoolAccList(x.Body, uses, raw)
		case *Switch:
			for i := range x.Cases {
				x.Cases[i].Body = fuseBoolAccList(x.Cases[i].Body, uses, raw)
			}
		case *Try:
			x.Body = fuseBoolAccList(x.Body, uses, raw)
			for i := range x.Catches {
				x.Catches[i].Body = fuseBoolAccList(x.Catches[i].Body, uses, raw)
			}
			x.Finally = fuseBoolAccList(x.Finally, uses, raw)
		}
	}
	out := make([]Stmt, 0, len(stmts))
	for i := 0; i < len(stmts); {
		if i+1 < len(stmts) {
			if fused, ok := fuseBoolAccPair(stmts[i], stmts[i+1], uses, raw); ok {
				out = append(out, fused)
				i += 2
				continue
			}
		}
		out = append(out, stmts[i])
		i++
	}
	if len(out) == len(stmts) {
		return stmts
	}
	return out
}

// fuseBoolAccPair matches one accumulator diamond followed immediately by a
// use of the same accumulator in the leading position of an if condition.
func fuseBoolAccPair(diamond, use Stmt, uses map[string]int, raw string) (Stmt, bool) {
	d, ok := diamond.(*If)
	if !ok || d.Cond == nil || len(d.Then) != 1 || len(d.Else) != 1 {
		return nil, false
	}
	acc, thenVal, ok := accBranchAssign(d.Then[0])
	if !ok {
		return nil, false
	}
	acc2, elseVal, ok := accBranchAssign(d.Else[0])
	if !ok || acc2 != acc || !strings.HasPrefix(acc, "$acc") {
		return nil, false
	}
	if uses[acc] != 1 || strings.Contains(raw, acc) ||
		countUsesInExpr(d.Cond, acc) > 0 ||
		countUsesInExpr(thenVal, acc) > 0 || countUsesInExpr(elseVal, acc) > 0 {
		return nil, false
	}
	u, ok := use.(*If)
	if !ok || u.Cond == nil || countUsesInExpr(u.Cond, acc) != 1 {
		return nil, false
	}
	if conditionalUse(u.Cond, acc) {
		return nil, false
	}
	truth := accTruthExpr(d.Cond, thenVal, elseVal)
	if truth == nil {
		return nil, false
	}
	cond, ok := replaceLeadingAccCond(u.Cond, acc, truth)
	if !ok {
		return nil, false
	}
	u.Cond = cond
	return u, true
}

// accBranchAssign extracts one bare accumulator assignment from a branch.
func accBranchAssign(s Stmt) (string, Expr, bool) {
	switch x := s.(type) {
	case *Assign:
		v, ok := x.Target.(*Var)
		if !ok || v.Name == "" || x.Value == nil {
			return "", nil, false
		}
		return v.Name, x.Value, true
	case *Let:
		if x.Name == "" || x.Value == nil {
			return "", nil, false
		}
		return x.Name, x.Value, true
	}
	return "", nil, false
}

// accTruthExpr converts a two-branch boolean accumulator assignment into the
// equivalent truth value. Opposite boolean literals simplify to the condition
// or its negation; any other pair becomes a ternary evaluated at the same spot.
func accTruthExpr(cond, thenVal, elseVal Expr) Expr {
	tThen, thenBool := boolLiteral(thenVal)
	tElse, elseBool := boolLiteral(elseVal)
	if thenBool && elseBool && tThen != tElse {
		if tThen {
			return cond
		}
		return negateCondExpr(cond)
	}
	if thenBool && elseBool {
		return nil
	}
	return &Ternary{Cond: cond, Then: thenVal, Else: elseVal}
}

func boolLiteral(e Expr) (bool, bool) {
	c, ok := e.(*Const)
	if !ok {
		return false, false
	}
	switch c.Text {
	case "true":
		return true, true
	case "false":
		return false, true
	}
	return false, false
}

func negateCondExpr(e Expr) Expr {
	if u, ok := e.(*Un); ok {
		if op := strings.TrimSpace(u.Op); op != "" && strings.Trim(op, "!") == "" {
			if len(op) == 1 {
				return u.X
			}
			return &Un{Op: op[1:], X: u.X}
		}
	}
	return &Un{Op: "!", X: e}
}

// replaceLeadingAccCond substitutes the accumulator read when it is the first
// value evaluated by an if condition: the whole condition, a negation of it,
// or the left operand of a top-level ||/&&. Any other position could change
// when other operands are evaluated, so it is rejected.
func replaceLeadingAccCond(cond Expr, acc string, truth Expr) (Expr, bool) {
	if bin, ok := cond.(*Bin); ok && (bin.Op == "||" || bin.Op == "&&") {
		left, ok := replaceLeadingAccCond(bin.L, acc, truth)
		if !ok {
			return cond, false
		}
		return &Bin{Op: bin.Op, L: left, R: bin.R}, true
	}
	base, parity := cond, 0
	for {
		u, ok := base.(*Un)
		if !ok {
			break
		}
		op := strings.TrimSpace(u.Op)
		if op == "" || strings.Trim(op, "!") != "" {
			break
		}
		parity += len(op) % 2
		base = u.X
	}
	v, ok := base.(*Var)
	if !ok || v.Name != acc {
		return cond, false
	}
	out := truth
	if parity%2 == 1 {
		out = negateCondExpr(out)
	}
	return out, true
}
