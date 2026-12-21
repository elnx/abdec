package decomp

import "strings"

// foldAccDiamonds folds compiler accumulator diamonds that materialize a
// branch value through a register temporaries `$accN`:
//
//	if (cond) { $acc = thenVal; } else { $acc = elseVal; }
//	use($acc)
//
// When the accumulator has exactly one read and the read sits in a leading,
// evaluation-order-preserving position of the immediately following statement,
// the diamond and the read are replaced by the equivalent ternary/direct value
// in place:
//
//	use(cond ? thenVal : elseVal)
//
// Opposite boolean arms simplify to the condition or its negation, so a pure
// accumulator storing `!cond` becomes a direct assignment. When the
// accumulator has several reads (or its single read is not in a position that
// can be moved safely), the if/else itself still collapses to one conditional
// assignment `$acc = cond ? thenVal : elseVal`, which evaluates the condition
// and the selected arm exactly as before.
//
// The pass only rewrites `$accN` names. It leaves diamonds with missing
// branches, extra statements in an arm, self references, additional stores of
// the same name, opaque raw mentions, or non-leading uses untouched.
func foldAccDiamonds(stmts []Stmt) []Stmt {
	if len(stmts) < 2 {
		return stmts
	}
	uses := map[string]int{}
	for _, s := range stmts {
		collectReadUses(s, uses)
	}
	stores := accTempStoreCounts(stmts)
	raw := cleanupOpaqueText(stmts)
	changed := false
	out := foldAccDiamondList(stmts, uses, stores, raw, &changed)
	if changed {
		// Folding can introduce a negated condition into a value context;
		// simplify newly exposed boolean forms in the same pass.
		out = simplifyBoolConditions(out)
	}
	return out
}

// accTempStoreCounts counts every assignment/initialization of a compiler
// accumulator name in the statement tree. Declarations without a value do not
// count because they do not store a value.
func accTempStoreCounts(stmts []Stmt) map[string]int {
	counts := map[string]int{}
	forEachStmt(stmts, func(s Stmt) {
		switch x := s.(type) {
		case *Let:
			if strings.HasPrefix(x.Name, "$acc") && x.Value != nil {
				counts[x.Name]++
			}
		case *Assign:
			if v, ok := x.Target.(*Var); ok && strings.HasPrefix(v.Name, "$acc") {
				counts[v.Name]++
			}
		}
	})
	return counts
}

func foldAccDiamondList(stmts []Stmt, uses, stores map[string]int, raw string, changed *bool) []Stmt {
	for _, s := range stmts {
		switch x := s.(type) {
		case *If:
			x.Then = foldAccDiamondList(x.Then, uses, stores, raw, changed)
			x.Else = foldAccDiamondList(x.Else, uses, stores, raw, changed)
		case *While:
			x.Body = foldAccDiamondList(x.Body, uses, stores, raw, changed)
		case *DoWhile:
			x.Body = foldAccDiamondList(x.Body, uses, stores, raw, changed)
		case *For:
			x.Init = foldAccDiamondList(x.Init, uses, stores, raw, changed)
			x.Post = foldAccDiamondList(x.Post, uses, stores, raw, changed)
			x.Body = foldAccDiamondList(x.Body, uses, stores, raw, changed)
		case *ForOf:
			x.Body = foldAccDiamondList(x.Body, uses, stores, raw, changed)
		case *Switch:
			for i := range x.Cases {
				x.Cases[i].Body = foldAccDiamondList(x.Cases[i].Body, uses, stores, raw, changed)
			}
		case *Try:
			x.Body = foldAccDiamondList(x.Body, uses, stores, raw, changed)
			for i := range x.Catches {
				x.Catches[i].Body = foldAccDiamondList(x.Catches[i].Body, uses, stores, raw, changed)
			}
			x.Finally = foldAccDiamondList(x.Finally, uses, stores, raw, changed)
		}
	}
	out := make([]Stmt, 0, len(stmts))
	for i := 0; i < len(stmts); {
		if repl, consumed, ok := foldAccPushdownAt(stmts, i, uses, stores, raw); ok {
			*changed = true
			out = append(out, repl...)
			i += consumed
			continue
		}
		if i+1 < len(stmts) {
			if d, ok := stmts[i].(*If); ok {
				if repl, consumed, ok := foldAccDiamondAt(d, stmts, i, uses, stores, raw); ok {
					*changed = true
					out = append(out, repl...)
					i += consumed
					continue
				}
			}
		}
		if i+2 < len(stmts) {
			if l, ok := stmts[i].(*Let); ok && l.Value == nil &&
				strings.HasPrefix(l.Name, "$acc") && l.Name != "" {
				if d, ok := stmts[i+1].(*If); ok {
					if repl, consumed, ok := foldAccDiamondWithDecl(l, d, stmts, i, uses, stores, raw); ok {
						*changed = true
						out = append(out, repl...)
						i += consumed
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

// foldAccPushdownAt folds the default-initializer accumulator diamond whose
// false arm performs work before storing the accumulator:
//
//	let $acc;
//	if (cond) { $acc = thenVal; }
//	else { pre...; $acc = elseVal; }
//	use($acc)
//
// The single-use consumer is pushed into both arms in place of the accumulator
// store, giving
//
//	if (cond) { use(thenVal); }
//	else { pre...; use(elseVal); }
//
// Evaluation order, the number of property reads, and every allocation in the
// arms are preserved. The consumer shape is restricted to positions whose
// leading evaluation is inert (a simple variable callee, return/throw value, or
// bare-variable assignment), so no expression is moved across a side effect. A
// leading pure coercion statement left by condition materialization may sit
// between the declaration and the if; it is kept and later removed by
// dropNoOpExprs.
func foldAccPushdownAt(stmts []Stmt, i int, uses, stores map[string]int, raw string) ([]Stmt, int, bool) {
	if i >= len(stmts) {
		return nil, 0, false
	}
	start := i
	decl := ""
	idx := i
	if l, ok := stmts[idx].(*Let); ok && l.Value == nil &&
		strings.HasPrefix(l.Name, "$acc") && l.Name != "" {
		decl = l.Name
		idx++
	}
	var pre []Stmt
	for idx < len(stmts) {
		es, ok := stmts[idx].(*ExprStmt)
		if !ok || !dropStandaloneExpr(es.Value) {
			break
		}
		pre = append(pre, es)
		idx++
	}
	if idx+1 >= len(stmts) {
		return nil, 0, false
	}
	d, ok := stmts[idx].(*If)
	if !ok || d.Cond == nil {
		return nil, 0, false
	}
	// Handle the false-arm prelude shape; bare two-arm diamonds and
	// then-arm preludes stay with the conservative folds below.
	if len(d.Then) != 1 || len(d.Else) < 2 {
		return nil, 0, false
	}
	thenName, thenPre, thenVal, ok := splitArmAccStore(d.Then)
	if !ok {
		return nil, 0, false
	}
	elseName, elsePre, elseVal, ok := splitArmAccStore(d.Else)
	if !ok || thenName != elseName || !strings.HasPrefix(thenName, "$acc") {
		return nil, 0, false
	}
	name := thenName
	if decl != "" && decl != name {
		return nil, 0, false
	}
	if mentionsIdent(raw, name) || uses[name] != 1 || stores[name] != 2 {
		return nil, 0, false
	}
	if optExprUses(d.Cond, name) > 0 || optExprUses(thenVal, name) > 0 || optExprUses(elseVal, name) > 0 {
		return nil, 0, false
	}
	for _, group := range [][]Stmt{pre, thenPre, elsePre} {
		for _, s := range group {
			if optStmtUses(s, name) > 0 {
				return nil, 0, false
			}
		}
	}
	useIdx := idx + 1
	use := stmts[useIdx]
	if optStmtUses(use, name) != 1 {
		return nil, 0, false
	}
	useThen, ok := pushAccUseStmt(use, name, thenVal)
	if !ok {
		return nil, 0, false
	}
	useElse, ok := pushAccUseStmt(use, name, elseVal)
	if !ok {
		return nil, 0, false
	}
	thenBody := make([]Stmt, 0, len(thenPre)+1)
	thenBody = append(thenBody, thenPre...)
	thenBody = append(thenBody, useThen)
	elseBody := make([]Stmt, 0, len(elsePre)+1)
	elseBody = append(elseBody, elsePre...)
	elseBody = append(elseBody, useElse)
	repl := make([]Stmt, 0, len(pre)+1)
	repl = append(repl, pre...)
	repl = append(repl, &If{Cond: d.Cond, Then: thenBody, Else: elseBody})
	uses[name] = 0
	stores[name] = 0
	return repl, useIdx - start + 1, true
}

// splitArmAccStore splits an arm into its leading statements and the final
// accumulator assignment.
func splitArmAccStore(arm []Stmt) (string, []Stmt, Expr, bool) {
	if len(arm) == 0 {
		return "", nil, nil, false
	}
	a, ok := arm[len(arm)-1].(*Assign)
	if !ok || a.Value == nil {
		return "", nil, nil, false
	}
	v, ok := a.Target.(*Var)
	if !ok || v.Name == "" {
		return "", nil, nil, false
	}
	return v.Name, arm[:len(arm)-1], a.Value, true
}

// pushAccUseStmt substitutes value for the single leading read of name in a
// bag of consumer shapes where evaluating the value at the read position is
// equivalent to evaluating it in the preceding arm. Simple variable callees and
// bare-variable targets have no observable evaluation before the value.
func pushAccUseStmt(use Stmt, name string, value Expr) (Stmt, bool) {
	switch x := use.(type) {
	case *ExprStmt:
		call, ok := x.Value.(*Call)
		if !ok {
			return nil, false
		}
		callee, ok := call.Callee.(*Var)
		if !ok || callee.Name == "" || len(call.Args) != 1 {
			return nil, false
		}
		arg, ok := call.Args[0].(*Var)
		if !ok || arg.Name != name {
			return nil, false
		}
		return &ExprStmt{Value: &Call{
			Callee: &Var{Name: callee.Name},
			Args:   []Expr{value},
		}}, true
	case *Return:
		v, ok := x.Value.(*Var)
		if !ok || v.Name != name {
			return nil, false
		}
		return &Return{Value: value}, true
	case *Throw:
		v, ok := x.Value.(*Var)
		if !ok || v.Name != name {
			return nil, false
		}
		return &Throw{Value: value}, true
	case *Assign:
		target, ok := x.Target.(*Var)
		if !ok || target.Name == "" {
			return nil, false
		}
		v, ok := x.Value.(*Var)
		if !ok || v.Name != name {
			return nil, false
		}
		return &Assign{Target: &Var{Name: target.Name}, Value: value}, true
	}
	return nil, false
}

// foldAccDiamondAt rewrites a bare diamond (no preceding declaration).
func foldAccDiamondAt(d *If, stmts []Stmt, i int, uses, stores map[string]int, raw string) ([]Stmt, int, bool) {
	name, thenVal, elseVal, ok := accDiamondValues(d)
	if !ok {
		return nil, 0, false
	}
	if d.Cond == nil || optExprUses(d.Cond, name) > 0 ||
		optExprUses(thenVal, name) > 0 || optExprUses(elseVal, name) > 0 {
		return nil, 0, false
	}
	if uses[name] <= 0 || stores[name] != 2 || mentionsIdent(raw, name) {
		return nil, 0, false
	}
	truth := accTruthExpr(d.Cond, thenVal, elseVal)
	if truth == nil {
		return nil, 0, false
	}
	if uses[name] == 1 {
		next := stmts[i+1]
		if subst, ok := substAccLeading(next, name, truth); ok {
			uses[name] = 0
			stores[name] = 0
			return []Stmt{subst}, 2, true
		}
	}
	// Multiple reads (or a single read in a non-leading/conditional position)
	// still collapse the branch into one conditional assignment. The
	// declaration is restored by the hoisting pass when no source declaration
	// exists.
	stores[name] = 1
	return []Stmt{&Assign{Target: varExpr(name), Value: truth}}, 1, true
}

// foldAccDiamondWithDecl handles a bare local declaration immediately before
// the diamond. A single-use read removes both statements; otherwise the
// declaration receives the folded ternary value directly.
func foldAccDiamondWithDecl(l *Let, d *If, stmts []Stmt, i int, uses, stores map[string]int, raw string) ([]Stmt, int, bool) {
	name, thenVal, elseVal, ok := accDiamondValues(d)
	if !ok || name != l.Name || d.Cond == nil {
		return nil, 0, false
	}
	if optExprUses(d.Cond, name) > 0 ||
		optExprUses(thenVal, name) > 0 || optExprUses(elseVal, name) > 0 {
		return nil, 0, false
	}
	if uses[name] <= 0 || stores[name] != 2 || mentionsIdent(raw, name) {
		return nil, 0, false
	}
	truth := accTruthExpr(d.Cond, thenVal, elseVal)
	if truth == nil {
		return nil, 0, false
	}
	if uses[name] == 1 {
		next := stmts[i+2]
		if subst, ok := substAccLeading(next, name, truth); ok {
			uses[name] = 0
			stores[name] = 0
			return []Stmt{subst}, 3, true
		}
	}
	stores[name] = 1
	if l.Decl {
		return []Stmt{&Let{Name: name, Type: l.Type, Value: truth, Decl: true}}, 2, true
	}
	return []Stmt{&Assign{Target: varExpr(name), Value: truth}}, 2, true
}

// accDiamondValues validates an if/else whose only arm statements assign the
// same accumulator.
func accDiamondValues(d *If) (string, Expr, Expr, bool) {
	if d == nil || d.Cond == nil || len(d.Then) != 1 || len(d.Else) != 1 {
		return "", nil, nil, false
	}
	name, thenVal, ok := accArmAssign(d.Then[0])
	if !ok || !strings.HasPrefix(name, "$acc") {
		return "", nil, nil, false
	}
	elseName, elseVal, ok := accArmAssign(d.Else[0])
	if !ok || elseName != name {
		return "", nil, nil, false
	}
	return name, thenVal, elseVal, true
}

func accArmAssign(s Stmt) (string, Expr, bool) {
	a, ok := s.(*Assign)
	if !ok || a.Value == nil {
		return "", nil, false
	}
	v, ok := a.Target.(*Var)
	if !ok || v.Name == "" {
		return "", nil, false
	}
	return v.Name, a.Value, true
}

// substAccLeading substitutes truth into the single leading read of name in
// next. Only statement forms whose leading operand evaluation order matches
// the position of the diamond are accepted.
func substAccLeading(next Stmt, name string, truth Expr) (Stmt, bool) {
	switch x := next.(type) {
	case *Let:
		if x.Value == nil || x.Name == name {
			return nil, false
		}
		if !accExprReplFits(x.Value, name, truth) {
			return nil, false
		}
		x.Value = substExprOpt(x.Value, name, truth)
		return x, true
	case *Assign:
		if x.Value == nil || countUsesInExpr(x.Target, name) > 0 {
			return nil, false
		}
		if !accAssignTargetSafe(x.Target, truth) {
			return nil, false
		}
		if !accExprReplFits(x.Value, name, truth) {
			return nil, false
		}
		x.Value = substExprOpt(x.Value, name, truth)
		return x, true
	case *ExprStmt:
		if x.Value == nil || !accExprReplFits(x.Value, name, truth) {
			return nil, false
		}
		x.Value = substExprOpt(x.Value, name, truth)
		return x, true
	case *Return:
		if x.Value == nil || !accExprReplFits(x.Value, name, truth) {
			return nil, false
		}
		x.Value = substExprOpt(x.Value, name, truth)
		return x, true
	case *Throw:
		if x.Value == nil || !accExprReplFits(x.Value, name, truth) {
			return nil, false
		}
		x.Value = substExprOpt(x.Value, name, truth)
		return x, true
	case *If:
		if x.Cond == nil || !accExprReplFits(x.Cond, name, truth) {
			return nil, false
		}
		x.Cond = substExprOpt(x.Cond, name, truth)
		return x, true
	}
	return nil, false
}

// accExprReplFits reports whether the single read of name in e is unconditional
// and is evaluated before any other expression in e. That keeps the original
// diamond's evaluation order: cond, then the selected arm, then the rest of the
// consumer.
func accExprReplFits(e Expr, name string, truth Expr) bool {
	if countUsesInExpr(e, name) != 1 || conditionalUse(e, name) {
		return false
	}
	if !accLeadingUse(e, name) {
		return false
	}
	return !substExprUnsafeForValue(e, name, truth)
}

// valueNeedsPostfixParens reports whether the expression renderer requires
// parentheses when the value is used as a property/index base or call callee.
// Unary and await nodes write themselves without consulting the parent
// precedence, so substituting them directly into such a position would render
// incorrectly.
func valueNeedsPostfixParens(e Expr) bool {
	switch e.(type) {
	case *Un, *Await, *Arrow, *ObjectLit, *ArrayLit, *Raw, *ProtocolExpr:
		return true
	}
	return false
}

// substExprUnsafeForValue reports whether substituting value for name in e
// would place a precedence-sensitive value directly in a postfix-base or
// callee position.
func substExprUnsafeForValue(e Expr, name string, value Expr) bool {
	if !valueNeedsPostfixParens(value) {
		return false
	}
	var walk func(Expr, bool) bool
	walk = func(e Expr, postfix bool) bool {
		switch x := e.(type) {
		case *Var:
			return postfix && x.Name == name
		case *Prop:
			return walk(x.Obj, true)
		case *Index:
			return walk(x.Obj, true) || walk(x.Idx, false)
		case *Call:
			if walk(x.Callee, true) {
				return true
			}
			for _, a := range x.Args {
				if walk(a, false) {
					return true
				}
			}
		case *New:
			if walk(x.Callee, true) {
				return true
			}
			for _, a := range x.Args {
				if walk(a, false) {
					return true
				}
			}
		case *Bin:
			return walk(x.L, false) || walk(x.R, false)
		case *Un:
			return walk(x.X, postfix)
		case *Ternary:
			return walk(x.Cond, false) || walk(x.Then, false) || walk(x.Else, false)
		case *Cast:
			return walk(x.X, false)
		case *Await:
			return walk(x.X, postfix)
		case *ObjectLit:
			for _, f := range x.Fields {
				if walk(f.Value, false) {
					return true
				}
			}
		case *ArrayLit:
			for _, el := range x.Elems {
				if walk(el, false) {
					return true
				}
			}
		}
		return false
	}
	return walk(e, false)
}

func accLeadingUse(e Expr, name string) bool {
	switch x := e.(type) {
	case *Var:
		return x.Name == name
	case *Prop:
		return accLeadingUse(x.Obj, name)
	case *Index:
		return accLeadingUse(x.Obj, name)
	case *Call:
		if v, ok := x.Callee.(*Var); ok && v.Name == name {
			// A direct callee replacement would change `this` binding in
			// sloppy callers.
			return false
		}
		return accLeadingUse(x.Callee, name)
	case *New:
		if v, ok := x.Callee.(*Var); ok && v.Name == name {
			return false
		}
		return accLeadingUse(x.Callee, name)
	case *Bin:
		return accLeadingUse(x.L, name)
	case *Un:
		switch strings.TrimSpace(x.Op) {
		case "delete", "++", "--", "yield", "await":
			return false
		}
		return accLeadingUse(x.X, name)
	case *Await:
		return accLeadingUse(x.X, name)
	case *Ternary:
		return accLeadingUse(x.Cond, name)
	case *Cast:
		return accLeadingUse(x.X, name)
	}
	return false
}

// accAssignTargetSafe reports whether evaluating target before the substituted
// condition cannot observe the reordering. Bare variables only resolve a
// binding; `this`, compiler-temp, and constant-index targets evaluate an
// inexpensive reference whose base is not user-observable. The truth value is
// checked so a compiler-temp base is not read while its own base is mentioned
// by the moved diamond.
func accAssignTargetSafe(target Expr, truth Expr) bool {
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
		return strings.HasPrefix(v.Name, "$") && countUsesInExpr(truth, v.Name) == 0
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
		return strings.HasPrefix(v.Name, "$") && countUsesInExpr(truth, v.Name) == 0
	}
	return false
}
