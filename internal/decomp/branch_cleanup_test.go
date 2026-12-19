package decomp

import (
	"strings"
	"testing"
)

// TestDropNoOpBranchShapes covers dead-branch cleanup: an empty then arm
// becomes the evaluated condition (or is dropped when pure), an empty then arm
// with an else body turns into the negated guard, and a constant false branch
// without control flow disappears.
func TestDropNoOpBranchShapes(t *testing.T) {
	stmts := []Stmt{
		&If{Cond: &Call{Callee: varExpr("f")}},
		&If{Cond: varExpr("c"), Else: []Stmt{&ExprStmt{Value: &Call{Callee: varExpr("g")}}}},
		&If{Cond: &Const{Text: "false"}, Then: []Stmt{&ExprStmt{Value: &Call{Callee: varExpr("dead")}}}},
	}
	got := StmtsToString(dropNoOpExprs(stmts))
	want := "f();\nif (!c) {\n  g();\n}\n"
	if got != want {
		t.Fatalf("branch shape output:\n%s\nwant:\n%s", got, want)
	}
}

// TestConstantOptionalChainTernaryFolds preserves semantics for an optional
// receiver known to be undefined: the constant guard folds to the else value
// instead of emitting a property read on undefined.
func TestConstantOptionalChainTernaryFolds(t *testing.T) {
	cond := &Bin{
		Op: "&&",
		L:  &Bin{Op: "!==", L: undefinedExpr(), R: nullExpr()},
		R:  &Bin{Op: "!==", L: undefinedExpr(), R: undefinedExpr()},
	}
	expr := &Ternary{
		Cond: cond,
		Then: &Prop{Obj: undefinedExpr(), Name: "release"},
		Else: undefinedExpr(),
	}
	got := exprString(simplifyBoolValue(expr))
	if got != "undefined" {
		t.Fatalf("folded ternary = %q, want undefined", got)
	}
}

// TestIdenticalTernaryWithPureCondFolds checks that a pure condition with
// identical arms collapses to one arm, while a side-effecting condition is not
// dropped.
func TestIdenticalTernaryWithPureCondFolds(t *testing.T) {
	same := &Const{Text: `"x"`}
	pure := &Ternary{Cond: varExpr("c"), Then: same, Else: same}
	if got := exprString(simplifyBoolValue(pure)); got != `"x"` {
		t.Fatalf("pure identical ternary = %q", got)
	}
	calls := &Call{Callee: varExpr("f")}
	impure := &Ternary{Cond: calls, Then: same, Else: same}
	if got := exprString(simplifyBoolValue(impure)); !strings.Contains(got, "f()") || !strings.Contains(got, "?") {
		t.Fatalf("impure identical ternary dropped its condition: %q", got)
	}
}

// TestConstantBranchKeepsProtectedThrow keeps an audit-visible throw in a
// constant branch so protected-body recovery can still see it.
func TestConstantBranchKeepsProtectedThrow(t *testing.T) {
	stmts := []Stmt{&If{Cond: &Un{Op: "!", X: &Const{Text: "true"}}, Then: []Stmt{&Throw{Value: undefinedExpr()}}}}
	got := StmtsToString(dropNoOpExprs(stmts))
	if !strings.Contains(got, "throw undefined;") {
		t.Fatalf("protected throw was pruned:\n%s", got)
	}
}
