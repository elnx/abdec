package decomp

import "testing"

func TestEnumInitIfAcceptsRecoveredDefaultInitShape(t *testing.T) {
	ctx := &moduleMainContext{enums: map[string]bool{"RunState": true}}
	x := &If{
		Cond: varExpr("RunState"),
		Then: []Stmt{&ExprStmt{Value: &Call{Callee: varExpr("RunState"), Args: []Expr{varExpr("RunState")}}}},
		Else: []Stmt{
			&Let{Name: "$t3", Decl: true, Value: &ObjectLit{}},
			&Assign{Target: varExpr("RunState"), Value: varExpr("$t3")},
			&ExprStmt{Value: &Call{Callee: varExpr("RunState"), Args: []Expr{varExpr("$t3")}}},
		},
	}
	if !ctx.enumInitIf(x) {
		t.Fatalf("recovered enum default-init shape was rejected:\n%s", StmtsToString([]Stmt{x}))
	}
}

func TestEnumInitIfRejectsUnprovenShapes(t *testing.T) {
	ctx := &moduleMainContext{enums: map[string]bool{"RunState": true}}
	cases := []*If{
		{
			Cond: varExpr("Other"),
			Then: []Stmt{&ExprStmt{Value: &Call{Callee: varExpr("RunState")}}},
		},
		{
			Cond: varExpr("RunState"),
			Then: []Stmt{&ExprStmt{Value: &Call{Callee: varExpr("User"), Args: []Expr{varExpr("RunState")}}}},
		},
		{
			Cond: varExpr("RunState"),
			Else: []Stmt{&Assign{Target: varExpr("RunState"), Value: varExpr("userValue")}},
		},
	}
	for i, tc := range cases {
		if ctx.enumInitIf(tc) {
			t.Fatalf("case %d accepted unproven shape:\n%s", i, StmtsToString([]Stmt{tc}))
		}
	}
}
