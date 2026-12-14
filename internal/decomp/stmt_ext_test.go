package decomp

import "testing"

func TestExtendedStatementRendering(t *testing.T) {
	forStmt := &For{
		Init: []Stmt{&Let{Name: "i", Value: intExpr(0), Decl: true}},
		Cond: &Bin{Op: "<", L: varExpr("i"), R: intExpr(3)},
		Post: []Stmt{&Assign{Target: varExpr("i"), Value: &Bin{Op: "+", L: varExpr("i"), R: intExpr(1)}}},
		Body: []Stmt{&ExprStmt{Value: varExpr("body")}},
	}
	forOf := &ForOf{Decl: "v", Iterable: varExpr("items"), Body: []Stmt{&ExprStmt{Value: varExpr("use")}}}
	sw := &Switch{
		Discriminant: varExpr("x"),
		Cases: []SwitchCase{
			{Value: intExpr(1), Body: []Stmt{&Return{Value: stringExpr("one")}}},
			{Body: []Stmt{&Return{Value: stringExpr("other")}}},
		},
	}
	want := "for (let i = 0; i < 3; i = i + 1) {\n  body;\n}\n" +
		"for (const v of items) {\n  use;\n}\n" +
		"switch (x) {\n  case 1:\n    return \"one\";\n  default:\n    return \"other\";\n}\n"
	if got := StmtsToString([]Stmt{forStmt, forOf, sw}); got != want {
		t.Fatalf("got:\n%s\nwant:\n%s", got, want)
	}
}
