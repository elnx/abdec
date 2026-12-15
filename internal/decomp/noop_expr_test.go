package decomp

import "testing"

func TestDropNoOpExprs(t *testing.T) {
	stmts := []Stmt{
		&ExprStmt{Value: &Bin{Op: "===", L: intExpr(0), R: varExpr("x")}},
		&ExprStmt{Value: varExpr("x")},
		&ExprStmt{Value: &Call{Callee: varExpr("f")}},
		&ExprStmt{Value: &Prop{Obj: varExpr("x"), Name: "p"}},
		&If{Cond: varExpr("c"), Then: []Stmt{
			&ExprStmt{Value: intExpr(1)},
			&ExprStmt{Value: &Call{Callee: varExpr("g")}},
		}},
		&For{Post: []Stmt{
			&ExprStmt{Value: &Bin{Op: "+", L: varExpr("i"), R: intExpr(1)}},
			&ExprStmt{Value: &Call{Callee: varExpr("h")}},
		}},
	}
	got := StmtsToString(dropNoOpExprs(stmts))
	want := "f();\nx.p;\nif (c) {\n  g();\n}\nfor (; ; h()) {\n}\n"
	if got != want {
		t.Fatalf("got:\n%s\nwant:\n%s", got, want)
	}
}
