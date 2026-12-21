package decomp

import "testing"

func TestDropStandaloneComparisonsAndCoercions(t *testing.T) {
	stmts := []Stmt{
		&ExprStmt{Value: &Bin{Op: "===", L: propExpr("v", "routeType"), R: nullExpr()}},
		&ExprStmt{Value: &Un{Op: "!", X: propExpr("t", "flag")}},
		&ExprStmt{Value: &Bin{Op: "!==", L: &Un{Op: "typeof", X: propExpr("Object", "create")}, R: stringExpr("function")}},
		&If{Cond: varExpr("c"), Then: []Stmt{
			&ExprStmt{Value: &Bin{Op: "==", L: propExpr("a", "x"), R: propExpr("b", "y")}},
			&ExprStmt{Value: &Call{Callee: varExpr("keep")}},
		}},
		&While{Cond: varExpr("w"), Body: []Stmt{
			&ExprStmt{Value: &Bin{Op: ">", L: propExpr("this", "len"), R: intExpr(0)}},
		}},
		&Try{Body: []Stmt{
			&ExprStmt{Value: &Bin{Op: "===", L: varExpr("x"), R: intExpr(0)}},
		}, Finally: []Stmt{
			&ExprStmt{Value: &Bin{Op: "&&", L: propExpr("a", "p"), R: propExpr("b", "q")}},
			&ExprStmt{Value: &Call{Callee: varExpr("done")}},
		}},
	}
	got := StmtsToString(dropNoOpExprs(stmts))
	want := "if (c) {\n  keep();\n}\nwhile (w) {\n}\ntry {\n} finally {\n  done();\n}\n"
	if got != want {
		t.Fatalf("got:\n%s\nwant:\n%s", got, want)
	}
}

func TestDropStandaloneKeepsImpureExpressions(t *testing.T) {
	stmts := []Stmt{
		&ExprStmt{Value: propExpr("x", "p")},
		&ExprStmt{Value: &Call{Callee: varExpr("f")}},
		&ExprStmt{Value: &New{Callee: varExpr("C")}},
		&ExprStmt{Value: &Await{X: varExpr("p")}},
		&ExprStmt{Value: &Un{Op: "delete", X: propExpr("x", "p")}},
		&ExprStmt{Value: &Un{Op: "++", X: varExpr("x")}},
		&Assign{Target: propExpr("x", "p"), Value: intExpr(1)},
		&ExprStmt{Value: &Bin{Op: "in", L: varExpr("k"), R: varExpr("o")}},
		&ExprStmt{Value: &Bin{Op: "instanceof", L: varExpr("a"), R: varExpr("B")}},
		&ExprStmt{Value: &Bin{Op: "===", L: &Call{Callee: varExpr("f")}, R: nullExpr()}},
		&ExprStmt{Value: &ObjectLit{}},
		&ExprStmt{Value: &Bin{Op: "===", L: varExpr("x"), R: &Raw{Text: "raw()"}}},
	}
	want := StmtsToString(stmts)
	if got := StmtsToString(dropNoOpExprs(stmts)); got != want {
		t.Fatalf("impure expression dropped:\n%s\nwant:\n%s", got, want)
	}
}

func TestDropStandalonePrunesEmptyBranches(t *testing.T) {
	stmts := []Stmt{
		&If{
			Cond: &Bin{Op: "===", L: propExpr("v", "kind"), R: nullExpr()},
			Then: []Stmt{&ExprStmt{Value: &Bin{Op: "!==", L: propExpr("v", "id"), R: intExpr(0)}}},
		},
		&If{
			Cond: &Call{Callee: varExpr("check")},
			Then: []Stmt{&ExprStmt{Value: &Bin{Op: "===", L: propExpr("v", "kind"), R: nullExpr()}}},
		},
		&If{
			Cond: propExpr("v", "flag"),
			Then: []Stmt{&ExprStmt{Value: &Un{Op: "!", X: propExpr("v", "other")}}},
		},
	}
	got := StmtsToString(dropNoOpExprs(stmts))
	want := "check();\nv.flag;\n"
	if got != want {
		t.Fatalf("got:\n%s\nwant:\n%s", got, want)
	}
}
