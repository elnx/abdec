package decomp

import (
	"strings"
	"testing"
)

func TestFoldArrayLiteralStores(t *testing.T) {
	stmts := []Stmt{
		&Let{Name: "$t0", Decl: true, Value: &ArrayLit{}},
		&Assign{Target: &Index{Obj: varExpr("$t0"), Idx: intExpr(0)}, Value: varExpr("a")},
		&Assign{Target: &Index{Obj: varExpr("$t0"), Idx: intExpr(1)}, Value: varExpr("b")},
		&Return{Value: varExpr("$t0")},
	}
	got := StmtsToString(foldContainerStores(stmts))
	want := "let $t0 = [a, b];\nreturn $t0;\n"
	if got != want {
		t.Fatalf("got:\n%s\nwant:\n%s", got, want)
	}
}

func TestFoldArrayLiteralStoresGuards(t *testing.T) {
	t.Run("gap", func(t *testing.T) {
		stmts := []Stmt{
			&Let{Name: "$t0", Decl: true, Value: &ArrayLit{}},
			&Assign{Target: &Index{Obj: varExpr("$t0"), Idx: intExpr(0)}, Value: varExpr("a")},
			&Assign{Target: &Index{Obj: varExpr("$t0"), Idx: intExpr(2)}, Value: varExpr("b")},
		}
		got := StmtsToString(foldContainerStores(stmts))
		want := "let $t0 = [a];\n$t0[2] = b;\n"
		if got != want {
			t.Fatalf("got:\n%s\nwant:\n%s", got, want)
		}
	})
	t.Run("value reads temporary", func(t *testing.T) {
		stmts := []Stmt{
			&Let{Name: "$t0", Decl: true, Value: &ArrayLit{}},
			&Assign{Target: &Index{Obj: varExpr("$t0"), Idx: intExpr(0)}, Value: &Bin{Op: "+", L: varExpr("$t0"), R: intExpr(1)}},
		}
		if got, want := StmtsToString(foldContainerStores(stmts)), StmtsToString(stmts); got != want {
			t.Fatalf("folded self-referential element:\n%s\nwant:\n%s", got, want)
		}
	})
	t.Run("spread literal", func(t *testing.T) {
		stmts := []Stmt{
			&Let{Name: "$t0", Decl: true, Value: &ArrayLit{Elems: []Expr{varExpr("xs")}, Spread: []bool{true}}},
			&Assign{Target: &Index{Obj: varExpr("$t0"), Idx: intExpr(1)}, Value: varExpr("a")},
		}
		if got, want := StmtsToString(foldContainerStores(stmts)), StmtsToString(stmts); got != want {
			t.Fatalf("folded after spread:\n%s\nwant:\n%s", got, want)
		}
	})
}

func TestFoldObjectLiteralAcrossIndependentStore(t *testing.T) {
	stmts := []Stmt{
		&Let{Name: "$t0", Decl: true, Value: &ObjectLit{Fields: []ObjectField{{Key: "a", Value: nullExpr()}}}},
		&Let{Name: "$t1", Decl: true, Value: intExpr(1)},
		&Assign{Target: propExpr("$t0", "a"), Value: intExpr(2)},
		&Return{Value: varExpr("$t0")},
	}
	got := StmtsToString(foldContainerStores(stmts))
	want := "let $t0 = { a: 2 };\nlet $t1 = 1;\nreturn $t0;\n"
	if got != want {
		t.Fatalf("got:\n%s\nwant:\n%s", got, want)
	}
}

func TestFoldObjectLiteralAcrossGuards(t *testing.T) {
	t.Run("stored value reads intervening decl", func(t *testing.T) {
		stmts := []Stmt{
			&Let{Name: "$t0", Decl: true, Value: &ObjectLit{Fields: []ObjectField{{Key: "a", Value: nullExpr()}}}},
			&Let{Name: "$t1", Decl: true, Value: intExpr(1)},
			&Assign{Target: propExpr("$t0", "a"), Value: varExpr("$t1")},
			&Return{Value: varExpr("$t0")},
		}
		if got, want := StmtsToString(foldContainerStores(stmts)), StmtsToString(stmts); got != want {
			t.Fatalf("moved read before initialization:\n%s\nwant:\n%s", got, want)
		}
	})
	t.Run("intervening call", func(t *testing.T) {
		stmts := []Stmt{
			&Let{Name: "$t0", Decl: true, Value: &ObjectLit{Fields: []ObjectField{{Key: "a", Value: nullExpr()}}}},
			&ExprStmt{Value: &Call{Callee: varExpr("f")}},
			&Assign{Target: propExpr("$t0", "a"), Value: intExpr(2)},
			&Return{Value: varExpr("$t0")},
		}
		if got, want := StmtsToString(foldContainerStores(stmts)), StmtsToString(stmts); got != want {
			t.Fatalf("folded across call:\n%s\nwant:\n%s", got, want)
		}
	})
	t.Run("raw mention", func(t *testing.T) {
		stmts := []Stmt{
			&Let{Name: "$t0", Decl: true, Value: &ObjectLit{}},
			&RawStmt{Text: "opaque($t0);"},
			&Assign{Target: propExpr("$t0", "a"), Value: intExpr(2)},
		}
		got := StmtsToString(foldContainerStores(stmts))
		if !strings.Contains(got, "$t0.a = 2;") {
			t.Fatalf("folded across raw mention:\n%s", got)
		}
	})
}
