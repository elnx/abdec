package decomp

import (
	"strings"
	"testing"
)

func TestCleanupKeepsNestedTempUsedOutside(t *testing.T) {
	encode := &Call{Callee: &Prop{Obj: varExpr("$t10"), Name: "finish"}}
	finish := &Call{Callee: &Prop{Obj: varExpr("$t11"), Name: "push"}}
	stmts := []Stmt{
		&Try{Body: []Stmt{
			&Let{Name: "$t10", Decl: true, Value: &Call{Callee: varExpr("encode")}},
			&Let{Name: "$t11", Decl: true, Value: encode},
			&Let{Name: "$t12", Decl: true, Value: finish},
		}},
		&Assign{Target: varExpr("v8"), Value: varExpr("$t11")},
		&Return{Value: varExpr("v8")},
	}
	got := StmtsToString(cleanup(stmts))
	if want := "let $t11 = encode().finish();"; !strings.Contains(got, want) {
		t.Fatalf("nested temp declaration used outside was lost:\n%s", got)
	}
	if want := "v8 = $t11;"; !strings.Contains(got, want) {
		t.Fatalf("outer temp use changed:\n%s", got)
	}
}

func TestCleanupCountsProtocolExprUses(t *testing.T) {
	stmts := []Stmt{
		&Let{Name: "$t13", Decl: true, Value: &Call{Callee: &Prop{Obj: varExpr("a7"), Name: "get"}, Args: []Expr{varExpr("v7")}}},
		&If{Cond: &Bin{Op: "==", L: varExpr("$t13"), R: nullExpr()}, Then: []Stmt{&Continue{}}},
		&Let{Name: "$t14", Decl: true, Value: &ProtocolExpr{Kind: ProtocolIterator, Target: varExpr("$t13")}},
	}
	got := StmtsToString(cleanup(stmts))
	if want := "let $t13 = a7.get(v7);\nif ($t13 == null) {\n  continue;\n}\nlet $t14 = getiterator($t13, 0);\n"; got != want {
		t.Fatalf("protocol temp use was ignored:\n%s\nwant:\n%s", got, want)
	}
}

func TestInlineMovableTempsKeepsOuterRead(t *testing.T) {
	stmts := []Stmt{
		&If{Cond: varExpr("c"), Then: []Stmt{
			&Let{Name: "$t0", Decl: true, Value: &Prop{Obj: varExpr("o"), Name: "p"}},
			&Return{Value: varExpr("$t0")},
		}},
		&Return{Value: varExpr("$t0")},
	}
	got := StmtsToString(inlineMovableTemps(stmts))
	if want := "let $t0 = o.p;"; !strings.Contains(got, want) {
		t.Fatalf("branch temp declaration read outside was inlined away:\n%s", got)
	}
}

func TestFoldOrderedAccKeepsOuterRead(t *testing.T) {
	stmts := []Stmt{
		&If{Cond: varExpr("c"), Then: []Stmt{
			&Let{Name: "$acc0", Decl: true, Value: varExpr("a")},
			&If{
				Cond: varExpr("a"),
				Then: []Stmt{&Assign{Target: varExpr("$acc0"), Value: intExpr(1)}},
				Else: []Stmt{&Assign{Target: varExpr("$acc0"), Value: intExpr(2)}},
			},
		}},
		&Return{Value: varExpr("$acc0")},
	}
	got := StmtsToString(foldOrderedAccDiamonds(stmts))
	if want := "let $acc0 = a ? 1 : 2;"; !strings.Contains(got, want) {
		t.Fatalf("accumulator used outside the branch was dropped:\n%s", got)
	}
}

func TestRepairUndeclaredTempDropsStaleWriteback(t *testing.T) {
	stmts := []Stmt{
		&Let{Name: "v0", Decl: true, Value: intExpr(1)},
		&Assign{Target: varExpr("v0"), Value: varExpr("$t4")},
		&Return{Value: varExpr("v0")},
	}
	want := "let v0 = 1;\nreturn v0;\n"
	if got := StmtsToString(hoistEscapingLets(stmts, nil)); got != want {
		t.Fatalf("stale undeclared temp writeback survived:\n%s\nwant:\n%s", got, want)
	}
}

func TestGotoGuardKeepsDeclarationForLabelRead(t *testing.T) {
	stmts := []Stmt{
		&Return{Value: nullExpr()},
		&Let{Name: "$t11", Decl: true, Value: &Call{Callee: varExpr("load")}},
		&Label{Name: "$L"},
		&Return{Value: varExpr("$t11")},
	}
	got := StmtsToString(simplifyGotoGuards(stmts))
	want := "return null;\nlet $t11;\n$L:\nreturn $t11;\n"
	if got != want {
		t.Fatalf("unreachable pruning dropped a lexical declaration:\n%s\nwant:\n%s", got, want)
	}
}
