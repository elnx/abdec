package decomp

import (
	"strings"
	"testing"
)

func accDiamond(cond Expr, acc string, thenVal, elseVal Expr) *If {
	return &If{
		Cond: cond,
		Then: []Stmt{&Assign{Target: varExpr(acc), Value: thenVal}},
		Else: []Stmt{&Assign{Target: varExpr(acc), Value: elseVal}},
	}
}

func TestFoldAccDiamondAssignmentReversal(t *testing.T) {
	stmts := []Stmt{
		accDiamond(varExpr("cond"), "$acc0", boolExpr(false), boolExpr(true)),
		&Assign{Target: propExpr("this", "flag"), Value: varExpr("$acc0")},
	}
	if got, want := StmtsToString(foldAccDiamonds(stmts)), "this.flag = !cond;\n"; got != want {
		t.Fatalf("got:\n%s\nwant:\n%s", got, want)
	}
}

func TestFoldAccDiamondReturnAndDeclaration(t *testing.T) {
	stmts := []Stmt{
		&Let{Name: "$acc0", Decl: true},
		accDiamond(varExpr("cond"), "$acc0", &Call{Callee: varExpr("f")}, &Call{Callee: varExpr("g")}),
		&Return{Value: varExpr("$acc0")},
	}
	if got, want := StmtsToString(foldAccDiamonds(stmts)), "return cond ? f() : g();\n"; got != want {
		t.Fatalf("got:\n%s\nwant:\n%s", got, want)
	}
}

func TestFoldAccDiamondDirectCondition(t *testing.T) {
	stmts := []Stmt{
		accDiamond(varExpr("cond"), "$acc0", boolExpr(true), boolExpr(false)),
		&Return{Value: varExpr("$acc0")},
	}
	if got, want := StmtsToString(foldAccDiamonds(stmts)), "return cond;\n"; got != want {
		t.Fatalf("got:\n%s\nwant:\n%s", got, want)
	}
}

func TestFoldAccDiamondConsumesBooleanCoercion(t *testing.T) {
	stmts := []Stmt{
		accDiamond(&Un{Op: "!!", X: propExpr("this", "show")}, "$acc0", boolExpr(false), boolExpr(true)),
		&Assign{Target: propExpr("this", "show"), Value: varExpr("$acc0")},
	}
	if got, want := StmtsToString(foldAccDiamonds(stmts)), "this.show = !this.show;\n"; got != want {
		t.Fatalf("got:\n%s\nwant:\n%s", got, want)
	}
}

func TestFoldAccDiamondLeadingIfCondition(t *testing.T) {
	stmts := []Stmt{
		accDiamond(varExpr("cond"), "$acc0", boolExpr(false), boolExpr(true)),
		&If{Cond: &Bin{Op: "||", L: varExpr("$acc0"), R: varExpr("other")},
			Then: []Stmt{&Return{Value: intExpr(1)}}},
	}
	got := StmtsToString(foldAccDiamonds(stmts))
	if want := "if (!cond || other) {\n  return 1;\n}\n"; got != want {
		t.Fatalf("got:\n%s\nwant:\n%s", got, want)
	}
}

func TestFoldAccDiamondMultipleUsesCollapseToAssignment(t *testing.T) {
	stmts := []Stmt{
		accDiamond(varExpr("cond"), "$acc0", intExpr(1), intExpr(2)),
		&ExprStmt{Value: &Call{Callee: varExpr("use"), Args: []Expr{varExpr("$acc0")}}},
		&Return{Value: varExpr("$acc0")},
	}
	got := StmtsToString(foldAccDiamonds(stmts))
	want := "$acc0 = cond ? 1 : 2;\nuse($acc0);\nreturn $acc0;\n"
	if got != want {
		t.Fatalf("got:\n%s\nwant:\n%s", got, want)
	}
	if strings.Contains(got, "if (") {
		t.Fatalf("diamond branch was kept:\n%s", got)
	}
}

func TestFoldAccDiamondWithDeclMultiUseKeepsDeclaration(t *testing.T) {
	stmts := []Stmt{
		&Let{Name: "$acc0", Decl: true},
		accDiamond(varExpr("cond"), "$acc0", varExpr("a"), varExpr("b")),
		&ExprStmt{Value: &Call{Callee: varExpr("use"), Args: []Expr{varExpr("$acc0")}}},
		&Return{Value: varExpr("$acc0")},
	}
	got := StmtsToString(foldAccDiamonds(stmts))
	want := "let $acc0 = cond ? a : b;\nuse($acc0);\nreturn $acc0;\n"
	if got != want {
		t.Fatalf("got:\n%s\nwant:\n%s", got, want)
	}
}

func TestFoldAccDiamondDoesNotMoveIntoNonLeadingUse(t *testing.T) {
	stmts := []Stmt{
		accDiamond(varExpr("cond"), "$acc0", boolExpr(false), boolExpr(true)),
		&Return{Value: &Bin{Op: "&&", L: varExpr("other"), R: varExpr("$acc0")}},
	}
	got := StmtsToString(foldAccDiamonds(stmts))
	if want := "$acc0 = !cond;\nreturn other && $acc0;\n"; got != want {
		t.Fatalf("got:\n%s\nwant:\n%s", got, want)
	}
}

func TestFoldAccDiamondDoesNotMoveIntoEffectfulTarget(t *testing.T) {
	callTarget := &Prop{Obj: &Call{Callee: varExpr("f")}, Name: "p"}
	stmts := []Stmt{
		accDiamond(varExpr("cond"), "$acc0", boolExpr(false), boolExpr(true)),
		&Assign{Target: callTarget, Value: varExpr("$acc0")},
	}
	got := StmtsToString(foldAccDiamonds(stmts))
	want := "$acc0 = !cond;\nf().p = $acc0;\n"
	if got != want {
		t.Fatalf("got:\n%s\nwant:\n%s", got, want)
	}
}

func TestFoldAccDiamondKeepsMissingElseAndExtraEffects(t *testing.T) {
	missingElse := []Stmt{
		&If{Cond: varExpr("cond"),
			Then: []Stmt{&Assign{Target: varExpr("$acc0"), Value: boolExpr(true)}}},
		&Return{Value: varExpr("$acc0")},
	}
	if got, want := StmtsToString(foldAccDiamonds(missingElse)), StmtsToString(missingElse); got != want {
		t.Fatalf("missing else changed:\n%s\nwant:\n%s", got, want)
	}
	extra := []Stmt{
		&If{
			Cond: varExpr("cond"),
			Then: []Stmt{
				&ExprStmt{Value: &Call{Callee: varExpr("side")}},
				&Assign{Target: varExpr("$acc0"), Value: boolExpr(true)},
			},
			Else: []Stmt{&Assign{Target: varExpr("$acc0"), Value: boolExpr(false)}},
		},
		&Return{Value: varExpr("$acc0")},
	}
	if got, want := StmtsToString(foldAccDiamonds(extra)), StmtsToString(extra); got != want {
		t.Fatalf("extra arm statement changed:\n%s\nwant:\n%s", got, want)
	}
}

func TestFoldAccDiamondGuards(t *testing.T) {
	t.Run("extra store", func(t *testing.T) {
		stmts := []Stmt{
			accDiamond(varExpr("cond"), "$acc0", boolExpr(false), boolExpr(true)),
			&Assign{Target: varExpr("$acc0"), Value: boolExpr(false)},
			&Return{Value: varExpr("$acc0")},
		}
		if got, want := StmtsToString(foldAccDiamonds(stmts)), StmtsToString(stmts); got != want {
			t.Fatalf("extra store changed:\n%s\nwant:\n%s", got, want)
		}
	})
	t.Run("raw mention", func(t *testing.T) {
		stmts := []Stmt{
			accDiamond(varExpr("cond"), "$acc0", boolExpr(false), boolExpr(true)),
			&Return{Value: varExpr("$acc0")},
			&RawStmt{Text: "opaque($acc0);"},
		}
		if got, want := StmtsToString(foldAccDiamonds(stmts)), StmtsToString(stmts); got != want {
			t.Fatalf("raw mention changed:\n%s\nwant:\n%s", got, want)
		}
	})
	t.Run("self reference", func(t *testing.T) {
		stmts := []Stmt{
			accDiamond(varExpr("cond"), "$acc0", varExpr("$acc0"), boolExpr(false)),
			&Return{Value: varExpr("$acc0")},
		}
		if got, want := StmtsToString(foldAccDiamonds(stmts)), StmtsToString(stmts); got != want {
			t.Fatalf("self reference changed:\n%s\nwant:\n%s", got, want)
		}
	})
}

func TestFoldAccDiamondPreservesConditionEvaluationOrder(t *testing.T) {
	stmts := []Stmt{
		accDiamond(&Call{Callee: varExpr("cond")}, "$acc0",
			&Call{Callee: varExpr("a")}, &Call{Callee: varExpr("b")}),
		&Assign{Target: varExpr("x"), Value: varExpr("$acc0")},
	}
	if got, want := StmtsToString(foldAccDiamonds(stmts)), "x = cond() ? a() : b();\n"; got != want {
		t.Fatalf("got:\n%s\nwant:\n%s", got, want)
	}
}
