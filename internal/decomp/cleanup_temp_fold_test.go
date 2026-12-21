package decomp

import (
	"strings"
	"testing"
)

func TestFoldSingleUseTempIndependentAcrossAssignment(t *testing.T) {
	stmts := []Stmt{
		&Let{Name: "$t0", Decl: true, Value: &ObjectLit{}},
		&Assign{Target: propExpr("arg", "p"), Value: &ObjectLit{}},
		&Assign{Target: varExpr("v"), Value: varExpr("$t0")},
	}
	got := StmtsToString(foldSingleUseTemps(stmts))
	want := "arg.p = {};\nv = {};\n"
	if got != want {
		t.Fatalf("got:\n%s\nwant:\n%s", got, want)
	}
}

func TestFoldSingleUseTempAwaitIntoCondition(t *testing.T) {
	stmts := []Stmt{
		&Let{Name: "$await0", Decl: true, Value: &Await{X: &Call{Callee: varExpr("f")}}},
		&If{Cond: varExpr("$await0"), Then: []Stmt{&Return{Value: intExpr(1)}}},
	}
	got := StmtsToString(foldSingleUseTemps(stmts))
	want := "if (await f()) {\n  return 1;\n}\n"
	if got != want {
		t.Fatalf("got:\n%s\nwant:\n%s", got, want)
	}
}

func TestFoldSingleUseTempAwaitKeepsPostfixBase(t *testing.T) {
	// The renderer does not parenthesize `await` when it appears as a property
	// base, so inlining here would change which expression is awaited.
	stmts := []Stmt{
		&Let{Name: "$await0", Decl: true, Value: &Await{X: &Call{Callee: varExpr("f")}}},
		&If{
			Cond: &Bin{Op: "===", L: &Prop{Obj: varExpr("$await0"), Name: "length"}, R: intExpr(0)},
			Then: []Stmt{&Return{Value: &ArrayLit{}}},
		},
	}
	if got, want := StmtsToString(foldSingleUseTemps(stmts)), StmtsToString(stmts); got != want {
		t.Fatalf("await moved into property base:\n%s\nwant:\n%s", got, want)
	}
}

func TestFoldSingleUseTempKeepsAwaitAcrossCall(t *testing.T) {
	stmts := []Stmt{
		&Let{Name: "$await0", Decl: true, Value: &Await{X: &Call{Callee: varExpr("f")}}},
		&ExprStmt{Value: &Call{Callee: varExpr("g")}},
		&Return{Value: varExpr("$await0")},
	}
	if got, want := StmtsToString(foldSingleUseTemps(stmts)), StmtsToString(stmts); got != want {
		t.Fatalf("await crossed call:\n%s\nwant:\n%s", got, want)
	}
}

func TestFoldSingleUseTempEffectfulAcrossCompilerTemp(t *testing.T) {
	stmts := []Stmt{
		&Let{Name: "$t0", Decl: true, Value: &Call{Callee: propExpr("this", "isSupport")}},
		&Let{Name: "$acc1", Decl: true, Value: undefinedExpr()},
		&If{
			Cond: &Bin{Op: "&&", L: varExpr("$t0"), R: &Bin{Op: "!==", L: varExpr("arg0"), R: nullExpr()}},
			Then: []Stmt{&Return{Value: intExpr(1)}},
		},
	}
	got := StmtsToString(foldSingleUseTemps(stmts))
	want := "let $acc1 = undefined;\nif (this.isSupport() && arg0 !== null) {\n  return 1;\n}\n"
	if got != want {
		t.Fatalf("got:\n%s\nwant:\n%s", got, want)
	}
}

func TestFoldSingleUseTempEffectfulDoesNotCrossUserLet(t *testing.T) {
	stmts := []Stmt{
		&Let{Name: "$t0", Decl: true, Value: &Call{Callee: varExpr("f")}},
		&Let{Name: "x", Decl: true, Value: intExpr(1)},
		&Return{Value: varExpr("$t0")},
	}
	if got, want := StmtsToString(foldSingleUseTemps(stmts)), StmtsToString(stmts); got != want {
		t.Fatalf("call crossed user declaration:\n%s\nwant:\n%s", got, want)
	}
}

func TestFoldSingleUseTempPureAcrossUnrelatedAssignment(t *testing.T) {
	stmts := []Stmt{
		&Let{Name: "$t0", Decl: true, Value: varExpr("a")},
		&Assign{Target: varExpr("b"), Value: intExpr(1)},
		&Return{Value: varExpr("$t0")},
	}
	got := StmtsToString(foldSingleUseTemps(stmts))
	want := "b = 1;\nreturn a;\n"
	if got != want {
		t.Fatalf("got:\n%s\nwant:\n%s", got, want)
	}
}

func TestFoldSingleUseTempPureDoesNotCrossWriteToRead(t *testing.T) {
	stmts := []Stmt{
		&Let{Name: "$t0", Decl: true, Value: varExpr("a")},
		&Assign{Target: varExpr("a"), Value: intExpr(1)},
		&Return{Value: varExpr("$t0")},
	}
	if got, want := StmtsToString(foldSingleUseTemps(stmts)), StmtsToString(stmts); got != want {
		t.Fatalf("read moved across write:\n%s\nwant:\n%s", got, want)
	}
}

func TestFoldSingleUseTempKeepsNonLeadingAndConditionalUses(t *testing.T) {
	nonLeading := []Stmt{
		&Let{Name: "$t0", Decl: true, Value: &Call{Callee: varExpr("f")}},
		&Return{Value: &Call{Callee: varExpr("g"), Args: []Expr{
			&Call{Callee: varExpr("h")}, varExpr("$t0"),
		}}},
	}
	if got, want := StmtsToString(foldSingleUseTemps(nonLeading)), StmtsToString(nonLeading); got != want {
		t.Fatalf("non-leading use changed:\n%s\nwant:\n%s", got, want)
	}
	conditional := []Stmt{
		&Let{Name: "$t0", Decl: true, Value: &Call{Callee: varExpr("f")}},
		&Return{Value: &Bin{Op: "&&", L: varExpr("b"), R: varExpr("$t0")}},
	}
	if got, want := StmtsToString(foldSingleUseTemps(conditional)), StmtsToString(conditional); got != want {
		t.Fatalf("conditional use changed:\n%s\nwant:\n%s", got, want)
	}
}

func TestFoldSingleUseTempDoesNotCrossControlBoundary(t *testing.T) {
	stmts := []Stmt{
		&Let{Name: "$t0", Decl: true, Value: &ObjectLit{}},
		&If{Cond: varExpr("c"), Then: []Stmt{&ExprStmt{Value: &Call{Callee: varExpr("f")}}}},
		&Return{Value: varExpr("$t0")},
	}
	if got, want := StmtsToString(foldSingleUseTemps(stmts)), StmtsToString(stmts); got != want {
		t.Fatalf("crossed control boundary:\n%s\nwant:\n%s", got, want)
	}
}

func TestFoldSingleUseTempGuards(t *testing.T) {
	t.Run("multiple uses", func(t *testing.T) {
		stmts := []Stmt{
			&Let{Name: "$t0", Decl: true, Value: &ObjectLit{}},
			&Assign{Target: varExpr("a"), Value: varExpr("$t0")},
			&Assign{Target: varExpr("b"), Value: varExpr("$t0")},
		}
		if got, want := StmtsToString(foldSingleUseTemps(stmts)), StmtsToString(stmts); got != want {
			t.Fatalf("multiple uses changed:\n%s\nwant:\n%s", got, want)
		}
	})
	t.Run("multiple stores", func(t *testing.T) {
		stmts := []Stmt{
			&Let{Name: "$t0", Decl: true, Value: &ObjectLit{}},
			&Assign{Target: varExpr("$t0"), Value: &ObjectLit{}},
			&Return{Value: varExpr("$t0")},
		}
		if got, want := StmtsToString(foldSingleUseTemps(stmts)), StmtsToString(stmts); got != want {
			t.Fatalf("multiple stores changed:\n%s\nwant:\n%s", got, want)
		}
	})
	t.Run("raw mention", func(t *testing.T) {
		stmts := []Stmt{
			&Let{Name: "$t0", Decl: true, Value: &ObjectLit{}},
			&Return{Value: varExpr("$t0")},
			&RawStmt{Text: "opaque($t0);"},
		}
		if got, want := StmtsToString(foldSingleUseTemps(stmts)), StmtsToString(stmts); got != want {
			t.Fatalf("raw mention changed:\n%s\nwant:\n%s", got, want)
		}
	})
	t.Run("effectful assignment target", func(t *testing.T) {
		stmts := []Stmt{
			&Let{Name: "$t0", Decl: true, Value: &ObjectLit{}},
			&Assign{Target: &Prop{Obj: &Call{Callee: varExpr("f")}, Name: "p"}, Value: varExpr("$t0")},
		}
		if got, want := StmtsToString(foldSingleUseTemps(stmts)), StmtsToString(stmts); got != want {
			t.Fatalf("effectful target changed:\n%s\nwant:\n%s", got, want)
		}
	})
}

func TestFoldSingleUseTempChainAndLateObjectLiteral(t *testing.T) {
	stmts := []Stmt{
		&Let{Name: "$t0", Decl: true, Value: &ObjectLit{Fields: []ObjectField{
			{Key: "titleText", Value: nullExpr()},
			{Key: "closer", Value: nullExpr()},
		}}},
		&Let{Name: "$t1", Decl: true, Value: &ObjectLit{Fields: []ObjectField{
			{Key: "id", Value: intExpr(1)},
		}}},
		&Assign{Target: &Prop{Obj: varExpr("$t0"), Name: "titleText"}, Value: varExpr("$t1")},
		&Assign{Target: &Prop{Obj: varExpr("$t0"), Name: "closer"}, Value: varExpr("closer")},
		&Return{Value: varExpr("$t0")},
	}
	folded := foldObjectLiteralStores(foldSingleUseTemps(stmts))
	got := StmtsToString(folded)
	want := "let $t0 = { titleText: { id: 1 }, closer: closer };\nreturn $t0;\n"
	if got != want {
		t.Fatalf("got:\n%s\nwant:\n%s", got, want)
	}
}

func TestFoldSingleUseTempChainCollapses(t *testing.T) {
	stmts := []Stmt{
		&Let{Name: "$t0", Decl: true, Value: &ObjectLit{}},
		&Let{Name: "$t1", Decl: true, Value: varExpr("$t0")},
		&Return{Value: varExpr("$t1")},
	}
	got := StmtsToString(foldSingleUseTemps(stmts))
	if strings.Contains(got, "$t") || got != "return {};\n" {
		t.Fatalf("chain did not collapse:\n%s", got)
	}
}
