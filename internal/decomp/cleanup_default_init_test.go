package decomp

import (
	"strings"
	"testing"
)

func TestFoldDefaultInitHelper(t *testing.T) {
	stmts := []Stmt{
		&Let{Name: "$t0", Decl: true, Value: propExpr("arg0", "TabScene")},
		&If{
			Cond: varExpr("$t0"),
			Then: []Stmt{&Assign{Target: varExpr("v1"), Value: varExpr("$t0")}},
			Else: []Stmt{
				&Let{Name: "$t1", Decl: true, Value: &ObjectLit{}},
				&Assign{Target: propExpr("arg0", "TabScene"), Value: varExpr("$t1")},
				&Assign{Target: varExpr("v1"), Value: varExpr("$t1")},
			},
		},
		&ExprStmt{Value: &Call{Callee: varExpr("TabScene"), Args: []Expr{varExpr("v1")}}},
		&Return{},
	}
	got := StmtsToString(foldSingleUseTemps(stmts))
	want := "v1 = arg0.TabScene;\n" +
		"if (!v1) {\n" +
		"  v1 = {};\n" +
		"  arg0.TabScene = v1;\n" +
		"}\n" +
		"TabScene(v1);\n" +
		"return;\n"
	if got != want {
		t.Fatalf("got:\n%s\nwant:\n%s", got, want)
	}
	if strings.Contains(got, "$t") {
		t.Fatalf("temporary survived:\n%s", got)
	}
}

func TestFoldDefaultInitHelperGuards(t *testing.T) {
	base := func() []Stmt {
		return []Stmt{
			&Let{Name: "$t0", Decl: true, Value: propExpr("arg0", "TabScene")},
			&If{
				Cond: varExpr("$t0"),
				Then: []Stmt{&Assign{Target: varExpr("v1"), Value: varExpr("$t0")}},
				Else: []Stmt{
					&Let{Name: "$t1", Decl: true, Value: &ObjectLit{}},
					&Assign{Target: propExpr("arg0", "TabScene"), Value: varExpr("$t1")},
					&Assign{Target: varExpr("v1"), Value: varExpr("$t1")},
				},
			},
			&ExprStmt{Value: &Call{Callee: varExpr("TabScene"), Args: []Expr{varExpr("v1")}}},
		}
	}
	t.Run("inside try", func(t *testing.T) {
		inner := base()
		stmts := []Stmt{&Try{Body: inner}}
		got := StmtsToString(foldSingleUseTemps(stmts))
		if !strings.Contains(got, "$t0") || !strings.Contains(got, "$t1") {
			t.Fatalf("helper folded inside try:\n%s", got)
		}
	})
	t.Run("target not method register", func(t *testing.T) {
		stmts := base()
		stmts[1].(*If).Then[0].(*Assign).Target = varExpr("result")
		stmts[1].(*If).Else[2].(*Assign).Target = varExpr("result")
		stmts[2].(*ExprStmt).Value = &Call{Callee: varExpr("TabScene"), Args: []Expr{varExpr("result")}}
		got := StmtsToString(foldSingleUseTemps(stmts))
		if !strings.Contains(got, "$t0") || !strings.Contains(got, "$t1") {
			t.Fatalf("helper folded into non-register name:\n%s", got)
		}
	})
	t.Run("captured by arrow", func(t *testing.T) {
		stmts := base()
		stmts = append(stmts, &Let{Name: "closure", Decl: true, Value: &Arrow{Result: varExpr("v1")}})
		got := StmtsToString(foldSingleUseTemps(stmts))
		if !strings.Contains(got, "$t0") || !strings.Contains(got, "$t1") {
			t.Fatalf("helper folded with captured local:\n%s", got)
		}
	})
}

func TestFoldAccDefaultInitPushdown(t *testing.T) {
	stmts := []Stmt{
		&Let{Name: "$acc0", Decl: true},
		&ExprStmt{Value: &Un{Op: "!!", X: propExpr("arg0", "Option")}},
		&If{
			Cond: propExpr("arg0", "Option"),
			Then: []Stmt{&Assign{Target: varExpr("$acc0"), Value: propExpr("arg0", "Option")}},
			Else: []Stmt{
				&Assign{Target: propExpr("arg0", "Option"), Value: &ObjectLit{}},
				&Assign{Target: varExpr("$acc0"), Value: &ObjectLit{}},
			},
		},
		&ExprStmt{Value: &Call{Callee: varExpr("Option"), Args: []Expr{varExpr("$acc0")}}},
	}
	got := StmtsToString(dropNoOpExprs(foldAccDiamonds(stmts)))
	want := "if (arg0.Option) {\n" +
		"  Option(arg0.Option);\n" +
		"} else {\n" +
		"  arg0.Option = {};\n" +
		"  Option({});\n" +
		"}\n"
	if got != want {
		t.Fatalf("got:\n%s\nwant:\n%s", got, want)
	}
	if strings.Contains(got, "$acc") || strings.Contains(got, "!!") {
		t.Fatalf("accumulator or coercion survived:\n%s", got)
	}
}

func TestFoldAccDefaultInitPushdownGuards(t *testing.T) {
	makeStmts := func(callee Expr) []Stmt {
		return []Stmt{
			&Let{Name: "$acc0", Decl: true},
			&If{
				Cond: propExpr("arg0", "Option"),
				Then: []Stmt{&Assign{Target: varExpr("$acc0"), Value: propExpr("arg0", "Option")}},
				Else: []Stmt{
					&Assign{Target: propExpr("arg0", "Option"), Value: &ObjectLit{}},
					&Assign{Target: varExpr("$acc0"), Value: &ObjectLit{}},
				},
			},
			&ExprStmt{Value: &Call{Callee: callee, Args: []Expr{varExpr("$acc0")}}},
		}
	}
	t.Run("effectful callee", func(t *testing.T) {
		stmts := makeStmts(propExpr("obj", "method"))
		if got, want := StmtsToString(foldAccDiamonds(stmts)), StmtsToString(stmts); got != want {
			t.Fatalf("pushed through effectful callee:\n%s\nwant:\n%s", got, want)
		}
	})
	t.Run("multiple consumer args", func(t *testing.T) {
		stmts := makeStmts(varExpr("F"))
		stmts[2].(*ExprStmt).Value.(*Call).Args = append(stmts[2].(*ExprStmt).Value.(*Call).Args, intExpr(1))
		if got, want := StmtsToString(foldAccDiamonds(stmts)), StmtsToString(stmts); got != want {
			t.Fatalf("pushed through multi-argument call:\n%s\nwant:\n%s", got, want)
		}
	})
	t.Run("raw mention", func(t *testing.T) {
		stmts := makeStmts(varExpr("F"))
		stmts = append(stmts, &RawStmt{Text: "opaque($acc0);"})
		if got, want := StmtsToString(foldAccDiamonds(stmts)), StmtsToString(stmts); got != want {
			t.Fatalf("pushed raw-mention accumulator:\n%s\nwant:\n%s", got, want)
		}
	})
}

func TestFoldForwardTempStore(t *testing.T) {
	stmts := []Stmt{
		&Let{Name: "$t3", Decl: true, Value: &Call{Callee: propExpr("arg0", "uint32")}},
		&Assign{Target: varExpr("v10"), Value: &Bin{Op: ">>", L: varExpr("$t3"), R: intExpr(3)}},
		&Assign{Target: varExpr("v9"), Value: varExpr("$t3")},
	}
	got := StmtsToString(foldSingleUseTemps(stmts))
	want := "v9 = arg0.uint32();\nv10 = v9 >> 3;\n"
	if got != want {
		t.Fatalf("got:\n%s\nwant:\n%s", got, want)
	}
}

func TestFoldForwardTempStoreGuards(t *testing.T) {
	t.Run("consumer mentions target", func(t *testing.T) {
		stmts := []Stmt{
			&Let{Name: "$t3", Decl: true, Value: &Call{Callee: varExpr("f")}},
			&Assign{Target: varExpr("v10"), Value: &Bin{Op: "+", L: varExpr("v9"), R: varExpr("$t3")}},
			&Assign{Target: varExpr("v9"), Value: varExpr("$t3")},
		}
		if got, want := StmtsToString(foldSingleUseTemps(stmts)), StmtsToString(stmts); got != want {
			t.Fatalf("reordered around target mention:\n%s\nwant:\n%s", got, want)
		}
	})
	t.Run("non-register final target", func(t *testing.T) {
		stmts := []Stmt{
			&Let{Name: "$t3", Decl: true, Value: &Call{Callee: varExpr("f")}},
			&ExprStmt{Value: &Call{Callee: varExpr("use"), Args: []Expr{varExpr("$t3")}}},
			&Assign{Target: varExpr("result"), Value: varExpr("$t3")},
		}
		if got, want := StmtsToString(foldSingleUseTemps(stmts)), StmtsToString(stmts); got != want {
			t.Fatalf("folded non-register target:\n%s\nwant:\n%s", got, want)
		}
	})
	t.Run("inside try", func(t *testing.T) {
		inner := []Stmt{
			&Let{Name: "$t3", Decl: true, Value: &Call{Callee: varExpr("f")}},
			&Assign{Target: varExpr("v10"), Value: varExpr("$t3")},
			&Assign{Target: varExpr("v9"), Value: varExpr("$t3")},
		}
		stmts := []Stmt{&Try{Body: inner}}
		got := StmtsToString(foldSingleUseTemps(stmts))
		if !strings.Contains(got, "$t3") {
			t.Fatalf("forwarded inside try:\n%s", got)
		}
	})
}

func TestFoldSingleUseAccAcrossBareLocalDecl(t *testing.T) {
	stmts := []Stmt{
		&Let{Name: "$acc1", Decl: true, Value: &Un{Op: "!", X: &Call{Callee: varExpr("f")}}},
		&Let{Name: "v1", Decl: true},
		&If{Cond: varExpr("$acc1"), Then: []Stmt{&Return{Value: intExpr(1)}}},
	}
	got := StmtsToString(foldSingleUseTemps(stmts))
	want := "let v1;\nif (!f()) {\n  return 1;\n}\n"
	if got != want {
		t.Fatalf("got:\n%s\nwant:\n%s", got, want)
	}
}

func TestFoldSingleUseTempDoesNotCrossReadOwnDecl(t *testing.T) {
	stmts := []Stmt{
		&Let{Name: "$acc1", Decl: true, Value: &Un{Op: "!", X: &Call{Callee: varExpr("f"), Args: []Expr{varExpr("v1")}}}},
		&Let{Name: "v1", Decl: true},
		&If{Cond: varExpr("$acc1"), Then: []Stmt{&Return{Value: intExpr(1)}}},
	}
	if got, want := StmtsToString(foldSingleUseTemps(stmts)), StmtsToString(stmts); got != want {
		t.Fatalf("moved call before its local read:\n%s\nwant:\n%s", got, want)
	}
}

func TestFoldSingleUseTempIntoLeadingCallArgument(t *testing.T) {
	stmts := []Stmt{
		&Let{Name: "$t0", Decl: true, Value: &ArrayLit{Elems: []Expr{
			&Call{Callee: varExpr("f")},
		}}},
		&ExprStmt{Value: &Call{Callee: varExpr("use"), Args: []Expr{varExpr("$t0")}}},
	}
	got := StmtsToString(foldSingleUseTemps(stmts))
	if want := "use([f()]);\n"; got != want {
		t.Fatalf("got:\n%s\nwant:\n%s", got, want)
	}
}

func TestFoldSingleUseTempRejectsEffectfulCalleeArgument(t *testing.T) {
	stmts := []Stmt{
		&Let{Name: "$t0", Decl: true, Value: &Call{Callee: varExpr("f")}},
		&ExprStmt{Value: &Call{Callee: propExpr("obj", "method"), Args: []Expr{varExpr("$t0")}}},
	}
	if got, want := StmtsToString(foldSingleUseTemps(stmts)), StmtsToString(stmts); got != want {
		t.Fatalf("moved call after method lookup:\n%s\nwant:\n%s", got, want)
	}
}
