package decomp

import "testing"

func callExpr(name string) Expr {
	return &Call{Callee: varExpr(name)}
}

func TestSimplifyGotoGuardNestedRstr(t *testing.T) {
	stmts := []Stmt{
		&Let{Name: "len", Decl: true, Value: &Call{Callee: &Prop{Obj: varExpr("seq"), Name: "readInt"}}},
		&If{
			Cond: &Un{Op: "!", X: &Bin{Op: "<", L: varExpr("len"), R: intExpr(0)}},
			Then: []Stmt{
				&If{
					Cond: &Un{Op: "!", X: &Bin{Op: ">", L: varExpr("len"), R: intExpr(65536)}},
					Then: []Stmt{&Goto{Name: "$L3"}},
				},
			},
		},
		&Return{Value: &Bin{
			Op: "+",
			L:  &Bin{Op: "+", L: &Const{Text: `"<badlen "`}, R: varExpr("len")},
			R:  &Const{Text: `">"`},
		}},
		&Label{Name: "$L3"},
		&Let{Name: "out", Decl: true, Value: &Const{Text: `""`}},
		&Return{Value: varExpr("out")},
	}
	want := "let len = seq.readInt();\n" +
		"if (len < 0 || len > 65536) {\n" +
		"  return \"<badlen \" + len + \">\";\n" +
		"}\n" +
		"let out = \"\";\n" +
		"return out;\n"
	if got := StmtsToString(simplifyGotoGuards(stmts)); got != want {
		t.Fatalf("nested guard output:\n%s\nwant:\n%s", got, want)
	}
}

func TestSimplifyGotoGuardDirectSingle(t *testing.T) {
	stmts := []Stmt{
		&If{
			Cond: &Bin{Op: "!==", L: &Prop{Obj: varExpr("res"), Name: "errCode"}, R: intExpr(0)},
			Then: []Stmt{&Goto{Name: "$L22"}},
		},
		&Assign{Target: varExpr("out"), Value: intExpr(1)},
		&Label{Name: "$L22"},
		&Return{Value: varExpr("out")},
	}
	want := "if (res.errCode === 0) {\n" +
		"  out = 1;\n" +
		"}\n" +
		"return out;\n"
	if got := StmtsToString(simplifyGotoGuards(stmts)); got != want {
		t.Fatalf("direct guard output:\n%s\nwant:\n%s", got, want)
	}
}

func TestSimplifyGotoGuardIfGotoReturns(t *testing.T) {
	stmts := []Stmt{
		&If{Cond: varExpr("flag"), Then: []Stmt{&Goto{Name: "$L"}}},
		&Return{Value: nullExpr()},
		&Label{Name: "$L"},
		&Return{Value: intExpr(1)},
	}
	want := "if (!flag) {\n  return null;\n}\nreturn 1;\n"
	if got := StmtsToString(simplifyGotoGuards(stmts)); got != want {
		t.Fatalf("terminal fallback output:\n%s\nwant:\n%s", got, want)
	}
}

func TestSimplifyGotoGuardDirectFollowingLabel(t *testing.T) {
	stmts := []Stmt{
		&If{Cond: varExpr("flag"), Then: []Stmt{&Goto{Name: "$L"}}},
		&Label{Name: "$L"},
		&Return{Value: intExpr(1)},
	}
	want := "return 1;\n"
	if got := StmtsToString(simplifyGotoGuards(stmts)); got != want {
		t.Fatalf("direct following label output:\n%s\nwant:\n%s", got, want)
	}
}

func TestSimplifyGotoGuardPreservesConditionOrder(t *testing.T) {
	stmts := []Stmt{
		&If{
			Cond: callExpr("a"),
			Then: []Stmt{
				&If{Cond: callExpr("b"), Then: []Stmt{&Goto{Name: "$L"}}},
			},
		},
		&Assign{Target: varExpr("out"), Value: intExpr(1)},
		&Label{Name: "$L"},
		&Return{Value: varExpr("out")},
	}
	want := "if (!a() || !b()) {\n  out = 1;\n}\nreturn out;\n"
	if got := StmtsToString(simplifyGotoGuards(stmts)); got != want {
		t.Fatalf("side-effect condition output:\n%s\nwant:\n%s", got, want)
	}
}

func TestSimplifyGotoGuardMultipleRefs(t *testing.T) {
	stmts := []Stmt{
		&If{Cond: varExpr("a"), Then: []Stmt{&Goto{Name: "$L"}}},
		&If{Cond: varExpr("b"), Then: []Stmt{&Goto{Name: "$L"}}},
		&Return{Value: intExpr(0)},
		&Label{Name: "$L"},
		&Return{Value: intExpr(1)},
	}
	want := "if (a) {\n  goto $L;\n}\nif (b) {\n  goto $L;\n}\nreturn 0;\n$L:\nreturn 1;\n"
	if got := StmtsToString(simplifyGotoGuards(stmts)); got != want {
		t.Fatalf("multiple refs were rewritten:\n%s", got)
	}
}

func TestSimplifyGotoGuardConditionalSideEffects(t *testing.T) {
	t.Run("short-circuit condition dropped", func(t *testing.T) {
		stmts := []Stmt{
			&If{
				Cond: &Bin{Op: "&&", L: callExpr("a"), R: callExpr("b")},
				Then: []Stmt{&Goto{Name: "$L"}},
			},
			&Label{Name: "$L"},
			&Return{Value: intExpr(1)},
		}
		want := "if (a() && b()) {\n  goto $L;\n}\n$L:\nreturn 1;\n"
		if got := StmtsToString(simplifyGotoGuards(stmts)); got != want {
			t.Fatalf("side-effect condition was dropped:\n%s", got)
		}
	})
	t.Run("statement before goto", func(t *testing.T) {
		stmts := []Stmt{
			&If{
				Cond: varExpr("flag"),
				Then: []Stmt{&ExprStmt{Value: callExpr("sideEffect")}, &Goto{Name: "$L"}},
			},
			&Return{Value: intExpr(0)},
			&Label{Name: "$L"},
			&Return{Value: intExpr(1)},
		}
		want := "if (flag) {\n  sideEffect();\n  goto $L;\n}\nreturn 0;\n$L:\nreturn 1;\n"
		if got := StmtsToString(simplifyGotoGuards(stmts)); got != want {
			t.Fatalf("non-pure guard was rewritten:\n%s", got)
		}
	})
}

func TestSimplifyGotoGuardEscapingFallbackDecl(t *testing.T) {
	stmts := []Stmt{
		&If{Cond: varExpr("flag"), Then: []Stmt{&Goto{Name: "$L"}}},
		&Let{Name: "x", Decl: true, Value: intExpr(1)},
		&Label{Name: "$L"},
		&Return{Value: varExpr("x")},
	}
	want := "if (flag) {\n  goto $L;\n}\nlet x = 1;\n$L:\nreturn x;\n"
	if got := StmtsToString(simplifyGotoGuards(stmts)); got != want {
		t.Fatalf("escaping fallback declaration was rewritten:\n%s", got)
	}
}

func TestSimplifyGotoGuardOtherLabelRefs(t *testing.T) {
	t.Run("labeled continue", func(t *testing.T) {
		stmts := []Stmt{
			&While{Cond: varExpr("cond"), Body: []Stmt{&labeledContinue{Label: "$L"}}},
			&If{Cond: varExpr("flag"), Then: []Stmt{&Goto{Name: "$L"}}},
			&Return{Value: intExpr(0)},
			&Label{Name: "$L"},
			&Return{Value: intExpr(1)},
		}
		want := "while (cond) {\n  continue $L;\n}\nif (flag) {\n  goto $L;\n}\nreturn 0;\n$L:\nreturn 1;\n"
		if got := StmtsToString(simplifyGotoGuards(stmts)); got != want {
			t.Fatalf("label with labeled continue ref was rewritten:\n%s", got)
		}
	})
	t.Run("label inside fallback", func(t *testing.T) {
		stmts := []Stmt{
			&If{Cond: varExpr("flag"), Then: []Stmt{&Goto{Name: "$L"}}},
			&Label{Name: "$M"},
			&Return{Value: intExpr(0)},
			&Label{Name: "$L"},
			&Return{Value: intExpr(1)},
		}
		want := "if (flag) {\n  goto $L;\n}\n$M:\nreturn 0;\n$L:\nreturn 1;\n"
		if got := StmtsToString(simplifyGotoGuards(stmts)); got != want {
			t.Fatalf("fallback containing a label was rewritten:\n%s", got)
		}
	})
}

func TestPruneUnreachableAfterTerminal(t *testing.T) {
	stmts := []Stmt{
		&Return{Value: varExpr("x")},
		&Comment{Text: "unstructured conditional jump: if (v) goto block 1"},
		&ExprStmt{Value: callExpr("dead")},
		&Label{Name: "$L"},
		&ExprStmt{Value: callExpr("live")},
		&Break{},
		&ExprStmt{Value: callExpr("deadBreak")},
		&Throw{Value: varExpr("e")},
		&ExprStmt{Value: callExpr("deadAfterThrow")},
		&Label{Name: "$L2"},
		&Return{Value: intExpr(0)},
	}
	want := "return x;\n$L:\nlive();\nbreak;\n$L2:\nreturn 0;\n"
	if got := StmtsToString(pruneUnreachableStmts(stmts)); got != want {
		t.Fatalf("unreachable pruning output:\n%s\nwant:\n%s", got, want)
	}
}

func TestPruneUnreachableInLoopBody(t *testing.T) {
	stmts := []Stmt{
		&While{
			Cond: varExpr("c"),
			Body: []Stmt{
				&Break{},
				&ExprStmt{Value: callExpr("dead")},
				&Label{Name: "$L"},
				&ExprStmt{Value: callExpr("live")},
			},
		},
	}
	want := "while (c) {\n  break;\n  $L:\n  live();\n}\n"
	if got := StmtsToString(simplifyGotoGuards(stmts)); got != want {
		t.Fatalf("loop unreachable pruning output:\n%s\nwant:\n%s", got, want)
	}
}

func TestPruneUnreachableGotoTargetPreserved(t *testing.T) {
	stmts := []Stmt{
		&Goto{Name: "$L"},
		&ExprStmt{Value: callExpr("dead")},
		&Label{Name: "$L"},
		&Return{Value: intExpr(1)},
	}
	want := "goto $L;\n$L:\nreturn 1;\n"
	if got := StmtsToString(simplifyGotoGuards(stmts)); got != want {
		t.Fatalf("goto target label was not preserved:\n%s", got)
	}
}

func TestPruneUnreachableNestedLabelKept(t *testing.T) {
	stmts := []Stmt{
		&Return{},
		&If{
			Cond: varExpr("c"),
			Then: []Stmt{
				&Label{Name: "$M"},
				&Return{Value: intExpr(1)},
			},
		},
		&ExprStmt{Value: callExpr("after")},
	}
	want := "return;\nif (c) {\n  $M:\n  return 1;\n}\nafter();\n"
	if got := StmtsToString(pruneUnreachableStmts(stmts)); got != want {
		t.Fatalf("nested label container was dropped:\n%s", got)
	}
}

func TestPruneUnreachableDropsGuardAfterReturn(t *testing.T) {
	stmts := []Stmt{
		&Return{Value: intExpr(0)},
		&If{Cond: varExpr("flag"), Then: []Stmt{&Goto{Name: "$L"}}},
		&Label{Name: "$L"},
		&Return{Value: intExpr(1)},
	}
	want := "return 0;\n$L:\nreturn 1;\n"
	if got := StmtsToString(simplifyGotoGuards(stmts)); got != want {
		t.Fatalf("unreachable guard pruning output:\n%s\nwant:\n%s", got, want)
	}
}
