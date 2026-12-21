package decomp

import (
	"strings"
	"testing"
)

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
		want := "if (flag) {\n  sideEffect();\n} else {\n  return 0;\n}\nreturn 1;\n"
		if got := StmtsToString(simplifyGotoGuards(stmts)); got != want {
			t.Fatalf("body-before-goto guard was not inverted into if/else:\n%s\nwant:\n%s", got, want)
		}
	})
}

func TestSimplifyGotoGuardHoistsEscapingFallbackDecl(t *testing.T) {
	stmts := []Stmt{
		&If{Cond: varExpr("flag"), Then: []Stmt{&Goto{Name: "$L"}}},
		&Let{Name: "x", Decl: true, Value: intExpr(1)},
		&Label{Name: "$L"},
		&Return{Value: varExpr("x")},
	}
	want := "let x;\nif (!flag) {\n  x = 1;\n}\nreturn x;\n"
	if got := StmtsToString(simplifyGotoGuards(stmts)); got != want {
		t.Fatalf("escaping fallback declaration was not hoisted:\n%s\nwant:\n%s", got, want)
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
	want := "$L:\nreturn 1;\n"
	if got := StmtsToString(simplifyGotoGuards(stmts)); got != want {
		t.Fatalf("redundant goto before label was not removed:\n%s", got)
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

func TestSimplifyGotoGuardHoistSafety(t *testing.T) {
	t.Run("condition mentions hoisted name", func(t *testing.T) {
		stmts := []Stmt{
			&If{Cond: varExpr("x"), Then: []Stmt{&Goto{Name: "$L"}}},
			&Let{Name: "x", Decl: true, Value: intExpr(1)},
			&Label{Name: "$L"},
			&Return{Value: varExpr("x")},
		}
		want := "if (x) {\n  goto $L;\n}\nlet x = 1;\n$L:\nreturn x;\n"
		if got := StmtsToString(simplifyGotoGuards(stmts)); got != want {
			t.Fatalf("unsafe hoist output:\n%s\nwant:\n%s", got, want)
		}
	})
	t.Run("prior statement mentions hoisted name", func(t *testing.T) {
		stmts := []Stmt{
			&ExprStmt{Value: varExpr("x")},
			&If{Cond: varExpr("flag"), Then: []Stmt{&Goto{Name: "$L"}}},
			&Let{Name: "x", Decl: true, Value: intExpr(1)},
			&Label{Name: "$L"},
			&Return{Value: varExpr("x")},
		}
		want := "x;\nif (flag) {\n  goto $L;\n}\nlet x = 1;\n$L:\nreturn x;\n"
		if got := StmtsToString(simplifyGotoGuards(stmts)); got != want {
			t.Fatalf("unsafe prior hoist output:\n%s\nwant:\n%s", got, want)
		}
	})
	t.Run("rest declares hoisted name", func(t *testing.T) {
		stmts := []Stmt{
			&If{Cond: varExpr("flag"), Then: []Stmt{&Goto{Name: "$L"}}},
			&Let{Name: "x", Decl: true, Value: intExpr(1)},
			&Label{Name: "$L"},
			&Let{Name: "x", Decl: true, Value: intExpr(2)},
			&Return{Value: varExpr("x")},
		}
		want := "if (flag) {\n  goto $L;\n}\nlet x = 1;\n$L:\nlet x = 2;\nreturn x;\n"
		if got := StmtsToString(simplifyGotoGuards(stmts)); got != want {
			t.Fatalf("conflicting rest hoist output:\n%s\nwant:\n%s", got, want)
		}
	})
	t.Run("multiple hoisted declarations keep order", func(t *testing.T) {
		stmts := []Stmt{
			&If{Cond: varExpr("flag"), Then: []Stmt{&Goto{Name: "$L"}}},
			&Let{Name: "x", Decl: true},
			&Let{Name: "y", Decl: true, Value: intExpr(1)},
			&Label{Name: "$L"},
			&Return{Value: varExpr("y")},
		}
		want := "let x;\nlet y;\nif (!flag) {\n  y = 1;\n}\nreturn y;\n"
		if got := StmtsToString(simplifyGotoGuards(stmts)); got != want {
			t.Fatalf("multiple hoist output:\n%s\nwant:\n%s", got, want)
		}
	})
}

func TestSimplifyLoopGotosContinue(t *testing.T) {
	stmts := []Stmt{
		&Label{Name: "$L"},
		&While{
			Cond: varExpr("cond"),
			Body: []Stmt{
				&If{Cond: varExpr("flag"), Then: []Stmt{&Goto{Name: "$L"}}},
				&ExprStmt{Value: callExpr("work")},
			},
		},
	}
	want := "while (cond) {\n  if (flag) {\n    continue;\n  }\n  work();\n}\n"
	if got := StmtsToString(simplifyGotoGuards(stmts)); got != want {
		t.Fatalf("loop header goto output:\n%s\nwant:\n%s", got, want)
	}

	stub := []Stmt{
		&While{
			Cond: varExpr("cond"),
			Body: []Stmt{
				&If{Cond: varExpr("flag"), Then: []Stmt{
					&Comment{Text: "unstructured jump to block 4"},
					&Goto{Name: "$M"},
				}},
				&Label{Name: "$M"},
				&Continue{},
			},
		},
	}
	want = "while (cond) {\n  if (flag) {\n    continue;\n  }\n  $M:\n  continue;\n}\n"
	if got := StmtsToString(simplifyGotoGuards(stub)); got != want {
		t.Fatalf("continue stub goto output:\n%s\nwant:\n%s", got, want)
	}
}

func TestSimplifyLoopGotosFailClosed(t *testing.T) {
	// A goto inside a nested loop targets the outer header, so a plain
	// continue would bind to the inner loop and must not be emitted.
	stmts := []Stmt{
		&Label{Name: "$L"},
		&While{
			Cond: varExpr("outer"),
			Body: []Stmt{
				&While{
					Cond: varExpr("inner"),
					Body: []Stmt{
						&If{Cond: varExpr("flag"), Then: []Stmt{&Goto{Name: "$L"}}},
					},
				},
			},
		},
	}
	want := "$L:\nwhile (outer) {\n  while (inner) {\n    if (flag) {\n      goto $L;\n    }\n  }\n}\n"
	if got := StmtsToString(simplifyGotoGuards(stmts)); got != want {
		t.Fatalf("nested loop goto output:\n%s\nwant:\n%s", got, want)
	}
}

func TestSimplifyReturnGotos(t *testing.T) {
	stmts := []Stmt{
		&If{Cond: varExpr("flag"), Then: []Stmt{&Goto{Name: "$L"}}},
		&ExprStmt{Value: callExpr("after")},
		&Label{Name: "$L"},
		&Return{Value: undefinedExpr()},
	}
	want := "if (flag) {\n  return undefined;\n}\nafter();\nreturn undefined;\n"
	if got := StmtsToString(simplifyGotoGuards(stmts)); got != want {
		t.Fatalf("return goto output:\n%s\nwant:\n%s", got, want)
	}

	// A goto from a finally clause keeps its explicit form because converting
	// it to return would change finally completion semantics.
	finally := []Stmt{
		&Try{
			Body:    []Stmt{&ExprStmt{Value: callExpr("work")}},
			Finally: []Stmt{&If{Cond: varExpr("flag"), Then: []Stmt{&Goto{Name: "$L"}}}},
		},
		&Label{Name: "$L"},
		&Return{},
	}
	want = "try {\n  work();\n} finally {\n  if (flag) {\n    goto $L;\n  }\n}\n$L:\nreturn;\n"
	if got := StmtsToString(simplifyGotoGuards(finally)); got != want {
		t.Fatalf("finally goto output:\n%s\nwant:\n%s", got, want)
	}
}

func TestDropRedundantFallthroughGotos(t *testing.T) {
	t.Run("conditional branch ending at following label", func(t *testing.T) {
		stmts := []Stmt{
			&If{
				Cond: varExpr("flag"),
				Then: []Stmt{&ExprStmt{Value: callExpr("work")}, &Goto{Name: "$L"}},
			},
			&Label{Name: "$L"},
			&Return{Value: intExpr(1)},
		}
		want := "if (flag) {\n  work();\n}\nreturn 1;\n"
		if got := StmtsToString(simplifyGotoGuards(stmts)); got != want {
			t.Fatalf("output:\n%s\nwant:\n%s", got, want)
		}
	})
	t.Run("try body ending at following label keeps finalizer", func(t *testing.T) {
		stmts := []Stmt{
			&Try{
				Body:    []Stmt{&ExprStmt{Value: callExpr("work")}, &Goto{Name: "$L"}},
				Finally: []Stmt{&ExprStmt{Value: callExpr("cleanup")}},
			},
			&Label{Name: "$L"},
			&Return{Value: intExpr(1)},
		}
		want := "try {\n  work();\n} finally {\n  cleanup();\n}\n$L:\nreturn 1;\n"
		if got := StmtsToString(simplifyGotoGuards(stmts)); got != want {
			t.Fatalf("output:\n%s\nwant:\n%s", got, want)
		}
	})
	t.Run("direct goto before label", func(t *testing.T) {
		stmts := []Stmt{
			&Goto{Name: "$L"},
			&Label{Name: "$L"},
			&Return{Value: intExpr(1)},
		}
		want := "$L:\nreturn 1;\n"
		if got := StmtsToString(simplifyGotoGuards(stmts)); got != want {
			t.Fatalf("output:\n%s\nwant:\n%s", got, want)
		}
	})
	t.Run("loop body goto exits loop and stays", func(t *testing.T) {
		stmts := []Stmt{
			&While{
				Cond: varExpr("c"),
				Body: []Stmt{&ExprStmt{Value: callExpr("work")}, &Goto{Name: "$L"}},
			},
			&Label{Name: "$L"},
			&Return{Value: intExpr(1)},
		}
		got := StmtsToString(simplifyGotoGuards(stmts))
		if !strings.Contains(got, "goto $L;") {
			t.Fatalf("loop exit goto was dropped:\n%s", got)
		}
	})
	t.Run("label not immediately after branch stays", func(t *testing.T) {
		stmts := []Stmt{
			&If{Cond: varExpr("flag"), Then: []Stmt{&Goto{Name: "$L"}}},
			&ExprStmt{Value: callExpr("side")},
			&Label{Name: "$L"},
			&Return{Value: intExpr(1)},
		}
		got := StmtsToString(dropRedundantFallthroughGotos(stmts))
		if !strings.Contains(got, "goto $L;") {
			t.Fatalf("skip-side-effect goto was dropped:\n%s", got)
		}
	})
}
