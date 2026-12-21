package decomp

import (
	"strings"
	"testing"
)

func TestSimplifyGotoGuardNestedPrefixDuplicatesFallback(t *testing.T) {
	stmts := []Stmt{
		&If{
			Cond: varExpr("c"),
			Then: []Stmt{
				&Assign{Target: varExpr("x"), Value: intExpr(1)},
				&If{Cond: varExpr("d"), Then: []Stmt{&Goto{Name: "$L"}}},
			},
		},
		&Assign{Target: varExpr("x"), Value: intExpr(2)},
		&Label{Name: "$L"},
		&ExprStmt{Value: callExpr("use")},
	}
	want := "if (c) {\n" +
		"  x = 1;\n" +
		"  if (!d) {\n" +
		"    x = 2;\n" +
		"  }\n" +
		"} else {\n" +
		"  x = 2;\n" +
		"}\n" +
		"use();\n"
	if got := StmtsToString(simplifyGotoGuards(stmts)); got != want {
		t.Fatalf("nested prefix guard output:\n%s\nwant:\n%s", got, want)
	}
}

func TestSimplifyGotoGuardNestedPrefixLoopFallback(t *testing.T) {
	stmts := []Stmt{
		&If{
			Cond: varExpr("c"),
			Then: []Stmt{
				&ExprStmt{Value: callExpr("work")},
				&If{Cond: varExpr("d"), Then: []Stmt{&Goto{Name: "$L18"}}},
			},
		},
		&For{
			Init: []Stmt{&Assign{Target: varExpr("i"), Value: intExpr(0)}},
			Cond: &Bin{Op: "<", L: varExpr("i"), R: varExpr("n")},
			Post: []Stmt{&Assign{Target: varExpr("i"), Value: &Bin{Op: "+", L: varExpr("i"), R: intExpr(1)}}},
			Body: []Stmt{&ExprStmt{Value: callExpr("encode")}},
		},
		&Label{Name: "$L18"},
		&Return{Value: varExpr("out")},
	}
	got := StmtsToString(simplifyGotoGuards(stmts))
	for _, bad := range []string{"goto", "$L18", "unstructured"} {
		if strings.Contains(got, bad) {
			t.Fatalf("fallback loop guard left %q:\n%s", bad, got)
		}
	}
	if n := strings.Count(got, "encode();"); n != 2 {
		t.Fatalf("fallback loop duplicated %d times, want 2:\n%s", n, got)
	}
	want := "if (c) {\n" +
		"  work();\n" +
		"  if (!d) {\n" +
		"    for (i = 0; i < n; i = i + 1) {\n" +
		"      encode();\n" +
		"    }\n" +
		"  }\n" +
		"} else {\n" +
		"  for (i = 0; i < n; i = i + 1) {\n" +
		"    encode();\n" +
		"  }\n" +
		"}\n" +
		"return out;\n"
	if got != want {
		t.Fatalf("nested loop fallback output:\n%s\nwant:\n%s", got, want)
	}
}

func TestSimplifyGotoGuardNestedFlattensBody(t *testing.T) {
	stmts := []Stmt{
		&If{
			Cond: varExpr("a"),
			Then: []Stmt{
				&If{
					Cond: varExpr("b"),
					Then: []Stmt{
						&ExprStmt{Value: callExpr("sideEffect")},
						&Goto{Name: "$L"},
					},
				},
			},
		},
		&ExprStmt{Value: callExpr("fallback")},
		&Label{Name: "$L"},
		&ExprStmt{Value: callExpr("after")},
	}
	want := "if (a && b) {\n  sideEffect();\n} else {\n  fallback();\n}\nafter();\n"
	if got := StmtsToString(simplifyGotoGuards(stmts)); got != want {
		t.Fatalf("nested body flatten output:\n%s\nwant:\n%s", got, want)
	}
}

func TestSimplifyGotoGuardDuplicationHoistsFallbackDecl(t *testing.T) {
	stmts := []Stmt{
		&If{
			Cond: varExpr("c"),
			Then: []Stmt{
				&ExprStmt{Value: callExpr("pre")},
				&If{Cond: varExpr("d"), Then: []Stmt{&Goto{Name: "$L"}}},
			},
		},
		&Let{Name: "x", Decl: true, Value: intExpr(1)},
		&Label{Name: "$L"},
		&Return{Value: varExpr("x")},
	}
	want := "let x;\n" +
		"if (c) {\n" +
		"  pre();\n" +
		"  if (!d) {\n" +
		"    x = 1;\n" +
		"  }\n" +
		"} else {\n" +
		"  x = 1;\n" +
		"}\n" +
		"return x;\n"
	if got := StmtsToString(simplifyGotoGuards(stmts)); got != want {
		t.Fatalf("duplicated escaping declaration output:\n%s\nwant:\n%s", got, want)
	}
}

func TestSimplifyGotoGuardFailClosed(t *testing.T) {
	t.Run("switch in duplicated fallback", func(t *testing.T) {
		stmts := []Stmt{
			&If{
				Cond: varExpr("c"),
				Then: []Stmt{
					&ExprStmt{Value: callExpr("pre")},
					&If{Cond: varExpr("d"), Then: []Stmt{&Goto{Name: "$L"}}},
				},
			},
			&Switch{
				Discriminant: varExpr("v"),
				Cases:        []SwitchCase{{Value: intExpr(1), Body: []Stmt{&ExprStmt{Value: callExpr("work")}}}},
			},
			&Label{Name: "$L"},
			&ExprStmt{Value: callExpr("after")},
			&Return{},
		}
		got := StmtsToString(simplifyGotoGuards(stmts))
		if !strings.Contains(got, "goto $L;") || !strings.Contains(got, "$L:") {
			t.Fatalf("switch fallback guard was rewritten:\n%s", got)
		}
	})
	t.Run("goto inside loop targeting outer label", func(t *testing.T) {
		stmts := []Stmt{
			&While{
				Cond: varExpr("cond"),
				Body: []Stmt{
					&If{Cond: varExpr("flag"), Then: []Stmt{&Goto{Name: "$L"}}},
					&ExprStmt{Value: callExpr("work")},
				},
			},
			&Label{Name: "$L"},
			&ExprStmt{Value: callExpr("after")},
			&Return{},
		}
		got := StmtsToString(simplifyGotoGuards(stmts))
		if !strings.Contains(got, "goto $L;") || !strings.Contains(got, "$L:") {
			t.Fatalf("outer-label loop goto was rewritten:\n%s", got)
		}
	})
	t.Run("prefix mentions hoisted fallback declaration", func(t *testing.T) {
		stmts := []Stmt{
			&If{
				Cond: varExpr("c"),
				Then: []Stmt{
					&ExprStmt{Value: callExpr("use")},
					&If{Cond: varExpr("d"), Then: []Stmt{&Goto{Name: "$L"}}},
				},
			},
			&Let{Name: "x", Decl: true, Value: intExpr(1)},
			&Label{Name: "$L"},
			&Return{Value: varExpr("x")},
		}
		// The prefix reads x before the fallback declaration; hoisting the
		// declaration would change which binding that read observes.
		stmts[0].(*If).Then[0] = &ExprStmt{Value: callExpr("useX")}
		stmts[0].(*If).Then[0].(*ExprStmt).Value = &Call{Callee: varExpr("use"), Args: []Expr{varExpr("x")}}
		got := StmtsToString(simplifyGotoGuards(stmts))
		if !strings.Contains(got, "goto $L;") || !strings.Contains(got, "$L:") {
			t.Fatalf("hoist-shadowing guard was rewritten:\n%s", got)
		}
	})
	t.Run("raw fallback", func(t *testing.T) {
		stmts := []Stmt{
			&If{
				Cond: varExpr("c"),
				Then: []Stmt{
					&ExprStmt{Value: callExpr("pre")},
					&If{Cond: varExpr("d"), Then: []Stmt{&Goto{Name: "$L"}}},
				},
			},
			&RawStmt{Text: "opaque();"},
			&Label{Name: "$L"},
			&ExprStmt{Value: callExpr("after")},
			&Return{},
		}
		got := StmtsToString(simplifyGotoGuards(stmts))
		if !strings.Contains(got, "goto $L;") || !strings.Contains(got, "$L:") {
			t.Fatalf("raw fallback guard was rewritten:\n%s", got)
		}
	})
}

func TestDropFlowResidueIteratorAndDuplicateReads(t *testing.T) {
	v1 := varExpr("v1")
	argQuote := &Prop{Obj: varExpr("arg0"), Name: "quote"}
	thisQuote := &Prop{Obj: varExpr("this"), Name: "quote"}
	stmts := []Stmt{
		&ForOf{Decl: "v", Iterable: v1, Body: []Stmt{&ExprStmt{Value: callExpr("visit")}}},
		&ExprStmt{Value: argQuote},
		&If{
			Cond: &Bin{Op: "!=", L: argQuote, R: undefinedExpr()},
			Then: []Stmt{
				&ExprStmt{Value: thisQuote},
				&If{
					Cond: &Bin{Op: "==", L: thisQuote, R: undefinedExpr()},
					Then: []Stmt{&Assign{Target: thisQuote, Value: &New{Callee: varExpr("Quote")}}},
				},
			},
		},
		&Assign{Target: v1, Value: &Prop{Obj: &Raw{Text: "getIterator(v1)"}, Name: "next"}},
		&ExprStmt{Value: &Prop{Obj: &Raw{Text: "getIterator($t3)"}, Name: "next"}},
		&Return{},
	}
	want := "for (const v of v1) {\n" +
		"  visit();\n" +
		"}\n" +
		"if (arg0.quote != undefined) {\n" +
		"  if (this.quote == undefined) {\n" +
		"    this.quote = new Quote();\n" +
		"  }\n" +
		"}\n" +
		"return;\n"
	if got := StmtsToString(dropFlowResidue(stmts)); got != want {
		t.Fatalf("residue cleanup output:\n%s\nwant:\n%s", got, want)
	}
}

func TestDropFlowResidueKeepsLiveAndEffectfulShapes(t *testing.T) {
	stmts := []Stmt{
		&Assign{Target: varExpr("v1"), Value: &Prop{Obj: &Raw{Text: "getIterator(v1)"}, Name: "next"}},
		&ExprStmt{Value: &Call{Callee: varExpr("use"), Args: []Expr{varExpr("v1")}}},
		&Assign{Target: varExpr("v2"), Value: &Prop{Obj: &Raw{Text: "getIterator(sideEffect())"}, Name: "next"}},
		&Assign{Target: varExpr("user"), Value: &Prop{Obj: &Raw{Text: "getIterator(xs)"}, Name: "next"}},
		&ExprStmt{Value: &Prop{Obj: varExpr("obj"), Name: "prop"}},
		&If{Cond: &Bin{Op: "!=", L: &Prop{Obj: varExpr("obj"), Name: "other"}, R: undefinedExpr()}, Then: []Stmt{&Return{}}},
		&Return{Value: varExpr("obj")},
	}
	want := StmtsToString(stmts)
	if got := StmtsToString(dropFlowResidue(stmts)); got != want {
		t.Fatalf("live/effectful residue was removed:\n%s\nwant:\n%s", got, want)
	}
}

func TestForOfDropUnusedIteratorSetupsPropNext(t *testing.T) {
	stmts := []Stmt{
		&Let{Name: "$t1", Decl: true, Value: &Prop{Obj: &Raw{Text: "getIterator(items)"}, Name: "next"}},
		&Return{},
	}
	proto := newForOfProtocol(stmts)
	got := StmtsToString(forOfDropUnusedIteratorSetups(stmts, proto))
	if want := "return;\n"; got != want {
		t.Fatalf("unused iterator setup output:\n%s\nwant:\n%s", got, want)
	}
}
