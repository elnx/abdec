package decomp

import (
	"strings"
	"testing"
)

// TestDeadStoreCopyChainCollapses verifies that a chain of single-use
// temporaries and a known source local collapses without duplicating or
// reordering the effectful initializer.
func TestDeadStoreCopyChainCollapses(t *testing.T) {
	stmts := []Stmt{
		&Let{Name: "$t0", Value: &Call{Callee: varExpr("f")}, Decl: true},
		&Let{Name: "$t1", Value: varExpr("$t0"), Decl: true},
		&Assign{Target: varExpr("v"), Value: varExpr("$t1")},
		&Return{Value: varExpr("v")},
	}
	d := &dctx{decls: map[string]bool{"v": true}}
	got := StmtsToString(d.reduceTemps(stmts))
	want := "v = f();\nreturn v;\n"
	if got != want {
		t.Fatalf("got:\n%s\nwant:\n%s", got, want)
	}
	if strings.Count(got, "f()") != 1 {
		t.Fatalf("initializer was duplicated or lost:\n%s", got)
	}
}

// TestDeadStoreRemovesDeadLocalUseExposesSingleUseTemp covers the common
// compiler shape `let $t = f(); v = $t; if ($t === x) return 1; v = 0;`:
// the dead store to v is removed, which reduces $t to one use and lets the
// temporary inline into the condition.
func TestDeadStoreRemovesDeadLocalUseExposesSingleUseTemp(t *testing.T) {
	stmts := []Stmt{
		&Let{Name: "$t0", Value: &Call{Callee: varExpr("f")}, Decl: true},
		&Assign{Target: varExpr("v"), Value: varExpr("$t0")},
		&If{
			Cond: &Bin{Op: "===", L: varExpr("$t0"), R: varExpr("x")},
			Then: []Stmt{&Return{Value: intExpr(1)}},
		},
		&Assign{Target: varExpr("v"), Value: intExpr(0)},
		&Return{Value: varExpr("v")},
	}
	d := &dctx{decls: map[string]bool{"v": true, "x": true}}
	got := StmtsToString(d.reduceTemps(stmts))
	want := "if (f() === x) {\n  return 1;\n}\nv = 0;\nreturn v;\n"
	if got != want {
		t.Fatalf("got:\n%s\nwant:\n%s", got, want)
	}
	if strings.Count(got, "f()") != 1 {
		t.Fatalf("call count changed:\n%s", got)
	}
}

// TestDeadStoreAwaitSingleUse covers single-use await temporaries, an unused
// await binding, and the multi-use negative case.
func TestDeadStoreAwaitSingleUse(t *testing.T) {
	t.Run("single-use-return", func(t *testing.T) {
		stmts := []Stmt{
			&Let{Name: "$await0", Value: &Await{X: &Call{Callee: varExpr("f")}}, Decl: true},
			&Return{Value: varExpr("$await0")},
		}
		got := reduceStmts(stmts)
		if want := "return await f();\n"; got != want {
			t.Fatalf("got:\n%s\nwant:\n%s", got, want)
		}
		if strings.Count(got, "await ") != 1 {
			t.Fatalf("await duplicated or lost:\n%s", got)
		}
	})
	t.Run("single-use-assignment", func(t *testing.T) {
		stmts := []Stmt{
			&Let{Name: "$await0", Value: &Await{X: &Call{Callee: varExpr("f")}}, Decl: true},
			&Assign{Target: varExpr("v"), Value: varExpr("$await0")},
			&Return{Value: varExpr("v")},
		}
		d := &dctx{decls: map[string]bool{"v": true}}
		got := StmtsToString(d.reduceTemps(stmts))
		if want := "v = await f();\nreturn v;\n"; got != want {
			t.Fatalf("got:\n%s\nwant:\n%s", got, want)
		}
		if strings.Count(got, "await ") != 1 {
			t.Fatalf("await duplicated or lost:\n%s", got)
		}
	})
	t.Run("await-chain", func(t *testing.T) {
		stmts := []Stmt{
			&Let{Name: "$await0", Value: &Await{X: &Call{Callee: varExpr("f")}}, Decl: true},
			&Let{Name: "$t0", Value: varExpr("$await0"), Decl: true},
			&Return{Value: varExpr("$t0")},
		}
		got := reduceStmts(stmts)
		if want := "return await f();\n"; got != want {
			t.Fatalf("got:\n%s\nwant:\n%s", got, want)
		}
		if strings.Count(got, "await ") != 1 {
			t.Fatalf("await duplicated or lost:\n%s", got)
		}
	})
	t.Run("unused-await-preserved-once", func(t *testing.T) {
		stmts := []Stmt{
			&Let{Name: "$await0", Value: &Await{X: &Call{Callee: varExpr("f")}}, Decl: true},
			&Return{Value: intExpr(0)},
		}
		got := reduceStmts(stmts)
		if want := "await f();\nreturn 0;\n"; got != want {
			t.Fatalf("got:\n%s\nwant:\n%s", got, want)
		}
		if strings.Count(got, "await ") != 1 {
			t.Fatalf("await duplicated or lost:\n%s", got)
		}
	})
	t.Run("multi-use-await-kept", func(t *testing.T) {
		stmts := []Stmt{
			&Let{Name: "$await0", Value: &Await{X: &Call{Callee: varExpr("f")}}, Decl: true},
			&Return{Value: &Bin{Op: "+", L: varExpr("$await0"), R: varExpr("$await0")}},
		}
		got := reduceStmts(stmts)
		want := "let $await0 = await f();\nreturn $await0 + $await0;\n"
		if got != want {
			t.Fatalf("got:\n%s\nwant:\n%s", got, want)
		}
		if strings.Count(got, "await ") != 1 {
			t.Fatalf("multi-use await duplicated:\n%s", got)
		}
	})
}

// TestDeadStoreLoopPostOverwritten makes sure a loop post store that is
// overwritten at the top of the next iteration before any read is removed,
// while the loop counter update stays.
func TestDeadStoreLoopPostOverwritten(t *testing.T) {
	known := map[string]bool{"i": true, "x": true, "y": true, "n": true, "a": true, "b": true, "c": true}
	stmts := []Stmt{
		&For{
			Init: []Stmt{&Assign{Target: varExpr("i"), Value: intExpr(0)}},
			Cond: &Bin{Op: "<", L: varExpr("i"), R: varExpr("n")},
			Post: []Stmt{
				&Assign{Target: varExpr("i"), Value: &Bin{Op: "+", L: varExpr("i"), R: intExpr(1)}},
				&Assign{Target: varExpr("x"), Value: varExpr("a")},
				&Assign{Target: varExpr("y"), Value: &Bin{Op: "+", L: stringExpr("s"), R: varExpr("i")}},
			},
			Body: []Stmt{
				&Assign{Target: varExpr("x"), Value: varExpr("b")},
				&ExprStmt{Value: &Call{Callee: varExpr("use"), Args: []Expr{varExpr("x")}}},
				&Assign{Target: varExpr("y"), Value: varExpr("c")},
				&ExprStmt{Value: &Call{Callee: varExpr("use"), Args: []Expr{varExpr("y")}}},
			},
		},
	}
	got := StmtsToString(dropDeadLocalStores(stmts, known))
	want := "for (i = 0; i < n; i = i + 1) {\n" +
		"  x = b;\n" +
		"  use(x);\n" +
		"  y = c;\n" +
		"  use(y);\n" +
		"}\n"
	if got != want {
		t.Fatalf("got:\n%s\nwant:\n%s", got, want)
	}
}

// TestDeadStoreLoopConditionReadsValue is the negative loop case: a store in
// the body is read by the loop condition on the next iteration or after the
// loop, so liveness must keep it.
func TestDeadStoreLoopConditionReadsValue(t *testing.T) {
	known := map[string]bool{"x": true, "n": true, "a": true}
	stmts := []Stmt{
		&While{
			Cond: &Bin{Op: "<", L: varExpr("x"), R: varExpr("n")},
			Body: []Stmt{&Assign{Target: varExpr("x"), Value: varExpr("a")}},
		},
	}
	got := StmtsToString(dropDeadLocalStores(stmts, known))
	want := "while (x < n) {\n  x = a;\n}\n"
	if got != want {
		t.Fatalf("got:\n%s\nwant:\n%s", got, want)
	}

	// A for-loop post store feeds the condition, so it must survive even
	// though the body overwrites the same name before that post runs.
	forStmts := []Stmt{
		&For{
			Cond: &Bin{Op: "<", L: varExpr("x"), R: varExpr("n")},
			Post: []Stmt{&Assign{Target: varExpr("x"), Value: varExpr("a")}},
			Body: []Stmt{&Assign{Target: varExpr("x"), Value: varExpr("x")}},
		},
	}
	got = StmtsToString(dropDeadLocalStores(forStmts, known))
	want = "for (; x < n; x = a) {\n}\n"
	if got != want {
		t.Fatalf("got:\n%s\nwant:\n%s", got, want)
	}
}

// TestDeadStoreTryCatchKeepsExceptionObservedStore is the exception-ordering
// negative test: `v = 1` is overwritten by `v = f()`, but if f() throws before
// storing, the catch block still observes v == 1. Liveness must not remove it.
func TestDeadStoreTryCatchKeepsExceptionObservedStore(t *testing.T) {
	known := map[string]bool{"v": true}
	stmts := []Stmt{
		&Try{
			Body: []Stmt{
				&Assign{Target: varExpr("v"), Value: intExpr(1)},
				&Assign{Target: varExpr("v"), Value: &Call{Callee: varExpr("f")}},
			},
			Catches: []Catch{{
				Param: "$exception",
				Type:  "any",
				Body:  []Stmt{&ExprStmt{Value: &Call{Callee: varExpr("use"), Args: []Expr{varExpr("v")}}}},
			}},
		},
	}
	got := StmtsToString(dropDeadLocalStores(stmts, known))
	want := "try {\n" +
		"  v = 1;\n" +
		"  v = f();\n" +
		"} catch ($exception: any) {\n" +
		"  use(v);\n" +
		"}\n"
	if got != want {
		t.Fatalf("exception-visible store was removed:\n%s", got)
	}
}

// TestDeadStoreTryCatchPreservesEffectOrder checks that dead effectful stores
// inside a try stay in place as statements, so a throw still transfers to the
// catch at the same point.
func TestDeadStoreTryCatchPreservesEffectOrder(t *testing.T) {
	stmts := []Stmt{
		&Try{
			Body: []Stmt{
				&Let{Name: "$t0", Value: &Call{Callee: varExpr("f")}, Decl: true},
				&Let{Name: "$t1", Value: &Call{Callee: varExpr("g")}, Decl: true},
			},
			Catches: []Catch{{
				Param: "$exception",
				Type:  "any",
				Body:  []Stmt{&Return{Value: intExpr(1)}},
			}},
		},
		&Return{Value: intExpr(0)},
	}
	got := reduceStmts(stmts)
	want := "try {\n  f();\n  g();\n} catch ($exception: any) {\n  return 1;\n}\nreturn 0;\n"
	if got != want {
		t.Fatalf("got:\n%s\nwant:\n%s", got, want)
	}
}

// TestStringConcatFold covers safe empty-wrapper removal and preserves
// conversions on unknown operands.
func TestStringConcatFold(t *testing.T) {
	plus := func(l, r Expr) Expr { return &Bin{Op: "+", L: l, R: r} }
	cases := []struct {
		name string
		in   Expr
		want string
	}{
		{
			name: "trailing-empty-after-concat",
			in:   plus(plus(stringExpr(""), varExpr("x")), stringExpr("")),
			want: `"" + x`,
		},
		{
			name: "nested-leading-empty",
			in:   plus(stringExpr(""), plus(stringExpr(""), varExpr("x"))),
			want: `"" + x`,
		},
		{
			name: "nested-left-concat",
			in:   plus(stringExpr(""), plus(plus(stringExpr(""), varExpr("x")), stringExpr("s"))),
			want: `"" + x + "s"`,
		},
		{
			name: "prefixed-concat-trailing-empty",
			in:   plus(plus(stringExpr("a"), varExpr("x")), stringExpr("")),
			want: `"a" + x`,
		},
		{
			name: "call-concat-trailing-empty",
			in:   plus(plus(stringExpr(""), &Call{Callee: varExpr("f")}), stringExpr("")),
			want: `"" + f()`,
		},
		{
			name: "empty-plus-string-literal",
			in:   plus(stringExpr(""), stringExpr("abc")),
			want: `"abc"`,
		},
		{
			name: "string-ternary",
			in:   plus(stringExpr(""), &Ternary{Cond: varExpr("c"), Then: stringExpr("a"), Else: stringExpr("b")}),
			want: `c ? "a" : "b"`,
		},
		{
			name: "non-string-number-kept",
			in:   plus(stringExpr(""), intExpr(1)),
			want: `"" + 1`,
		},
		{
			name: "non-string-variable-kept",
			in:   plus(varExpr("n"), stringExpr("")),
			want: `n + ""`,
		},
		{
			name: "non-string-call-kept",
			in:   plus(stringExpr(""), &Call{Callee: varExpr("f")}),
			want: `"" + f()`,
		},
		{
			name: "number-addition-kept",
			in:   plus(stringExpr(""), plus(varExpr("n"), intExpr(1))),
			want: `"" + (n + 1)`,
		},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			got, _ := foldConcatExpr(tc.in)
			if s := exprString(got); s != tc.want {
				t.Fatalf("got %q, want %q", s, tc.want)
			}
		})
	}
}

// TestStringConcatFoldStatementPipeline verifies the statement-tree walk and
// the pipeline hook in dropNoOpExprs.
func TestStringConcatFoldStatementPipeline(t *testing.T) {
	inner := &Bin{Op: "+", L: stringExpr(""), R: varExpr("x")}
	stmts := []Stmt{
		&Return{Value: &Bin{Op: "+", L: inner, R: stringExpr("")}},
	}
	got := StmtsToString(dropNoOpExprs(stmts))
	if want := "return \"\" + x;\n"; got != want {
		t.Fatalf("got:\n%s\nwant:\n%s", got, want)
	}
	// Evaluation order and the single coercion survive nested cleanup.
	folded := StmtsToString(foldStringConcats([]Stmt{
		&If{
			Cond: &Bin{Op: "+", L: stringExpr(""), R: &Bin{Op: "+", L: stringExpr(""), R: varExpr("y")}},
			Then: []Stmt{&ExprStmt{Value: &Call{Callee: varExpr("f"), Args: []Expr{
				&Bin{Op: "+", L: &Bin{Op: "+", L: stringExpr(""), R: varExpr("z")}, R: stringExpr("")},
			}}}},
		},
	}))
	if strings.Count(folded, `"" +`) != 2 || strings.Contains(folded, `+ ""`) {
		t.Fatalf("unexpected folded output:\n%s", folded)
	}
}

// TestDeadStoreInsideTryWhenHandlerIgnoresName checks that the try/catch
// protection is selective: overwritten pure stores inside a try are still
// removed when neither the handlers nor the code after the try can observe
// the name.
func TestDeadStoreInsideTryWhenHandlerIgnoresName(t *testing.T) {
	known := map[string]bool{"v": true}
	stmts := []Stmt{
		&Try{
			Body: []Stmt{
				&Assign{Target: varExpr("v"), Value: intExpr(1)},
				&Assign{Target: varExpr("v"), Value: intExpr(2)},
				&ExprStmt{Value: &Call{Callee: varExpr("use"), Args: []Expr{varExpr("v")}}},
			},
			Catches: []Catch{{
				Param: "$exception",
				Type:  "any",
				Body:  []Stmt{&ExprStmt{Value: &Call{Callee: varExpr("log"), Args: []Expr{stringExpr("x")}}}},
			}},
		},
	}
	got := StmtsToString(dropDeadLocalStores(stmts, known))
	want := "try {\n" +
		"  v = 2;\n" +
		"  use(v);\n" +
		"} catch ($exception: any) {\n" +
		"  log(\"x\");\n" +
		"}\n"
	if got != want {
		t.Fatalf("got:\n%s\nwant:\n%s", got, want)
	}
}
