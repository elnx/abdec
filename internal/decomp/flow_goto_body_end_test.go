package decomp

import (
	"strings"
	"testing"
)

// TestSimplifyGotoBodyEndContinueRewritesTrailingLabel covers gotos that jump
// to a label at the end of a loop body. Reaching the loop body end is exactly a
// continue, so the explicit goto and label become structured control flow.
func TestSimplifyGotoBodyEndContinueRewritesTrailingLabel(t *testing.T) {
	stmts := []Stmt{
		&While{
			Cond: varExpr("cond"),
			Body: []Stmt{
				&If{Cond: varExpr("a"), Then: []Stmt{&Goto{Name: "$Lend"}}},
				&ExprStmt{Value: callExpr("work")},
				&If{Cond: varExpr("b"), Then: []Stmt{&Goto{Name: "$Lend"}}},
				&Comment{Text: "unstructured jump to block 9"},
				&Label{Name: "$Lend"},
			},
		},
	}
	got := StmtsToString(simplifyGotoGuards(stmts))
	for _, want := range []string{
		"while (cond) {",
		"if (a) {\n    continue;\n  }",
		"if (b) {\n    continue;\n  }",
		"work();",
	} {
		if !strings.Contains(got, want) {
			t.Fatalf("body-end goto not structured (%q missing):\n%s", want, got)
		}
	}
	for _, bad := range []string{"goto", "$Lend", "unstructured"} {
		if strings.Contains(got, bad) {
			t.Fatalf("body-end fallback leftover %q:\n%s", bad, got)
		}
	}
}

// TestSimplifyGotoBodyEndKeepsNestedLoopAndExternalRefs guards the fail-closed
// boundaries: a goto from a nested loop would bind continue to the inner loop,
// and a goto from outside the loop targets a label that must stay defined.
func TestSimplifyGotoBodyEndKeepsNestedLoopAndExternalRefs(t *testing.T) {
	nested := []Stmt{
		&While{
			Cond: varExpr("outer"),
			Body: []Stmt{
				&While{
					Cond: varExpr("inner"),
					Body: []Stmt{
						&If{Cond: varExpr("flag"), Then: []Stmt{&Goto{Name: "$Lend"}}},
					},
				},
				&Label{Name: "$Lend"},
			},
		},
	}
	got := StmtsToString(simplifyGotoGuards(nested))
	if !strings.Contains(got, "goto $Lend;") || !strings.Contains(got, "$Lend:") {
		t.Fatalf("nested-loop goto was retargeted:\n%s", got)
	}

	external := []Stmt{
		&If{Cond: varExpr("fromOuter"), Then: []Stmt{&Goto{Name: "$Lend"}}},
		&While{
			Cond: varExpr("cond"),
			Body: []Stmt{
				&ExprStmt{Value: callExpr("work")},
				&Label{Name: "$Lend"},
			},
		},
	}
	got = StmtsToString(simplifyGotoGuards(external))
	if !strings.Contains(got, "goto $Lend;") || !strings.Contains(got, "$Lend:") {
		t.Fatalf("externally referenced body-end label was removed:\n%s", got)
	}
}

// TestSimplifyGotoBodyEndForOf covers the recovered for-of loop shape, where a
// jump to the end of the body advances to the next iterator element just like
// continue.
func TestSimplifyGotoBodyEndForOf(t *testing.T) {
	stmts := []Stmt{
		&ForOf{
			Decl:     "x",
			Iterable: varExpr("items"),
			Body: []Stmt{
				&If{Cond: varExpr("skip"), Then: []Stmt{&Goto{Name: "$Lnext"}}},
				&ExprStmt{Value: callExpr("use")},
				&Label{Name: "$Lnext"},
			},
		},
	}
	want := "for (const x of items) {\n  if (skip) {\n    continue;\n  }\n  use();\n}\n"
	if got := StmtsToString(simplifyGotoGuards(stmts)); got != want {
		t.Fatalf("for-of body-end goto output:\n%s\nwant:\n%s", got, want)
	}
}
