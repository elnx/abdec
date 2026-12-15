package decomp

import (
	"strings"
	"testing"
)

func TestFinallySafetyFiltersRejectUnsafeBodies(t *testing.T) {
	cases := []struct {
		name  string
		stmts []Stmt
		want  bool
		check func([]Stmt) bool
	}{
		{
			name:  "label",
			stmts: []Stmt{&Label{Name: "$L1"}, &ExprStmt{Value: varExpr("cleanup")}},
			want:  true,
			check: finallyBodyHasControlMarkers,
		},
		{
			name:  "goto",
			stmts: []Stmt{&Goto{Name: "$L1"}},
			want:  true,
			check: finallyBodyHasControlMarkers,
		},
		{
			name:  "unstructured comment",
			stmts: []Stmt{&Comment{Text: "unstructured catch"}},
			want:  true,
			check: finallyBodyHasUnstructured,
		},
		{
			name:  "exception binding",
			stmts: []Stmt{&ExprStmt{Value: varExpr("$exception")}},
			want:  true,
			check: finallyBodyHasException,
		},
		{
			name:  "value return",
			stmts: []Stmt{&Return{Value: varExpr("cleanupResult")}},
			want:  true,
			check: finallyBodyHasValueReturn,
		},
		{
			name:  "plain cleanup",
			stmts: []Stmt{&ExprStmt{Value: varExpr("cleanup")}},
			want:  false,
			check: func(stmts []Stmt) bool {
				return finallyBodyHasControlMarkers(stmts) || finallyBodyHasUnstructured(stmts) ||
					finallyBodyHasException(stmts) || finallyBodyHasValueReturn(stmts)
			},
		},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			if got := tc.check(tc.stmts); got != tc.want {
				t.Fatalf("check = %v, want %v", got, tc.want)
			}
		})
	}
}

// TestFinalizerClassifiedAsCFGMetadata checks that the finally dispatcher is
// recognized from the CFG alone, before any emission, and that the flag is
// mirrored into both handler views.
func TestFinalizerClassifiedAsCFGMetadata(t *testing.T) {
	f, m := openAbcMethod(t, "../../testdata/finally_probe.abc", "#*#cleanupProbe")
	c := buildCFG(f, m.Code.Bytes, m.Code.TryBlocks)
	if !c.finalizersKnown {
		t.Fatal("handler classification did not run")
	}
	var finalizers, regular int
	for _, tr := range c.tries {
		for _, h := range tr.catches {
			if !h.finalizer {
				regular++
				continue
			}
			finalizers++
			if h.finalizerEnd <= h.start || h.finalizerEnd > len(c.blocks) {
				t.Fatalf("finalizer span [%d,%d) is out of range", h.start, h.finalizerEnd)
			}
			if !c.hasFinallySentinel(h.start, h.finalizerEnd) {
				t.Fatalf("finalizer [%d,%d) lacks dispatcher sentinels", h.start, h.finalizerEnd)
			}
			if end, ok := c.finalizerSpan(h); !ok || end != h.finalizerEnd {
				t.Fatalf("pure classifier = (%d,%v), want (%d,true)", end, ok, h.finalizerEnd)
			}
		}
	}
	if finalizers != 1 || regular != 1 {
		t.Fatalf("finalizers=%d regular=%d, want 1/1", finalizers, regular)
	}
	mirrored := 0
	for _, h := range c.handlers {
		if h.finalizer {
			mirrored++
		}
	}
	if mirrored != finalizers {
		t.Fatalf("%d handlers carry the finalizer flag, want %d", mirrored, finalizers)
	}
}

// TestFinallyRegionFlattensSharedCatchWrapper covers a compiler shape where
// the finally region starts at the outer try and covers the whole catch
// region: the protected body is emitted as one nested try with the user catch,
// and the finally wraps it. Flattening restores the source's single
// try/catch/finally instead of "try { try { } catch { } } finally { }".
func TestFinallyRegionFlattensSharedCatchWrapper(t *testing.T) {
	for _, name := range []string{"#*#cleanupProbe", "#*#finallyReturnProbe"} {
		f, m := openAbcMethod(t, "../../testdata/finally_probe.abc", name)
		res, err := Method(f, m)
		if err != nil {
			t.Fatalf("%s: %v", name, err)
		}
		src := StmtsToString(res.Stmts)
		if got := strings.Count(src, "try {"); got != 1 {
			t.Fatalf("%s: try statements = %d, want 1:\n%s", name, got, src)
		}
		if got := strings.Count(src, "} catch ($exception: any) {"); got != 1 {
			t.Fatalf("%s: catch clauses = %d, want 1:\n%s", name, got, src)
		}
		if got := strings.Count(src, "} finally {"); got != 1 {
			t.Fatalf("%s: finally clauses = %d, want 1:\n%s", name, got, src)
		}
		ci := strings.Index(src, "} catch ($exception: any) {")
		fi := strings.Index(src, "} finally {")
		if ci < 0 || fi < ci {
			t.Fatalf("%s: catch/finally are not siblings:\n%s", name, src)
		}
		if strings.Contains(src, "try {\n  try {") {
			t.Fatalf("%s: finally still wraps a nested try:\n%s", name, src)
		}
	}
	f, m := openAbcMethod(t, "../../testdata/finally_probe.abc", "#*#cleanupProbe")
	res, err := Method(f, m)
	if err != nil {
		t.Fatal(err)
	}
	want := "} catch ($exception: any) {\n  log(\"caught\");\n} finally {\n  log(\"cleanup\");\n}\n"
	if src := StmtsToString(res.Stmts); !strings.Contains(src, want) {
		t.Fatalf("catch and finally are not one statement:\n%s", src)
	}
}
