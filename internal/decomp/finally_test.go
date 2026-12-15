package decomp

import "testing"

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
