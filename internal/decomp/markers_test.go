package decomp

import (
	"strings"
	"testing"
)

// TestProtocolExprRendersLegacyHelperText pins the exact helper spelling the
// typed marker replaced, so rendered output stays stable whether or not for-of
// recovery recognizes the marker.
func TestProtocolExprRendersLegacyHelperText(t *testing.T) {
	cases := []struct {
		name string
		e    Expr
		want string
	}{
		{"sync iterator", &ProtocolExpr{Kind: ProtocolIterator, Target: varExpr("xs")}, "getiterator(xs, 0)"},
		{"other iterator variant", &ProtocolExpr{Kind: ProtocolIterator, Target: varExpr("xs"), Variant: 1}, "getIterator(xs)"},
		{"property iterator", &ProtocolExpr{Kind: ProtocolPropIterator, Target: varExpr("o")}, "getpropiterator(o)"},
		{"missing target", &ProtocolExpr{Kind: ProtocolIterator}, "getiterator(undefined, 0)"},
	}
	for _, tc := range cases {
		if got := exprString(tc.e); got != tc.want {
			t.Fatalf("%s: exprString = %q, want %q", tc.name, got, tc.want)
		}
	}
}

// TestProtocolExprKeepsMemberPrecedence guards the postfix shape used when the
// protocol markers are consumed as `.next`/`.return` receivers.
func TestProtocolExprKeepsMemberPrecedence(t *testing.T) {
	e := &Prop{Obj: &ProtocolExpr{Kind: ProtocolIterator, Target: varExpr("xs")}, Name: "next"}
	if got, want := exprString(e), "getiterator(xs, 0).next"; got != want {
		t.Fatalf("member on marker = %q, want %q", got, want)
	}
}

// TestForOfArgsAcceptTypedAndLegacyMarkers checks the centralized matcher takes
// the typed marker emitted by protocol_ops and the legacy helper text emitted by
// other producers.
func TestForOfArgsAcceptTypedAndLegacyMarkers(t *testing.T) {
	cases := []struct {
		name string
		e    Expr
	}{
		{"typed", &ProtocolExpr{Kind: ProtocolIterator, Target: varExpr("xs")}},
		{"legacy", &Raw{Text: "getiterator(xs, 0)"}},
	}
	for _, tc := range cases {
		args, ok := forOfRawArgs(tc.e, "getiterator")
		if !ok || len(args) != 2 || args[0] != "xs" || args[1] != "0" {
			t.Fatalf("%s: forOfRawArgs = %v, %v; want [xs 0], true", tc.name, args, ok)
		}
		if arg, ok := forOfIterRawArg(tc.e); !ok || arg != "xs" {
			t.Fatalf("%s: forOfIterRawArg = %q, %v; want xs, true", tc.name, arg, ok)
		}
		if !forOfIsProtocolCall(tc.e) {
			t.Fatalf("%s: marker not recognized as a protocol call", tc.name)
		}
	}

	propCases := []struct {
		name string
		e    Expr
	}{
		{"typed", &ProtocolExpr{Kind: ProtocolPropIterator, Target: varExpr("o")}},
		{"legacy", &Raw{Text: "getpropiterator(o)"}},
	}
	for _, tc := range propCases {
		args, ok := forOfRawArgs(tc.e, "getpropiterator")
		if !ok || len(args) != 1 || args[0] != "o" {
			t.Fatalf("%s: property iterator args = %v, %v; want [o], true", tc.name, args, ok)
		}
	}
}

// TestForOfRawArgsKeepsLegacyFallback guards shapes the typed marker cannot
// represent: they must still be parsed from Raw text, and a typed marker of
// another kind must not match.
func TestForOfRawArgsKeepsLegacyFallback(t *testing.T) {
	legacy := &Raw{Text: "getiterator(a.b, 1)"}
	if _, ok := asProtocolExpr(legacy); ok {
		t.Fatal("non-canonical getiterator shape parsed as a typed marker")
	}
	args, ok := forOfRawArgs(legacy, "getiterator")
	if !ok || len(args) != 2 || args[0] != "a.b" || args[1] != "1" {
		t.Fatalf("legacy fallback args = %v, %v; want [a.b 1], true", args, ok)
	}
	if _, ok := forOfRawArgs(&ProtocolExpr{Kind: ProtocolPropIterator, Target: varExpr("o")}, "getiterator"); ok {
		t.Fatal("property iterator marker matched getiterator")
	}
}

// TestForOfRecoversTypedIteratorSetup checks the recognizer accepts the typed
// setup binding emitted for `for (const v of xs)`.
func TestForOfRecoversTypedIteratorSetup(t *testing.T) {
	d := &dctx{stmts: []Stmt{
		&Let{Name: "$it", Value: &ProtocolExpr{Kind: ProtocolIterator, Target: varExpr("xs")}, Decl: true},
		&Let{Name: "$n", Value: &Prop{Obj: varExpr("$it"), Name: "next"}, Decl: true},
	}}
	out := d.recoverForOf(&While{Body: forOfSyntheticIteratorBody()})
	loop, ok := out.(*ForOf)
	if !ok {
		t.Fatalf("typed iterator setup not recovered: %T", out)
	}
	if got := exprString(loop.Iterable); got != "xs" {
		t.Fatalf("iterable = %s, want xs", got)
	}
	if body := StmtsToString(loop.Body); strings.Contains(body, "$it") {
		t.Fatalf("typed setup temporary leaked into body:\n%s", body)
	}
}

// TestForOfDirectDoneGuardAcceptsTypedMarker checks the direct
// `getIterator(xs).next()` done guard path.
func TestForOfDirectDoneGuardAcceptsTypedMarker(t *testing.T) {
	call := &Call{Callee: &Prop{
		Obj:  &ProtocolExpr{Kind: ProtocolIterator, Target: varExpr("xs"), Variant: 1},
		Name: "next",
	}}
	guard := &If{
		Cond: &Un{Op: "!!", X: &Prop{Obj: call, Name: "done"}},
		Then: []Stmt{&Break{}},
	}
	iterable, ok := forOfDirectDoneGuard(guard)
	if !ok || exprString(iterable) != "xs" {
		t.Fatalf("typed done guard = %v, %v; want xs, true", iterable, ok)
	}
}

// TestProtocolMarkerNeedsIdentity guards the emit-time materialization: a
// protocol setup value must be stored in a temp like the raw intrinsic it
// replaced, otherwise register stores change shape.
func TestProtocolMarkerNeedsIdentity(t *testing.T) {
	if !needsIdentity(&ProtocolExpr{Kind: ProtocolIterator, Target: varExpr("xs")}) {
		t.Fatal("typed iterator setup is not treated as identity-bearing")
	}
}

// TestReduceTempsKeepsTempMentionedOnlyInProtocolMarker guards the opaque text
// path: a temporary referenced only by a typed marker must not be removed.
func TestReduceTempsKeepsTempMentionedOnlyInProtocolMarker(t *testing.T) {
	stmts := []Stmt{
		&Let{Name: "$t5", Value: intExpr(1), Decl: true},
		&Let{Name: "v0", Value: &ProtocolExpr{Kind: ProtocolIterator, Target: varExpr("$t5")}, Decl: true},
	}
	got := StmtsToString((&dctx{}).reduceTemps(stmts))
	if !strings.Contains(got, "$t5 = 1;") {
		t.Fatalf("temporary mentioned only in a typed marker was dropped:\n%s", got)
	}
	if !strings.Contains(got, "getiterator($t5, 0)") {
		t.Fatalf("typed marker lost its target:\n%s", got)
	}
}
