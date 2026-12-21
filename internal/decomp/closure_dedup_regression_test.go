package decomp

import (
	"strings"
	"testing"

	"github.com/elnx/abdec/internal/abc"
)

// TestClonedBuilderLambdaDeduplicatesReference reproduces the ArkUI
// params-generator shape: a builder lambda defined by the enclosing scope is
// cloned into a nested paramsLambda child. The clone must collapse to a
// reference to the canonical definition instead of emitting the same builder
// body twice.
func TestClonedBuilderLambdaDeduplicatesReference(t *testing.T) {
	f, c := lexSlotFixtureFile(t,
		lexSlotFixtureMethod{name: "#*#run", code: lexConcat(lexDefineFunc(3), lexDefineFunc(4), lexRet()), numArgs: 3},
		lexSlotFixtureMethod{name: "#*@0**#contentBuilder", code: lexRet(), numArgs: 3},
		lexSlotFixtureMethod{name: "#*@0**#paramsLambda", code: lexConcat(lexDefineFunc(5), lexRet()), numArgs: 3},
		lexSlotFixtureMethod{name: "#*@0**@5*#contentBuilder", code: lexRet(), numArgs: 3},
	)
	cache := newMethodCache()
	cloned := c.Methods[3]
	cache.m[c.Methods[0]] = &methodEntry{res: &Result{Stmts: []Stmt{
		&Let{Name: "count", Decl: true, Value: intExpr(0)},
		callStmt("use", varExpr("contentBuilder")),
		callStmt("use2", varExpr("paramsLambda")),
		&Return{},
	}}}
	cache.m[c.Methods[1]] = &methodEntry{res: &Result{Stmts: []Stmt{
		&Return{Value: varExpr("count")},
	}}}
	cache.m[c.Methods[2]] = &methodEntry{res: &Result{Stmts: []Stmt{
		&Return{Value: &ObjectLit{Fields: []ObjectField{{Key: "contentBuilder", Value: varExpr("contentBuilder_2")}}}},
	}}}
	cache.m[cloned] = &methodEntry{res: &Result{Stmts: []Stmt{
		&Return{Value: varExpr("count")},
	}}}
	prepareGroupRendering(f, []*abc.Class{c}, cache)
	if !cache.inlined[cloned] {
		t.Fatalf("clone lambda was not suppressed: %s", StmtsToString(cache.m[c.Methods[0]].res.Stmts))
	}
	out := renderLambdaFixture(lambdaFixture{f: f, c: c, cache: cache})
	if strings.Contains(out, "contentBuilder_2") {
		t.Fatalf("clone builder reference remained:\n%s", out)
	}
	if got := strings.Count(out, "=> count"); got != 1 {
		t.Fatalf("builder body count = %d, want 1:\n%s", got, out)
	}
	contentIdx := strings.Index(out, "let contentBuilder =")
	paramsIdx := strings.Index(out, "let paramsLambda =")
	if contentIdx < 0 || paramsIdx < 0 {
		t.Fatalf("canonical definitions missing:\n%s", out)
	}
	if contentIdx > paramsIdx {
		t.Fatalf("paramsLambda declared before its contentBuilder dependency:\n%s", out)
	}
	if !strings.Contains(out, "contentBuilder: contentBuilder") {
		t.Fatalf("paramsLambda does not reference the canonical builder:\n%s", out)
	}
}

// TestLocalArrowDeclaredAfterCaptureAliasInitializer checks that a local
// closure reading a capture alias is emitted only after the alias declaration
// and its top-level initializer, never before a placeholder declaration.
func TestLocalArrowDeclaredAfterCaptureAliasInitializer(t *testing.T) {
	callerBody := []Stmt{
		&Let{Name: "$capture_a2_e0s2", Decl: true},
		&Let{Name: "source", Decl: true, Value: intExpr(7)},
		&Assign{Target: varExpr("$capture_a2_e0s2"), Value: &Call{Callee: varExpr("makeCapture")}},
		callStmt("bump"),
		&Return{},
	}
	lambdaBody := []Stmt{
		&ExprStmt{Value: &Call{Callee: &Prop{Obj: varExpr("$capture_a2_e0s2"), Name: "run"}}},
		&Return{},
	}
	fx := newLocalArrowFixture(t, "run", 0, callerBody, []localLambdaSpec{
		{name: "#*@0*#bump", args: 3, body: lambdaBody},
	})
	prepareGroupRendering(fx.f, []*abc.Class{fx.c}, fx.cache)
	out := renderLambdaFixture(fx)
	declIdx := strings.Index(out, "let $capture_a2_e0s2")
	assignIdx := strings.Index(out, "$capture_a2_e0s2 = makeCapture()")
	arrowIdx := strings.Index(out, "let bump =")
	if declIdx < 0 || assignIdx < 0 || arrowIdx < 0 {
		t.Fatalf("expected declaration, initializer, and arrow in output:\n%s", out)
	}
	if !(declIdx < assignIdx && assignIdx < arrowIdx) {
		t.Fatalf("local arrow declared before capture alias initialization:\n%s", out)
	}
}

// TestTopLevelCaptureAliasUsesOriginalArgument checks that a single invariant
// receiver alias in a top-level function renders the source argument binding
// instead of a synthetic $capture name.
func TestTopLevelCaptureAliasUsesOriginalArgument(t *testing.T) {
	callerBody := []Stmt{
		&Let{Name: "$capture_a2_e0s2", Decl: true},
		&Assign{Target: varExpr("$capture_a2_e0s2"), Value: varExpr("a2")},
		&ExprStmt{Value: &Call{Callee: &Prop{Obj: varExpr("$capture_a2_e0s2"), Name: "ping"}}},
		&Return{},
	}
	fx := newLocalArrowFixture(t, "#*#run", 5, callerBody, nil)
	prepareGroupRendering(fx.f, []*abc.Class{fx.c}, fx.cache)
	out := renderLambdaFixture(fx)
	if strings.Contains(out, "$capture_a2_e0s2") {
		t.Fatalf("invariant capture alias was not resolved to its source argument:\n%s", out)
	}
	if !strings.Contains(out, "a2.ping()") {
		t.Fatalf("source argument binding missing:\n%s", out)
	}
}
