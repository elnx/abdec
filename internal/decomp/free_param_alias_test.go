package decomp

import (
	"strings"
	"testing"

	"github.com/elnx/abdec/internal/abc"
)

// TestInlinedLambdaChildBindsShadowedOuterParam reproduces a lambda parent that
// is inlined into its caller while its own parameter shares the raw register
// name of an outer parameter captured by a named child arrow. The child must
// reference an alias initialized from the outer parameter instead of binding to
// the inlined parent parameter.
func TestInlinedLambdaChildBindsShadowedOuterParam(t *testing.T) {
	outerCode := lexConcat(
		lexNewEnv(1),
		lexLda(9), // a4 with NumVRegs=5, NumArgs=5
		lexStLexVar(0, 0),
		lexDefineFunc(4), // entry 2+2 -> method 2 (parent lambda)
		lexRet(),
	)
	parentCode := lexConcat(
		lexDefineFunc(5), // entry 2+3 -> method 3 (named child arrow)
		lexRet(),
	)
	childCode := lexConcat(lexLdLexVar(0, 0), lexRet())
	f, c := lexSlotFixtureFile(t,
		lexSlotFixtureMethod{name: "#*#dummy", code: lexRet(), numVRegs: 1},
		lexSlotFixtureMethod{name: "#*#outer", code: outerCode, numVRegs: 5, numArgs: 5},
		lexSlotFixtureMethod{name: "#*@1*#", code: parentCode, numVRegs: 5, numArgs: 5},
		lexSlotFixtureMethod{name: "#*@1**#builder", code: childCode, numVRegs: 2, numArgs: 3},
	)
	names := classMethodNamesCached(f, c)
	parentName, _ := names.lookup(c.Methods[2])
	childName, _ := names.lookup(c.Methods[3])
	outer := c.Methods[1]
	parent := c.Methods[2]
	child := c.Methods[3]
	cache := newMethodCache()
	cache.m[outer] = &methodEntry{res: &Result{Stmts: []Stmt{
		&ExprStmt{Value: &Call{Callee: varExpr("register"), Args: []Expr{varExpr(parentName)}}},
		&Return{},
	}}}
	cache.m[parent] = &methodEntry{res: &Result{Stmts: []Stmt{
		&ExprStmt{Value: &Call{Callee: varExpr(childName)}},
		&Return{},
	}}}
	cache.m[child] = &methodEntry{res: &Result{Stmts: []Stmt{
		&Return{Value: varExpr("a4")},
	}}}
	fx := lambdaFixture{f: f, c: c, cache: cache}
	prepareGroupRendering(f, []*abc.Class{c}, cache)
	if !cache.inlined[parent] {
		t.Fatalf("parent lambda was not inlined:\n%s", renderLambdaFixture(fx))
	}
	if !cache.inlined[child] {
		t.Fatalf("named child arrow was not reconstructed:\n%s", renderLambdaFixture(fx))
	}
	out := renderLambdaFixture(fx)
	if !strings.Contains(out, "outer_capture_a4") || !strings.Contains(out, "= () => outer_capture_a4") {
		t.Fatalf("child arrow did not bind the shadowed outer parameter:\n%s", out)
	}
	if !strings.Contains(out, "let outer_capture_a4 = arg1;") {
		t.Fatalf("outer alias initialization missing:\n%s", out)
	}
}

// TestForEachItemCallbackBindsOuterItem reproduces an ArkUI ForEach item builder
// whose generated callback methods read the item binding declared by the
// enclosing item generator. Reconstructing the callback as a local arrow must
// keep the item binding in scope.
func TestForEachItemCallbackBindsOuterItem(t *testing.T) {
	callerBody := []Stmt{
		&Let{Name: "item", Decl: true, Value: varExpr("a3")},
		callStmt("helper"),
		&Return{},
	}
	childBody := []Stmt{
		methodCallStmt("console", "log", varExpr("item")),
		&Return{},
	}
	fx := newLocalArrowFixture(t, "run", 4, callerBody, []localLambdaSpec{
		{name: "#*@0*#helper", args: 3, body: childBody},
	})
	prepareGroupRendering(fx.f, []*abc.Class{fx.c}, fx.cache)
	if !fx.cache.inlined[fx.c.Methods[1]] {
		t.Fatalf("ForEach item callback was not reconstructed:\n%s", renderLambdaFixture(fx))
	}
	out := renderLambdaFixture(fx)
	if !strings.Contains(out, "let helper = () => {") ||
		!strings.Contains(out, "console.log(item);") {
		t.Fatalf("ForEach item arrow lost its outer item binding:\n%s", out)
	}
	if strings.Contains(out, "helper(...") {
		t.Fatalf("lifted item callback definition was not suppressed:\n%s", out)
	}
}
