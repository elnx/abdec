package decomp

import (
	"strings"
	"testing"

	"github.com/elnx/abdec/internal/abc"
)

type lambdaFixture struct {
	f     *abc.File
	c     *abc.Class
	cache *methodCache
}

func newLambdaFixture(t *testing.T, callerName, lambdaName string, callerArgs, lambdaArgs int,
	callerBody, lambdaBody []Stmt, lambdaDebug *abc.DebugInfo) lambdaFixture {
	t.Helper()
	caller := &abc.Method{ID: 0x101, Name: callerName, Code: &abc.Code{NumArgs: uint32(callerArgs)}}
	lambda := &abc.Method{ID: 0x102, Name: lambdaName, Code: &abc.Code{NumArgs: uint32(lambdaArgs)}, DebugInfo: lambdaDebug}
	c := &abc.Class{
		ID:         0x100,
		Descriptor: "Lentry/src/main/ets/pages/LambdaTest;",
		Name:       "Runner",
		Methods:    []*abc.Method{caller, lambda},
	}
	caller.ClassID = c.ID
	lambda.ClassID = c.ID
	f := &abc.File{Frozen: true, Classes: []*abc.Class{c}, ClassByID: map[uint32]*abc.Class{c.ID: c}}
	cache := newMethodCache()
	cache.m[caller] = &methodEntry{res: &Result{Stmts: callerBody}}
	cache.m[lambda] = &methodEntry{res: &Result{Stmts: lambdaBody}}
	return lambdaFixture{f: f, c: c, cache: cache}
}

func renderLambdaFixture(fx lambdaFixture) string {
	var b strings.Builder
	renderClass(&b, fx.f, fx.c, map[string]int{}, fx.cache, &groupBuild{})
	return b.String()
}

func argDebug(name string) *abc.DebugInfo {
	return &abc.DebugInfo{Locals: []abc.LocalVariable{{Name: name, Register: 3, Type: "any"}}}
}

func callStmt(callee string, args ...Expr) Stmt {
	return &ExprStmt{Value: &Call{Callee: varExpr(callee), Args: args}}
}

func methodCallStmt(recv, name string, args ...Expr) Stmt {
	return &ExprStmt{Value: &Call{Callee: &Prop{Obj: varExpr(recv), Name: name}, Args: args}}
}

func TestLambdaInlineSimpleThenCallback(t *testing.T) {
	fx := newLambdaFixture(t, "run", "$lambda", 0, 4,
		[]Stmt{
			&ExprStmt{Value: &Call{Callee: &Prop{Obj: varExpr("promise"), Name: "then"}, Args: []Expr{varExpr("$lambda")}}},
			&Return{},
		},
		[]Stmt{&Return{Value: &Bin{Op: "+", L: varExpr("a3"), R: intExpr(1)}}},
		argDebug("x"),
	)
	prepareGroupRendering(fx.f, []*abc.Class{fx.c}, fx.cache)
	if !fx.cache.inlined[fx.c.Methods[1]] {
		t.Fatal("simple callback was not marked inlined")
	}
	out := renderLambdaFixture(fx)
	if !strings.Contains(out, "promise.then((x) => x + 1);") {
		t.Fatalf("arrow callback not reconstructed inline:\n%s", out)
	}
	if strings.Contains(out, "$lambda(") {
		t.Fatalf("inlined lambda definition was not suppressed:\n%s", out)
	}
}

func TestLambdaInlineClassReceiverCapture(t *testing.T) {
	fx := newLambdaFixture(t, "register", "$lambda", 3, 3,
		[]Stmt{
			methodCallStmt("this", "register", varExpr("$lambda")),
			&Return{},
		},
		[]Stmt{
			&Let{Name: "$capture_a2", Decl: true},
			&Assign{Target: &Prop{Obj: varExpr("$capture_a2"), Name: "ready"}, Value: boolExpr(true)},
			&Return{},
		},
		argDebug("unused"),
	)
	prepareGroupRendering(fx.f, []*abc.Class{fx.c}, fx.cache)
	out := renderLambdaFixture(fx)
	if !strings.Contains(out, "this.register(() => {") || !strings.Contains(out, "this.ready = true;") {
		t.Fatalf("receiver capture was not mapped to this:\n%s", out)
	}
	if strings.Contains(out, "$capture_a2") || strings.Contains(out, "$lambda(") {
		t.Fatalf("capture placeholder or standalone lambda leaked:\n%s", out)
	}
}

func TestLambdaInlineAsyncCallback(t *testing.T) {
	fx := newLambdaFixture(t, "run", "$lambda", 0, 4,
		[]Stmt{callStmt("runTask", varExpr("$lambda")), &Return{}},
		[]Stmt{
			&Let{Name: "$await0", Decl: true, Value: &Await{X: &Call{
				Callee: &Prop{Obj: varExpr("Promise"), Name: "resolve"},
				Args:   []Expr{varExpr("a3")},
			}}},
			&Return{Value: varExpr("$await0")},
		},
		argDebug("x"),
	)
	prepareGroupRendering(fx.f, []*abc.Class{fx.c}, fx.cache)
	out := renderLambdaFixture(fx)
	if !strings.Contains(out, "async (x) => {") || !strings.Contains(out, "await Promise.resolve(x)") {
		t.Fatalf("async arrow callback not reconstructed:\n%s", out)
	}
	if strings.Contains(out, "$lambda(") {
		t.Fatalf("inlined async lambda definition was not suppressed:\n%s", out)
	}
}

func TestLambdaInlineCapturedOuterLocal(t *testing.T) {
	fx := newLambdaFixture(t, "run", "$lambda", 0, 3,
		[]Stmt{
			&Let{Name: "count", Type: "number", Decl: true, Value: intExpr(0)},
			callStmt("register", varExpr("$lambda")),
			&Return{},
		},
		[]Stmt{
			&Assign{Target: varExpr("count"), Value: &Bin{Op: "+", L: varExpr("count"), R: intExpr(1)}},
			&Return{},
		},
		nil,
	)
	prepareGroupRendering(fx.f, []*abc.Class{fx.c}, fx.cache)
	out := renderLambdaFixture(fx)
	if !strings.Contains(out, "register(() => {") || !strings.Contains(out, "count = count + 1;") {
		t.Fatalf("outer local capture was not mapped:\n%s", out)
	}
	if strings.Contains(out, "$lambda(") {
		t.Fatalf("inlined lambda definition was not suppressed:\n%s", out)
	}
}

func TestLambdaInlineFailsClosed(t *testing.T) {
	cases := []struct {
		name       string
		lambdaName string
		caller     []Stmt
		lambda     []Stmt
		wantRef    string
		wantDef    string
	}{
		{
			name:       "unresolved capture",
			lambdaName: "$lambda",
			caller:     []Stmt{callStmt("register", varExpr("$lambda")), &Return{}},
			lambda:     []Stmt{&Assign{Target: varExpr("missing"), Value: intExpr(1)}, &Return{}},
			wantRef:    "register($lambda)",
			wantDef:    "$lambda(",
		},
		{
			name:       "multi use",
			lambdaName: "$lambda",
			caller:     []Stmt{callStmt("a", varExpr("$lambda")), callStmt("b", varExpr("$lambda")), &Return{}},
			lambda:     []Stmt{&Return{}},
			wantRef:    "a($lambda)",
			wantDef:    "$lambda(",
		},
		{
			name:       "recursive",
			lambdaName: "$lambda",
			caller:     []Stmt{callStmt("register", varExpr("$lambda")), &Return{}},
			lambda:     []Stmt{callStmt("$lambda"), &Return{}},
			wantRef:    "register($lambda)",
			wantDef:    "$lambda(",
		},
		{
			name:       "named lambda",
			lambdaName: "#~@0>@1*#listener",
			caller:     []Stmt{callStmt("register", varExpr("listener")), &Return{}},
			lambda:     []Stmt{&Return{}},
			wantRef:    "register(listener)",
			wantDef:    "listener(",
		},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			fx := newLambdaFixture(t, "run", tc.lambdaName, 0, 3, tc.caller, tc.lambda, nil)
			prepareGroupRendering(fx.f, []*abc.Class{fx.c}, fx.cache)
			if len(fx.cache.inlined) != 0 {
				t.Fatalf("unsafe lambda was inlined: %v", fx.cache.inlined)
			}
			out := renderLambdaFixture(fx)
			if !strings.Contains(out, tc.wantRef) {
				t.Fatalf("call site changed unexpectedly:\n%s", out)
			}
			if !strings.Contains(out, tc.wantDef) {
				t.Fatalf("standalone lambda definition missing:\n%s", out)
			}
		})
	}
}

func TestArrowRenderingAndPrecedence(t *testing.T) {
	cases := []struct {
		name string
		e    Expr
		want string
	}{
		{
			name: "block body",
			e:    &Arrow{Body: []Stmt{callStmt("f")}},
			want: "() => {\n  f();\n}",
		},
		{
			name: "single param expression",
			e:    &Arrow{Params: []string{"x"}, Result: &Bin{Op: "+", L: varExpr("x"), R: intExpr(1)}},
			want: "(x) => x + 1",
		},
		{
			name: "async multiple params",
			e: &Arrow{Async: true, Params: []string{"a", "b"}, Result: &Call{
				Callee: varExpr("f"), Args: []Expr{varExpr("a"), varExpr("b")},
			}},
			want: "async (a, b) => f(a, b)",
		},
		{
			name: "object expression body",
			e:    &Arrow{Result: &ObjectLit{Fields: []ObjectField{{Key: "a", Value: intExpr(1)}}}},
			want: "() => ({ a: 1 })",
		},
		{
			name: "callee precedence",
			e:    &Call{Callee: &Arrow{Params: []string{"x"}, Result: varExpr("x")}, Args: []Expr{intExpr(1)}},
			want: "((x) => x)(1)",
		},
		{
			name: "binary operand precedence",
			e:    &Bin{Op: "+", L: intExpr(1), R: &Arrow{Result: intExpr(2)}},
			want: "1 + (() => 2)",
		},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			if got := exprString(tc.e); got != tc.want {
				t.Fatalf("expr = %q, want %q", got, tc.want)
			}
		})
	}
}

func TestArrowWalkersTraverseBody(t *testing.T) {
	arrow := &Arrow{
		Params: []string{"p"},
		Body: []Stmt{
			&Assign{Target: varExpr("outer"), Value: &Call{Callee: varExpr("capture"), Args: []Expr{varExpr("p")}}},
			&ExprStmt{Value: &Raw{Text: "rawA + rawB"}},
		},
	}
	stmts := []Stmt{&ExprStmt{Value: arrow}}
	refs := referencedNames(stmts)
	for _, want := range []string{"outer", "capture", "p"} {
		if !refs[want] {
			t.Fatalf("referencedNames missing %q: %v", want, refs)
		}
	}
	raw := rawIdentRefs(stmts)
	for _, want := range []string{"rawA", "rawB"} {
		if !raw[want] {
			t.Fatalf("rawIdentRefs missing %q: %v", want, raw)
		}
	}
	if got := optExprUses(arrow, "outer"); got != 1 {
		t.Fatalf("optExprUses=%d, want 1", got)
	}
	if got := countUsesInExpr(arrow, "capture"); got != 1 {
		t.Fatalf("countUsesInExpr=%d, want 1", got)
	}
	var walked []string
	tempWalkVars(arrow, func(name string) { walked = append(walked, name) })
	if !strings.Contains(strings.Join(walked, ","), "outer") {
		t.Fatalf("tempWalkVars did not enter arrow: %v", walked)
	}
	renamed := renameStmts(stmts, map[string]string{"outer": "renamedOuter"})
	text := StmtsToString(renamed)
	if !strings.Contains(text, "renamedOuter = capture(p)") {
		t.Fatalf("renameStmts did not rewrite arrow body:\n%s", text)
	}
	if !conditionalUse(arrow, "outer") {
		t.Fatal("conditionalUse must reject moving a value into an arrow body")
	}
	if got := substExpr(arrow, "outer", varExpr("replaced")); !strings.Contains(exprString(got), "replaced =") {
		t.Fatalf("substExpr did not rewrite arrow body: %s", exprString(got))
	}
}
