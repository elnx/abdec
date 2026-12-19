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

func TestStandaloneClassReceiverCaptureMapsToThis(t *testing.T) {
	// The lambda is referenced twice, so inlining must fail closed; the
	// standalone method still renders its captured receiver as this.
	fx := newLambdaFixture(t, "#~@0>#aboutToAppear", "#~@0>@1*#", 3, 3,
		[]Stmt{
			methodCallStmt("this", "register", varExpr("$lambda")),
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
	fx.cache.m[fx.c.Methods[1]].res.Decls = []string{"$capture_a2"}
	prepareGroupRendering(fx.f, []*abc.Class{fx.c}, fx.cache)
	out := renderLambdaFixture(fx)
	if len(fx.cache.inlined) != 0 {
		t.Fatalf("multi-use lambda was inlined: %v", fx.cache.inlined)
	}
	if !strings.Contains(out, "this.ready = true;") {
		t.Fatalf("standalone receiver capture was not mapped to this:\n%s", out)
	}
	if strings.Contains(out, "$capture_a2") || strings.Contains(out, "let $capture_a2") {
		t.Fatalf("receiver capture or declaration leaked:\n%s", out)
	}
	if strings.Count(out, "this.register($lambda)") != 2 || !strings.Contains(out, "$lambda(") {
		t.Fatalf("fail-closed lambda definition/calls changed:\n%s", out)
	}
}

func TestHiddenReceiverLexCaptureMapsToThis(t *testing.T) {
	fx := newLambdaFixture(t, "#~@0>#onWindowStageCreate", "#~@0>#handle", 4, 3,
		[]Stmt{
			&Let{Name: "$lex0_0", Decl: true},
			&Assign{Target: varExpr("$lex0_0"), Value: varExpr("a2")},
			&ExprStmt{Value: &Call{
				Callee: &Prop{Obj: varExpr("$lex0_0"), Name: "loadContent"},
				Args:   []Expr{stringExpr("pages/Index"), varExpr("handle")},
			}},
			&Return{},
		},
		[]Stmt{&Return{}},
		nil,
	)
	prepareGroupRendering(fx.f, []*abc.Class{fx.c}, fx.cache)
	out := renderLambdaFixture(fx)
	if !strings.Contains(out, `this.loadContent("pages/Index", handle);`) {
		t.Fatalf("hidden receiver lex cell was not rendered as this:\n%s", out)
	}
	if strings.Contains(out, "$lex0_0") || strings.Contains(out, "let a2 = args[2]") || strings.Contains(out, "= a2;") {
		t.Fatalf("receiver lex cell or a2 binding leaked:\n%s", out)
	}
}

func TestTopLevelFunctionCaptureFailsClosed(t *testing.T) {
	fx := newLambdaFixture(t, "#*#run", "#*@0>@1*#", 4, 3,
		[]Stmt{
			&ExprStmt{Value: &Call{Callee: varExpr("$lambda")}},
			&ExprStmt{Value: &Call{Callee: varExpr("$lambda")}},
			&Let{Name: "$lex0_0", Decl: true},
			&Assign{Target: varExpr("$lex0_0"), Value: varExpr("a2")},
			&ExprStmt{Value: &Call{Callee: &Prop{Obj: varExpr("$lex0_0"), Name: "log"}, Args: []Expr{stringExpr("x")}}},
			&Return{},
		},
		[]Stmt{
			&Let{Name: "$capture_a2", Decl: true},
			&Assign{Target: &Prop{Obj: varExpr("$capture_a2"), Name: "ready"}, Value: boolExpr(true)},
			&Return{},
		},
		nil,
	)
	fx.cache.m[fx.c.Methods[1]].res.Decls = []string{"$capture_a2"}
	prepareGroupRendering(fx.f, []*abc.Class{fx.c}, fx.cache)
	out := renderLambdaFixture(fx)
	if strings.Contains(out, "this.ready") || strings.Contains(out, "this.log") {
		t.Fatalf("top-level function capture was mapped to this:\n%s", out)
	}
	if !strings.Contains(out, "$capture_a2.ready = true;") {
		t.Fatalf("top-level capture did not fail closed:\n%s", out)
	}
	if !strings.Contains(out, "$lex0_0") {
		t.Fatalf("top-level receiver lex cell was rewritten:\n%s", out)
	}
}

func TestLambdaInlineOuterArgCapture(t *testing.T) {
	fx := newLambdaFixture(t, "#~@0>#run", "#~@0>@1*#", 4, 3,
		[]Stmt{
			&Return{Value: &Call{Callee: varExpr("register"), Args: []Expr{varExpr("$lambda")}}},
		},
		[]Stmt{
			&Return{Value: &Bin{Op: "+", L: varExpr("$capture_a3"), R: intExpr(1)}},
		},
		nil,
	)
	prepareGroupRendering(fx.f, []*abc.Class{fx.c}, fx.cache)
	if !fx.cache.inlined[fx.c.Methods[1]] {
		t.Fatal("outer argument capture callback was not inlined")
	}
	out := renderLambdaFixture(fx)
	if !strings.Contains(out, "register(") || !strings.Contains(out, "arg0 + 1") {
		t.Fatalf("outer argument capture was not mapped:\n%s", out)
	}
	if strings.Contains(out, "$capture_a3") || strings.Contains(out, "$lambda(") {
		t.Fatalf("capture alias or lambda definition leaked:\n%s", out)
	}
}

func TestStandaloneCaptureValueCellUsesGraphBinding(t *testing.T) {
	fx := newLambdaFixture(t, "#~@0>#aboutToAppear", "#~@0>@1*#", 3, 3,
		[]Stmt{
			&ExprStmt{Value: &Call{Callee: varExpr("$lambda")}},
			&Return{},
		},
		[]Stmt{
			&Let{Name: "$capture_value_l0s0", Decl: true},
			&Assign{Target: &Prop{Obj: varExpr("$capture_value_l0s0"), Name: "ready"}, Value: boolExpr(true)},
			&Return{},
		},
		nil,
	)
	graph := &closureGraph{captures: map[uint32]*lexCaptureChain{
		fx.c.Methods[1].ID: {
			levels: []map[int]string{{0: "capturedLocal"}},
			flags:  []map[int]lexNameFlag{nil},
			seen:   []map[int]bool{{0: true}},
		},
	}}
	entry := &classGraphEntry{}
	entry.once.Do(func() { entry.graph = graph })
	classGraphCache.Store(fx.c, entry)
	defer classGraphCache.Delete(fx.c)

	prepareGroupRendering(fx.f, []*abc.Class{fx.c}, fx.cache)
	out := renderLambdaFixture(fx)
	if !strings.Contains(out, "capturedLocal.ready = true;") {
		t.Fatalf("capture_value cell did not use the proven graph binding:\n%s", out)
	}
	if strings.Contains(out, "$capture_value") {
		t.Fatalf("capture_value placeholder leaked:\n%s", out)
	}
}

func TestArkUIHandlersInlineWithReceiverCaptures(t *testing.T) {
	viewPU := &abc.Class{ID: 0x100, Name: "ViewPU"}
	initial := &abc.Method{ID: 0x21, Name: "initialRender", Code: &abc.Code{NumArgs: 3}}
	col := &abc.Method{ID: 0x22, Name: "$lambda_3", Code: &abc.Code{NumArgs: 3}}
	button := &abc.Method{ID: 0x23, Name: "$lambda_4", Code: &abc.Code{NumArgs: 3}}
	status := &abc.Method{ID: 0x24, Name: "$lambda_5", Code: &abc.Code{NumArgs: 4}, DebugInfo: argDebug("s")}
	logFn := &abc.Method{ID: 0x25, Name: "$lambda_6", Code: &abc.Code{NumArgs: 4}, DebugInfo: argDebug("line")}
	click := &abc.Method{ID: 0x26, Name: "$lambda_7", Code: &abc.Code{NumArgs: 3}}
	about := &abc.Method{ID: 0x27, Name: "aboutToAppear", Code: &abc.Code{NumArgs: 3}}
	c := &abc.Class{
		ID:         0x200,
		Descriptor: "Lentry/src/main/ets/pages/Index;",
		Name:       "Index",
		SuperID:    viewPU.ID,
		Methods:    []*abc.Method{initial, col, button, status, logFn, click, about},
	}
	f := &abc.File{
		Frozen:    true,
		Classes:   []*abc.Class{viewPU, c},
		ClassByID: map[uint32]*abc.Class{viewPU.ID: viewPU, c.ID: c},
	}
	cache := newMethodCache()
	for _, m := range c.Methods {
		m.ClassID = c.ID
	}
	entries := map[*abc.Method][]Stmt{
		initial: {
			arkuiCmpObserve("$lambda_3", "Column"),
			arkuiCmpObserve("$lambda_4", "Button"),
			arkuiCmpPop("Button"),
			arkuiCmpPop("Column"),
			&Return{},
		},
		col: {
			arkUIStep("Column", "create"),
			&Return{},
		},
		button: {
			arkUIStep("Button", "createWithLabel", stringExpr("go")),
			arkUIStep("Button", "onClick", varExpr("$lambda_7")),
			&Return{},
		},
		status: {
			&Let{Name: "$capture_a2", Decl: true},
			&Assign{Target: &Prop{Obj: varExpr("$capture_a2"), Name: "status"}, Value: varExpr("a3")},
			&Return{},
		},
		logFn: {
			&Let{Name: "$capture_a2", Decl: true},
			&Assign{Target: &Prop{Obj: varExpr("$capture_a2"), Name: "logText"},
				Value: &Bin{Op: "+", L: &Bin{Op: "+", L: &Prop{Obj: varExpr("$capture_a2"), Name: "logText"}, R: varExpr("a3")}, R: stringExpr("\n")}},
			&Return{},
		},
		click: {
			&Let{Name: "$capture_a2", Decl: true},
			&ExprStmt{Value: &Call{Callee: &Prop{
				Obj:  &Prop{Obj: varExpr("$capture_a2"), Name: "probe"},
				Name: "retry",
			}}},
			&Return{},
		},
		about: {
			methodCallStmt("this", "bindStatus", varExpr("$lambda_5")),
			methodCallStmt("this", "bindLog", varExpr("$lambda_6")),
			&Return{},
		},
	}
	for _, m := range c.Methods {
		cache.m[m] = &methodEntry{res: &Result{Stmts: entries[m]}}
	}
	prepareGroupRendering(f, []*abc.Class{c}, cache)
	var b strings.Builder
	renderClass(&b, f, c, map[string]int{}, cache, &groupBuild{})
	out := b.String()
	for _, want := range []string{
		"this.bindStatus((s) => {",
		"this.status = s;",
		"this.bindLog((line) => {",
		"this.logText = this.logText + line + \"\\n\";",
		"this.probe.retry();",
	} {
		if !strings.Contains(out, want) {
			t.Fatalf("missing inlined ArkUI handler fragment %q:\n%s", want, out)
		}
	}
	for _, bad := range []string{"$capture_a2", "$lambda_5(", "$lambda_6(", "$lambda_7("} {
		if strings.Contains(out, bad) {
			t.Fatalf("capture or standalone handler %q leaked:\n%s", bad, out)
		}
	}
}

func TestStandaloneCaptureInitFromOuterArg(t *testing.T) {
	fx := newLambdaFixture(t, "#~@0>#aboutToAppear", "#~@0>@1*#", 3, 4,
		[]Stmt{
			&ExprStmt{Value: &Call{Callee: varExpr("bind")}},
			&Return{},
		},
		[]Stmt{
			&Let{Name: "$capture_a3_e0s1", Decl: true},
			&Assign{Target: varExpr("$capture_a3_e0s1"), Value: varExpr("a3")},
			&ExprStmt{Value: &Call{Callee: &Prop{Obj: varExpr("$capture_a3_e0s1"), Name: "on"}, Args: []Expr{stringExpr("message")}}},
			&Return{},
		},
		nil,
	)
	prepareGroupRendering(fx.f, []*abc.Class{fx.c}, fx.cache)
	out := renderLambdaFixture(fx)
	if !strings.Contains(out, `arg0.on("message");`) || !strings.Contains(out, "$lambda(arg0: any): any {") {
		t.Fatalf("capture init from outer arg was not mapped to its binding:\n%s", out)
	}
	if strings.Contains(out, "$capture_a3_e0s1") {
		t.Fatalf("capture init alias leaked:\n%s", out)
	}
}

func multiArgDebug(names ...string) *abc.DebugInfo {
	d := &abc.DebugInfo{}
	for i, name := range names {
		d.Locals = append(d.Locals, abc.LocalVariable{Name: name, Register: int32(3 + i), Type: "any"})
	}
	return d
}

func withClassClosureGraph(fx lambdaFixture, graph *closureGraph, fn func()) {
	entry := &classGraphEntry{}
	entry.once.Do(func() { entry.graph = graph })
	classGraphCache.Store(fx.c, entry)
	defer classGraphCache.Delete(fx.c)
	for _, e := range fx.cache.m {
		if e != nil && e.closure == nil {
			e.closure = graph
		}
	}
	fn()
}

func TestClassMethodArrowCallbackCapturesParams(t *testing.T) {
	caller := &abc.Method{
		ID: 0x101, Name: "#~@0>#createAdapter",
		Code: &abc.Code{NumArgs: 5},
		DebugInfo: &abc.DebugInfo{Locals: []abc.LocalVariable{
			{Name: "type", Register: 3, Type: "number"},
			{Name: "configJson", Register: 4, Type: "string"},
		}},
	}
	lambda := &abc.Method{ID: 0x102, Name: "$lambda", Code: &abc.Code{NumArgs: 4}, DebugInfo: argDebug("seq")}
	c := &abc.Class{
		ID:         0x100,
		Descriptor: "Lentry/src/main/ets/util/AamTest;",
		Name:       "AamClient",
		Methods:    []*abc.Method{caller, lambda},
	}
	caller.ClassID = c.ID
	lambda.ClassID = c.ID
	f := &abc.File{Frozen: true, Classes: []*abc.Class{c}, ClassByID: map[uint32]*abc.Class{c.ID: c}}
	cache := newMethodCache()
	cache.m[caller] = &methodEntry{res: &Result{Stmts: []Stmt{
		&Return{Value: &Call{
			Callee: &Prop{Obj: varExpr("a2"), Name: "call"},
			Args:   []Expr{intExpr(1), varExpr("$lambda")},
		}},
	}}}
	cache.m[lambda] = &methodEntry{res: &Result{Stmts: []Stmt{
		methodCallStmt("a3", "writeInt", varExpr("type")),
		methodCallStmt("a3", "writeCStr", varExpr("configJson")),
		&Return{},
	}}}
	fx := lambdaFixture{f: f, c: c, cache: cache}
	graph := &closureGraph{argNames: map[uint32]map[int]string{
		caller.ID: {3: "type", 4: "configJson"},
	}}
	withClassClosureGraph(fx, graph, func() {
		prepareGroupRendering(f, []*abc.Class{c}, cache)
	})
	if !cache.inlined[lambda] {
		t.Fatalf("class-method arrow callback was not inlined: %s", renderLambdaFixture(fx))
	}
	out := renderLambdaFixture(fx)
	for _, want := range []string{
		"createAdapter(type: number, configJson: string): any",
		"this.call(1, (seq) => {",
		"seq.writeInt(type);",
		"seq.writeCStr(configJson);",
	} {
		if !strings.Contains(out, want) {
			t.Fatalf("missing class callback fragment %q:\n%s", want, out)
		}
	}
	if strings.Contains(out, "$lambda(") || strings.Contains(out, "this.call(1, $lambda)") {
		t.Fatalf("class callback was not consumed:\n%s", out)
	}
}

func TestPromiseExecutorChainedOuterLocals(t *testing.T) {
	callerBody := []Stmt{
		&Let{Name: "data", Decl: true, Value: &Call{Callee: &Prop{Obj: varExpr("MessageSequence"), Name: "create"}}},
		&Let{Name: "reply", Decl: true, Value: &Call{Callee: &Prop{Obj: varExpr("MessageSequence"), Name: "create"}}},
		&Return{Value: &Call{
			Callee: &Prop{
				Obj:  &New{Callee: varExpr("Promise"), Args: []Expr{varExpr("$lambda")}},
				Name: "then",
			},
			Args: []Expr{varExpr("$lambda_4")},
		}},
	}
	executor := []Stmt{
		&ExprStmt{Value: &Call{
			Callee: &Prop{
				Obj: &Call{
					Callee: &Prop{
						Obj: &Call{
							Callee: &Prop{Obj: varExpr("remote"), Name: "sendMessageRequest"},
							Args:   []Expr{varExpr("data"), varExpr("reply")},
						},
						Name: "then",
					},
					Args: []Expr{varExpr("$lambda_2")},
				},
				Name: "catch",
			},
			Args: []Expr{varExpr("$lambda_3")},
		}},
		callStmt("a3", varExpr("data")),
		&Return{},
	}
	thenBody := []Stmt{
		&ExprStmt{Value: &Call{Callee: varExpr("resolve"), Args: []Expr{varExpr("data")}}},
		&Return{},
	}
	catchBody := []Stmt{
		&ExprStmt{Value: &Call{Callee: varExpr("resolve"), Args: []Expr{varExpr("reply")}}},
		&Return{},
	}
	outerThen := []Stmt{
		methodCallStmt("data", "reclaim"),
		methodCallStmt("reply", "reclaim"),
		&Return{Value: varExpr("a3")},
	}
	fx := newLocalArrowFixture(t, "callDownload", 4, callerBody, []localLambdaSpec{
		{name: "$lambda", args: 4, body: executor, debug: argDebug("resolve")},
		{name: "$lambda_2", args: 4, body: thenBody, debug: argDebug("result")},
		{name: "$lambda_3", args: 4, body: catchBody, debug: argDebug("e")},
		{name: "$lambda_4", args: 4, body: outerThen, debug: argDebug("o")},
	})
	caller := fx.c.Methods[0]
	caller.DebugInfo = &abc.DebugInfo{Locals: []abc.LocalVariable{{Name: "remote", Register: 3, Type: "any"}}}
	graph := &closureGraph{argNames: map[uint32]map[int]string{caller.ID: {3: "remote"}}}
	withClassClosureGraph(fx, graph, func() {
		prepareGroupRendering(fx.f, []*abc.Class{fx.c}, fx.cache)
	})
	for _, m := range fx.c.Methods[1:] {
		if !fx.cache.inlined[m] {
			t.Fatalf("Promise/chained lambda %q was not inlined:\n%s", m.Name, renderLambdaFixture(fx))
		}
	}
	out := renderLambdaFixture(fx)
	for _, want := range []string{
		"let data = MessageSequence.create();",
		"let reply = MessageSequence.create();",
		"remote.sendMessageRequest(data, reply).then((result) => {",
		"resolve(data);",
		"}).catch((e) => {",
		"resolve(reply);",
		"data.reclaim();",
		"reply.reclaim();",
	} {
		if !strings.Contains(out, want) {
			t.Fatalf("missing Promise/chained fragment %q:\n%s", want, out)
		}
	}
	if strings.Contains(out, "$lambda") {
		t.Fatalf("lifted Promise lambda definition leaked:\n%s", out)
	}
}

func TestTimerClosureCapturesOuterLocals(t *testing.T) {
	callerBody := []Stmt{
		&Let{Name: "done", Decl: true, Value: boolExpr(false)},
		&Return{Value: &New{Callee: varExpr("Promise"), Args: []Expr{varExpr("$lambda")}}},
	}
	executor := []Stmt{
		callStmt("a3", varExpr("ms")),
		callStmt("setTimeout", varExpr("$lambda_2"), varExpr("ms")),
		&Return{},
	}
	timer := []Stmt{
		&If{
			Cond: &Un{Op: "!", X: varExpr("done")},
			Then: []Stmt{
				&Assign{Target: varExpr("done"), Value: boolExpr(true)},
				&ExprStmt{Value: &Call{
					Callee: &Prop{Obj: varExpr("console"), Name: "log"},
					Args: []Expr{&Bin{
						Op: "+",
						L:  &Bin{Op: "+", L: varExpr("label"), R: stringExpr(": timeout ")},
						R:  varExpr("ms"),
					}},
				}},
				callStmt("resolve", nullExpr()),
			},
		},
		&Return{},
	}
	fx := newLocalArrowFixture(t, "raceTimeout", 6, callerBody, []localLambdaSpec{
		{name: "$lambda", args: 4, body: executor, debug: argDebug("resolve")},
		{name: "$lambda_2", args: 3, body: timer},
	})
	caller := fx.c.Methods[0]
	caller.DebugInfo = &abc.DebugInfo{Locals: []abc.LocalVariable{
		{Name: "p", Register: 3, Type: "any"},
		{Name: "ms", Register: 4, Type: "number"},
		{Name: "label", Register: 5, Type: "string"},
	}}
	exec := fx.c.Methods[1]
	graph := &closureGraph{
		argNames: map[uint32]map[int]string{
			caller.ID: {3: "p", 4: "ms", 5: "label"},
		},
		captures: map[uint32]*lexCaptureChain{
			exec.ID: {levels: []map[int]string{{0: "done", 1: "label", 2: "ms"}}},
		},
	}
	withClassClosureGraph(fx, graph, func() {
		prepareGroupRendering(fx.f, []*abc.Class{fx.c}, fx.cache)
	})
	for _, m := range fx.c.Methods[1:] {
		if !fx.cache.inlined[m] {
			t.Fatalf("timer closure lambda %q was not inlined:\n%s", m.Name, renderLambdaFixture(fx))
		}
	}
	out := renderLambdaFixture(fx)
	for _, want := range []string{
		"raceTimeout(p: any, ms: number, label: string): Promise",
		"let done = false;",
		"new Promise((resolve) => {",
		"setTimeout(() => {",
		"if (!done) {",
		"done = true;",
		`console.log(label + ": timeout " + ms);`,
		"resolve(null);",
		"}, ms);",
	} {
		if !strings.Contains(out, want) {
			t.Fatalf("missing timer closure fragment %q:\n%s", want, out)
		}
	}
	if strings.Contains(out, "$lambda") {
		t.Fatalf("lifted timer lambda definition leaked:\n%s", out)
	}
}

func TestClassCallbackFailsClosedOnUnresolvedCapture(t *testing.T) {
	caller := &abc.Method{ID: 0x101, Name: "#~@0>#createAdapter", Code: &abc.Code{NumArgs: 6}}
	lambda := &abc.Method{ID: 0x102, Name: "$lambda", Code: &abc.Code{NumArgs: 4}, DebugInfo: argDebug("seq")}
	c := &abc.Class{
		ID:         0x100,
		Descriptor: "Lentry/src/main/ets/util/AamTest;",
		Name:       "AamClient",
		Methods:    []*abc.Method{caller, lambda},
	}
	caller.ClassID = c.ID
	lambda.ClassID = c.ID
	f := &abc.File{Frozen: true, Classes: []*abc.Class{c}, ClassByID: map[uint32]*abc.Class{c.ID: c}}
	cache := newMethodCache()
	cache.m[caller] = &methodEntry{res: &Result{Stmts: []Stmt{
		&Return{Value: &Call{
			Callee: &Prop{Obj: varExpr("a2"), Name: "call"},
			Args:   []Expr{intExpr(1), varExpr("$lambda")},
		}},
	}}}
	cache.m[lambda] = &methodEntry{res: &Result{Stmts: []Stmt{
		methodCallStmt("a3", "writeInt", varExpr("missingCapture")),
		&Return{},
	}}}
	fx := lambdaFixture{f: f, c: c, cache: cache}
	graph := &closureGraph{argNames: map[uint32]map[int]string{caller.ID: {3: "type"}}}
	withClassClosureGraph(fx, graph, func() {
		prepareGroupRendering(f, []*abc.Class{c}, cache)
	})
	if len(cache.inlined) != 0 {
		t.Fatalf("unresolved capture callback was inlined: %v", cache.inlined)
	}
	out := renderLambdaFixture(fx)
	if !strings.Contains(out, "$lambda") || !strings.Contains(out, "missingCapture") {
		t.Fatalf("unresolved capture callback did not fail closed:\n%s", out)
	}
}

func TestEmitCapturedLocalSurvivesCleanup(t *testing.T) {
	d := &dctx{decls: map[string]bool{}, need: map[string]bool{}}
	if !d.emitCapturedLocal("data", &Call{Callee: varExpr("create")}) {
		t.Fatal("emitCapturedLocal rejected captured local")
	}
	d.emitCapturedLocal("data", varExpr("other"))
	stmts := cleanup(d.stmts)
	stmts = dropDeadLocalStores(stmts, d.decls)
	if !d.need["data"] {
		t.Fatalf("captured local declaration missing from need: %v", d.need)
	}
	got := StmtsToString(stmts)
	if !strings.Contains(got, "data = create();") || !strings.Contains(got, "data = other;") {
		t.Fatalf("captured local stores were dropped:\n%s", got)
	}
}

func TestLambdaInlineAlphaRenamesNestedArrowBindingCollision(t *testing.T) {
	fx := newLambdaFixture(t, "#~@0>#run", "$lambda", 4, 5,
		[]Stmt{
			&Let{Name: "promise", Type: "any", Decl: true},
			&Assign{Target: varExpr("promise"), Value: &Call{Callee: varExpr("send")}},
			&Return{Value: &New{Callee: varExpr("Promise"), Args: []Expr{varExpr("$lambda")}}},
		},
		[]Stmt{
			&ExprStmt{Value: &Call{
				Callee: &Prop{Obj: varExpr("promise"), Name: "then"},
				Args: []Expr{&Arrow{
					Params: []string{"arg0"},
					Body:   []Stmt{callStmt("a3", varExpr("arg0"))},
				}},
			}},
			&Return{},
		},
		nil,
	)
	fx.c.Methods[0].DebugInfo = &abc.DebugInfo{Locals: []abc.LocalVariable{{Name: "arg0", Register: 3, Type: "any"}}}
	prepareGroupRendering(fx.f, []*abc.Class{fx.c}, fx.cache)
	if !fx.cache.inlined[fx.c.Methods[1]] {
		t.Fatalf("lambda with shadowed nested binding was not inlined:\n%s", renderLambdaFixture(fx))
	}
	out := renderLambdaFixture(fx)
	for _, want := range []string{
		"run(arg0: any)",
		"new Promise((arg0_1, arg1) => {",
		"promise.then((arg0_2) => {",
		"arg0_1(arg0_2);",
	} {
		if !strings.Contains(out, want) {
			t.Fatalf("missing alpha-renamed inline fragment %q:\n%s", want, out)
		}
	}
	if strings.Contains(out, "$lambda(") || strings.Contains(out, "(arg0) =>") {
		t.Fatalf("standalone lambda or shadowed binding leaked:\n%s", out)
	}
}

func TestLambdaInlineAlphaRenamesHoistedLocalCollision(t *testing.T) {
	fx := newLambdaFixture(t, "#~@0>#run", "$lambda", 4, 5,
		[]Stmt{
			&Return{Value: &New{Callee: varExpr("Promise"), Args: []Expr{varExpr("$lambda")}}},
		},
		[]Stmt{
			&Assign{Target: varExpr("arg0"), Value: intExpr(1)},
			&Return{},
		},
		nil,
	)
	fx.c.Methods[0].DebugInfo = &abc.DebugInfo{Locals: []abc.LocalVariable{{Name: "arg0", Register: 3, Type: "any"}}}
	fx.cache.m[fx.c.Methods[1]].res.Decls = []string{"arg0"}
	fx.cache.m[fx.c.Methods[1]].res.DeclTypes = map[string]string{"arg0": "number"}
	prepareGroupRendering(fx.f, []*abc.Class{fx.c}, fx.cache)
	if !fx.cache.inlined[fx.c.Methods[1]] {
		t.Fatalf("lambda with colliding hoisted local was not inlined:\n%s", renderLambdaFixture(fx))
	}
	out := renderLambdaFixture(fx)
	if !strings.Contains(out, "let arg0_2: number;") || !strings.Contains(out, "arg0_2 = 1;") {
		t.Fatalf("hoisted local was not alpha-renamed with its type:\n%s", out)
	}
	if strings.Contains(out, "$lambda(") || strings.Contains(out, "let arg0: number;") {
		t.Fatalf("standalone lambda or colliding declaration leaked:\n%s", out)
	}
}

func TestLambdaInlineCollidingFreeAndBoundFailsClosed(t *testing.T) {
	fx := newLambdaFixture(t, "#~@0>#run", "$lambda", 4, 5,
		[]Stmt{
			&Return{Value: &New{Callee: varExpr("Promise"), Args: []Expr{varExpr("$lambda")}}},
		},
		[]Stmt{
			&ExprStmt{Value: &Call{Callee: varExpr("consume"), Args: []Expr{varExpr("arg0")}}},
			&ExprStmt{Value: &Arrow{
				Params: []string{"arg0"},
				Body:   []Stmt{callStmt("a3", varExpr("arg0"))},
			}},
			&Return{},
		},
		nil,
	)
	fx.c.Methods[0].DebugInfo = &abc.DebugInfo{Locals: []abc.LocalVariable{{Name: "arg0", Register: 3, Type: "any"}}}
	prepareGroupRendering(fx.f, []*abc.Class{fx.c}, fx.cache)
	if len(fx.cache.inlined) != 0 {
		t.Fatalf("ambiguous free/bound collision was inlined: %v", fx.cache.inlined)
	}
	out := renderLambdaFixture(fx)
	if !strings.Contains(out, "new Promise($lambda)") || !strings.Contains(out, "$lambda(arg0_1") {
		t.Fatalf("ambiguous collision did not fail closed:\n%s", out)
	}
}

func TestLambdaInlineAllowsAmbientGlobalReference(t *testing.T) {
	fx := newLambdaFixture(t, "#~@0>#run", "$lambda", 4, 4,
		[]Stmt{
			&Let{Name: "promise", Decl: true, Value: &Call{Callee: varExpr("send")}},
			&Return{Value: &New{Callee: varExpr("Promise"), Args: []Expr{varExpr("$lambda")}}},
		},
		[]Stmt{
			&ExprStmt{Value: &Call{Callee: &Prop{Obj: varExpr("console"), Name: "log"}, Args: []Expr{&Prop{Obj: varExpr("Color"), Name: "Red"}}}},
			&ExprStmt{Value: &Call{Callee: varExpr("a3"), Args: []Expr{varExpr("promise")}}},
			&Return{},
		},
		nil,
	)
	prepareGroupRendering(fx.f, []*abc.Class{fx.c}, fx.cache)
	if !fx.cache.inlined[fx.c.Methods[1]] {
		t.Fatalf("ambient-global lambda was not inlined:\n%s", renderLambdaFixture(fx))
	}
	out := renderLambdaFixture(fx)
	if !strings.Contains(out, "console.log(Color.Red);") || !strings.Contains(out, "arg0_2(promise);") {
		t.Fatalf("ambient global or captured local missing after inline:\n%s", out)
	}
	if strings.Contains(out, "$lambda(") {
		t.Fatalf("inlined lambda definition was not suppressed:\n%s", out)
	}
}

func TestLambdaInlineGroupMarkerAndRawArgCapture(t *testing.T) {
	fx := newLambdaFixture(t, "#~@0>#run", "#~@0=@0*#", 4, 3,
		[]Stmt{callStmt("register", varExpr("$lambda")), &Return{}},
		[]Stmt{&Return{Value: &Bin{Op: "+", L: varExpr("a3"), R: intExpr(1)}}},
		nil,
	)
	fx.c.Methods[0].DebugInfo = argDebug("value")
	prepareGroupRendering(fx.f, []*abc.Class{fx.c}, fx.cache)
	if !fx.cache.inlined[fx.c.Methods[1]] {
		t.Fatalf("group-marker lambda was not inlined:\n%s", renderLambdaFixture(fx))
	}
	out := renderLambdaFixture(fx)
	if !strings.Contains(out, "register(() => value + 1)") {
		t.Fatalf("raw caller argument capture was not passed through:\n%s", out)
	}
	if strings.Contains(out, "$lambda(") {
		t.Fatalf("inlined group-marker lambda definition leaked:\n%s", out)
	}
}

func TestLambdaInlineGotoStaysLocal(t *testing.T) {
	fx := newLambdaFixture(t, "#~@0>#run", "$lambda", 4, 3,
		[]Stmt{callStmt("register", varExpr("$lambda")), &Return{}},
		[]Stmt{
			&Goto{Name: "$L1"},
			&Label{Name: "$L1"},
			&Return{Value: intExpr(1)},
		},
		nil,
	)
	prepareGroupRendering(fx.f, []*abc.Class{fx.c}, fx.cache)
	if !fx.cache.inlined[fx.c.Methods[1]] {
		t.Fatalf("goto-containing lambda was not inlined:\n%s", renderLambdaFixture(fx))
	}
	out := renderLambdaFixture(fx)
	if !strings.Contains(out, "register(() => {") || !strings.Contains(out, "goto $L1;") {
		t.Fatalf("inlined goto body missing:\n%s", out)
	}
	if strings.Contains(out, "$lambda(") {
		t.Fatalf("inlined goto lambda definition leaked:\n%s", out)
	}
}

func TestLambdaInlineCaptureOwnCellAndRestArgs(t *testing.T) {
	fx := newLambdaFixture(t, "#~@0>#run", "$lambda", 5, 4,
		[]Stmt{
			&Let{Name: "$capture_a3_e0s1", Decl: true},
			&ExprStmt{Value: &Call{Callee: varExpr("consume"), Args: []Expr{varExpr("args")}}},
			&Return{Value: &New{Callee: varExpr("Promise"), Args: []Expr{varExpr("$lambda")}}},
		},
		[]Stmt{
			methodCallStmt("console", "log", varExpr("$capture_a3_l0s1"), varExpr("$capture_args_l0s1")),
			&Return{},
		},
		nil,
	)
	prepareGroupRendering(fx.f, []*abc.Class{fx.c}, fx.cache)
	if !fx.cache.inlined[fx.c.Methods[1]] {
		t.Fatalf("capture-cell lambda was not inlined:\n%s", renderLambdaFixture(fx))
	}
	out := renderLambdaFixture(fx)
	if !strings.Contains(out, "console.log($capture_a3_e0s1, args);") {
		t.Fatalf("parent capture cell or rest args were not shared:\n%s", out)
	}
	if strings.Contains(out, "$lambda(") {
		t.Fatalf("inlined capture lambda definition leaked:\n%s", out)
	}
}

func TestLambdaInlineSimpleRawAndProtocolTargets(t *testing.T) {
	fx := newLambdaFixture(t, "#~@0>#run", "$lambda", 0, 4,
		[]Stmt{callStmt("runTask", varExpr("$lambda")), &Return{}},
		[]Stmt{
			&ForOf{Decl: "v", Iterable: &Raw{Text: "a3"}},
			&ExprStmt{Value: &ProtocolExpr{Kind: ProtocolIterator, Target: varExpr("a3"), Variant: 1}},
			&Return{},
		},
		argDebug("x"),
	)
	prepareGroupRendering(fx.f, []*abc.Class{fx.c}, fx.cache)
	if !fx.cache.inlined[fx.c.Methods[1]] {
		t.Fatalf("for-of/protocol lambda was not inlined:\n%s", renderLambdaFixture(fx))
	}
	out := renderLambdaFixture(fx)
	for _, want := range []string{"for (const v of p0)", "getIterator(p0);"} {
		if !strings.Contains(out, want) {
			t.Fatalf("missing inline fragment %q:\n%s", want, out)
		}
	}
	if strings.Contains(out, "$lambda(") {
		t.Fatalf("inlined protocol lambda definition leaked:\n%s", out)
	}
}

func TestHashedAnonymousLambdaName(t *testing.T) {
	for _, name := range []string{"#14146176222598767573#", "#14695981039346656037_1#"} {
		if !anonymousLambdaMethod(&abc.Method{Name: name, Code: &abc.Code{}}) {
			t.Fatalf("hashed anonymous lambda %q was not recognized", name)
		}
	}
	for _, name := range []string{"#123#abc#", "#~@0=#Runner", "d4416"} {
		if anonymousLambdaMethod(&abc.Method{Name: name, Code: &abc.Code{}}) {
			t.Fatalf("named method %q was misclassified as anonymous lambda", name)
		}
	}
}
