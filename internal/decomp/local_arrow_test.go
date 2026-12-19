package decomp

import (
	"strings"
	"testing"

	"github.com/elnx/abdec/internal/abc"
)

type localLambdaSpec struct {
	name  string
	args  int
	body  []Stmt
	debug *abc.DebugInfo
}

func newLocalArrowFixture(t *testing.T, callerName string, callerArgs int, callerBody []Stmt, lambdas []localLambdaSpec) lambdaFixture {
	t.Helper()
	caller := &abc.Method{ID: 0x101, Name: callerName, Code: &abc.Code{NumArgs: uint32(callerArgs)}}
	c := &abc.Class{
		ID:         0x100,
		Descriptor: "Lentry/src/main/ets/pages/LocalArrowTest;",
		Name:       "Runner",
		Methods:    []*abc.Method{caller},
	}
	caller.ClassID = c.ID
	cache := newMethodCache()
	cache.m[caller] = &methodEntry{res: &Result{Stmts: callerBody}}
	for i, spec := range lambdas {
		lm := &abc.Method{
			ID:        0x200 + uint32(i),
			Name:      spec.name,
			ClassID:   c.ID,
			Code:      &abc.Code{NumArgs: uint32(spec.args)},
			DebugInfo: spec.debug,
		}
		c.Methods = append(c.Methods, lm)
		cache.m[lm] = &methodEntry{res: &Result{Stmts: spec.body}}
	}
	f := &abc.File{Frozen: true, Classes: []*abc.Class{c}, ClassByID: map[uint32]*abc.Class{c.ID: c}}
	return lambdaFixture{f: f, c: c, cache: cache}
}

func debugParams(names ...string) *abc.DebugInfo {
	d := &abc.DebugInfo{}
	for i, name := range names {
		d.Locals = append(d.Locals, abc.LocalVariable{Name: name, Register: int32(3 + i), Type: "any"})
	}
	return d
}

func TestLocalArrowCapturesParentLocals(t *testing.T) {
	needBody := []Stmt{
		&Return{Value: &Bin{
			Op: "<=",
			L:  &Bin{Op: "+", L: varExpr("p"), R: varExpr("a3")},
			R:  &Prop{Obj: varExpr("b"), Name: "length"},
		}},
	}
	i32Body := []Stmt{
		&Let{Name: "$t1", Decl: true, Value: &Call{Callee: varExpr("need"), Args: []Expr{intExpr(4)}}},
		&If{
			Cond: &Un{Op: "!", X: varExpr("$t1")},
			Then: []Stmt{
				&Assign{Target: varExpr("p"), Value: &Bin{Op: "+", L: &Prop{Obj: varExpr("b"), Name: "length"}, R: intExpr(1)}},
				&Return{Value: intExpr(0)},
			},
		},
		&Return{Value: intExpr(7)},
	}
	callerBody := []Stmt{
		&Let{Name: "b", Type: "Uint8Array", Decl: true, Value: &New{Callee: varExpr("Uint8Array")}},
		&Let{Name: "p", Decl: true, Value: intExpr(0)},
		callStmt("i32"),
		callStmt("i32"),
		callStmt("need", intExpr(4)),
		&Return{},
	}
	fx := newLocalArrowFixture(t, "run", 0, callerBody, []localLambdaSpec{
		{name: "#*@0*#need", args: 4, body: needBody, debug: argDebug("n")},
		{name: "#*@0*#i32", args: 3, body: i32Body},
	})
	prepareGroupRendering(fx.f, []*abc.Class{fx.c}, fx.cache)
	for _, m := range fx.c.Methods[1:] {
		if !fx.cache.inlined[m] {
			t.Fatalf("local arrow %q was not reconstructed", m.Name)
		}
	}
	out := renderLambdaFixture(fx)
	for _, want := range []string{
		"let need = (n: any)",
		"p + n <= b.length",
		"let i32 = ()",
		"need(4);",
		"p = b.length + 1;",
	} {
		if !strings.Contains(out, want) {
			t.Fatalf("missing local arrow fragment %q:\n%s", want, out)
		}
	}
	if strings.Contains(out, "need(...") || strings.Contains(out, "i32(...") {
		t.Fatalf("lifted arrow definition was not suppressed:\n%s", out)
	}
	if strings.Contains(out, "$capture") {
		t.Fatalf("capture placeholder leaked:\n%s", out)
	}
	if got := strings.Count(out, "let i32 ="); got != 1 {
		t.Fatalf("i32 declaration count = %d, want 1:\n%s", got, out)
	}
	if got := strings.Count(out, "i32();"); got != 2 {
		t.Fatalf("i32 call count = %d, want 2:\n%s", got, out)
	}
	if got := strings.Count(out, "p = b.length + 1"); got != 1 {
		t.Fatalf("arrow body duplicated %d times:\n%s", got, out)
	}
}

func TestLocalArrowMultipleReferences(t *testing.T) {
	callerBody := []Stmt{
		&Let{Name: "p", Decl: true, Value: intExpr(0)},
		callStmt("inc"),
		callStmt("inc"),
		callStmt("inc"),
		&Return{},
	}
	lambdaBody := []Stmt{
		&Assign{Target: varExpr("p"), Value: &Bin{Op: "+", L: varExpr("p"), R: intExpr(1)}},
		&Return{},
	}
	fx := newLocalArrowFixture(t, "run", 0, callerBody, []localLambdaSpec{
		{name: "#*@0*#inc", args: 3, body: lambdaBody},
	})
	prepareGroupRendering(fx.f, []*abc.Class{fx.c}, fx.cache)
	if !fx.cache.inlined[fx.c.Methods[1]] {
		t.Fatal("multi-reference local arrow was not reconstructed")
	}
	out := renderLambdaFixture(fx)
	if !strings.Contains(out, "let inc = () => {") {
		t.Fatalf("local arrow declaration missing:\n%s", out)
	}
	if got := strings.Count(out, "inc();"); got != 3 {
		t.Fatalf("inc call count = %d, want 3:\n%s", got, out)
	}
	if got := strings.Count(out, "p = p + 1"); got != 1 {
		t.Fatalf("arrow body duplicated %d times:\n%s", got, out)
	}
	if strings.Contains(out, "inc(...") {
		t.Fatalf("lifted definition was not suppressed:\n%s", out)
	}
}

func TestLocalArrowNestedLocalScope(t *testing.T) {
	callerBody := []Stmt{
		&If{
			Cond: boolExpr(true),
			Then: []Stmt{
				&Let{Name: "p", Decl: true, Value: intExpr(0)},
				callStmt("bump"),
				&Return{},
			},
		},
		&Return{},
	}
	lambdaBody := []Stmt{
		&Assign{Target: varExpr("p"), Value: &Bin{Op: "+", L: varExpr("p"), R: intExpr(1)}},
		&Return{},
	}
	fx := newLocalArrowFixture(t, "run", 0, callerBody, []localLambdaSpec{
		{name: "#*@0*#bump", args: 3, body: lambdaBody},
	})
	prepareGroupRendering(fx.f, []*abc.Class{fx.c}, fx.cache)
	if !fx.cache.inlined[fx.c.Methods[1]] {
		t.Fatal("nested local arrow was not reconstructed")
	}
	out := renderLambdaFixture(fx)
	pIdx := strings.Index(out, "let p = 0;")
	fIdx := strings.Index(out, "let bump = (")
	if pIdx < 0 || fIdx < 0 || fIdx < pIdx {
		t.Fatalf("nested arrow was not declared in the nested block after its capture:\n%s", out)
	}
	if strings.Contains(out, "bump(...") {
		t.Fatalf("lifted nested arrow definition was not suppressed:\n%s", out)
	}
}

func TestLocalArrowSelfReference(t *testing.T) {
	callerBody := []Stmt{
		&Let{Name: "p", Decl: true, Value: intExpr(2)},
		callStmt("countdown"),
		&Return{},
	}
	lambdaBody := []Stmt{
		&If{
			Cond: &Bin{Op: ">", L: varExpr("p"), R: intExpr(0)},
			Then: []Stmt{
				&Assign{Target: varExpr("p"), Value: &Bin{Op: "-", L: varExpr("p"), R: intExpr(1)}},
				callStmt("countdown"),
			},
		},
		&Return{},
	}
	fx := newLocalArrowFixture(t, "run", 0, callerBody, []localLambdaSpec{
		{name: "#*@0*#countdown", args: 3, body: lambdaBody},
	})
	prepareGroupRendering(fx.f, []*abc.Class{fx.c}, fx.cache)
	if !fx.cache.inlined[fx.c.Methods[1]] {
		t.Fatal("recursive local arrow was not reconstructed")
	}
	out := renderLambdaFixture(fx)
	if !strings.Contains(out, "let countdown = () => {") || !strings.Contains(out, "countdown();") {
		t.Fatalf("recursive local arrow body missing:\n%s", out)
	}
	if strings.Contains(out, "countdown(...") {
		t.Fatalf("recursive lifted definition was not suppressed:\n%s", out)
	}
}

func TestLocalArrowShadowingFailsClosed(t *testing.T) {
	t.Run("parent already binds arrow name", func(t *testing.T) {
		callerBody := []Stmt{
			&Let{Name: "p", Decl: true, Value: intExpr(0)},
			&Let{Name: "bump", Decl: true, Value: intExpr(1)},
			callStmt("bump"),
			&Return{},
		}
		lambdaBody := []Stmt{
			&Assign{Target: varExpr("p"), Value: &Bin{Op: "+", L: varExpr("p"), R: intExpr(1)}},
			&Return{},
		}
		fx := newLocalArrowFixture(t, "run", 0, callerBody, []localLambdaSpec{
			{name: "#*@0*#bump", args: 3, body: lambdaBody},
		})
		prepareGroupRendering(fx.f, []*abc.Class{fx.c}, fx.cache)
		if len(fx.cache.inlined) != 0 {
			t.Fatalf("colliding local arrow was reconstructed: %v", fx.cache.inlined)
		}
		out := renderLambdaFixture(fx)
		if !strings.Contains(out, "let bump = 1;") || !strings.Contains(out, "\n  bump(") {
			t.Fatalf("colliding arrow did not fail closed:\n%s", out)
		}
	})
	t.Run("lambda parameter shadows outer local", func(t *testing.T) {
		callerBody := []Stmt{
			&Let{Name: "p", Decl: true, Value: intExpr(0)},
			callStmt("shadow", intExpr(1)),
			&Return{},
		}
		lambdaBody := []Stmt{
			&Return{Value: &Bin{Op: "+", L: varExpr("a3"), R: intExpr(1)}},
		}
		fx := newLocalArrowFixture(t, "run", 0, callerBody, []localLambdaSpec{
			{name: "#*@0*#shadow", args: 4, body: lambdaBody, debug: argDebug("p")},
		})
		prepareGroupRendering(fx.f, []*abc.Class{fx.c}, fx.cache)
		if len(fx.cache.inlined) != 0 {
			t.Fatalf("shadowing lambda was reconstructed: %v", fx.cache.inlined)
		}
		out := renderLambdaFixture(fx)
		if !strings.Contains(out, "\n  shadow(") || !strings.Contains(out, "let p = 0;") {
			t.Fatalf("shadowing arrow did not fail closed:\n%s", out)
		}
	})
}

func TestLocalArrowAllowsAmbientGlobalReference(t *testing.T) {
	callerBody := []Stmt{
		&Let{Name: "p", Decl: true, Value: intExpr(0)},
		callStmt("bump"),
		&Return{},
	}
	lambdaBody := []Stmt{
		&Assign{Target: varExpr("p"), Value: &Bin{Op: "+", L: varExpr("p"), R: intExpr(1)}},
		&ExprStmt{Value: &Call{
			Callee: &Prop{Obj: varExpr("console"), Name: "log"},
			Args:   []Expr{&Prop{Obj: varExpr("Color"), Name: "Red"}},
		}},
		&Return{},
	}
	fx := newLocalArrowFixture(t, "run", 0, callerBody, []localLambdaSpec{
		{name: "#*@0*#bump", args: 3, body: lambdaBody},
	})
	prepareGroupRendering(fx.f, []*abc.Class{fx.c}, fx.cache)
	if !fx.cache.inlined[fx.c.Methods[1]] {
		t.Fatalf("ambient-global local arrow was not reconstructed:\n%s", renderLambdaFixture(fx))
	}
	out := renderLambdaFixture(fx)
	if !strings.Contains(out, "let bump = () => {") || !strings.Contains(out, "console.log(Color.Red);") {
		t.Fatalf("ambient global reference missing from local arrow:\n%s", out)
	}
	if strings.Contains(out, "bump(...") {
		t.Fatalf("reconstructed local arrow definition was not suppressed:\n%s", out)
	}
}

func TestPromiseExecutorCapturesInline(t *testing.T) {
	callerBody := []Stmt{
		&Let{Name: "samgr", Decl: true, Value: &Call{Callee: varExpr("getContextObject")}},
		&Let{Name: "option", Decl: true, Value: &New{Callee: varExpr("MessageOption")}},
		&Let{Name: "dataSequence", Decl: true, Value: &Call{Callee: varExpr("createSequence")}},
		&Let{Name: "replySequence", Decl: true, Value: &Call{Callee: varExpr("createSequence")}},
		&Let{Name: "$await0", Decl: true, Value: &Await{X: &New{Callee: varExpr("Promise"), Args: []Expr{varExpr("$lambda")}}}},
		&Return{Value: varExpr("$await0")},
	}
	lambdaBody := []Stmt{
		&Let{Name: "result", Decl: true, Value: &Await{X: &Call{
			Callee: &Prop{Obj: varExpr("samgr"), Name: "sendMessageRequest"},
			Args:   []Expr{varExpr("dataSequence"), varExpr("replySequence"), varExpr("option")},
		}}},
		&If{
			Cond: &Bin{Op: "!=", L: &Prop{Obj: varExpr("result"), Name: "errCode"}, R: intExpr(0)},
			Then: []Stmt{&ExprStmt{Value: &Call{Callee: varExpr("a4"), Args: []Expr{varExpr("result")}}}},
			Else: []Stmt{&ExprStmt{Value: &Call{Callee: varExpr("a3"), Args: []Expr{varExpr("result")}}}},
		},
		&Return{},
	}
	fx := newLocalArrowFixture(t, "loadSA", 0, callerBody, []localLambdaSpec{
		{name: "$lambda", args: 5, body: lambdaBody, debug: debugParams("resolve", "reject")},
	})
	prepareGroupRendering(fx.f, []*abc.Class{fx.c}, fx.cache)
	if !fx.cache.inlined[fx.c.Methods[1]] {
		t.Fatal("Promise executor was not inlined")
	}
	out := renderLambdaFixture(fx)
	for _, want := range []string{
		"new Promise(async (resolve, reject) => {",
		"samgr.sendMessageRequest(dataSequence, replySequence, option)",
		"reject(result);",
		"resolve(result);",
	} {
		if !strings.Contains(out, want) {
			t.Fatalf("missing inlined Promise fragment %q:\n%s", want, out)
		}
	}
	if strings.Contains(out, "new Promise($lambda)") || strings.Contains(out, "$lambda(...") {
		t.Fatalf("Promise executor was not suppressed:\n%s", out)
	}
	if strings.Contains(out, "$capture") {
		t.Fatalf("capture placeholder leaked into Promise executor:\n%s", out)
	}
}

func TestLocalArrowReconstructsAnonymousSingleUse(t *testing.T) {
	callerBody := []Stmt{
		&Let{Name: "p", Decl: true, Value: intExpr(0)},
		&Let{Name: "arr", Decl: true, Value: &ArrayLit{}},
		&Assign{
			Target: &Index{Obj: varExpr("arr"), Idx: varExpr("$lambda")},
			Value:  intExpr(1),
		},
		&Return{},
	}
	lambdaBody := []Stmt{
		&Assign{Target: varExpr("p"), Value: &Bin{Op: "+", L: varExpr("p"), R: intExpr(1)}},
		&Return{},
	}
	fx := newLocalArrowFixture(t, "run", 0, callerBody, []localLambdaSpec{
		{name: "$lambda", args: 3, body: lambdaBody},
	})
	prepareGroupRendering(fx.f, []*abc.Class{fx.c}, fx.cache)
	if !fx.cache.inlined[fx.c.Methods[1]] {
		t.Fatalf("anonymous single-use lambda was not reconstructed:\n%s", renderLambdaFixture(fx))
	}
	out := renderLambdaFixture(fx)
	if !strings.Contains(out, "let $lambda = () => {") || !strings.Contains(out, "p = p + 1;") {
		t.Fatalf("anonymous local arrow body missing:\n%s", out)
	}
	if strings.Contains(out, "$lambda(") {
		t.Fatalf("standalone lambda definition was not suppressed:\n%s", out)
	}
}

// TestLocalArrowReconstructsNestedNamedFunctionUnderInlinedParent covers the
// lifted nested-function shape: outer defines mid, mid defines leaf, and mid
// was already copied into outer before the local-arrow pass. leaf must be
// reconstructed into outer despite the named function and the inlined
// defining parent whose cached body still mentions leaf.
func TestLocalArrowReconstructsNestedNamedFunctionUnderInlinedParent(t *testing.T) {
	f, c := lexSlotFixtureFile(t,
		lexSlotFixtureMethod{name: "func_main_0", code: lexConcat(lexDefineFunc(3), lexRet())},
		lexSlotFixtureMethod{name: "#*#outer", code: lexConcat(lexDefineFunc(4), lexRet())},
		lexSlotFixtureMethod{name: "#*#mid", code: lexConcat(lexDefineFunc(5), lexRet())},
		lexSlotFixtureMethod{name: "#*#leaf", code: lexRet()},
	)
	main, outer, mid, leaf := c.Methods[0], c.Methods[1], c.Methods[2], c.Methods[3]
	cache := newMethodCache()
	cache.inlined = map[*abc.Method]bool{mid: true}
	cache.inlineParent = map[*abc.Method]*abc.Method{mid: outer}
	cache.m[outer] = &methodEntry{res: &Result{
		Decls: []string{"base"},
		Stmts: []Stmt{
			&Assign{Target: varExpr("base"), Value: &Const{Text: "1"}},
			&ExprStmt{Value: &Call{Callee: varExpr("leaf")}},
		},
	}}
	// The cached inlined parent body still mentions leaf; it is not rendered
	// separately and must not block leaf reconstruction.
	cache.m[mid] = &methodEntry{res: &Result{
		Stmts: []Stmt{&ExprStmt{Value: &Call{Callee: varExpr("leaf")}}},
	}}
	cache.m[leaf] = &methodEntry{res: &Result{
		Stmts: []Stmt{&Return{Value: varExpr("base")}},
	}}
	methodInfo := map[*abc.Method]lambdaMethodInfo{
		main:  {rec: c, name: "func_main_0"},
		outer: {rec: c, name: "outer"},
		mid:   {rec: c, name: "mid"},
		leaf:  {rec: c, name: "leaf"},
	}
	graph := buildLambdaCodeGraph(f, c.Methods)
	reconstructLocalArrowsInGroup(f, []*abc.Class{c}, methodInfo, c.Methods, cache,
		map[string]bool{}, graph, map[*abc.Class]bool{}, map[*abc.Method]bool{}, false, false)

	if !cache.inlined[leaf] || cache.inlineParent[leaf] != outer {
		t.Fatalf("leaf was not reconstructed into outer: inlined=%v parent=%v", cache.inlined[leaf], cache.inlineParent[leaf])
	}
	got := StmtsToString(cache.m[outer].res.Stmts)
	for _, want := range []string{"let leaf", "() => base"} {
		if !strings.Contains(got, want) {
			t.Fatalf("missing %q in outer body:\n%s", want, got)
		}
	}
}
