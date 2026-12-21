package decomp

import (
	"strings"
	"testing"

	"github.com/elnx/abdec/internal/abc"
)

func TestDefaultedCaptureCellResolvesToArgument(t *testing.T) {
	body := []Stmt{
		&Let{Name: "$capture_a4_e0s1", Decl: true},
		&Assign{Target: varExpr("$capture_a4_e0s1"), Value: varExpr("a4")},
		&If{
			Cond: &Bin{Op: "===", L: varExpr("$capture_a4_e0s1"), R: undefinedExpr()},
			Then: []Stmt{
				&Assign{Target: varExpr("$capture_a4_e0s1"), Value: nullExpr()},
			},
		},
		&Assign{Target: varExpr("v0"), Value: &Un{Op: "!", X: varExpr("$capture_a4_e0s1")}},
		&Return{Value: varExpr("$capture_a4_e0s1")},
	}
	fx := newLocalArrowFixture(t, "#*#build", 5, body, nil)
	prepareGroupRendering(fx.f, []*abc.Class{fx.c}, fx.cache)
	out := renderLambdaFixture(fx)
	if strings.Contains(out, "$capture_a4_e0s1") {
		t.Fatalf("defaulted capture cell was not resolved:\n%s", out)
	}
	if !strings.Contains(out, "=== undefined)") || !strings.Contains(out, "= null;") {
		t.Fatalf("defaulting write was not preserved on the argument:\n%s", out)
	}
	if !strings.Contains(out, "!arg1") || !strings.Contains(out, "return arg1;") {
		t.Fatalf("capture reads did not bind to the argument:\n%s", out)
	}
}

func TestReceiverCaptureCellResolvesToThis(t *testing.T) {
	body := []Stmt{
		&Let{Name: "$capture_a2_e1s0", Decl: true},
		&Assign{Target: varExpr("$capture_a2_e1s0"), Value: varExpr("a2")},
		&Assign{Target: varExpr("$capture_a2_e1s0"), Value: varExpr("this")},
		&Assign{Target: &Prop{Obj: varExpr("$capture_a2_e1s0"), Name: "ready"}, Value: boolExpr(true)},
		&Return{Value: varExpr("$capture_a2_e1s0")},
	}
	fx := newLocalArrowFixture(t, "register", 3, body, nil)
	prepareGroupRendering(fx.f, []*abc.Class{fx.c}, fx.cache)
	out := renderLambdaFixture(fx)
	if strings.Contains(out, "$capture_a2_e1s0") {
		t.Fatalf("receiver capture cell was not resolved:\n%s", out)
	}
	if !strings.Contains(out, "this.ready = true;") || !strings.Contains(out, "return this;") {
		t.Fatalf("receiver capture cell did not render as this:\n%s", out)
	}
}

func TestReceiverCaptureCellFailsClosedOnForeignStore(t *testing.T) {
	body := []Stmt{
		&Let{Name: "$capture_a2_e1s0", Decl: true},
		&Assign{Target: varExpr("$capture_a2_e1s0"), Value: varExpr("a2")},
		&Assign{Target: varExpr("$capture_a2_e1s0"), Value: varExpr("other")},
		&Return{Value: varExpr("$capture_a2_e1s0")},
	}
	fx := newLocalArrowFixture(t, "register", 3, body, nil)
	prepareGroupRendering(fx.f, []*abc.Class{fx.c}, fx.cache)
	out := renderLambdaFixture(fx)
	if !strings.Contains(out, "$capture_a2_e1s0") {
		t.Fatalf("receiver cell with a foreign store must stay fail-closed:\n%s", out)
	}
}

func TestMutableCaptureCellNormalizesFromArgument(t *testing.T) {
	body := []Stmt{
		&Let{Name: "$capture_a3_e0s0", Decl: true},
		&Assign{Target: varExpr("$capture_a3_e0s0"), Value: varExpr("a3")},
		&Assign{Target: varExpr("$capture_a3_e0s0"), Value: &Call{
			Callee: &Prop{Obj: varExpr("this"), Name: "normalize"},
			Args:   []Expr{varExpr("$capture_a3_e0s0")},
		}},
		&Return{Value: varExpr("$capture_a3_e0s0")},
	}
	fx := newLocalArrowFixture(t, "run", 4, body, nil)
	prepareGroupRendering(fx.f, []*abc.Class{fx.c}, fx.cache)
	out := renderLambdaFixture(fx)
	if strings.Contains(out, "$capture_a3_e0s0") {
		t.Fatalf("mutable capture cell was not resolved:\n%s", out)
	}
	if !strings.Contains(out, "normalize(arg0)") || !strings.Contains(out, "return arg0;") {
		t.Fatalf("mutable cell reads/writes did not bind to the argument:\n%s", out)
	}
}

func TestMutableCaptureCellFailsClosedWhenArgumentAlsoUsed(t *testing.T) {
	body := []Stmt{
		&Let{Name: "$capture_a3_e0s0", Decl: true},
		&Assign{Target: varExpr("$capture_a3_e0s0"), Value: varExpr("a3")},
		callStmt("sink", varExpr("a3")),
		&Assign{Target: varExpr("$capture_a3_e0s0"), Value: &Call{
			Callee: &Prop{Obj: varExpr("this"), Name: "normalize"},
			Args:   []Expr{varExpr("$capture_a3_e0s0")},
		}},
		&Return{Value: varExpr("$capture_a3_e0s0")},
	}
	fx := newLocalArrowFixture(t, "run", 4, body, nil)
	prepareGroupRendering(fx.f, []*abc.Class{fx.c}, fx.cache)
	out := renderLambdaFixture(fx)
	if !strings.Contains(out, "$capture_a3_e0s0") {
		t.Fatalf("cell whose argument is used independently must stay fail-closed:\n%s", out)
	}
}

func TestDeadStagingLambdaAssignmentInlined(t *testing.T) {
	fx := newLambdaFixture(t, "run", "$lambda", 0, 4,
		[]Stmt{
			&ExprStmt{Value: &Call{
				Callee: &Prop{Obj: varExpr("$t"), Name: "forEach"},
				Args:   []Expr{varExpr("$lambda")},
			}},
			&Assign{Target: varExpr("dead"), Value: varExpr("$lambda")},
			&Return{Value: varExpr("$t")},
		},
		[]Stmt{&Return{Value: &Bin{Op: "+", L: varExpr("a3"), R: intExpr(1)}}},
		argDebug("x"),
	)
	prepareGroupRendering(fx.f, []*abc.Class{fx.c}, fx.cache)
	if !fx.cache.inlined[fx.c.Methods[1]] {
		t.Fatal("lambda with only an extra dead staging store was not inlined")
	}
	out := renderLambdaFixture(fx)
	if !strings.Contains(out, "$t.forEach((x) => x + 1);") {
		t.Fatalf("callback arrow not reconstructed:\n%s", out)
	}
	if strings.Contains(out, "dead = $lambda") || strings.Contains(out, "$lambda(") {
		t.Fatalf("dead staging store or standalone lambda leaked:\n%s", out)
	}
}

func TestLiveStagingLambdaAssignmentFailsClosed(t *testing.T) {
	fx := newLambdaFixture(t, "run", "$lambda", 0, 4,
		[]Stmt{
			&ExprStmt{Value: &Call{
				Callee: &Prop{Obj: varExpr("$t"), Name: "forEach"},
				Args:   []Expr{varExpr("$lambda")},
			}},
			&Assign{Target: varExpr("live"), Value: varExpr("$lambda")},
			&Return{Value: varExpr("live")},
		},
		[]Stmt{&Return{Value: &Bin{Op: "+", L: varExpr("a3"), R: intExpr(1)}}},
		argDebug("x"),
	)
	prepareGroupRendering(fx.f, []*abc.Class{fx.c}, fx.cache)
	if fx.cache.inlined[fx.c.Methods[1]] {
		t.Fatal("lambda with a live staging store must fail closed")
	}
	out := renderLambdaFixture(fx)
	if !strings.Contains(out, "live = $lambda;") {
		t.Fatalf("live staging store was dropped:\n%s", out)
	}
}

func TestLocalArrowResolvesCapturedGlobalAlias(t *testing.T) {
	callerBody := []Stmt{
		&Let{Name: "x", Decl: true, Value: intExpr(1)},
		callStmt("helper"),
		&Return{},
	}
	childBody := []Stmt{
		&Return{Value: &Bin{Op: "+", L: varExpr("x"), R: varExpr("$capture_U_l1s0")}},
	}
	fx := newLocalArrowFixture(t, "initialize", 3, callerBody, []localLambdaSpec{
		{name: "#*@0*#helper", args: 3, body: childBody},
	})
	fx.c.Name = "U"
	caller := fx.c.Methods[0]
	child := fx.c.Methods[1]
	graph := &closureGraph{
		captures: map[uint32]*lexCaptureChain{
			child.ID: {
				levels:  []map[int]string{{}, {0: "U"}},
				flags:   []map[int]lexNameFlag{{}, {}},
				seen:    []map[int]bool{{}, {}},
				origins: []lexFrameOrigin{{}, {method: caller.ID, off: 0, env: 0, valid: true}},
			},
		},
	}
	entry := &classGraphEntry{}
	entry.once.Do(func() { entry.graph = graph })
	classGraphCache.Store(fx.c, entry)
	defer classGraphCache.Delete(fx.c)

	prepareGroupRendering(fx.f, []*abc.Class{fx.c}, fx.cache)
	if !fx.cache.inlined[child] {
		t.Fatal("local arrow with a captured module-global alias was not reconstructed")
	}
	out := renderLambdaFixture(fx)
	if strings.Contains(out, "$capture_U_l1s0") {
		t.Fatalf("captured global alias leaked:\n%s", out)
	}
	if !strings.Contains(out, "=> x + U;") {
		t.Fatalf("local arrow did not resolve the captured global:\n%s", out)
	}
}

func TestShadowedAncestorCaptureDeterministic(t *testing.T) {
	parent := &abc.Method{ID: 0x101, Name: "run", ClassID: 0x100, Code: &abc.Code{NumArgs: 4}}
	child := &abc.Method{ID: 0x102, Name: "#*@0*#helper", ClassID: 0x100, Code: &abc.Code{NumArgs: 3}}
	origin := &abc.Method{ID: 0x103, Name: "#*#origin", ClassID: 0x100, Code: &abc.Code{NumArgs: 3}}
	c := &abc.Class{
		ID:         0x100,
		Descriptor: "Lentry/src/main/ets/pages/DetTest;",
		Name:       "Runner",
		Methods:    []*abc.Method{parent, child, origin},
	}
	f := &abc.File{
		Frozen:    true,
		Classes:   []*abc.Class{c},
		ClassByID: map[uint32]*abc.Class{c.ID: c},
	}
	graph := &closureGraph{
		captures: map[uint32]*lexCaptureChain{
			child.ID: {
				levels:  []map[int]string{{}, {0: "a3"}},
				flags:   []map[int]lexNameFlag{{}, {}},
				seen:    []map[int]bool{{}, {}},
				origins: []lexFrameOrigin{{}, {method: origin.ID, off: 0, env: 0, valid: true}},
			},
		},
	}
	entry := &classGraphEntry{}
	entry.once.Do(func() { entry.graph = graph })
	classGraphCache.Store(c, entry)
	defer classGraphCache.Delete(c)

	body := []Stmt{
		&Let{Name: "$capture_a3", Decl: true},
		&Let{Name: "$capture_a3_l1s0", Decl: true},
		&Return{},
	}
	pe := &methodEntry{res: &Result{Stmts: body}}
	cache := newMethodCache()
	cache.m[parent] = pe
	cache.m[child] = &methodEntry{res: &Result{Stmts: []Stmt{&Return{}}}}
	pw := cachedBodyRewrite(parent, pe)
	analysis := newLocalArrowAnalysis(pe, parent, pw)
	env := localArrowParentEnv(parent, pe, pw, analysis)

	first := ""
	for i := range 200 {
		cell, shadowed, ok := shadowedAncestorCapture(f, parent, child, "a3", pe, analysis, env, cache, nil)
		if !shadowed || !ok || (cell != "$capture_a3" && cell != "$capture_a3_l1s0") {
			t.Fatalf("unexpected shadowed capture result cell=%q shadowed=%v ok=%v", cell, shadowed, ok)
		}
		if i == 0 {
			first = cell
			continue
		}
		if cell != first {
			t.Fatalf("shadowed ancestor capture is nondeterministic: %q then %q", first, cell)
		}
	}
}
