package decomp

import (
	"strings"
	"testing"

	"github.com/elnx/abdec/internal/abc"
)

type nestedFixture struct {
	f     *abc.File
	c     *abc.Class
	cache *methodCache
	ctor  *abc.Method
	meth  *abc.Method
	outer *abc.Method
}

func testCaptureChain(levels []map[int]string, origins []lexFrameOrigin) *lexCaptureChain {
	chain := &lexCaptureChain{
		levels:  levels,
		flags:   make([]map[int]lexNameFlag, len(levels)),
		seen:    make([]map[int]bool, len(levels)),
		origins: origins,
	}
	return chain
}

func newNestedClassFixture(t *testing.T, ctorBody, methodBody, outerBody []Stmt, ctorParams []argLocalParam, outerHasNew bool) nestedFixture {
	t.Helper()
	ctor := &abc.Method{ID: 0x102, Name: "#~@0=#LoadSACallbackStub"}
	meth := &abc.Method{ID: 0x103, Name: "#~@0>#onRemoteMessageRequest"}
	outer := &abc.Method{ID: 0x200, Name: "#*#loadSA"}
	fn := &abc.Method{ID: 0x201, Name: "#*@0*#"}
	c := &abc.Class{
		ID:         0x100,
		Name:       "rpcUtil",
		Descriptor: "L&entry/src/main/ets/util/rpcUtil&;",
		Methods:    []*abc.Method{fn, outer, ctor, meth},
	}
	for _, m := range c.Methods {
		m.ClassID = c.ID
	}
	f := &abc.File{
		Frozen:    true,
		Classes:   []*abc.Class{c},
		ClassByID: map[uint32]*abc.Class{c.ID: c},
	}
	// Class definition environment: resolve/reject from the lambda frame and
	// saId from loadSA's frame.
	classChain := testCaptureChain(
		[]map[int]string{{0: "resolve", 1: "reject"}, {0: "saId"}},
		[]lexFrameOrigin{{method: fn.ID, valid: true}, {method: outer.ID, valid: true}},
	)
	outerChain := testCaptureChain([]map[int]string{{0: "saId"}}, []lexFrameOrigin{{method: outer.ID, valid: true}})
	outerClosure := &closureGraph{captures: map[uint32]*lexCaptureChain{
		fn.ID:    testCaptureChain([]map[int]string{{0: "saId"}}, []lexFrameOrigin{{method: outer.ID, valid: true}}),
		outer.ID: outerChain,
		ctor.ID:  classChain,
		meth.ID:  classChain,
	}}
	cache := newMethodCache()
	makeEntry := func(m *abc.Method, stmts []Stmt, w *bodyRewrite) *methodEntry {
		e := &methodEntry{res: &Result{Stmts: stmts}, closure: outerClosure}
		if w != nil {
			e.rewrite = w
		}
		cache.m[m] = e
		return e
	}
	_ = makeEntry(fn, []Stmt{&Return{}}, &bodyRewrite{skipArg: -1, realParams: true, params: []argLocalParam{{name: "resolve"}, {name: "reject"}}})
	_ = makeEntry(ctor, ctorBody, &bodyRewrite{skipArg: -1, realParams: true, params: ctorParams})
	_ = makeEntry(meth, methodBody, nil)
	if outerHasNew {
		_ = makeEntry(outer, outerBody, &bodyRewrite{skipArg: -1, realParams: true, params: []argLocalParam{{name: "saId"}}})
	} else {
		_ = makeEntry(outer, outerBody, &bodyRewrite{skipArg: -1, realParams: true, params: []argLocalParam{{name: "saId"}}})
	}
	return nestedFixture{f: f, c: c, cache: cache, ctor: ctor, meth: meth, outer: outer}
}

func renderNestedFixture(n nestedFixture) string {
	layout := buildModuleLayout(n.c, nil)
	var b strings.Builder
	renderModuleLayout(&b, n.f, n.c, layout, map[string]int{}, n.cache, &groupBuild{}, nil, nil)
	return b.String()
}

func TestNestedClassCapturesClosureConversion(t *testing.T) {
	body := []Stmt{
		&If{
			Cond: &Bin{Op: "!=", L: varExpr("saIdRet"), R: varExpr("saId")},
			Then: []Stmt{&Return{Value: boolExpr(false)}},
		},
		&ExprStmt{Value: &Call{Callee: varExpr("resolve"), Args: []Expr{varExpr("remote")}}},
		&ExprStmt{Value: &Call{Callee: varExpr("reject"), Args: []Expr{varExpr("err")}}},
		&Return{Value: boolExpr(true)},
	}
	outerBody := []Stmt{
		&ExprStmt{Value: &Call{
			Callee: varExpr("new Promise"),
			Args: []Expr{&Arrow{
				Params: []string{"resolve", "reject"},
				Body:   []Stmt{&ExprStmt{Value: &New{Callee: varExpr("LoadSACallbackStub")}}},
			}},
		}},
		&Return{},
	}
	n := newNestedClassFixture(t,
		[]Stmt{
			&ExprStmt{Value: &Call{Callee: varExpr("super"), Args: []Expr{&Const{Text: "\"desc\""}}}},
			&Return{Value: varExpr("this")},
		},
		body, outerBody, nil, true,
	)
	out := renderNestedFixture(n)
	for _, want := range []string{
		"export class LoadSACallbackStub {",
		"  private resolve: any;",
		"  private reject: any;",
		"  private saId: any;",
		"  constructor(resolve: any, reject: any, saId: any) {",
		"    super(\"desc\");",
		"    this.resolve = resolve;",
		"    this.reject = reject;",
		"    this.saId = saId;",
		"if (saIdRet != this.saId)",
		"this.resolve(remote);",
		"this.reject(err);",
		"new LoadSACallbackStub(resolve, reject, saId);",
	} {
		if !strings.Contains(out, want) {
			t.Fatalf("missing %q in:\n%s", want, out)
		}
	}
	if strings.Contains(out, "instanceof") {
		t.Fatalf("unexpected output:\n%s", out)
	}
}

func TestNestedClassCapturesPreservesCtorArgsAndMultipleInstances(t *testing.T) {
	body := []Stmt{
		&Return{Value: varExpr("saId")},
	}
	outerBody := []Stmt{
		&ExprStmt{Value: &New{Callee: varExpr("LoadSACallbackStub"), Args: []Expr{varExpr("tag")}}},
		&ExprStmt{Value: &New{Callee: varExpr("LoadSACallbackStub"), Args: []Expr{varExpr("tag")}}},
		&Return{},
	}
	n := newNestedClassFixture(t,
		[]Stmt{
			&ExprStmt{Value: &Call{Callee: varExpr("super"), Args: []Expr{&Const{Text: "\"desc\""}}}},
			&Assign{Target: &Prop{Obj: varExpr("this"), Name: "tag"}, Value: varExpr("tag")},
			&Return{Value: varExpr("this")},
		},
		body, outerBody,
		[]argLocalParam{{name: "tag", typ: "string"}}, true,
	)
	// The instantiator has both a user argument and the captured saId.
	n.cache.m[n.outer].res.Stmts = []Stmt{
		&ExprStmt{Value: &New{Callee: varExpr("LoadSACallbackStub"), Args: []Expr{&Const{Text: "\"tag\""}}}},
		&ExprStmt{Value: &New{Callee: varExpr("LoadSACallbackStub"), Args: []Expr{&Const{Text: "\"tag\""}}}},
		&Return{},
	}
	out := renderNestedFixture(n)
	if !strings.Contains(out, "constructor(tag: string, saId: any)") {
		t.Fatalf("constructor args not preserved/appended:\n%s", out)
	}
	if !strings.Contains(out, "this.tag = tag;") {
		t.Fatalf("user constructor arg body lost:\n%s", out)
	}
	if got := strings.Count(out, "new LoadSACallbackStub(\"tag\", saId);"); got != 2 {
		t.Fatalf("multiple instantiation sites = %d, want 2:\n%s", got, out)
	}
}

func TestNestedClassCapturesFailClosed(t *testing.T) {
	t.Run("no instantiation", func(t *testing.T) {
		body := []Stmt{&Return{Value: varExpr("saId")}}
		n := newNestedClassFixture(t, []Stmt{&Return{Value: varExpr("this")}}, body, []Stmt{&Return{}}, nil, false)
		out := renderNestedFixture(n)
		if strings.Contains(out, "private saId") || strings.Contains(out, "this.saId") || strings.Contains(out, "constructor(saId") {
			t.Fatalf("converted without an instantiation site:\n%s", out)
		}
		if !strings.Contains(out, "return saId;") {
			t.Fatalf("fail-closed body lost:\n%s", out)
		}
	})
	t.Run("missing capture origin", func(t *testing.T) {
		body := []Stmt{&Return{Value: varExpr("unknown")}}
		outerBody := []Stmt{&ExprStmt{Value: &New{Callee: varExpr("LoadSACallbackStub")}}, &Return{}}
		n := newNestedClassFixture(t, []Stmt{&Return{Value: varExpr("this")}}, body, outerBody, nil, true)
		out := renderNestedFixture(n)
		if strings.Contains(out, "private unknown") || strings.Contains(out, "this.unknown") {
			t.Fatalf("converted unknown binding:\n%s", out)
		}
		if !strings.Contains(out, "return unknown;") {
			t.Fatalf("fail-closed body lost:\n%s", out)
		}
	})
	t.Run("invalid origin", func(t *testing.T) {
		body := []Stmt{&Return{Value: varExpr("saId")}}
		outerBody := []Stmt{&ExprStmt{Value: &New{Callee: varExpr("LoadSACallbackStub")}}, &Return{}}
		n := newNestedClassFixture(t, []Stmt{&Return{Value: varExpr("this")}}, body, outerBody, nil, true)
		// Drop valid origin information from the class method chains.
		for _, m := range []*abc.Method{n.ctor, n.meth} {
			chain := n.cache.m[m].closure.captures[m.ID]
			for i := range chain.origins {
				chain.origins[i] = lexFrameOrigin{}
			}
		}
		out := renderNestedFixture(n)
		if strings.Contains(out, "private saId") || strings.Contains(out, "this.saId") {
			t.Fatalf("converted capture with invalid origin:\n%s", out)
		}
	})
	t.Run("ambiguous slot origin", func(t *testing.T) {
		body := []Stmt{&Return{Value: varExpr("saId")}}
		outerBody := []Stmt{&ExprStmt{Value: &New{Callee: varExpr("LoadSACallbackStub")}}, &Return{}}
		n := newNestedClassFixture(t, []Stmt{&Return{Value: varExpr("this")}}, body, outerBody, nil, true)
		chain := n.cache.m[n.meth].closure.captures[n.meth.ID]
		chain.levels[0][4] = "saId"
		chain.origins[0] = lexFrameOrigin{method: 0x201, valid: true}
		// Same name now comes from two different slots/frames.
		chain.levels[1][5] = "saId"
		out := renderNestedFixture(n)
		if strings.Contains(out, "private saId") || strings.Contains(out, "this.saId") {
			t.Fatalf("converted ambiguous capture:\n%s", out)
		}
	})
	t.Run("capture write", func(t *testing.T) {
		body := []Stmt{
			&Assign{Target: varExpr("saId"), Value: intExpr(1)},
			&Return{Value: varExpr("saId")},
		}
		outerBody := []Stmt{&ExprStmt{Value: &New{Callee: varExpr("LoadSACallbackStub")}}, &Return{}}
		n := newNestedClassFixture(t, []Stmt{&Return{Value: varExpr("this")}}, body, outerBody, nil, true)
		out := renderNestedFixture(n)
		if strings.Contains(out, "private saId") || strings.Contains(out, "this.saId") {
			t.Fatalf("converted written capture:\n%s", out)
		}
	})
	t.Run("raw capture mention", func(t *testing.T) {
		body := []Stmt{&Return{Value: &Raw{Text: "saId"}}}
		outerBody := []Stmt{&ExprStmt{Value: &New{Callee: varExpr("LoadSACallbackStub")}}, &Return{}}
		n := newNestedClassFixture(t, []Stmt{&Return{Value: varExpr("this")}}, body, outerBody, nil, true)
		out := renderNestedFixture(n)
		if strings.Contains(out, "private saId") || strings.Contains(out, "this.saId") || strings.Contains(out, "new LoadSACallbackStub(saId)") {
			t.Fatalf("converted raw-mentioned capture:\n%s", out)
		}
	})
	t.Run("global name on chain", func(t *testing.T) {
		body := []Stmt{&Return{Value: varExpr("Object")}}
		outerBody := []Stmt{&ExprStmt{Value: &New{Callee: varExpr("LoadSACallbackStub")}}, &Return{}}
		n := newNestedClassFixture(t, []Stmt{&Return{Value: varExpr("this")}}, body, outerBody, nil, true)
		chain := n.cache.m[n.ctor].closure.captures[n.ctor.ID]
		chain.levels[0][9] = "Object"
		out := renderNestedFixture(n)
		if strings.Contains(out, "private Object") || strings.Contains(out, "this.Object") {
			t.Fatalf("converted global binding:\n%s", out)
		}
		if !strings.Contains(out, "return Object;") {
			t.Fatalf("global read lost:\n%s", out)
		}
	})
}

func TestNestedClassCapturesIgnoresNonFreeChainSlots(t *testing.T) {
	body := []Stmt{&Return{Value: varExpr("saId")}}
	outerBody := []Stmt{&ExprStmt{Value: &New{Callee: varExpr("LoadSACallbackStub")}}, &Return{}}
	n := newNestedClassFixture(t, []Stmt{&Return{Value: varExpr("this")}}, body, outerBody, nil, true)
	// A visible chain slot that no class method reads must not create a field
	// or cause validation failures.
	chain := n.cache.m[n.ctor].closure.captures[n.ctor.ID]
	chain.levels = append(chain.levels, map[int]string{0: "unusedName"})
	chain.origins = append(chain.origins, lexFrameOrigin{})
	chain.flags = append(chain.flags, nil)
	chain.seen = append(chain.seen, nil)
	out := renderNestedFixture(n)
	for _, want := range []string{
		"  private saId: any;",
		"constructor(saId: any)",
		"new LoadSACallbackStub(saId);",
	} {
		if !strings.Contains(out, want) {
			t.Fatalf("missing %q in:\n%s", want, out)
		}
	}
	if strings.Contains(out, "unusedName") {
		t.Fatalf("non-free chain slot was converted:\n%s", out)
	}
}

func TestNestedClassCapturesPassthroughOuterLambda(t *testing.T) {
	body := []Stmt{&Return{Value: varExpr("saId")}}
	// Instantiation occurs in the lifted lambda '$' (a separate top-level
	// function), which itself captures saId from loadSA.
	outerBody := []Stmt{
		&ExprStmt{Value: &New{Callee: varExpr("LoadSACallbackStub")}},
		&Return{},
	}
	n := newNestedClassFixture(t, []Stmt{&Return{Value: varExpr("this")}}, body, outerBody, nil, true)
	// Move the instantiation into the lambda method instead of loadSA.
	n.cache.m[n.outer].res.Stmts = []Stmt{&Return{}}
	n.c.Methods[0].Name = "#*#run"
	n.cache.m[n.c.Methods[0]].res = &Result{Stmts: outerBody}
	n.cache.m[n.c.Methods[0]].rewrite = &bodyRewrite{skipArg: -1, realParams: true, params: []argLocalParam{{name: "resolve"}, {name: "reject"}}}
	// loadSA has no New now; verify output still fails closed? Actually '$'
	// captures saId through its closure chain; class constructor params are
	// still proven by the call site's outer capture.
	out := renderNestedFixture(n)
	if !strings.Contains(out, "new LoadSACallbackStub(saId);") {
		t.Fatalf("passthrough instantiation not rewritten:\n%s", out)
	}
	if !strings.Contains(out, "this.saId = saId;") {
		t.Fatalf("capture field init missing:\n%s", out)
	}
}
