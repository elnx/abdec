package decomp

import (
	"strings"
	"testing"
)

func optPropStmt(obj, name string, value Expr) Stmt {
	return &Assign{Target: &Prop{Obj: varExpr(obj), Name: name}, Value: value}
}

func optCall(name string, args ...Expr) Expr {
	callee := varExpr(name)
	return &Call{Callee: callee, Args: args}
}

func TestFoldObjectLiteralStoresBasic(t *testing.T) {
	stmts := []Stmt{
		&Let{Name: "$t0", Decl: true, Value: &ObjectLit{Fields: []ObjectField{{Key: "a", Value: nullExpr()}}}},
		optPropStmt("$t0", "a", intExpr(1)),
		&Return{Value: varExpr("$t0")},
	}
	got := StmtsToString(foldObjectLiteralStores(stmts))
	want := "let $t0 = { a: 1 };\nreturn $t0;\n"
	if got != want {
		t.Fatalf("output:\n%s\nwant:\n%s", got, want)
	}
}

func TestFoldObjectLiteralStoresEmptyWithEffectsInOrder(t *testing.T) {
	stmts := []Stmt{
		&Let{Name: "$t0", Decl: true, Value: &ObjectLit{}},
		optPropStmt("$t0", "a", optCall("f")),
		optPropStmt("$t0", "b", optCall("g")),
		&Return{Value: varExpr("$t0")},
	}
	got := StmtsToString(foldObjectLiteralStores(stmts))
	want := "let $t0 = { a: f(), b: g() };\nreturn $t0;\n"
	if got != want {
		t.Fatalf("output:\n%s\nwant:\n%s", got, want)
	}
}

func TestFoldObjectLiteralStoresPreservesStoreOrderOnReplace(t *testing.T) {
	// Replacing b then a would evaluate g() before f() if both folded in place.
	stmts := []Stmt{
		&Let{Name: "$t0", Decl: true, Value: &ObjectLit{Fields: []ObjectField{
			{Key: "a", Value: nullExpr()},
			{Key: "b", Value: nullExpr()},
		}}},
		optPropStmt("$t0", "b", optCall("f")),
		optPropStmt("$t0", "a", optCall("g")),
		&Return{Value: varExpr("$t0")},
	}
	got := StmtsToString(foldObjectLiteralStores(stmts))
	want := "let $t0 = { a: null, b: f() };\n$t0.a = g();\nreturn $t0;\n"
	if got != want {
		t.Fatalf("output:\n%s\nwant:\n%s", got, want)
	}
}

func TestFoldObjectLiteralStoresStopsOnEscape(t *testing.T) {
	stmts := []Stmt{
		&Let{Name: "$t0", Decl: true, Value: &ObjectLit{Fields: []ObjectField{{Key: "a", Value: nullExpr()}}}},
		&ExprStmt{Value: optCall("use", varExpr("$t0"))},
		optPropStmt("$t0", "a", intExpr(1)),
		&Return{Value: varExpr("$t0")},
	}
	got := StmtsToString(foldObjectLiteralStores(stmts))
	want := "let $t0 = { a: null };\nuse($t0);\n$t0.a = 1;\nreturn $t0;\n"
	if got != want {
		t.Fatalf("output:\n%s\nwant:\n%s", got, want)
	}
}

func TestFoldObjectLiteralStoresStopsOnReadBeforeStore(t *testing.T) {
	stmts := []Stmt{
		&Let{Name: "$t0", Decl: true, Value: &ObjectLit{}},
		&Let{Name: "x", Decl: true, Value: &Prop{Obj: varExpr("$t0"), Name: "a"}},
		optPropStmt("$t0", "a", intExpr(1)),
		&Return{Value: varExpr("$t0")},
	}
	got := StmtsToString(foldObjectLiteralStores(stmts))
	want := "let $t0 = {};\nlet x = $t0.a;\n$t0.a = 1;\nreturn $t0;\n"
	if got != want {
		t.Fatalf("output:\n%s\nwant:\n%s", got, want)
	}
}

func TestFoldObjectLiteralStoresStopsOnSideEffectBetween(t *testing.T) {
	stmts := []Stmt{
		&Let{Name: "$t0", Decl: true, Value: &ObjectLit{}},
		&ExprStmt{Value: optCall("sideEffect")},
		optPropStmt("$t0", "a", intExpr(1)),
		&Return{Value: varExpr("$t0")},
	}
	got := StmtsToString(foldObjectLiteralStores(stmts))
	want := "let $t0 = {};\nsideEffect();\n$t0.a = 1;\nreturn $t0;\n"
	if got != want {
		t.Fatalf("output:\n%s\nwant:\n%s", got, want)
	}
}

func TestFoldObjectLiteralStoresSkipsDynamicKey(t *testing.T) {
	stmts := []Stmt{
		&Let{Name: "$t0", Decl: true, Value: &ObjectLit{}},
		&Assign{
			Target: &Index{Obj: varExpr("$t0"), Idx: varExpr("k")},
			Value:  intExpr(1),
		},
		&Return{Value: varExpr("$t0")},
	}
	got := StmtsToString(foldObjectLiteralStores(stmts))
	want := "let $t0 = {};\n$t0[k] = 1;\nreturn $t0;\n"
	if got != want {
		t.Fatalf("output:\n%s\nwant:\n%s", got, want)
	}
}

func TestFoldObjectLiteralStoresDoesNotCrossLoop(t *testing.T) {
	// The object is created outside the loop and mutated inside it.
	stmts := []Stmt{
		&Let{Name: "$t0", Decl: true, Value: &ObjectLit{}},
		&While{Cond: varExpr("c"), Body: []Stmt{optPropStmt("$t0", "a", intExpr(1))}},
		&Return{Value: varExpr("$t0")},
	}
	got := StmtsToString(foldObjectLiteralStores(stmts))
	want := "let $t0 = {};\nwhile (c) {\n  $t0.a = 1;\n}\nreturn $t0;\n"
	if got != want {
		t.Fatalf("output:\n%s\nwant:\n%s", got, want)
	}

	// Inside one loop body iteration the statements are straight-line and may fold.
	body := []Stmt{
		&Let{Name: "$t1", Decl: true, Value: &ObjectLit{}},
		optPropStmt("$t1", "a", intExpr(1)),
		&Return{Value: varExpr("$t1")},
	}
	folded := StmtsToString(foldObjectLiteralStores(body))
	wantBody := "let $t1 = { a: 1 };\nreturn $t1;\n"
	if folded != wantBody {
		t.Fatalf("loop body output:\n%s\nwant:\n%s", folded, wantBody)
	}
}

func TestFoldObjectLiteralStoresDuplicateKeyKeepsLaterStore(t *testing.T) {
	stmts := []Stmt{
		&Let{Name: "$t0", Decl: true, Value: &ObjectLit{Fields: []ObjectField{{Key: "a", Value: nullExpr()}}}},
		optPropStmt("$t0", "a", optCall("f")),
		optPropStmt("$t0", "a", optCall("g")),
		&Return{Value: varExpr("$t0")},
	}
	got := StmtsToString(foldObjectLiteralStores(stmts))
	want := "let $t0 = { a: f() };\n$t0.a = g();\nreturn $t0;\n"
	if got != want {
		t.Fatalf("output:\n%s\nwant:\n%s", got, want)
	}
}

func TestFoldObjectLiteralStoresRejectsSelfReferenceAndNamedLocal(t *testing.T) {
	stmts := []Stmt{
		&Let{Name: "$t0", Decl: true, Value: &ObjectLit{}},
		optPropStmt("$t0", "a", varExpr("$t0")),
		&Return{Value: varExpr("$t0")},
	}
	got := StmtsToString(foldObjectLiteralStores(stmts))
	want := "let $t0 = {};\n$t0.a = $t0;\nreturn $t0;\n"
	if got != want {
		t.Fatalf("self reference output:\n%s\nwant:\n%s", got, want)
	}

	named := []Stmt{
		&Let{Name: "obj", Decl: true, Value: &ObjectLit{}},
		optPropStmt("obj", "a", intExpr(1)),
		&Return{Value: varExpr("obj")},
	}
	got = StmtsToString(foldObjectLiteralStores(named))
	want = "let obj = {};\nobj.a = 1;\nreturn obj;\n"
	if got != want {
		t.Fatalf("named local output:\n%s\nwant:\n%s", got, want)
	}
}

func TestFoldOrderedAccDiamonds(t *testing.T) {
	prop := &Prop{Obj: varExpr("a"), Name: "p"}
	stmts := []Stmt{
		&Let{Name: "$acc0", Decl: true, Value: &Prop{Obj: varExpr("a"), Name: "p"}},
		&If{
			Cond: &Prop{Obj: varExpr("a"), Name: "p"},
			Then: []Stmt{&Assign{Target: varExpr("$acc0"), Value: stringExpr("yes")}},
			Else: []Stmt{&Assign{Target: varExpr("$acc0"), Value: stringExpr("no")}},
		},
		&Let{Name: "x", Decl: true, Value: varExpr("$acc0")},
	}
	got := StmtsToString(foldOrderedAccDiamonds(stmts))
	want := "let $acc0 = a.p ? \"yes\" : \"no\";\nlet x = $acc0;\n"
	if got != want {
		t.Fatalf("output:\n%s\nwant:\n%s", got, want)
	}

	// An unrelated side-effecting condition must not drop the seed value.
	unrelated := []Stmt{
		&Let{Name: "$acc0", Decl: true, Value: prop},
		&If{
			Cond: optCall("cond"),
			Then: []Stmt{&Assign{Target: varExpr("$acc0"), Value: intExpr(1)}},
			Else: []Stmt{&Assign{Target: varExpr("$acc0"), Value: intExpr(2)}},
		},
		&Return{Value: varExpr("$acc0")},
	}
	before := StmtsToString(unrelated)
	if got := StmtsToString(foldOrderedAccDiamonds(unrelated)); got != before {
		t.Fatalf("unsafe diamond was folded:\n%s", got)
	}

	// A branch arm that reads the accumulator cannot be folded because the
	// binding would lose its seed value.
	self := []Stmt{
		&Let{Name: "$acc0", Decl: true, Value: prop},
		&If{
			Cond: prop,
			Then: []Stmt{&Assign{Target: varExpr("$acc0"), Value: &Bin{Op: "+", L: varExpr("$acc0"), R: intExpr(1)}}},
			Else: []Stmt{&Assign{Target: varExpr("$acc0"), Value: intExpr(2)}},
		},
		&Return{Value: varExpr("$acc0")},
	}
	before = StmtsToString(self)
	if got := StmtsToString(foldOrderedAccDiamonds(self)); got != before {
		t.Fatalf("self-reading diamond was folded:\n%s", got)
	}
}

func TestInlineMovableTempsOrderedIntoCallArg(t *testing.T) {
	cond := &Bin{
		Op: "!==",
		L:  &Prop{Obj: varExpr("$capture"), Name: "status"},
		R:  stringExpr("DONE"),
	}
	stmts := []Stmt{
		&Let{Name: "$acc0", Decl: true, Value: &Ternary{Cond: cond, Then: stringExpr("a"), Else: stringExpr("b")}},
		&ExprStmt{Value: &Call{
			Callee: &Prop{Obj: varExpr("Text"), Name: "fontColor"},
			Args:   []Expr{varExpr("$acc0")},
		}},
		&Return{},
	}
	got := StmtsToString(inlineMovableTemps(stmts))
	want := "Text.fontColor($capture.status !== \"DONE\" ? \"a\" : \"b\");\nreturn;\n"
	if got != want {
		t.Fatalf("output:\n%s\nwant:\n%s", got, want)
	}
}

func TestInlineMovableTempsRefusesReorderAcrossEffect(t *testing.T) {
	stmts := []Stmt{
		&Let{Name: "$t0", Decl: true, Value: &Prop{Obj: varExpr("a"), Name: "p"}},
		&ExprStmt{Value: &Call{
			Callee: varExpr("f"),
			Args:   []Expr{optCall("g"), varExpr("$t0")},
		}},
		&Return{},
	}
	got := StmtsToString(inlineMovableTemps(stmts))
	want := "let $t0 = a.p;\nf(g(), $t0);\nreturn;\n"
	if got != want {
		t.Fatalf("output:\n%s\nwant:\n%s", got, want)
	}
}

func TestInlineMovableTempsRefusesReceiverAndTargetUses(t *testing.T) {
	// Replacing a callee variable with obj.p would turn f() into obj.p().
	call := []Stmt{
		&Let{Name: "$t0", Decl: true, Value: &Prop{Obj: varExpr("obj"), Name: "p"}},
		&ExprStmt{Value: &Call{Callee: varExpr("$t0")}},
		&Return{},
	}
	before := StmtsToString(call)
	if got := StmtsToString(inlineMovableTemps(call)); got != before {
		t.Fatalf("callee receiver use inlined:\n%s", got)
	}

	// Replacing an assignment target could produce invalid object-literal syntax.
	assign := []Stmt{
		&Let{Name: "$t0", Decl: true, Value: &ObjectLit{}},
		optPropStmt("$t0", "a", intExpr(1)),
		&Return{Value: varExpr("$t0")},
	}
	before = StmtsToString(assign)
	if got := StmtsToString(inlineMovableTemps(assign)); got != before {
		t.Fatalf("assignment target use inlined:\n%s", got)
	}
}

func TestInlineMovableTempsStopsAtControlFlowAndConditionalUse(t *testing.T) {
	// Use only inside an if body (not the next statement's condition).
	body := []Stmt{
		&Let{Name: "$acc0", Decl: true, Value: &Prop{Obj: varExpr("a"), Name: "p"}},
		&If{Cond: varExpr("c"), Then: []Stmt{&Return{Value: varExpr("$acc0")}}},
		&Return{},
	}
	before := StmtsToString(body)
	if got := StmtsToString(inlineMovableTemps(body)); got != before {
		t.Fatalf("control-flow use inlined:\n%s", got)
	}

	// Short-circuit use is conditional; moving the property read there would
	// make it conditional.
	conditional := []Stmt{
		&Let{Name: "$t0", Decl: true, Value: &Prop{Obj: varExpr("a"), Name: "p"}},
		&Return{Value: &Bin{Op: "&&", L: varExpr("c"), R: varExpr("$t0")}},
	}
	before = StmtsToString(conditional)
	if got := StmtsToString(inlineMovableTemps(conditional)); got != before {
		t.Fatalf("conditional use inlined:\n%s", got)
	}
}

// TestIROptDropsDeadOrderedWrapperKeepsLiveOperandRead checks that an unused
// duplicate comparison wrapper no longer forces the shared ordered property
// read to be materialized.
func TestIROptDropsDeadOrderedWrapperKeepsLiveOperandRead(t *testing.T) {
	d := newTestDctx()
	meth := newIRMethod(d.f, d.m)

	obj := irTestConst(meth, varExpr("obj"))
	prop := meth.append(irOpProp, nil)
	prop.name = "p"
	prop.use(obj)
	pv := meth.newValue()
	pv.ordered = true
	prop.setResult(pv)

	dead := meth.append(irOpBin, nil)
	dead.name = "==="
	dead.use(pv)
	dead.use(irTestConst(meth, stringExpr("x")))
	dv := meth.newValue()
	dv.ordered = true
	dead.setResult(dv)

	live := meth.append(irOpBin, nil)
	live.name = "!=="
	live.use(pv)
	live.use(irTestConst(meth, stringExpr("x")))
	lv := meth.newValue()
	lv.ordered = true
	live.setResult(lv)

	ret := meth.append(irOpReturn, nil)
	ret.effect = true
	ret.use(lv)

	irOptimize(meth)

	if dv.Def != nil {
		t.Fatal("dead ordered wrapper survived optimization")
	}
	if !strings.Contains(StmtsToString(mustEmitIR(t, d, meth)), `obj.p !== "x"`) {
		t.Fatalf("live comparison did not inline the shared read")
	}
}

// TestIROptKeepsDeadOrderedWrapperWhenOperandWouldBeLost keeps a dead ordered
// wrapper when its ordered operand is not evaluated by any other surviving
// instruction, because removing it could drop the observable read.
func TestIROptKeepsDeadOrderedWrapperWhenOperandWouldBeLost(t *testing.T) {
	d := newTestDctx()
	meth := newIRMethod(d.f, d.m)

	obj := irTestConst(meth, varExpr("obj"))
	prop := meth.append(irOpProp, nil)
	prop.name = "p"
	prop.use(obj)
	pv := meth.newValue()
	pv.ordered = true
	prop.setResult(pv)

	call := meth.append(irOpCall, nil)
	call.effect = true
	call.use(irTestConst(meth, varExpr("f")))

	dead := meth.append(irOpBin, nil)
	dead.name = "==="
	dead.use(pv)
	dead.use(irTestConst(meth, intExpr(1)))
	dv := meth.newValue()
	dv.ordered = true
	dead.setResult(dv)

	ret := meth.append(irOpReturn, nil)
	ret.effect = true

	irOptimize(meth)

	if dv.Def == nil {
		t.Fatal("dead ordered wrapper dropped its only ordered operand evaluation")
	}
}

func mustEmitIR(t *testing.T, d *dctx, meth *irMethod) []Stmt {
	t.Helper()
	if !emitIR(d, meth) {
		t.Fatal("emitIR failed")
	}
	return d.stmts
}
