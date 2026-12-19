package decomp

import (
	"os"
	"strings"
	"testing"

	"github.com/elnx/abdec/internal/abc"
)

func irOpenFixture(t *testing.T, path string) *abc.File {
	t.Helper()
	data, err := os.ReadFile(path)
	if err != nil {
		t.Fatal(err)
	}
	f, err := abc.Open(data)
	if err != nil {
		t.Fatal(err)
	}
	return f
}

func irFixtureMethod(t *testing.T, f *abc.File, name string) *abc.Method {
	t.Helper()
	for _, c := range f.Classes {
		for _, m := range c.Methods {
			if m.Name == name {
				return m
			}
		}
	}
	t.Fatalf("method %s not found", name)
	return nil
}

func TestIRStraightLineArithmetic(t *testing.T) {
	f := irOpenFixture(t, "../../testdata/temp_reduce.abc")
	m := irFixtureMethod(t, f, "#*#pureChain")
	d, ok := decompileIR(f, m)
	if !ok {
		reason, _ := irSupportReason(f, m)
		t.Fatalf("decompileIR rejected pureChain: %s", reason)
	}
	if got, want := StmtsToString(d.stmts), "return (a3 + 1) * 2;\n"; got != want {
		t.Fatalf("output:\n%s\nwant:\n%s", got, want)
	}
	if len(d.decls) != 0 {
		t.Fatalf("unexpected declarations: %v", d.decls)
	}
	if d.tempN != 0 {
		t.Fatalf("pure chain allocated %d temporaries", d.tempN)
	}
}

func TestIRPropertyOrderAndRegisterReuse(t *testing.T) {
	f := irOpenFixture(t, "../../testdata/sendable_ops.abc")
	m := irFixtureMethod(t, f, "#~@0>#sum")
	d, ok := decompileIR(f, m)
	if !ok {
		reason, _ := irSupportReason(f, m)
		t.Fatalf("decompileIR rejected sum: %s", reason)
	}
	if got, want := StmtsToString(d.stmts), "return a2.x + a2.y;\n"; got != want {
		t.Fatalf("output:\n%s\nwant:\n%s", got, want)
	}

	// Lift the same method again and inspect the register-copy values. The
	// bytecode writes v5 twice; each write must be a distinct IR value instead
	// of one shared v5 node.
	liftCtx := newDctx(f, m)
	meth, ok := liftIR(liftCtx)
	if !ok {
		t.Fatal("liftIR failed")
	}
	var copies []*irInsn
	for _, v := range meth.Values {
		if v.Def != nil && v.Def.op == irOpCopy && v.Def.reg == 5 {
			copies = append(copies, v.Def)
		}
	}
	if len(copies) < 2 {
		t.Fatalf("expected at least two writes to v5, got %d", len(copies))
	}
	seen := map[irValueID]bool{}
	for _, in := range copies {
		if in.result == nil || in.result.Def != in {
			t.Fatalf("copy instruction has no def link: %+v", in)
		}
		if seen[in.result.ID] {
			t.Fatalf("register v5 reuse shares value %d", in.result.ID)
		}
		seen[in.result.ID] = true
		if len(in.args) != 1 || len(in.args[0].Uses) == 0 {
			t.Fatalf("copy instruction does not link its source: %+v", in)
		}
	}
}

func TestIRRejectsControlFlowAndFeatures(t *testing.T) {
	cases := []struct {
		path, method string
	}{
		{"../../testdata/flow_fallback.abc", "#*#switchLoop"},   // switch dispatch / opaque region
		{"../../testdata/finally_probe.abc", "#*#cleanupProbe"}, // finalizer control flow
		{"../../testdata/temp_reduce.abc", "#*#awaitUse"},       // async
		{"../../testdata/sendable_ops.abc", "func_main_0"},      // sendable runtime
		{"../../testdata/control_flow.abc", "#*#pick"},          // unreachable block
		{"../../testdata/short_circuit.abc", "#*#andIf"},        // no join, opaque region
	}
	for _, tc := range cases {
		t.Run(tc.method, func(t *testing.T) {
			f := irOpenFixture(t, tc.path)
			m := irFixtureMethod(t, f, tc.method)
			d, ok := decompileIR(f, m)
			if ok || d != nil {
				t.Fatalf("decompileIR accepted %s", tc.method)
			}
			if reason, ok := irSupportReason(f, m); ok || reason == "" {
				t.Fatalf("support reason = %q, ok = %v", reason, ok)
			}
		})
	}
}

func TestIRSupportCheckWhitelist(t *testing.T) {
	cases := []struct {
		mnemonic string
		want     bool
	}{
		{"jmp", true},
		{"jnez", true},
		{"jeqz", true},
		{"jstricteqz", true},
		{"jstricteqnull", false}, // not modeled by d.branchCond
		{"deprecated.jmp", true},
		{"deprecated.callarg1", false},
		{"deprecated.ldobjbyname", true},
		{"callruntime.ldlazymodulevar", true},
		{"callruntime.newsendableenv", false},
		{"callruntime.istrue", true},
		{"throw.undefinedifholewithname", true},
		{"defineclasswithbuffer", true},
		{"newlexenv", true},
		{"newlexenvwithname", true},
		{"poplexenv", true},
		{"ldlexvar", true},
		{"stlexvar", true},
		{"wide.newlexenv", true},
		{"wide.ldlexvar", true},
		{"deprecated.poplexenv", true},
		{"deprecated.stlexvar", true},
	}
	for _, tc := range cases {
		if got := irSupportedMnemonic(tc.mnemonic); got != tc.want {
			t.Errorf("irSupportedMnemonic(%q) = %v, want %v", tc.mnemonic, got, tc.want)
		}
	}
}

func TestIRMethodReferencesStayEntities(t *testing.T) {
	f := irOpenFixture(t, "../../testdata/temp_reduce.abc")
	m := irFixtureMethod(t, f, "func_main_0")
	if !irSupports(f, m) {
		reason, _ := irSupportReason(f, m)
		t.Fatalf("func_main_0 rejected: %s", reason)
	}
	want := map[string]bool{}
	for _, c := range f.Classes {
		for _, method := range c.Methods {
			if method.Name != "" {
				want[sanitizeMember(method.Name)] = true
			}
		}
	}
	d := newDctx(f, m)
	meth, ok := liftIR(d)
	if !ok {
		t.Fatal("liftIR failed")
	}
	e := &irEmitter{d: d, meth: meth}
	refs := 0
	for _, v := range meth.Values {
		if v.Def == nil || v.Def.op != irOpMethod {
			continue
		}
		refs++
		ent := v.Def.entity
		if ent == nil || ent.kind != irEntityMethod || ent.method == nil {
			t.Fatalf("method reference lost its entity: %+v", v.Def)
		}
		if v.Def.name != "" || v.Def.expr != nil {
			t.Fatalf("method reference was resolved at lift time: %+v", v.Def)
		}
		name := d.methodRefName(ent.method)
		if !want[name] {
			t.Fatalf("method reference resolved to %q", name)
		}
		// A reference parsed again from the same method id must use the same
		// rendered definition name.
		clone := *ent.method
		if got := d.methodRefName(&clone); got != name {
			t.Fatalf("re-parsed method id resolves to %q, want %q", got, name)
		}
		if got, wantStmt := StmtsToString([]Stmt{&Return{Value: e.expr(v)}}), "return "+name+";\n"; got != wantStmt {
			t.Fatalf("reference rendered as:\n%s\nwant:\n%s", got, wantStmt)
		}
		if v.Def.src == nil || baseMnemonic(v.Def.src.Insn.Mnemonic) != "definefunc" {
			t.Fatalf("method reference lost its source instruction: %+v", v.Def.src)
		}
	}
	if refs == 0 {
		t.Fatal("no method references lifted")
	}
}

// TestIREntityFallbacks covers the safe names used when an entity has no parsed
// declaration, plus the explicit field/class node kinds.
func TestIREntityFallbacks(t *testing.T) {
	d := newTestDctx()
	meth := newIRMethod(d.f, d.m)
	e := &irEmitter{d: d, meth: meth}

	render := func(op string, ent *irEntity, name string) string {
		in := meth.append(op, nil)
		in.entity = ent
		in.name = name
		v := meth.newValue()
		in.setResult(v)
		return StmtsToString([]Stmt{&Return{Value: e.expr(v)}})
	}

	if got := render(irOpClass, irClassEntity(&abc.Class{Name: "Widget"}, ""), ""); got != "return Widget;\n" {
		t.Fatalf("class entity rendered as %q", got)
	}
	if got := render(irOpClass, &irEntity{kind: irEntityClass}, ""); got != "return $class;\n" {
		t.Fatalf("unknown class entity rendered as %q", got)
	}
	if got := render(irOpMethod, irMethodEntity(&abc.Method{ID: 0x99, Name: "lost"}), ""); got != "return lost;\n" {
		t.Fatalf("method entity with unknown class rendered as %q", got)
	}
	if got := render(irOpField, irFieldEntity(&abc.Field{Name: "count"}), ""); got != "return count;\n" {
		t.Fatalf("field entity rendered as %q", got)
	}
	if got := render(irOpMethod, nil, "$func"); got != "return $func;\n" {
		t.Fatalf("unresolved method fallback rendered as %q", got)
	}
}

// irTestConst appends a synthetic constant value to meth.
func irTestConst(meth *irMethod, e Expr) *irValue {
	in := meth.append(irOpConst, nil)
	in.expr = e
	v := meth.newValue()
	in.setResult(v)
	return v
}

func TestIRMaterializesPropertyReadBeforeLaterCall(t *testing.T) {
	d := newTestDctx()
	meth := newIRMethod(d.f, d.m)

	obj := irTestConst(meth, varExpr("obj"))
	prop := meth.append(irOpProp, nil)
	prop.name = "p"
	prop.use(obj)
	pv := meth.newValue()
	pv.ordered = true
	prop.setResult(pv)

	callee := irTestConst(meth, varExpr("f"))
	call := meth.append(irOpCall, nil)
	call.effect = true
	call.use(callee)
	cv := meth.newValue()
	call.setResult(cv)

	ret := meth.append(irOpReturn, nil)
	ret.effect = true
	ret.use(pv)

	if !emitIR(d, meth) {
		t.Fatal("emitIR failed")
	}
	got := StmtsToString(d.stmts)
	want := "let $t0 = obj.p;\nf();\nreturn $t0;\n"
	if got != want {
		t.Fatalf("output:\n%s\nwant:\n%s", got, want)
	}
}

func TestIRObjectIdentityMaterializedOnReuse(t *testing.T) {
	d := newTestDctx()
	meth := newIRMethod(d.f, d.m)

	objInsn := meth.append(irOpObject, nil)
	objInsn.expr = &ObjectLit{Fields: []ObjectField{{Key: "a", Value: intExpr(1)}}}
	obj := meth.newValue()
	obj.identity = true
	objInsn.setResult(obj)

	for _, value := range []int64{2, 3} {
		store := meth.append(irOpStoreProp, nil)
		store.effect = true
		store.name = "a"
		store.use(obj)
		store.use(irTestConst(meth, intExpr(value)))
	}

	if !emitIR(d, meth) {
		t.Fatal("emitIR failed")
	}
	got := StmtsToString(d.stmts)
	want := "let $t0 = { a: 1 };\n$t0.a = 2;\n$t0.a = 3;\n"
	if got != want {
		t.Fatalf("output:\n%s\nwant:\n%s", got, want)
	}
}

func TestIRCallThisRendering(t *testing.T) {
	d := newTestDctx()
	meth := newIRMethod(d.f, d.m)

	callee := irTestConst(meth, varExpr("f"))
	recv := irTestConst(meth, varExpr("this"))
	arg := irTestConst(meth, intExpr(1))
	call := meth.append(irOpCall, nil)
	call.effect = true
	call.use(callee)
	call.recv = recv
	call.recordUse(recv)
	call.use(arg)
	cv := meth.newValue()
	call.setResult(cv)
	ret := meth.append(irOpReturn, nil)
	ret.effect = true
	ret.use(cv)

	if !emitIR(d, meth) {
		t.Fatal("emitIR failed")
	}
	got := StmtsToString(d.stmts)
	if !strings.Contains(got, "f.call(this, 1)") {
		t.Fatalf("callthis receiver was lost:\n%s", got)
	}
}

func TestIRCallWithReceiverFoldsProperty(t *testing.T) {
	d := newTestDctx()
	meth := newIRMethod(d.f, d.m)
	recv := irTestConst(meth, varExpr("obj"))
	prop := meth.append(irOpProp, nil)
	prop.name = "run"
	prop.use(recv)
	pv := meth.newValue()
	pv.ordered = true
	prop.setResult(pv)
	arg := irTestConst(meth, intExpr(1))
	l := &irLifter{d: d, meth: meth}

	// A property read on the call receiver folds back to obj.run(1) instead
	// of materializing a method reference and emitting tmp.call(obj, 1).
	got := l.callWithReceiver(pv, []*irValue{arg}, recv)
	if got == nil || got.Def == nil || got.Def.op != irOpCall || got.Def.name != "run" ||
		got.Def.recv != recv || len(got.Def.args) != 1 {
		t.Fatalf("direct property call did not fold: %+v", got)
	}
	// Copy chains introduced by register writes must fold as well.
	copyIn := meth.append(irOpCopy, nil)
	copyIn.use(pv)
	cv := meth.newValue()
	copyIn.setResult(cv)
	gotCopy := l.callWithReceiver(cv, []*irValue{arg}, recv)
	if gotCopy == nil || gotCopy.Def == nil || gotCopy.Def.name != "run" {
		t.Fatalf("copied property call did not fold: %+v", gotCopy)
	}
	// An unrelated receiver must keep the generic f.call(recv, ...) shape.
	other := irTestConst(meth, varExpr("other"))
	generic := l.callWithReceiver(pv, []*irValue{arg}, other)
	if generic == nil || generic.Def == nil || generic.Def.op != irOpCall || generic.Def.name != "" {
		t.Fatalf("unrelated receiver was folded incorrectly: %+v", generic)
	}
}

// TestIRBackendIntegration checks the Method switch, not just decompileIR:
// a supported method goes through the IR backend by default and through the
// legacy emitter when ABDEC_IR=0.
func TestIRBackendIntegration(t *testing.T) {
	f := irOpenFixture(t, "../../testdata/temp_reduce.abc")
	m := irFixtureMethod(t, f, "#*#pureChain")

	t.Setenv("ABDEC_IR", "0")
	res, err := Method(f, m)
	if err != nil {
		t.Fatalf("legacy Method: %v", err)
	}
	if res.IR {
		t.Fatal("legacy backend reported IR")
	}

	t.Setenv("ABDEC_IR", "1")
	res, err = Method(f, m)
	if err != nil {
		t.Fatalf("IR Method: %v", err)
	}
	if !res.IR {
		t.Fatal("IR-capable method used the legacy emitter")
	}
	if got, want := StmtsToString(res.Stmts), "return (a3 + 1) * 2;\n"; got != want {
		t.Fatalf("IR output:\n%s\nwant:\n%s", got, want)
	}
}

// TestIRBuildStatsCountsBackend verifies the migration coverage counter used
// by the CLI report. It must never exceed the rendered method count.
func TestIRBuildStatsCountsBackend(t *testing.T) {
	t.Setenv("ABDEC_IR", "1")
	f := irOpenFixture(t, "../../testdata/temp_reduce.abc")
	_, stats, _ := BuildProjectWithWorkers(f, "temp_reduce.abc", "entry", 1)
	if stats.Methods == 0 {
		t.Fatal("fixture rendered no methods")
	}
	if stats.IRMethods == 0 {
		t.Fatalf("no method used the IR backend: %+v", stats)
	}
	if stats.IRMethods > stats.Methods {
		t.Fatalf("IR methods %d exceed methods %d", stats.IRMethods, stats.Methods)
	}
}

// TestIRDiamondBranch covers an if/else with a register Phi at the join. The
// fallthrough arm writes the joined register; the taken edge lands on the join
// and already holds the source-level value, so its Phi write is elided.
func TestIRDiamondBranch(t *testing.T) {
	f := irOpenFixture(t, "../../testdata/temp_reduce.abc")
	m := irFixtureMethod(t, f, "#*#diamond")
	d, ok := decompileIR(f, m)
	if !ok {
		reason, _ := irSupportReason(f, m)
		t.Fatalf("decompileIR rejected diamond: %s", reason)
	}
	want := "if (!a3) {\n  a4 = 1;\n}\nreturn a4;\n"
	if got := StmtsToString(d.stmts); got != want {
		t.Fatalf("output:\n%s\nwant:\n%s", got, want)
	}
	decls, _ := d.resultDecls()
	if len(decls) != 0 {
		t.Fatalf("unexpected declarations: %v", decls)
	}

	liftCtx := newDctx(f, m)
	meth, ok := liftIR(liftCtx)
	if !ok {
		t.Fatal("liftIR failed")
	}
	join := meth.Blocks[2]
	if len(join.Phis) != 1 {
		t.Fatalf("join Phis = %d, want 1", len(join.Phis))
	}
	phi := join.Phis[0]
	if phi.Acc || phi.Reg != 5 {
		t.Fatalf("unexpected Phi: acc=%v reg=%d", phi.Acc, phi.Reg)
	}
	if len(phi.Incoming) != 2 || len(join.Pred) != 2 {
		t.Fatalf("Phi incoming %d, preds %d", len(phi.Incoming), len(join.Pred))
	}

	res, err := Method(f, m)
	if err != nil {
		t.Fatal(err)
	}
	if !res.IR {
		t.Fatal("diamond did not use the IR backend")
	}
	if got := StmtsToString(res.Stmts); got != want {
		t.Fatalf("post-pass output:\n%s\nwant:\n%s", got, want)
	}
}

// TestIRSeedDoesNotDuplicateOrderedCondition verifies a conditional Phi seed
// is not emitted when the condition is an ordered field read: duplicating the
// read in a seed would evaluate a getter twice unless a later fold removes it.
func TestIRSeedDoesNotDuplicateOrderedCondition(t *testing.T) {
	d := newTestDctx()
	meth := newIRMethod(d.f, d.m)
	condInsn := &irInsn{index: meth.nextInsn, op: irOpConst, expr: &Prop{Obj: varExpr("this"), Name: "ready"}}
	meth.nextInsn++
	cond := meth.newValue()
	condInsn.setResult(cond)
	head := &irBlock{Index: 0, Cond: cond, Target: 2}

	phi := &irPhi{Acc: true}
	phi.Result = meth.newValue()
	phi.Result.name = "$acc0"
	phi.Result.hasName = true
	r := &region{kind: regionIf}
	d.need["$acc0"] = true
	e := &irEmitter{
		d: d, meth: meth,
		seedFor:  map[*region]*irPhi{r: phi},
		seedDone: map[*irPhi]bool{},
	}
	e.emitSeed(r, head)
	if len(d.stmts) != 0 || e.seedDone[phi] || !d.need["$acc0"] {
		t.Fatalf("ordered condition was duplicated into a seed: stmts=%s done=%v need=%v",
			StmtsToString(d.stmts), e.seedDone[phi], d.need)
	}
}

// TestIRPhiMergeAccumulator covers an accumulator Phi. The merged value is a
// compiler accumulator temporary declared by the pre-branch seed binding, and
// the short-circuit post pass still recognizes the shape.
func TestIRPhiMergeAccumulator(t *testing.T) {
	f := irOpenFixture(t, "../../testdata/short_circuit.abc")
	m := irFixtureMethod(t, f, "#*#andRet")
	d, ok := decompileIR(f, m)
	if !ok {
		reason, _ := irSupportReason(f, m)
		t.Fatalf("decompileIR rejected andRet: %s", reason)
	}
	want := "let $acc0 = !a3;\nif (!a3) {\n  $acc0 = a3;\n} else {\n  $acc0 = a4;\n}\nreturn $acc0;\n"
	if got := StmtsToString(d.stmts); got != want {
		t.Fatalf("output:\n%s\nwant:\n%s", got, want)
	}
	if len(d.need) != 0 {
		t.Fatalf("seed binding did not declare the accumulator Phi: need=%v", d.need)
	}

	liftCtx := newDctx(f, m)
	meth, ok := liftIR(liftCtx)
	if !ok {
		t.Fatal("liftIR failed")
	}
	join := meth.Blocks[3]
	if len(join.Phis) != 1 || !join.Phis[0].Acc {
		t.Fatalf("join Phis = %+v, want one accumulator Phi", join.Phis)
	}

	res, err := Method(f, m)
	if err != nil {
		t.Fatal(err)
	}
	if got, want := StmtsToString(res.Stmts), "return a3 && a4;\n"; got != want {
		t.Fatalf("post-pass output:\n%s\nwant:\n%s", got, want)
	}
}

// TestIREarlyReturnGuard covers a guard whose fallthrough arm returns: the
// guard keeps its shape and the merged register stays declared at entry.
func TestIREarlyReturnGuard(t *testing.T) {
	f := irOpenFixture(t, "../../testdata/temp_reduce.abc")
	m := irFixtureMethod(t, f, "#*#accCond")
	d, ok := decompileIR(f, m)
	if !ok {
		reason, _ := irSupportReason(f, m)
		t.Fatalf("decompileIR rejected accCond: %s", reason)
	}
	want := "if (!!a3) {\n  v0 = false;\n} else {\n  v0 = true;\n}\nif (v0) {\n  return 1;\n}\nreturn v0;\n"
	if got := StmtsToString(d.stmts); got != want {
		t.Fatalf("output:\n%s\nwant:\n%s", got, want)
	}
	decls, _ := d.resultDecls()
	if len(decls) != 1 || decls[0] != "v0" {
		t.Fatalf("declarations = %v, want [v0]", decls)
	}
}

// irTestConst appends a synthetic constant instruction to block b.
func irTestBlockConst(meth *irMethod, b *irBlock, e Expr) *irValue {
	in := &irInsn{index: meth.nextInsn, op: irOpConst, expr: e}
	meth.nextInsn++
	v := meth.newValue()
	in.setResult(v)
	b.Insns = append(b.Insns, in)
	return v
}

// irTestBlock appends a fresh block to meth.
func irTestBlock(meth *irMethod, index int) *irBlock {
	b := &irBlock{Index: index}
	meth.Blocks = append(meth.Blocks, b)
	return b
}

// irTestEdge wires one CFG edge, keeping successor and predecessor order.
func irTestEdge(from, to *irBlock) {
	from.Succ = append(from.Succ, to)
	to.Pred = append(to.Pred, from)
}

// irTestRegionCtx returns a context whose cfg length matches n synthetic
// blocks, so emitIR walks the supplied region tree.
func irTestRegionCtx(n int, root *region) *dctx {
	d := newTestDctx()
	d.cfg = &cfg{blocks: make([]*block, n)}
	d.regions = root
	return d
}

// TestIRNestedIfsSynthetic covers nested conditionals that share a join. Both
// arms and the nested join write the same merged register; the declaration is
// hoisted by resultDecls and no name is declared inside a branch.
func TestIRNestedIfsSynthetic(t *testing.T) {
	d := irTestRegionCtx(6, nil)
	meth := newIRMethod(d.f, d.m)
	meth.Blocks = nil
	b0 := irTestBlock(meth, 0)
	b1 := irTestBlock(meth, 1)
	b2 := irTestBlock(meth, 2)
	b3 := irTestBlock(meth, 3)
	b4 := irTestBlock(meth, 4)
	b5 := irTestBlock(meth, 5)

	c1 := irTestBlockConst(meth, b0, varExpr("c1"))
	b0.Cond = c1
	b0.Target = 2
	c2 := irTestBlockConst(meth, b2, varExpr("c2"))
	b2.Cond = c2
	b2.Target = 4

	v1 := irTestBlockConst(meth, b1, intExpr(1))
	v2 := irTestBlockConst(meth, b3, intExpr(2))
	v3 := irTestBlockConst(meth, b4, intExpr(3))

	irTestEdge(b0, b2)
	irTestEdge(b0, b1)
	irTestEdge(b2, b4)
	irTestEdge(b2, b3)
	irTestEdge(b1, b5)
	irTestEdge(b3, b5)
	irTestEdge(b4, b5)

	phiValue := meth.newValue()
	b5.Phis = append(b5.Phis, &irPhi{
		Result:   phiValue,
		Incoming: []*irValue{v1, v2, v3},
		Reg:      2,
	})
	meth.phiUse([]*irValue{v1, v2, v3})
	ret := &irInsn{index: meth.nextInsn, op: irOpReturn, effect: true}
	meth.nextInsn++
	ret.use(phiValue)
	b5.Insns = append(b5.Insns, ret)

	inner := &region{
		kind: regionIf, lo: 2, hi: 5, cond: 2, join: 5,
		head: &region{kind: regionBlock, lo: 2, hi: 3},
		then: &region{kind: regionBlock, lo: 4, hi: 5},
		els:  &region{kind: regionBlock, lo: 3, hi: 4},
	}
	outer := &region{
		kind: regionIf, lo: 0, hi: 5, cond: 0, join: 5,
		head: &region{kind: regionBlock, lo: 0, hi: 1},
		then: inner,
		els:  &region{kind: regionBlock, lo: 1, hi: 2},
	}
	root := &region{
		kind: regionSeq, lo: 0, hi: 6,
		children: []*region{outer, {kind: regionBlock, lo: 5, hi: 6}},
	}
	d.regions = root

	if !emitIR(d, meth) {
		t.Fatal("emitIR failed")
	}
	want := "if (c1) {\n" +
		"  if (c2) {\n    v2 = 3;\n  } else {\n    v2 = 2;\n  }\n" +
		"} else {\n  v2 = 1;\n}\nreturn v2;\n"
	if got := StmtsToString(d.stmts); got != want {
		t.Fatalf("output:\n%s\nwant:\n%s", got, want)
	}
	decls, _ := d.resultDecls()
	if len(decls) != 1 || decls[0] != "v2" {
		t.Fatalf("declarations = %v, want [v2]", decls)
	}
	// The Phi variable must not be let-bound inside the branch.
	if strings.Contains(StmtsToString(d.stmts), "let v2") {
		t.Fatalf("Phi variable declared inside the body:\n%s", StmtsToString(d.stmts))
	}
}

// TestIRBranchScopedTempNotEscaping covers an ordered value that feeds a Phi.
// It is materialized inside its own arm, while the merged register is declared
// at method entry and is the only name visible past the join.
func TestIRBranchScopedTempNotEscaping(t *testing.T) {
	d := irTestRegionCtx(4, nil)
	meth := newIRMethod(d.f, d.m)
	meth.Blocks = nil
	b0 := irTestBlock(meth, 0)
	b1 := irTestBlock(meth, 1)
	b2 := irTestBlock(meth, 2)
	b3 := irTestBlock(meth, 3)

	cond := irTestBlockConst(meth, b0, varExpr("c"))
	b0.Cond = cond
	b0.Target = 2

	obj := meth.newValue()
	objInsn := &irInsn{index: meth.nextInsn, op: irOpConst, expr: varExpr("obj")}
	meth.nextInsn++
	objInsn.setResult(obj)
	b1.Insns = append(b1.Insns, objInsn)
	prop := &irInsn{index: meth.nextInsn, op: irOpProp, name: "p"}
	meth.nextInsn++
	prop.use(obj)
	propValue := meth.newValue()
	propValue.ordered = true
	prop.setResult(propValue)
	b1.Insns = append(b1.Insns, prop)

	one := irTestBlockConst(meth, b2, intExpr(1))

	irTestEdge(b0, b2)
	irTestEdge(b0, b1)
	irTestEdge(b1, b3)
	irTestEdge(b2, b3)

	phiValue := meth.newValue()
	b3.Phis = append(b3.Phis, &irPhi{
		Result:   phiValue,
		Incoming: []*irValue{propValue, one},
		Reg:      2,
	})
	meth.phiUse([]*irValue{propValue, one})
	ret := &irInsn{index: meth.nextInsn, op: irOpReturn, effect: true}
	meth.nextInsn++
	ret.use(phiValue)
	b3.Insns = append(b3.Insns, ret)

	root := &region{
		kind: regionSeq, lo: 0, hi: 4,
		children: []*region{
			{
				kind: regionIf, lo: 0, hi: 3, cond: 0, join: 3,
				head: &region{kind: regionBlock, lo: 0, hi: 1},
				then: &region{kind: regionBlock, lo: 2, hi: 3},
				els:  &region{kind: regionBlock, lo: 1, hi: 2},
			},
			{kind: regionBlock, lo: 3, hi: 4},
		},
	}
	d.regions = root

	if !emitIR(d, meth) {
		t.Fatal("emitIR failed")
	}
	want := "if (c) {\n  v2 = 1;\n} else {\n  let $t0 = obj.p;\n  v2 = $t0;\n}\nreturn v2;\n"
	if got := StmtsToString(d.stmts); got != want {
		t.Fatalf("output:\n%s\nwant:\n%s", got, want)
	}
	decls, _ := d.resultDecls()
	if len(decls) != 1 || decls[0] != "v2" {
		t.Fatalf("declarations = %v, want only [v2]", decls)
	}
	if _, ok := d.need["$t0"]; ok {
		t.Fatal("branch-scoped temporary escaped into the method declarations")
	}
}

// irTestCopy appends a synthetic register/accumulator copy to meth.
func irTestCopy(meth *irMethod, src *irValue) *irValue {
	in := meth.append(irOpCopy, nil)
	in.use(src)
	v := meth.newValue()
	v.ordered = src.ordered
	in.setResult(v)
	return v
}

// irTestBlockCopy appends a copy instruction to block b.
func irTestBlockCopy(meth *irMethod, b *irBlock, src *irValue) *irValue {
	in := &irInsn{index: meth.nextInsn, op: irOpCopy}
	meth.nextInsn++
	in.use(src)
	v := meth.newValue()
	v.ordered = src.ordered
	in.setResult(v)
	b.Insns = append(b.Insns, in)
	return v
}

// TestIROptCopyChainCollapses exercises copy propagation through a chain and
// verifies the surviving return uses the original value.
func TestIROptCopyChainCollapses(t *testing.T) {
	d := newTestDctx()
	meth := newIRMethod(d.f, d.m)

	base := irTestConst(meth, intExpr(1))
	first := irTestCopy(meth, base)
	second := irTestCopy(meth, first)
	ret := meth.append(irOpReturn, nil)
	ret.effect = true
	ret.use(second)

	irOptimize(meth)

	if first.Def != nil || second.Def != nil {
		t.Fatalf("copy instructions survived: first=%+v second=%+v", first.Def, second.Def)
	}
	if len(ret.args) != 1 || ret.args[0] != base {
		t.Fatalf("return argument = %+v, want base value %d", ret.args, base.ID)
	}
	if len(base.Uses) != 1 || base.Uses[0] != ret {
		t.Fatalf("base uses = %+v, want the return", base.Uses)
	}
	if got, want := len(meth.Blocks[0].Insns), 2; got != want {
		t.Fatalf("block instructions = %d, want %d", got, want)
	}
	if !emitIR(d, meth) {
		t.Fatal("emitIR failed")
	}
	if got, want := StmtsToString(d.stmts), "return 1;\n"; got != want {
		t.Fatalf("output:\n%s\nwant:\n%s", got, want)
	}
}

// TestIROptDeadPureValueRemoved checks that dead arithmetic and its dead
// operands disappear while the live value remains.
func TestIROptDeadPureValueRemoved(t *testing.T) {
	d := newTestDctx()
	meth := newIRMethod(d.f, d.m)

	a := irTestConst(meth, intExpr(1))
	b := irTestConst(meth, intExpr(2))
	add := meth.append(irOpBin, nil)
	add.name = "+"
	add.use(a)
	add.use(b)
	dead := meth.newValue()
	add.setResult(dead)

	live := irTestConst(meth, intExpr(3))
	ret := meth.append(irOpReturn, nil)
	ret.effect = true
	ret.use(live)

	irOptimize(meth)

	if dead.Def != nil {
		t.Fatalf("dead arithmetic survived: %+v", add)
	}
	if a.Def != nil || b.Def != nil {
		t.Fatalf("dead operands survived")
	}
	if len(meth.Blocks[0].Insns) != 2 {
		t.Fatalf("block instructions = %d, want const+return", len(meth.Blocks[0].Insns))
	}
	if len(live.Uses) != 1 || live.Uses[0] != ret {
		t.Fatalf("live value uses = %+v", live.Uses)
	}
}

// TestIROptKeepsEffectsAndOrderedReads verifies calls and property reads are
// never dropped even when their results are unused.
func TestIROptKeepsEffectsAndOrderedReads(t *testing.T) {
	d := newTestDctx()
	meth := newIRMethod(d.f, d.m)

	callee := irTestConst(meth, varExpr("f"))
	call := meth.append(irOpCall, nil)
	call.effect = true
	call.use(callee)
	callValue := meth.newValue()
	call.setResult(callValue)

	obj := irTestConst(meth, varExpr("obj"))
	prop := meth.append(irOpProp, nil)
	prop.name = "p"
	prop.use(obj)
	propValue := meth.newValue()
	propValue.ordered = true
	prop.setResult(propValue)

	ret := meth.append(irOpReturn, nil)
	ret.effect = true

	irOptimize(meth)

	if call.result != callValue || callValue.Def != call {
		t.Fatalf("effectful call was removed")
	}
	if prop.result != propValue || propValue.Def != prop {
		t.Fatalf("ordered property read was removed")
	}
	if callee.Def == nil || obj.Def == nil {
		t.Fatalf("operands of kept instructions were removed")
	}
}

// TestIROptPhiIncomingCopy covers a copy flowing into a Phi: the incoming list
// is rewritten and the copy removed.
func TestIROptPhiIncomingCopy(t *testing.T) {
	d := newTestDctx()
	meth := newIRMethod(d.f, d.m)

	base := irTestConst(meth, intExpr(7))
	copied := irTestCopy(meth, base)
	b := meth.Blocks[0]
	phiValue := meth.newValue()
	phi := &irPhi{Result: phiValue, Incoming: []*irValue{copied, base}, Reg: 2}
	b.Phis = append(b.Phis, phi)
	meth.phiUse(phi.Incoming)
	ret := meth.append(irOpReturn, nil)
	ret.effect = true
	ret.use(phiValue)

	irOptimize(meth)

	if len(phi.Incoming) != 2 || phi.Incoming[0] != base || phi.Incoming[1] != base {
		t.Fatalf("phi incoming = %+v, want both base", phi.Incoming)
	}
	if copied.Def != nil {
		t.Fatalf("incoming copy survived")
	}
	if len(b.Phis) != 1 || b.Phis[0] != phi {
		t.Fatalf("phi was dropped: %+v", b.Phis)
	}
	if len(base.Uses) == 0 {
		t.Fatal("phi incoming use marker was lost")
	}
	for _, u := range base.Uses {
		if u.op != irOpPhi {
			t.Fatalf("unexpected base use %q", u.op)
		}
	}
}

// TestIROptBranchConditionRendersThroughCopy verifies a copied branch condition
// is propagated and the region emitter still renders it.
func TestIROptBranchConditionRendersThroughCopy(t *testing.T) {
	root := &region{
		kind: regionSeq, lo: 0, hi: 4,
		children: []*region{
			{
				kind: regionIf, lo: 0, hi: 3, cond: 0, join: 3,
				head: &region{kind: regionBlock, lo: 0, hi: 1},
				then: &region{kind: regionBlock, lo: 2, hi: 3},
				els:  &region{kind: regionBlock, lo: 1, hi: 2},
			},
			{kind: regionBlock, lo: 3, hi: 4},
		},
	}
	d := irTestRegionCtx(4, root)
	meth := newIRMethod(d.f, d.m)
	meth.Blocks = nil
	b0 := irTestBlock(meth, 0)
	b1 := irTestBlock(meth, 1)
	b2 := irTestBlock(meth, 2)
	b3 := irTestBlock(meth, 3)

	cond := irTestBlockConst(meth, b0, boolExpr(true))
	condCopy := irTestBlockCopy(meth, b0, cond)
	b0.Cond = condCopy
	b0.Target = 2
	irTestEdge(b0, b2)
	irTestEdge(b0, b1)
	irTestEdge(b1, b3)
	irTestEdge(b2, b3)

	value := irTestBlockConst(meth, b3, intExpr(1))
	ret := &irInsn{index: meth.nextInsn, op: irOpReturn, effect: true}
	meth.nextInsn++
	ret.use(value)
	b3.Insns = append(b3.Insns, ret)

	irOptimize(meth)

	if b0.Cond != cond {
		t.Fatalf("branch condition = %+v, want the original value", b0.Cond)
	}
	if condCopy.Def != nil {
		t.Fatal("condition copy survived")
	}
	if !emitIR(d, meth) {
		t.Fatal("emitIR failed")
	}
	if got := StmtsToString(d.stmts); !strings.Contains(got, "if (true)") {
		t.Fatalf("branch condition was lost:\n%s", got)
	}
}

// TestIROptDeadPhiRemoved verifies an unused Phi disappears together with the
// values that only fed it.
func TestIROptDeadPhiRemoved(t *testing.T) {
	d := newTestDctx()
	meth := newIRMethod(d.f, d.m)

	a := irTestConst(meth, intExpr(1))
	b := irTestConst(meth, intExpr(2))
	phiValue := meth.newValue()
	phi := &irPhi{Result: phiValue, Incoming: []*irValue{a, b}, Reg: 3}
	meth.Blocks[0].Phis = append(meth.Blocks[0].Phis, phi)
	meth.phiUse(phi.Incoming)

	ret := meth.append(irOpReturn, nil)
	ret.effect = true

	irOptimize(meth)

	if len(meth.Blocks[0].Phis) != 0 {
		t.Fatalf("dead Phi survived: %+v", meth.Blocks[0].Phis)
	}
	if a.Def != nil || b.Def != nil {
		t.Fatalf("values feeding the dead Phi survived")
	}
	if len(meth.Blocks[0].Insns) != 1 || meth.Blocks[0].Insns[0] != ret {
		t.Fatalf("unexpected surviving instructions: %+v", meth.Blocks[0].Insns)
	}
}

// TestIROptDeadPhiWithOrderedIncomingKept keeps an unused Phi when dropping it
// would drop an observable property read on the predecessor edge.
func TestIROptDeadPhiWithOrderedIncomingKept(t *testing.T) {
	d := newTestDctx()
	meth := newIRMethod(d.f, d.m)

	obj := irTestConst(meth, varExpr("obj"))
	prop := meth.append(irOpProp, nil)
	prop.name = "p"
	prop.use(obj)
	value := meth.newValue()
	value.ordered = true
	prop.setResult(value)

	phiValue := meth.newValue()
	phi := &irPhi{Result: phiValue, Incoming: []*irValue{value}, Reg: 3}
	meth.Blocks[0].Phis = append(meth.Blocks[0].Phis, phi)
	meth.phiUse(phi.Incoming)

	ret := meth.append(irOpReturn, nil)
	ret.effect = true

	irOptimize(meth)

	if len(meth.Blocks[0].Phis) != 1 {
		t.Fatalf("Phi carrying an ordered read was dropped")
	}
	if prop.result != value || value.Def != prop {
		t.Fatalf("ordered read was dropped")
	}
	if len(value.Uses) == 0 {
		t.Fatal("ordered read lost its Phi use marker")
	}
}

// irTestBlockUn appends a unary instruction to block b.
func irTestBlockUn(meth *irMethod, b *irBlock, op string, x *irValue) *irValue {
	in := &irInsn{index: meth.nextInsn, op: irOpUn, name: op}
	meth.nextInsn++
	in.use(x)
	v := meth.newValue()
	in.setResult(v)
	b.Insns = append(b.Insns, in)
	return v
}

// irTestBlockBin appends a binary instruction to block b.
func irTestBlockBin(meth *irMethod, b *irBlock, op string, l, r *irValue) *irValue {
	in := &irInsn{index: meth.nextInsn, op: irOpBin, name: op}
	meth.nextInsn++
	in.use(l)
	in.use(r)
	v := meth.newValue()
	in.setResult(v)
	b.Insns = append(b.Insns, in)
	return v
}

// irTestLoopPhi adds a loop-header Phi to header and returns its result value.
func irTestLoopPhi(meth *irMethod, header *irBlock, reg uint32, incoming []*irValue) *irValue {
	v := meth.newValue()
	header.Phis = append(header.Phis, &irPhi{Result: v, Incoming: incoming, Reg: reg})
	meth.phiUse(incoming)
	return v
}

// irTestReturn appends a return instruction using v (nil returns undefined).
func irTestReturn(meth *irMethod, b *irBlock, v *irValue) {
	in := &irInsn{index: meth.nextInsn, op: irOpReturn, effect: true}
	meth.nextInsn++
	if v != nil {
		in.use(v)
	}
	b.Insns = append(b.Insns, in)
}

// TestIRLoopWhileAndResultAfterLoop builds a cyclic IR with a loop-header Phi,
// a While condition, a backedge update and a return after the loop.
func TestIRLoopWhileAndResultAfterLoop(t *testing.T) {
	d := irTestRegionCtx(4, nil)
	meth := newIRMethod(d.f, d.m)
	meth.Blocks = nil
	b0 := irTestBlock(meth, 0)
	b1 := irTestBlock(meth, 1)
	b2 := irTestBlock(meth, 2)
	b3 := irTestBlock(meth, 3)

	initI := irTestBlockConst(meth, b0, intExpr(0))
	n := irTestBlockConst(meth, b0, varExpr("n"))

	phi := meth.newValue()
	condNeq := irTestBlockBin(meth, b1, "!==", phi, n)
	headCond := irTestBlockUn(meth, b1, "!", condNeq)
	b1.Cond = headCond
	b1.Target = 3

	one := irTestBlockConst(meth, b2, intExpr(1))
	nextI := irTestBlockBin(meth, b2, "+", phi, one)
	irTestReturn(meth, b3, phi)

	b1.Phis = append(b1.Phis, &irPhi{Result: phi, Incoming: []*irValue{initI, nextI}, Reg: 0})
	meth.phiUse([]*irValue{initI, nextI})

	irTestEdge(b0, b1)
	irTestEdge(b1, b3)
	irTestEdge(b1, b2)
	irTestEdge(b2, b1)

	meth.Loops = map[int]*irLoopInfo{
		1: {Header: 1, End: 3, Body: []bool{false, true, true, false}, Backedges: map[int]bool{2: true}},
	}
	loopIf := &region{
		kind: regionIf, lo: 1, hi: 3, cond: 1, join: 3,
		head: &region{kind: regionBlock, lo: 1, hi: 2},
		els:  &region{kind: regionBlock, lo: 2, hi: 3},
	}
	loopNode := &region{kind: regionLoop, lo: 1, hi: 3, loop: &loop{header: 1, latch: 2, end: 3}, body: loopIf}
	root := &region{
		kind: regionSeq, lo: 0, hi: 4,
		children: []*region{
			{kind: regionBlock, lo: 0, hi: 1},
			loopNode,
			{kind: regionBlock, lo: 3, hi: 4},
		},
	}
	d.regions = root

	if !emitIR(d, meth) {
		t.Fatal("emitIR failed")
	}
	want := "let v0 = 0;\n" +
		"while (v0 !== n) {\n  v0 = v0 + 1;\n}\n" +
		"return v0;\n"
	if got := StmtsToString(d.stmts); got != want {
		t.Fatalf("output:\n%s\nwant:\n%s", got, want)
	}
}

// TestIRLoopNested builds two nested loops, each with a header Phi initialized
// inside its enclosing body, and returns the outer induction variable after
// both loops.
func TestIRLoopNested(t *testing.T) {
	d := irTestRegionCtx(7, nil)
	meth := newIRMethod(d.f, d.m)
	meth.Blocks = nil
	b0 := irTestBlock(meth, 0)
	b1 := irTestBlock(meth, 1)
	b2 := irTestBlock(meth, 2)
	b3 := irTestBlock(meth, 3)
	b4 := irTestBlock(meth, 4)
	b5 := irTestBlock(meth, 5)
	b6 := irTestBlock(meth, 6)

	initI := irTestBlockConst(meth, b0, intExpr(0))
	n := irTestBlockConst(meth, b0, varExpr("n"))
	m := irTestBlockConst(meth, b0, varExpr("m"))

	outer := meth.newValue()
	outerHead := irTestBlockUn(meth, b1, "!", irTestBlockBin(meth, b1, "!==", outer, n))
	b1.Cond = outerHead
	b1.Target = 6

	initJ := irTestBlockConst(meth, b2, intExpr(0))

	inner := meth.newValue()
	innerHead := irTestBlockUn(meth, b3, "!", irTestBlockBin(meth, b3, "!==", inner, m))
	b3.Cond = innerHead
	b3.Target = 5

	oneJ := irTestBlockConst(meth, b4, intExpr(1))
	nextJ := irTestBlockBin(meth, b4, "+", inner, oneJ)

	oneI := irTestBlockConst(meth, b5, intExpr(1))
	nextI := irTestBlockBin(meth, b5, "+", outer, oneI)
	irTestReturn(meth, b6, outer)

	b1.Phis = append(b1.Phis, &irPhi{Result: outer, Incoming: []*irValue{initI, nextI}, Reg: 0})
	meth.phiUse([]*irValue{initI, nextI})
	b3.Phis = append(b3.Phis, &irPhi{Result: inner, Incoming: []*irValue{initJ, nextJ}, Reg: 1})
	meth.phiUse([]*irValue{initJ, nextJ})

	irTestEdge(b0, b1)
	irTestEdge(b1, b6)
	irTestEdge(b1, b2)
	irTestEdge(b2, b3)
	irTestEdge(b3, b5)
	irTestEdge(b3, b4)
	irTestEdge(b4, b3)
	irTestEdge(b5, b1)

	meth.Loops = map[int]*irLoopInfo{
		1: {Header: 1, End: 6, Body: []bool{false, true, true, true, true, true, false}, Backedges: map[int]bool{5: true}},
		3: {Header: 3, End: 5, Body: []bool{false, false, false, true, true, false, false}, Backedges: map[int]bool{4: true}},
	}
	innerIf := &region{
		kind: regionIf, lo: 3, hi: 5, cond: 3, join: 5,
		head: &region{kind: regionBlock, lo: 3, hi: 4},
		els:  &region{kind: regionBlock, lo: 4, hi: 5},
	}
	innerLoop := &region{kind: regionLoop, lo: 3, hi: 5, loop: &loop{header: 3, latch: 4, end: 5}, body: innerIf}
	outerBody := &region{
		kind: regionSeq, lo: 2, hi: 6,
		children: []*region{
			{kind: regionBlock, lo: 2, hi: 3},
			innerLoop,
			{kind: regionBlock, lo: 5, hi: 6},
		},
	}
	outerIf := &region{
		kind: regionIf, lo: 1, hi: 6, cond: 1, join: 6,
		head: &region{kind: regionBlock, lo: 1, hi: 2},
		els:  outerBody,
	}
	outerLoop := &region{kind: regionLoop, lo: 1, hi: 6, loop: &loop{header: 1, latch: 5, end: 6}, body: outerIf}
	root := &region{
		kind: regionSeq, lo: 0, hi: 7,
		children: []*region{
			{kind: regionBlock, lo: 0, hi: 1},
			outerLoop,
			{kind: regionBlock, lo: 6, hi: 7},
		},
	}
	d.regions = root

	if !emitIR(d, meth) {
		t.Fatal("emitIR failed")
	}
	want := "let v0 = 0;\n" +
		"while (v0 !== n) {\n" +
		"  let v1 = 0;\n" +
		"  while (v1 !== m) {\n    v1 = v1 + 1;\n  }\n" +
		"  v0 = v0 + 1;\n" +
		"}\n" +
		"return v0;\n"
	if got := StmtsToString(d.stmts); got != want {
		t.Fatalf("output:\n%s\nwant:\n%s", got, want)
	}
}

// TestIRLoopEarlyReturn builds a loop whose body has an early-return guard;
// the exit path returns a constant after the loop.
func TestIRLoopEarlyReturn(t *testing.T) {
	d := irTestRegionCtx(6, nil)
	meth := newIRMethod(d.f, d.m)
	meth.Blocks = nil
	b0 := irTestBlock(meth, 0)
	b1 := irTestBlock(meth, 1)
	b2 := irTestBlock(meth, 2)
	b3 := irTestBlock(meth, 3)
	b4 := irTestBlock(meth, 4)
	b5 := irTestBlock(meth, 5)

	initI := irTestBlockConst(meth, b0, intExpr(0))
	n := irTestBlockConst(meth, b0, varExpr("n"))
	k := irTestBlockConst(meth, b0, varExpr("k"))

	i := meth.newValue()
	b1.Cond = irTestBlockUn(meth, b1, "!", irTestBlockBin(meth, b1, "!==", i, n))
	b1.Target = 5

	// The guard falls through to the terminal return block and jumps to the
	// latch continuation when the early-return condition is false.
	b2.Cond = irTestBlockUn(meth, b2, "!", irTestBlockBin(meth, b2, "===", i, k))
	b2.Target = 4

	irTestReturn(meth, b3, i)
	one := irTestBlockConst(meth, b4, intExpr(1))
	nextI := irTestBlockBin(meth, b4, "+", i, one)
	irTestReturn(meth, b5, irTestBlockConst(meth, b5, intExpr(99)))

	b1.Phis = append(b1.Phis, &irPhi{Result: i, Incoming: []*irValue{initI, nextI}, Reg: 0})
	meth.phiUse([]*irValue{initI, nextI})

	irTestEdge(b0, b1)
	irTestEdge(b1, b5)
	irTestEdge(b1, b2)
	irTestEdge(b2, b4)
	irTestEdge(b2, b3)
	irTestEdge(b4, b1)

	meth.Loops = map[int]*irLoopInfo{
		1: {Header: 1, End: 5, Body: []bool{false, true, true, false, true, false}, Backedges: map[int]bool{4: true}},
	}
	earlyIf := &region{
		kind: regionIf, lo: 2, hi: 4, cond: 2, join: 4,
		head: &region{kind: regionBlock, lo: 2, hi: 3},
		els:  &region{kind: regionBlock, lo: 3, hi: 4},
	}
	bodySeq := &region{
		kind: regionSeq, lo: 2, hi: 5,
		children: []*region{
			earlyIf,
			{kind: regionBlock, lo: 4, hi: 5},
		},
	}
	headIf := &region{
		kind: regionIf, lo: 1, hi: 5, cond: 1, join: 5,
		head: &region{kind: regionBlock, lo: 1, hi: 2},
		els:  bodySeq,
	}
	loopNode := &region{kind: regionLoop, lo: 1, hi: 5, loop: &loop{header: 1, latch: 4, end: 5}, body: headIf}
	root := &region{
		kind: regionSeq, lo: 0, hi: 6,
		children: []*region{
			{kind: regionBlock, lo: 0, hi: 1},
			loopNode,
			{kind: regionBlock, lo: 5, hi: 6},
		},
	}
	d.regions = root

	if !emitIR(d, meth) {
		t.Fatal("emitIR failed")
	}
	want := "let v0 = 0;\n" +
		"while (v0 !== n) {\n" +
		"  if (v0 === k) {\n    return v0;\n  }\n" +
		"  v0 = v0 + 1;\n" +
		"}\n" +
		"return 99;\n"
	if got := StmtsToString(d.stmts); got != want {
		t.Fatalf("output:\n%s\nwant:\n%s", got, want)
	}
}

// TestIRLoopBreakPhiWrite builds a loop whose break edge carries a Phi write to
// the exit join, so the value returned after the loop reflects the last
// iteration on both the normal exit and the break path.
func TestIRLoopBreakPhiWrite(t *testing.T) {
	d := irTestRegionCtx(6, nil)
	meth := newIRMethod(d.f, d.m)
	meth.Blocks = nil
	b0 := irTestBlock(meth, 0)
	b1 := irTestBlock(meth, 1)
	b2 := irTestBlock(meth, 2)
	b3 := irTestBlock(meth, 3)
	b4 := irTestBlock(meth, 4)
	b5 := irTestBlock(meth, 5)

	initI := irTestBlockConst(meth, b0, intExpr(0))
	n := irTestBlockConst(meth, b0, varExpr("n"))
	k := irTestBlockConst(meth, b0, varExpr("k"))

	i := meth.newValue()
	b1.Cond = irTestBlockUn(meth, b1, "!", irTestBlockBin(meth, b1, "!==", i, n))
	b1.Target = 5

	one := irTestBlockConst(meth, b2, intExpr(1))
	nextI := irTestBlockBin(meth, b2, "+", i, one)

	b3.Cond = irTestBlockBin(meth, b3, "===", nextI, k)
	b3.Target = 5

	// b4 is the latch: it only carries the edge back to the loop header.
	retVal := meth.newValue()
	irTestReturn(meth, b5, retVal)

	b1.Phis = append(b1.Phis, &irPhi{Result: i, Incoming: []*irValue{initI, nextI}, Reg: 0})
	meth.phiUse([]*irValue{initI, nextI})
	b5.Phis = append(b5.Phis, &irPhi{Result: retVal, Incoming: []*irValue{i, nextI}, Reg: 0})
	meth.phiUse([]*irValue{i, nextI})

	irTestEdge(b0, b1)
	irTestEdge(b1, b5)
	irTestEdge(b1, b2)
	irTestEdge(b2, b3)
	irTestEdge(b3, b5)
	irTestEdge(b3, b4)
	irTestEdge(b4, b1)

	meth.Loops = map[int]*irLoopInfo{
		1: {Header: 1, End: 5, Body: []bool{false, true, true, true, true, false}, Backedges: map[int]bool{4: true}},
	}
	guardIf := &region{
		kind: regionIf, lo: 3, hi: 5, cond: 3, join: 5,
		head: &region{kind: regionBlock, lo: 3, hi: 4},
		els:  &region{kind: regionBlock, lo: 4, hi: 5},
	}
	bodySeq := &region{
		kind: regionSeq, lo: 2, hi: 5,
		children: []*region{
			{kind: regionBlock, lo: 2, hi: 3},
			guardIf,
		},
	}
	headIf := &region{
		kind: regionIf, lo: 1, hi: 5, cond: 1, join: 5,
		head: &region{kind: regionBlock, lo: 1, hi: 2},
		els:  bodySeq,
	}
	loopNode := &region{kind: regionLoop, lo: 1, hi: 5, loop: &loop{header: 1, latch: 4, end: 5}, body: headIf}
	root := &region{
		kind: regionSeq, lo: 0, hi: 6,
		children: []*region{
			{kind: regionBlock, lo: 0, hi: 1},
			loopNode,
			{kind: regionBlock, lo: 5, hi: 6},
		},
	}
	d.regions = root

	if !emitIR(d, meth) {
		t.Fatal("emitIR failed")
	}
	want := "let v0 = 0;\n" +
		"while (v0 !== n) {\n" +
		"  if (v0 + 1 === k) {\n    v0 = v0 + 1;\n    break;\n  }\n" +
		"  v0 = v0 + 1;\n" +
		"}\n" +
		"return v0;\n"
	if got := StmtsToString(d.stmts); got != want {
		t.Fatalf("output:\n%s\nwant:\n%s", got, want)
	}
}

// TestIRLoopFixtures covers the accepted loop fixtures end to end through the
// Method entry point and checks the loop-header Phi construction and the
// source-level loop shape emitted without the legacy recovery passes.
func TestIRLoopFixtures(t *testing.T) {
	t.Run("repeatA", func(t *testing.T) {
		f := irOpenFixture(t, "../../testdata/repeatA.abc")
		m := irFixtureMethod(t, f, "#*#repeatA")
		res, err := Method(f, m)
		if err != nil {
			t.Fatal(err)
		}
		if !res.IR {
			t.Fatal("repeatA did not use the IR backend")
		}
		want := "let v0: number = 0;\n" +
			"let v1: string = \"\";\n" +
			"for (; v0 < a3; v0 = Number(v0) + 1, v1 = v1 + \"A\") {\n}\n" +
			"return v1;\n"
		if got := StmtsToString(res.Stmts); got != want {
			t.Fatalf("output:\n%s\nwant:\n%s", got, want)
		}
		var loop *For
		for _, s := range res.Stmts {
			if lp, ok := s.(*For); ok {
				loop = lp
			}
		}
		if loop == nil || len(loop.Post) != 2 || !strings.Contains(inlineStmt(loop.Post[1]), "v1") {
			t.Fatalf("repeatA loop shape: %s", StmtsToString(res.Stmts))
		}
		// The header Phi on block 1 merges the preheader and backedge states.
		d := newDctx(f, m)
		meth, ok := liftIR(d)
		if !ok {
			t.Fatal("liftIR failed")
		}
		header := meth.Blocks[1]
		if len(header.Phis) != 2 {
			t.Fatalf("header Phis = %d, want 2", len(header.Phis))
		}
		seenRegs := map[uint32]bool{}
		for _, phi := range header.Phis {
			seenRegs[phi.Reg] = true
			if len(phi.Incoming) != len(header.Pred) {
				t.Fatalf("Phi reg %d incoming %d, preds %d", phi.Reg, len(phi.Incoming), len(header.Pred))
			}
			for i, v := range phi.Incoming {
				if v == nil {
					t.Fatalf("Phi reg %d incoming[%d] is nil", phi.Reg, i)
				}
			}
		}
		if !seenRegs[0] || !seenRegs[1] {
			t.Fatalf("header Phi regs = %v, want 0 and 1", seenRegs)
		}
	})

	t.Run("sum", func(t *testing.T) {
		f := irOpenFixture(t, "../../testdata/control_flow.abc")
		m := irFixtureMethod(t, f, "#*#sum")
		res, err := Method(f, m)
		if err != nil {
			t.Fatal(err)
		}
		if !res.IR {
			t.Fatal("sum did not use the IR backend")
		}
		got := StmtsToString(res.Stmts)
		for _, want := range []string{
			"for (i = 0; i < a4; i = Number(i) + 1) {",
			"s = s + a3[i];",
			"return s;",
		} {
			if !strings.Contains(got, want) {
				t.Fatalf("output missing %q:\n%s", want, got)
			}
		}
		if strings.Contains(got, "while (") {
			t.Fatalf("counting loop was not emitted as for:\n%s", got)
		}
		d := newDctx(f, m)
		meth, ok := liftIR(d)
		if !ok {
			t.Fatal("liftIR failed")
		}
		header := meth.Blocks[1]
		if len(header.Phis) == 0 {
			t.Fatal("loop header has no Phi")
		}
		for _, phi := range header.Phis {
			if len(phi.Incoming) != len(header.Pred) {
				t.Fatalf("Phi reg %d incoming %d, preds %d", phi.Reg, len(phi.Incoming), len(header.Pred))
			}
			for i, v := range phi.Incoming {
				if v == nil {
					t.Fatalf("Phi reg %d incoming[%d] is nil", phi.Reg, i)
				}
			}
		}
	})

	t.Run("labeled", func(t *testing.T) {
		f := irOpenFixture(t, "../../testdata/flow_fallback.abc")
		m := irFixtureMethod(t, f, "#*#labeled")
		res, err := Method(f, m)
		if err != nil {
			t.Fatal(err)
		}
		if !res.IR {
			t.Fatal("labeled did not use the IR backend")
		}
		got := StmtsToString(res.Stmts)
		want := "let v0: number = 0;\n" +
			"while (true) {\n" +
			"  if (a3) {\n    v0 = Number(v0) + 1;\n    continue;\n  }\n" +
			"  if (a4) {\n    break;\n  }\n" +
			"  v0 = Number(v0) - 1;\n" +
			"}\n" +
			"return v0;\n"
		if got != want {
			t.Fatalf("output:\n%s\nwant:\n%s", got, want)
		}
	})
}

// TestIRLoopDeadCarriedPhiPruned verifies a dead loop-carried header Phi is
// removed by irOptimize while the live loop Phi and its backedge update stay.
func TestIRLoopDeadCarriedPhiPruned(t *testing.T) {
	d := irTestRegionCtx(4, nil)
	meth := newIRMethod(d.f, d.m)
	meth.Blocks = nil
	b0 := irTestBlock(meth, 0)
	b1 := irTestBlock(meth, 1)
	b2 := irTestBlock(meth, 2)
	b3 := irTestBlock(meth, 3)

	initI := irTestBlockConst(meth, b0, intExpr(0))
	initDead := irTestBlockConst(meth, b0, intExpr(7))
	n := irTestBlockConst(meth, b0, varExpr("n"))

	live := meth.newValue()
	b1.Cond = irTestBlockUn(meth, b1, "!", irTestBlockBin(meth, b1, "!==", live, n))
	b1.Target = 3

	dead := meth.newValue()
	one := irTestBlockConst(meth, b2, intExpr(1))
	nextLive := irTestBlockBin(meth, b2, "+", live, one)
	nextDead := irTestBlockBin(meth, b2, "+", dead, one)
	irTestReturn(meth, b3, live)

	b1.Phis = append(b1.Phis,
		&irPhi{Result: live, Incoming: []*irValue{initI, nextLive}, Reg: 0},
		&irPhi{Result: dead, Incoming: []*irValue{initDead, nextDead}, Reg: 1},
	)
	meth.phiUse([]*irValue{initI, nextLive})
	meth.phiUse([]*irValue{initDead, nextDead})

	irTestEdge(b0, b1)
	irTestEdge(b1, b3)
	irTestEdge(b1, b2)
	irTestEdge(b2, b1)

	irOptimize(meth)

	if len(b1.Phis) != 1 || b1.Phis[0].Result != live {
		t.Fatalf("surviving header Phis = %+v, want only the live Phi", b1.Phis)
	}
	if nextDead.Def != nil || initDead.Def != nil {
		t.Fatalf("dead loop-carried values survived: init=%v next=%v", initDead.Def, nextDead.Def)
	}
	if live.Def != nil || nextLive.Def == nil {
		t.Fatalf("live loop-carried values were removed")
	}
}

// TestIRLoopInsideIf builds a loop inside the taken arm of an if and checks
// the header-Phi initialization, the arm's else assignment, and the merged
// value visible after the if.
func TestIRLoopInsideIf(t *testing.T) {
	d := irTestRegionCtx(5, nil)
	meth := newIRMethod(d.f, d.m)
	meth.Blocks = nil
	b0 := irTestBlock(meth, 0)
	b1 := irTestBlock(meth, 1)
	b2 := irTestBlock(meth, 2)
	b3 := irTestBlock(meth, 3)
	b4 := irTestBlock(meth, 4)

	c := irTestBlockConst(meth, b0, varExpr("c"))
	b0.Cond = c
	b0.Target = 2

	n := irTestBlockConst(meth, b0, varExpr("n"))
	elseVal := irTestBlockConst(meth, b1, intExpr(5))

	// Argument register 4 renders as a0 and needs no declaration.
	initA := meth.newValue()
	initInsn := &irInsn{index: meth.nextInsn, op: irOpReg, name: "a0"}
	meth.nextInsn++
	initInsn.setResult(initA)

	loopVal := meth.newValue()
	b2.Cond = irTestBlockUn(meth, b2, "!", irTestBlockBin(meth, b2, "!==", loopVal, n))
	b2.Target = 4
	one := irTestBlockConst(meth, b3, intExpr(1))
	nextA := irTestBlockBin(meth, b3, "+", loopVal, one)

	joinVal := meth.newValue()
	irTestReturn(meth, b4, joinVal)

	b2.Phis = append(b2.Phis, &irPhi{Result: loopVal, Incoming: []*irValue{initA, nextA}, Reg: 4})
	meth.phiUse([]*irValue{initA, nextA})
	b4.Phis = append(b4.Phis, &irPhi{Result: joinVal, Incoming: []*irValue{elseVal, loopVal}, Reg: 4})
	meth.phiUse([]*irValue{elseVal, loopVal})

	irTestEdge(b0, b2)
	irTestEdge(b0, b1)
	irTestEdge(b1, b4)
	irTestEdge(b2, b4)
	irTestEdge(b2, b3)
	irTestEdge(b3, b2)

	meth.Loops = map[int]*irLoopInfo{
		2: {Header: 2, End: 4, Body: []bool{false, false, true, true, false, false}, Backedges: map[int]bool{3: true}},
	}
	loopIf := &region{
		kind: regionIf, lo: 2, hi: 4, cond: 2, join: 4,
		head: &region{kind: regionBlock, lo: 2, hi: 3},
		els:  &region{kind: regionBlock, lo: 3, hi: 4},
	}
	loopNode := &region{kind: regionLoop, lo: 2, hi: 4, loop: &loop{header: 2, latch: 3, end: 4}, body: loopIf}
	ifNode := &region{
		kind: regionIf, lo: 0, hi: 4, cond: 0, join: 4,
		head: &region{kind: regionBlock, lo: 0, hi: 1},
		then: loopNode,
		els:  &region{kind: regionBlock, lo: 1, hi: 2},
	}
	root := &region{
		kind: regionSeq, lo: 0, hi: 5,
		children: []*region{
			ifNode,
			{kind: regionBlock, lo: 4, hi: 5},
		},
	}
	d.regions = root

	if !emitIR(d, meth) {
		t.Fatal("emitIR failed")
	}
	want := "if (c) {\n" +
		"  while (a0 !== n) {\n    a0 = a0 + 1;\n  }\n" +
		"} else {\n  a0 = 5;\n}\n" +
		"return a0;\n"
	if got := StmtsToString(d.stmts); got != want {
		t.Fatalf("output:\n%s\nwant:\n%s", got, want)
	}
}

// TestIRLoopFieldConditionKept checks that a loop condition reading an ordered
// field is rendered in the loop header and not hoisted, folded or dropped.
func TestIRLoopFieldConditionKept(t *testing.T) {
	d := irTestRegionCtx(4, nil)
	meth := newIRMethod(d.f, d.m)
	meth.Blocks = nil
	b0 := irTestBlock(meth, 0)
	b1 := irTestBlock(meth, 1)
	b2 := irTestBlock(meth, 2)
	b3 := irTestBlock(meth, 3)

	obj := irTestBlockConst(meth, b0, varExpr("this"))
	prop := &irInsn{index: meth.nextInsn, op: irOpProp, name: "done"}
	meth.nextInsn++
	prop.use(obj)
	pv := meth.newValue()
	pv.ordered = true
	prop.setResult(pv)
	b1.Insns = append(b1.Insns, prop)
	b1.Cond = irTestBlockUn(meth, b1, "!", pv)
	b1.Target = 3

	one := irTestBlockConst(meth, b2, intExpr(1))
	store := &irInsn{index: meth.nextInsn, op: irOpStoreProp, name: "x", effect: true}
	meth.nextInsn++
	store.use(obj)
	store.use(one)
	b2.Insns = append(b2.Insns, store)
	irTestReturn(meth, b3, nil)

	irTestEdge(b0, b1)
	irTestEdge(b1, b3)
	irTestEdge(b1, b2)
	irTestEdge(b2, b1)

	meth.Loops = map[int]*irLoopInfo{
		1: {Header: 1, End: 3, Body: []bool{false, true, true, false}, Backedges: map[int]bool{2: true}},
	}
	loopIf := &region{
		kind: regionIf, lo: 1, hi: 3, cond: 1, join: 3,
		head: &region{kind: regionBlock, lo: 1, hi: 2},
		els:  &region{kind: regionBlock, lo: 2, hi: 3},
	}
	loopNode := &region{kind: regionLoop, lo: 1, hi: 3, loop: &loop{header: 1, latch: 2, end: 3}, body: loopIf}
	root := &region{
		kind: regionSeq, lo: 0, hi: 4,
		children: []*region{
			{kind: regionBlock, lo: 0, hi: 1},
			loopNode,
			{kind: regionBlock, lo: 3, hi: 4},
		},
	}
	d.regions = root

	irOptimize(meth)
	if !emitIR(d, meth) {
		t.Fatal("emitIR failed")
	}
	want := "while (this.done) {\n  this.x = 1;\n}\nreturn;\n"
	if got := StmtsToString(d.stmts); got != want {
		t.Fatalf("output:\n%s\nwant:\n%s", got, want)
	}
}

// TestIRBranchPhiConditionPreserved checks that a branch join Phi feeding a
// second condition stays a variable with both incoming arm assignments instead
// of being folded to one arm or a constant.
func TestIRBranchPhiConditionPreserved(t *testing.T) {
	d := irTestRegionCtx(6, nil)
	meth := newIRMethod(d.f, d.m)
	meth.Blocks = nil
	b0 := irTestBlock(meth, 0)
	b1 := irTestBlock(meth, 1)
	b2 := irTestBlock(meth, 2)
	b3 := irTestBlock(meth, 3)
	b4 := irTestBlock(meth, 4)
	b5 := irTestBlock(meth, 5)

	c := irTestBlockConst(meth, b0, varExpr("c"))
	b0.Cond = c
	b0.Target = 2
	v1 := irTestBlockConst(meth, b1, intExpr(1))
	v2 := irTestBlockConst(meth, b2, intExpr(2))

	phi := meth.newValue()
	b3.Phis = append(b3.Phis, &irPhi{Result: phi, Incoming: []*irValue{v1, v2}, Reg: 4})
	meth.phiUse([]*irValue{v1, v2})
	one := irTestBlockConst(meth, b3, intExpr(1))
	b3.Cond = irTestBlockBin(meth, b3, "===", phi, one)
	b3.Target = 5
	irTestReturn(meth, b4, irTestBlockConst(meth, b4, intExpr(10)))
	irTestReturn(meth, b5, irTestBlockConst(meth, b5, intExpr(20)))

	irTestEdge(b0, b2)
	irTestEdge(b0, b1)
	irTestEdge(b1, b3)
	irTestEdge(b2, b3)
	irTestEdge(b3, b5)
	irTestEdge(b3, b4)

	firstIf := &region{
		kind: regionIf, lo: 0, hi: 3, cond: 0, join: 3,
		head: &region{kind: regionBlock, lo: 0, hi: 1},
		then: &region{kind: regionBlock, lo: 2, hi: 3},
		els:  &region{kind: regionBlock, lo: 1, hi: 2},
	}
	secondIf := &region{
		kind: regionIf, lo: 3, hi: 6, cond: 3, join: 6,
		head: &region{kind: regionBlock, lo: 3, hi: 4},
		then: &region{kind: regionBlock, lo: 5, hi: 6},
		els:  &region{kind: regionBlock, lo: 4, hi: 5},
	}
	root := &region{
		kind: regionSeq, lo: 0, hi: 6,
		children: []*region{firstIf, secondIf},
	}
	d.regions = root

	irOptimize(meth)
	if !emitIR(d, meth) {
		t.Fatal("emitIR failed")
	}
	want := "if (c) {\n  a0 = 2;\n} else {\n  a0 = 1;\n}\n" +
		"if (a0 === 1) {\n  return 20;\n} else {\n  return 10;\n}\n"
	if got := StmtsToString(d.stmts); got != want {
		t.Fatalf("output:\n%s\nwant:\n%s", got, want)
	}
}

// TestIRConditionCallMaterializedOnce verifies an effectful call whose value is
// only observed by a branch condition is materialized into one statement
// instead of being emitted both as an expression statement and inline in the
// condition.
func TestIRConditionCallMaterializedOnce(t *testing.T) {
	d := irTestRegionCtx(4, nil)
	meth := newIRMethod(d.f, d.m)
	meth.Blocks = nil
	b0 := irTestBlock(meth, 0)
	b1 := irTestBlock(meth, 1)
	b2 := irTestBlock(meth, 2)
	b3 := irTestBlock(meth, 3)

	callee := irTestBlockConst(meth, b0, varExpr("f"))
	call := &irInsn{index: meth.nextInsn, op: irOpCall, effect: true}
	meth.nextInsn++
	call.use(callee)
	cv := meth.newValue()
	call.setResult(cv)
	b0.Insns = append(b0.Insns, call)
	b0.Cond = cv
	b0.Target = 2

	v1 := irTestBlockConst(meth, b1, intExpr(1))
	v2 := irTestBlockConst(meth, b2, intExpr(2))
	join := meth.newValue()
	b3.Phis = append(b3.Phis, &irPhi{Result: join, Incoming: []*irValue{v1, v2}, Reg: 0})
	meth.phiUse([]*irValue{v1, v2})
	irTestReturn(meth, b3, join)

	irTestEdge(b0, b1)
	irTestEdge(b0, b2)
	irTestEdge(b1, b3)
	irTestEdge(b2, b3)

	d.regions = &region{
		kind: regionSeq, lo: 0, hi: 4,
		children: []*region{
			{
				kind: regionIf, lo: 0, hi: 3, cond: 0, join: 3,
				head: &region{kind: regionBlock, lo: 0, hi: 1},
				els:  &region{kind: regionBlock, lo: 1, hi: 2},
				then: &region{kind: regionBlock, lo: 2, hi: 3},
			},
			{kind: regionBlock, lo: 3, hi: 4},
		},
	}
	if !emitIR(d, meth) {
		t.Fatal("emitIR failed")
	}
	got := StmtsToString(d.stmts)
	if strings.Count(got, "f()") != 1 {
		t.Fatalf("condition call evaluated more than once:\n%s", got)
	}
	if !strings.Contains(got, "let $t0 = f();") {
		t.Fatalf("condition call was not materialized:\n%s", got)
	}
}
