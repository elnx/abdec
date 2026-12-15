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
	if got, want := StmtsToString(d.stmts), "return 2 * (1 + a3);\n"; got != want {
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
	if got, want := StmtsToString(d.stmts), "return a2.y + a2.x;\n"; got != want {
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
		{"../../testdata/control_flow.abc", "#*#sum"},      // loop
		{"../../testdata/temp_reduce.abc", "#*#diamond"},   // branch
		{"../../testdata/temp_reduce.abc", "#*#awaitUse"},  // async
		{"../../testdata/sendable_ops.abc", "func_main_0"}, // sendable runtime
		{"../../testdata/opcodes_value.abc", "#*#nsUse"},   // lex env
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
		{"jmp", false},
		{"jnez", false},
		{"deprecated.callarg1", false},
		{"deprecated.ldobjbyname", true},
		{"callruntime.ldlazymodulevar", true},
		{"callruntime.newsendableenv", false},
		{"callruntime.istrue", true},
		{"throw.undefinedifholewithname", true},
		{"defineclasswithbuffer", false},
		{"newlexenv", false},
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
	refs := 0
	for _, v := range meth.Values {
		if v.Def == nil || v.Def.op != irOpMethod {
			continue
		}
		refs++
		if v.Def.name == "" || v.Def.name == "$func" || !want[v.Def.name] {
			t.Fatalf("method reference resolved to %q", v.Def.name)
		}
		if v.Def.src == nil || baseMnemonic(v.Def.src.Insn.Mnemonic) != "definefunc" {
			t.Fatalf("method reference lost its source instruction: %+v", v.Def.src)
		}
	}
	if refs == 0 {
		t.Fatal("no method references lifted")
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
