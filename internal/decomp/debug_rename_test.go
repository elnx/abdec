package decomp

import (
	"strings"
	"testing"

	"github.com/elnx/abdec/internal/abc"
)

func newDebugRenameCtx(m *abc.Method, reserved map[string]bool) *dctx {
	return &dctx{
		f:          &abc.File{},
		m:          m,
		env:        &env{reg: map[uint32]Expr{}, lex: [][]Expr{{}}},
		decls:      map[string]bool{},
		need:       map[string]bool{},
		used:       map[uint32]bool{},
		debug:      buildDebugLocals(m, reserved),
		scopeSeq:   1,
		scopeStack: []int{0},
		scopeDecls: map[string][]int{},
	}
}

func TestAdoptDebugNameCallResult(t *testing.T) {
	m := debugMethod(4, 1, nil, local("result", "any", 2, 0, 20))
	d := newDebugRenameCtx(m, nil)
	d.setReg(2, d.call(varExpr("load"), []Expr{intExpr(1)}))
	if got, want := StmtsToString(d.stmts), "let result = load(1);\n"; got != want {
		t.Fatalf("stmts = %q, want %q", got, want)
	}
	if got := exprString(d.env.reg[2]); got != "result" {
		t.Fatalf("env reg = %q, want result", got)
	}
	if !d.decls["result"] {
		t.Fatal("result was not recorded as declared")
	}
}

func TestAdoptDebugNameNewObject(t *testing.T) {
	m := debugMethod(4, 1, nil, local("option", "any", 2, 0, 20))
	d := newDebugRenameCtx(m, nil)
	d.setReg(2, d.newObj(varExpr("MessageOption"), nil))
	if got, want := StmtsToString(d.stmts), "let option = new MessageOption();\n"; got != want {
		t.Fatalf("stmts = %q, want %q", got, want)
	}
}

func TestAdoptDebugNameAwaitResultFollowedByGuard(t *testing.T) {
	m := debugMethod(4, 1, nil, local("result", "any", 2, 0, 20))
	d := newDebugRenameCtx(m, nil)
	d.stmts = []Stmt{
		&Let{Name: "$await0", Value: &Await{X: &Call{Callee: varExpr("fetchOne")}}, Decl: true},
		&If{Cond: &Bin{Op: "==", L: intExpr(1), R: varExpr("$resumeMode")}, Then: []Stmt{&Throw{Value: varExpr("$await0")}}},
	}
	d.decls["$await0"] = true
	d.env.reg[3] = varExpr("$await0") // compiler resume register holds the same result
	d.env.acc = varExpr("$await0")
	d.setReg(2, varExpr("$await0"))
	got := StmtsToString(d.stmts)
	if !strings.Contains(got, "let result = await fetchOne();") || strings.Contains(got, "$await0") {
		t.Fatalf("await result was not renamed across guard:\n%s", got)
	}
	if got, want := exprString(d.env.reg[3]), "result"; got != want {
		t.Fatalf("alias register = %q, want %q", got, want)
	}
}

func TestAdoptDebugNameReusedRegisterSecondRange(t *testing.T) {
	m := debugMethod(4, 1, nil,
		local("data", "any", 2, 0, 10),
		local("e", "any", 2, 10, 20),
	)
	d := newDebugRenameCtx(m, nil)
	d.pc = 0
	d.setReg(2, d.call(varExpr("create"), nil))
	d.pc = 12
	d.setReg(2, d.call(varExpr("recover"), nil))
	got := StmtsToString(d.stmts)
	if !strings.Contains(got, "let data = create();") || !strings.Contains(got, "let e = recover();") {
		t.Fatalf("disjoint debug ranges were not split:\n%s", got)
	}
}

func TestAdoptDebugNameAwaitResult(t *testing.T) {
	m := debugMethod(4, 1, nil, local("value", "any", 2, 0, 20))
	d := newDebugRenameCtx(m, nil)
	d.stmts = []Stmt{&Let{
		Name:  "$await0",
		Value: &Await{X: &Call{Callee: varExpr("fetchOne")}},
		Decl:  true,
	}}
	d.decls["$await0"] = true
	d.env.acc = varExpr("$await0")
	d.setReg(2, varExpr("$await0"))
	if got, want := StmtsToString(d.stmts), "let value = await fetchOne();\n"; got != want {
		t.Fatalf("stmts = %q, want %q", got, want)
	}
	if got := exprString(d.env.acc); got != "value" {
		t.Fatalf("acc = %q, want value", got)
	}
}

func TestAdoptDebugNameBranchMaterialized(t *testing.T) {
	m := debugMethod(4, 1, nil, local("result", "any", 2, 0, 20))
	d := newDebugRenameCtx(m, nil)
	// Branch materialization declares the register before the arms are
	// captured; a call inside an arm must assign to that declaration.
	d.materialize(map[uint32]bool{2: true})
	body := d.capture(func() {
		d.setReg(2, d.call(varExpr("load"), nil))
	})
	got := StmtsToString(d.stmts) + StmtsToString(body)
	want := "let result;\nresult = load();\n"
	if got != want {
		t.Fatalf("stmts = %q, want %q", got, want)
	}
	if strings.Count(got, "let result") != 1 {
		t.Fatalf("result declared more than once:\n%s", got)
	}
}

func TestAdoptDebugNameClosedScopeKeepsTemporary(t *testing.T) {
	m := debugMethod(4, 1, nil, local("result", "any", 2, 0, 20))
	d := newDebugRenameCtx(m, nil)
	d.capture(func() {
		d.setReg(2, d.call(varExpr("first"), nil))
	})
	d.setReg(2, d.call(varExpr("second"), nil))
	got := StmtsToString(d.stmts)
	if !strings.Contains(got, "let $t1 = second();") || strings.Contains(got, "result = second()") {
		t.Fatalf("adopted into a closed declaration scope:\n%s", got)
	}
}

func TestAdoptDebugNameSharedTempKeepsTemporary(t *testing.T) {
	m := debugMethod(5, 1, nil, local("result", "any", 2, 0, 20))
	d := newDebugRenameCtx(m, nil)
	v := d.call(varExpr("load"), nil)
	d.env.reg[3] = v
	d.setReg(2, v)
	got := StmtsToString(d.stmts)
	if !strings.Contains(got, "let $t0 = load();") || strings.Contains(got, "result") {
		t.Fatalf("shared temporary was renamed:\n%s", got)
	}
}

func TestAdoptDebugNameReusedRegisterFallback(t *testing.T) {
	m := debugMethod(4, 1, nil,
		local("data", "any", 2, 0, 10),
		local("e", "any", 2, 10, 20),
	)
	d := newDebugRenameCtx(m, nil)
	d.setReg(2, d.call(varExpr("create"), nil))
	got := StmtsToString(d.stmts)
	if !strings.Contains(got, "let data = create();") {
		t.Fatalf("reused register range was not named:\n%s", got)
	}
}

func TestAdoptDebugNameCollisionsFallback(t *testing.T) {
	cases := []struct {
		name     string
		m        *abc.Method
		reserved map[string]bool
		local    string
	}{
		{
			name:  "parameter",
			m:     debugMethod(4, 1, []string{"result"}, local("result", "any", 2, 0, 10)),
			local: "result",
		},
		{
			name:     "module binding",
			m:        debugMethod(4, 1, nil, local("moduleName", "any", 2, 0, 10)),
			reserved: map[string]bool{"moduleName": true},
			local:    "moduleName",
		},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			d := newDebugRenameCtx(tc.m, tc.reserved)
			d.setReg(2, d.call(varExpr("load"), nil))
			got := StmtsToString(d.stmts)
			if !strings.Contains(got, "let $t0 = load();") {
				t.Fatalf("colliding debug name was emitted:\n%s", got)
			}
			if strings.Contains(got, tc.local) {
				t.Fatalf("colliding name %q appears in output:\n%s", tc.local, got)
			}
		})
	}
}

func TestIRNamedValueFromDebugRegister(t *testing.T) {
	m := debugMethod(4, 1, nil, local("option", "any", 2, 0, 20))
	d := newDebugRenameCtx(m, nil)
	meth := newIRMethod(d.f, d.m)
	b := irTestBlock(meth, 0)
	meth.Blocks = []*irBlock{b}

	callee := irTestBlockConst(meth, b, varExpr("make"))
	call := &irInsn{index: meth.nextInsn, op: irOpCall, effect: true}
	meth.nextInsn++
	call.use(callee)
	cv := meth.newValue()
	call.setResult(cv)
	b.Insns = append(b.Insns, call)

	copyInsn := &irInsn{index: meth.nextInsn, op: irOpCopy, reg: 2}
	meth.nextInsn++
	copyInsn.use(cv)
	copied := meth.newValue()
	copyInsn.setResult(copied)
	b.Insns = append(b.Insns, copyInsn)

	(&irLifter{d: d, meth: meth}).noteDebugRegister(2, cv)

	ret := &irInsn{index: meth.nextInsn, op: irOpReturn, effect: true}
	meth.nextInsn++
	ret.use(copied)
	b.Insns = append(b.Insns, ret)

	irOptimize(meth)
	if !emitIR(d, meth) {
		t.Fatal("emitIR failed")
	}
	if got, want := StmtsToString(d.stmts), "let option = make();\nreturn option;\n"; got != want {
		t.Fatalf("stmts = %q, want %q", got, want)
	}
}

func TestIRDebugNameConflictKeepsTemporaries(t *testing.T) {
	m := debugMethod(4, 1, nil, local("value", "any", 2, 0, 20))
	d := newDebugRenameCtx(m, nil)
	meth := newIRMethod(d.f, d.m)
	b := irTestBlock(meth, 0)
	meth.Blocks = []*irBlock{b}

	first := irTestBlockCall(meth, b, "one")
	second := irTestBlockCall(meth, b, "two")
	(&irLifter{d: d, meth: meth}).noteDebugRegister(2, first)
	(&irLifter{d: d, meth: meth}).noteDebugRegister(2, second)
	ret := &irInsn{index: meth.nextInsn, op: irOpReturn, effect: true}
	meth.nextInsn++
	ret.use(first)
	ret.use(second)
	b.Insns = append(b.Insns, ret)

	irOptimize(meth)
	if !emitIR(d, meth) {
		t.Fatal("emitIR failed")
	}
	got := StmtsToString(d.stmts)
	if strings.Contains(got, "let value") || !strings.Contains(got, "let $t0 = one();") || !strings.Contains(got, "let $t1 = two();") {
		t.Fatalf("conflicting debug name was emitted:\n%s", got)
	}
}

func irTestBlockCall(meth *irMethod, b *irBlock, name string) *irValue {
	callee := irTestBlockConst(meth, b, varExpr(name))
	call := &irInsn{index: meth.nextInsn, op: irOpCall, effect: true}
	meth.nextInsn++
	call.use(callee)
	v := meth.newValue()
	call.setResult(v)
	b.Insns = append(b.Insns, call)
	return v
}

func TestAdoptDebugNameAccTernaryTemp(t *testing.T) {
	m := debugMethod(4, 1, nil, local("total", "number", 2, 0, 20))
	d := newDebugRenameCtx(m, nil)
	d.pc = 5
	d.stmts = []Stmt{
		&Let{Name: "$acc0", Value: &Bin{Op: "<", L: intExpr(1), R: intExpr(2)}, Decl: true},
		&If{
			Cond: varExpr("$acc0"),
			Then: []Stmt{&Assign{Target: varExpr("$acc0"), Value: intExpr(1)}},
			Else: []Stmt{&Assign{Target: varExpr("$acc0"), Value: intExpr(2)}},
		},
	}
	d.decls["$acc0"] = true
	d.env.acc = varExpr("$acc0")
	d.setReg(2, varExpr("$acc0"))
	got := StmtsToString(d.stmts)
	if strings.Contains(got, "$acc") || !strings.Contains(got, "let total = 1 < 2;") ||
		!strings.Contains(got, "total = 1;") || !strings.Contains(got, "total = 2;") {
		t.Fatalf("accumulator declaration was not renamed:\n%s", got)
	}
}

func TestAdoptDebugNameAwaitSiblingScope(t *testing.T) {
	m := debugMethod(4, 1, nil, local("result", "any", 2, 0, 20))
	d := newDebugRenameCtx(m, nil)
	d.pc = 5
	// Simulate a discarded/closed placeholder declaration and a concrete
	// declaration with the same source name elsewhere in the method.
	d.decls["result"] = true
	d.declValued = map[string]bool{"result": true}
	d.stmts = []Stmt{&Let{
		Name:  "$await0",
		Value: &Await{X: &Call{Callee: varExpr("load")}},
		Decl:  true,
	}}
	d.env.acc = varExpr("$await0")
	d.setReg(2, varExpr("$await0"))
	if got, want := StmtsToString(d.stmts), "let result = await load();\n"; got != want {
		t.Fatalf("stmts = %q, want %q", got, want)
	}
	if got := exprString(d.env.acc); got != "result" {
		t.Fatalf("acc = %q, want result", got)
	}
}

func TestBindDebugNameAssignsVisiblePlaceholder(t *testing.T) {
	m := debugMethod(4, 1, nil, local("idx", "number", 2, 0, 20))
	d := newDebugRenameCtx(m, nil)
	d.pc = 5
	d.stmts = []Stmt{&Let{Name: "idx", Decl: true}}
	d.decls["idx"] = true
	d.scopeDecls["idx"] = []int{0}
	d.setReg(2, &Bin{Op: "+", L: varExpr("w"), R: varExpr("b")})
	want := "let idx;\nidx = w + b;\n"
	if got := StmtsToString(d.stmts); got != want {
		t.Fatalf("stmts = %q, want %q", got, want)
	}
	if got := exprString(d.env.reg[2]); got != "idx" {
		t.Fatalf("env reg = %q, want idx", got)
	}
}

func TestIRDebugNameMaterializesSingleUsePureLocal(t *testing.T) {
	m := debugMethod(4, 1, nil, local("idx", "number", 2, 0, 20))
	d := newDebugRenameCtx(m, nil)
	meth := newIRMethod(d.f, d.m)
	b := irTestBlock(meth, 0)
	meth.Blocks = []*irBlock{b}
	l := &irLifter{d: d, meth: meth, pc: 5}
	left := irTestBlockConst(meth, b, intExpr(1))
	right := irTestBlockConst(meth, b, intExpr(2))
	sum := irTestBlockBin(meth, b, "+", left, right)
	l.noteDebugRegister(2, sum)
	ret := &irInsn{index: meth.nextInsn, op: irOpReturn, effect: true}
	meth.nextInsn++
	ret.use(sum)
	b.Insns = append(b.Insns, ret)
	irOptimize(meth)
	if !emitIR(d, meth) {
		t.Fatal("emitIR failed")
	}
	if got, want := StmtsToString(d.stmts), "let idx = 1 + 2;\nreturn idx;\n"; got != want {
		t.Fatalf("stmts = %q, want %q", got, want)
	}
	res := &Result{Stmts: d.stmts}
	d.annotateTypes(res)
	let, ok := d.stmts[0].(*Let)
	if !ok || let.Type != "number" {
		t.Fatalf("declared local type = %q, want number", func() string {
			if ok {
				return let.Type
			}
			return ""
		}())
	}
}

func TestIRDebugNameSequentialLocalUpdates(t *testing.T) {
	m := debugMethod(4, 1, nil, local("out", "string", 2, 0, 20))
	d := newDebugRenameCtx(m, nil)
	meth := newIRMethod(d.f, d.m)
	b := irTestBlock(meth, 0)
	meth.Blocks = []*irBlock{b}
	l := &irLifter{d: d, meth: meth, pc: 5}
	first := irTestBlockConst(meth, b, stringExpr("a"))
	l.noteDebugRegister(2, first)
	right := irTestBlockConst(meth, b, stringExpr("b"))
	l.pc = 6
	l.noteDebugRegister(2, irTestBlockBin(meth, b, "+", first, right))
	second := b.Insns[len(b.Insns)-1].result
	ret := &irInsn{index: meth.nextInsn, op: irOpReturn, effect: true}
	meth.nextInsn++
	ret.use(second)
	b.Insns = append(b.Insns, ret)
	irOptimize(meth)
	if !emitIR(d, meth) {
		t.Fatal("emitIR failed")
	}
	got := StmtsToString(d.stmts)
	want := "let out = \"a\";\nout = out + \"b\";\nreturn out;\n"
	if got != want {
		t.Fatalf("stmts = %q, want %q", got, want)
	}
}

func TestIRDebugNamePhiAccUsesDebugLocal(t *testing.T) {
	m := debugMethod(4, 1, nil, local("chr", "number", 3, 0, 20))
	d := newDebugRenameCtx(m, nil)
	meth := newIRMethod(d.f, d.m)
	b := meth.Blocks[0]
	phi := &irPhi{Acc: true}
	phi.Result = meth.newValue()
	b.Phis = append(b.Phis, phi)
	(&irLifter{d: d, meth: meth, pc: 5}).noteDebugRegister(3, phi.Result)
	irPlanDebugNames(d, meth)
	if got := phi.Result.prefName; got != "chr" {
		t.Fatalf("phi prefName = %q, want chr", got)
	}
	e := &irEmitter{d: d, meth: meth}
	e.planPhiNames()
	if got := phi.Result.name; got != "chr" {
		t.Fatalf("phi name = %q, want chr", got)
	}
	if d.need["$acc0"] {
		t.Fatalf("synthetic accumulator declaration survived: %v", d.need)
	}
}

func TestFoldOrderedAccDiamondNamedLocal(t *testing.T) {
	stmts := []Stmt{
		&Let{Name: "chr", Value: varExpr("flag"), Decl: true},
		&If{
			Cond: varExpr("chr"),
			Then: []Stmt{&Assign{Target: varExpr("chr"), Value: intExpr(1)}},
			Else: []Stmt{&Assign{Target: varExpr("chr"), Value: intExpr(2)}},
		},
		&Return{Value: varExpr("chr")},
	}
	got := StmtsToString(foldOrderedAccDiamonds(stmts))
	want := "let chr = flag ? 1 : 2;\nreturn chr;\n"
	if got != want {
		t.Fatalf("output:\n%s\nwant:\n%s", got, want)
	}
}

func TestIRDebugNamePhiIncomingDifferentLocal(t *testing.T) {
	m := debugMethod(5, 1, nil,
		local("raw", "any", 2, 0, 20),
		local("nid", "any", 3, 0, 20),
	)
	d := newDebugRenameCtx(m, nil)
	meth := newIRMethod(d.f, d.m)
	b := meth.Blocks[0]
	raw := irTestBlockConst(meth, b, &Raw{Text: "want.nid"})
	(&irLifter{d: d, meth: meth, pc: 5}).noteDebugRegister(2, raw)
	phi := &irPhi{Reg: 3, Incoming: []*irValue{raw}}
	phi.Result = meth.newValue()
	b.Phis = append(b.Phis, phi)
	meth.phiUse(phi.Incoming)
	irPlanDebugNames(d, meth)
	if got := raw.prefName; got != "raw" {
		t.Fatalf("raw prefName = %q, want raw", got)
	}
	if !raw.materialize {
		t.Fatal("raw value feeding a differently named Phi was not materialized")
	}
}
