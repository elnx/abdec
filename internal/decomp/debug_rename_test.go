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
