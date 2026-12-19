package decomp

import (
	"strings"
	"testing"

	"github.com/elnx/abdec/internal/abc"
	"github.com/elnx/abdec/internal/isa"
)

// TestModulePerfGuardCopyRegisterVariant covers the u290-style module
// initializer perf guard where the compiler inserts register copies between
// the tracer lookup and comparison. Recognizing the guard keeps the module
// initializer's top-level aliases (TAG and related constants) hoisted to file
// scope instead of rendering them as free identifiers.
func TestModulePerfGuardCopyRegisterVariant(t *testing.T) {
	reg := func(r uint32) isa.Value { return isa.Value{Kind: isa.Reg, Reg: r} }
	imm := func(v uint64) isa.Value { return isa.Value{Kind: isa.Imm, U: v} }
	inst := func(mnemonic string, vals ...isa.Value) isa.Inst {
		var fallback *isa.Insn
		for _, cand := range isa.Table {
			if cand.Mnemonic != mnemonic {
				continue
			}
			if fallback == nil {
				fallback = cand
			}
			if len(cand.Operands) == len(vals) {
				return isa.Inst{Insn: cand, Values: vals}
			}
		}
		return isa.Inst{Insn: fallback, Values: vals}
	}
	insts := []isa.Inst{
		inst("ldundefined"),                        // 0
		inst("sta", reg(0)),                        // 1
		inst("mov", reg(312), reg(0)),              // 2
		inst("ldexternalmodulevar", imm(2)),        // 3
		inst("sta", reg(0)),                        // 4
		inst("mov", reg(313), reg(0)),              // 5
		inst("ldobjbyindex", imm(257), imm(10966)), // 6
		inst("sta", reg(0)),                        // 7
		inst("mov", reg(313), reg(0)),              // 8
		inst("mov", reg(0), reg(312)),              // 9
		inst("strictnoteq", imm(0), reg(0)),        // 10
		inst("jeqz", imm(16)),                      // 11
		inst("lda", reg(313)),                      // 12
		inst("callrange", imm(1), imm(4), reg(0)),  // 13
		inst("ldundefined"),                        // 14
		inst("return"),                             // 15
		inst("lda.str", imm(1)),                    // 16
	}
	for i := range insts {
		insts[i].Offset = i
	}
	insts[11].Target = 16
	info := modulePerfScaffolding(insts, map[int]string{2: "$perfTracers"})
	for i := 0; i <= 11; i++ {
		if !info.ignored[i] {
			t.Fatalf("guard instruction %d was not ignored", i)
		}
	}
	if !info.skipFallthrough[11] || info.skipFallthrough[16] {
		t.Fatalf("unexpected skipFallthrough map: %v", info.skipFallthrough)
	}
	if info.ignored[16] {
		t.Fatal("target instruction past the guard was ignored")
	}
}

// TestNestedClassCaptureEmptyCtorAndGenericArg covers the q45-style callback
// class whose empty compiler constructor has no capture chain and whose
// instance methods read a generic argument-register capture (a4) from the
// enclosing object-literal callback. Closure conversion must still create the
// private field and pass the captured value at the instantiation site.
func TestNestedClassCaptureEmptyCtorAndGenericArg(t *testing.T) {
	body := []Stmt{&Return{Value: varExpr("saId")}}
	outerBody := []Stmt{
		&ExprStmt{Value: &New{Callee: varExpr("LoadSACallbackStub")}},
		&Return{},
	}
	n := newNestedClassFixture(t,
		[]Stmt{&Return{Value: varExpr("this")}},
		body, outerBody, nil, true,
	)
	fn := n.c.Methods[0]
	methodChain := testCaptureChain(
		[]map[int]string{{0: "resolve", 1: "reject"}, {0: "saId"}},
		[]lexFrameOrigin{{method: fn.ID, valid: true}, {method: n.outer.ID, valid: true}},
	)
	methodChain.flags[1] = map[int]lexNameFlag{0: lexNameGeneric}
	methodChain.seen[1] = map[int]bool{0: true}
	outerChain := testCaptureChain([]map[int]string{{0: "saId"}}, []lexFrameOrigin{{method: n.outer.ID, valid: true}})
	closure := &closureGraph{
		captures: map[uint32]*lexCaptureChain{
			fn.ID:      testCaptureChain([]map[int]string{{0: "saId"}}, []lexFrameOrigin{{method: n.outer.ID, valid: true}}),
			n.outer.ID: outerChain,
			n.meth.ID:  methodChain,
		},
		captureReads: map[uint32]map[lexOwnSlotKey]bool{
			n.meth.ID: {{method: n.outer.ID, off: 0, slot: 0}: true},
		},
		ownSlots: map[lexOwnSlotKey]lexSlotNameInfo{},
		slotArgs: map[lexOwnSlotKey]int{
			{method: n.outer.ID, off: 0, slot: 0}: 0,
		},
		slotArgBad: map[lexOwnSlotKey]bool{},
	}
	for _, m := range []*abc.Method{fn, n.outer, n.ctor, n.meth} {
		if e := n.cache.m[m]; e != nil {
			e.closure = closure
		}
	}
	out := renderNestedFixture(n)
	for _, want := range []string{
		"export class LoadSACallbackStub {",
		"  private saId: any;",
		"  constructor(saId: any) {",
		"    this.saId = saId;",
		"new LoadSACallbackStub(saId);",
		"return this.saId;",
	} {
		if !strings.Contains(out, want) {
			t.Fatalf("missing %q in:\n%s", want, out)
		}
	}
}

func TestNestedClassCaptureFixedParamSiteUsesRenderedName(t *testing.T) {
	body := []Stmt{&Return{Value: varExpr("saId")}}
	outerBody := []Stmt{
		&ExprStmt{Value: &New{Callee: varExpr("LoadSACallbackStub")}},
		&Return{},
	}
	n := newNestedClassFixture(t,
		[]Stmt{&Return{Value: varExpr("this")}},
		body, outerBody, nil, true,
	)
	n.cache.m[n.outer].rewrite = &bodyRewrite{
		skipArg:    -1,
		realParams: true,
		params:     []argLocalParam{{name: "arg0"}},
		renames:    map[string]string{"saId": "arg0"},
	}
	out := renderNestedFixture(n)
	for _, want := range []string{
		"private saId: any;",
		"constructor(saId: any)",
		"new LoadSACallbackStub(arg0)",
		"return this.saId;",
	} {
		if !strings.Contains(out, want) {
			t.Fatalf("missing %q in:\n%s", want, out)
		}
	}
}

// TestRestoreCapturedArgAliasForForEachItem covers a ForEach/LazyForEach item
// generator whose compiler helper argument a3 is captured under the source name
// item by nested builder lambdas. The generated method must bind item to the
// argument so the reconstructed local arrows see an initialized binding.
func TestRestoreCapturedArgAliasForForEachItem(t *testing.T) {
	m := &abc.Method{
		ID:   0x500,
		Name: "#~@0>@3*#__lazyForEachItemGenFunction",
		Code: &abc.Code{NumArgs: 5, NumVRegs: 5},
	}
	res := &Result{Stmts: []Stmt{
		&ExprStmt{Value: &Call{Callee: varExpr("observedDeepRender")}},
		&Return{},
	}}
	key := lexOwnSlotKey{method: m.ID, off: 0, slot: 0}
	graph := &closureGraph{
		capturedSlots: map[lexOwnSlotKey]bool{key: true},
		ownSlots: map[lexOwnSlotKey]lexSlotNameInfo{
			key: {name: "item", seen: true},
		},
		slotArgs:   map[lexOwnSlotKey]int{key: 3},
		slotArgBad: map[lexOwnSlotKey]bool{},
		argNames:   map[uint32]map[int]string{m.ID: {3: "item"}},
	}
	if !restoreCapturedArgAliases(m, res, graph) {
		t.Fatal("captured item argument alias was not restored")
	}
	if got := StmtsToString(res.Stmts); !strings.Contains(got, "let item = a3;") {
		t.Fatalf("captured item alias missing:\n%s", got)
	}
	if restoreCapturedArgAliases(m, res, graph) {
		t.Fatal("captured argument alias was added twice")
	}
}
