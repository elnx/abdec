package decomp

import (
	"strings"
	"testing"

	"github.com/elnx/abdec/internal/abc"
)

func irLexFindMethod(t *testing.T, f *abc.File, substr string) *abc.Method {
	t.Helper()
	for _, c := range f.Classes {
		for _, m := range c.Methods {
			if strings.Contains(m.Name, substr) {
				return m
			}
		}
	}
	t.Fatalf("method containing %q not found", substr)
	return nil
}

// TestIRLexFixtureLexGuard decompiles the lexguard fixture through the IR
// backend: outer keeps its captured-slot write as a memory cell, inner resolves
// the hole-guard name without a synthetic placeholder, and use reads the
// captured outer function.
func TestIRLexFixtureLexGuard(t *testing.T) {
	f := irOpenFixture(t, "../../testdata/lexguard.abc")

	outer := irLexFindMethod(t, f, "#*#outer")
	res, err := Method(f, outer)
	if err != nil {
		t.Fatalf("outer: %v", err)
	}
	if !res.IR {
		t.Fatal("outer did not use the IR backend")
	}
	out := StmtsToString(res.Stmts)
	if !strings.Contains(out, "= 1;") {
		t.Fatalf("lexical store was dropped:\n%s", out)
	}
	if !strings.Contains(out, "return inner;") {
		t.Fatalf("outer return lost:\n%s", out)
	}

	inner := irLexFindMethod(t, f, "inner")
	res, err = Method(f, inner)
	if err != nil {
		t.Fatalf("inner: %v", err)
	}
	if !res.IR {
		t.Fatal("inner did not use the IR backend")
	}
	out = StmtsToString(res.Stmts)
	if !strings.Contains(out, "captured") || strings.Contains(out, "$lex") {
		t.Fatalf("inner capture name not resolved:\n%s", out)
	}

	use := irLexFindMethod(t, f, "#*#use")
	res, err = Method(f, use)
	if err != nil {
		t.Fatalf("use: %v", err)
	}
	if !res.IR {
		t.Fatal("use did not use the IR backend")
	}
	if out := StmtsToString(res.Stmts); !strings.Contains(out, "outer") {
		t.Fatalf("use lost captured outer reference:\n%s", out)
	}
}

// TestIRLexNestedFramesAndShadowedSlots builds two nested frames and accesses
// slot 0 at level 0 (inner frame) and level 1 (outer frame). The two slots must
// lower to distinct stable memory cells and both writes must be preserved.
func TestIRLexNestedFramesAndShadowedSlots(t *testing.T) {
	code := lexConcat(
		lexNewEnv(1),             // @0 frame A
		lexLda(0),                // @2
		lexStLexVar(0, 0),        // @4 A[0] = v0
		lexNewEnv(1),             // @6 frame B
		lexLda(1),                // @8
		lexStLexVar(0, 0),        // @10 B[0] = v1
		lexLdLexVar(0, 0),        // @12 B[0]
		lexSta(2),                // @14
		lexLdLexVar(1, 0),        // @16 A[0]
		lexSta(3),                // @18
		lexLda(2),                // @20
		[]byte{0x0a, 0x00, 0x03}, // add2 acc, v3
		lexRet(),                 // @25
	)
	f, c := lexSlotFixtureFile(t,
		lexSlotFixtureMethod{name: "#~@0#shadow", code: code, numVRegs: 4},
	)
	m := c.Methods[0]
	if reason, ok := irSupportReason(f, m); !ok {
		t.Fatalf("shadow rejected: %s", reason)
	}
	d, ok := decompileIR(f, m)
	if !ok {
		t.Fatal("decompileIR rejected shadow")
	}
	var stores []string
	for _, s := range d.stmts {
		if a, ok := s.(*Assign); ok {
			if v, ok := a.Target.(*Var); ok {
				stores = append(stores, v.Name)
			}
		}
	}
	if len(stores) != 2 {
		t.Fatalf("expected 2 lex stores, got %v\n%s", stores, StmtsToString(d.stmts))
	}
	if stores[0] == stores[1] {
		t.Fatalf("shadowed slots merged into %q\n%s", stores[0], StmtsToString(d.stmts))
	}
	out := StmtsToString(d.stmts)
	for _, name := range stores {
		if !d.need[name] {
			t.Fatalf("cell %q not registered in need: %v", name, d.need)
		}
		if !strings.Contains(out, "let "+name) {
			t.Fatalf("cell %q not declared:\n%s", name, out)
		}
	}
	if !strings.Contains(out, stores[0]) || !strings.Contains(out, stores[1]) {
		t.Fatalf("missing cell use:\n%s", out)
	}
}

// TestIRLexWideAndDeprecatedForms checks wide.stlexvar, deprecated.stlexvar
// (value in a register) and wide.ldlexvar all target the same frame-slot cell,
// preserving both writes in order.
func TestIRLexWideAndDeprecatedForms(t *testing.T) {
	code := lexConcat(
		lexNewEnv(1),                   // @0
		lexLda(0),                      // @2
		[]byte{0xfd, 0x0d, 0, 0, 0, 0}, // @4 wide.stlexvar 0,0 (acc)
		[]byte{0xfc, 0x20, 0x00, 0x01}, // @10 deprecated.stlexvar 0,0,v1
		[]byte{0xfd, 0x0c, 0, 0, 0, 0}, // @14 wide.ldlexvar 0,0
		lexRet(),                       // @20
	)
	f, c := lexSlotFixtureFile(t,
		lexSlotFixtureMethod{name: "#~@0#wide", code: code, numVRegs: 4},
	)
	m := c.Methods[0]
	d, ok := decompileIR(f, m)
	if !ok {
		reason, _ := irSupportReason(f, m)
		t.Fatalf("decompileIR rejected wide/deprecated lex forms: %s", reason)
	}
	var stores []string
	for _, s := range d.stmts {
		if a, ok := s.(*Assign); ok {
			if v, ok := a.Target.(*Var); ok {
				stores = append(stores, v.Name)
			}
		}
	}
	if len(stores) != 2 || stores[0] != stores[1] {
		t.Fatalf("wide/deprecated lex stores = %v\n%s", stores, StmtsToString(d.stmts))
	}
	out := StmtsToString(d.stmts)
	i0, i1 := strings.Index(out, "v0"), strings.Index(out, "v1")
	if i0 < 0 || i1 < 0 || i0 > i1 {
		t.Fatalf("store order lost:\n%s", out)
	}
}

// TestIRLexUnbalancedBranchFailsClosed builds a branch that pops the lexical
// frame on one arm only; the join has conflicting frame stacks and must stay
// on the legacy emitter.
func TestIRLexUnbalancedBranchFailsClosed(t *testing.T) {
	code := lexConcat(
		lexNewEnv(1),       // @0
		lexLda(0),          // @2
		[]byte{0x4f, 0x05}, // @4 jeqz +5 -> @9
		[]byte{0x69},       // @6 poplexenv
		[]byte{0x4d, 0x02}, // @7 jmp +2 -> @9
		lexRet(),           // @9
	)
	f, c := lexSlotFixtureFile(t,
		lexSlotFixtureMethod{name: "#~@0#unbalanced", code: code, numVRegs: 2},
	)
	m := c.Methods[0]
	if reason, ok := irSupportReason(f, m); ok || reason == "" {
		t.Fatalf("support reason = %q, ok = %v", reason, ok)
	}
	if d, ok := decompileIR(f, m); ok || d != nil {
		t.Fatal("decompileIR accepted unbalanced lexical frames")
	}
}

func irTestLexLoad(meth *irMethod, b *irBlock, name string) *irValue {
	in := &irInsn{index: meth.nextInsn, op: irOpLexLoad, name: name, lexDecl: true}
	meth.nextInsn++
	v := meth.newValue()
	v.ordered = true
	in.setResult(v)
	b.Insns = append(b.Insns, in)
	return v
}

func irTestLexStore(meth *irMethod, b *irBlock, name string, v *irValue) {
	in := &irInsn{index: meth.nextInsn, op: irOpLexStore, effect: true, name: name, lexDecl: true}
	meth.nextInsn++
	in.use(v)
	b.Insns = append(b.Insns, in)
}

// TestIRLexLoopStoreLoad keeps a captured/loop-crossing slot as a memory cell:
// irOptimize preserves the loop store and codegen emits the load/store sequence
// inside the loop and after it.
func TestIRLexLoopStoreLoad(t *testing.T) {
	d := irTestRegionCtx(4, nil)
	meth := newIRMethod(d.f, d.m)
	b0 := irTestBlock(meth, 0)
	b1 := irTestBlock(meth, 1)
	b2 := irTestBlock(meth, 2)
	b3 := irTestBlock(meth, 3)

	initI := irTestBlockConst(meth, b0, intExpr(0))
	n := irTestBlockConst(meth, b0, varExpr("n"))
	zero := irTestBlockConst(meth, b0, intExpr(0))
	irTestLexStore(meth, b0, "$lexloop", zero)

	phi := meth.newValue()
	b1.Cond = irTestBlockUn(meth, b1, "!", irTestBlockBin(meth, b1, "!==", phi, n))
	b1.Target = 3

	one := irTestBlockConst(meth, b2, intExpr(1))
	cur := irTestLexLoad(meth, b2, "$lexloop")
	next := irTestBlockBin(meth, b2, "+", cur, one)
	irTestLexStore(meth, b2, "$lexloop", next)
	nextI := irTestBlockBin(meth, b2, "+", phi, one)

	after := irTestLexLoad(meth, b3, "$lexloop")
	irTestReturn(meth, b3, after)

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
	d.regions = &region{
		kind: regionSeq, lo: 0, hi: 4,
		children: []*region{
			{kind: regionBlock, lo: 0, hi: 1},
			loopNode,
			{kind: regionBlock, lo: 3, hi: 4},
		},
	}

	irOptimize(meth)
	stores := 0
	for _, b := range meth.Blocks {
		for _, in := range b.Insns {
			if in.op == irOpLexStore {
				stores++
			}
		}
	}
	if stores != 2 {
		t.Fatalf("optimizer dropped a lex store: %d remain", stores)
	}
	if !emitIR(d, meth) {
		t.Fatal("emitIR failed")
	}
	out := StmtsToString(d.stmts)
	for _, want := range []string{"let $lexloop", "$lexloop = 0;", "$lexloop = $lexloop + 1;", "return $lexloop;"} {
		if !strings.Contains(out, want) {
			t.Fatalf("missing %q in:\n%s", want, out)
		}
	}
	if !d.need["$lexloop"] {
		t.Fatalf("lex cell not registered in need: %v", d.need)
	}
}

// TestIRLexHandlerEntryStack verifies a catch handler can read a lexical cell
// when the protected range keeps a constant frame stack. The handler has no
// normal predecessor, so its entry frame state must come from the protected
// range rather than failing the lex flow check closed.
func TestIRLexHandlerEntryStack(t *testing.T) {
	m := probeTryMethod("lex_handler", lexConcat(
		lexNewEnv(1),       // @0 frame A
		lexLda(0),          // @2
		lexStLexVar(0, 0),  // @4 A[0] = v0
		[]byte{0x00},       // @6 ldundefined
		[]byte{0xfe, 0x00}, // @7 throw
		lexLdLexVar(0, 0),  // @9 handler: A[0]
		lexRet(),           // @11
	), []abc.TryBlock{{
		StartPC: 6,
		Length:  3,
		Catches: []abc.CatchBlock{{HandlerPC: 9, CodeSize: 3}},
	}})
	if reason, ok := irSupportReason(&abc.File{}, m); !ok {
		t.Fatalf("support check rejected lex handler: %s", reason)
	}
	d, ok := decompileIR(&abc.File{}, m)
	if !ok {
		t.Fatal("decompileIR rejected lex handler")
	}
	out := StmtsToString(d.stmts)
	if !strings.Contains(out, "try {") || !strings.Contains(out, "} catch ($exception: any) {") {
		t.Fatalf("lex handler try shape lost:\n%s", out)
	}
	if !strings.Contains(out, "$capture_v0_e0s0") {
		t.Fatalf("handler lost its lexical cell read:\n%s", out)
	}
}
