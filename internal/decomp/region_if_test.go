package decomp

import (
	"strings"
	"testing"

	"github.com/elnx/abdec/internal/isa"
)

// regionIfTestCtx builds an emission context whose region starts are indexed,
// so emitRange can dispatch to the region emitters.
func regionIfTestCtx(blocks []*block) *dctx {
	c := regionTestCFG(blocks)
	d := loopTestCtx(blocks)
	d.cfg = c
	d.regions = buildRegionTree(c)
	d.regionByStart = indexRegionStarts(d.regions)
	return d
}

// regionIfDiamondBlocks is the canonical if/else diamond: block 0 branches to
// the then block 2 or falls through to the else block 1, and both arms merge
// at block 3. The join reads both arm registers, so their writes are live
// there and stay in the emitted arms; a dead join write is dropped by the
// liveness-filtered emitter and covered by live_merge_test.go.
func regionIfDiamondBlocks() []*block {
	jnez := flowInsn("jnez")
	jmp := flowInsn("jmp")
	ldai := flowInsn("ldai")
	sta := flowInsn("sta")
	lda := flowInsn("lda")
	ret := flowInsn("return")
	return []*block{
		{index: 0, start: 0, insts: []isa.Inst{{Offset: 0, Insn: jnez, Target: 2}}, succ: []int{2, 1}},
		{index: 1, start: 1, insts: []isa.Inst{
			{Offset: 1, Insn: ldai, Values: []isa.Value{{Kind: isa.Imm, I: 1}}},
			{Offset: 2, Insn: sta, Values: []isa.Value{regOperand(0)}},
			{Offset: 3, Insn: jmp, Target: 3},
		}, pred: []int{0}, succ: []int{3}},
		{index: 2, start: 2, insts: []isa.Inst{
			{Offset: 4, Insn: ldai, Values: []isa.Value{{Kind: isa.Imm, I: 2}}},
			{Offset: 5, Insn: sta, Values: []isa.Value{regOperand(1)}},
			{Offset: 6, Insn: jmp, Target: 3},
		}, pred: []int{0}, succ: []int{3}},
		{index: 3, start: 3, insts: []isa.Inst{
			{Offset: 7, Insn: lda, Values: []isa.Value{regOperand(0)}},
			{Offset: 8, Insn: lda, Values: []isa.Value{regOperand(1)}},
			{Offset: 9, Insn: ret},
		}, pred: []int{1, 2}},
	}
}

// TestRegionIfEmitsDiamond checks that the region emitter owns a plain
// if/else, emits arms from the then/els child regions in branch order, and
// leaves no block for the fallback.
func TestRegionIfEmitsDiamond(t *testing.T) {
	blocks := regionIfDiamondBlocks()
	d := regionIfTestCtx(blocks)
	d.env.acc = varExpr("c")

	if r := d.regionAt(0); r == nil || r.kind != regionIf {
		t.Fatalf("block 0 is not an if region: %s", regionDebugString(d.regions))
	}
	next, ok := d.emitRegionIfAt(0, len(blocks), nil)
	if !ok {
		t.Fatalf("region emitter declined a plain diamond: %s", StmtsToString(d.stmts))
	}
	if next != 3 {
		t.Fatalf("emitRegionIfAt returned %d, want join 3", next)
	}
	d.emitRange(next, len(blocks), nil)
	got := StmtsToString(d.stmts)
	if strings.Contains(got, "unstructured conditional jump") {
		t.Fatalf("region-emitted if kept a fallback marker:\n%s", got)
	}
	for _, want := range []string{"if (c) {", "} else {", "v1 = 2;", "v0 = 1;"} {
		if !strings.Contains(got, want) {
			t.Fatalf("missing %q in:\n%s", want, got)
		}
	}
	if then, els := strings.Index(got, "v1 = 2;"), strings.Index(got, "v0 = 1;"); then < 0 || els < 0 || then > els {
		t.Fatalf("then/else arms are in the wrong order:\n%s", got)
	}
	if rem := d.remainingBlocks(); len(rem) != 0 {
		t.Fatalf("region if left blocks unemitted: %v\n%s", rem, got)
	}
}

// TestRegionIfEmitsEarlyExit covers the guard extension in parseIf: the
// fallthrough block returns, so the guard has no postdominator join. The
// region owns the terminal arm and the taken target stays with the enclosing
// range.
func TestRegionIfEmitsEarlyExit(t *testing.T) {
	jnez := flowInsn("jnez")
	ldai := flowInsn("ldai")
	ret := flowInsn("return")
	blocks := []*block{
		{index: 0, start: 0, insts: []isa.Inst{{Offset: 0, Insn: jnez, Target: 2}}, succ: []int{2, 1}},
		{index: 1, start: 1, insts: []isa.Inst{{Offset: 1, Insn: ret}}, pred: []int{0}},
		{index: 2, start: 2, insts: []isa.Inst{
			{Offset: 2, Insn: ldai, Values: []isa.Value{{Kind: isa.Imm, I: 1}}},
			{Offset: 3, Insn: ret},
		}, pred: []int{0}},
	}
	d := regionIfTestCtx(blocks)
	d.env.acc = varExpr("c")

	r := d.regionAt(0)
	if r == nil || r.kind != regionIf || r.then != nil {
		t.Fatalf("early-exit guard was not parsed as a single-arm if: %s", regionDebugString(d.regions))
	}
	if r.join != 2 {
		t.Fatalf("early-exit join = %d, want 2", r.join)
	}
	d.emitRange(0, len(blocks), nil)
	got := StmtsToString(d.stmts)
	if strings.Contains(got, "unstructured conditional jump") {
		t.Fatalf("early-exit guard kept a fallback marker:\n%s", got)
	}
	for _, want := range []string{"if (!c) {", "return ", "return 1;"} {
		if !strings.Contains(got, want) {
			t.Fatalf("missing %q in:\n%s", want, got)
		}
	}
	if rem := d.remainingBlocks(); len(rem) != 0 {
		t.Fatalf("early-exit if left blocks unemitted: %v\n%s", rem, got)
	}
}

// TestRegionIfDeclinesProtectedArm keeps try-protected arm blocks with the
// try emitter: the region node exists, but claiming it would bypass
// try/catch recovery, so the hook declines and emitConditional handles it.
func TestRegionIfDeclinesProtectedArm(t *testing.T) {
	blocks := regionIfDiamondBlocks()
	d := regionIfTestCtx(blocks)
	d.cfg.tries = []tryRegion{{blockStart: 2, blockEnd: 3}}
	d.env.acc = varExpr("c")

	if _, ok := d.emitRegionIfAt(0, len(blocks), nil); ok {
		t.Fatalf("region emitter claimed a protected arm:\n%s", StmtsToString(d.stmts))
	}
	if len(d.stmts) != 0 {
		t.Fatalf("declined region if emitted statements:\n%s", StmtsToString(d.stmts))
	}
	d.cfg.tries = nil
	d.emitRange(0, len(blocks), nil)
	if got := StmtsToString(d.stmts); !strings.Contains(got, "if (c) {") {
		t.Fatalf("conditional emitter did not take over after decline:\n%s", got)
	}
}

// TestRegionIfDeclinesExternalEntry keeps an arm that is entered from outside
// the node out of the region emitter: moving those blocks inside the if would
// duplicate or misplace them.
func TestRegionIfDeclinesExternalEntry(t *testing.T) {
	jmp := flowInsn("jmp")
	blocks := regionIfDiamondBlocks()
	blocks[1].pred = []int{0, 4}
	blocks = append(blocks, &block{
		index: 4,
		start: 4,
		insts: []isa.Inst{{Offset: 8, Insn: jmp, Target: 1}},
		succ:  []int{1},
	})
	c := regionTestCFG(blocks)
	d := loopTestCtx(blocks)
	d.cfg = c
	d.regions = buildRegionTree(c)
	d.regionByStart = indexRegionStarts(d.regions)
	d.env.acc = varExpr("c")

	if r := d.regionAt(0); r == nil || r.kind != regionIf {
		t.Fatalf("diamond with external entry is not an if region: %s", regionDebugString(d.regions))
	}
	if _, ok := d.emitRegionIfAt(0, 3, nil); ok {
		t.Fatalf("region emitter claimed an externally entered arm:\n%s", StmtsToString(d.stmts))
	}
	if len(d.stmts) != 0 {
		t.Fatalf("declined region if emitted statements:\n%s", StmtsToString(d.stmts))
	}
}

// TestRegionIfDeclinesLoopExitGuard keeps a loop-body break guard with the
// loop emitter. flow_fallback.abc/#*#labeled has an if region at block 3 whose
// taken edge leaves the loop body, so structuring it as an if/else would lose
// the break shaping.
func TestRegionIfDeclinesLoopExitGuard(t *testing.T) {
	f := openAbcFixture(t, "flow_fallback.abc")
	m := fixtureMethod(t, f, "#*#labeled")
	d := newDctx(f, m)
	lp := d.cfg.loops[1]
	if lp == nil {
		t.Fatal("labeled fixture does not expose loop header 1")
	}
	if r := d.regionAt(3); r == nil || r.kind != regionIf {
		t.Fatalf("block 3 is not an if region: %s", regionDebugString(d.regions))
	}
	if _, ok := d.emitRegionIfAt(3, lp.end, lp); ok {
		t.Fatalf("region emitter claimed a loop exit guard:\n%s", StmtsToString(d.stmts))
	}
	if len(d.stmts) != 0 {
		t.Fatalf("declined loop guard emitted statements:\n%s", StmtsToString(d.stmts))
	}
}

// TestRegionIfFixturesStayStructured guards the structured fixtures and the
// try/finally shape that the region emitter now owns: no fixture may gain an
// unstructured conditional jump.
func TestRegionIfFixturesStayStructured(t *testing.T) {
	cases := []struct {
		fixture, method, want string
	}{
		{"control_flow.abc", "#*#sum", "for ("},
		{"flow_fallback.abc", "#*#labeled", "if (a3)"},
		{"try_nested.abc", "#*#risky", "if (a3 < 0)"},
		{"finally_probe.abc", "#*#cleanupProbe", "finally {"},
	}
	for _, tc := range cases {
		t.Run(tc.fixture+"/"+tc.method, func(t *testing.T) {
			f := openAbcFixture(t, tc.fixture)
			m := fixtureMethod(t, f, tc.method)
			res, err := Method(f, m)
			if err != nil {
				t.Fatal(err)
			}
			got := StmtsToString(res.Stmts)
			if strings.Contains(got, "unstructured conditional jump") {
				t.Fatalf("fixture gained an unstructured conditional jump:\n%s", got)
			}
			if !strings.Contains(got, tc.want) {
				t.Fatalf("missing %q in:\n%s", tc.want, got)
			}
		})
	}
}

// TestRegionIfEmitsHandlerDiamond pins that a conditional wholly inside one
// catch handler is structured by the region emitter. buildCatches walks the
// handler range and the region hook may claim the node because it neither
// crosses the handler end nor touches a foreign entry.
func TestRegionIfEmitsHandlerDiamond(t *testing.T) {
	blocks := regionHandlerDiamondBlocks()
	// The handler join only loads an immediate and returns, so both arm
	// registers are dead there. Make it read them so the arm writebacks stay in
	// the emitted if/else this test inspects; dead join writes are covered by
	// live_merge_test.go.
	lda := flowInsn("lda")
	blocks[4].insts = append([]isa.Inst{
		{Offset: 90, Insn: lda, Values: []isa.Value{regOperand(1)}},
		{Offset: 91, Insn: lda, Values: []isa.Value{regOperand(2)}},
	}, blocks[4].insts...)
	d := regionTryTestCtx(blocks, handlerTry(1, 5))
	d.env.acc = varExpr("c")

	r := d.regionAt(1)
	if r == nil || r.kind != regionIf {
		t.Fatalf("block 1 is not an if region: %s", regionDebugString(d.regions))
	}
	next, ok := d.emitRegionIfAt(1, 5, nil)
	if !ok {
		t.Fatalf("region emitter declined a handler-contained diamond:\n%s", StmtsToString(d.stmts))
	}
	if next != 4 {
		t.Fatalf("emitRegionIfAt returned %d, want handler join 4", next)
	}
	got := StmtsToString(d.stmts)
	if strings.Contains(got, "unstructured conditional jump") {
		t.Fatalf("handler diamond kept a fallback marker:\n%s", got)
	}
	for _, want := range []string{"if (c) {", "} else {", "v2 = 3;", "v1 = 2;"} {
		if !strings.Contains(got, want) {
			t.Fatalf("missing %q in:\n%s", want, got)
		}
	}
}

// TestRegionIfEmitsHandlerEarlyExit covers the terminal fallthrough guard
// inside a catch handler. parseEarlyExit now accepts a guard contained in one
// owner, and emission keeps the compact if (!cond) shape.
func TestRegionIfEmitsHandlerEarlyExit(t *testing.T) {
	jnez := flowInsn("jnez")
	ldai := flowInsn("ldai")
	ret := flowInsn("return")
	retUndef := flowInsn("returnundefined")
	blocks := []*block{
		{index: 0, start: 0, insts: []isa.Inst{{Offset: 0, Insn: ret}}},
		{index: 1, start: 1, insts: []isa.Inst{{Offset: 1, Insn: jnez, Target: 3}}, succ: []int{3, 2}},
		{index: 2, start: 2, insts: []isa.Inst{{Offset: 2, Insn: retUndef}}, pred: []int{1}},
		{index: 3, start: 3, insts: []isa.Inst{
			{Offset: 3, Insn: ldai, Values: []isa.Value{{Kind: isa.Imm, I: 1}}},
			{Offset: 4, Insn: ret},
		}, pred: []int{1}},
	}
	d := regionTryTestCtx(blocks, handlerTry(1, 4))
	d.env.acc = varExpr("c")

	r := d.regionAt(1)
	if r == nil || r.kind != regionIf || r.then != nil {
		t.Fatalf("handler early-exit guard was not parsed as a single-arm if: %s", regionDebugString(d.regions))
	}
	next, ok := d.emitRegionIfAt(1, 4, nil)
	if !ok {
		t.Fatalf("region emitter declined a handler-contained early exit:\n%s", StmtsToString(d.stmts))
	}
	if next != 3 {
		t.Fatalf("emitRegionIfAt returned %d, want target 3", next)
	}
	got := StmtsToString(d.stmts)
	if strings.Contains(got, "unstructured conditional jump") {
		t.Fatalf("handler early exit kept a fallback marker:\n%s", got)
	}
	for _, want := range []string{"if (!c) {", "return;"} {
		if !strings.Contains(got, want) {
			t.Fatalf("missing %q in:\n%s", want, got)
		}
	}
}

// TestRegionIfDeclinesHandlerContinuation keeps a node that starts inside a
// handler but joins after its end out of the region emitter: moving the normal
// continuation inside the catch would change the flow.
func TestRegionIfDeclinesHandlerContinuation(t *testing.T) {
	blocks := regionIfDiamondBlocks()
	// Block 4 enters the else arm from outside the handler, so the recorded
	// handler end is authoritative and the node's join falls beyond it.
	blocks = append(blocks, &block{index: 4, start: 4, insts: []isa.Inst{{Offset: 8, Insn: flowInsn("jmp"), Target: 2}}, succ: []int{2}})
	c := regionTestCFG(blocks)
	h := tryCatch{start: 0, end: 2}
	c.handlers = []tryCatch{h}
	c.handlerAt = map[int]int{0: 0}
	d := loopTestCtx(blocks)
	d.cfg = c
	d.regions = buildRegionTree(c)
	d.regionByStart = indexRegionStarts(d.regions)
	d.env.acc = varExpr("c")

	if r := d.regionAt(0); r == nil || r.kind != regionIf {
		t.Fatalf("block 0 is not an if region: %s", regionDebugString(d.regions))
	}
	if _, ok := d.emitRegionIfAt(0, len(blocks), nil); ok {
		t.Fatalf("region emitter claimed a handler continuation:\n%s", StmtsToString(d.stmts))
	}
	if len(d.stmts) != 0 {
		t.Fatalf("declined handler continuation emitted statements:\n%s", StmtsToString(d.stmts))
	}
}

// TestRegionIfDeclinesForeignHandlerEntry rejects a node contained in one
// handler that also swallows the entry of a second handler.
func TestRegionIfDeclinesForeignHandlerEntry(t *testing.T) {
	blocks := regionIfDiamondBlocks()
	c := regionTestCFG(blocks)
	outer := tryCatch{start: 0, end: 4}
	inner := tryCatch{start: 1, end: 3}
	c.handlers = []tryCatch{outer, inner}
	c.handlerAt = map[int]int{0: 0, 1: 1}
	d := loopTestCtx(blocks)
	d.cfg = c
	d.regions = buildRegionTree(c)
	d.regionByStart = indexRegionStarts(d.regions)
	d.env.acc = varExpr("c")

	if r := d.regionAt(0); r == nil || r.kind != regionIf {
		t.Fatalf("block 0 is not an if region: %s", regionDebugString(d.regions))
	}
	if _, ok := d.emitRegionIfAt(0, len(blocks), nil); ok {
		t.Fatalf("region emitter claimed a node with a foreign handler entry:\n%s", StmtsToString(d.stmts))
	}
	if len(d.stmts) != 0 {
		t.Fatalf("declined foreign handler node emitted statements:\n%s", StmtsToString(d.stmts))
	}
}

// TestRegionIfEmitsProtectedDiamond pins that a conditional wholly inside one
// try protected range is structured locally. The try wrapper keeps ownership of
// the range; only the inner diamond is claimed by the region if emitter.
func TestRegionIfEmitsProtectedDiamond(t *testing.T) {
	jnez := flowInsn("jnez")
	jmp := flowInsn("jmp")
	ldai := flowInsn("ldai")
	sta := flowInsn("sta")
	ret := flowInsn("return")
	blocks := []*block{
		{index: 0, start: 0, insts: []isa.Inst{{Offset: 0, Insn: ldai, Values: []isa.Value{{Kind: isa.Imm, I: 0}}}}, succ: []int{1}},
		{index: 1, start: 1, insts: []isa.Inst{{Offset: 1, Insn: jnez, Target: 3}}, pred: []int{0}, succ: []int{3, 2}},
		{index: 2, start: 2, insts: []isa.Inst{
			{Offset: 2, Insn: ldai, Values: []isa.Value{{Kind: isa.Imm, I: 2}}},
			{Offset: 3, Insn: sta, Values: []isa.Value{regOperand(1)}},
			{Offset: 4, Insn: jmp, Target: 4},
		}, pred: []int{1}, succ: []int{4}},
		{index: 3, start: 3, insts: []isa.Inst{
			{Offset: 5, Insn: ldai, Values: []isa.Value{{Kind: isa.Imm, I: 3}}},
			{Offset: 6, Insn: sta, Values: []isa.Value{regOperand(2)}},
			{Offset: 7, Insn: jmp, Target: 4},
		}, pred: []int{1}, succ: []int{4}},
		{index: 4, start: 4, insts: []isa.Inst{{Offset: 8, Insn: ret}}, pred: []int{2, 3}},
		{index: 5, start: 5, insts: []isa.Inst{{Offset: 9, Insn: ldai, Values: []isa.Value{{Kind: isa.Imm, I: 9}}}, {Offset: 10, Insn: ret}}},
	}
	// The join reads both arm registers so the arm writebacks stay in the
	// emitted if/else this test inspects; dead join writes are covered by
	// live_merge_test.go.
	lda := flowInsn("lda")
	blocks[4].insts = append([]isa.Inst{
		{Offset: 11, Insn: lda, Values: []isa.Value{regOperand(1)}},
		{Offset: 12, Insn: lda, Values: []isa.Value{regOperand(2)}},
	}, blocks[4].insts...)
	d := regionTryTestCtx(blocks, func(c *cfg) {
		h := tryCatch{tryIndex: 0, typeName: "any", start: 5, end: 6}
		c.tries = []tryRegion{{blockStart: 0, blockEnd: 5, catches: []tryCatch{h}}}
		c.tryAt = map[int]int{0: 0}
		c.handlers = []tryCatch{h}
		c.handlerAt = map[int]int{5: 0}
	})
	d.env.acc = varExpr("c")

	r := d.regionAt(1)
	if r == nil || r.kind != regionIf {
		t.Fatalf("block 1 is not an if region: %s", regionDebugString(d.regions))
	}
	next, ok := d.emitRegionIfAt(1, 5, nil)
	if !ok {
		t.Fatalf("region emitter declined a protected diamond:\n%s", StmtsToString(d.stmts))
	}
	if next != 4 {
		t.Fatalf("emitRegionIfAt returned %d, want protected join 4", next)
	}
	got := StmtsToString(d.stmts)
	if strings.Contains(got, "unstructured conditional jump") {
		t.Fatalf("protected diamond kept a fallback marker:\n%s", got)
	}
	for _, want := range []string{"if (c) {", "} else {", "v2 = 3;", "v1 = 2;"} {
		if !strings.Contains(got, want) {
			t.Fatalf("missing %q in:\n%s", want, got)
		}
	}
}
