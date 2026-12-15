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
// at block 3.
func regionIfDiamondBlocks() []*block {
	jnez := flowInsn("jnez")
	jmp := flowInsn("jmp")
	ldai := flowInsn("ldai")
	sta := flowInsn("sta")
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
		{index: 3, start: 3, insts: []isa.Inst{{Offset: 7, Insn: ret}}, pred: []int{1, 2}},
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
