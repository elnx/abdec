package decomp

import (
	"strings"
	"testing"

	"github.com/elnx/abdec/internal/isa"
)

// regionHandlerDiamondBlocks is a catch handler containing a plain if/else
// diamond. Block 0 is the protected body and returns; the handler starts at
// block 1 and its arms merge at block 4.
func regionHandlerDiamondBlocks() []*block {
	jnez := flowInsn("jnez")
	jmp := flowInsn("jmp")
	ldai := flowInsn("ldai")
	sta := flowInsn("sta")
	ret := flowInsn("return")
	return []*block{
		{index: 0, start: 0, insts: []isa.Inst{
			{Offset: 0, Insn: ldai, Values: []isa.Value{{Kind: isa.Imm, I: 1}}},
			{Offset: 1, Insn: sta, Values: []isa.Value{regOperand(0)}},
			{Offset: 2, Insn: ret},
		}},
		{index: 1, start: 1, insts: []isa.Inst{{Offset: 3, Insn: jnez, Target: 3}}, succ: []int{3, 2}},
		{index: 2, start: 2, insts: []isa.Inst{
			{Offset: 4, Insn: ldai, Values: []isa.Value{{Kind: isa.Imm, I: 2}}},
			{Offset: 5, Insn: sta, Values: []isa.Value{regOperand(1)}},
			{Offset: 6, Insn: jmp, Target: 4},
		}, pred: []int{1}, succ: []int{4}},
		{index: 3, start: 3, insts: []isa.Inst{
			{Offset: 7, Insn: ldai, Values: []isa.Value{{Kind: isa.Imm, I: 3}}},
			{Offset: 8, Insn: sta, Values: []isa.Value{regOperand(2)}},
			{Offset: 9, Insn: jmp, Target: 4},
		}, pred: []int{1}, succ: []int{4}},
		{index: 4, start: 4, insts: []isa.Inst{
			{Offset: 10, Insn: ldai, Values: []isa.Value{{Kind: isa.Imm, I: 0}}},
			{Offset: 11, Insn: ret},
		}, pred: []int{2, 3}},
	}
}

// regionTryTestCtx builds an emission context for a CFG whose try metadata is
// installed before the region tree is parsed. later may adjust the tries before
// parsing.
func regionTryTestCtx(blocks []*block, install func(*cfg)) *dctx {
	c := regionTestCFG(blocks)
	if install != nil {
		install(c)
	}
	d := loopTestCtx(blocks)
	d.cfg = c
	d.tryEmitted = make([]bool, len(c.tries))
	d.handled = map[int]bool{}
	d.regions = buildRegionTree(c)
	d.regionByStart = indexRegionStarts(d.regions)
	return d
}

// handlerTry installs a single try whose protected body is block 0 and whose
// catch handler covers [start,end).
func handlerTry(start, end int) func(*cfg) {
	return func(c *cfg) {
		h := tryCatch{tryIndex: 0, typeName: "any", start: start, end: end}
		c.tries = []tryRegion{{blockStart: 0, blockEnd: 1, catches: []tryCatch{h}}}
		c.tryAt = map[int]int{0: 0}
		c.handlers = []tryCatch{h}
		c.handlerAt = map[int]int{start: 0}
	}
}

// TestRegionTryEmitsStructuredTry checks that the dispatch hook claims the try
// region, hands it to emitTry, and advances past the protected body without a
// fallback marker.
func TestRegionTryEmitsStructuredTry(t *testing.T) {
	blocks := regionHandlerDiamondBlocks()
	d := regionTryTestCtx(blocks, handlerTry(1, 5))
	d.env.acc = varExpr("c")

	r := d.regionAt(0)
	if r == nil || r.kind != regionTry {
		t.Fatalf("block 0 is not a try region: %s", regionDebugString(d.regions))
	}
	next, ok := d.emitRegionTryAt(0, len(blocks), nil)
	if !ok {
		t.Fatalf("region try dispatch declined a structured try: %s", StmtsToString(d.stmts))
	}
	if next != 1 {
		t.Fatalf("emitRegionTryAt returned %d, want protected end 1", next)
	}
	if !d.tryEmitted[0] {
		t.Fatal("region try dispatch did not mark the try emitted")
	}
	d.emitRange(next, len(blocks), nil)
	got := StmtsToString(d.stmts)
	for _, want := range []string{"try {", "} catch ($exception: any) {", "return 1;", "if ($exception) {"} {
		if !strings.Contains(got, want) {
			t.Fatalf("missing %q in:\n%s", want, got)
		}
	}
	if strings.Contains(got, "unstructured conditional jump") {
		t.Fatalf("structured try kept a fallback marker:\n%s", got)
	}
	if rem := d.remainingBlocks(); len(rem) != 0 {
		t.Fatalf("structured try left blocks unemitted: %v\n%s", rem, got)
	}
}

// TestRegionTryDeclinesUnsafeShapes keeps the dispatch hook out of shapes the
// region metadata does not fully describe: a stale range pointer, an emitted
// range, a range leaving the current bound, and a dependent handler.
func TestRegionTryDeclinesUnsafeShapes(t *testing.T) {
	blocks := regionHandlerDiamondBlocks()
	d := regionTryTestCtx(blocks, handlerTry(1, 5))
	r := d.regionAt(0)
	if r == nil || r.kind != regionTry {
		t.Fatalf("block 0 is not a try region: %s", regionDebugString(d.regions))
	}

	if _, ok := d.emitRegionTryAt(0, 0, nil); ok {
		t.Fatal("declined try emitted with hi before the protected body end")
	}
	d.tryEmitted[0] = true
	if _, ok := d.emitRegionTryAt(0, len(blocks), nil); ok {
		t.Fatal("already emitted try was claimed again")
	}
	d.tryEmitted[0] = false
	stale := *r
	stale.try = &tryRegion{blockStart: 0, blockEnd: 1}
	if _, ok := d.emitRegionTry(&stale, 0, len(blocks), nil); ok {
		t.Fatal("region with foreign try metadata was claimed")
	}
	zero := *r
	zero.try = &d.cfg.tries[0]
	zero.try.blockEnd = zero.try.blockStart
	if _, ok := d.emitRegionTry(&zero, 0, len(blocks), nil); ok {
		t.Fatal("zero-length try range was claimed")
	}
	overlap := *r
	overlap.try = &tryRegion{blockStart: 0, blockEnd: 1, catches: []tryCatch{{start: 0, end: 1}}}
	if _, ok := d.emitRegionTry(&overlap, 0, len(blocks), nil); ok {
		t.Fatal("overlapping handler was claimed")
	}
}
