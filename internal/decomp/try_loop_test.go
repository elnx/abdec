package decomp

import (
	"maps"
	"strings"
	"testing"

	"github.com/elnx/abdec/internal/isa"
)

// tryLoopFlowBlock builds a handcrafted CFG block whose instruction offsets are
// derived from its ten-unit block slot. Conditional/jump targets are supplied
// as block indexes through tryLoopTarget.
func tryLoopFlowBlock(index int, succ []int, insts ...isa.Inst) *block {
	base := index * 10
	for i := range insts {
		insts[i].Offset = base + i
	}
	return &block{start: base, end: base + len(insts), insts: insts, succ: succ}
}

func tryLoopTargetInst(key uint16, targetBlock int, values ...isa.Value) isa.Inst {
	return isa.Inst{Insn: isa.Table[key], Target: targetBlock * 10, Values: values}
}

func tryLoopImm(v int64) isa.Value {
	return isa.Value{Kind: isa.Imm, Type: isa.ImmI32, I: v}
}

// attachTryTestMetadata installs exception-table metadata on a handcrafted CFG
// and derives the additive exception edges the same way buildCFG does.
func attachTryTestMetadata(c *cfg, tries ...tryRegion) {
	c.tries = tries
	c.tryAt = map[int]int{}
	c.handlerAt = map[int]int{}
	c.handlers = nil
	c.exceptions = nil
	c.finalizersKnown = true
	for ti := range c.tries {
		tr := &c.tries[ti]
		if tr.blockStart >= 0 && tr.blockEnd > tr.blockStart {
			c.tryAt[tr.blockStart] = ti
		}
		for hi := range tr.catches {
			h := &tr.catches[hi]
			h.tryIndex = ti
			if h.start < 0 || h.start >= len(c.blocks) {
				continue
			}
			idx := len(c.handlers)
			c.handlerAt[h.start] = idx
			c.handlers = append(c.handlers, *h)
			for b := tr.blockStart; b < tr.blockEnd; b++ {
				if b < 0 || b >= len(c.blocks) {
					continue
				}
				c.exceptions = append(c.exceptions, cfgEdge{
					from: b, to: h.start, kind: edgeException,
					tryIndex: ti, handlerIndex: idx, catchType: h.typeName,
				})
			}
		}
	}
}

func newTryLoopTestDctx(t *testing.T, c *cfg, regs map[uint32]Expr) *dctx {
	t.Helper()
	d := newTestDctx()
	d.cfg = c
	d.regions = buildRegionTree(c)
	d.regionByStart = indexRegionStarts(d.regions)
	d.tryEmitted = make([]bool, len(c.tries))
	d.handled = map[int]bool{}
	d.labels = map[int]bool{}
	d.jumpLabels = map[int]bool{}
	d.suppressLabels = map[int]bool{}
	d.definedLabels = map[string]bool{}
	d.moduleName = map[uint8]string{}
	d.localNames = map[uint8]string{}
	d.exportNames = map[uint8]string{}
	maps.Copy(d.env.reg, regs)
	return d
}

// TestExceptionLoopRecoversAcquireSAShape covers a try inside a conditional
// loop whose protected body returns and whose catch updates the loop variable
// and continues the header. The handler path is the only back edge, so normal
// dominance analysis misses the loop; exception-aware recovery must structure
// it as a loop with a catch that continues.
func TestExceptionLoopRecoversAcquireSAShape(t *testing.T) {
	blocks := []*block{
		// header: lda v1; jnez exit
		tryLoopFlowBlock(0, []int{3, 1},
			isa.Inst{Insn: isa.Table[0x0060], Values: []isa.Value{regOperand(1)}},
			tryLoopTargetInst(0x0051, 3)),
		tryLoopFlowBlock(1, nil,
			isa.Inst{Insn: isa.Table[0x0065]}),
		// catch: update loop variable and continue the header
		tryLoopFlowBlock(2, []int{0},
			isa.Inst{Insn: isa.Table[0x0062], Values: []isa.Value{tryLoopImm(1)}},
			isa.Inst{Insn: isa.Table[0x0061], Values: []isa.Value{regOperand(1)}},
			tryLoopTargetInst(0x004d, 0)),
		tryLoopFlowBlock(3, nil,
			isa.Inst{Insn: isa.Table[0x0065]}),
	}
	c := regionTestCFG(blocks)
	attachTryTestMetadata(c, tryRegion{
		blockStart: 1, blockEnd: 2,
		catches: []tryCatch{{start: 2, end: 3, typeName: "any"}},
	})
	d := newTryLoopTestDctx(t, c, map[uint32]Expr{1: varExpr("i")})
	l := d.cfg.loops[0]
	if l == nil {
		t.Fatalf("exception loop not detected: tries=%v exceptions=%v", c.tries, c.exceptions)
	}
	if l.header != 0 || l.end != 3 {
		t.Fatalf("loop span = header %d end %d, want 0/3", l.header, l.end)
	}
	d.emitAll()
	got := StmtsToString(d.stmts)
	if !strings.Contains(got, "while (!") {
		t.Fatalf("try loop condition was not structured:\n%s", got)
	}
	for _, want := range []string{"try {", "return;", "} catch ($exception: any) {", "continue;"} {
		if !strings.Contains(got, want) {
			t.Fatalf("missing %q in:\n%s", want, got)
		}
	}
	for _, bad := range []string{"unstructured", "goto $L"} {
		if strings.Contains(got, bad) {
			t.Fatalf("try loop kept fallback marker %q:\n%s", bad, got)
		}
	}
}

// TestExceptionLoopPreservesCatchBreak covers a simple try/catch loop whose
// normal path reaches the latch and whose catch exits the loop with break.
func TestExceptionLoopPreservesCatchBreak(t *testing.T) {
	blocks := []*block{
		// header: lda v1; jnez exit
		tryLoopFlowBlock(0, []int{5, 1},
			isa.Inst{Insn: isa.Table[0x0060], Values: []isa.Value{regOperand(1)}},
			tryLoopTargetInst(0x0051, 5)),
		// protected body
		tryLoopFlowBlock(1, []int{2},
			isa.Inst{Insn: isa.Table[0x0062], Values: []isa.Value{tryLoopImm(1)}},
			isa.Inst{Insn: isa.Table[0x0061], Values: []isa.Value{regOperand(2)}}),
		// normal continuation jumps over the out-of-line handler to the latch
		tryLoopFlowBlock(2, []int{4},
			tryLoopTargetInst(0x004d, 4)),
		// catch exits the loop
		tryLoopFlowBlock(3, []int{5},
			tryLoopTargetInst(0x004d, 5)),
		// latch: update and continue
		tryLoopFlowBlock(4, []int{0},
			isa.Inst{Insn: isa.Table[0x0062], Values: []isa.Value{tryLoopImm(2)}},
			isa.Inst{Insn: isa.Table[0x0061], Values: []isa.Value{regOperand(1)}},
			tryLoopTargetInst(0x004d, 0)),
		tryLoopFlowBlock(5, nil,
			isa.Inst{Insn: isa.Table[0x0065]}),
	}
	c := regionTestCFG(blocks)
	attachTryTestMetadata(c, tryRegion{
		blockStart: 1, blockEnd: 2,
		catches: []tryCatch{{start: 3, end: 4, typeName: "any"}},
	})
	d := newTryLoopTestDctx(t, c, map[uint32]Expr{1: varExpr("i")})
	if d.cfg.loops[0] == nil {
		t.Fatal("try/catch loop was not detected")
	}
	d.emitAll()
	got := StmtsToString(d.stmts)
	if !strings.Contains(got, "while (!") {
		t.Fatalf("loop condition was not structured:\n%s", got)
	}
	if !strings.Contains(got, "} catch ($exception: any) {") || !strings.Contains(got, "break;") {
		t.Fatalf("catch break was not preserved:\n%s", got)
	}
	for _, bad := range []string{"unstructured", "goto $L"} {
		if strings.Contains(got, bad) {
			t.Fatalf("try/catch loop kept fallback marker %q:\n%s", bad, got)
		}
	}
}

// TestSwitchInTryWithNestedCaseHandler covers a switch protected by an outer
// try whose case body contains an inner try/catch. The inner handler block lies
// inside the case range and must be owned by that case, not reject the switch;
// the outer try handler stays outside the case.
func TestSwitchInTryWithNestedCaseHandler(t *testing.T) {
	blocks := []*block{
		syntheticSwitchTestBlock(0, 30, 1),
		syntheticSwitchTestBlock(10, 60, 2),
		syntheticSwitchJumpBlock(20, 70),
		// case 1 protected body
		tryLoopFlowBlock(3, []int{4},
			isa.Inst{Insn: isa.Table[0x0062], Values: []isa.Value{tryLoopImm(1)}},
			isa.Inst{Insn: isa.Table[0x0061], Values: []isa.Value{regOperand(2)}}),
		// normal continuation of the nested try
		tryLoopFlowBlock(4, []int{8},
			tryLoopTargetInst(0x004d, 8)),
		// inner catch handler, still inside the case range
		tryLoopFlowBlock(5, []int{8},
			isa.Inst{Insn: isa.Table[0x0062], Values: []isa.Value{tryLoopImm(9)}},
			isa.Inst{Insn: isa.Table[0x0061], Values: []isa.Value{regOperand(2)}},
			tryLoopTargetInst(0x004d, 8)),
		syntheticCaseBlock(60, 80, 2, 2),
		syntheticCaseBlock(70, 80, 3, 2),
		// switch join
		{start: 80, insts: []isa.Inst{
			{Offset: 80, Insn: isa.Table[0x0060], Values: []isa.Value{regOperand(2)}},
			{Offset: 81, Insn: isa.Table[0x0065]},
		}},
		// outer try/catch handler
		tryLoopFlowBlock(9, nil,
			isa.Inst{Insn: isa.Table[0x0065]}),
	}
	succ := [][]int{{3, 1}, {6, 2}, {7}, {4}, {8}, {8}, {8}, {8}, nil, nil}
	c := buildSyntheticSwitchCFG(blocks, succ)
	c.computeDominators()
	c.computePostDominators()
	c.computeLoops()
	attachTryTestMetadata(c,
		tryRegion{blockStart: 0, blockEnd: 8,
			catches: []tryCatch{{start: 9, end: 10, typeName: "any"}}},
		tryRegion{blockStart: 3, blockEnd: 4,
			catches: []tryCatch{{start: 5, end: 6, typeName: "any"}}},
	)
	d := newTryLoopTestDctx(t, c, map[uint32]Expr{1: varExpr("x")})
	d.emitAll()
	got := StmtsToString(d.stmts)
	if !strings.Contains(got, "switch (v1)") {
		t.Fatalf("switch inside try was not recovered:\n%s", got)
	}
	for _, want := range []string{"case 1:", "case 2:", "default:", "} catch ($exception: any) {"} {
		if !strings.Contains(got, want) {
			t.Fatalf("missing %q in:\n%s", want, got)
		}
	}
	for _, bad := range []string{"unstructured", "goto $L"} {
		if strings.Contains(got, bad) {
			t.Fatalf("switch in try kept fallback marker %q:\n%s", bad, got)
		}
	}
}

// TestRecoverSwitchDeclinesExceptionShapes pins the negative boundary for
// switch recovery: a case try whose handler lies outside the case span, and a
// protected range that crosses multiple cases, must both stay on the explicit
// conditional path.
func TestRecoverSwitchDeclinesExceptionShapes(t *testing.T) {
	newSwitch := func() *cfg {
		blocks := []*block{
			syntheticSwitchTestBlock(0, 30, 1),
			syntheticSwitchTestBlock(10, 40, 2),
			syntheticSwitchJumpBlock(20, 50),
			syntheticCaseBlock(30, 60, 1, 2),
			syntheticCaseBlock(40, 60, 2, 2),
			syntheticCaseBlock(50, 60, 3, 2),
			{start: 60, insts: []isa.Inst{
				{Offset: 60, Insn: isa.Table[0x0060], Values: []isa.Value{regOperand(2)}},
				{Offset: 61, Insn: isa.Table[0x0065]},
			}},
			tryLoopFlowBlock(7, nil, isa.Inst{Insn: isa.Table[0x0065]}),
		}
		succ := [][]int{{3, 1}, {4, 2}, {5}, {6}, {6}, {6}, nil, nil}
		c := buildSyntheticSwitchCFG(blocks, succ)
		c.computeDominators()
		c.computePostDominators()
		c.computeLoops()
		return c
	}
	t.Run("handler outside case", func(t *testing.T) {
		c := newSwitch()
		attachTryTestMetadata(c, tryRegion{
			blockStart: 3, blockEnd: 4,
			catches: []tryCatch{{start: 7, end: 8, typeName: "any"}},
		})
		d := newTestDctx()
		d.cfg = c
		d.env.reg[1] = varExpr("x")
		if plan, ok := d.planSwitch(0, len(c.blocks), nil); ok {
			t.Fatalf("switch with handler outside case was accepted: %+v", plan)
		}
	})
	t.Run("protected range crosses cases", func(t *testing.T) {
		c := newSwitch()
		attachTryTestMetadata(c, tryRegion{
			blockStart: 3, blockEnd: 5,
			catches: []tryCatch{{start: 7, end: 8, typeName: "any"}},
		})
		d := newTestDctx()
		d.cfg = c
		d.env.reg[1] = varExpr("x")
		if plan, ok := d.planSwitch(0, len(c.blocks), nil); ok {
			t.Fatalf("switch with a protected range across cases was accepted: %+v", plan)
		}
	})
}

// TestLoopCrossesSplitTryAllowsClosedOutOfLoopHandler covers a try whose
// protected range starts inside a loop body and whose exception-only handler
// is laid out after the loop. The loop may expand across the split try when
// the handler is closed and cannot be entered or left by normal flow.
func TestLoopCrossesSplitTryAllowsClosedOutOfLoopHandler(t *testing.T) {
	blocks := []*block{
		tryLoopFlowBlock(0, []int{1}),
		tryLoopFlowBlock(1, []int{2}),
		tryLoopFlowBlock(2, []int{3}),
		tryLoopFlowBlock(3, nil),
		tryLoopFlowBlock(4, nil, isa.Inst{Insn: isa.Table[0x0065]}),
	}
	c := &cfg{
		blocks:    blocks,
		reachable: []bool{true, true, true, true, true},
	}
	for i, b := range blocks {
		b.index = i
	}
	attachTryTestMetadata(c, tryRegion{
		blockStart: 1, blockEnd: 3,
		catches: []tryCatch{{start: 4, end: 5, typeName: "any"}},
	})
	d := newTestDctx()
	d.cfg = c
	d.tryEmitted = make([]bool, len(c.tries))
	d.ranges = []emitRangeSpan{{lo: 0, hi: 6}, {lo: 1, hi: 4}}
	l := &loop{header: 0, latch: 2, end: 4}
	if !d.loopCrossesSplitTry(l, 1) {
		t.Fatal("closed out-of-loop handler was rejected")
	}

	// A normal predecessor from outside the handler span means the handler is
	// shared continuation code and must not be swallowed by the loop try.
	blocks[4].pred = []int{0}
	if d.loopCrossesSplitTry(l, 1) {
		t.Fatal("handler with an external normal predecessor was accepted")
	}
	blocks[4].pred = nil

	// A successor outside the handler span means the handler body is open.
	blocks[4].succ = []int{2}
	if d.loopCrossesSplitTry(l, 1) {
		t.Fatal("handler with an external successor was accepted")
	}
}
