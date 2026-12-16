package decomp

import (
	"testing"

	"github.com/elnx/abdec/internal/isa"
)

// testInst builds a decoded instruction from the first ISA table encoding of
// mnemonic. args supplies one scalar per operand: the register index for a
// register operand and the immediate value otherwise.
func probeInst(t *testing.T, mnemonic string, args ...uint32) isa.Inst {
	t.Helper()
	var insn *isa.Insn
	for _, in := range isa.Table {
		if in.Mnemonic == mnemonic {
			insn = in
			break
		}
	}
	if insn == nil {
		t.Fatalf("instruction %q not in ISA table", mnemonic)
	}
	if len(args) != len(insn.Operands) {
		t.Fatalf("%s: %d args for %d operands", mnemonic, len(args), len(insn.Operands))
	}
	vals := make([]isa.Value, len(args))
	for i, a := range args {
		op := insn.Operands[i]
		vals[i] = isa.Value{Kind: op.Kind, Type: isa.ParseImmType(op.Type), IDKind: isa.ParseIDKind(op.IDKind)}
		if op.Kind == isa.Reg {
			vals[i].Reg = a
		} else {
			vals[i].U = uint64(a)
		}
	}
	return isa.Inst{Insn: insn, Values: vals}
}

// testCFG builds a CFG from instruction lists without decoding, so tests can
// state exactly which instructions and edges they mean.
func testCFG(blocks ...[]isa.Inst) *cfg {
	c := &cfg{
		reachable: make([]bool, len(blocks)),
		excSucc:   make([][]int, len(blocks)),
	}
	for i, insts := range blocks {
		c.blocks = append(c.blocks, &block{index: i, insts: insts})
		c.reachable[i] = true
	}
	return c
}

// linkCFG adds normal successor edges.
func linkCFG(c *cfg, from int, to ...int) {
	c.blocks[from].succ = append(c.blocks[from].succ, to...)
	for _, s := range to {
		c.blocks[s].pred = append(c.blocks[s].pred, from)
	}
}

func TestLivenessStraightLine(t *testing.T) {
	// lda v1; sta v0; lda v2; sta v0; lda v0; return
	//
	// The first store to v0 is overwritten before any read and is dead; the
	// second one feeds the following load and is live.
	c := testCFG([]isa.Inst{
		probeInst(t, "lda", 1),
		probeInst(t, "sta", 0),
		probeInst(t, "lda", 2),
		probeInst(t, "sta", 0),
		probeInst(t, "lda", 0),
		probeInst(t, "return"),
	})
	d := newDataflow(c)

	if d.regCount() != 3 {
		t.Fatalf("tracked registers = %d, want 3", d.regCount())
	}
	if d.regLiveAfter(0, 1, 0) {
		t.Error("store to v0 before its overwrite is dead, reported live")
	}
	if !d.regLiveAfter(0, 3, 0) {
		t.Error("store to v0 feeding lda v0 is live, reported dead")
	}
	if !d.liveBefore(0, 0).liveReg(1) {
		t.Error("v1 is live before its load")
	}
	if got := d.liveIn(0); !got.liveReg(1) || !got.liveReg(2) || got.liveReg(0) {
		t.Errorf("live-in = %v, want v1 and v2 but not v0", got.regs)
	}
	if got := d.blockUse(0); !got.liveReg(1) || !got.liveReg(2) || got.liveReg(0) {
		t.Errorf("block use = %v, want v1 and v2", got.regs)
	}
	if got := d.blockDef(0); !got.liveReg(0) || got.liveReg(1) || got.liveReg(2) {
		t.Errorf("block def = %v, want v0 only", got.regs)
	}
	if d.liveBefore(0, 3).liveReg(0) {
		t.Error("v0 is not live before the store that overwrites it")
	}
	if !d.liveBefore(0, 3).acc {
		t.Error("sta reads the accumulator")
	}

	// The block walk must report every instruction in reverse order with the
	// state after it.
	var order []int
	var deadAt []int
	d.walkBlockBack(0, func(inst int, after liveState) bool {
		order = append(order, inst)
		eff := instructionDefUse(&c.blocks[0].insts[inst], d.regCount())
		if eff.writes.has(0) && !after.liveReg(0) {
			deadAt = append(deadAt, inst)
		}
		return true
	})
	wantOrder := []int{5, 4, 3, 2, 1, 0}
	if len(order) != len(wantOrder) {
		t.Fatalf("walk visited %v, want %v", order, wantOrder)
	}
	for i := range wantOrder {
		if order[i] != wantOrder[i] {
			t.Fatalf("walk visited %v, want %v", order, wantOrder)
		}
	}
	if len(deadAt) != 1 || deadAt[0] != 1 {
		t.Fatalf("dead stores reported at %v, want [1]", deadAt)
	}
}

func TestLivenessAccumulator(t *testing.T) {
	// A load that is overwritten before any read is dead.
	c := testCFG([]isa.Inst{
		probeInst(t, "lda", 1),
		probeInst(t, "lda", 2),
		probeInst(t, "return"),
	})
	d := newDataflow(c)
	if d.accLiveAfter(0, 0) {
		t.Error("first load is overwritten before use, reported live")
	}
	if !d.accLiveAfter(0, 1) {
		t.Error("second load feeds return, reported dead")
	}
	if d.liveIn(0).acc {
		t.Error("the entry accumulator is overwritten before any read")
	}
	if got := d.blockDef(0); !got.acc {
		t.Error("block defines the accumulator")
	}
}

func TestLivenessDiamond(t *testing.T) {
	// b0: lda v1; sta v0   b1: lda v0   b2: lda v2   b3: return
	c := testCFG(
		[]isa.Inst{probeInst(t, "lda", 1), probeInst(t, "sta", 0)},
		[]isa.Inst{probeInst(t, "lda", 0)},
		[]isa.Inst{probeInst(t, "lda", 2)},
		[]isa.Inst{probeInst(t, "return")},
	)
	linkCFG(c, 0, 1, 2)
	linkCFG(c, 1, 3)
	linkCFG(c, 2, 3)
	d := newDataflow(c)

	if !d.regLiveIn(1, 0) {
		t.Error("v0 is read in the left branch")
	}
	if d.regLiveIn(2, 0) {
		t.Error("v0 is not read in the right branch")
	}
	if !d.regLiveOut(0, 0) {
		t.Error("the store to v0 is live on the branch that reads it")
	}
	if got := d.liveIn(0); !got.liveReg(1) || !got.liveReg(2) || got.liveReg(0) {
		t.Errorf("live-in = %v, want v1 and v2 but not v0", got.regs)
	}
	if got := d.liveOut(0); !got.liveReg(0) || !got.liveReg(2) {
		t.Errorf("live-out = %v, want v0 and v2", got.regs)
	}
	if d.accLiveIn(0) {
		t.Error("the accumulator is overwritten at the entry of block 0")
	}
}

func TestLivenessLoopBackedge(t *testing.T) {
	// b0: lda v0 -> b1 -> {b0, b2}; b1: lda v1 writes the accumulator;
	// b2: return reads the accumulator. The loop-carried liveness of v1 has to
	// survive the back edge.
	c := testCFG(
		[]isa.Inst{probeInst(t, "lda", 0)},
		[]isa.Inst{probeInst(t, "lda", 1)},
		[]isa.Inst{probeInst(t, "return")},
	)
	linkCFG(c, 0, 1)
	linkCFG(c, 1, 0, 2)
	d := newDataflow(c)

	if !d.regLiveIn(0, 1) {
		t.Error("v1 is live across the loop back edge")
	}
	if !d.accLiveOut(1) {
		t.Error("the accumulator is read on the loop exit path")
	}
	if d.accLiveIn(1) {
		t.Error("the load at the loop head overwrites the accumulator")
	}
	if !d.regLiveAfter(1, 0, 0) {
		t.Error("v0 is read by the next iteration")
	}
}

func TestInstructionDefUse(t *testing.T) {
	lda := probeInst(t, "lda", 3)
	eff := instructionDefUse(&lda, 4)
	if !eff.reads.has(3) || eff.writes.count() != 0 || !eff.writesAcc || eff.readsAcc {
		t.Fatalf("lda effect = %+v", eff)
	}
	sta := probeInst(t, "sta", 2)
	eff = instructionDefUse(&sta, 4)
	if !eff.writes.has(2) || eff.reads.count() != 0 || !eff.readsAcc || eff.writesAcc {
		t.Fatalf("sta effect = %+v", eff)
	}
	mov := probeInst(t, "mov", 1, 2)
	eff = instructionDefUse(&mov, 4)
	if !eff.writes.has(1) || !eff.reads.has(2) || eff.readsAcc || eff.writesAcc {
		t.Fatalf("mov effect = %+v", eff)
	}
}

func TestInstructionDefUseUndecoded(t *testing.T) {
	eff := instructionDefUse(&isa.Inst{Unknown: true}, 4)
	if eff.reads.count() != 4 || eff.writes.count() != 4 || !eff.readsAcc || !eff.writesAcc {
		t.Fatalf("undecoded effect = %+v", eff)
	}
}

func TestInstructionDefUseWithoutDirection(t *testing.T) {
	// A register operand the ISA table does not annotate must count as read and
	// written, never as dead.
	insn := &isa.Insn{Mnemonic: "probe", Operands: []isa.Operand{{Kind: isa.Reg, Name: "v", Dir: isa.DirNone}}}
	in := isa.Inst{Insn: insn, Values: []isa.Value{{Kind: isa.Reg, Reg: 7}}}
	eff := instructionDefUse(&in, 8)
	if !eff.reads.has(7) || !eff.writes.has(7) {
		t.Fatalf("DirNone effect = %+v", eff)
	}
}

func TestLivenessUndecodedInstruction(t *testing.T) {
	// A store before an undecodable instruction stays live: the unknown
	// instruction may read anything.
	c := testCFG([]isa.Inst{
		probeInst(t, "lda", 1),
		probeInst(t, "sta", 0),
		{Unknown: true},
		probeInst(t, "return"),
	})
	d := newDataflow(c)
	if !d.regLiveAfter(0, 1, 0) {
		t.Error("store before an undecoded instruction is live")
	}
	if got := d.blockUse(0); !got.liveReg(1) {
		t.Errorf("block use = %v, want v1", got.regs)
	}
	if got := d.blockDef(0); got.regs.count() != 2 {
		t.Errorf("block def = %v, want both tracked registers", got.regs)
	}
}

func TestLivenessExceptionHandlerConservative(t *testing.T) {
	f, m := openTryFixtureMethod(t, "func_main_0")
	c := buildCFG(f, m.Code.Bytes, m.Code.TryBlocks)
	if len(c.tries) != 1 || len(c.handlers) != 1 {
		t.Fatalf("fixture shape changed: tries=%d handlers=%d", len(c.tries), len(c.handlers))
	}
	d := newDataflow(c)
	if d.regCount() == 0 {
		t.Fatal("fixture method has no tracked registers")
	}

	// A handler may read any register and the accumulator, so its entry is
	// fully live.
	h := c.handlers[0].start
	in := d.liveIn(h)
	if !in.acc {
		t.Error("handler entry: accumulator is not live")
	}
	for r := range uint32(d.regCount()) {
		if !in.liveReg(r) {
			t.Errorf("handler entry: r%d is not live", r)
		}
	}

	// Every point in the protected range is live too: an exception may reach
	// the handler between any two instructions and observe the register file.
	pb := c.tries[0].blockStart
	if len(c.blocks[pb].insts) == 0 {
		t.Fatal("protected block is empty")
	}
	seen := 0
	d.walkBlockBack(pb, func(inst int, after liveState) bool {
		seen++
		if !after.acc {
			t.Errorf("protected block %d instruction %d: accumulator is not live", pb, inst)
		}
		for r := range uint32(d.regCount()) {
			if !after.liveReg(r) {
				t.Errorf("protected block %d instruction %d: r%d is not live", pb, inst, r)
			}
		}
		return true
	})
	if seen != len(c.blocks[pb].insts) {
		t.Fatalf("walked %d instructions, want %d", seen, len(c.blocks[pb].insts))
	}
	if got := d.liveOut(pb); !got.acc {
		t.Error("protected block live-out does not include the accumulator")
	}
}
