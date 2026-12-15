package decomp

import (
	"strings"
	"testing"

	"github.com/elnx/abdec/internal/isa"
)

// liveMergeDiamondBlocks builds the canonical if/else diamond whose join only
// reads v0: v0 is live at the join, v1 is dead, and the accumulator is
// overwritten there before any read.
func liveMergeDiamondBlocks() []*block {
	jnez := flowInsn("jnez")
	jmp := flowInsn("jmp")
	ldai := flowInsn("ldai")
	lda := flowInsn("lda")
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
		{index: 3, start: 3, insts: []isa.Inst{
			{Offset: 7, Insn: lda, Values: []isa.Value{regOperand(0)}},
			{Offset: 8, Insn: ret},
		}, pred: []int{1, 2}},
	}
}

// TestLiveRegsAtFiltersDeadJoinRegister keeps the join's live register and
// drops the one it overwrites first.
func TestLiveRegsAtFiltersDeadJoinRegister(t *testing.T) {
	d := regionIfTestCtx(liveMergeDiamondBlocks())
	got := d.liveRegsAt(3, map[uint32]bool{0: true, 1: true})
	if len(got) != 1 || !got[0] {
		t.Fatalf("liveRegsAt(3) = %v, want only register 0", got)
	}
	if d.accLiveAt(3) {
		t.Fatal("join overwrites the accumulator before reading it")
	}
}

// TestLiveRegsAtKeepsUntrackedRegister stays conservative for a register the
// model has no bit for: the CFG only mentions v0 and v1, so a query about v5
// must keep it live.
func TestLiveRegsAtKeepsUntrackedRegister(t *testing.T) {
	d := regionIfTestCtx(liveMergeDiamondBlocks())
	if n := d.liveness().regCount(); n != 2 {
		t.Fatalf("tracked registers = %d, want 2", n)
	}
	got := d.liveRegsAt(3, map[uint32]bool{5: true})
	if len(got) != 1 || !got[5] {
		t.Fatalf("liveRegsAt(3) = %v, want the untracked register kept", got)
	}
}

// TestAccLiveAtJoinReadingAccumulator checks the opposite join, which returns
// the accumulator: the accumulator stays live, so the caller must keep its
// temporary.
func TestAccLiveAtJoinReadingAccumulator(t *testing.T) {
	blocks := liveMergeDiamondBlocks()
	blocks[3].insts = blocks[3].insts[:1]
	blocks[3].insts[0] = isa.Inst{Offset: 7, Insn: flowInsn("return")}
	d := regionIfTestCtx(blocks)
	if !d.accLiveAt(3) {
		t.Fatal("join returning the accumulator reports it dead")
	}
}

// TestCaptureBranchEmptyAccNameSkipsAccWriteback pins the writeback contract:
// an empty accumulator name means the join never reads the accumulator, so an
// arm writes registers back but emits no accumulator assignment.
func TestCaptureBranchEmptyAccNameSkipsAccWriteback(t *testing.T) {
	d := newTestDctx()
	d.env = &env{reg: map[uint32]Expr{0: varExpr("v0")}}
	stmts := d.captureBranch(map[uint32]bool{0: true}, "", d.env.clone(), func() {
		d.env.reg[0] = intExpr(1)
		d.env.acc = intExpr(2)
	})
	got := StmtsToString(stmts)
	if !strings.Contains(got, "v0 = 1;") {
		t.Fatalf("live register writeback missing:\n%s", got)
	}
	if strings.Contains(got, "$acc") {
		t.Fatalf("empty accumulator name still emitted a writeback:\n%s", got)
	}

	d.env = &env{reg: map[uint32]Expr{}}
	stmts = d.captureBranch(nil, "$acc0", d.env.clone(), func() {
		d.env.acc = intExpr(2)
	})
	if got := StmtsToString(stmts); !strings.Contains(got, "$acc0 = 2;") {
		t.Fatalf("named accumulator writeback missing:\n%s", got)
	}
}

// TestDeadJoinAccumulatorDroppedFromFixture decompiles an existing
// accumulator diamond: its join reads only v0, so neither the accumulator
// temporary nor the arm writebacks to it are emitted.
func TestDeadJoinAccumulatorDroppedFromFixture(t *testing.T) {
	const path = "../../testdata/temp_reduce.abc"
	got := StmtsToString(decompileBeforeTemps(t, path, "#*#accCond"))
	want := "let v0;\n" +
		"if (!!a3) {\n" +
		"  v0 = false;\n" +
		"} else {\n" +
		"  v0 = true;\n" +
		"}\n" +
		"if (v0) {\n" +
		"  return 1;\n" +
		"}\n" +
		"return v0;\n"
	if got != want {
		t.Fatalf("dead join accumulator was not removed:\n--- got ---\n%s\n--- want ---\n%s", got, want)
	}
}

// TestLiveJoinAccumulatorKeptFromFixture guards the conservative direction: a
// conditional inside a try body stays fully live, so its accumulator
// temporary must survive.
func TestLiveJoinAccumulatorKeptFromFixture(t *testing.T) {
	got := StmtsToString(decompileBeforeTemps(t, "../../testdata/finally_probe.abc", "#*#cleanupProbe"))
	if !strings.Contains(got, "$acc") {
		t.Fatalf("protected conditional lost its accumulator temporary:\n%s", got)
	}
}
