package decomp

import (
	"strings"
	"testing"

	"github.com/elnx/abdec/internal/isa"
)

// syntheticInvertedSwitchTestBlock compares the discriminant against a constant
// and branches to target when the values differ. The fallthrough is therefore
// the case body and a taken backward branch is the loop's default path.
func syntheticInvertedSwitchTestBlock(start, target int, value int64, slot uint32) *block {
	return &block{start: start, insts: []isa.Inst{
		{Offset: start, Insn: isa.Table[0x62], Values: []isa.Value{{Kind: isa.Imm, Type: isa.ImmI32, I: value}}},
		{Offset: start + 5, Insn: isa.Table[0x27], Values: []isa.Value{{Kind: isa.Reg, Reg: slot}}},
		{Offset: start + 8, Insn: isa.Table[0x51], Target: target},
	}}
}

// protobufSwitchLoopCFG models the protobuf decode shape: a loop header, a
// comparison chain whose last test branches back to the header on mismatch, and
// single-block case bodies that all continue the loop.
func protobufSwitchLoopCFG() *cfg {
	blocks := []*block{
		{start: 0, insts: []isa.Inst{
			{Offset: 0, Insn: isa.Table[0x62], Values: []isa.Value{{Kind: isa.Imm, Type: isa.ImmI32, I: 0}}},
			{Offset: 5, Insn: isa.Table[0x4f], Target: 70},
		}},
		syntheticSwitchTestBlock(10, 50, 1),
		syntheticSwitchTestBlock(20, 60, 2),
		syntheticInvertedSwitchTestBlock(30, 0, 3, 1),
		syntheticCaseBlock(40, 0, 1, 2),
		syntheticCaseBlock(50, 0, 2, 2),
		syntheticCaseBlock(60, 0, 3, 2),
		{start: 70, insts: []isa.Inst{{Offset: 70, Insn: isa.Table[0x64]}}},
	}
	succ := [][]int{{7, 1}, {4, 2}, {5, 3}, {0, 6}, {0}, {0}, {0}, nil}
	c := buildSyntheticSwitchCFG(blocks, succ)
	c.computeDominators()
	c.computePostDominators()
	c.computeLoops()
	return c
}

// TestProtobufDecodeLoopRecoveredAsSwitch is the regression for the decode shape
// that used to fall back to an unstructured conditional jump: a long comparison
// chain under a loop with a default that only continues the loop.
func TestProtobufDecodeLoopRecoveredAsSwitch(t *testing.T) {
	c := protobufSwitchLoopCFG()
	if c.loops[0] == nil {
		t.Fatal("synthetic decode loop was not detected")
	}
	d := newTestDctx()
	d.cfg = c
	d.features = classifyCFG(c)
	d.env.reg[1] = varExpr("x")
	d.emitAll()
	text := StmtsToString(d.stmts)
	if strings.Contains(text, "unstructured conditional jump") {
		t.Fatalf("decode loop still needs a fallback jump:\n%s", text)
	}
	if !strings.Contains(text, "switch (v1)") {
		t.Fatalf("decode loop was not recovered as a switch:\n%s", text)
	}
	for _, want := range []string{"case 1:", "case 2:", "case 3:", "continue;"} {
		if !strings.Contains(text, want) {
			t.Fatalf("decode switch lost %q:\n%s", want, text)
		}
	}
}

func regionSwitchCommonJoinCFG() *cfg {
	blocks := []*block{
		syntheticSwitchTestBlock(0, 30, 1),
		syntheticSwitchTestBlock(10, 40, 2),
		syntheticSwitchJumpBlock(20, 50),
		syntheticCaseBlock(30, 60, 1, 2),
		syntheticCaseBlock(40, 60, 2, 2),
		syntheticCaseBlock(50, 60, 3, 2),
		{start: 60, insts: []isa.Inst{{Offset: 60, Insn: isa.Table[0x64]}}},
	}
	succ := [][]int{{3, 1}, {4, 2}, {5}, {6}, {6}, {6}, nil}
	return buildSyntheticSwitchCFG(blocks, succ)
}

func TestRegionSwitchEmitterClaimsConditionalRegion(t *testing.T) {
	c := regionSwitchCommonJoinCFG()
	c.computeDominators()
	c.computePostDominators()
	d := newTestDctx()
	d.cfg = c
	d.env.reg[1] = varExpr("x")
	r := &region{kind: regionIf, lo: 0, hi: 6, cond: 0, join: 6}
	next, ok := d.emitRegionSwitch(r, 0, len(c.blocks), nil)
	if !ok {
		t.Fatal("conditional region with a switch chain was declined")
	}
	if next != 6 {
		t.Fatalf("resume = %d, want 6", next)
	}
	want := "let v1 = x;\n" +
		"let v2;\n" +
		"switch (v1) {\n" +
		"  case 1:\n" +
		"    v2 = 1;\n" +
		"    break;\n" +
		"  case 2:\n" +
		"    v2 = 2;\n" +
		"    break;\n" +
		"  default:\n" +
		"    v2 = 3;\n" +
		"    break;\n" +
		"}\n"
	if got := StmtsToString(d.stmts); got != want {
		t.Fatalf("unexpected region switch:\n%s\nwant:\n%s", got, want)
	}
	for b := range 6 {
		if !d.emitted[b] {
			t.Fatalf("region switch did not consume block %d", b)
		}
	}
}

func TestRegionSwitchEmitterDeclinesPartialOrNonSwitchRegion(t *testing.T) {
	c := regionSwitchCommonJoinCFG()
	c.computeDominators()
	c.computePostDominators()
	cases := []struct {
		name string
		r    *region
	}{
		{"join mismatch", &region{kind: regionIf, lo: 0, hi: 5, cond: 0, join: 5}},
		{"loop header", &region{kind: regionLoop, lo: 0, hi: 6, join: 6}},
		{"late start", &region{kind: regionIf, lo: 1, hi: 6, cond: 1, join: 6}},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			d := newTestDctx()
			d.cfg = c
			d.env.reg[1] = varExpr("x")
			if _, ok := d.emitRegionSwitch(tc.r, 0, len(c.blocks), nil); ok {
				t.Fatal("emitter claimed a region it cannot consume exactly")
			}
			if len(d.stmts) != 0 || len(d.emitted) != 0 {
				t.Fatalf("declined emitter mutated state: stmts=%d emitted=%d", len(d.stmts), len(d.emitted))
			}
		})
	}
}

func TestSwitchRecoveryDeclinesRegionItWouldSplit(t *testing.T) {
	c := regionSwitchCommonJoinCFG()
	c.computeDominators()
	c.computePostDominators()
	// A structured loop that starts inside the proven switch range but ends
	// after it belongs to the loop emitter; consuming only part of it would
	// desynchronize the region tree.
	loopR := &region{kind: regionLoop, lo: 3, hi: 7, loop: &loop{header: 3, end: 7}}
	d := newTestDctx()
	d.cfg = c
	d.regions = &region{kind: regionSeq, children: []*region{loopR}}
	d.env.reg[1] = varExpr("x")
	if _, ok := d.recoverSwitch(0, len(c.blocks), nil); ok {
		t.Fatal("switch recovery claimed a range that splits a structured loop")
	}
	if len(d.stmts) != 0 {
		t.Fatalf("declined switch emitted statements:\n%s", StmtsToString(d.stmts))
	}
}
