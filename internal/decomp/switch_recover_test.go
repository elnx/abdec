package decomp

import (
	"os"
	"strings"
	"testing"

	"github.com/elnx/abdec/internal/abc"
	"github.com/elnx/abdec/internal/isa"
)

func openControlFlowMethod(t *testing.T, name string) (*abc.File, *abc.Method) {
	t.Helper()
	data, err := os.ReadFile("../../testdata/control_flow.abc")
	if err != nil {
		t.Fatal(err)
	}
	f, err := abc.Open(data)
	if err != nil {
		t.Fatal(err)
	}
	for _, c := range f.Classes {
		for _, m := range c.Methods {
			if m.Name == name {
				return f, m
			}
		}
	}
	t.Fatalf("method %s not found", name)
	return nil, nil
}

func TestRecoverSwitchPick(t *testing.T) {
	f, m := openControlFlowMethod(t, "#*#pick")
	res, err := Method(f, m)
	if err != nil {
		t.Fatal(err)
	}
	want := "let v5 = a3;\n" +
		"switch (v5) {\n" +
		"  case 1:\n" +
		"    return \"one\";\n" +
		"  case 2:\n" +
		"    return \"two\";\n" +
		"  default:\n" +
		"    return \"other\";\n" +
		"}\n"
	if got := StmtsToString(res.Stmts); got != want {
		t.Fatalf("unexpected switch output:\n%s\nwant:\n%s", got, want)
	}
}

func TestRecoverSwitchLeavesOrdinaryIfAlone(t *testing.T) {
	// sum compares with <, not equality, so the comparison chain must stay
	// under the ordinary emitter.
	f, m := openControlFlowMethod(t, "#*#sum")
	res, err := Method(f, m)
	if err != nil {
		t.Fatal(err)
	}
	got := StmtsToString(res.Stmts)
	if strings.Contains(got, "switch") {
		t.Fatalf("ordinary conditional was rewritten as a switch:\n%s", got)
	}
	if !strings.Contains(got, "return v5;") {
		t.Fatalf("sum body lost its return:\n%s", got)
	}
}

func syntheticCaseBlock(start, join int, value int64, slot uint32) *block {
	return &block{start: start, insts: []isa.Inst{
		{Offset: start, Insn: isa.Table[0x62], Values: []isa.Value{{Kind: isa.Imm, Type: "i32", I: value}}},
		{Offset: start + 5, Insn: isa.Table[0x61], Values: []isa.Value{{Kind: isa.Reg, Reg: slot}}},
		{Offset: start + 7, Insn: isa.Table[0x4d], Target: join},
	}}
}

func TestRecoverSwitchCommonJoinKeepsAssignmentsAndBreak(t *testing.T) {
	// switch (x) { case 1: v2 = 1; break; case 2: v2 = 2; break;
	//             default: v2 = 3; break; } return v2;
	ldai := func(off int, v int64) isa.Inst {
		return isa.Inst{Offset: off, Insn: isa.Table[0x62], Values: []isa.Value{{Kind: isa.Imm, Type: "i32", I: v}}}
	}
	test := func(start, target int, value int64) *block {
		return &block{start: start, insts: []isa.Inst{
			ldai(start, value),
			{Offset: start + 5, Insn: isa.Table[0x27], Values: []isa.Value{{Kind: isa.Reg, Reg: 1}}},
			{Offset: start + 8, Insn: isa.Table[0x4f], Target: target},
		}}
	}
	blocks := []*block{
		test(0, 30, 1),
		test(10, 40, 2),
		{start: 20, insts: []isa.Inst{{Offset: 20, Insn: isa.Table[0x4d], Target: 50}}},
		syntheticCaseBlock(30, 60, 1, 2),
		syntheticCaseBlock(40, 60, 2, 2),
		syntheticCaseBlock(50, 60, 3, 2),
		{start: 60, insts: []isa.Inst{
			{Offset: 60, Insn: isa.Table[0x60], Values: []isa.Value{{Kind: isa.Reg, Reg: 2}}},
			{Offset: 62, Insn: isa.Table[0x64]},
		}},
	}
	succ := [][]int{{3, 1}, {4, 2}, {5}, {6}, {6}, {6}, nil}
	c := &cfg{
		blocks:    blocks,
		byOffset:  map[int]int{},
		reachable: make([]bool, len(blocks)),
		loops:     map[int]*loop{},
		ipdom:     make([]int, len(blocks)),
	}
	for i, b := range blocks {
		b.index = i
		b.succ = succ[i]
		c.byOffset[b.start] = i
		c.reachable[i] = true
	}
	for i := range blocks {
		for _, s := range blocks[i].succ {
			blocks[s].pred = append(blocks[s].pred, i)
		}
	}
	d := newTestDctx()
	d.cfg = c
	d.env.reg[1] = varExpr("x")
	d.emitRange(0, len(blocks), nil)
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
		"}\n" +
		"return v2;\n"
	if got := StmtsToString(d.stmts); got != want {
		t.Fatalf("unexpected synthetic switch:\n%s\nwant:\n%s", got, want)
	}
}
