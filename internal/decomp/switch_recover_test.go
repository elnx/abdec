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
	if !strings.Contains(got, "return s;") {
		t.Fatalf("sum body lost its return:\n%s", got)
	}
}

func syntheticCaseBlock(start, join int, value int64, slot uint32) *block {
	return &block{start: start, insts: []isa.Inst{
		{Offset: start, Insn: isa.Table[0x62], Values: []isa.Value{{Kind: isa.Imm, Type: isa.ImmI32, I: value}}},
		{Offset: start + 5, Insn: isa.Table[0x61], Values: []isa.Value{{Kind: isa.Reg, Reg: slot}}},
		{Offset: start + 7, Insn: isa.Table[0x4d], Target: join},
	}}
}

func TestRecoverSwitchCommonJoinKeepsAssignmentsAndBreak(t *testing.T) {
	// switch (x) { case 1: v2 = 1; break; case 2: v2 = 2; break;
	//             default: v2 = 3; break; } return v2;
	ldai := func(off int, v int64) isa.Inst {
		return isa.Inst{Offset: off, Insn: isa.Table[0x62], Values: []isa.Value{{Kind: isa.Imm, Type: isa.ImmI32, I: v}}}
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

func syntheticSwitchTestBlock(start, target int, value int64) *block {
	return &block{start: start, insts: []isa.Inst{
		{Offset: start, Insn: isa.Table[0x62], Values: []isa.Value{{Kind: isa.Imm, Type: isa.ImmI32, I: value}}},
		{Offset: start + 5, Insn: isa.Table[0x27], Values: []isa.Value{{Kind: isa.Reg, Reg: 1}}},
		{Offset: start + 8, Insn: isa.Table[0x4f], Target: target},
	}}
}

func syntheticSwitchJumpBlock(start, target int) *block {
	return &block{start: start, insts: []isa.Inst{
		{Offset: start, Insn: isa.Table[0x4d], Target: target},
	}}
}

func buildSyntheticSwitchCFG(blocks []*block, succ [][]int) *cfg {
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
	return c
}

func TestRecoverSwitchMultiBlockCaseInLoop(t *testing.T) {
	// Constructor-shaped switch inside a loop: test chain B1/B2, chain tail B3,
	// case 1 single block B4, case 2 multi-block B5..B7, default B8. Every
	// clause jumps back to loop header B0, so cases must emit continue.
	blocks := []*block{
		{start: 0, insts: []isa.Inst{{Offset: 0, Insn: isa.Table[0x62], Values: []isa.Value{{Kind: isa.Imm, Type: isa.ImmI32, I: 0}}}}},
		syntheticSwitchTestBlock(10, 40, 1),
		syntheticSwitchTestBlock(20, 50, 2),
		syntheticSwitchJumpBlock(30, 80),
		syntheticCaseBlock(40, 0, 1, 2),
		{start: 50, insts: []isa.Inst{
			{Offset: 50, Insn: isa.Table[0x62], Values: []isa.Value{{Kind: isa.Imm, Type: isa.ImmI32, I: 11}}},
			{Offset: 52, Insn: isa.Table[0x61], Values: []isa.Value{{Kind: isa.Reg, Reg: 2}}},
		}},
		{start: 60, insts: []isa.Inst{
			{Offset: 60, Insn: isa.Table[0x62], Values: []isa.Value{{Kind: isa.Imm, Type: isa.ImmI32, I: 12}}},
			{Offset: 62, Insn: isa.Table[0x61], Values: []isa.Value{{Kind: isa.Reg, Reg: 3}}},
		}},
		syntheticSwitchJumpBlock(70, 0),
		syntheticCaseBlock(80, 0, 13, 2),
	}
	succ := [][]int{{}, {4, 2}, {5, 3}, {8}, {0}, {6}, {7}, {0}, {0}}
	c := buildSyntheticSwitchCFG(blocks, succ)
	d := newTestDctx()
	d.cfg = c
	d.env.reg[1] = varExpr("x")
	lp := &loop{header: 0, end: len(blocks), body: newBitset(len(blocks))}
	next, ok := d.recoverSwitch(1, len(blocks), lp)
	if !ok {
		t.Fatal("expected loop switch to be recovered")
	}
	if next != len(blocks) {
		t.Fatalf("resume = %d, want %d", next, len(blocks))
	}
	want := "let v1 = x;\n" +
		"let v2;\n" +
		"let v3;\n" +
		"switch (v1) {\n" +
		"  case 1:\n" +
		"    v2 = 1;\n" +
		"    continue;\n" +
		"  case 2:\n" +
		"    v2 = 11;\n" +
		"    v3 = 12;\n" +
		"    continue;\n" +
		"  default:\n" +
		"    v2 = 13;\n" +
		"    continue;\n" +
		"}\n"
	if got := StmtsToString(d.stmts); got != want {
		t.Fatalf("unexpected loop switch:\n%s\nwant:\n%s", got, want)
	}
}

func TestRecoverSwitchLoopContinueAndBreak(t *testing.T) {
	// Switch inside a loop where case 1 continues to the loop header and the
	// other clauses break out of the switch to join B7.
	blocks := []*block{
		{start: 0, insts: []isa.Inst{{Offset: 0, Insn: isa.Table[0x62], Values: []isa.Value{{Kind: isa.Imm, Type: isa.ImmI32, I: 0}}}}},
		syntheticSwitchTestBlock(10, 40, 1),
		syntheticSwitchTestBlock(20, 50, 2),
		syntheticSwitchJumpBlock(30, 60),
		syntheticCaseBlock(40, 0, 1, 2),
		syntheticCaseBlock(50, 70, 2, 2),
		syntheticCaseBlock(60, 70, 3, 2),
		{start: 70, insts: []isa.Inst{{Offset: 70, Insn: isa.Table[0x64]}}},
	}
	succ := [][]int{{}, {4, 2}, {5, 3}, {6}, {0}, {7}, {7}, nil}
	c := buildSyntheticSwitchCFG(blocks, succ)
	d := newTestDctx()
	d.cfg = c
	d.env.reg[1] = varExpr("x")
	lp := &loop{header: 0, end: len(blocks), body: newBitset(len(blocks))}
	next, ok := d.recoverSwitch(1, len(blocks), lp)
	if !ok {
		t.Fatal("expected mixed loop switch to be recovered")
	}
	if next != 7 {
		t.Fatalf("resume = %d, want 7", next)
	}
	want := "let v1 = x;\n" +
		"let v2;\n" +
		"switch (v1) {\n" +
		"  case 1:\n" +
		"    v2 = 1;\n" +
		"    continue;\n" +
		"  case 2:\n" +
		"    v2 = 2;\n" +
		"    break;\n" +
		"  default:\n" +
		"    v2 = 3;\n" +
		"    break;\n" +
		"}\n"
	if got := StmtsToString(d.stmts); got != want {
		t.Fatalf("unexpected mixed loop switch:\n%s\nwant:\n%s", got, want)
	}
}

func TestRecoverSwitchInvertedSingleCaseInLoop(t *testing.T) {
	// Single-case decode loop: the bytecode branches to the skip/default block
	// on mismatch and falls through into the case body.
	blocks := []*block{
		{start: 0, insts: []isa.Inst{{Offset: 0, Insn: isa.Table[0x62], Values: []isa.Value{{Kind: isa.Imm, Type: isa.ImmI32, I: 0}}}}},
		{start: 10, insts: []isa.Inst{
			{Offset: 10, Insn: isa.Table[0x62], Values: []isa.Value{{Kind: isa.Imm, Type: isa.ImmI32, I: 1}}},
			{Offset: 15, Insn: isa.Table[0x27], Values: []isa.Value{{Kind: isa.Reg, Reg: 1}}},
			{Offset: 18, Insn: isa.Table[0x51], Target: 30},
		}},
		syntheticCaseBlock(20, 0, 1, 2),
		syntheticCaseBlock(30, 0, 2, 2),
	}
	succ := [][]int{{}, {3, 2}, {0}, {0}}
	c := buildSyntheticSwitchCFG(blocks, succ)
	d := newTestDctx()
	d.cfg = c
	d.env.reg[1] = varExpr("x")
	lp := &loop{header: 0, end: len(blocks), body: newBitset(len(blocks))}
	next, ok := d.recoverSwitch(1, len(blocks), lp)
	if !ok {
		t.Fatal("expected inverted single-case loop switch to be recovered")
	}
	if next != len(blocks) {
		t.Fatalf("resume = %d, want %d", next, len(blocks))
	}
	want := "let v1 = x;\n" +
		"let v2;\n" +
		"switch (v1) {\n" +
		"  case 1:\n" +
		"    v2 = 1;\n" +
		"    continue;\n" +
		"  default:\n" +
		"    v2 = 2;\n" +
		"    continue;\n" +
		"}\n"
	if got := StmtsToString(d.stmts); got != want {
		t.Fatalf("unexpected inverted loop switch:\n%s\nwant:\n%s", got, want)
	}
}

func TestSwitchResumeStateDetection(t *testing.T) {
	cases := []struct {
		name string
		expr Expr
		want bool
	}{
		{"resume mode left", &Bin{Op: "==", L: varExpr("$resumeMode"), R: intExpr(1)}, true},
		{"resume mode right", &Bin{Op: "!=", L: intExpr(1), R: varExpr("$resumeMode")}, true},
		{"negated guard", &Un{Op: "!", X: &Bin{Op: "===", L: intExpr(0), R: varExpr("$resumeMode")}}, true},
		{"resume value", &Bin{Op: "===", L: varExpr("$resume"), R: nullExpr()}, true},
		{"raw mention", &Raw{Text: "check($resumeMode)"}, true},
		{"similar name", &Bin{Op: "==", L: varExpr("$resumeModeX"), R: intExpr(1)}, false},
		{"user variable", &Bin{Op: "==", L: varExpr("mode"), R: intExpr(1)}, false},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			if got := switchExprHasResumeState(tc.expr); got != tc.want {
				t.Fatalf("switchExprHasResumeState(%s) = %v, want %v", exprString(tc.expr), got, tc.want)
			}
		})
	}
}

// syntheticResumeGuardLoopCFG builds a loop whose body starts with a compiler
// resume guard:
//
//	getresumemode; sta v1; ldai mode; eq v1; jeqz normal
//	guard: lda v2; throw/return
//	normal: ldai 2; sta v3; jmp loop
//
// The guard branch is inverted from switch recovery's point of view, so the
// single-test loop-switch path used to intercept it before emitConditional.
func syntheticResumeGuardLoopCFG(mode int64, terminal uint16) *cfg {
	blocks := []*block{
		{start: 0, insts: []isa.Inst{
			{Offset: 0, Insn: isa.Table[0x0060], Values: []isa.Value{regOperand(0)}},
			{Offset: 2, Insn: isa.Table[0x0051], Target: 60},
		}},
		{start: 10, insts: []isa.Inst{
			{Offset: 10, Insn: isa.Table[0x00c0]},
			{Offset: 11, Insn: isa.Table[0x0061], Values: []isa.Value{regOperand(1)}},
			{Offset: 13, Insn: isa.Table[0x0062], Values: []isa.Value{{Kind: isa.Imm, Type: isa.ImmI32, I: mode}}},
			{Offset: 18, Insn: isa.Table[0x000f], Values: []isa.Value{immOperand(0), regOperand(1)}},
			{Offset: 21, Insn: isa.Table[0x004f], Target: 40},
		}},
		{start: 20, insts: []isa.Inst{
			{Offset: 20, Insn: isa.Table[0x0060], Values: []isa.Value{regOperand(2)}},
			{Offset: 22, Insn: isa.Table[terminal]},
		}},
		{start: 40, insts: []isa.Inst{
			{Offset: 40, Insn: isa.Table[0x0062], Values: []isa.Value{{Kind: isa.Imm, Type: isa.ImmI32, I: 2}}},
			{Offset: 45, Insn: isa.Table[0x0061], Values: []isa.Value{regOperand(3)}},
			{Offset: 47, Insn: isa.Table[0x004d], Target: 0},
		}},
		// The loop body writes v3; the exit reads it so the write is live at
		// the header and the emitted backedge update keeps it.
		{start: 60, insts: []isa.Inst{
			{Offset: 60, Insn: isa.Table[0x0060], Values: []isa.Value{regOperand(3)}},
			{Offset: 62, Insn: isa.Table[0x0064]},
		}},
	}
	succ := [][]int{{4, 1}, {3, 2}, nil, {0}, nil}
	c := buildSyntheticSwitchCFG(blocks, succ)
	c.computeDominators()
	c.computePostDominators()
	c.computeLoops()
	return c
}

func TestSwitchRecoveryDeclinesResumeGuardInLoop(t *testing.T) {
	for _, tc := range []struct {
		name     string
		mode     int64
		terminal uint16
	}{
		{"async throw await", 1, 0xfe00},
	} {
		t.Run(tc.name, func(t *testing.T) {
			c := syntheticResumeGuardLoopCFG(tc.mode, tc.terminal)
			lp := c.loops[0]
			if lp == nil {
				t.Fatal("synthetic loop was not detected")
			}
			probe := newTestDctx()
			probe.cfg = c
			probe.env.reg[2] = varExpr("$await0")
			if _, ok := probe.recoverSwitch(1, len(c.blocks), lp); ok {
				t.Fatal("switch recovery accepted a generator resume guard")
			}

			d := newTestDctx()
			d.cfg = syntheticResumeGuardLoopCFG(tc.mode, tc.terminal)
			d.features.Async = true
			d.env.reg[2] = varExpr("$await0")
			d.emitAll()
			d.stmts = d.finishGenerator(d.stmts)
			if !d.emitted[2] {
				t.Fatal("resume guard body block was not consumed")
			}
			text := StmtsToString(d.stmts)
			for _, bad := range []string{"switch", "$resume", "generator.throw()", "generator.return()", "throw $await0"} {
				if strings.Contains(text, bad) {
					t.Fatalf("async resume guard leaked %q:\n%s", bad, text)
				}
			}
			if !strings.Contains(text, "v3 = 2;") {
				t.Fatalf("normal path after resume guard was lost:\n%s", text)
			}
			if d.need[generatorResumeMode] {
				t.Fatal("dangling $resumeMode declaration")
			}
		})
	}
}

func TestRecoverSwitchMultiBlockCasesOutsideLoop(t *testing.T) {
	// switch (x) { case 1: v2 = 11; v2 = 12; break; case 2: v2 = 21; break;
	//             default: v2 = 31; break; } return v2;
	blocks := []*block{
		syntheticSwitchTestBlock(0, 30, 1),
		syntheticSwitchTestBlock(10, 50, 2),
		syntheticSwitchJumpBlock(20, 60),
		{start: 30, insts: []isa.Inst{
			{Offset: 30, Insn: isa.Table[0x62], Values: []isa.Value{{Kind: isa.Imm, Type: isa.ImmI32, I: 11}}},
			{Offset: 32, Insn: isa.Table[0x61], Values: []isa.Value{{Kind: isa.Reg, Reg: 2}}},
		}},
		{start: 40, insts: []isa.Inst{
			{Offset: 40, Insn: isa.Table[0x62], Values: []isa.Value{{Kind: isa.Imm, Type: isa.ImmI32, I: 12}}},
			{Offset: 42, Insn: isa.Table[0x61], Values: []isa.Value{{Kind: isa.Reg, Reg: 2}}},
			{Offset: 44, Insn: isa.Table[0x4d], Target: 100},
		}},
		syntheticCaseBlock(50, 100, 21, 2),
		syntheticCaseBlock(60, 100, 31, 2),
		{start: 100, insts: []isa.Inst{
			{Offset: 100, Insn: isa.Table[0x60], Values: []isa.Value{{Kind: isa.Reg, Reg: 2}}},
			{Offset: 102, Insn: isa.Table[0x64]},
		}},
	}
	succ := [][]int{{3, 1}, {5, 2}, {6}, {4}, {7}, {7}, {7}, nil}
	c := buildSyntheticSwitchCFG(blocks, succ)
	c.computeDominators()
	c.computePostDominators()
	d := newTestDctx()
	d.cfg = c
	d.env.reg[1] = varExpr("x")
	next, ok := d.recoverSwitch(0, len(blocks), nil)
	if !ok {
		t.Fatal("multi-block switch outside loop was declined")
	}
	if next != 7 {
		t.Fatalf("resume = %d, want 7", next)
	}
	got := StmtsToString(d.stmts)
	for _, want := range []string{"switch (v1)", "case 1:", "v2 = 12;", "break;", "case 2:", "v2 = 21;", "default:", "v2 = 31;"} {
		if !strings.Contains(got, want) {
			t.Fatalf("switch output missing %q:\n%s", want, got)
		}
	}
	for _, bad := range []string{"goto", "unstructured", "$L"} {
		if strings.Contains(got, bad) {
			t.Fatalf("switch output left fallback %q:\n%s", bad, got)
		}
	}
}

func TestRecoverSwitchGroupedCaseLabels(t *testing.T) {
	// switch (x) { case 1: case 3: v2 = 1; break; default: v2 = 2; break; }
	// case 1 and case 3 share one body block, as the compiler emits for
	// adjacent labels with fallthrough.
	blocks := []*block{
		syntheticSwitchTestBlock(0, 30, 1),
		syntheticSwitchTestBlock(10, 30, 3),
		syntheticSwitchJumpBlock(20, 40),
		syntheticCaseBlock(30, 60, 1, 2),
		syntheticCaseBlock(40, 60, 2, 2),
		{start: 60, insts: []isa.Inst{{Offset: 60, Insn: isa.Table[0x64]}}},
	}
	succ := [][]int{{3, 1}, {3, 2}, {4}, {5}, {5}, nil}
	c := buildSyntheticSwitchCFG(blocks, succ)
	c.computeDominators()
	c.computePostDominators()
	d := newTestDctx()
	d.cfg = c
	d.env.reg[1] = varExpr("x")
	if _, ok := d.recoverSwitch(0, len(blocks), nil); !ok {
		t.Fatal("grouped case labels switch was declined")
	}
	got := StmtsToString(d.stmts)
	for _, want := range []string{"switch (v1)", "case 1:", "case 3:", "default:", "v2 = 1;", "v2 = 2;"} {
		if !strings.Contains(got, want) {
			t.Fatalf("grouped switch missing %q:\n%s", want, got)
		}
	}
	if strings.Count(got, "v2 = 1;") != 1 {
		t.Fatalf("shared case body duplicated or lost:\n%s", got)
	}
}

func TestSwitchCaseCondConstantLikeLabels(t *testing.T) {
	code := varExpr("code")
	state := &Prop{Obj: varExpr("snap"), Name: "state"}
	cfgConst := varExpr("CB_TX_CONFIGED")
	enumMember := &Prop{Obj: varExpr("ProbeState"), Name: "RUNNING"}

	value, discr, ok := switchCaseCond(&Bin{Op: "===", L: code, R: cfgConst})
	if !ok || exprString(value) != "CB_TX_CONFIGED" || exprString(discr) != "code" {
		t.Fatalf("constant-like identifier label not recognized: ok=%v value=%v discr=%v", ok, exprString(value), exprString(discr))
	}
	value, discr, ok = switchCaseCond(&Bin{Op: "===", L: state, R: enumMember})
	if !ok || exprString(value) != "ProbeState.RUNNING" || exprString(discr) != "snap.state" {
		t.Fatalf("enum property label not recognized: ok=%v value=%v discr=%v", ok, exprString(value), exprString(discr))
	}
	if _, _, ok := switchCaseCond(&Bin{Op: "===", L: varExpr("x"), R: varExpr("y")}); ok {
		t.Fatal("ordinary variable equality was claimed as a switch case")
	}
	if _, _, ok := switchCaseCond(&Bin{Op: "===", L: varExpr("CB_TX_A"), R: varExpr("CB_TX_B")}); ok {
		t.Fatal("ambiguous two-label equality was claimed as a switch case")
	}
}

func TestRecoverSwitchDeclinesAmbiguousCaseFallthrough(t *testing.T) {
	// Case 1 falls into the case 2 entry instead of the switch join; without
	// proving that this is an intentional source fallthrough the recovery must
	// stay fail-closed.
	blocks := []*block{
		syntheticSwitchTestBlock(0, 30, 1),
		syntheticSwitchTestBlock(10, 40, 2),
		syntheticSwitchJumpBlock(20, 50),
		{start: 30, insts: []isa.Inst{
			{Offset: 30, Insn: isa.Table[0x62], Values: []isa.Value{{Kind: isa.Imm, Type: isa.ImmI32, I: 11}}},
			{Offset: 32, Insn: isa.Table[0x61], Values: []isa.Value{{Kind: isa.Reg, Reg: 2}}},
		}},
		syntheticCaseBlock(40, 60, 21, 2),
		syntheticCaseBlock(50, 60, 31, 2),
		{start: 60, insts: []isa.Inst{{Offset: 60, Insn: isa.Table[0x64]}}},
	}
	succ := [][]int{{3, 1}, {4, 2}, {5}, {4}, {6}, {6}, nil}
	c := buildSyntheticSwitchCFG(blocks, succ)
	c.computeDominators()
	c.computePostDominators()
	d := newTestDctx()
	d.cfg = c
	d.env.reg[1] = varExpr("x")
	if _, ok := d.recoverSwitch(0, len(blocks), nil); ok {
		t.Fatal("ambiguous case fallthrough was recovered as a switch")
	}
}
