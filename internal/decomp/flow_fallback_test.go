package decomp

import (
	"os"
	"strings"
	"testing"

	"github.com/elnx/abdec/internal/abc"
	"github.com/elnx/abdec/internal/isa"
)

// openAbcFixture loads one of the bytecode fixtures from testdata.
func openAbcFixture(t *testing.T, name string) *abc.File {
	t.Helper()
	data, err := os.ReadFile("../../testdata/" + name)
	if err != nil {
		t.Fatal(err)
	}
	f, err := abc.Open(data)
	if err != nil {
		t.Fatal(err)
	}
	return f
}

// fixtureMethod returns the named method of the _GLOBAL record.
func fixtureMethod(t *testing.T, f *abc.File, name string) *abc.Method {
	t.Helper()
	for _, c := range f.Classes {
		if c.Name != "_GLOBAL" {
			continue
		}
		for _, m := range c.Methods {
			if m.Name == name {
				return m
			}
		}
	}
	t.Fatalf("method %q not found", name)
	return nil
}

// stmtTreeLabelNames collects every label defined in a statement tree.
func stmtTreeLabelNames(stmts []Stmt) map[string]bool {
	out := map[string]bool{}
	forEachStmt(stmts, func(s Stmt) {
		if l, ok := s.(*Label); ok {
			out[l.Name] = true
		}
	})
	return out
}

// stmtTreeGotoNames collects every goto target in a statement tree.
func stmtTreeGotoNames(stmts []Stmt) []string {
	var out []string
	forEachStmt(stmts, func(s Stmt) {
		if g, ok := s.(*Goto); ok {
			out = append(out, g.Name)
		}
	})
	return out
}

func TestLabelAndGotoRender(t *testing.T) {
	got := StmtsToString([]Stmt{
		&Label{Name: "$L7", Note: "unstructured entry"},
		&Goto{Name: "$L7"},
	})
	if want := "$L7: // unstructured entry\ngoto $L7;\n"; got != want {
		t.Fatalf("got:\n%s\nwant:\n%s", got, want)
	}
	if got, want := StmtsToString([]Stmt{&Label{Name: "$L3"}}), "$L3:\n"; got != want {
		t.Fatalf("got:%q want:%q", got, want)
	}
}

func TestExplicitConditionalEmitsBothSuccessors(t *testing.T) {
	blocks := []*block{jumpBlock(0, 0), jumpBlock(1, 1), jumpBlock(2, 2)}

	// The false branch is the next block in the linear walk.
	d := loopTestCtx(blocks)
	d.emitExplicitConditional(varExpr("c"), 2, 1)
	want := "if (c) {\n  goto $L2;\n}\n"
	if got := StmtsToString(d.stmts); got != want {
		t.Fatalf("fallthrough form:\n%s\nwant:\n%s", got, want)
	}

	// When the false branch was emitted elsewhere, both edges need a goto.
	e := loopTestCtx(blocks)
	e.emitted[1] = true
	e.emitExplicitConditional(varExpr("c"), 2, 1)
	want = "if (c) {\n  goto $L2;\n} else {\n  goto $L1;\n}\n"
	if got := StmtsToString(e.stmts); got != want {
		t.Fatalf("explicit form:\n%s\nwant:\n%s", got, want)
	}
}

func TestCoverageEmitsSkippedBlock(t *testing.T) {
	// Block 0 jumps past the emitted range to block 3. The jump becomes an
	// explicit goto, and block 3 is reachable but outside the range, so the
	// coverage pass must still emit it with a label.
	blocks := []*block{jumpBlock(0, 3), jumpBlock(1, 1), jumpBlock(2, 2), jumpBlock(3, 3)}
	d := loopTestCtx(blocks)
	d.emitRange(0, 2, nil)
	got := StmtsToString(d.stmts)
	if !strings.Contains(got, "// unstructured jump to block 3") || !strings.Contains(got, "goto $L3;") {
		t.Fatalf("jump outside the range was dropped:\n%s", got)
	}
	if d.emitted[3] {
		t.Fatal("block 3 was emitted by the range walk")
	}
	d.emitCoverage()
	d.verifyCoverage()
	if !d.emitted[3] {
		t.Fatal("coverage pass did not emit reachable block 3")
	}
	got = StmtsToString(d.stmts)
	if !strings.Contains(got, "$L3: // unstructured entry") {
		t.Fatalf("missing coverage label:\n%s", got)
	}
	if n := strings.Count(got, "$L2:"); n != 1 {
		t.Fatalf("block 3 label emitted %d times:\n%s", n, got)
	}
}

// TestFixtureBlockCoverage asserts the block-coverage invariant on every
// fixture: after the coverage pass every reachable block is emitted, and every
// explicit goto lands on a label defined in the same method.
func TestFixtureBlockCoverage(t *testing.T) {
	fixtures := []string{
		"control_flow.abc",
		"short_circuit.abc",
		"structure_default_api.abc",
		"flow_fallback.abc",
	}
	for _, name := range fixtures {
		t.Run(name, func(t *testing.T) {
			f := openAbcFixture(t, name)
			for _, c := range f.Classes {
				for _, m := range c.Methods {
					if m.Code == nil || len(m.Code.Bytes) == 0 {
						continue
					}
					d := decompileMethod(f, m)
					for i := range d.cfg.blocks {
						if d.cfg.reachable[i] && !d.emitted[i] {
							t.Fatalf("%s/%s: reachable block %d was not emitted", c.Name, m.Name, i)
						}
					}
					labels := stmtTreeLabelNames(d.stmts)
					for _, target := range stmtTreeGotoNames(d.stmts) {
						if !labels[target] {
							t.Fatalf("%s/%s: goto %s has no label", c.Name, m.Name, target)
						}
					}
				}
			}
		})
	}
}

// TestStructuredLoopKeepsContinueAndBreak covers the loop fixture: the
// labeled outer-loop exits are structured as continue/break instead of a
// backward jump with label plus goto, while both guards stay visible.
func TestStructuredLoopKeepsContinueAndBreak(t *testing.T) {
	f := openAbcFixture(t, "flow_fallback.abc")
	m := fixtureMethod(t, f, "#*#labeled")
	res, err := Method(f, m)
	if err != nil {
		t.Fatal(err)
	}
	got := StmtsToString(res.Stmts)
	for _, want := range []string{
		"while (true) {",
		"if (a3) {",
		"continue;",
		"if (a4) {",
		"break;",
		"v0 = Number(v0) - 1;",
		"return v0;",
	} {
		if !strings.Contains(got, want) {
			t.Fatalf("missing %q in:\n%s", want, got)
		}
	}
	if strings.Contains(got, "unstructured") || strings.Contains(got, "goto $L") {
		t.Fatalf("loop exits were not structured:\n%s", got)
	}
}

// TestSwitchLoopStructured covers the switch fixture: the dispatched cases
// keep their bodies and exits, and the trailing guard remains visible.
func TestSwitchLoopStructured(t *testing.T) {
	f := openAbcFixture(t, "flow_fallback.abc")
	m := fixtureMethod(t, f, "#*#switchLoop")
	res, err := Method(f, m)
	if err != nil {
		t.Fatal(err)
	}
	got := StmtsToString(res.Stmts)
	for _, want := range []string{
		"switch (v7) {",
		"case 0:",
		"v6 = Number(v6) + 1;",
		"continue;",
		"case 1:",
		"v6 = 2 + v6;",
		"default:",
		"v6 = 3 + v6;",
		"if (v6 > 15) {",
		"break;",
		"return v6;",
	} {
		if !strings.Contains(got, want) {
			t.Fatalf("missing %q in:\n%s", want, got)
		}
	}
	if strings.Contains(got, "unstructured") || strings.Contains(got, "goto $L") {
		t.Fatalf("switch or loop guard was not structured:\n%s", got)
	}
}

// sharedCatchHandlerMethod builds a method whose exception table has two catch
// clauses pointing at the same handler entry. The protected block jumps to the
// handler entry, so the handler block is a jump target known before it is
// emitted, and the shared handler is re-emitted once per clause.
func sharedCatchHandlerMethod() *abc.Method {
	code := []byte{
		0x00,       // ldundefined
		0x4d, 0x03, // jmp +3 (to the handler entry at offset 4)
		0x65,       // returnundefined
		0x61, 0x00, // sta v0
		0x4d, 0xfe, // jmp -2 (back to the handler entry at offset 4)
	}
	return &abc.Method{
		Name: "shared_handler",
		Code: &abc.Code{
			NumVRegs: 1,
			CodeSize: uint32(len(code)),
			Bytes:    code,
			TryBlocks: []abc.TryBlock{{
				StartPC: 0,
				Length:  3,
				Catches: []abc.CatchBlock{
					{HandlerPC: 4, CodeSize: 4},
					{HandlerPC: 4, CodeSize: 4},
				},
			}},
		},
	}
}

// TestSharedCatchHandlerLabelDefinedOnce covers the flow-layer fix for shared
// catch handlers: the handler body is emitted once per catch clause, but its
// label must be defined only once so every goto has a single target.
func TestSharedCatchHandlerLabelDefinedOnce(t *testing.T) {
	res, err := Method(&abc.File{}, sharedCatchHandlerMethod())
	if err != nil {
		t.Fatal(err)
	}
	got := StmtsToString(res.Stmts)
	if n := strings.Count(got, "goto $L2;"); n != 3 {
		t.Fatalf("expected the handler re-emitted for both clauses plus the protected jump, got %d gotos:\n%s", n, got)
	}
	if n := strings.Count(got, "$L2:"); n != 1 {
		t.Fatalf("label defined %d times, want exactly one:\n%s", n, got)
	}
	labels := stmtTreeLabelNames(res.Stmts)
	targets := stmtTreeGotoNames(res.Stmts)
	if len(targets) == 0 {
		t.Fatalf("no gotos emitted:\n%s", got)
	}
	for _, target := range targets {
		if !labels[target] {
			t.Fatalf("goto %s has no definition:\n%s", target, got)
		}
	}
}

// TestDiscardedLabelDefinitionFallsBack covers the fallback when the first
// definition of a label lands in a speculative statement buffer that is later
// discarded: the second definition is still refused, and the missing-label
// fixup restores one definition.
func TestDiscardedLabelDefinitionFallsBack(t *testing.T) {
	blocks := []*block{jumpBlock(0, 0), jumpBlock(1, 1)}
	d := loopTestCtx(blocks)
	d.markJumpTarget(1)
	// A speculative capture emits the block, then the statements are dropped.
	_ = d.capture(func() { d.emitBlock(blocks[1], false) })
	if !d.definedLabels["$L1"] {
		t.Fatal("label definition was not recorded")
	}
	d.emit(d.gotoStmt(1))
	d.emitBlock(blocks[1], false)
	if strings.Contains(StmtsToString(d.stmts), "$L1:") {
		t.Fatalf("label was defined twice:\n%s", StmtsToString(d.stmts))
	}
	missing := d.missingLabels()
	if len(missing) != 1 || missing[0] != 1 {
		t.Fatalf("missingLabels = %v, want [1]", missing)
	}
	d.fixupLabels(missing)
	got := StmtsToString(d.stmts)
	if !strings.Contains(got, "$L1:") || !strings.Contains(got, "goto $L1;") {
		t.Fatalf("goto lost its definition:\n%s", got)
	}
}

// TestStructuredFixtureUnchanged guards the conservative requirement: the
// golden structured output must not gain fallback markers.
func TestStructuredFixtureUnchanged(t *testing.T) {
	f := openFixture(t)
	for _, c := range f.Classes {
		for _, m := range c.Methods {
			res, err := Method(f, m)
			if err != nil {
				t.Fatal(err)
			}
			got := StmtsToString(res.Stmts)
			if strings.Contains(got, "goto $L") || strings.Contains(got, "$L0:") {
				t.Fatalf("%s/%s: structured method gained fallback markers:\n%s", c.Name, m.Name, got)
			}
		}
	}
}

func flowInsn(mnemonic string) *isa.Insn {
	for _, in := range isa.Table {
		if in != nil && in.Mnemonic == mnemonic {
			return in
		}
	}
	panic("unknown test mnemonic " + mnemonic)
}

// TestForwardConditionalStructuresFallthroughRegion covers the common
// if-without-join shape: branch to t, fall through a closed region [i+1,t),
// then continue at t. The branch must become if (!cond) with the region body.
func TestForwardConditionalStructuresFallthroughRegion(t *testing.T) {
	jnez := flowInsn("jnez")
	ldai := flowInsn("ldai")
	sta := flowInsn("sta")
	jmp := flowInsn("jmp")
	ret := flowInsn("return")
	blocks := []*block{
		{index: 0, start: 0, insts: []isa.Inst{{Offset: 0, Insn: jnez, Target: 2}}, succ: []int{2, 1}},
		{index: 1, start: 1, insts: []isa.Inst{
			{Offset: 1, Insn: ldai, Values: []isa.Value{{Kind: isa.Imm, I: 1}}},
			{Offset: 2, Insn: sta, Values: []isa.Value{regOperand(0)}},
			{Offset: 3, Insn: jmp, Target: 2},
		}, pred: []int{0}, succ: []int{2}},
		{index: 2, start: 2, insts: []isa.Inst{{Offset: 2, Insn: ret}}, pred: []int{0, 1}},
	}
	d := loopTestCtx(blocks)
	d.cfg.ipdom = []int{-1, -1, -1}
	d.env.acc = varExpr("c")
	d.emitRange(0, len(blocks), nil)
	got := StmtsToString(d.stmts)
	if strings.Contains(got, "unstructured conditional jump") {
		t.Fatalf("forward conditional was not structured:\n%s", got)
	}
	for _, want := range []string{
		"if (!c) {\n",
		"v0 = 1;\n",
		"$acc0 = 1;\n",
	} {
		if !strings.Contains(got, want) {
			t.Fatalf("missing %q in:\n%s", want, got)
		}
	}
	if !d.emitted[1] {
		t.Fatalf("body block was not emitted:\n%s", got)
	}
}

// TestForwardConditionalDeclinesExternalEntry makes sure the structuring is
// conservative: a region entered from outside keeps the diagnostic fallback.
func TestForwardConditionalDeclinesExternalEntry(t *testing.T) {
	jnez := flowInsn("jnez")
	jmp := flowInsn("jmp")
	blocks := []*block{
		{index: 0, start: 0, insts: []isa.Inst{{Offset: 0, Insn: jnez, Target: 2}}, succ: []int{2, 1}},
		{index: 1, start: 1, insts: []isa.Inst{{Offset: 1, Insn: jmp, Target: 2}}, pred: []int{0, 3}, succ: []int{2}},
		{index: 2, start: 2, insts: []isa.Inst{{Offset: 2, Insn: jmp, Target: 2}}, pred: []int{0, 1}},
		{index: 3, start: 3, insts: []isa.Inst{{Offset: 3, Insn: jmp, Target: 1}}, succ: []int{1}},
	}
	d := loopTestCtx(blocks)
	d.cfg.ipdom = []int{-1, -1, -1, -1}
	d.env.acc = varExpr("c")
	d.emitted[0] = true
	if _, ok := d.emitForwardConditional(varExpr("c"), 0, 2, 4, nil); ok {
		t.Fatalf("external entry was structured:\n%s", StmtsToString(d.stmts))
	}
	if strings.Contains(StmtsToString(d.stmts), "if (") {
		t.Fatalf("declined condition emitted structure:\n%s", StmtsToString(d.stmts))
	}
	if next := d.flushPath(varExpr("c"), 2, 1, 4, nil); next != -1 {
		t.Fatalf("flushPath returned %d, want -1", next)
	}
	got := StmtsToString(d.stmts)
	if !strings.Contains(got, "// unstructured conditional jump: if (c) goto block 2") {
		t.Fatalf("fallback diagnostic lost its condition:\n%s", got)
	}
}

// TestAncestorLoopJumpUsesLabeledBreakAndContinue covers jumps from a nested
// loop that target the enclosing loop header or exit.
func TestAncestorLoopJumpUsesLabeledBreakAndContinue(t *testing.T) {
	blocks := []*block{jumpBlock(0, 1), jumpBlock(1, 2), jumpBlock(2, 0), jumpBlock(3, 4), jumpBlock(4, 4)}
	d, inner := newLoopTestCtx(blocks)
	outerBody := newBitset(len(blocks))
	for i := range 4 {
		outerBody.set(i)
	}
	innerBody := newBitset(len(blocks))
	innerBody.set(1)
	innerBody.set(2)
	outer := &loop{header: 0, latch: 3, end: 4, body: outerBody}
	inner = &loop{header: 1, latch: 2, end: 3, body: innerBody}
	d.loopStack = []*loop{outer, inner}

	d.emitRange(2, 3, inner)
	got := StmtsToString(d.stmts)
	if !strings.Contains(got, "continue $L0;") || !d.jumpLabels[0] {
		t.Fatalf("outer continue was not labeled:\n%s", got)
	}

	e, _ := newLoopTestCtx(blocks)
	e.loopStack = []*loop{outer, inner}
	e.emitRange(3, 4, inner)
	got = StmtsToString(e.stmts)
	if !strings.Contains(got, "break $L0;") || !e.jumpLabels[0] {
		t.Fatalf("outer break was not labeled:\n%s", got)
	}
}

// TestEnclosingLoopGetsLabelForInnerJump exercises emitLoop so the label is
// emitted before the enclosing loop statement that inner jumps target.
func TestEnclosingLoopGetsLabelForInnerJump(t *testing.T) {
	blocks := []*block{
		jumpBlock(0, 1),
		jumpBlock(1, 2),
		jumpBlock(2, 0),
		jumpBlock(3, 0),
	}
	d := loopTestCtx(blocks)
	outerBody := newBitset(len(blocks))
	for i := range 4 {
		outerBody.set(i)
	}
	innerBody := newBitset(len(blocks))
	innerBody.set(1)
	innerBody.set(2)
	outer := &loop{header: 0, latch: 3, end: 3, body: outerBody}
	inner := &loop{header: 1, latch: 2, end: 3, body: innerBody}
	d.cfg.loops[0] = outer
	d.cfg.loops[1] = inner
	d.emitLoop(outer)
	got := StmtsToString(d.stmts)
	want := "$L0:\nwhile (true) {\n  while (true) {\n    continue $L0;\n  }\n}\n"
	if got != want {
		t.Fatalf("labeled nesting:\n%s\nwant:\n%s", got, want)
	}
}

// TestLabeledContinueBlocksDoWhileConversion covers the conservative loop
// shape check: a labeled continue targeting an enclosing loop can bypass the
// trailing guard even when emitted inside a nested loop.
func TestLabeledContinueBlocksDoWhileConversion(t *testing.T) {
	inner := &While{Body: []Stmt{&labeledContinue{Label: "$L0"}}}
	body := []Stmt{inner, &If{Cond: varExpr("done"), Then: []Stmt{&Break{}}}}
	if _, ok := loopStatement(body).(*DoWhile); ok {
		t.Fatalf("nested labeled continue was converted to do-while:\n%s", StmtsToString(body))
	}
}

// TestDeepNestedIfRendersAndCleans covers the raised emit recursion bound:
// cleanup, temp reduction, and rendering must handle deep if/else chains.
func TestDeepNestedIfRendersAndCleans(t *testing.T) {
	body := []Stmt{&Return{Value: varExpr("x")}}
	for range 300 {
		body = []Stmt{&If{Cond: varExpr("c"), Then: body, Else: []Stmt{&Return{Value: varExpr("y")}}}}
	}
	body = cleanup(body)
	d := newTestDctx()
	body = d.reduceTemps(body)
	got := StmtsToString(body)
	if !strings.Contains(got, "return x;") {
		t.Fatalf("deep chain lost its body:\n%s", got[:min(len(got), 300)])
	}
}
