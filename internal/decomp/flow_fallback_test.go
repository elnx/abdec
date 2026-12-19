package decomp

import (
	"os"
	"slices"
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
		"v6 = v6 + 2;",
		"default:",
		"v6 = v6 + 3;",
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

// TestForwardConditionalStructuresContainedTry covers a guard body that is
// exactly one self-contained try/catch: the protected range and its handler
// tile [f,t), so the body becomes a structured try and the conditional needs
// no fallback marker.
func TestForwardConditionalStructuresContainedTry(t *testing.T) {
	jnez := flowInsn("jnez")
	ret := flowInsn("return")
	catches := []tryCatch{{start: 2, end: 3, typeName: "any"}}
	blocks := []*block{
		{index: 0, start: 0, insts: []isa.Inst{{Offset: 0, Insn: jnez, Target: 3}}, succ: []int{3, 1}},
		{index: 1, start: 1, insts: []isa.Inst{{Offset: 1, Insn: ret}}, pred: []int{0}},
		{index: 2, start: 2, insts: []isa.Inst{{Offset: 2, Insn: ret}}},
		{index: 3, start: 3, insts: []isa.Inst{{Offset: 3, Insn: ret}}, pred: []int{0}},
	}
	d := loopTestCtx(blocks)
	d.cfg.ipdom = negIPDom(len(blocks))
	d.cfg.tries = []tryRegion{{blockStart: 1, blockEnd: 2, catches: catches}}
	d.cfg.tryAt = map[int]int{1: 0}
	d.cfg.handlers = catches
	d.cfg.handlerAt = map[int]int{2: 0}
	d.tryEmitted = make([]bool, len(d.cfg.tries))
	d.handled = map[int]bool{}
	d.env.acc = varExpr("c")
	d.emitRange(0, len(blocks), nil)
	got := StmtsToString(d.stmts)
	if strings.Contains(got, "unstructured conditional jump") {
		t.Fatalf("contained-try guard was not structured:\n%s", got)
	}
	for _, want := range []string{
		"if (!c) {",
		"try {",
		"} catch ($exception: any) {",
	} {
		if !strings.Contains(got, want) {
			t.Fatalf("missing %q in:\n%s", want, got)
		}
	}
	if n := strings.Count(got, "try {"); n != 1 {
		t.Fatalf("try emitted %d times, want once:\n%s", n, got)
	}
	for i := range blocks {
		if !d.emitted[i] {
			t.Fatalf("block %d was dropped:\n%s", i, got)
		}
	}
}

// TestForwardConditionalStructuresTryWithSharedHandler covers a guard body
// whose try handler is the shared continuation the guard jumps to. The
// protected range and its straight completion tail become one structured try
// and the continuation block is emitted once after the guard.
func TestForwardConditionalStructuresTryWithSharedHandler(t *testing.T) {
	jnez := flowInsn("jnez")
	jmp := flowInsn("jmp")
	ldai := flowInsn("ldai")
	catches := []tryCatch{{start: 3, end: 4, typeName: "any"}}
	blocks := []*block{
		{index: 0, start: 0, insts: []isa.Inst{{Offset: 0, Insn: jnez, Target: 3}}, succ: []int{3, 1}},
		{index: 1, start: 1, insts: []isa.Inst{{Offset: 1, Insn: ldai, Values: []isa.Value{{Kind: isa.Imm, I: 1}}}}, pred: []int{0}, succ: []int{2}},
		{index: 2, start: 2, insts: []isa.Inst{{Offset: 2, Insn: jmp, Target: 3}}, pred: []int{1}, succ: []int{3}},
		{index: 3, start: 3, insts: []isa.Inst{{Offset: 3, Insn: flowInsn("return")}}, pred: []int{0, 2}},
	}
	d := loopTestCtx(blocks)
	d.cfg.ipdom = negIPDom(len(blocks))
	d.cfg.tries = []tryRegion{{blockStart: 1, blockEnd: 2, catches: catches}}
	d.cfg.tryAt = map[int]int{1: 0}
	d.cfg.handlers = catches
	d.cfg.handlerAt = map[int]int{3: 0}
	d.tryEmitted = make([]bool, len(d.cfg.tries))
	d.handled = map[int]bool{}
	d.env.acc = varExpr("c")
	d.emitRange(0, len(blocks), nil)
	got := StmtsToString(d.stmts)
	if strings.Contains(got, "unstructured conditional jump") {
		t.Fatalf("shared-handler try guard was not structured:\n%s", got)
	}
	for _, want := range []string{"if (!c) {", "try {", "} catch ($exception: any) {", "return"} {
		if !strings.Contains(got, want) {
			t.Fatalf("missing %q in:\n%s", want, got)
		}
	}
	for i := range blocks {
		if !d.emitted[i] {
			t.Fatalf("block %d was dropped:\n%s", i, got)
		}
	}
}

// TestForwardConditionalCrossesRangeIntoTry covers a guard whose fallthrough
// spans a protected try across the current range end. The enclosing range and
// pending try prove the span is a try completion tail, so the guard structures
// instead of leaving a diagnostic.
func TestForwardConditionalCrossesRangeIntoTry(t *testing.T) {
	jnez := flowInsn("jnez")
	jmp := flowInsn("jmp")
	ldai := flowInsn("ldai")
	catches := []tryCatch{{start: 4, end: 5, typeName: "any"}}
	blocks := []*block{
		{index: 0, start: 0, insts: []isa.Inst{{Offset: 0, Insn: jnez, Target: 4}}, succ: []int{4, 1}},
		{index: 1, start: 1, insts: []isa.Inst{{Offset: 1, Insn: ldai, Values: []isa.Value{{Kind: isa.Imm, I: 1}}}}, pred: []int{0}, succ: []int{2}},
		{index: 2, start: 2, insts: []isa.Inst{{Offset: 2, Insn: ldai, Values: []isa.Value{{Kind: isa.Imm, I: 2}}}}, pred: []int{1}, succ: []int{3}},
		{index: 3, start: 3, insts: []isa.Inst{{Offset: 3, Insn: jmp, Target: 4}}, pred: []int{2}, succ: []int{4}},
		{index: 4, start: 4, insts: []isa.Inst{{Offset: 4, Insn: flowInsn("return")}}, pred: []int{0, 3}},
	}
	d := loopTestCtx(blocks)
	d.cfg.ipdom = negIPDom(len(blocks))
	d.cfg.tries = []tryRegion{{blockStart: 2, blockEnd: 3, catches: catches}}
	d.cfg.tryAt = map[int]int{2: 0}
	d.cfg.handlers = catches
	d.cfg.handlerAt = map[int]int{4: 0}
	d.tryEmitted = make([]bool, len(d.cfg.tries))
	d.handled = map[int]bool{}
	d.ranges = []emitRangeSpan{{lo: 0, hi: len(blocks)}}
	d.env.acc = varExpr("c")
	d.emitConditional(blocks[0], 0, 2, nil, blocks[0].insts[0])
	got := StmtsToString(d.stmts)
	if strings.Contains(got, "unstructured conditional jump") {
		t.Fatalf("cross-range try guard was not structured:\n%s", got)
	}
	for _, want := range []string{"if (!c) {", "try {", "} catch ($exception: any) {"} {
		if !strings.Contains(got, want) {
			t.Fatalf("missing %q in:\n%s", want, got)
		}
	}
}

// TestForwardConditionalDeclinesNestedConditionalTry keeps the diagnostic
// fallback when the guard body contains a conditional block next to a try.
// That is the regression shape: the region emitter owns the conditional, so
// folding the range into the guard would swallow statements it cannot
// structure.
func TestForwardConditionalDeclinesNestedConditionalTry(t *testing.T) {
	jnez := flowInsn("jnez")
	ret := flowInsn("return")
	catches := []tryCatch{{start: 3, end: 5, typeName: "any"}}
	blocks := []*block{
		{index: 0, start: 0, insts: []isa.Inst{{Offset: 0, Insn: jnez, Target: 5}}, succ: []int{5, 1}},
		{index: 1, start: 1, insts: []isa.Inst{{Offset: 1, Insn: jnez, Target: 3}}, succ: []int{3, 2}, pred: []int{0}},
		{index: 2, start: 2, insts: []isa.Inst{{Offset: 2, Insn: ret}}, pred: []int{1}},
		{index: 3, start: 3, insts: []isa.Inst{{Offset: 3, Insn: ret}}, pred: []int{1}},
		{index: 4, start: 4, insts: []isa.Inst{{Offset: 4, Insn: ret}}, pred: []int{3}},
		{index: 5, start: 5, insts: []isa.Inst{{Offset: 5, Insn: ret}}, pred: []int{0}},
	}
	d := loopTestCtx(blocks)
	d.cfg.ipdom = negIPDom(len(blocks))
	d.cfg.tries = []tryRegion{{blockStart: 1, blockEnd: 3, catches: catches}}
	d.cfg.tryAt = map[int]int{1: 0}
	d.cfg.handlers = catches
	d.cfg.handlerAt = map[int]int{3: 0}
	d.tryEmitted = make([]bool, len(d.cfg.tries))
	d.handled = map[int]bool{}
	d.env.acc = varExpr("c")
	d.emitRange(0, len(blocks), nil)
	got := StmtsToString(d.stmts)
	if !strings.Contains(got, "// unstructured conditional jump: if (c) goto block 5") {
		t.Fatalf("nested-conditional try was structured:\n%s", got)
	}
	// The guarded body must stay a sibling try: a structured guard would wrap
	// it in its own if (!c) before the try.
	if i, j := strings.Index(got, "if (!c) {"), strings.Index(got, "try {"); i >= 0 && (j < 0 || i < j) {
		t.Fatalf("declined guard emitted a structured body:\n%s", got)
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

func negIPDom(n int) []int {
	out := make([]int, n)
	for i := range out {
		out[i] = -1
	}
	return out
}

// TestForwardConditionalAllowsOuterExit covers a closed fallthrough region
// that also exits forward to a target beyond the branch join. The branch to
// the outer target must become an explicit goto and both the goto and fallthrough
// paths must remain structured.
func TestForwardConditionalAllowsOuterExit(t *testing.T) {
	jnez := flowInsn("jnez")
	ret := flowInsn("return")
	blocks := []*block{
		{index: 0, start: 0, insts: []isa.Inst{{Offset: 0, Insn: jnez, Target: 2}}, succ: []int{2, 1}},
		{index: 1, start: 1, insts: []isa.Inst{{Offset: 1, Insn: jnez, Target: 3}}, pred: []int{0}, succ: []int{3, 2}},
		{index: 2, start: 2, insts: []isa.Inst{{Offset: 2, Insn: ret}}, pred: []int{0, 1}},
		{index: 3, start: 3, insts: []isa.Inst{{Offset: 3, Insn: ret}}, pred: []int{1}},
	}
	d := loopTestCtx(blocks)
	d.cfg.ipdom = negIPDom(len(blocks))
	d.env.acc = varExpr("c")
	d.emitRange(0, len(blocks), nil)
	got := StmtsToString(d.stmts)
	if strings.Contains(got, "unstructured") {
		t.Fatalf("outer exit was not structured:\n%s", got)
	}
	if !strings.Contains(got, "goto $L3;") {
		t.Fatalf("outer exit goto missing:\n%s", got)
	}
	labels := stmtTreeLabelNames(d.stmts)
	if !labels["$L3"] {
		t.Fatalf("outer exit label missing:\n%s", got)
	}
	if !d.emitted[1] {
		t.Fatalf("fallthrough region was not emitted:\n%s", got)
	}
}

// TestForwardConditionalUnconditionalOuterExit covers a region whose only
// path leaves to an outer target, without falling through to the branch join.
func TestForwardConditionalUnconditionalOuterExit(t *testing.T) {
	jnez := flowInsn("jnez")
	jmp := flowInsn("jmp")
	ret := flowInsn("return")
	blocks := []*block{
		{index: 0, start: 0, insts: []isa.Inst{{Offset: 0, Insn: jnez, Target: 2}}, succ: []int{2, 1}},
		{index: 1, start: 1, insts: []isa.Inst{{Offset: 1, Insn: jmp, Target: 3}}, pred: []int{0}, succ: []int{3}},
		{index: 2, start: 2, insts: []isa.Inst{{Offset: 2, Insn: ret}}, pred: []int{0}},
		{index: 3, start: 3, insts: []isa.Inst{{Offset: 3, Insn: ret}}, pred: []int{1}},
	}
	d := loopTestCtx(blocks)
	d.cfg.ipdom = negIPDom(len(blocks))
	d.env.acc = varExpr("c")
	d.emitRange(0, len(blocks), nil)
	got := StmtsToString(d.stmts)
	if strings.Contains(got, "unstructured") {
		t.Fatalf("unconditional outer exit was not structured:\n%s", got)
	}
	if !strings.Contains(got, "goto $L3;") || !stmtTreeLabelNames(d.stmts)["$L3"] {
		t.Fatalf("outer exit label or goto missing:\n%s", got)
	}
}

// TestForwardConditionalAllowsLoopContinue lets a forward conditional body
// leave through the enclosing loop header; the loop-aware emitter turns that
// edge into a continue instead of an unstructured backward jump.
func TestForwardConditionalAllowsLoopContinue(t *testing.T) {
	jnez := flowInsn("jnez")
	ret := flowInsn("return")
	blocks := []*block{
		{index: 0, start: 0, insts: []isa.Inst{{Offset: 0, Insn: jnez, Target: 2}}, succ: []int{2, 1}},
		{index: 1, start: 1, insts: []isa.Inst{{Offset: 1, Insn: jnez, Target: 0}}, pred: []int{0}, succ: []int{0, 2}},
		{index: 2, start: 2, insts: []isa.Inst{{Offset: 2, Insn: ret}}, pred: []int{0, 1}},
	}
	d := loopTestCtx(blocks)
	d.cfg.ipdom = negIPDom(len(blocks))
	d.env.acc = varExpr("c")
	body := newBitset(len(blocks))
	for i := range blocks {
		body.set(i)
	}
	lp := &loop{header: 0, latch: 1, end: 3, body: body}
	d.emitRange(0, len(blocks), lp)
	got := StmtsToString(d.stmts)
	if strings.Contains(got, "unstructured") {
		t.Fatalf("loop exit was not structured:\n%s", got)
	}
	if !strings.Contains(got, "continue;") {
		t.Fatalf("loop header exit did not become continue:\n%s", got)
	}
}

// TestNestedForwardConditionalSharesOuterExit covers a nested closed region
// that leaves through its parent's outer target, as produced by lookup chains
// and loop state machines.
func TestNestedForwardConditionalSharesOuterExit(t *testing.T) {
	jnez := flowInsn("jnez")
	ret := flowInsn("return")
	blocks := []*block{
		{index: 0, start: 0, insts: []isa.Inst{{Offset: 0, Insn: jnez, Target: 3}}, succ: []int{3, 1}},
		{index: 1, start: 1, insts: []isa.Inst{{Offset: 1, Insn: jnez, Target: 3}}, pred: []int{0}, succ: []int{3, 2}},
		{index: 2, start: 2, insts: []isa.Inst{{Offset: 2, Insn: jnez, Target: 4}}, pred: []int{1}, succ: []int{4, 3}},
		{index: 3, start: 3, insts: []isa.Inst{{Offset: 3, Insn: ret}}, pred: []int{0, 1, 2}},
		{index: 4, start: 4, insts: []isa.Inst{{Offset: 4, Insn: ret}}, pred: []int{2}},
	}
	d := loopTestCtx(blocks)
	d.cfg.ipdom = negIPDom(len(blocks))
	d.env.acc = varExpr("c")
	d.emitRange(0, len(blocks), nil)
	got := StmtsToString(d.stmts)
	if strings.Contains(got, "unstructured") {
		t.Fatalf("nested outer exit was not structured:\n%s", got)
	}
	if !strings.Contains(got, "goto $L4;") || !stmtTreeLabelNames(d.stmts)["$L4"] {
		t.Fatalf("nested outer exit goto or label missing:\n%s", got)
	}
	if n := strings.Count(got, "if ("); n < 2 {
		t.Fatalf("nested conditionals were not both structured (%d ifs):\n%s", n, got)
	}
}

// TestForwardConditionalOuterExitCommitsRegisters checks that a branch leaving
// the region to an outer target writes the region's merged registers and
// accumulator before the explicit goto.
func TestForwardConditionalOuterExitCommitsRegisters(t *testing.T) {
	jnez := flowInsn("jnez")
	ldai := flowInsn("ldai")
	sta := flowInsn("sta")
	ret := flowInsn("return")
	blocks := []*block{
		{index: 0, start: 0, insts: []isa.Inst{{Offset: 0, Insn: jnez, Target: 2}}, succ: []int{2, 1}},
		{index: 1, start: 1, insts: []isa.Inst{
			{Offset: 1, Insn: ldai, Values: []isa.Value{{Kind: isa.Imm, I: 1}}},
			{Offset: 2, Insn: sta, Values: []isa.Value{regOperand(0)}},
			{Offset: 3, Insn: jnez, Target: 3},
		}, pred: []int{0}, succ: []int{3, 2}},
		{index: 2, start: 2, insts: []isa.Inst{{Offset: 2, Insn: ret}}, pred: []int{0, 1}},
		{index: 3, start: 3, insts: []isa.Inst{{Offset: 3, Insn: ret}}, pred: []int{1}},
	}
	d := loopTestCtx(blocks)
	d.cfg.ipdom = negIPDom(len(blocks))
	d.env.acc = varExpr("c")
	d.emitRange(0, len(blocks), nil)
	got := StmtsToString(d.stmts)
	if strings.Contains(got, "unstructured") {
		t.Fatalf("outer exit with register write was not structured:\n%s", got)
	}
	assign := strings.Index(got, "v0 = 1;")
	gotoIdx := strings.Index(got, "goto $L3;")
	if assign < 0 || gotoIdx < 0 || assign > gotoIdx {
		t.Fatalf("register commit missing before outer goto:\n%s", got)
	}
	if !stmtTreeLabelNames(d.stmts)["$L3"] {
		t.Fatalf("outer exit label missing:\n%s", got)
	}
}

// TestEarlyExitGuardDoesNotConsumeBoundaryBlock keeps the early-exit guard
// from emitting a terminal successor outside the current emission range. The
// terminal block remains available to the enclosing linear walk.
func TestEarlyExitGuardDoesNotConsumeBoundaryBlock(t *testing.T) {
	jnez := flowInsn("jnez")
	ret := flowInsn("return")
	blocks := []*block{
		{index: 0, start: 0, insts: []isa.Inst{{Offset: 0, Insn: jnez, Target: 2}}, succ: []int{2, 1}},
		{index: 1, start: 1, insts: []isa.Inst{{Offset: 1, Insn: ret}}, pred: []int{0}},
		{index: 2, start: 2, insts: []isa.Inst{{Offset: 2, Insn: ret}}, pred: []int{0}},
	}
	d := loopTestCtx(blocks)
	d.cfg.ipdom = negIPDom(len(blocks))
	d.env.acc = varExpr("c")
	d.emitConditional(blocks[0], 0, 1, nil, blocks[0].insts[0])
	if d.emitted[1] {
		t.Fatalf("early-exit guard consumed block 1 outside its range:\n%s", StmtsToString(d.stmts))
	}
}

// TestForwardGuardExitsNestedRange covers a conditional inside a split range
// whose taken target lies beyond the current range but inside an enclosing
// range. The condition becomes an explicit guarded goto, the register state is
// written back, and the target keeps its label for coverage.
func TestForwardGuardExitsNestedRange(t *testing.T) {
	jnez := flowInsn("jnez")
	ldai := flowInsn("ldai")
	sta := flowInsn("sta")
	blocks := []*block{
		{index: 0, start: 0, insts: []isa.Inst{
			{Offset: 0, Insn: sta, Values: []isa.Value{regOperand(0)}},
			{Offset: 1, Insn: jnez, Target: 3},
		}, succ: []int{3, 1}},
		{index: 1, start: 1, insts: []isa.Inst{{Offset: 1, Insn: ldai, Values: []isa.Value{{Kind: isa.Imm, I: 1}}}, {Offset: 2, Insn: ldai, Values: []isa.Value{{Kind: isa.Imm, I: 2}}}}, pred: []int{0}, succ: []int{2}},
		{index: 2, start: 2, insts: []isa.Inst{{Offset: 2, Insn: ldai, Values: []isa.Value{{Kind: isa.Imm, I: 3}}}}, pred: []int{1}, succ: []int{3}},
		{index: 3, start: 3, insts: []isa.Inst{{Offset: 3, Insn: ldai, Values: []isa.Value{{Kind: isa.Imm, I: 4}}}}, pred: []int{0, 2}},
	}
	d := loopTestCtx(blocks)
	d.cfg.ipdom = negIPDom(len(blocks))
	d.env.acc = varExpr("c")
	d.ranges = []emitRangeSpan{{lo: 0, hi: len(blocks)}}
	d.emitConditional(blocks[0], 0, 2, nil, blocks[0].insts[len(blocks[0].insts)-1])
	got := StmtsToString(d.stmts)
	if strings.Contains(got, "unstructured conditional jump") {
		t.Fatalf("nested-range guard stayed unstructured:\n%s", got)
	}
	for _, want := range []string{"if (c) {", "v0 = c;", "goto $L3;"} {
		if !strings.Contains(got, want) {
			t.Fatalf("missing %q in:\n%s", want, got)
		}
	}
	if assign := strings.Index(got, "v0 = c;"); assign > strings.Index(got, "goto $L3;") {
		t.Fatalf("register writeback came after the guard goto:\n%s", got)
	}
	d.emitCoverage()
	if labels := stmtTreeLabelNames(d.stmts); !labels["$L3"] {
		t.Fatalf("guard target label missing:\n%s", StmtsToString(d.stmts))
	}
}

// TestForwardGuardDeclinesUnownedTarget keeps the conservative fallback when
// the forward target is not owned by any enclosing range. Coverage, not the
// guard, would otherwise be the only path to the target block.
func TestForwardGuardDeclinesUnownedTarget(t *testing.T) {
	jnez := flowInsn("jnez")
	ldai := flowInsn("ldai")
	blocks := []*block{
		{index: 0, start: 0, insts: []isa.Inst{{Offset: 0, Insn: jnez, Target: 3}}, succ: []int{3, 1}},
		{index: 1, start: 1, insts: []isa.Inst{{Offset: 1, Insn: ldai, Values: []isa.Value{{Kind: isa.Imm, I: 1}}}}, pred: []int{0}, succ: []int{2}},
		{index: 2, start: 2, insts: []isa.Inst{{Offset: 2, Insn: ldai, Values: []isa.Value{{Kind: isa.Imm, I: 2}}}}, pred: []int{1}, succ: []int{3}},
		{index: 3, start: 3, insts: []isa.Inst{{Offset: 3, Insn: ldai, Values: []isa.Value{{Kind: isa.Imm, I: 3}}}}, pred: []int{0, 2}},
	}
	d := loopTestCtx(blocks)
	d.cfg.ipdom = negIPDom(len(blocks))
	d.env.acc = varExpr("c")
	d.emitConditional(blocks[0], 0, 2, nil, blocks[0].insts[0])
	got := StmtsToString(d.stmts)
	if !strings.Contains(got, "// unstructured conditional jump: if (c) goto block 3") {
		t.Fatalf("unowned target guard was not declined:\n%s", got)
	}
	if strings.Contains(got, "if (c) {") {
		t.Fatalf("unowned target guard emitted structure:\n%s", got)
	}
}

// TestForwardGuardDeclinesTerminalTarget keeps bare throw/return tail joins
// on the diagnostic path so iterator-close and rethrow recovery can still see
// the original condition.
func TestForwardGuardDeclinesTerminalTarget(t *testing.T) {
	jnez := flowInsn("jnez")
	ret := flowInsn("return")
	blocks := []*block{
		{index: 0, start: 0, insts: []isa.Inst{{Offset: 0, Insn: jnez, Target: 2}}, succ: []int{2, 1}},
		{index: 1, start: 1, insts: []isa.Inst{{Offset: 1, Insn: ret}}, pred: []int{0}},
		{index: 2, start: 2, insts: []isa.Inst{{Offset: 2, Insn: ret}}, pred: []int{0}},
	}
	d := loopTestCtx(blocks)
	d.cfg.ipdom = negIPDom(len(blocks))
	d.env.acc = varExpr("c")
	d.ranges = []emitRangeSpan{{lo: 0, hi: len(blocks)}}
	d.emitConditional(blocks[0], 0, 1, nil, blocks[0].insts[0])
	got := StmtsToString(d.stmts)
	if !strings.Contains(got, "// unstructured conditional jump: if (c) goto block 2") {
		t.Fatalf("terminal guard target was structured:\n%s", got)
	}
}

// TestForwardConditionalAllowsOuterTargetBeyondRange covers a closed
// fallthrough region whose exit goes to a normal outer target beyond the
// current range end. The target is registered as a forward exit so the body
// commits its state before the explicit goto.
func TestForwardConditionalAllowsOuterTargetBeyondRange(t *testing.T) {
	jnez := flowInsn("jnez")
	ret := flowInsn("return")
	blocks := []*block{
		{index: 0, start: 0, insts: []isa.Inst{{Offset: 0, Insn: jnez, Target: 2}}, succ: []int{2, 1}},
		{index: 1, start: 1, insts: []isa.Inst{{Offset: 1, Insn: jnez, Target: 5}}, pred: []int{0}, succ: []int{5, 2}},
		{index: 2, start: 2, insts: []isa.Inst{{Offset: 2, Insn: ret}}, pred: []int{0, 1}},
		{index: 3, start: 3, insts: []isa.Inst{{Offset: 3, Insn: ret}}},
		{index: 4, start: 4, insts: []isa.Inst{{Offset: 4, Insn: ret}}},
		{index: 5, start: 5, insts: []isa.Inst{{Offset: 5, Insn: ret}}, pred: []int{1}},
	}
	d := loopTestCtx(blocks)
	d.cfg.ipdom = negIPDom(len(blocks))
	d.env.acc = varExpr("c")
	if next, ok := d.emitForwardConditional(varExpr("c"), 0, 2, 3, nil); !ok || next != 2 {
		t.Fatalf("emitForwardConditional = %d,%v, want 2,true:\n%s", next, ok, StmtsToString(d.stmts))
	}
	got := StmtsToString(d.stmts)
	if strings.Contains(got, "unstructured") {
		t.Fatalf("outer target beyond range stayed unstructured:\n%s", got)
	}
	if !strings.Contains(got, "goto $L5;") {
		t.Fatalf("outer target goto missing:\n%s", got)
	}
	d.emitCoverage()
	if labels := stmtTreeLabelNames(d.stmts); !labels["$L5"] {
		t.Fatalf("outer target label missing:\n%s", StmtsToString(d.stmts))
	}
}

// TestUnconditionalForwardJumpToOwnedOuterTarget suppresses the diagnostic
// comment only when the forward target is a normal block owned by an
// enclosing range. Handler entries and coverage-only targets keep it.
func TestUnconditionalForwardJumpToOwnedOuterTarget(t *testing.T) {
	jmp := flowInsn("jmp")
	ret := flowInsn("return")
	blocks := []*block{
		{index: 0, start: 0, insts: []isa.Inst{{Offset: 0, Insn: jmp, Target: 3}}, succ: []int{3}},
		{index: 1, start: 1, insts: []isa.Inst{{Offset: 1, Insn: ret}}, succ: []int{2}},
		{index: 2, start: 2, insts: []isa.Inst{{Offset: 2, Insn: ret}}},
		{index: 3, start: 3, insts: []isa.Inst{{Offset: 3, Insn: ret}}, pred: []int{0}},
	}
	d := loopTestCtx(blocks)
	d.cfg.ipdom = negIPDom(len(blocks))
	d.env.acc = varExpr("c")
	d.ranges = []emitRangeSpan{{lo: 0, hi: len(blocks)}}
	d.emitRange(0, 1, nil)
	got := StmtsToString(d.stmts)
	if strings.Contains(got, "unstructured jump to block 3") {
		t.Fatalf("owned outer jump kept its diagnostic:\n%s", got)
	}
	if !strings.Contains(got, "goto $L3;") {
		t.Fatalf("owned outer jump lost its goto:\n%s", got)
	}

	e := loopTestCtx(blocks)
	e.cfg.ipdom = negIPDom(len(blocks))
	e.cfg.handlerAt = map[int]int{3: 0}
	e.env.acc = varExpr("c")
	e.ranges = []emitRangeSpan{{lo: 0, hi: len(blocks)}}
	e.emitRange(0, 1, nil)
	got = StmtsToString(e.stmts)
	if !strings.Contains(got, "// unstructured jump to block 3") {
		t.Fatalf("handler-entry jump lost its diagnostic:\n%s", got)
	}
}

// TestForwardGuardDeclinesHandlerTarget keeps a conditional edge that targets
// an exception handler entry on the diagnostic path; handler entries are
// exception-table roots, not normal outer joins.
func TestForwardGuardDeclinesHandlerTarget(t *testing.T) {
	jnez := flowInsn("jnez")
	ldai := flowInsn("ldai")
	blocks := []*block{
		{index: 0, start: 0, insts: []isa.Inst{{Offset: 0, Insn: jnez, Target: 3}}, succ: []int{3, 1}},
		{index: 1, start: 1, insts: []isa.Inst{{Offset: 1, Insn: ldai, Values: []isa.Value{{Kind: isa.Imm, I: 1}}}}, pred: []int{0}, succ: []int{2}},
		{index: 2, start: 2, insts: []isa.Inst{{Offset: 2, Insn: ldai, Values: []isa.Value{{Kind: isa.Imm, I: 2}}}}, pred: []int{1}, succ: []int{3}},
		{index: 3, start: 3, insts: []isa.Inst{{Offset: 3, Insn: ldai, Values: []isa.Value{{Kind: isa.Imm, I: 3}}}}, pred: []int{0, 2}},
	}
	d := loopTestCtx(blocks)
	d.cfg.ipdom = negIPDom(len(blocks))
	d.cfg.handlerAt = map[int]int{3: 0}
	d.env.acc = varExpr("c")
	d.ranges = []emitRangeSpan{{lo: 0, hi: len(blocks)}}
	d.emitConditional(blocks[0], 0, 2, nil, blocks[0].insts[0])
	got := StmtsToString(d.stmts)
	if !strings.Contains(got, "// unstructured conditional jump: if (c) goto block 3") {
		t.Fatalf("handler target guard was structured:\n%s", got)
	}
}

// TestForwardGuardKeepsIteratorCloseCondition keeps the iterator-close
// condition on the diagnostic path in a forwarded range; the for-of recovery
// pass still needs the comment to recognize the surrounding close protocol.
func TestForwardGuardKeepsIteratorCloseCondition(t *testing.T) {
	jnez := flowInsn("jnez")
	ldai := flowInsn("ldai")
	blocks := []*block{
		{index: 0, start: 0, insts: []isa.Inst{{Offset: 0, Insn: jnez, Target: 3}}, succ: []int{3, 1}},
		{index: 1, start: 1, insts: []isa.Inst{{Offset: 1, Insn: ldai, Values: []isa.Value{{Kind: isa.Imm, I: 1}}}}, pred: []int{0}, succ: []int{2}},
		{index: 2, start: 2, insts: []isa.Inst{{Offset: 2, Insn: ldai, Values: []isa.Value{{Kind: isa.Imm, I: 2}}}}, pred: []int{1}, succ: []int{3}},
		{index: 3, start: 3, insts: []isa.Inst{{Offset: 3, Insn: ldai, Values: []isa.Value{{Kind: isa.Imm, I: 3}}}}, pred: []int{0, 2}},
	}
	d := loopTestCtx(blocks)
	d.cfg.ipdom = negIPDom(len(blocks))
	d.env.acc = &Bin{Op: "==", L: varExpr("undefined"), R: &Prop{Obj: varExpr("$t0"), Name: "return"}}
	d.ranges = []emitRangeSpan{{lo: 0, hi: len(blocks)}}
	d.emitConditional(blocks[0], 0, 2, nil, blocks[0].insts[0])
	got := StmtsToString(d.stmts)
	if !strings.Contains(got, "// unstructured conditional jump:") {
		t.Fatalf("iterator-close guard was structured:\n%s", got)
	}
}

// TestRegionFallbackEmitsOpaqueRangeOnce covers the region-tree fallback: a
// handcrafted opaque range emits every unemitted reachable block exactly once,
// with a unique label, explicit edges, and a single range note.
func TestRegionFallbackEmitsOpaqueRangeOnce(t *testing.T) {
	blocks := []*block{jumpBlock(0, 1), jumpBlock(1, 2), jumpBlock(2, 3), jumpBlock(3, 3)}
	d := loopTestCtx(blocks)
	d.emitted[0] = true // the structured walk already owns the entry block
	d.regions = &region{kind: regionSeq, lo: 0, hi: len(blocks), children: []*region{
		{kind: regionOpaque, lo: 1, hi: len(blocks)},
	}}
	if !d.regions.hasFallback() {
		t.Fatal("opaque region was not reported as fallback")
	}
	d.emitRegionFallback()
	for _, i := range []int{1, 2, 3} {
		if !d.emitted[i] {
			t.Fatalf("block %d was not emitted by the region fallback:\n%s", i, StmtsToString(d.stmts))
		}
	}
	if rem := d.remainingBlocks(); len(rem) != 0 {
		t.Fatalf("remainingBlocks = %v, want none", rem)
	}
	got := StmtsToString(d.stmts)
	if want := "$L1: // unstructured region blocks 1-3\n"; !strings.Contains(got, want) {
		t.Fatalf("missing region note %q in:\n%s", want, got)
	}
	if n := strings.Count(got, "unstructured region"); n != 1 {
		t.Fatalf("region note emitted %d times, want once:\n%s", n, got)
	}
	// Blocks are emitted once: block 1 jumps to 2 once, blocks 2 and 3 jump
	// to 3.
	if n := strings.Count(got, "goto $L2;"); n != 1 {
		t.Fatalf("goto $L2 emitted %d times, want once:\n%s", n, got)
	}
	if n := strings.Count(got, "goto $L3;"); n != 2 {
		t.Fatalf("goto $L3 emitted %d times, want twice:\n%s", n, got)
	}
	labels := stmtTreeLabelNames(d.stmts)
	for _, name := range []string{"$L1", "$L2", "$L3"} {
		if n := strings.Count(got, name+":"); n != 1 {
			t.Fatalf("label %s defined %d times, want once:\n%s", name, n, got)
		}
	}
	for _, target := range stmtTreeGotoNames(d.stmts) {
		if !labels[target] {
			t.Fatalf("goto %s has no label:\n%s", target, got)
		}
	}
}

// TestRegionFallbackSkipsStructuredRegions keeps the pass silent when the
// region tree is fully structured: it must not emit or label anything, and the
// blocks stay visible as remaining work for the structured walk.
func TestRegionFallbackSkipsStructuredRegions(t *testing.T) {
	blocks := []*block{jumpBlock(0, 1), jumpBlock(1, 2), jumpBlock(2, 3), jumpBlock(3, 3)}
	d := loopTestCtx(blocks)
	d.regions = &region{kind: regionSeq, lo: 0, hi: len(blocks), children: []*region{
		{kind: regionBlock, lo: 0, hi: 2},
		{kind: regionIf, lo: 2, hi: len(blocks), cond: 2},
	}}
	if d.regions.hasFallback() {
		t.Fatal("structured region tree reported fallback")
	}
	d.emitRegionFallback()
	if len(d.stmts) != 0 {
		t.Fatalf("structured regions emitted fallback statements:\n%s", StmtsToString(d.stmts))
	}
	if rem := d.remainingBlocks(); !slices.Equal(rem, []int{0, 1, 2, 3}) {
		t.Fatalf("remainingBlocks = %v, want every block", rem)
	}
}

// TestRegionFallbackCoverageCompleteAndLabelsUnique checks the safety net: the
// region fallback emits only the blocks its opaque regions own, the coverage
// pass catches the rest, and every label stays unique and resolvable.
func TestRegionFallbackCoverageCompleteAndLabelsUnique(t *testing.T) {
	blocks := []*block{jumpBlock(0, 1), jumpBlock(1, 2), jumpBlock(2, 3), jumpBlock(3, 3)}
	d := loopTestCtx(blocks)
	d.regions = &region{kind: regionSeq, lo: 0, hi: len(blocks), children: []*region{
		{kind: regionOpaque, lo: 0, hi: 2, blocks: []int{0, 1}},
	}}
	d.emitRegionFallback()
	if rem := d.remainingBlocks(); !slices.Equal(rem, []int{2, 3}) {
		t.Fatalf("remainingBlocks = %v, want [2 3]", rem)
	}
	if n := strings.Count(StmtsToString(d.stmts), "unstructured region"); n != 1 {
		t.Fatalf("region note emitted %d times, want once:\n%s", n, StmtsToString(d.stmts))
	}
	d.emitCoverage()
	d.verifyCoverage()
	if rem := d.remainingBlocks(); len(rem) != 0 {
		t.Fatalf("coverage left blocks %v unemitted", rem)
	}
	got := StmtsToString(d.stmts)
	labels := stmtTreeLabelNames(d.stmts)
	if len(labels) != len(blocks) {
		t.Fatalf("labels = %v, want one per block:\n%s", labels, got)
	}
	for name := range labels {
		if n := strings.Count(got, name+":"); n != 1 {
			t.Fatalf("label %s defined %d times, want once:\n%s", name, n, got)
		}
	}
	for _, target := range stmtTreeGotoNames(d.stmts) {
		if !labels[target] {
			t.Fatalf("goto %s has no label:\n%s", target, got)
		}
	}
}

// stripLabelNotes removes the diagnostic note from label lines so two emission
// strategies can be compared on structure alone.
func stripLabelNotes(src string) string {
	lines := strings.Split(src, "\n")
	for i, line := range lines {
		if idx := strings.Index(line, ": //"); idx >= 0 {
			lines[i] = line[:idx+1]
		}
	}
	return strings.Join(lines, "\n")
}

// TestRegionFallbackDegradesToLinearCoverage pins the conservative behaviour of
// the coarse region root: the fallback emits the same blocks, labels, and
// edges as the linear coverage pass, differing only in the diagnostic note.
func TestRegionFallbackDegradesToLinearCoverage(t *testing.T) {
	blocks := []*block{jumpBlock(0, 3), jumpBlock(1, 1), jumpBlock(2, 2), jumpBlock(3, 3)}
	newCtx := func() *dctx {
		d := loopTestCtx(blocks)
		d.regions = buildRegionTree(d.cfg)
		d.emitRange(0, 2, nil)
		return d
	}
	cov := newCtx()
	cov.emitCoverage()
	cov.verifyCoverage()
	fb := newCtx()
	fb.emitRegionFallback()
	fb.emitCoverage()
	fb.verifyCoverage()
	for i := range blocks {
		if cov.emitted[i] != fb.emitted[i] {
			t.Fatalf("block %d coverage=%v fallback=%v", i, cov.emitted[i], fb.emitted[i])
		}
	}
	if len(fb.remainingBlocks()) != 0 {
		t.Fatalf("fallback left blocks %v unemitted", fb.remainingBlocks())
	}
	covOut := stripLabelNotes(StmtsToString(cov.stmts))
	fbOut := stripLabelNotes(StmtsToString(fb.stmts))
	if covOut != fbOut {
		t.Fatalf("fallback changed the linear coverage output:\ncoverage:\n%s\nfallback:\n%s", covOut, fbOut)
	}
}

// TestRegionFallbackKeepsFixtureBranchesAndExits guards the existing
// unstructured fixtures: both arms and the exits of the loop/switch fixtures
// still reach the output, every reachable block is emitted, and no label is
// defined twice.
func TestRegionFallbackKeepsFixtureBranchesAndExits(t *testing.T) {
	f := openAbcFixture(t, "flow_fallback.abc")
	want := map[string][]string{
		"#*#labeled":    {"if (a3) {", "continue;", "if (a4) {", "break;", "return v0;"},
		"#*#switchLoop": {"case 0:", "continue;", "case 1:", "default:", "break;", "return v6;"},
	}
	seen := map[string]bool{}
	for _, c := range f.Classes {
		for _, m := range c.Methods {
			if m.Code == nil || len(m.Code.Bytes) == 0 {
				continue
			}
			d := decompileMethod(f, m)
			if rem := d.remainingBlocks(); len(rem) != 0 {
				t.Fatalf("%s/%s: reachable blocks %v were not emitted", c.Name, m.Name, rem)
			}
			got := StmtsToString(d.stmts)
			labels := stmtTreeLabelNames(d.stmts)
			for name := range labels {
				if n := strings.Count(got, name+":"); n != 1 {
					t.Fatalf("%s/%s: label %s defined %d times:\n%s", c.Name, m.Name, name, n, got)
				}
			}
			for _, target := range stmtTreeGotoNames(d.stmts) {
				if !labels[target] {
					t.Fatalf("%s/%s: goto %s has no label:\n%s", c.Name, m.Name, target, got)
				}
			}
			if wants, ok := want[m.Name]; !ok {
				continue
			} else {
				seen[m.Name] = true
				for _, w := range wants {
					if !strings.Contains(got, w) {
						t.Fatalf("%s/%s: missing %q in:\n%s", c.Name, m.Name, w, got)
					}
				}
			}
		}
	}
	for name := range want {
		if !seen[name] {
			t.Fatalf("fixture method %q not found", name)
		}
	}
}

// TestConstantCond covers the literal evaluator used by flushPath. Anything
// that can change value at runtime must stay unknown so its guard remains
// visible and its side effects are never folded away.
func TestConstantCond(t *testing.T) {
	cases := []struct {
		name  string
		cond  Expr
		value bool
		known bool
	}{
		{"true", boolExpr(true), true, true},
		{"false", boolExpr(false), false, true},
		{"double true", &Un{Op: "!!", X: boolExpr(true)}, true, true},
		{"double false", &Un{Op: "!!", X: boolExpr(false)}, false, true},
		{"not undefined", &Un{Op: "!", X: undefinedExpr()}, true, true},
		{"not null", &Un{Op: "!", X: nullExpr()}, true, true},
		{"not zero", &Un{Op: "!", X: intExpr(0)}, true, true},
		{"not one", &Un{Op: "!", X: intExpr(1)}, false, true},
		{"not empty string", &Un{Op: "!", X: stringExpr("")}, true, true},
		{"not string", &Un{Op: "!", X: stringExpr("x")}, false, true},
		{"undefined equal", &Bin{Op: "==", L: undefinedExpr(), R: undefinedExpr()}, true, true},
		{"undefined strict equal", &Bin{Op: "===", L: undefinedExpr(), R: undefinedExpr()}, true, true},
		{"undefined not equal", &Bin{Op: "!=", L: undefinedExpr(), R: undefinedExpr()}, false, true},
		{"undefined strict not equal", &Bin{Op: "!==", L: undefinedExpr(), R: undefinedExpr()}, false, true},
		{"nan", &Const{Text: "NaN"}, false, false},
		{"infinity", &Const{Text: "Infinity"}, false, false},
		{"variable", varExpr("c"), false, false},
		{"property", &Prop{Obj: varExpr("iter"), Name: "done"}, false, false},
		{"call", &Call{Callee: varExpr("next")}, false, false},
		{"mixed equality", &Bin{Op: "===", L: varExpr("c"), R: nullExpr()}, false, false},
		{"different literals", &Bin{Op: "===", L: nullExpr(), R: undefinedExpr()}, false, false},
		{"short circuit", &Bin{Op: "&&", L: boolExpr(true), R: boolExpr(false)}, false, false},
	}
	for _, c := range cases {
		t.Run(c.name, func(t *testing.T) {
			value, known := constantCond(c.cond)
			if value != c.value || known != c.known {
				t.Fatalf("constantCond(%s) = (%t, %t), want (%t, %t)",
					exprString(c.cond), value, known, c.value, c.known)
			}
		})
	}
}

// flushPathBlocks is a four-block CFG for the literal-guard cases: the
// conditional at block 0 targets block 2 and falls through to block 1.
func flushPathBlocks() []*block {
	return []*block{jumpBlock(0, 2), jumpBlock(1, 3), jumpBlock(2, 3), jumpBlock(3, 3)}
}

// TestFlushPathDropsDeadConstantGuard verifies that a constantly false guard
// leaves no diagnostic and no dead alternative: control simply falls through.
func TestFlushPathDropsDeadConstantGuard(t *testing.T) {
	cases := []struct {
		name string
		cond Expr
	}{
		{"false", boolExpr(false)},
		{"not one", &Un{Op: "!", X: intExpr(1)}},
		{"not string", &Un{Op: "!", X: stringExpr("x")}},
		{"undefined strict not equal", &Bin{Op: "!==", L: undefinedExpr(), R: undefinedExpr()}},
	}
	for _, c := range cases {
		t.Run(c.name, func(t *testing.T) {
			d := loopTestCtx(flushPathBlocks())
			if next := d.flushPath(c.cond, 2, 1, 1, nil); next != 1 {
				t.Fatalf("flushPath returned %d, want fallthrough 1", next)
			}
			if got := StmtsToString(d.stmts); got != "" {
				t.Fatalf("dead guard emitted statements:\n%s", got)
			}
			if len(d.jumpLabels) != 0 {
				t.Fatalf("dead guard recorded jump targets: %v", d.jumpLabels)
			}
		})
	}
}

// TestFlushPathKeepsDeadCloseFlagMarker pins the one dead guard that keeps its
// diagnostic: iterator-close recovery recognizes the compiler's always-false
// close flag, so removing it would lose that evidence.
func TestFlushPathKeepsDeadCloseFlagMarker(t *testing.T) {
	d := loopTestCtx(flushPathBlocks())
	cond := &Un{Op: "!!", X: boolExpr(false)}
	if next := d.flushPath(cond, 2, 1, 1, nil); next != -1 {
		t.Fatalf("flushPath returned %d, want -1", next)
	}
	got := StmtsToString(d.stmts)
	if want := "// unstructured conditional jump: if (!!false) goto block 2\n"; got != want {
		t.Fatalf("got:\n%s\nwant:\n%s", got, want)
	}
}

// TestFlushPathFoldsConstantTrueGuard verifies that a constantly true guard
// keeps its target edge as an unconditional jump instead of an if whose other
// arm is dead.
func TestFlushPathFoldsConstantTrueGuard(t *testing.T) {
	cases := []struct {
		name string
		cond Expr
	}{
		{"true", boolExpr(true)},
		{"double true", &Un{Op: "!!", X: boolExpr(true)}},
		{"not undefined", &Un{Op: "!", X: undefinedExpr()}},
		{"not null", &Un{Op: "!", X: nullExpr()}},
		{"not zero", &Un{Op: "!", X: intExpr(0)}},
		{"not empty string", &Un{Op: "!", X: stringExpr("")}},
		{"undefined equal", &Bin{Op: "==", L: undefinedExpr(), R: undefinedExpr()}},
		{"undefined strict equal", &Bin{Op: "===", L: undefinedExpr(), R: undefinedExpr()}},
	}
	for _, c := range cases {
		t.Run(c.name, func(t *testing.T) {
			d := loopTestCtx(flushPathBlocks())
			if next := d.flushPath(c.cond, 2, 1, 1, nil); next != -1 {
				t.Fatalf("flushPath returned %d, want -1", next)
			}
			if got, want := StmtsToString(d.stmts), "goto $L2;\n"; got != want {
				t.Fatalf("got:\n%s\nwant:\n%s", got, want)
			}
			if !d.jumpLabels[2] {
				t.Fatalf("taken target was not recorded as a jump target: %v", d.jumpLabels)
			}
		})
	}
}

// TestFlushPathFoldsConstantTrueLoopEdge verifies that a literal guard keeps
// its loop semantics: a header target is a continue and a loop exit is a
// break.
func TestFlushPathFoldsConstantTrueLoopEdge(t *testing.T) {
	blocks := []*block{jumpBlock(0, 1), jumpBlock(1, 2), jumpBlock(2, 2)}

	d, l := newLoopTestCtx(blocks)
	d.loopStack = []*loop{l}
	if next := d.flushPath(boolExpr(true), 0, 1, 2, l); next != -1 {
		t.Fatalf("header guard returned %d, want -1", next)
	}
	if got, want := StmtsToString(d.stmts), "continue;\n"; got != want {
		t.Fatalf("header guard got:\n%s\nwant:\n%s", got, want)
	}

	d, l = newLoopTestCtx(blocks)
	d.loopStack = []*loop{l}
	if next := d.flushPath(boolExpr(true), 2, 1, 1, l); next != -1 {
		t.Fatalf("exit guard returned %d, want -1", next)
	}
	if got, want := StmtsToString(d.stmts), "break;\n"; got != want {
		t.Fatalf("exit guard got:\n%s\nwant:\n%s", got, want)
	}
}

// TestFlushPathKeepsUnknownConditionMarker verifies that a condition that
// depends on runtime state, including a call that may have side effects, still
// takes the existing diagnostic path.
func TestFlushPathKeepsUnknownConditionMarker(t *testing.T) {
	jnez := flowInsn("jnez")
	jmp := flowInsn("jmp")
	blocks := []*block{
		{index: 0, start: 0, insts: []isa.Inst{{Offset: 0, Insn: jnez, Target: 2}}, succ: []int{2, 1}},
		{index: 1, start: 1, insts: []isa.Inst{{Offset: 1, Insn: jmp, Target: 2}}, pred: []int{0, 3}, succ: []int{2}},
		{index: 2, start: 2, insts: []isa.Inst{{Offset: 2, Insn: jmp, Target: 2}}, pred: []int{0, 1}},
		{index: 3, start: 3, insts: []isa.Inst{{Offset: 3, Insn: jmp, Target: 1}}, succ: []int{1}},
	}
	cases := []struct {
		name string
		cond Expr
		text string
	}{
		{"property", &Prop{Obj: varExpr("iter"), Name: "done"}, "// unstructured conditional jump: if (iter.done) goto block 2"},
		{"call", &Call{Callee: varExpr("next")}, "// unstructured conditional jump: if (next()) goto block 2"},
	}
	for _, c := range cases {
		t.Run(c.name, func(t *testing.T) {
			d := loopTestCtx(blocks)
			d.cfg.ipdom = []int{-1, -1, -1, -1}
			if next := d.flushPath(c.cond, 2, 1, 4, nil); next != -1 {
				t.Fatalf("flushPath returned %d, want -1", next)
			}
			got := StmtsToString(d.stmts)
			if !strings.Contains(got, c.text) {
				t.Fatalf("missing %q in:\n%s", c.text, got)
			}
		})
	}
}

// TestFlushPathStructuresPureReturnUndefinedGuard verifies that a guard whose
// taken edge targets a single returnundefined block becomes an early return.
// The shown condition stays on the live path; only the pure tail block is
// folded into return, so no edge or side effect is hidden.
func TestFlushPathStructuresPureReturnUndefinedGuard(t *testing.T) {
	jnez := flowInsn("jnez")
	jmp := flowInsn("jmp")
	retUndef := &isa.Insn{Mnemonic: "returnundefined", Return: true, Size: 1}
	blocks := []*block{
		{index: 0, start: 0, insts: []isa.Inst{{Offset: 0, Insn: jnez, Target: 2}}, succ: []int{2, 1}},
		{index: 1, start: 1, insts: []isa.Inst{{Offset: 1, Insn: jmp, Target: 2}}, pred: []int{0}, succ: []int{2}},
		{index: 2, start: 2, insts: []isa.Inst{{Offset: 2, Insn: retUndef}}, pred: []int{0, 1}},
	}
	d := loopTestCtx(blocks)
	if next := d.flushPath(varExpr("c"), 2, 1, 1, nil); next != 1 {
		t.Fatalf("flushPath returned %d, want fallthrough 1", next)
	}
	if got, want := StmtsToString(d.stmts), "if (c) {\n  return;\n}\n"; got != want {
		t.Fatalf("guard output:\n%s\nwant:\n%s", got, want)
	}
	if len(d.jumpLabels) != 0 {
		t.Fatalf("early return recorded jump targets: %v", d.jumpLabels)
	}

	// A target block with extra instructions is not a pure returnundefined
	// tail and keeps the diagnostic path.
	blocks[2].insts = []isa.Inst{{Offset: 2, Insn: flowInsn("nop")}, {Offset: 3, Insn: retUndef}}
	d = loopTestCtx(blocks)
	if next := d.flushPath(varExpr("c"), 2, 1, 1, nil); next != -1 {
		t.Fatalf("non-pure target returned %d, want -1", next)
	}
	if got := StmtsToString(d.stmts); !strings.Contains(got, "// unstructured conditional jump: if (c) goto block 2") {
		t.Fatalf("non-pure target lost diagnostic:\n%s", got)
	}

	// Iterator-close guards keep their diagnostic for for-of recovery even if
	// the target happens to be returnundefined.
	blocks[2].insts = []isa.Inst{{Offset: 2, Insn: retUndef}}
	d = loopTestCtx(blocks)
	closeCond := &Bin{Op: "==", L: undefinedExpr(), R: &Prop{Obj: varExpr("iter"), Name: "return"}}
	if next := d.flushPath(closeCond, 2, 1, 1, nil); next != -1 {
		t.Fatalf("iterator-close guard returned %d, want -1", next)
	}
	if got := StmtsToString(d.stmts); !strings.Contains(got, "unstructured conditional jump") {
		t.Fatalf("iterator-close guard lost diagnostic:\n%s", got)
	}
}

// TestFlushPathStructuresPureReturnValueGuard covers a forward guard whose
// target block computes and returns a value. The branch becomes an early
// return and the shared target stays unclaimed for other incoming paths.
func TestFlushPathStructuresPureReturnValueGuard(t *testing.T) {
	jnez := flowInsn("jnez")
	jmp := flowInsn("jmp")
	lda := flowInsn("lda")
	ret := flowInsn("return")
	blocks := []*block{
		{index: 0, start: 0, insts: []isa.Inst{{Offset: 0, Insn: jnez, Target: 2}}, succ: []int{2, 1}},
		{index: 1, start: 1, insts: []isa.Inst{{Offset: 1, Insn: jmp, Target: 2}}, pred: []int{0}, succ: []int{2}},
		{index: 2, start: 2, insts: []isa.Inst{
			{Offset: 2, Insn: lda, Values: []isa.Value{regOperand(0)}},
			{Offset: 3, Insn: ret},
		}, pred: []int{0, 1}},
	}
	d := loopTestCtx(blocks)
	d.env.reg[0] = varExpr("x")
	if next := d.flushPath(varExpr("c"), 2, 1, 1, nil); next != 1 {
		t.Fatalf("flushPath returned %d, want fallthrough 1", next)
	}
	if got, want := StmtsToString(d.stmts), "if (c) {\n  return x;\n}\n"; got != want {
		t.Fatalf("guard output:\n%s\nwant:\n%s", got, want)
	}
	if len(d.jumpLabels) != 0 {
		t.Fatalf("early return recorded jump targets: %v", d.jumpLabels)
	}
	if d.emitted[2] {
		t.Fatal("shared return target was claimed by the guard")
	}
}

// TestFlushPathStructuresCrossTryAtomReturn permits crossing a try boundary
// only for a single pure atom return, which cannot throw or observe handlers.
func TestFlushPathStructuresCrossTryAtomReturn(t *testing.T) {
	jnez := flowInsn("jnez")
	jmp := flowInsn("jmp")
	ldundef := flowInsn("ldundefined")
	ret := flowInsn("return")
	blocks := []*block{
		{index: 0, start: 0, insts: []isa.Inst{{Offset: 0, Insn: jnez, Target: 2}}, succ: []int{2, 1}},
		{index: 1, start: 1, insts: []isa.Inst{{Offset: 1, Insn: jmp, Target: 2}}, pred: []int{0}, succ: []int{2}},
		{index: 2, start: 2, insts: []isa.Inst{
			{Offset: 2, Insn: ldundef},
			{Offset: 3, Insn: ret},
		}, pred: []int{0, 1}},
	}
	d := loopTestCtx(blocks)
	d.cfg.tries = []tryRegion{{blockStart: 1, blockEnd: 3}}
	if next := d.flushPath(varExpr("c"), 2, 1, 1, nil); next != 1 {
		t.Fatalf("flushPath returned %d, want fallthrough 1", next)
	}
	if got, want := StmtsToString(d.stmts), "if (c) {\n  return undefined;\n}\n"; got != want {
		t.Fatalf("cross-try atom return output:\n%s\nwant:\n%s", got, want)
	}
}

// TestSharedTerminalEpilogueInlinesExit verifies that a terminal return block
// shared by several branches is emitted inline at an explicit exit instead of
// becoming a goto target, while a single-predecessor terminal block stays a
// normal goto target.
func TestSharedTerminalEpilogueInlinesExit(t *testing.T) {
	jmp := flowInsn("jmp")
	ret := flowInsn("return")
	ldtrue := flowInsn("ldtrue")
	blocks := []*block{
		{index: 0, start: 0, insts: []isa.Inst{{Offset: 0, Insn: jmp, Target: 2}}, succ: []int{2}},
		{index: 1, start: 1, insts: []isa.Inst{{Offset: 1, Insn: jmp, Target: 2}}, succ: []int{2}, pred: []int{0}},
		{index: 2, start: 2, insts: []isa.Inst{{Offset: 2, Insn: ldtrue}, {Offset: 3, Insn: ret}}, pred: []int{0, 1}},
	}
	d := loopTestCtx(blocks)
	st, ok := d.terminalExitStmts(0, 2)
	if !ok {
		t.Fatal("shared terminal epilogue was not inlined")
	}
	if got, want := StmtsToString(st), "return true;\n"; got != want {
		t.Fatalf("inlined terminal = %q, want %q", got, want)
	}
	if !d.emitted[2] {
		t.Fatal("inlined shared terminal block was not marked emitted")
	}
	// A single-predecessor terminal block keeps the ordinary goto path.
	blocks[1].pred = nil
	blocks[2].pred = []int{0}
	d = loopTestCtx(blocks)
	if _, ok := d.terminalExitStmts(0, 2); ok {
		t.Fatal("single-predecessor terminal block was inlined")
	}
}

// TestForwardRangeSkipsElidedHandler covers a forwarded arm range that still
// contains a nested rethrow handler already consumed by its try wrapper. The
// dead handler must not block structuring the guard.
func TestForwardRangeSkipsElidedHandler(t *testing.T) {
	jnez := flowInsn("jnez")
	jmp := flowInsn("jmp")
	ret := flowInsn("return")
	blocks := []*block{
		{index: 0, start: 0, insts: []isa.Inst{{Offset: 0, Insn: jnez, Target: 4}}, succ: []int{4, 1}},
		{index: 1, start: 1, insts: []isa.Inst{{Offset: 1, Insn: jmp, Target: 2}}, succ: []int{2}, pred: []int{0}},
		{index: 2, start: 2, insts: []isa.Inst{{Offset: 2, Insn: jmp, Target: 4}}, succ: []int{4}, pred: []int{1}},
		{index: 3, start: 3, insts: []isa.Inst{{Offset: 3, Insn: ret}}, succ: nil},
		{index: 4, start: 4, insts: []isa.Inst{{Offset: 4, Insn: ret}}, succ: nil, pred: []int{0, 2}},
	}
	d := loopTestCtx(blocks)
	catches := []tryCatch{{start: 3, end: 4, typeName: "any"}}
	d.cfg.handlers = catches
	d.cfg.handlerAt = map[int]int{3: 0}
	d.emitted[3] = true
	if _, ok := d.ownedForwardRange(1, 4, 0, nil); !ok {
		t.Fatal("forward range rejected an already-elided handler block")
	}
}
