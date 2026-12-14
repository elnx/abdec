package decomp

import (
	"os"
	"strings"
	"testing"

	"github.com/elnx/abdec/internal/abc"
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

// TestUnstructuredUnconditionalJumpKeepsEdge covers requirement 4: a backward
// jump that cannot become a continue is emitted as label plus goto.
func TestUnstructuredUnconditionalJumpKeepsEdge(t *testing.T) {
	f := openAbcFixture(t, "flow_fallback.abc")
	m := fixtureMethod(t, f, "#*#labeled")
	res, err := Method(f, m)
	if err != nil {
		t.Fatal(err)
	}
	got := StmtsToString(res.Stmts)
	if !strings.Contains(got, "// unstructured jump to block") {
		t.Fatalf("missing diagnostic:\n%s", got)
	}
	at := strings.Index(got, "goto $L1;")
	if at < 0 {
		t.Fatalf("backward jump was dropped:\n%s", got)
	}
	label := strings.Index(got, "$L1:")
	if label < 0 || label > at {
		t.Fatalf("jump target has no label before the goto:\n%s", got)
	}
}

// TestUnstructuredConditionalKeepsBothBranches covers requirement 2: a
// conditional without a usable join keeps its tested condition, the taken edge
// as a goto, and the fallthrough path in the emitted source.
func TestUnstructuredConditionalKeepsBothBranches(t *testing.T) {
	f := openAbcFixture(t, "flow_fallback.abc")
	m := fixtureMethod(t, f, "#*#switchLoop")
	res, err := Method(f, m)
	if err != nil {
		t.Fatal(err)
	}
	got := StmtsToString(res.Stmts)
	if !strings.Contains(got, "unstructured conditional jump: if (") {
		t.Fatalf("tested condition is not visible:\n%s", got)
	}
	at := strings.Index(got, "// backward conditional jump\n")
	if at < 0 {
		t.Fatalf("missing diagnostic:\n%s", got)
	}
	rest := got[at+len("// backward conditional jump\n"):]
	if !strings.HasPrefix(rest, "if (") {
		t.Fatalf("tested condition is not visible:\n%s", got)
	}
	if !strings.Contains(rest, "goto $L1;") {
		t.Fatalf("taken edge was dropped:\n%s", got)
	}
	if !strings.Contains(rest, "return ") {
		t.Fatalf("fallthrough path was dropped:\n%s", got)
	}
	labels := stmtTreeLabelNames(res.Stmts)
	if !labels["$L1"] {
		t.Fatalf("backward edge has no label:\n%s", got)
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
