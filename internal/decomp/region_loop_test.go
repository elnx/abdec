package decomp

import (
	"strings"
	"testing"
)

// regionLoopFor returns the loop region the block walk dispatches for header.
// A loop header can share its start block with the guard if region, so the
// index must keep the loop.
func regionLoopFor(t *testing.T, d *dctx, header int) *region {
	t.Helper()
	r := d.regionAt(header)
	if r == nil || r.kind != regionLoop || r.loop == nil || r.loop.header != header {
		t.Fatalf("block %d is not indexed as a loop region: %#v", header, r)
	}
	return r
}

// claimRegionLoop drives the same entry point the block walk uses.
func claimRegionLoop(t *testing.T, d *dctx, r *region, hi int) (int, bool) {
	t.Helper()
	return d.emitRegionLoopAt(r.loop.header, hi, nil)
}

// regionLoopStatement reports whether stmts contain a loop statement. emitLoop
// synthesizes the loop from its body, so the statement kind depends on the
// recovered shape.
func regionLoopStatement(stmts []Stmt) bool {
	found := false
	forEachStmt(stmts, func(s Stmt) {
		switch s.(type) {
		case *While, *DoWhile, *For, *ForOf:
			found = true
		}
	})
	return found
}

// conditionalBlocks returns the blocks in [lo,hi) that end in a conditional
// jump, in source order.
func conditionalBlocks(c *cfg, lo, hi int) []int {
	var out []int
	for b := lo; b < hi; b++ {
		blk := c.blocks[b]
		if len(blk.insts) == 0 {
			continue
		}
		last := blk.insts[len(blk.insts)-1]
		if last.Insn != nil && last.Insn.Jump && last.Insn.Cond {
			out = append(out, b)
		}
	}
	return out
}

// TestRegionLoopClaimsFixtureLoops drives the same entry point the block walk
// uses and requires the region path to emit each fixture loop. The emitted
// statement must be a real loop and the whole span must be claimed.
func TestRegionLoopClaimsFixtureLoops(t *testing.T) {
	cases := []struct {
		fixture, method string
		header          int
	}{
		{"control_flow.abc", "#*#sum", 1},
		{"control_flow.abc", "#*#keys", 4},
		{"flow_fallback.abc", "#*#labeled", 1},
	}
	for _, tc := range cases {
		t.Run(tc.fixture+"/"+tc.method, func(t *testing.T) {
			f := openAbcFixture(t, tc.fixture)
			m := fixtureMethod(t, f, tc.method)
			d := newDctx(f, m)
			r := regionLoopFor(t, d, tc.header)
			l := r.loop
			d.env.acc = varExpr("cond")
			next, ok := claimRegionLoop(t, d, r, len(d.cfg.blocks))
			if !ok {
				t.Fatalf("region loop at block %d was not claimed", tc.header)
			}
			if next != l.end {
				t.Fatalf("region loop returned %d, want end %d", next, l.end)
			}
			got := StmtsToString(d.stmts)
			if !regionLoopStatement(d.stmts) {
				t.Fatalf("region path emitted no loop statement:\n%s", got)
			}
			if strings.Contains(got, "unstructured") {
				t.Fatalf("region loop kept an unstructured marker:\n%s", got)
			}
			for b := tc.header; b < l.end; b++ {
				if d.cfg.reachable[b] && !d.emitted[b] {
					t.Fatalf("loop span block %d was not emitted:\n%s", b, got)
				}
			}
		})
	}
}

// TestRegionLoopBodyKeepsGuardsStructured proves the loop fixtures whose body
// the region tree fully describes: every conditional the loop body tests is
// owned by an if region, and the decompiled method contains no
// unstructured conditional jump.
func TestRegionLoopBodyKeepsGuardsStructured(t *testing.T) {
	cases := []struct {
		fixture, method string
		header          int
	}{
		{"control_flow.abc", "#*#sum", 1},
		{"control_flow.abc", "#*#keys", 4},
		{"flow_fallback.abc", "#*#labeled", 1},
	}
	for _, tc := range cases {
		t.Run(tc.fixture+"/"+tc.method, func(t *testing.T) {
			f := openAbcFixture(t, tc.fixture)
			m := fixtureMethod(t, f, tc.method)
			d := newDctx(f, m)
			r := regionLoopFor(t, d, tc.header)
			l := r.loop
			if opaques := r.body.opaqueRegions(); len(opaques) != 0 {
				t.Fatalf("loop body unexpectedly needs %d opaque regions", len(opaques))
			}
			structure := map[int]bool{}
			r.body.walk(func(n *region) {
				if n.kind == regionIf {
					structure[n.cond] = true
				}
			})
			conds := conditionalBlocks(d.cfg, tc.header, l.end)
			if len(conds) == 0 {
				t.Fatal("fixture loop has no conditional block")
			}
			for _, b := range conds {
				if !structure[b] {
					t.Fatalf("loop conditional block %d is not owned by an if region", b)
				}
			}
			if !structure[l.header] {
				t.Fatalf("loop header block %d is not kept as a structured guard", l.header)
			}
			res, err := Method(f, m)
			if err != nil {
				t.Fatal(err)
			}
			got := StmtsToString(res.Stmts)
			if strings.Contains(got, "unstructured conditional jump") {
				t.Fatalf("structured loop fell back to a conditional jump marker:\n%s", got)
			}
		})
	}
}

// TestRegionLoopGuardEmitsWhile covers the canonical while(true) guard on a
// handcrafted CFG: the header conditional is a loop exit, the body jumps back,
// and the region path must emit a structured while test without a marker.
func TestRegionLoopGuardEmitsWhile(t *testing.T) {
	c := regionTestCFG([]*block{
		regionTestBlock(0, regionTestJnez, 2, 2, 1),
		regionTestBlock(1, regionTestJmp, 0, 0),
		regionTestBlock(2, regionTestRet, 0),
	})
	root := buildRegionTree(c)
	l := c.loops[0]
	if l == nil {
		t.Fatal("handcrafted guard loop was not detected")
	}
	d := newTestDctx()
	d.cfg = c
	d.regions = root
	d.regionByStart = indexRegionStarts(root)
	d.env.acc = varExpr("cond")
	r := regionLoopFor(t, d, 0)
	guard := regionFirstOfKind(r.body, regionIf)
	if guard == nil || guard.cond != 0 {
		t.Fatalf("loop body lost its header guard: %s", regionDebugString(r.body))
	}
	if guard.join != l.end {
		t.Fatalf("guard join = %d, want loop end %d", guard.join, l.end)
	}
	next, ok := claimRegionLoop(t, d, r, len(c.blocks))
	if !ok || next != l.end {
		t.Fatalf("region loop claim = (%d,%v), want (%d,true)", next, ok, l.end)
	}
	got := StmtsToString(d.stmts)
	if !strings.Contains(got, "while (!cond)") {
		t.Fatalf("loop guard was not structured as the while test:\n%s", got)
	}
	if strings.Contains(got, "unstructured") || strings.Contains(got, "goto $L") {
		t.Fatalf("guard loop kept a fallback marker:\n%s", got)
	}
}

// TestRegionLoopDeclinesWhileEmittingBody keeps the region entry point
// reentrancy-safe: while emitLoop walks the body with the loop as its
// enclosing loop, the same region must not claim the loop again.
func TestRegionLoopDeclinesWhileEmittingBody(t *testing.T) {
	c := regionTestCFG([]*block{
		regionTestBlock(0, regionTestJnez, 2, 2, 1),
		regionTestBlock(1, regionTestJmp, 0, 0),
		regionTestBlock(2, regionTestRet, 0),
	})
	root := buildRegionTree(c)
	l := c.loops[0]
	d := newTestDctx()
	d.cfg = c
	d.regions = root
	d.regionByStart = indexRegionStarts(root)
	d.env.acc = varExpr("cond")
	if next, ok := d.emitRegionLoopAt(0, len(c.blocks), l); ok || next != 0 {
		t.Fatalf("loop body re-claimed its own loop: (%d,%v)", next, ok)
	}
	if len(d.stmts) != 0 {
		t.Fatalf("declined claim emitted statements:\n%s", StmtsToString(d.stmts))
	}
}

// TestRegionLoopDeclinesMismatchedShape covers the conservative boundary: a
// loop whose region span or body escapes the requested range is left to the
// existing walk.
func TestRegionLoopDeclinesMismatchedShape(t *testing.T) {
	f := openAbcFixture(t, "control_flow.abc")
	m := fixtureMethod(t, f, "#*#sum")
	d := newDctx(f, m)
	r := regionLoopFor(t, d, 1)
	l := r.loop
	d.env.acc = varExpr("cond")

	if _, ok := d.emitRegionLoopAt(1, l.end-1, nil); ok {
		t.Fatal("loop with end beyond hi was claimed")
	}
	if len(d.stmts) != 0 {
		t.Fatalf("declined span emitted statements:\n%s", StmtsToString(d.stmts))
	}

	// A body leaf outside the loop span invalidates the region claim.
	bad := &region{kind: regionLoop, lo: 1, hi: l.end, loop: l,
		body: &region{kind: regionOpaque, lo: 1, hi: l.end, blocks: []int{l.end}}}
	if _, ok := d.emitRegionLoop(bad, 1, len(d.cfg.blocks), nil); ok {
		t.Fatal("loop with an out-of-span body block was claimed")
	}
	if _, ok := d.emitRegionLoop(&region{kind: regionLoop, lo: 1, hi: l.end, loop: l}, 1, len(d.cfg.blocks), nil); ok {
		t.Fatal("loop without a body region was claimed")
	}

	// Loop metadata that contradicts the span must decline too.
	badLoop := &loop{header: 1, latch: 2, end: l.end, body: newBitset(len(d.cfg.blocks))}
	badLoop.body.set(l.end)
	engine := &region{kind: regionLoop, lo: 1, hi: l.end, loop: badLoop,
		body: &region{kind: regionOpaque, lo: 1, hi: l.end, blocks: []int{1, 2}}}
	if _, ok := d.emitRegionLoop(engine, 1, len(d.cfg.blocks), nil); ok {
		t.Fatal("loop with an out-of-span body bit was claimed")
	}
}

// TestRegionLoopBlockWalkStaysStructured runs the integrated block walk on the
// loop fixture: the region start is indexed, the walk claims it, and every
// reachable block is still emitted without a condition-jump marker.
func TestRegionLoopBlockWalkStaysStructured(t *testing.T) {
	f := openAbcFixture(t, "control_flow.abc")
	m := fixtureMethod(t, f, "#*#sum")
	d := newDctx(f, m)
	if r := regionLoopFor(t, d, 1); r.loop.end <= 1 {
		t.Fatalf("loop end = %d, want a non-empty body", r.loop.end)
	}
	d.emitRange(0, len(d.cfg.blocks), nil)
	got := StmtsToString(d.stmts)
	if !regionLoopStatement(d.stmts) {
		t.Fatalf("block walk emitted no loop:\n%s", got)
	}
	if strings.Contains(got, "unstructured conditional jump") {
		t.Fatalf("loop guard fell back to a marker:\n%s", got)
	}
	for i := range d.cfg.blocks {
		if d.cfg.reachable[i] && !d.emitted[i] {
			t.Fatalf("reachable block %d was not emitted:\n%s", i, got)
		}
	}
}

// TestRegionLoopIndexesFixtureLoops pins the dispatch invariant on every loop
// of the loop fixtures: each loop header is indexed as its own loop region, the
// body stays inside the claimed span, and a direct region claim emits a loop
// statement without a conditional-jump marker.
func TestRegionLoopIndexesFixtureLoops(t *testing.T) {
	for _, fixture := range []string{"control_flow.abc", "flow_fallback.abc"} {
		f := openAbcFixture(t, fixture)
		for _, cl := range f.Classes {
			for _, m := range cl.Methods {
				if m.Code == nil || len(m.Code.Bytes) == 0 {
					continue
				}
				name := fixture + "/" + m.Name
				probe := newDctx(f, m)
				var loops []*region
				probe.regions.walk(func(r *region) {
					if r.kind == regionLoop && r.loop != nil {
						loops = append(loops, r)
					}
				})
				if len(loops) == 0 {
					continue
				}
				for _, r := range loops {
					if got := probe.regionAt(r.loop.header); got != r {
						t.Fatalf("%s: loop header %d indexed as %#v", name, r.loop.header, got)
					}
					if !regionLoopBodyInRange(r.body, r.loop.header, r.loop.end) {
						t.Fatalf("%s: loop body escapes [%d,%d)", name, r.loop.header, r.loop.end)
					}
					if !loopBodyInRange(r.loop, r.loop.header, len(probe.cfg.blocks)) {
						t.Fatalf("%s: loop block set escapes [%d,%d)", name, r.loop.header, r.loop.end)
					}
				}
				res, err := Method(f, m)
				if err != nil {
					t.Fatal(err)
				}
				if got := StmtsToString(res.Stmts); strings.Contains(got, "unstructured conditional jump") {
					t.Fatalf("%s: loop method kept a conditional-jump marker:\n%s", name, got)
				}
				for _, r := range loops {
					d := newDctx(f, m)
					rr := regionLoopFor(t, d, r.loop.header)
					d.env.acc = varExpr("cond")
					next, ok := claimRegionLoop(t, d, rr, len(d.cfg.blocks))
					if !ok || next != rr.loop.end {
						t.Fatalf("%s: loop claim = (%d,%v), want (%d,true)", name, next, ok, rr.loop.end)
					}
					if !regionLoopStatement(d.stmts) {
						t.Fatalf("%s: region claim emitted no loop:\n%s", name, StmtsToString(d.stmts))
					}
				}
			}
		}
	}
}

// TestRegionLoopNestedConditionalExitsStructured keeps a body conditional that
// breaks or continues structured. The region tree must represent the guard,
// the loop-exit test, and the nested if, and the emitted loop must contain no
// conditional-jump marker.
func TestRegionLoopNestedConditionalExitsStructured(t *testing.T) {
	c := regionTestCFG([]*block{
		regionTestBlock(0, regionTestJmp, 1, 1),
		regionTestBlock(1, regionTestJnez, 3, 3, 2),
		regionTestBlock(2, regionTestJmp, 1, 1),
		regionTestBlock(3, regionTestJnez, 8, 8, 4),
		regionTestBlock(4, regionTestJnez, 6, 6, 5),
		regionTestBlock(5, regionTestJmp, 7, 7),
		regionTestBlock(6, regionTestJmp, 7, 7),
		regionTestBlock(7, regionTestJmp, 1, 1),
		regionTestBlock(8, regionTestRet, 0),
	})
	root := buildRegionTree(c)
	l := c.loops[1]
	if l == nil {
		t.Fatal("handcrafted nested loop was not detected")
	}
	d := newTestDctx()
	d.cfg = c
	d.regions = root
	d.regionByStart = indexRegionStarts(root)
	d.env.acc = varExpr("cond")
	r := regionLoopFor(t, d, 1)
	if ifs := countRegionKind(r.body, regionIf); ifs < 3 {
		t.Fatalf("loop body keeps %d if regions, want guard, exit test, and nested if: %s", ifs, regionDebugString(r.body))
	}
	next, ok := claimRegionLoop(t, d, r, len(c.blocks))
	if !ok || next != l.end {
		t.Fatalf("region loop claim = (%d,%v), want (%d,true)", next, ok, l.end)
	}
	got := StmtsToString(d.stmts)
	if strings.Contains(got, "unstructured") || strings.Contains(got, "goto $L") {
		t.Fatalf("nested loop exits fell back to a marker:\n%s", got)
	}
	for _, want := range []string{"break;", "continue;"} {
		if !strings.Contains(got, want) {
			t.Fatalf("missing %q in:\n%s", want, got)
		}
	}
}

func countRegionKind(root *region, kind regionKind) int {
	n := 0
	root.walk(func(r *region) {
		if r.kind == kind {
			n++
		}
	})
	return n
}
