package decomp

import (
	"testing"

	"github.com/elnx/abdec/internal/isa"
)

// regionOwnedBlocks returns how many leaves own each block. The condition
// block of an if region is owned by its head leaf, so a block that appears
// here twice means the parser assigned it to two subtrees.
func regionOwnedBlocks(root *region) map[int]int {
	counts := map[int]int{}
	root.walk(func(r *region) {
		switch r.kind {
		case regionBlock:
			counts[r.lo]++
		case regionOpaque:
			for _, b := range r.blocks {
				counts[b]++
			}
		}
	})
	return counts
}

func regionFirstOfKind(root *region, kind regionKind) *region {
	var found *region
	root.walk(func(r *region) {
		if found == nil && r.kind == kind {
			found = r
		}
	})
	return found
}

func regionMethodTree(t *testing.T, fixture, method string) (*cfg, *region) {
	t.Helper()
	f := openAbcFixture(t, fixture)
	m := fixtureMethod(t, f, method)
	c := buildCFG(f, m.Code.Bytes, m.Code.TryBlocks)
	return c, buildRegionTree(c)
}

// TestRegionTreeFixtureCoverage asserts the ownership invariant on every
// method of the region fixtures: the tree is non-nil, every reachable block is
// owned by exactly one leaf or opaque block list, and unreachable blocks are
// not owned at all.
func TestRegionTreeFixtureCoverage(t *testing.T) {
	fixtures := []string{"control_flow.abc", "try_nested.abc", "flow_fallback.abc", "finally_probe.abc"}
	for _, fixture := range fixtures {
		f := openAbcFixture(t, fixture)
		for _, cl := range f.Classes {
			for _, m := range cl.Methods {
				if m.Code == nil || len(m.Code.Bytes) == 0 {
					continue
				}
				name := fixture + "/" + cl.Name + "/" + m.Name
				c := buildCFG(f, m.Code.Bytes, m.Code.TryBlocks)
				root := buildRegionTree(c)
				if root == nil {
					t.Fatalf("%s: nil region tree", name)
				}
				counts := regionOwnedBlocks(root)
				for i := range c.blocks {
					if c.reachable[i] {
						if counts[i] != 1 {
							t.Fatalf("%s: reachable block %d owned %d times", name, i, counts[i])
						}
					} else if counts[i] != 0 {
						t.Fatalf("%s: unreachable block %d owned %d times", name, i, counts[i])
					}
				}
				for i, n := range counts {
					if i < 0 || i >= len(c.blocks) {
						t.Fatalf("%s: leaf owns out-of-range block %d", name, i)
					}
					if n > 1 {
						t.Fatalf("%s: block %d appears in %d leaves", name, i, n)
					}
				}
			}
		}
	}
}

// TestRegionTreeStructuredShapes covers fixtures that are fully structured:
// the expected kinds are present and no opaque fallback is needed.
func TestRegionTreeStructuredShapes(t *testing.T) {
	cases := []struct {
		fixture, method string
		kinds           []regionKind
	}{
		{"control_flow.abc", "#*#sum", []regionKind{regionLoop, regionIf}},
		{"control_flow.abc", "#*#keys", []regionKind{regionTry, regionLoop, regionIf}},
		{"try_nested.abc", "#*#cont", []regionKind{regionTry}},
		{"try_nested.abc", "#*#nested", []regionKind{regionTry}},
		{"try_nested.abc", "#*#risky", []regionKind{regionTry, regionIf}},
		{"flow_fallback.abc", "#*#labeled", []regionKind{regionLoop, regionIf}},
	}
	for _, tc := range cases {
		t.Run(tc.fixture+"/"+tc.method, func(t *testing.T) {
			c, root := regionMethodTree(t, tc.fixture, tc.method)
			if root == nil {
				t.Fatal("nil region tree")
			}
			for _, kind := range tc.kinds {
				if regionFirstOfKind(root, kind) == nil {
					t.Fatalf("missing region kind %d in %s", kind, tc.method)
				}
			}
			if opaques := root.opaqueRegions(); len(opaques) != 0 || root.hasFallback() {
				t.Fatalf("%s unexpectedly needs %d opaque fallback regions", tc.method, len(opaques))
			}
			for _, tr := range regionTryNodes(root) {
				if tr.body == nil {
					t.Fatal("try region without protected body")
				}
				if len(tr.catches) == 0 && tr.finally == nil {
					t.Fatal("try region without catch or finally regions")
				}
			}
			counts := regionOwnedBlocks(root)
			for i := range c.blocks {
				if c.reachable[i] && counts[i] != 1 {
					t.Fatalf("reachable block %d owned %d times", i, counts[i])
				}
			}
		})
	}
}

func regionTryNodes(root *region) []*region {
	var out []*region
	root.walk(func(r *region) {
		if r.kind == regionTry {
			out = append(out, r)
		}
	})
	return out
}

// TestRegionTreeOpaqueFallback covers the known hard shapes. The switch chain
// is left opaque on purpose: no safe structured switch can be derived from the
// dispatch CFG alone without case metadata, so regionSwitch is not introduced
// and the explicit fallback stays in charge. Nested handler layouts and
// divergent return chains degrade the same way.
func TestRegionTreeOpaqueFallback(t *testing.T) {
	cases := []struct {
		fixture, method string
		kinds           []regionKind
	}{
		{"flow_fallback.abc", "#*#switchLoop", []regionKind{regionLoop, regionOpaque}},
		{"control_flow.abc", "#*#pick", []regionKind{regionOpaque}},
	}
	for _, tc := range cases {
		t.Run(tc.fixture+"/"+tc.method, func(t *testing.T) {
			_, root := regionMethodTree(t, tc.fixture, tc.method)
			if root == nil {
				t.Fatal("nil region tree")
			}
			for _, kind := range tc.kinds {
				if regionFirstOfKind(root, kind) == nil {
					t.Fatalf("missing region kind %d in %s", kind, tc.method)
				}
			}
			opaques := root.opaqueRegions()
			if len(opaques) == 0 {
				t.Fatalf("%s did not produce an opaque fallback", tc.method)
			}
			if !root.hasFallback() {
				t.Fatal("hasFallback disagrees with opaqueRegions")
			}
			for _, o := range opaques {
				if len(o.blocks) == 0 {
					t.Fatalf("opaque region [%d,%d) has no blocks", o.lo, o.hi)
				}
				last := -1
				for _, b := range o.blocks {
					if b <= last {
						t.Fatalf("opaque blocks not ascending in source order: %v", o.blocks)
					}
					last = b
				}
			}
		})
	}
}

// Handcrafted CFGs pin the two core shapes without depending on a compiled
// fixture, so a change to CFG detection is caught by the region tests too.
var (
	regionTestJnez = &isa.Insn{Mnemonic: "jnez", Jump: true, Cond: true, Size: 2}
	regionTestJmp  = &isa.Insn{Mnemonic: "jmp", Jump: true, Size: 2}
	regionTestRet  = &isa.Insn{Mnemonic: "returnundefined", Return: true, Size: 1}
	regionTestNop  = &isa.Insn{Mnemonic: "nop", Size: 1}
)

func regionTestBlock(i int, insn *isa.Insn, target int, succ ...int) *block {
	return &block{
		index: i,
		start: i,
		end:   i + 1,
		insts: []isa.Inst{{Offset: i, Insn: insn, Target: target}},
		succ:  succ,
	}
}

func regionTestCFG(blocks []*block) *cfg {
	n := len(blocks)
	c := &cfg{
		blocks:    blocks,
		byOffset:  make(map[int]int, n),
		reachable: make([]bool, n),
		loops:     map[int]*loop{},
		tryAt:     map[int]int{},
		handlerAt: map[int]int{},
	}
	for i, b := range blocks {
		b.index = i
		b.pred = nil
		c.byOffset[b.start] = i
		c.reachable[i] = true
	}
	for _, b := range blocks {
		for _, s := range b.succ {
			c.blocks[s].pred = append(c.blocks[s].pred, b.index)
		}
	}
	c.computeDominators()
	c.computePostDominators()
	c.computeLoops()
	return c
}

// TestRegionTreeHandcraftedIfElse checks a diamond: block 0 branches to block
// 2 (then) or falls through to block 1 (else), and both arms join at block 3.
func TestRegionTreeHandcraftedIfElse(t *testing.T) {
	c := regionTestCFG([]*block{
		regionTestBlock(0, regionTestJnez, 2, 2, 1),
		regionTestBlock(1, regionTestJmp, 3, 3),
		regionTestBlock(2, regionTestJmp, 3, 3),
		regionTestBlock(3, regionTestRet, 0),
	})
	root := buildRegionTree(c)
	if root == nil {
		t.Fatal("nil region tree")
	}
	ifRegion := regionFirstOfKind(root, regionIf)
	if ifRegion == nil {
		t.Fatalf("missing if region: %s", regionDebugString(root))
	}
	if ifRegion.cond != 0 {
		t.Fatalf("if cond block = %d, want 0", ifRegion.cond)
	}
	if ifRegion.join != 3 {
		t.Fatalf("if join = %d, want 3", ifRegion.join)
	}
	if ifRegion.head == nil || !ifRegion.head.covers(0) {
		t.Fatal("if condition block is not owned by the head leaf")
	}
	if ifRegion.then == nil || !ifRegion.then.covers(2) {
		t.Fatal("then arm does not own target block 2")
	}
	if ifRegion.els == nil || !ifRegion.els.covers(1) {
		t.Fatal("else arm does not own fallthrough block 1")
	}
	if ifRegion.then.covers(1) || ifRegion.els.covers(2) {
		t.Fatal("if arms overlap")
	}
	if len(root.opaqueRegions()) != 0 {
		t.Fatalf("structured if/else produced an opaque fallback: %s", regionDebugString(root))
	}
	assertRegionBlockOwnership(t, c, root)
}

// TestRegionTreeHandcraftedLoop checks a natural loop: block 0 is the header
// and guard, block 1 the body, block 2 the latch, block 3 the exit.
func TestRegionTreeHandcraftedLoop(t *testing.T) {
	c := regionTestCFG([]*block{
		regionTestBlock(0, regionTestJnez, 3, 3, 1),
		regionTestBlock(1, regionTestNop, 0, 2),
		regionTestBlock(2, regionTestJmp, 0, 0),
		regionTestBlock(3, regionTestRet, 0),
	})
	root := buildRegionTree(c)
	if root == nil {
		t.Fatal("nil region tree")
	}
	loopRegion := regionFirstOfKind(root, regionLoop)
	if loopRegion == nil {
		t.Fatalf("missing loop region: %s", regionDebugString(root))
	}
	if loopRegion.loop == nil || loopRegion.loop.header != 0 {
		t.Fatal("loop region is not keyed to header 0")
	}
	if loopRegion.lo != 0 || loopRegion.hi != 3 {
		t.Fatalf("loop range = [%d,%d), want [0,3)", loopRegion.lo, loopRegion.hi)
	}
	if loopRegion.body == nil {
		t.Fatal("loop region has no body")
	}
	guard := regionFirstOfKind(loopRegion.body, regionIf)
	if guard == nil {
		t.Fatalf("loop body does not keep its exit guard: %s", regionDebugString(loopRegion.body))
	}
	if guard.cond != 0 {
		t.Fatalf("loop guard cond block = %d, want 0", guard.cond)
	}
	if guard.then != nil {
		t.Fatal("exit arm should be empty when the target is the loop end")
	}
	if guard.els == nil {
		t.Fatal("loop body arm is missing")
	}
	if owned := regionOwnedBlocks(guard.els); owned[1] != 1 || owned[2] != 1 {
		t.Fatalf("loop body arm ownership = %v, want blocks 1 and 2 once", owned)
	}
	if len(root.opaqueRegions()) != 0 {
		t.Fatalf("structured loop produced an opaque fallback: %s", regionDebugString(root))
	}
	assertRegionBlockOwnership(t, c, root)
}

func assertRegionBlockOwnership(t *testing.T, c *cfg, root *region) {
	t.Helper()
	counts := regionOwnedBlocks(root)
	for i := range c.blocks {
		if c.reachable[i] && counts[i] != 1 {
			t.Fatalf("reachable block %d owned %d times", i, counts[i])
		}
	}
	for i, n := range counts {
		if n > 1 {
			t.Fatalf("block %d appears in %d leaves", i, n)
		}
	}
}

// regionDebugString renders a compact tree shape for test failures.
func regionDebugString(r *region) string {
	if r == nil {
		return "<nil>"
	}
	switch r.kind {
	case regionBlock:
		return "blk"
	case regionOpaque:
		return "opaque"
	case regionLoop:
		return "loop(" + regionDebugString(r.body) + ")"
	case regionTry:
		return "try"
	case regionIf:
		return "if"
	case regionSeq:
		s := "seq["
		for i, c := range r.children {
			if i > 0 {
				s += " "
			}
			s += regionDebugString(c)
		}
		return s + "]"
	}
	return "region"
}

// TestRegionTryFinallyMetadata checks that a compiler finalizer handler is
// represented as the finally child of its try region instead of a catch, and
// that the dispatcher blocks stay owned exactly once by that child.
func TestRegionTryFinallyMetadata(t *testing.T) {
	fixture, method := "finally_probe.abc", "#*#cleanupProbe"
	_, root := regionMethodTree(t, fixture, method)
	var tryReg *region
	var finalizer *tryCatch
	for _, tr := range regionTryNodes(root) {
		for i := range tr.try.catches {
			if tr.try.catches[i].finalizer {
				tryReg, finalizer = tr, &tr.try.catches[i]
			}
		}
	}
	if tryReg == nil || finalizer == nil {
		t.Fatalf("%s has no classified finalizer handler: %s", method, regionDebugString(root))
	}
	if tryReg.finally == nil {
		t.Fatalf("%s try region has no finally child: %s", method, regionDebugString(root))
	}
	if tryReg.finally.lo != finalizer.start || tryReg.finally.hi != finalizer.finalizerEnd {
		t.Fatalf("finally region = [%d,%d), want [%d,%d)",
			tryReg.finally.lo, tryReg.finally.hi, finalizer.start, finalizer.finalizerEnd)
	}
	for _, cr := range tryReg.catches {
		if cr.lo == finalizer.start {
			t.Fatalf("finalizer handler is still a catch child: %s", regionDebugString(root))
		}
	}
	counts := regionOwnedBlocks(tryReg.finally)
	for b := finalizer.start; b < finalizer.finalizerEnd; b++ {
		if counts[b] != 1 {
			t.Fatalf("finalizer block %d owned %d times by the finally subtree", b, counts[b])
		}
	}
}
