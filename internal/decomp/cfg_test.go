package decomp

import (
	"slices"
	"testing"
)

func TestComputeLoopsMergesBackedgesToSameHeader(t *testing.T) {
	// A switch inside a loop where the test chain and every case body jump
	// back to the same loop header. Each backedge alone yields a small natural
	// loop; computeLoops must merge them into the full loop body.
	succ := [][]int{
		{1},       // B0 entry
		{2, 5, 6}, // B1 header (B6 exits the loop)
		{3, 4},    // B2 switch test chain
		{1},       // B3 case backedge
		{1},       // B4 case backedge
		{1},       // B5 default backedge
		nil,       // B6 loop exit
	}
	c := &cfg{
		blocks:    make([]*block, len(succ)),
		reachable: make([]bool, len(succ)),
		dom:       make([]bitset, len(succ)),
		loops:     map[int]*loop{},
	}
	for i, s := range succ {
		b := &block{index: i}
		b.succ = s
		c.blocks[i] = b
		c.reachable[i] = true
		c.dom[i] = newBitset(len(succ))
	}
	c.dom[1].set(1)
	for i := range c.blocks {
		for _, s := range c.blocks[i].succ {
			c.blocks[s].pred = append(c.blocks[s].pred, i)
		}
	}
	c.dom[3].set(1)
	c.dom[4].set(1)
	c.dom[5].set(1)

	c.computeLoops()

	if len(c.loops) != 1 {
		t.Fatalf("expected one loop, got %d: %+v", len(c.loops), c.loops)
	}
	l := c.loops[1]
	if l == nil {
		t.Fatal("missing loop for header 1")
	}
	if l.end != 6 {
		t.Fatalf("loop end = %d, want 6", l.end)
	}
	if l.latch != 5 {
		t.Fatalf("loop latch = %d, want 5", l.latch)
	}
	for _, i := range []int{1, 2, 3, 4, 5} {
		if !l.body.has(i) {
			t.Fatalf("loop body missing block %d: %v", i, l.body)
		}
	}
	if l.body.has(6) {
		t.Fatalf("loop body unexpectedly contains exit block 6: %v", l.body)
	}
}

func TestExceptionEdgesSimpleTryCatch(t *testing.T) {
	f, m := openTryFixtureMethod(t, "func_main_0")
	c := buildCFG(f, m.Code.Bytes, m.Code.TryBlocks)
	if len(c.tries) != 1 || len(c.handlers) != 1 {
		t.Fatalf("tries=%d handlers=%d, want 1/1", len(c.tries), len(c.handlers))
	}
	reg, h := c.tries[0], c.handlers[0]
	if reg.blockStart != 1 || reg.blockEnd != 2 || h.start != 3 {
		t.Fatalf("blocks: try=[%d,%d) handler=%d, want [1,2) handler 3", reg.blockStart, reg.blockEnd, h.start)
	}

	want := []cfgEdge{{
		from:         1,
		to:           3,
		kind:         edgeException,
		tryIndex:     0,
		handlerIndex: 0,
		catchType:    "any",
	}}
	if !slices.Equal(c.exceptions, want) {
		t.Fatalf("exceptions = %+v, want %+v", c.exceptions, want)
	}
	if got := c.handlerEdges(0); !slices.Equal(got, want) {
		t.Fatalf("handlerEdges(0) = %+v, want %+v", got, want)
	}
	if got := c.exceptionSuccessors(1); !slices.Equal(got, []int{3}) {
		t.Fatalf("exceptionSuccessors(1) = %v, want [3]", got)
	}
	if got := c.exceptionSuccessors(0); len(got) != 0 {
		t.Fatalf("exceptionSuccessors(0) = %v, want none", got)
	}
	if got := c.exceptionRoots(); !slices.Equal(got, []int{3}) {
		t.Fatalf("exceptionRoots = %v, want [3]", got)
	}

	// Normal control flow is untouched: handler 3 is reachable only as an
	// exception root, with no normal successor or predecessor.
	wantSucc := [][]int{{1}, {2}, {4}, nil, nil}
	wantPred := [][]int{nil, {0}, {1}, nil, {2}}
	if len(c.blocks) != len(wantSucc) {
		t.Fatalf("blocks = %d, want %d", len(c.blocks), len(wantSucc))
	}
	for i, b := range c.blocks {
		if !slices.Equal(b.succ, wantSucc[i]) {
			t.Fatalf("block %d succ = %v, want %v", i, b.succ, wantSucc[i])
		}
		if !slices.Equal(b.pred, wantPred[i]) {
			t.Fatalf("block %d pred = %v, want %v", i, b.pred, wantPred[i])
		}
	}
	if !c.reachable[h.start] {
		t.Fatal("handler entry block is not reachable")
	}
	if len(c.blocks[h.start].succ) != 0 || len(c.blocks[h.start].pred) != 0 {
		t.Fatalf("handler block has normal flow: succ=%v pred=%v",
			c.blocks[h.start].succ, c.blocks[h.start].pred)
	}

	checkExceptionEdgeModel(t, c)
}

func TestExceptionEdgesNestedOverlapping(t *testing.T) {
	// try_nested.abc has nested and overlapping protected ranges. Each try
	// table contributes one edge per protected block and handler, so the
	// per-table counts are exactly the protected block counts.
	cases := []struct {
		name     string
		handlers int
		perTry   []int
		roots    []int
	}{
		{name: "#*#nested", handlers: 2, perTry: []int{1, 2}, roots: []int{2, 3}},
		{name: "#*#risky", handlers: 2, perTry: []int{3, 4}, roots: []int{4, 5}},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			f, m := openAbcMethod(t, "../../testdata/try_nested.abc", tc.name)
			c := buildCFG(f, m.Code.Bytes, m.Code.TryBlocks)
			if len(c.tries) != len(tc.perTry) {
				t.Fatalf("tries = %d, want %d", len(c.tries), len(tc.perTry))
			}
			if len(c.handlers) != tc.handlers {
				t.Fatalf("handlers = %d, want %d", len(c.handlers), tc.handlers)
			}
			total := 0
			for ti, want := range tc.perTry {
				total += want
				reg := c.tries[ti]
				if got := len(c.handlerEdges(ti)); got != want {
					t.Fatalf("handlerEdges(%d) = %d, want %d", ti, got, want)
				}
				if got := reg.blockEnd - reg.blockStart; got != want {
					t.Fatalf("try %d protected blocks = %d, want %d", ti, got, want)
				}
			}
			if len(c.exceptions) != total {
				t.Fatalf("exceptions = %d, want %d", len(c.exceptions), total)
			}
			if got := c.exceptionRoots(); !slices.Equal(got, tc.roots) {
				t.Fatalf("exceptionRoots = %v, want %v", got, tc.roots)
			}
			checkExceptionEdgeModel(t, c)

			// Rebuilding the same method must produce byte-for-byte equal edge
			// ordering, root ordering, and per-block successor lists.
			c2 := buildCFG(f, m.Code.Bytes, m.Code.TryBlocks)
			if !slices.Equal(c.exceptions, c2.exceptions) {
				t.Fatalf("exception edges are not deterministic:\n%+v\n%+v", c.exceptions, c2.exceptions)
			}
			if !slices.Equal(c.exceptionRoots(), c2.exceptionRoots()) {
				t.Fatalf("exception roots are not deterministic: %v vs %v",
					c.exceptionRoots(), c2.exceptionRoots())
			}
			for ti := range c.tries {
				if !slices.Equal(c.handlerEdges(ti), c2.handlerEdges(ti)) {
					t.Fatalf("handlerEdges(%d) is not deterministic", ti)
				}
			}
			for b := range c.blocks {
				if !slices.Equal(c.exceptionSuccessors(b), c2.exceptionSuccessors(b)) {
					t.Fatalf("exceptionSuccessors(%d) is not deterministic", b)
				}
			}
		})
	}
}

// checkExceptionEdgeModel validates the additive exception model for a
// fixture: edges are unique and consistent with handlers and try ranges,
// per-try and per-block indexes agree, roots are sorted and unique, and no
// exception edge leaked into normal successors or predecessors.
func checkExceptionEdgeModel(t *testing.T, c *cfg) {
	t.Helper()
	seen := make(map[cfgEdge]bool, len(c.exceptions))
	perTry := make(map[int]int, len(c.tries))
	for _, e := range c.exceptions {
		if seen[e] {
			t.Fatalf("duplicate exception edge %+v", e)
		}
		seen[e] = true
		if e.kind != edgeException {
			t.Fatalf("edge %+v kind = %d, want edgeException", e, e.kind)
		}
		if e.from < 0 || e.from >= len(c.blocks) || e.to < 0 || e.to >= len(c.blocks) {
			t.Fatalf("edge %+v has an invalid block", e)
		}
		if e.tryIndex < 0 || e.tryIndex >= len(c.tries) {
			t.Fatalf("edge %+v has an invalid try index", e)
		}
		reg := c.tries[e.tryIndex]
		if e.from < reg.blockStart || e.from >= reg.blockEnd {
			t.Fatalf("edge %+v is outside protected range [%d,%d)", e, reg.blockStart, reg.blockEnd)
		}
		if e.handlerIndex < 0 || e.handlerIndex >= len(c.handlers) {
			t.Fatalf("edge %+v has an invalid handler index", e)
		}
		h := c.handlers[e.handlerIndex]
		if e.to != h.start || e.catchType != h.typeName {
			t.Fatalf("edge %+v disagrees with handler %+v", e, h)
		}
		if slices.Contains(c.blocks[e.from].succ, e.to) {
			t.Fatalf("exception edge %d->%d also appears in normal successors", e.from, e.to)
		}
		if slices.Contains(c.blocks[e.to].pred, e.from) {
			t.Fatalf("exception edge %d->%d also appears in normal predecessors", e.from, e.to)
		}
		if !slices.Contains(c.handlerEdges(e.tryIndex), e) {
			t.Fatalf("edge %+v missing from handlerEdges(%d)", e, e.tryIndex)
		}
		perTry[e.tryIndex]++
	}
	for ti := range c.tries {
		if got := len(c.handlerEdges(ti)); got != perTry[ti] {
			t.Fatalf("handlerEdges(%d) = %d edges, want %d", ti, got, perTry[ti])
		}
	}

	var wantRoots []int
	for _, h := range c.handlers {
		if h.start >= 0 && h.start < len(c.blocks) {
			wantRoots = append(wantRoots, h.start)
		}
	}
	slices.Sort(wantRoots)
	wantRoots = slices.Compact(wantRoots)
	if got := c.exceptionRoots(); !slices.Equal(got, wantRoots) {
		t.Fatalf("exceptionRoots = %v, want %v", got, wantRoots)
	}
	if !slices.IsSorted(c.exceptionRoots()) {
		t.Fatalf("exceptionRoots is not sorted: %v", c.exceptionRoots())
	}

	for b := range c.blocks {
		var want []int
		for _, e := range c.exceptions {
			if e.from == b {
				want = append(want, e.to)
			}
		}
		slices.Sort(want)
		want = slices.Compact(want)
		got := c.exceptionSuccessors(b)
		if !slices.Equal(got, want) {
			t.Fatalf("exceptionSuccessors(%d) = %v, want %v", b, got, want)
		}
		if !slices.IsSorted(got) || len(slices.Compact(slices.Clone(got))) != len(got) {
			t.Fatalf("exceptionSuccessors(%d) is not sorted/unique: %v", b, got)
		}
	}
}
