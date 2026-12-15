package decomp

import "testing"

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
