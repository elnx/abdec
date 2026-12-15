package decomp

import "testing"

// TestRegionStartPrefersLoopOverGuardIf pins the dispatch precedence for a
// canonical guard loop: its header is also the condition block of the loop
// guard if-region, but the loop must own the start so the region loop emitter
// is reached.
func TestRegionStartPrefersLoopOverGuardIf(t *testing.T) {
	c, root := regionMethodTree(t, "control_flow.abc", "#*#sum")
	index := indexRegionStarts(root)
	var header = -1
	for i, l := range c.loops {
		if l != nil && l.header == i {
			header = i
			break
		}
	}
	if header < 0 {
		t.Fatal("fixture has no loop")
	}
	r := index[header]
	if r == nil || r.kind != regionLoop {
		t.Fatalf("loop header %d dispatched to %v, want regionLoop", header, r)
	}
}
