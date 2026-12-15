package decomp

// regionKind identifies the structured shape represented by a region node.
// The region tree is an explicit, CFG-derived view of a method: sequence,
// basic block, conditional, loop, try/catch, or an opaque fallback subtree.
type regionKind uint8

const (
	regionSeq regionKind = iota
	regionBlock
	regionIf
	regionLoop
	regionTry
	regionOpaque
)

// region is one node in the structured view of the CFG. Leaves cover a
// half-open block range; structured nodes keep their child regions so callers
// can validate coverage or emit a fallback without guessing from block order.
type region struct {
	kind regionKind
	lo   int
	hi   int

	// blocks is set for opaque regions and lists every block owned by the
	// fallback subtree in source order.
	blocks []int

	// children is used by sequence regions.
	children []*region

	// If region fields. cond is the block ending in the conditional jump;
	// then/els may be nil for an empty arm.
	cond int
	then *region
	els  *region
	join int

	// Loop region fields.
	loop *loop

	// Try region fields.
	try     *tryRegion
	catches []*region
	finally *region
}

// buildRegionTree constructs the CFG-derived region tree. A builder must
// assign every reachable block to exactly one leaf; ranges it cannot prove
// structured become regionOpaque and are emitted by the explicit fallback.
func buildRegionTree(c *cfg) *region {
	if c == nil || len(c.blocks) == 0 {
		return &region{kind: regionSeq}
	}
	return buildRegionRange(c, 0, len(c.blocks), map[int]bool{})
}

// buildRegionRange is the recursive region parser. The initial implementation
// is conservative: it is filled in by the region builder so the emitter and
// fallback have a shared, tested representation.
func buildRegionRange(c *cfg, lo, hi int, active map[int]bool) *region {
	blocks := make([]int, 0, hi-lo)
	for i := lo; i < hi; i++ {
		if i >= 0 && i < len(c.blocks) && c.reachable[i] {
			blocks = append(blocks, i)
		}
	}
	return &region{kind: regionOpaque, lo: lo, hi: hi, blocks: blocks}
}

// walk visits r and all descendant regions in source order.
func (r *region) walk(fn func(*region)) {
	if r == nil {
		return
	}
	fn(r)
	for _, c := range r.children {
		c.walk(fn)
	}
	if r.then != nil {
		r.then.walk(fn)
	}
	if r.els != nil {
		r.els.walk(fn)
	}
	for _, c := range r.catches {
		c.walk(fn)
	}
	if r.finally != nil {
		r.finally.walk(fn)
	}
}

// covers reports whether the tree owns block i in a non-overlapping leaf.
func (r *region) covers(i int) bool {
	if r == nil {
		return false
	}
	if i < r.lo || i >= r.hi {
		return false
	}
	if r.kind == regionOpaque {
		return true
	}
	return false
}

// opaqueRegions returns every opaque subtree in source order. The emitter uses
// this as the explicit fallback set; a nil result means the whole method was
// structured.
func (r *region) opaqueRegions() []*region {
	var out []*region
	r.walk(func(x *region) {
		if x.kind == regionOpaque {
			out = append(out, x)
		}
	})
	return out
}

// hasFallback reports whether any part of the method requires explicit labels
// or gotos.
func (r *region) hasFallback() bool { return len(r.opaqueRegions()) > 0 }
