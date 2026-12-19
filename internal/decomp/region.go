package decomp

import "slices"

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

	// head is the leaf covering the construct's own block: the condition block
	// of an if region. Loop and try entry blocks are part of their body.
	head *region

	// body is the protected body of a try region or the body of a loop.
	body *region

	// If region fields. cond is the block ending in the conditional jump;
	// then/els may be nil for an empty arm.
	cond int
	then *region
	els  *region
	join int

	// Loop region fields.
	loop *loop

	// Try region fields.
	try      *tryRegion
	tryIndex int
	catches  []*region
	finally  *region
}

// buildRegionTree constructs the CFG-derived region tree. A builder must
// assign every reachable block to exactly one leaf; ranges it cannot prove
// structured become regionOpaque and are emitted by the explicit fallback.
func buildRegionTree(c *cfg) *region {
	if c == nil || len(c.blocks) == 0 {
		return &region{kind: regionSeq}
	}
	c.recoverExceptionLoops()
	return enforceRegionCoverage(c, buildRegionRange(c, 0, len(c.blocks), map[int]bool{}))
}

// buildRegionRange parses [lo,hi) into a structured region. active seeds the
// recursion guards so a caller resuming a construct (for example a loop body
// that starts at its own header) does not recreate the same node.
func buildRegionRange(c *cfg, lo, hi int, active map[int]bool) *region {
	if c == nil {
		return &region{kind: regionSeq, lo: lo, hi: hi}
	}
	if lo < 0 {
		lo = 0
	}
	if hi > len(c.blocks) {
		hi = len(c.blocks)
	}
	if lo >= hi {
		return &region{kind: regionSeq, lo: lo, hi: hi}
	}
	b := newRegionBuilder(c)
	for i := range active {
		b.activeTry[i] = true
		b.activeLoop[i] = true
	}
	return b.parse(lo, hi)
}

// regionBuilder carries the recursion guards and block ownership for one parse.
// Ownership is global to the parse so a catch handler claimed by its try node
// is not emitted a second time when the enclosing sequence reaches it.
type regionBuilder struct {
	c          *cfg
	activeTry  map[int]bool
	activeLoop map[int]bool
	claimed    []bool
}

func newRegionBuilder(c *cfg) *regionBuilder {
	return &regionBuilder{
		c:          c,
		activeTry:  map[int]bool{},
		activeLoop: map[int]bool{},
		claimed:    make([]bool, len(c.blocks)),
	}
}

func (b *regionBuilder) claim(i int) { b.claimed[i] = true }

// parse returns the region covering [lo,hi). Every reachable, still unclaimed
// block in the range ends up owned exactly once: either by a structured child
// or by an opaque fallback child.
func (b *regionBuilder) parse(lo, hi int) *region {
	children := make([]*region, 0, 4)
	for i := lo; i < hi; {
		// Unreachable blocks own no statements, and blocks claimed by a
		// handler emitted with an earlier try are already covered.
		if !b.c.reachable[i] || b.claimed[i] {
			i++
			continue
		}
		r := b.parseOne(i, hi)
		if r == nil {
			r = b.opaque(i, hi)
		}
		children = append(children, r)
		i = r.hi
	}
	switch len(children) {
	case 0:
		return &region{kind: regionSeq, lo: lo, hi: hi}
	case 1:
		return children[0]
	}
	return &region{kind: regionSeq, lo: lo, hi: hi, children: children}
}

// parseOne recognises the structured construct starting at block i and
// returns nil when the shape is not provably structured. A nil result makes
// the caller emit an opaque fallback for the rest of the range, so a construct
// that leaves its range or contradicts its metadata never produces overlapping
// children.
func (b *regionBuilder) parseOne(i, hi int) *region {
	if ti, ok := b.c.tryAt[i]; ok && !b.activeTry[i] {
		return b.parseTry(i, ti, hi)
	}
	if l := b.c.loops[i]; l != nil && l.header == i && !b.activeLoop[i] && l.end > i && l.end <= hi {
		return b.parseLoop(l)
	}
	blk := b.c.blocks[i]
	if len(blk.insts) > 0 {
		last := blk.insts[len(blk.insts)-1]
		if last.Insn != nil && last.Insn.Jump && last.Insn.Cond {
			return b.parseIf(i, hi)
		}
	}
	b.claim(i)
	return &region{kind: regionBlock, lo: i, hi: i + 1}
}

// parseLoop builds a loop node whose body covers [header,loop.end). The body
// is parsed as one child region, so nested constructs inside the loop keep
// their own nodes instead of being flattened into the same block list.
func (b *regionBuilder) parseLoop(l *loop) *region {
	b.activeLoop[l.header] = true
	body := b.parse(l.header, l.end)
	delete(b.activeLoop, l.header)
	return &region{kind: regionLoop, lo: l.header, hi: l.end, loop: l, body: body}
}

// blockEndsConditional reports whether reachable block i ends in a
// conditional jump. It lets the region if emitter leave short-circuit chains
// and switch dispatch heads to their recovery passes.
func (c *cfg) blockEndsConditional(i int) bool {
	if c == nil || i < 0 || i >= len(c.blocks) || !c.reachable[i] {
		return false
	}
	b := c.blocks[i]
	if len(b.insts) == 0 {
		return false
	}
	last := b.insts[len(b.insts)-1]
	return last.Insn != nil && last.Insn.Jump && last.Insn.Cond
}

// blockEndsTerminal reports whether reachable block i ends in a return,
// throw, or rethrow, so a guard that falls through to it needs no join.
func (c *cfg) blockEndsTerminal(i int) bool {
	if c == nil || i < 0 || i >= len(c.blocks) || !c.reachable[i] {
		return false
	}
	b := c.blocks[i]
	if len(b.insts) == 0 {
		return false
	}
	return isTerminator(b.insts[len(b.insts)-1])
}

// regionOwnerKind identifies the try construct that contains a block range.
type regionOwnerKind uint8

const (
	regionOwnerNone regionOwnerKind = iota
	regionOwnerTry
	regionOwnerHandler
)

// regionOwner is the single try protected range or catch handler that contains
// a block range. index is the slot in cfg.tries or cfg.handlers; lo and hi are
// the owner's half-open bounds, so a caller can require a conditional node to
// end at or before the owner end.
type regionOwner struct {
	kind  regionOwnerKind
	index int
	lo    int
	hi    int
}

// regionRangeOwner returns the innermost try protected range or catch handler
// that contains all of [lo,hi). Nested constructs resolve to the tightest
// owner; equal-span owners with different identities are ambiguous and resolve
// to regionOwnerNone. A range that only partially overlaps any protected range
// or handler crosses a try boundary and also resolves to regionOwnerNone, so a
// node can never span a handler plus its normal continuation. Recorded handler
// spans are used deliberately: a handler tail that try.go extends through
// private continuation blocks is not marked as protected here, so a node
// crossing the recorded end still declines.
func (c *cfg) regionRangeOwner(lo, hi int) regionOwner {
	if c == nil || lo < 0 || hi < lo {
		return regionOwner{}
	}
	best := regionOwner{}
	bestSpan := 0
	ambiguous := false
	crossing := false
	consider := func(o regionOwner) {
		if o.hi <= o.lo || o.hi <= lo || o.lo >= hi {
			return
		}
		if lo < o.lo || hi > o.hi {
			crossing = true
			return
		}
		span := o.hi - o.lo
		switch {
		case bestSpan == 0 && !ambiguous:
			best, bestSpan = o, span
		case span < bestSpan:
			best, bestSpan, ambiguous = o, span, false
		case span == bestSpan && (o.kind != best.kind || o.index != best.index):
			ambiguous = true
		}
	}
	for ti := range c.tries {
		tr := &c.tries[ti]
		consider(regionOwner{kind: regionOwnerTry, index: ti, lo: tr.blockStart, hi: tr.blockEnd})
	}
	for hi2 := range c.handlers {
		h := c.handlers[hi2]
		consider(regionOwner{kind: regionOwnerHandler, index: hi2, lo: h.start, hi: h.end})
	}
	if ambiguous || crossing {
		return regionOwner{}
	}
	return best
}

// inProtectedRange reports whether block i belongs to a try-protected range or
// a handler body. Those blocks are emitted through the try/catch machinery, so
// the region rebuild must not structure conditionals that cross them.
func (c *cfg) inProtectedRange(i int) bool {
	if c == nil {
		return false
	}
	for ti := range c.tries {
		tr := &c.tries[ti]
		if tr.blockStart >= 0 && i >= tr.blockStart && i < tr.blockEnd {
			return true
		}
	}
	for _, h := range c.handlers {
		if h.start >= 0 && i >= h.start && i < h.end {
			return true
		}
	}
	return false
}

// parseIf builds a conditional node. The target successor is `then` and the
// fallthrough successor is `els`; whichever edge lands on the join has no arm.
// The join is the immediate postdominator, and it may equal hi: a loop exit is
// a legal join for the guard that ends the loop range. An early-exit guard
// whose unusable join is explained by a terminal fallthrough block is also
// structured: the terminal block is the only arm and the target is the
// continuation. Anything else (a successor outside the range, a backward
// conditional edge, an unusable join) is not provably structured and falls
// back to an opaque region.
func (b *regionBuilder) parseIf(i, hi int) *region {
	blk := b.c.blocks[i]
	last := blk.insts[len(blk.insts)-1]
	if last.Insn == nil || !last.Insn.Jump || !last.Insn.Cond {
		return nil
	}
	t := b.c.blockAtOffset(last.Target)
	f := i + 1
	if t <= i || t == f || t > hi {
		return nil
	}
	join := b.c.ipdom[i]
	if join <= i || join > hi {
		return b.parseEarlyExit(i, f, t, hi)
	}
	if t > join {
		return b.parseEarlyExit(i, f, t, hi)
	}
	var thenR, elsR *region
	switch {
	case t == join && f == join:
		// Both edges merge immediately: there is no conditional structure to
		// represent, so the caller keeps the range opaque.
		return nil
	case t == join:
		elsR = b.parse(f, join)
	default:
		// A forward two-way branch: the fallthrough arm runs until the target
		// block, and the target arm runs until the join. The split keeps the
		// two child ranges disjoint even when one arm falls into the other's
		// entry block.
		elsR = b.parse(f, t)
		thenR = b.parse(t, join)
	}
	b.claim(i)
	head := &region{kind: regionBlock, lo: i, hi: i + 1}
	return &region{kind: regionIf, lo: i, hi: join, head: head, cond: i, then: thenR, els: elsR, join: join}
}

// parseEarlyExit builds the guard shape in which the fallthrough successor is
// a terminal block and the taken target is its immediate successor. The guard
// owns only the condition and the terminal block; the target stays with the
// enclosing range, which is why the node ends at t and treats t as its join.
func (b *regionBuilder) parseEarlyExit(i, f, t, hi int) *region {
	if t != f+1 || f >= hi || !b.c.blockEndsTerminal(f) {
		return nil
	}
	// A guard entirely inside one protected range or catch handler can be
	// structured by the region emitter. A guard that touches protected code
	// but is not contained in a single owner would cross the try boundary and
	// must stay with the try/catch recovery.
	if b.c.inProtectedRange(i) || b.c.inProtectedRange(f) {
		if b.c.regionRangeOwner(i, t).kind == regionOwnerNone {
			return nil
		}
	}
	elsR := b.parse(f, t)
	b.claim(i)
	head := &region{kind: regionBlock, lo: i, hi: i + 1}
	return &region{kind: regionIf, lo: i, hi: t, head: head, cond: i, els: elsR, join: t}
}

// parseTry builds a try node from the exception table. The protected body is
// the child covering the effective body range, which extends past blockEnd
// only when tryBodyEnd proves the out-of-line loop latch is part of it; every
// non-finalizer handler becomes a catch child and a compiler finalizer handler
// becomes the finally child. Handlers must lie after the protected range,
// inside the current range, and must not overlap one another; otherwise the
// shape is opaque.
//
// A finalizer owns [start,finalizerEnd), which reaches through the dispatcher
// continuation blocks, so the overlap and ownership checks use that span. The
// handler is left out of catches entirely: a finalizer handler is never both a
// catch and a finally, so no block is claimed twice.
func (b *regionBuilder) parseTry(i, ti, hi int) *region {
	if ti < 0 || ti >= len(b.c.tries) {
		return nil
	}
	tr := &b.c.tries[ti]
	if tr.blockStart != i || tr.blockEnd <= i || tr.blockEnd > hi || len(tr.catches) == 0 {
		return nil
	}
	bodyEnd := b.c.tryBodyEnd(tr, hi)
	if bodyEnd <= i || bodyEnd > hi {
		return nil
	}
	handlers := make([]tryCatch, len(tr.catches))
	copy(handlers, tr.catches)
	sortTryCatches(handlers)
	finalizer := -1
	prevEnd := 0
	for k, h := range handlers {
		end := h.end
		if h.finalizer && h.finalizerEnd > end {
			end = h.finalizerEnd
		}
		if h.start < bodyEnd || h.start >= hi || h.end <= h.start || end <= h.start || end > hi {
			return nil
		}
		if k > 0 && prevEnd > h.start {
			return nil
		}
		for blk := h.start; blk < end; blk++ {
			if blk >= 0 && blk < len(b.claimed) && b.claimed[blk] {
				return nil
			}
		}
		if h.finalizer {
			// A source-level try has one finally clause; a second finalizer
			// handler cannot be represented and makes the shape opaque.
			if finalizer >= 0 {
				return nil
			}
			finalizer = k
		}
		prevEnd = end
	}
	b.activeTry[i] = true
	body := b.parse(tr.blockStart, bodyEnd)
	delete(b.activeTry, i)
	catches := make([]*region, 0, len(handlers))
	for _, h := range handlers {
		if h.finalizer {
			continue
		}
		catches = append(catches, b.parse(h.start, h.end))
	}
	var finally *region
	if finalizer >= 0 {
		h := handlers[finalizer]
		end := max(h.finalizerEnd, h.end)
		finally = b.parse(h.start, end)
	}
	return &region{kind: regionTry, lo: tr.blockStart, hi: bodyEnd, try: tr, tryIndex: ti, body: body, catches: catches, finally: finally}
}

// sortTryCatches orders handlers by source position. Stacked catch clauses
// normally already arrive in order; sorting keeps the overlap check and the
// emitted catch order deterministic when a writer stores them out of order.
func sortTryCatches(handlers []tryCatch) {
	slices.SortFunc(handlers, func(a, b tryCatch) int { return a.start - b.start })
}

// opaque builds the explicit fallback for the still-unclaimed part of
// [lo,hi). Its block list is in source order and excludes blocks already owned
// by a sibling, so the builder never assigns a block to two leaves.
func (b *regionBuilder) opaque(lo, hi int) *region {
	blocks := make([]int, 0, hi-lo)
	for i := lo; i < hi; i++ {
		if !b.c.reachable[i] || b.claimed[i] {
			continue
		}
		blocks = append(blocks, i)
		b.claim(i)
	}
	return &region{kind: regionOpaque, lo: lo, hi: hi, blocks: blocks}
}

// enforceRegionCoverage verifies the ownership invariant independently of the
// builder: every reachable block is a leaf exactly once and no unreachable
// block is a leaf. A violation means the structured parse cannot be trusted,
// so the whole method degrades to one opaque region that still covers every
// reachable block.
func enforceRegionCoverage(c *cfg, root *region) *region {
	n := len(c.blocks)
	counts := make([]int, n)
	root.walk(func(r *region) {
		switch r.kind {
		case regionBlock:
			counts[r.lo]++
		case regionOpaque:
			for _, i := range r.blocks {
				counts[i]++
			}
		}
	})
	for i := range n {
		if c.reachable[i] != (counts[i] == 1) {
			blocks := make([]int, 0, n)
			for j := range n {
				if c.reachable[j] {
					blocks = append(blocks, j)
				}
			}
			return &region{kind: regionOpaque, lo: 0, hi: n, blocks: blocks}
		}
	}
	return root
}

// regionAt returns the structured region that starts at block i, or nil when
// the block is owned by a region that starts earlier.
func (d *dctx) regionAt(i int) *region {
	if d == nil || d.regionByStart == nil {
		return nil
	}
	return d.regionByStart[i]
}

// indexRegionStarts maps each structured region's first block to its node.
// Block and opaque leaves are deliberately not indexed: only constructs with a
// dedicated emitter (if, loop, switch) are dispatched by start block.
func indexRegionStarts(root *region) map[int]*region {
	out := map[int]*region{}
	root.walk(func(r *region) {
		switch r.kind {
		case regionIf:
			// A loop header is also the condition block of the loop's guard
			// if-region. The loop must own that start so emitRegionLoopAt is
			// reached; only index an if when no loop already claims the block.
			if _, ok := out[r.cond]; !ok {
				out[r.cond] = r
			}
		case regionLoop:
			if r.loop != nil {
				out[r.loop.header] = r
			}
		}
	})
	// A try region starts at the protected body's first block, which may also
	// be parsed as a nested if/loop. The try wrapper owns that start so the
	// exception table is emitted before the body.
	root.walk(func(r *region) {
		if r.kind == regionTry {
			out[r.lo] = r
		}
	})
	return out
}

func (d *dctx) emitRegionTryAt(i, hi int, lp *loop) (int, bool) {
	r := d.regionAt(i)
	if r == nil || r.kind != regionTry || r.try == nil || r.tryIndex < 0 || r.tryIndex >= len(d.cfg.tries) || r.lo != i || r.hi > hi {
		return 0, false
	}
	return d.emitRegionTry(r, i, hi, lp)
}

func (d *dctx) emitRegionIfAt(i, hi int, lp *loop) (int, bool) {
	r := d.regionAt(i)
	if r == nil || r.kind != regionIf || r.join > hi {
		return 0, false
	}
	return d.emitRegionIf(r, i, hi, lp)
}

func (d *dctx) emitRegionLoopAt(i, hi int, lp *loop) (int, bool) {
	r := d.regionAt(i)
	if r == nil || r.kind != regionLoop || r.loop == nil || r.loop.header != i || r.loop.end > hi {
		return 0, false
	}
	return d.emitRegionLoop(r, i, hi, lp)
}

func (d *dctx) emitRegionSwitchAt(i, hi int, lp *loop) (int, bool) {
	r := d.regionAt(i)
	if r == nil {
		return 0, false
	}
	return d.emitRegionSwitch(r, i, hi, lp)
}

// walk visits r and all descendant regions in source order.
func (r *region) walk(fn func(*region)) {
	if r == nil {
		return
	}
	fn(r)
	r.head.walk(fn)
	r.body.walk(fn)
	for _, c := range r.children {
		c.walk(fn)
	}
	r.then.walk(fn)
	r.els.walk(fn)
	for _, c := range r.catches {
		c.walk(fn)
	}
	r.finally.walk(fn)
}

// covers reports whether the tree owns block i in a non-overlapping leaf.
func (r *region) covers(i int) bool {
	if r == nil {
		return false
	}
	switch r.kind {
	case regionBlock:
		return r.lo == i
	case regionOpaque:
		if slices.Contains(r.blocks, i) {
			return true
		}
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
