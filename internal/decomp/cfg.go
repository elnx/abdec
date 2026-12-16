package decomp

import (
	"math/bits"
	"sort"
	"strings"

	"github.com/elnx/abdec/internal/abc"
	"github.com/elnx/abdec/internal/isa"
)

type block struct {
	index int
	start int
	end   int
	insts []isa.Inst
	succ  []int
	pred  []int
}

type bitset []uint64

func newBitset(n int) bitset { return make(bitset, (n+63)/64) }
func (s bitset) set(i int)   { s[i/64] |= 1 << (uint(i) % 64) }
func (s bitset) has(i int) bool {
	return s[i/64]&(1<<(uint(i)%64)) != 0
}
func (s bitset) clone() bitset {
	c := make(bitset, len(s))
	copy(c, s)
	return c
}
func (s bitset) and(other bitset) {
	for i := range s {
		s[i] &= other[i]
	}
}
func (s bitset) or(other bitset) {
	for i := range s {
		s[i] |= other[i]
	}
}
func (s bitset) count() int {
	n := 0
	for _, w := range s {
		n += bits.OnesCount64(w)
	}
	return n
}

type loop struct {
	header int
	latch  int
	end    int
	body   bitset
}

// handlerSpan records one handler's estimated end offset. It is computed
// while leaders are collected and consumed after blocks are built.
type handlerSpan struct {
	try, catch int
	end        int
}

// tryCatch is one exception-table handler in block terms.
type tryCatch struct {
	tryIndex int // owning try table
	typeID   uint32
	typeName string
	start    int // handler entry block
	end      int // first block after the handler code

	// finalizer marks a compiler-generated finally dispatcher. The classifier
	// derives it from the CFG alone, so the region builder can treat the
	// handler as a finally clause before anything is emitted. finalizerEnd is
	// the exclusive end of the dispatcher span, which also covers the
	// continuation blocks that the handler falls through to.
	finalizer    bool
	finalizerEnd int
}

// edgeKind distinguishes the additive exception edges from normal control
// flow. Normal successors stay in block.succ; the edge model never rewrites
// them.
type edgeKind uint8

const (
	edgeNormal edgeKind = iota
	edgeException
	edgeBack
)

// cfgEdge is one edge in the explicit exception-table model. One edge is
// recorded for each protected block and handler, carrying the owning try
// table, the handler's index in cfg.handlers, and the catch type name.
type cfgEdge struct {
	from         int
	to           int
	kind         edgeKind
	tryIndex     int
	handlerIndex int
	catchType    string
}

// tryRegion is one protected range and its handlers. Handler entry blocks are
// reachable roots, but they are not normal fallthrough successors.
type tryRegion struct {
	blockStart int
	blockEnd   int // first block after the protected range
	catches    []tryCatch
}

type cfg struct {
	blocks     []*block
	byOffset   map[int]int
	reachable  []bool
	dom        []bitset
	pdom       []bitset
	ipdom      []int
	loops      map[int]*loop // header -> innermost loop
	tries      []tryRegion
	tryAt      map[int]int // protected-start block -> tries index
	handlers   []tryCatch  // all handlers in source order
	handlerAt  map[int]int // handler-start block -> handlers index
	terminated int

	// finalizersKnown reports that every handler carries its finalizer flag,
	// so emission does not need to probe non-finalizer handlers again.
	finalizersKnown bool

	// exceptions is the additive exception-edge model. excSucc indexes it by
	// source block, excByTry by owning try table, and excRoots lists the
	// handler entry blocks used as discovery roots. All three are sorted and
	// deduplicated for deterministic consumers; none of them touch block.succ
	// or block.pred.
	exceptions []cfgEdge
	excSucc    [][]int
	excByTry   [][]cfgEdge
	excRoots   []int
}

func buildCFG(f *abc.File, code []byte, table []abc.TryBlock) *cfg {
	return buildCFGWithInsts(f, code, table, isa.Decode(code))
}

func buildCFGWithInsts(f *abc.File, code []byte, table []abc.TryBlock, insts []isa.Inst) *cfg {
	if len(insts) == 0 {
		return &cfg{byOffset: map[int]int{}}
	}
	leaders := map[int]bool{0: true}
	addLeader := func(off int) {
		if off >= 0 && off < len(code) {
			leaders[off] = true
		}
	}
	for _, in := range insts {
		if in.Insn != nil && in.Insn.Jump {
			addLeader(in.Target)
			addLeader(in.Offset + int(in.Insn.Size))
		}
		if isTerminator(in) {
			addLeader(in.Offset + int(in.Insn.Size))
		}
	}
	// Exception-table boundaries are leaders even though no branch targets
	// them. This splits protected code, handler code, and normal continuation
	// into distinct blocks.
	var spans []handlerSpan
	for ti := range table {
		tb := &table[ti]
		addLeader(int(tb.StartPC))
		addLeader(int(tb.StartPC + tb.Length))
		for ci := range tb.Catches {
			cb := &tb.Catches[ci]
			addLeader(int(cb.HandlerPC))
			end := catchEnd(insts, cb, tb)
			addLeader(end)
			spans = append(spans, handlerSpan{try: ti, catch: ci, end: end})
		}
	}
	offs := make([]int, 0, len(leaders))
	for off := range leaders {
		offs = append(offs, off)
	}
	sort.Ints(offs)
	c := &cfg{byOffset: map[int]int{}}
	for i, off := range offs {
		startIdx := findInstIndex(insts, off)
		if startIdx < 0 {
			continue
		}
		end := len(code)
		endIdx := len(insts)
		if i+1 < len(offs) {
			end = offs[i+1]
			if j := findInstIndex(insts, end); j >= 0 {
				endIdx = j
			}
		}
		if startIdx >= endIdx {
			continue
		}
		body := insts[startIdx:endIdx]
		blk := &block{index: len(c.blocks), start: off, end: end, insts: body}
		c.blocks = append(c.blocks, blk)
		c.byOffset[off] = blk.index
	}
	n := len(c.blocks)
	for _, b := range c.blocks {
		last := b.insts[len(b.insts)-1]
		next := b.index + 1
		if last.Insn != nil && last.Insn.Jump {
			if t, ok := c.byOffset[last.Target]; ok && t != b.index {
				b.succ = append(b.succ, t)
			}
			if last.Insn.Cond && next < n {
				b.succ = append(b.succ, next)
			}
			continue
		}
		if isTerminator(last) {
			continue
		}
		if next < n {
			b.succ = append(b.succ, next)
		}
	}
	for _, b := range c.blocks {
		for _, s := range b.succ {
			c.blocks[s].pred = append(c.blocks[s].pred, b.index)
		}
	}
	c.buildTryRegions(f, table, spans)
	c.buildExceptionEdges()
	c.reachable = make([]bool, n)
	var dfs func(int)
	dfs = func(i int) {
		if i < 0 || i >= n || c.reachable[i] {
			return
		}
		c.reachable[i] = true
		for _, s := range c.blocks[i].succ {
			dfs(s)
		}
	}
	if n > 0 {
		dfs(0)
	}
	// Handler entry blocks are roots: control reaches them through the
	// exception table, not through a normal successor edge.
	for _, root := range c.exceptionRoots() {
		dfs(root)
	}
	// Finalizer classification needs the complete reachability relation, so it
	// runs after the handler roots join the discovery walk.
	c.classifyFinalizers()
	c.computeDominators()
	c.computePostDominators()
	c.computeLoops()
	return c
}

// catchEnd estimates where a handler's code ends. ArkTS writers store the
// handler size when known; otherwise the handler runs to its terminating
// throw/return, or to the next handler.
func catchEnd(insts []isa.Inst, cb *abc.CatchBlock, tb *abc.TryBlock) int {
	start := int(cb.HandlerPC)
	if cb.CodeSize > 0 {
		return start + int(cb.CodeSize)
	}
	if idx := findInstIndex(insts, start); idx >= 0 {
		for j := idx; j < len(insts); j++ {
			in := insts[j]
			if isTerminator(in) && in.Insn != nil {
				return in.Offset + int(in.Insn.Size)
			}
		}
	}
	best := -1
	for _, other := range tb.Catches {
		o := int(other.HandlerPC)
		if o > start && (best < 0 || o < best) {
			best = o
		}
	}
	if best >= 0 {
		return best
	}
	if end := int(tb.StartPC + tb.Length); end > start {
		return end
	}
	last := insts[len(insts)-1]
	if last.Insn != nil {
		return last.Offset + int(last.Insn.Size)
	}
	return last.Offset + 1
}

func (c *cfg) buildTryRegions(f *abc.File, table []abc.TryBlock, spans []handlerSpan) {
	c.tryAt = map[int]int{}
	c.handlerAt = map[int]int{}
	for ti := range table {
		tb := &table[ti]
		start := c.blockAtOffset(int(tb.StartPC))
		end := c.blockAtOrAfter(int(tb.StartPC + tb.Length))
		reg := tryRegion{blockStart: start, blockEnd: end}
		c.tries = append(c.tries, reg)
		if start >= 0 && end > start {
			c.tryAt[start] = ti
		}
	}
	for _, sp := range spans {
		tb := &table[sp.try]
		cb := &tb.Catches[sp.catch]
		hstart := c.blockAtOffset(int(cb.HandlerPC))
		hend := c.blockAtOrAfter(sp.end)
		if hstart >= 0 && hend <= hstart {
			// Keep at least the handler entry block even for a degenerate
			// code size; dropping the handler entirely is never acceptable.
			hend = hstart + 1
		}
		h := tryCatch{
			tryIndex: sp.try,
			typeID:   cb.TypeID,
			typeName: catchTypeName(f, cb.TypeID),
			start:    hstart,
			end:      hend,
		}
		c.tries[sp.try].catches = append(c.tries[sp.try].catches, h)
		if hstart >= 0 {
			c.handlerAt[hstart] = len(c.handlers)
			c.handlers = append(c.handlers, h)
		}
	}
}

// classifyFinalizers marks the compiler's finally dispatchers from the CFG
// alone. Every handler appears in both the owning try region and the global
// handler list, so the flag is copied to both views before emission. The
// classifiers only read block structure and instructions, which is what lets
// the region builder treat a finalizer as a finally clause up front.
func (c *cfg) classifyFinalizers() {
	if c == nil {
		return
	}
	c.finalizersKnown = true
	for ti := range c.tries {
		for hi := range c.tries[ti].catches {
			h := &c.tries[ti].catches[hi]
			end, ok := c.finalizerSpan(*h)
			h.finalizer, h.finalizerEnd = ok, end
			if idx, found := c.handlerAt[h.start]; found && sameCatch(c.handlers[idx], *h) {
				c.handlers[idx].finalizer, c.handlers[idx].finalizerEnd = ok, end
			}
		}
	}
}

// buildExceptionEdges materializes the exception-table model. Every protected
// block gets one edge to every handler entry of its try table, including
// nested and overlapping tables: each table contributes its own edges, keyed by
// tryIndex. Handler entry blocks become discovery roots, but they are never
// injected into block.succ or block.pred.
func (c *cfg) buildExceptionEdges() {
	n := len(c.blocks)
	c.exceptions = nil
	c.excSucc = make([][]int, n)
	c.excByTry = make([][]cfgEdge, len(c.tries))
	c.excRoots = nil
	seen := make(map[cfgEdge]bool, len(c.handlers))
	for hi := range c.handlers {
		h := c.handlers[hi]
		if h.tryIndex < 0 || h.tryIndex >= len(c.tries) {
			continue
		}
		if h.start < 0 || h.start >= n {
			continue
		}
		c.excRoots = append(c.excRoots, h.start)
		reg := &c.tries[h.tryIndex]
		for from := reg.blockStart; from >= 0 && from < reg.blockEnd && from < n; from++ {
			e := cfgEdge{
				from:         from,
				to:           h.start,
				kind:         edgeException,
				tryIndex:     h.tryIndex,
				handlerIndex: hi,
				catchType:    h.typeName,
			}
			if seen[e] {
				continue
			}
			seen[e] = true
			c.exceptions = append(c.exceptions, e)
			c.excByTry[h.tryIndex] = append(c.excByTry[h.tryIndex], e)
			c.excSucc[from] = append(c.excSucc[from], h.start)
		}
	}
	sort.Slice(c.exceptions, func(i, j int) bool { return cfgEdgeLess(c.exceptions[i], c.exceptions[j]) })
	for _, edges := range c.excByTry {
		sort.Slice(edges, func(i, j int) bool { return cfgEdgeLess(edges[i], edges[j]) })
	}
	for i, list := range c.excSucc {
		if len(list) == 0 {
			continue
		}
		sort.Ints(list)
		c.excSucc[i] = dedupeSortedInts(list)
	}
	sort.Ints(c.excRoots)
	c.excRoots = dedupeSortedInts(c.excRoots)
}

// cfgEdgeLess orders exception edges by source, target, and ownership so the
// model is deterministic regardless of table or handler discovery order.
func cfgEdgeLess(a, b cfgEdge) bool {
	if a.from != b.from {
		return a.from < b.from
	}
	if a.to != b.to {
		return a.to < b.to
	}
	if a.kind != b.kind {
		return a.kind < b.kind
	}
	if a.tryIndex != b.tryIndex {
		return a.tryIndex < b.tryIndex
	}
	if a.handlerIndex != b.handlerIndex {
		return a.handlerIndex < b.handlerIndex
	}
	return a.catchType < b.catchType
}

// dedupeSortedInts removes adjacent duplicates from a sorted slice.
func dedupeSortedInts(in []int) []int {
	if len(in) < 2 {
		return in
	}
	out := in[:1]
	for _, v := range in[1:] {
		if v != out[len(out)-1] {
			out = append(out, v)
		}
	}
	return out
}

// exceptionSuccessors returns the handler entry blocks reachable from block
// through the exception table, sorted and deduplicated. The slice belongs to
// the cfg; callers must not modify it.
func (c *cfg) exceptionSuccessors(block int) []int {
	if c == nil || block < 0 || block >= len(c.excSucc) {
		return nil
	}
	return c.excSucc[block]
}

// handlerEdges returns the exception edges of one try table in deterministic
// order. The slice belongs to the cfg; callers must not modify it.
func (c *cfg) handlerEdges(tryIndex int) []cfgEdge {
	if c == nil || tryIndex < 0 || tryIndex >= len(c.excByTry) {
		return nil
	}
	return c.excByTry[tryIndex]
}

// exceptionRoots returns every handler entry block, sorted and deduplicated.
// These are the discovery roots seeded after normal reachability. Handlers of
// a degenerate zero-length protected range produce no edge but stay roots.
func (c *cfg) exceptionRoots() []int {
	if c == nil {
		return nil
	}
	return c.excRoots
}

func catchTypeName(f *abc.File, id uint32) string {
	if id == 0 || f == nil {
		return "any"
	}
	if c := f.ClassAt(id); c != nil {
		if c.Name != "" {
			return c.Name
		}
		if c.Descriptor != "" {
			return abc.ArkTSClassName(c.Descriptor)
		}
	}
	return "any"
}

func isTerminator(in isa.Inst) bool {
	if in.Unknown {
		return false
	}
	m := in.Insn.Mnemonic
	if in.Insn.Return {
		return true
	}
	return m == "throw" || m == "rethrow"
}

func (c *cfg) computeDominators() {
	n := len(c.blocks)
	c.dom = make([]bitset, n)
	all := newBitset(n)
	for i, b := range c.blocks {
		if c.reachable[i] {
			all.set(i)
		}
		_ = b
	}
	for i := range c.blocks {
		c.dom[i] = all.clone()
	}
	if n > 0 {
		c.dom[0] = newBitset(n)
		c.dom[0].set(0)
	}
	for changed := true; changed; {
		changed = false
		for i, b := range c.blocks {
			if i == 0 || !c.reachable[i] {
				continue
			}
			var next bitset
			for _, p := range b.pred {
				if !c.reachable[p] {
					continue
				}
				if next == nil {
					next = c.dom[p].clone()
				} else {
					next.and(c.dom[p])
				}
			}
			if next == nil {
				next = newBitset(n)
			}
			next.set(i)
			if !equalBits(next, c.dom[i]) {
				c.dom[i] = next
				changed = true
			}
		}
	}
}

func (c *cfg) computePostDominators() {
	n := len(c.blocks)
	c.pdom = make([]bitset, n)
	c.ipdom = make([]int, n)
	for i := range c.ipdom {
		c.ipdom[i] = -1
	}
	all := newBitset(n)
	for i := range c.blocks {
		if c.reachable[i] {
			all.set(i)
		}
	}
	var exits []int
	for i, b := range c.blocks {
		if c.reachable[i] && len(b.succ) == 0 {
			exits = append(exits, i)
		}
	}
	for i := range c.blocks {
		c.pdom[i] = all.clone()
	}
	for _, e := range exits {
		c.pdom[e] = newBitset(n)
		c.pdom[e].set(e)
	}
	for changed := true; changed; {
		changed = false
		for i := len(c.blocks) - 1; i >= 0; i-- {
			if !c.reachable[i] || len(c.blocks[i].succ) == 0 {
				continue
			}
			var next bitset
			for _, s := range c.blocks[i].succ {
				if !c.reachable[s] {
					continue
				}
				if next == nil {
					next = c.pdom[s].clone()
				} else {
					next.and(c.pdom[s])
				}
			}
			if next == nil {
				next = newBitset(n)
			}
			next.set(i)
			if !equalBits(next, c.pdom[i]) {
				c.pdom[i] = next
				changed = true
			}
		}
	}
	// Immediate postdominator: strict postdominator with the largest pdom set.
	// Cache each set's size once; recomputing it inside the O(N^2) pair scan
	// made post-dominator construction quadratic in the block count squared.
	sizes := make([]int, n)
	for i := range c.blocks {
		if c.reachable[i] {
			sizes[i] = c.pdom[i].count()
		}
	}
	for i := range c.blocks {
		if !c.reachable[i] {
			continue
		}
		best := -1
		bestSize := -1
		for j := range c.blocks {
			if j == i || !c.pdom[i].has(j) {
				continue
			}
			if sizes[j] > bestSize {
				bestSize = sizes[j]
				best = j
			}
		}
		c.ipdom[i] = best
	}
}

func (c *cfg) computeLoops() {
	c.loops = map[int]*loop{}
	n := len(c.blocks)
	for i, b := range c.blocks {
		if !c.reachable[i] {
			continue
		}
		for _, s := range b.succ {
			if s > i || s == i {
				continue
			}
			// Back edge i -> s; s must dominate i.
			if !c.dom[i].has(s) {
				continue
			}
			body := newBitset(n)
			body.set(s)
			body.set(i)
			stack := []int{i}
			for len(stack) > 0 {
				x := stack[len(stack)-1]
				stack = stack[:len(stack)-1]
				for _, p := range c.blocks[x].pred {
					if p == s || body.has(p) || !c.reachable[p] {
						continue
					}
					body.set(p)
					stack = append(stack, p)
				}
			}
			// A natural loop is keyed by its header. Multiple backedges to
			// the same header (for example a switch inside a loop where every
			// case jumps back) all belong to the same loop, so merge their
			// bodies instead of keeping only the smallest one.
			l := c.loops[s]
			if l == nil {
				l = &loop{header: s, latch: i, body: body}
				c.loops[s] = l
			} else {
				l.body.or(body)
				if i > l.latch {
					l.latch = i
				}
			}
			end := l.end
			for j := range n {
				if l.body.has(j) && j+1 > end {
					end = j + 1
				}
			}
			l.end = end
		}
	}
}

func equalBits(a, b bitset) bool {
	if len(a) != len(b) {
		return false
	}
	for i := range a {
		if a[i] != b[i] {
			return false
		}
	}
	return true
}

func (c *cfg) blockAtOffset(off int) int {
	if i, ok := c.byOffset[off]; ok {
		return i
	}
	return -1
}

// blockAtOrAfter returns the first block starting at or after off, or the
// block count when off is past the end.
func (c *cfg) blockAtOrAfter(off int) int {
	for i, b := range c.blocks {
		if b.start >= off {
			return i
		}
	}
	return len(c.blocks)
}

// writtenRegs returns registers assigned in blocks [lo,hi).
func (c *cfg) writtenRegs(lo, hi int) map[uint32]bool {
	out := map[uint32]bool{}
	for i := lo; i < hi && i < len(c.blocks); i++ {
		if !c.reachable[i] {
			continue
		}
		for _, in := range c.blocks[i].insts {
			if in.Unknown {
				continue
			}
			m := in.Insn.Mnemonic
			switch {
			case m == "sta":
				if len(in.Values) > 0 {
					out[in.Values[0].Reg] = true
				}
			case m == "mov":
				if len(in.Values) > 0 {
					out[in.Values[0].Reg] = true
				}
			}
		}
	}
	return out
}

func isReturn(m string) bool { return strings.HasPrefix(m, "return") }
