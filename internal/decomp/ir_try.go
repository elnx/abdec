package decomp

import (
	"slices"
	"strings"
)

// This file owns try/catch/finally support in the value IR: the IR-specific
// region tree (which can represent nested protected ranges sharing a start
// block), the structural support checks, and the regionTry code generator.

// irBuildRegionTree builds the structured region tree used by the IR backend.
// Methods without exception tables reuse the established builder unchanged.
// With tries, the IR builder tracks every try that starts at a block, so an
// outer try and an inner try sharing its start are both parsed.
func irBuildRegionTree(c *cfg) *region {
	if c == nil || len(c.tries) == 0 {
		return buildRegionTree(c)
	}
	return enforceRegionCoverage(c, irBuildRegionRange(c, 0, len(c.blocks), map[int]bool{}))
}

// irBuildShortRegionTree builds the IR region tree with short-circuit
// condition regions enabled. It is tried only when the baseline tree contains
// an opaque fallback, so methods the baseline backend already structures keep
// their existing tree and output unchanged.
func irBuildShortRegionTree(c *cfg) *region {
	if c == nil || len(c.blocks) == 0 {
		return &region{kind: regionSeq}
	}
	b := newIRRegionBuilder(c)
	b.shortIf = true
	return enforceRegionCoverage(c, b.parse(0, len(c.blocks)))
}

// irChooseRegions returns the baseline region tree when it is fully structured,
// otherwise the short-circuit-aware tree when that one covers every block.
func irChooseRegions(c *cfg, current *region) *region {
	return irChooseRegionsMode(c, current, true)
}

func irChooseRegionsMode(c *cfg, current *region, allowShort bool) *region {
	if c == nil {
		return current
	}
	if len(c.tries) != 0 {
		current = irBuildRegionTree(c)
	} else if current == nil {
		current = buildRegionTree(c)
	}
	if allowShort && regionUnsupportedReason(current) != "" {
		if alt := irBuildShortRegionTree(c); alt != nil && regionUnsupportedReason(alt) == "" {
			return alt
		}
	}
	return current
}

func irBuildRegionRange(c *cfg, lo, hi int, active map[int]bool) *region {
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
	b := newIRRegionBuilder(c)
	for i := range active {
		b.activeLoop[i] = true
	}
	return b.parse(lo, hi)
}

// irRegionBuilder mirrors regionBuilder, but try selection is keyed by try
// index and several tries may start at the same protected block.
type irRegionBuilder struct {
	c          *cfg
	triesAt    map[int][]int
	activeTry  map[int]bool
	activeLoop map[int]bool
	claimed    []bool
	shortIf    bool
}

func newIRRegionBuilder(c *cfg) *irRegionBuilder {
	b := &irRegionBuilder{
		c:          c,
		triesAt:    map[int][]int{},
		activeTry:  map[int]bool{},
		activeLoop: map[int]bool{},
		claimed:    make([]bool, len(c.blocks)),
	}
	for ti := range c.tries {
		tr := &c.tries[ti]
		if tr.blockStart >= 0 && tr.blockStart < len(c.blocks) {
			b.triesAt[tr.blockStart] = append(b.triesAt[tr.blockStart], ti)
		}
	}
	for start := range b.triesAt {
		list := b.triesAt[start]
		// Outermost try first so a nested try sharing the start block is
		// parsed inside the outer protected body.
		slices.SortFunc(list, func(a, b int) int {
			ea, eb := c.tries[a].blockEnd, c.tries[b].blockEnd
			if ea != eb {
				return eb - ea
			}
			return a - b
		})
	}
	return b
}

func (b *irRegionBuilder) claim(i int) { b.claimed[i] = true }

func (b *irRegionBuilder) parse(lo, hi int) *region {
	children := make([]*region, 0, 4)
	for i := lo; i < hi; {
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

func (b *irRegionBuilder) parseOne(i, hi int) *region {
	for _, ti := range b.triesAt[i] {
		if b.activeTry[ti] {
			continue
		}
		tr := &b.c.tries[ti]
		if tr.blockEnd <= i || tr.blockEnd > hi {
			continue
		}
		if r := b.parseTry(i, ti, hi); r != nil {
			return r
		}
	}
	if l := b.c.loops[i]; l != nil && l.header == i && !b.activeLoop[i] && l.end > i && l.end <= hi {
		return b.parseLoop(l)
	}
	blk := b.c.blocks[i]
	if len(blk.insts) > 0 {
		last := blk.insts[len(blk.insts)-1]
		if last.Insn != nil && last.Insn.Jump && last.Insn.Cond {
			if b.shortIf {
				if r := b.parseShortIf(i, hi); r != nil {
					return r
				}
			}
			return b.parseIf(i, hi)
		}
	}
	b.claim(i)
	return &region{kind: regionBlock, lo: i, hi: i + 1}
}

func (b *irRegionBuilder) parseLoop(l *loop) *region {
	b.activeLoop[l.header] = true
	body := b.parse(l.header, l.end)
	delete(b.activeLoop, l.header)
	return &region{kind: regionLoop, lo: l.header, hi: l.end, loop: l, body: body}
}

func (b *irRegionBuilder) parseIf(i, hi int) *region {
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
		return nil
	case t == join:
		elsR = b.parse(f, join)
	default:
		elsR = b.parse(f, t)
		thenR = b.parse(t, join)
	}
	b.claim(i)
	head := &region{kind: regionBlock, lo: i, hi: i + 1}
	return &region{kind: regionIf, lo: i, hi: join, head: head, cond: i, then: thenR, els: elsR, join: join}
}

func (b *irRegionBuilder) parseEarlyExit(i, f, t, hi int) *region {
	if t != f+1 || f >= hi || !b.c.blockEndsTerminal(f) {
		return nil
	}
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

func (b *irRegionBuilder) parseTry(i, ti, hi int) *region {
	if ti < 0 || ti >= len(b.c.tries) {
		return nil
	}
	tr := &b.c.tries[ti]
	if tr.blockStart != i || tr.blockEnd <= i || tr.blockEnd > hi || len(tr.catches) == 0 {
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
		if h.start < tr.blockEnd || h.start >= hi || h.end <= h.start || end <= h.start || end > hi {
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
			if finalizer >= 0 {
				return nil
			}
			finalizer = k
		}
		prevEnd = end
	}
	b.activeTry[ti] = true
	body := b.parse(tr.blockStart, tr.blockEnd)
	delete(b.activeTry, ti)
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
	return &region{kind: regionTry, lo: tr.blockStart, hi: tr.blockEnd, try: tr, tryIndex: ti, body: body, catches: catches, finally: finally}
}

func (b *irRegionBuilder) opaque(lo, hi int) *region {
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

// irHandlerInfo links a handler entry block to its owning try table and its
// exception-table metadata.
type irHandlerInfo struct {
	tryIndex int
	h        tryCatch
	end      int
}

// irHandlerMap builds the handler-entry lookup used by the lifter. Shared
// handler entries are rejected by validation, so the first entry is unique.
func irHandlerMap(c *cfg) map[int]irHandlerInfo {
	out := map[int]irHandlerInfo{}
	if c == nil {
		return out
	}
	for ti := range c.tries {
		for _, h := range c.tries[ti].catches {
			if h.start < 0 {
				continue
			}
			end := h.end
			if h.finalizer && h.finalizerEnd > end {
				end = h.finalizerEnd
			}
			if _, exists := out[h.start]; !exists {
				out[h.start] = irHandlerInfo{tryIndex: ti, h: h, end: end}
			}
		}
	}
	return out
}

// irFinalizerSpans maps every block inside a finalizer dispatcher span to the
// try index of that finalizer. Dispatcher blocks are lifted from the handler
// entry path, ignoring normal-completion bridge predecessors, so the
// compiler's pending-exception checks stay recognizable to normalization.
func irFinalizerSpans(c *cfg) (map[int]int, bool) {
	out := map[int]int{}
	if c == nil {
		return out, true
	}
	for ti := range c.tries {
		for _, h := range c.tries[ti].catches {
			if !h.finalizer {
				continue
			}
			end := max(h.end, h.finalizerEnd)
			if h.start < 0 || end <= h.start || end > len(c.blocks) {
				return nil, false
			}
			for b := h.start; b < end; b++ {
				if prev, exists := out[b]; exists && prev != ti {
					return nil, false
				}
				out[b] = ti
			}
		}
	}
	return out, true
}

// irFinalizerBridge detects the normal-completion bridge blocks between a
// protected range and its finalizer handler. Compiler output sets the pending
// exception register to the hole sentinel there and jumps into the dispatcher;
// those blocks are not source statements. A real statement in the gap means
// the try/finally shape is not the supported compiler shape and is rejected.
func irFinalizerBridge(c *cfg) (map[int]bool, bool) {
	out := map[int]bool{}
	if c == nil {
		return out, true
	}
	for ti := range c.tries {
		tr := &c.tries[ti]
		for _, h := range tr.catches {
			if !h.finalizer {
				continue
			}
			spanEnd := max(h.end, h.finalizerEnd)
			if h.start < tr.blockEnd || spanEnd > len(c.blocks) {
				return nil, false
			}
			candidates := map[int]bool{}
			for b := tr.blockEnd; b < h.start; b++ {
				if b < 0 || b >= len(c.blocks) || !c.reachable[b] {
					continue
				}
				if !irBridgeCandidate(c.blocks[b]) {
					return nil, false
				}
				candidates[b] = true
			}
			for b := range candidates {
				blk := c.blocks[b]
				if len(blk.succ) != 1 {
					return nil, false
				}
				s := blk.succ[0]
				if s < h.start || s >= spanEnd {
					if !candidates[s] {
						return nil, false
					}
				}
			}
			for b := range candidates {
				out[b] = true
			}
		}
	}
	return out, true
}

func irBridgeCandidate(b *block) bool {
	if b == nil || len(b.insts) == 0 {
		return false
	}
	for i := range b.insts {
		in := &b.insts[i]
		if in.Insn == nil || in.Unknown {
			return false
		}
		switch baseMnemonic(in.Insn.Mnemonic) {
		case "nop", "lda", "sta", "mov", "ldai", "fldai", "ldhole", "ldundefined", "ldnull", "ldtrue", "ldfalse", "jmp":
		default:
			return false
		}
		if in.Insn.Jump && in.Insn.Cond {
			return false
		}
	}
	return true
}

// irIgnorableUnreachable reports whether an unreachable block is a dead
// compiler artifact (pure sentinel bookkeeping) that can be left out of
// lifting. Anything with source effects stays fail-closed.
func irIgnorableUnreachable(c *cfg, i int, finSpans map[int]int, seen map[int]bool) bool {
	if c == nil || i < 0 || i >= len(c.blocks) || c.blocks[i] == nil {
		return false
	}
	if seen[i] {
		return true
	}
	seen[i] = true
	b := c.blocks[i]
	if !irBridgeCandidate(b) {
		return false
	}
	if len(b.succ) == 0 {
		return true
	}
	for _, s := range b.succ {
		if s < 0 || s >= len(c.blocks) {
			return false
		}
		if c.reachable[s] {
			if _, ok := finSpans[s]; !ok {
				return false
			}
			continue
		}
		if !irIgnorableUnreachable(c, s, finSpans, seen) {
			return false
		}
	}
	return true
}

// irTryGuardOnly reports whether every protected block only loads values or
// executes compiler throw-guards. Such a try wraps no source statement (for
// example the constructor super-call guard), so once its handlers are proven
// to rethrow it can be elided without a diagnostic comment.
func irTryGuardOnly(c *cfg, tr *tryRegion) bool {
	if c == nil || tr == nil {
		return false
	}
	for b := tr.blockStart; b < tr.blockEnd; b++ {
		blk := c.blocks[b]
		if blk == nil {
			return false
		}
		for _, in := range blk.insts {
			if in.Insn == nil || in.Unknown {
				return false
			}
			m := baseMnemonic(in.Insn.Mnemonic)
			if strings.HasPrefix(m, "throw.") || m == "nop" || m == "lda" || m == "ldai" ||
				m == "ldnull" || m == "ldundefined" || m == "ldtrue" || m == "ldfalse" ||
				m == "ldthis" || m == "ldhole" {
				continue
			}
			if in.Insn.Jump && !in.Insn.Cond {
				continue
			}
			return false
		}
	}
	return true
}

// irTryGuardRethrow reports whether every handler of a guard-only protected
// range merely rethrows the caught exception. Compiler register moves are
// allowed because the range itself has no source statements and a pure
// rethrow preserves exception propagation exactly.
func irTryGuardRethrow(c *cfg, tr *tryRegion) bool {
	if c == nil || tr == nil || len(tr.catches) == 0 {
		return false
	}
	for _, h := range tr.catches {
		if h.finalizer || !pureRethrowHandler(c, h, true) {
			return false
		}
	}
	return true
}

// irClassPrologueOps lists the compiler instructions that may appear in a
// class-definition prologue protected range. Source calls, branches, arithmetic
// and control transfers are intentionally absent so only proven synthetic
// class wiring is recognized.
var irClassPrologueOps = map[string]bool{
	"nop": true,
	"lda": true, "sta": true, "mov": true,
	"ldai": true, "fldai": true, "lda.str": true, "ldbigint": true,
	"ldnull": true, "ldundefined": true, "ldtrue": true, "ldfalse": true,
	"ldhole": true, "ldthis": true,
	"newlexenv": true, "newlexenvwithname": true, "poplexenv": true,
	"ldlexvar": true, "stlexvar": true,
	"definefunc": true, "definemethod": true, "defineclasswithbuffer": true,
	"definegettersetterbyvalue": true,
	"createobjectwithbuffer":    true, "createarraywithbuffer": true,
	"createemptyobject": true, "createemptyarray": true,
	"stmodulevar": true, "ldlocalmodulevar": true, "ldexternalmodulevar": true,
	"tryldglobalbyname": true, "trystglobalbyname": true, "stglobalvar": true,
	"ldobjbyname": true, "ldobjbyvalue": true,
	"stobjbyname": true, "stownbyname": true,
	"stobjbyvalue": true, "stownbyvalue": true,
	"stobjbyindex": true, "stownbyindex": true,
	"definepropertybyname": true, "definefieldbyname": true,
	"definepropertybyvalue": true, "definefieldbyvalue": true,
	"jmp": true,
}

// irTryClassPrologue reports whether a protected range is the compiler's
// class-definition prologue: it defines at least one class and every
// instruction is class, module, or lexical-environment wiring. The class
// binding is rendered by the class model, so a pure-rethrow wrapper around
// this prologue carries no source statement.
func irTryClassPrologue(c *cfg, tr *tryRegion) bool {
	if c == nil || tr == nil {
		return false
	}
	sawClass := false
	for b := tr.blockStart; b < tr.blockEnd; b++ {
		if b < 0 || b >= len(c.blocks) || c.blocks[b] == nil {
			return false
		}
		for _, in := range c.blocks[b].insts {
			if in.Insn == nil || in.Unknown {
				return false
			}
			m := baseMnemonic(in.Insn.Mnemonic)
			if m == "defineclasswithbuffer" {
				sawClass = true
				continue
			}
			if strings.HasPrefix(m, "throw.") {
				continue
			}
			if strings.HasPrefix(in.Insn.Mnemonic, "callruntime.") {
				switch m {
				case "callruntime.ldlazymodulevar", "callruntime.wideldlazymodulevar",
					"callruntime.ldlazysendablemodulevar", "callruntime.wideldlazysendablemodulevar",
					"callruntime.ldsendableexternalmodulevar", "callruntime.wideldsendableexternalmodulevar",
					"callruntime.ldsendablelocalmodulevar", "callruntime.wideldsendablelocalmodulevar":
					continue
				}
				return false
			}
			if !irClassPrologueOps[m] {
				return false
			}
		}
	}
	return sawClass
}

// irTryGuardLoadOps lists load/store instructions that can appear in a
// compiler-generated guard wrapper around a value load (for example the
// property read in a condition). Calls, arithmetic and control transfers are
// absent so real user try bodies are not classified as synthetic guards.
var irTryGuardLoadOps = map[string]bool{
	"nop": true, "jmp": true,
	"lda": true, "sta": true, "mov": true,
	"ldai": true, "fldai": true, "lda.str": true, "ldbigint": true,
	"ldnull": true, "ldundefined": true, "ldtrue": true, "ldfalse": true,
	"ldhole": true, "ldthis": true, "ldglobal": true, "ldglobalvar": true,
	"ldsymbol": true, "ldobjbyname": true, "ldobjbyvalue": true,
	"ldobjbyindex": true, "ldthisbyname": true, "ldthisbyvalue": true,
	"ldlexvar": true, "stlexvar": true,
	"ldexternalmodulevar": true, "ldlocalmodulevar": true,
	"tryldglobalbyname": true,
}

// irTryGuardLoadRange reports a protected range that only loads or stores
// compiler values and throw guards. A try wrapper around such a range with
// pure-rethrow handlers carries no source statement.
func irTryGuardLoadRange(c *cfg, tr *tryRegion) bool {
	if c == nil || tr == nil || tr.blockEnd <= tr.blockStart {
		return false
	}
	for b := tr.blockStart; b < tr.blockEnd; b++ {
		if b < 0 || b >= len(c.blocks) || c.blocks[b] == nil {
			return false
		}
		for _, in := range c.blocks[b].insts {
			if in.Insn == nil || in.Unknown {
				return false
			}
			m := baseMnemonic(in.Insn.Mnemonic)
			if strings.HasPrefix(m, "throw.") {
				continue
			}
			if !irTryGuardLoadOps[m] {
				return false
			}
		}
	}
	return true
}

// irTrySyntheticGuard reports a compiler-generated guard-only, value-load
// guard, or class-prologue protected range. Only these proven synthetic shapes
// suppress the elided-catch diagnostic; real catch clauses stay visible.
func irTrySyntheticGuard(c *cfg, tr *tryRegion) bool {
	return irTryGuardOnly(c, tr) || irTryGuardLoadRange(c, tr) || irTryClassPrologue(c, tr)
}

// irValidateTries checks the exception-table shapes the value IR accepts:
// unique handlers, disjoint/nested ranges, no handler shared with normal flow,
// a recognized compiler finalizer bridge, and no loops crossing try ranges.
func irValidateTries(c *cfg, regions *region) (string, bool) {
	if c == nil {
		return "no code", false
	}
	finSpans, ok := irFinalizerSpans(c)
	if !ok {
		return "finalizer span", false
	}
	bridge, ok := irFinalizerBridge(c)
	if !ok {
		return "finally bridge", false
	}
	for i := range c.blocks {
		if c.reachable[i] {
			continue
		}
		if !irIgnorableUnreachable(c, i, finSpans, map[int]bool{}) {
			return "unreachable block", false
		}
	}
	if len(c.tries) == 0 {
		return "", true
	}
	normalReach := make([]bool, len(c.blocks))
	var markNormal func(int)
	markNormal = func(i int) {
		if i < 0 || i >= len(c.blocks) || normalReach[i] {
			return
		}
		normalReach[i] = true
		for _, s := range c.blocks[i].succ {
			markNormal(s)
		}
	}
	markNormal(0)

	handlerStarts := map[int]int{}
	type span struct {
		kind string
		ti   int
		lo   int
		hi   int
	}
	var spans []span
	for ti := range c.tries {
		tr := &c.tries[ti]
		if len(tr.catches) == 0 {
			return "try without handler", false
		}
		if tr.blockStart < 0 || tr.blockEnd <= tr.blockStart || tr.blockEnd > len(c.blocks) {
			return "try span", false
		}
		if irTryGuardOnly(c, tr) {
			// A guard-only protected range has no source statement; accept it
			// only when every handler is a pure rethrow so eliding the try
			// cannot drop real catch behavior.
			if !irTryGuardRethrow(c, tr) {
				return "guard-only try", false
			}
		}
		// A class definition inside a protected range is a compiler module
		// prologue whose class binding is rendered by the class model and
		// whose try is elided by the legacy emitter. Stay on the legacy
		// backend rather than inventing a local class declaration.
		for b := tr.blockStart; b < tr.blockEnd; b++ {
			if b < 0 || b >= len(c.blocks) || c.blocks[b] == nil {
				continue
			}
			for j := range c.blocks[b].insts {
				in := &c.blocks[b].insts[j]
				if in.Insn != nil && baseMnemonic(in.Insn.Mnemonic) == "defineclasswithbuffer" {
					return "class in try", false
				}
			}
		}
		spans = append(spans, span{kind: "try", ti: ti, lo: tr.blockStart, hi: tr.blockEnd})
		hs := make([]tryCatch, len(tr.catches))
		copy(hs, tr.catches)
		sortTryCatches(hs)
		prev := -1
		for _, h := range hs {
			end := h.end
			if h.finalizer && h.finalizerEnd > end {
				end = h.finalizerEnd
			}
			if h.start < tr.blockEnd || h.start < 0 || h.end <= h.start || end <= h.start || end > len(c.blocks) {
				return "handler overlaps protected", false
			}
			if _, exists := handlerStarts[h.start]; exists {
				return "shared handler", false
			}
			if prev > h.start {
				return "overlapping handler", false
			}
			prev = end
			handlerStarts[h.start] = ti
			spans = append(spans, span{kind: "handler", ti: ti, lo: h.start, hi: end})
			if c.blocks[h.start] == nil || len(c.blocks[h.start].pred) != 0 || normalReach[h.start] {
				return "shared handler", false
			}
			if h.finalizer {
				for b := h.start + 1; b < end; b++ {
					for _, p := range c.blocks[b].pred {
						if p >= h.start && p < end {
							continue
						}
						if p >= 0 && p < len(c.blocks) && c.reachable[p] && !bridge[p] {
							return "shared handler", false
						}
					}
				}
				for b := h.start; b < end; b++ {
					for _, succ := range c.blocks[b].succ {
						if succ >= h.start && succ < end {
							continue
						}
						if succ >= 0 && succ < len(c.blocks) && c.reachable[succ] {
							return "finalizer control flow", false
						}
					}
				}
			} else {
				for b := h.start + 1; b < end; b++ {
					for _, p := range c.blocks[b].pred {
						if p >= h.start && p < end {
							continue
						}
						if p >= 0 && p < len(c.blocks) && c.reachable[p] {
							return "shared handler", false
						}
					}
				}
			}
		}
	}
	for i := range spans {
		a := spans[i]
		for j := i + 1; j < len(spans); j++ {
			b := spans[j]
			if a.hi <= b.lo || b.hi <= a.lo {
				continue
			}
			aContains := a.lo <= b.lo && b.hi <= a.hi
			bContains := b.lo <= a.lo && a.hi <= b.hi
			if !aContains && !bContains {
				return "overlapping ranges", false
			}
			if a.lo == b.lo && a.hi == b.hi && (a.kind != b.kind || a.ti != b.ti) {
				return "overlapping ranges", false
			}
		}
	}
	inTryRange := make([]bool, len(c.blocks))
	for _, sp := range spans {
		for b := sp.lo; b < sp.hi; b++ {
			if b >= 0 && b < len(inTryRange) {
				inTryRange[b] = true
			}
		}
	}
	for _, l := range c.loops {
		if l == nil {
			continue
		}
		for b := range len(c.blocks) {
			if l.body.has(b) && inTryRange[b] {
				return "loop with try", false
			}
		}
	}
	if regions == nil {
		regions = irBuildRegionTree(c)
	}
	counts := map[int]int{}
	var walk func(*region, bool) string
	walk = func(r *region, inTry bool) string {
		if r == nil {
			return ""
		}
		switch r.kind {
		case regionOpaque:
			return "opaque region"
		case regionTry:
			if r.try == nil || r.tryIndex < 0 || r.tryIndex >= len(c.tries) || r.try != &c.tries[r.tryIndex] {
				return "try shape"
			}
			counts[r.tryIndex]++
			tr := r.try
			nonfin := 0
			hasFin := false
			for _, h := range tr.catches {
				if h.finalizer {
					hasFin = true
				} else {
					nonfin++
				}
			}
			if len(r.catches) != nonfin || (hasFin != (r.finally != nil)) {
				return "try shape"
			}
			if r.body == nil {
				return "try shape"
			}
			inTry = true
		case regionLoop:
			if inTry {
				return "loop inside try"
			}
		}
		if reason := walk(r.head, inTry); reason != "" {
			return reason
		}
		if reason := walk(r.body, inTry); reason != "" {
			return reason
		}
		for _, ch := range r.children {
			if reason := walk(ch, inTry); reason != "" {
				return reason
			}
		}
		if reason := walk(r.then, inTry); reason != "" {
			return reason
		}
		if reason := walk(r.els, inTry); reason != "" {
			return reason
		}
		for _, ch := range r.catches {
			if reason := walk(ch, inTry); reason != "" {
				return reason
			}
		}
		if reason := walk(r.finally, inTry); reason != "" {
			return reason
		}
		return ""
	}
	if reason := walk(regions, false); reason != "" {
		return reason, false
	}
	for ti := range c.tries {
		if counts[ti] != 1 {
			return "try shape", false
		}
	}
	return "", true
}

// irRegionBlockSet returns the block leaves owned by a region subtree. Try
// arm exits may skip blocks owned by their own try (the arm itself), but not
// unrelated statements between the try and an enclosing continuation.
func irRegionBlockSet(r *region) map[int]bool {
	out := map[int]bool{}
	r.walk(func(x *region) {
		switch x.kind {
		case regionBlock:
			out[x.lo] = true
		case regionOpaque:
			for _, b := range x.blocks {
				out[b] = true
			}
		}
	})
	return out
}

// canFallThroughToOuter reports whether a leaf ending at succ may fall out of
// the current try to an enclosing try's continuation target. This is the
// compiler shape where an inner catch jumps to the outer continuation while
// the blocks in between are empty jump/join blocks. Any skipped source
// statement or branch fails closed.
func (e *irEmitter) canFallThroughToOuter(b, succ *irBlock, next int) bool {
	if e == nil || b == nil || succ == nil || next < 0 || succ.Index <= next {
		return false
	}
	inner := map[int]bool{}
	if len(e.tryBlockStack) > 0 {
		inner = e.tryBlockStack[len(e.tryBlockStack)-1]
	}
	for _, target := range e.contStack {
		if succ.Index != target {
			continue
		}
		ok := true
		for k := next; k < succ.Index; k++ {
			if k == b.Index || inner[k] || e.bridge[k] {
				continue
			}
			if k < 0 || k >= len(e.meth.Blocks) || !e.blockNoop(k) {
				ok = false
				break
			}
		}
		if ok {
			return true
		}
	}
	return false
}

// blockNoop reports whether omitting block i produces no statements and no
// observable Phi writes.
func (e *irEmitter) blockNoop(i int) bool {
	if i < 0 || i >= len(e.meth.Blocks) {
		return false
	}
	b := e.meth.Blocks[i]
	if b == nil || b.Cond != nil {
		return false
	}
	if slices.ContainsFunc(b.Insns, e.insnNeedsStmt) {
		return false
	}
	for _, phi := range b.Phis {
		if phi == nil || phi.Result == nil || !phi.Result.hasName {
			return false
		}
		for _, in := range phi.Incoming {
			v, ok := e.expr(in).(*Var)
			if !ok || v.Name != phi.Result.name {
				return false
			}
		}
	}
	return true
}

// irTryBodyTrivial reports whether the captured protected body only contains
// register self-assignments, which carry no source statement.
func irTryBodyTrivial(stmts []Stmt) bool {
	for _, st := range stmts {
		a, ok := st.(*Assign)
		if !ok {
			return false
		}
		lhs, ok := a.Target.(*Var)
		if !ok {
			return false
		}
		rhs, ok := a.Value.(*Var)
		if !ok || lhs.Name != rhs.Name {
			return false
		}
	}
	return true
}

// irPureRethrowBody reports whether a captured catch body only rethrows the
// bound exception value.
func irPureRethrowBody(stmts []Stmt) bool {
	if len(stmts) != 1 {
		return false
	}
	th, ok := stmts[0].(*Throw)
	if !ok {
		return false
	}
	v, ok := th.Value.(*Var)
	return ok && v.Name == "$exception"
}

// irTryHandlers returns the non-finalizer catches in source order, matching
// the order parseTry created catch child regions.
func irTryHandlers(tr *tryRegion) (catches []tryCatch, finalizer *tryCatch) {
	if tr == nil {
		return nil, nil
	}
	hs := make([]tryCatch, len(tr.catches))
	copy(hs, tr.catches)
	sortTryCatches(hs)
	for i := range hs {
		if hs[i].finalizer {
			h := hs[i]
			finalizer = &h
			continue
		}
		catches = append(catches, hs[i])
	}
	return catches, finalizer
}

// emitTryRegion renders a structured regionTry as Try{Body, Catches, Finally}.
// Child regions are emitted into captured statement lists; on any shape the
// emitter cannot prove it returns false so the whole method falls back to the
// legacy backend instead of emitting a partial or wrong try.
func (e *irEmitter) emitTryRegion(r *region, next int) bool {
	if e == nil || r == nil || r.kind != regionTry || r.try == nil || r.body == nil {
		return false
	}
	if r.tryIndex < 0 || r.tryIndex >= len(e.d.cfg.tries) || r.try != &e.d.cfg.tries[r.tryIndex] {
		return false
	}
	handlers, finalizer := irTryHandlers(r.try)
	if len(handlers) != len(r.catches) || (finalizer != nil) != (r.finally != nil) {
		return false
	}
	blocks := irRegionBlockSet(r)
	e.tryBlockStack = append(e.tryBlockStack, blocks)
	e.contStack = append(e.contStack, next)
	defer func() {
		e.tryBlockStack = e.tryBlockStack[:len(e.tryBlockStack)-1]
		e.contStack = e.contStack[:len(e.contStack)-1]
	}()

	body, ok := e.captureRegion(r.body, next)
	if !ok {
		return false
	}
	catches := make([]Catch, 0, len(handlers))
	for i, h := range handlers {
		cb, ok := e.captureRegion(r.catches[i], next)
		if !ok {
			return false
		}
		catches = append(catches, Catch{Type: h.typeName, Param: "$exception", Body: cb})
	}

	var finally []Stmt
	if finalizer != nil {
		spanEnd := max(finalizer.end, finalizer.finalizerEnd)
		raw, ok := e.captureRegion(r.finally, spanEnd)
		if !ok {
			return false
		}
		stripped := stripFinallyList(raw)
		if finallyBodyHasControlMarkers(stripped) || finallyBodyHasUnstructured(stripped) ||
			finallyBodyHasException(stripped) || finallyBodyHasValueReturn(stripped) {
			return false
		}
		finally = stripped
	}
	if len(finally) > 0 {
		body = dropDuplicateFinally(body, finally)
		for i := range catches {
			catches[i].Body = dropDuplicateFinally(catches[i].Body, finally)
		}
	}
	body = irCollapseReturnTemps(body)
	for i := range catches {
		catches[i].Body = irCollapseReturnTemps(catches[i].Body)
	}
	finally = irCollapseReturnTemps(finally)
	// A protected range that only emits trivial self-assignments (for example
	// a class-definition prologue whose class is rendered by the class model)
	// with handlers that all just rethrow is elided like the legacy emitter:
	// without the try the exception propagates the same way. Compiler guard
	// wrappers are elided silently; other shapes keep a marker so a dropped
	// handler stays visible.
	if len(finally) == 0 && irTryBodyTrivial(body) && len(catches) > 0 {
		allRethrow := true
		for i := range catches {
			if !irPureRethrowBody(catches[i].Body) {
				allRethrow = false
				break
			}
		}
		if allRethrow {
			if irTrySyntheticGuard(e.d.cfg, r.try) {
				return true
			}
			for _, h := range handlers {
				typ := h.typeName
				if typ == "" {
					typ = "any"
				}
				e.d.emit(&Comment{Text: "catch (" + typ + ") elided: protected range emitted no statements"})
			}
			return true
		}
	}
	// Flatten a compiler wrapper where the outer protected body is just the
	// inner try/catch and the outer try supplies the finally clause.
	if len(finally) > 0 && len(catches) == 0 && len(body) == 1 {
		if inner, ok := body[0].(*Try); ok && len(inner.Finally) == 0 {
			body, catches = inner.Body, inner.Catches
		}
	}
	if len(body) == 0 && (len(catches) > 0 || len(finally) > 0) {
		body = []Stmt{&Comment{Text: "protected range folded into following statement"}}
	}
	if len(catches) == 0 && len(finally) == 0 {
		for _, st := range body {
			e.d.emit(st)
		}
		return true
	}
	e.d.emit(&Try{Body: body, Catches: catches, Finally: finally})
	return true
}

func (e *irEmitter) captureRegion(r *region, next int) ([]Stmt, bool) {
	if r == nil {
		return nil, false
	}
	saved := e.d.stmts
	e.d.stmts = nil
	ok := e.emitRegion(r, next)
	out := e.d.stmts
	e.d.stmts = saved
	if !ok {
		return nil, false
	}
	if out == nil {
		out = nil
	}
	return out, true
}

// irNormalLiveness computes block liveness over normal successors only. The
// shared dataflow model treats handler entries and protected blocks as fully
// live; try pinning needs the precise registers crossing each try boundary.
func irNormalLiveness(c *cfg, df *dataflow) (in []bitset, nregs int) {
	n := len(c.blocks)
	nregs = df.regCount()
	in = make([]bitset, n)
	out := make([]bitset, n)
	for i := range n {
		in[i] = newBitset(nregs)
		out[i] = newBitset(nregs)
	}
	for changed := true; changed; {
		changed = false
		for i := n - 1; i >= 0; i-- {
			if !c.reachable[i] {
				continue
			}
			newOut := newBitset(nregs)
			for _, s := range c.blocks[i].succ {
				if s >= 0 && s < n {
					newOut.orInto(in[s])
				}
			}
			newIn := df.use[i].clone()
			rest := newOut.clone()
			rest.andNot(df.def[i])
			newIn.or(rest)
			if !bitsetEqual(out[i], newOut) {
				out[i] = newOut
				changed = true
			}
			if !bitsetEqual(in[i], newIn) {
				in[i] = newIn
				changed = true
			}
		}
	}
	return in, nregs
}

func bitsetEqual(a, b bitset) bool {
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

// irTryPinRegs selects registers that must be materialized as source variables
// across a try boundary:
//   - registers read by a catch handler before being written there;
//   - registers live in a block reached from inside a try's protected body or
//     catch handlers and written in those ranges (the continuation observes
//     the last write on the executed path);
//   - registers live into a finalizer handler and written in the protected body
//     or catch handlers, so cleanup observes the updated source variable while
//     compiler dispatcher sentinels stay symbolic.
func irTryPinRegs(c *cfg) map[uint32]bool {
	pinned := map[uint32]bool{}
	if c == nil || len(c.tries) == 0 {
		return pinned
	}
	df := newDataflow(c)
	in, nregs := irNormalLiveness(c, df)
	addBits := func(bs bitset) {
		for r := range nregs {
			if bs.has(r) {
				pinned[uint32(r)] = true
			}
		}
	}
	written := func(blocks map[int]bool) bitset {
		bs := newBitset(nregs)
		for b := range blocks {
			if b >= 0 && b < len(df.def) {
				bs.or(df.def[b])
			}
		}
		return bs
	}
	for ti := range c.tries {
		tr := &c.tries[ti]
		protected := map[int]bool{}
		for b := tr.blockStart; b < tr.blockEnd; b++ {
			protected[b] = true
		}
		catchBlocks := map[int]bool{}
		hasFinalizer := false
		for _, h := range tr.catches {
			if h.finalizer {
				hasFinalizer = true
				continue
			}
			end := c.handlerBodyEnd(h)
			if end <= h.start {
				end = h.end
			}
			for b := h.start; b < end && b < len(c.blocks); b++ {
				catchBlocks[b] = true
			}
		}
		if !hasFinalizer {
			continue
		}
		defProtected := written(protected)
		defCatch := written(catchBlocks)
		writtenPC := defProtected.clone()
		writtenPC.or(defCatch)
		inside := map[int]bool{}
		for b := range protected {
			inside[b] = true
		}
		for b := range catchBlocks {
			inside[b] = true
		}
		for _, h := range tr.catches {
			if h.finalizer && h.start >= 0 && h.start < len(in) {
				need := in[h.start].clone()
				need.and(writtenPC)
				addBits(need)
				end := max(h.end, h.finalizerEnd)
				for b := h.start; b < end && b < len(c.blocks); b++ {
					inside[b] = true
				}
			}
		}
		for b := range len(c.blocks) {
			if inside[b] || !c.reachable[b] {
				continue
			}
			for _, p := range c.blocks[b].pred {
				if inside[p] {
					need := in[b].clone()
					need.and(writtenPC)
					addBits(need)
					break
				}
			}
		}
	}
	for r := range pinned {
		if int(r) >= nregs {
			delete(pinned, r)
		}
	}
	return pinned
}

// irCollapseReturnTemps folds the compiler temporary emitted for an effectful
// call directly into an immediately following return. The IR keeps effectful
// calls as materialized values; inside a try arm a call whose sole consumer is
// the return statement renders as "return f();" just like the legacy emitter.
func irCollapseReturnTemps(stmts []Stmt) []Stmt {
	if len(stmts) < 2 {
		for _, s := range stmts {
			irCollapseReturnTempsIn(s)
		}
		return stmts
	}
	out := make([]Stmt, 0, len(stmts))
	for i := 0; i < len(stmts); i++ {
		irCollapseReturnTempsIn(stmts[i])
		if l, ok := stmts[i].(*Let); ok && l.Value != nil && i+1 < len(stmts) {
			if ret, ok := stmts[i+1].(*Return); ok && ret.Value != nil {
				if v, ok := ret.Value.(*Var); ok && v.Name == l.Name {
					ret.Value = l.Value
					out = append(out, ret)
					i++
					continue
				}
			}
		}
		out = append(out, stmts[i])
	}
	return out
}

func irCollapseReturnTempsIn(s Stmt) {
	switch x := s.(type) {
	case *If:
		x.Then = irCollapseReturnTemps(x.Then)
		x.Else = irCollapseReturnTemps(x.Else)
	case *While:
		x.Body = irCollapseReturnTemps(x.Body)
	case *DoWhile:
		x.Body = irCollapseReturnTemps(x.Body)
	case *For:
		x.Init = irCollapseReturnTemps(x.Init)
		x.Post = irCollapseReturnTemps(x.Post)
		x.Body = irCollapseReturnTemps(x.Body)
	case *ForOf:
		x.Body = irCollapseReturnTemps(x.Body)
	case *Switch:
		for i := range x.Cases {
			x.Cases[i].Body = irCollapseReturnTemps(x.Cases[i].Body)
		}
	case *Try:
		x.Body = irCollapseReturnTemps(x.Body)
		for i := range x.Catches {
			x.Catches[i].Body = irCollapseReturnTemps(x.Catches[i].Body)
		}
		x.Finally = irCollapseReturnTemps(x.Finally)
	}
}
