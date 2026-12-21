package decomp

import (
	"maps"
	"slices"
	"strings"
)

// emitTry emits a structured try/catch when the exception-table block ranges
// line up with normal control flow, and falls back to emitting the protected
// code followed by explicit unstructured catch handlers otherwise. It returns
// the block index to continue from.
//
// A compiler may record several protected ranges that start at the same block
// (for example an inner try feeding an outer catch-all). Only one of them can
// be keyed in cfg.tryAt, so emitTry selects the outermost pending range here
// and emitTryBody nests the remaining ranges inside its body.
func (d *dctx) emitTry(start, ti, hi int, lp *loop) int {
	if best := d.pendingTryAt(start, hi); best >= 0 {
		ti = best
	}
	reg := &d.cfg.tries[ti]
	d.tryEmitted[ti] = true
	if reg.blockEnd <= reg.blockStart && d.allDeadRethrow(reg) {
		// Zero-length protected ranges cannot reach their handlers through the
		// exception table. Consume the dead rethrow handlers and emit the rest
		// of the enclosing range in one structured walk, matching what the
		// fallback path does for a degenerate protected range.
		d.emitRange(reg.blockStart, hi, lp)
		d.consumeRethrowHandlers(ti)
		next := reg.blockEnd
		if next <= start {
			next = start + 1
		}
		if next > hi {
			next = hi
		}
		return next
	}
	if d.allRethrow(reg) {
		return d.emitRethrowTry(start, ti, hi, lp)
	}
	if !d.structuredTry(reg, hi) {
		return d.emitUnstructuredTry(start, reg, hi, lp)
	}
	// A catch may be entered at any point in the protected range, so each
	// handler starts from the environment captured at try entry. Finally
	// dispatchers are recognized before the regular catches are built so they
	// are not emitted as catch-all clauses.
	base := d.env.clone()
	finally, finalizers := d.extractFinally(reg, base)
	bodyEnd := d.cfg.tryBodyEnd(reg, hi)
	body := d.capture(func() {
		d.emitTryBody(reg.blockStart, bodyEnd, lp)
	})
	normal := d.env.clone()
	if len(body) == 0 {
		// Nothing inside the protected range produced a statement. That is
		// expected for class definitions and lexical-environment plumbing,
		// which are modelled elsewhere, and for values folded into the
		// following statement. A bare try would be empty, but dropping an
		// executable handler would lose audit-relevant code. Keep the handler
		// under a comment-only protected body unless every catch just
		// rethrows the exception, in which case plain propagation is
		// equivalent and the marker is enough.
		body = []Stmt{&Comment{Text: "protected range folded into following statement"}}
	}
	body = dropDuplicateFinally(body, finally)
	catches := d.buildCatches(reg, base, finalizers, lp)
	for i := range catches {
		catches[i].Body = dropDuplicateFinally(catches[i].Body, finally)
	}
	// A finally region commonly wraps the whole catch region as a nested try:
	// the compiler's finally range starts at the outer try and covers the
	// inner catch handler. Flattening a lone nested try restores the source's
	// single "try { } catch (e) { } finally { }" instead of
	// "try { try { } catch (e) { } } finally { }".
	//
	// Only an outer try without real catch clauses may absorb the inner ones:
	// with an outer catch, hoisting the clauses would let it observe
	// exceptions thrown by the inner catch body, which the nested form does
	// not. A finally clause covers both forms identically.
	if len(finally) > 0 && len(catches) == 0 && len(body) == 1 {
		if inner, ok := body[0].(*Try); ok && len(inner.Finally) == 0 {
			body, catches = inner.Body, inner.Catches
		}
	}
	d.env = normal
	next := reg.blockEnd
	if next <= start {
		next = start + 1
	}
	if len(finally) == 0 && len(catches) == 0 {
		// Every handler was a finally dispatcher and the finalizer produced
		// no cleanup statements. Without a catch or finally clause the try
		// wrapper is redundant, so unwrap the protected body.
		for _, st := range body {
			d.emit(st)
		}
		return next
	}
	d.emit(&Try{Body: body, Catches: catches, Finally: finally})
	return next
}

// buildCatches emits the handler ranges of a structured try and returns the
// catch clauses. A catch may be entered at any point in the protected range,
// so every handler starts from the environment captured at try entry.
func (d *dctx) buildCatches(reg *tryRegion, base *env, skip map[int]bool, lp *loop) []Catch {
	catches := make([]Catch, 0, len(reg.catches))
	for i, h := range reg.catches {
		if skip[i] {
			continue
		}
		if d.handlerSharedWithNormal(h, reg) {
			// The compiler reused the normal continuation as the exception
			// handler entry (for example a per-instruction try table whose
			// handler is the next statement). The handler code belongs to the
			// normal walk, not to the catch body; an empty catch keeps the
			// guarded instruction while leaving the continuation once.
			d.handled[h.start] = true
			catches = append(catches, Catch{Type: h.typeName, Param: "$exception"})
			continue
		}
		end := d.cfg.handlerBodyEnd(h)
		// Different catch types may share one handler body. Re-emit the body
		// for each clause so both catch blocks stay visible.
		if d.emitted[h.start] {
			for b := h.start; b < end && b < len(d.cfg.blocks); b++ {
				delete(d.emitted, b)
			}
		}
		d.handled[h.start] = true
		d.env = base.clone()
		d.env.acc = varExpr("$exception")
		// Only a handler fully inside the loop span inherits loop context.
		// Compilers often place iterator-close handlers after the loop exit;
		// giving those loop context would turn their exits into break/continue
		// and break protocol recovery.
		handlerLoop := lp
		if lp != nil && (h.start < lp.header || end > lp.end) {
			handlerLoop = nil
		}
		hb := d.capture(func() {
			d.emitRange(h.start, end, handlerLoop)
		})
		hb = d.simplifyCatchStmts(hb)
		catches = append(catches, Catch{Type: h.typeName, Param: "$exception", Body: hb})
	}
	return catches
}

// tryGuardJoin recognizes a conditional guard whose fallthrough arm is one
// structured try statement that rejoins the branch target. ArkTS often
// lowers "if (guard) { try { ... } catch { return; } }" with the try's
// protected body jumping to the post-try continuation. The suspend/throw
// blocks inside the try make ipdom unavailable for the guard, so emission
// needs the explicit try-region proof to structure the condition instead of
// leaving an unstructured jump before an unconditional try.
func (d *dctx) tryGuardJoin(i, t, f, hi int) int {
	if d == nil || d.cfg == nil || f != i+1 || t <= f || t > hi || t >= len(d.cfg.blocks) {
		return -1
	}
	if !d.cfg.reachable[t] {
		return -1
	}
	ti := d.pendingTryAt(f, t)
	if ti < 0 {
		return -1
	}
	reg := &d.cfg.tries[ti]
	if reg.blockStart != f || reg.blockEnd <= f || reg.blockEnd > t {
		return -1
	}
	if !d.structuredTry(reg, t) {
		return -1
	}
	allowed := map[int]bool{}
	reachesT := false
	stack := []int{f}
	for len(stack) > 0 {
		x := stack[len(stack)-1]
		stack = stack[:len(stack)-1]
		if x == t {
			reachesT = true
			continue
		}
		if x < f || x >= t || allowed[x] {
			continue
		}
		allowed[x] = true
		for _, s := range d.cfg.blocks[x].succ {
			if s == t {
				reachesT = true
				continue
			}
			if s < f || s >= t {
				return -1
			}
			stack = append(stack, s)
		}
	}
	if !reachesT {
		return -1
	}
	for _, h := range reg.catches {
		end := d.cfg.handlerBodyEnd(h)
		if h.start < reg.blockEnd || h.start >= t || end <= h.start || end > t {
			return -1
		}
		for b := h.start; b < end; b++ {
			if !d.cfg.reachable[b] {
				continue
			}
			allowed[b] = true
			for _, s := range d.cfg.blocks[b].succ {
				if s == t || (s >= f && s < t) {
					continue
				}
				return -1
			}
		}
	}
	for b := f; b < t; b++ {
		if d.cfg.reachable[b] && !allowed[b] {
			return -1
		}
	}
	return t
}

// emitTryBody emits blocks [lo,hi) as the protected body of a try. Try
// regions that begin inside the range are emitted as nested try statements
// before the surrounding range is flattened, which keeps their handlers
// attached to their own lexical try instead of leaking into the outer body as
// unstructured catches.
func (d *dctx) emitTryBody(lo, hi int, lp *loop) {
	for lo < hi {
		if ti := d.pendingTryAt(lo, hi); ti >= 0 {
			if next := d.emitTry(lo, ti, hi, lp); next > lo {
				lo = next
				continue
			}
		}
		j := d.nextTryStart(lo, hi)
		if j < 0 {
			j = hi
		}
		if j <= lo {
			j = lo + 1
		}
		// Switch dispatch chains can start before a nested try but continue
		// past it into their case bodies. Keep the split bound for ordinary
		// emission, while letting switch planning see the full protected range
		// so the chain is not rejected at the nested try start.
		saved := d.switchPlanHi
		if j < hi {
			d.switchPlanHi = hi
		} else {
			d.switchPlanHi = 0
		}
		d.emitRange(lo, j, lp)
		d.switchPlanHi = saved
		lo = j
	}
}

// pendingTryAt returns the outermost try region that starts at block and has
// not been emitted yet, preferring ranges contained in hi.
func (d *dctx) pendingTryAt(block, hi int) int {
	best := -1
	for ti := range d.cfg.tries {
		reg := &d.cfg.tries[ti]
		if reg.blockStart != block || d.tryEmitted[ti] || len(reg.catches) == 0 {
			continue
		}
		if hi > 0 && reg.blockEnd > hi {
			continue
		}
		if best < 0 || reg.blockEnd > d.cfg.tries[best].blockEnd {
			best = ti
		}
	}
	return best
}

// nextTryStart returns the first block after lo (and before hi) where a
// pending try region starts, or -1.
func (d *dctx) nextTryStart(lo, hi int) int {
	next := -1
	for ti := range d.cfg.tries {
		reg := &d.cfg.tries[ti]
		if d.tryEmitted[ti] || len(reg.catches) == 0 {
			continue
		}
		if reg.blockStart <= lo || reg.blockStart >= hi {
			continue
		}
		if next < 0 || reg.blockStart < next {
			next = reg.blockStart
		}
	}
	return next
}

// structuredTry reports whether the handler ranges are disjoint from the
// protected range and all boundaries are still available for emission.
func (d *dctx) structuredTry(reg *tryRegion, hi int) bool {
	n := len(d.cfg.blocks)
	if reg.blockStart < 0 || reg.blockEnd <= reg.blockStart || reg.blockEnd > n || reg.blockEnd > hi {
		return false
	}
	bodyEnd := d.cfg.tryBodyEnd(reg, hi)
	if bodyEnd <= reg.blockStart || bodyEnd > n || bodyEnd > hi {
		return false
	}
	if d.emitted[reg.blockStart] || len(reg.catches) == 0 {
		return false
	}
	for _, h := range reg.catches {
		if h.start < 0 || h.start >= n {
			return false
		}
		if d.emitted[h.start] {
			return false
		}
		if d.handlerSharedWithNormal(h, reg) {
			if h.start < bodyEnd {
				return false // shared continuation overlaps protected code
			}
			continue
		}
		if h.end <= h.start || h.end > n {
			return false
		}
		end := d.handlerEnd(h)
		if end <= h.start || end > n {
			return false
		}
		if h.start < bodyEnd && reg.blockStart < end {
			return false // handler overlaps protected code
		}
	}
	return true
}

// handlerSharedWithNormal reports whether a handler entry block is also
// reachable from outside the protected range through normal control flow. Such
// a block is shared continuation code, not a distinct catch body; consuming it
// as a catch would swallow the statements that follow the protected range.
func (d *dctx) handlerSharedWithNormal(h tryCatch, reg *tryRegion) bool {
	if h.start < 0 || h.start >= len(d.cfg.blocks) {
		return false
	}
	for _, p := range d.cfg.blocks[h.start].pred {
		if p >= 0 && p < len(d.cfg.reachable) && d.cfg.reachable[p] && (reg == nil || p < reg.blockStart || p >= reg.blockEnd) {
			return true
		}
	}
	return false
}

// handlerEnd extends a handler's recorded end through blocks that are reached
// only from the handler itself. ArkTS writers sometimes store only the
// exception-binding prologue as the handler size; the rest of the handler then
// falls through (or branches) into blocks after the recorded range. Blocks
// that another reachable path can enter are shared code, not handler code, so
// they are left for the normal control flow.
func (d *dctx) handlerEnd(h tryCatch) int { return d.cfg.handlerEnd(h) }

// handlerEnd is the pure CFG form of the handler-span extension. Finalizer
// classification runs before emission, so it needs the same answer without a
// decompilation context.
func (c *cfg) handlerEnd(h tryCatch) int {
	n := len(c.blocks)
	if h.start < 0 || h.end <= h.start || h.end > n {
		return h.end
	}
	start, end := h.start, h.end
	for end < n {
		next := end
		for b := start; b < end; b++ {
			for _, s := range c.blocks[b].succ {
				if s >= end && s < n && s+1 > next && c.handlerOnly(s, start, s+1) {
					next = s + 1
				}
			}
		}
		if next <= end {
			break
		}
		ok := true
		for b := end; b < next; b++ {
			if !c.handlerOnly(b, start, next) {
				ok = false
				break
			}
		}
		if !ok {
			break
		}
		end = next
	}
	return end
}

// handlerOnly reports whether block b can be treated as part of the handler
// spanning [lo,hi). Another handler entry or a pending try start never
// qualifies, and a reachable predecessor from outside the span means the block
// is shared with normal control flow.
func (c *cfg) handlerOnly(b, lo, hi int) bool {
	if b < 0 || b >= len(c.blocks) {
		return false
	}
	if _, ok := c.handlerAt[b]; ok {
		return false
	}
	for ti := range c.tries {
		if c.tries[ti].blockStart == b {
			return false
		}
	}
	for _, p := range c.blocks[b].pred {
		if p >= lo && p < hi {
			continue
		}
		if p >= 0 && p < len(c.reachable) && c.reachable[p] {
			return false
		}
	}
	return true
}

// handlerBodyEnd returns the exclusive end of the blocks that may be emitted
// as a catch body. A recorded handler span can also cover the block that
// normal control flow reaches after the try; the compiler often includes the
// completion block in the handler range. Emitting those blocks inside the
// catch consumes them and drops the normal continuation, so the body stops at
// the first block that normal flow also enters. The normal walk emits the
// shared block once, after the try.
func (c *cfg) handlerBodyEnd(h tryCatch) int {
	end := c.handlerEnd(h)
	for b := h.start + 1; b < end; b++ {
		if idx, ok := c.handlerAt[b]; ok && !c.handlerNestedInSpan(c.handlers[idx], h.start, b) {
			return b
		}
		if c.sharedWithNormalFlow(b, h.start, end) || c.postTryContinuationPred(h, b, h.start, end) {
			return b
		}
	}
	return end
}

// handlerNestedInSpan reports whether the handler's owning try starts inside
// [lo,limit). Such a handler belongs to a nested try emitted inside the outer
// catch body rather than to an unrelated exception region that an inflated
// handler span accidentally covers.
func (c *cfg) handlerNestedInSpan(h tryCatch, lo, limit int) bool {
	if h.tryIndex < 0 || h.tryIndex >= len(c.tries) {
		return false
	}
	tr := &c.tries[h.tryIndex]
	return tr.blockStart >= lo && tr.blockStart < limit && tr.blockEnd > tr.blockStart
}

// postTryContinuationPred reports whether block b inside a handler span is
// entered from the dead normal-continuation chain that starts at the owning
// try's blockEnd. A protected body that always returns or throws leaves that
// continuation unreachable, but its edge still marks b as the join after the
// try; swallowing b into the catch would absorb loop latch/update blocks.
func (c *cfg) postTryContinuationPred(h tryCatch, b, lo, hi int) bool {
	for ti := range c.tries {
		reg := &c.tries[ti]
		if !regionOwnsCatch(reg, h) {
			continue
		}
		post := reg.blockEnd
		if post < 0 || post >= len(c.blocks) || c.reachable[post] {
			// Reachable normal flow is already handled by sharedWithNormalFlow.
			continue
		}
		seen := map[int]bool{}
		stack := []int{post}
		for len(stack) > 0 {
			x := stack[len(stack)-1]
			stack = stack[:len(stack)-1]
			if seen[x] {
				continue
			}
			seen[x] = true
			for _, s := range c.blocks[x].succ {
				if s == b && (x < lo || x >= hi) {
					return true
				}
				if s < 0 || s >= len(c.blocks) || c.reachable[s] || seen[s] {
					continue
				}
				stack = append(stack, s)
			}
		}
	}
	return false
}

// sharedWithNormalFlow reports whether block b is entered from outside the
// span [lo,hi) through normal control flow. Handler blocks are only entered
// through the exception table, so any reachable predecessor outside the span
// means the block is shared continuation code rather than handler code.
func (c *cfg) sharedWithNormalFlow(b, lo, hi int) bool {
	if b < 0 || b >= len(c.blocks) {
		return false
	}
	for _, p := range c.blocks[b].pred {
		if p >= lo && p < hi {
			continue
		}
		if p >= 0 && p < len(c.reachable) && c.reachable[p] {
			return true
		}
	}
	return false
}

// emitSnapshot captures the mutable emission state that probing a protected
// body can change. Restoring it lets the rethrow wrapper be dropped while the
// protected range is re-emitted with the enclosing range's bound so forward
// exits inside the body stay structured.
type emitSnapshot struct {
	env               *env
	decls             map[string]bool
	need              map[string]bool
	used              map[uint32]bool
	tempN             int
	loop              *loop
	loopStack         []*loop
	emitted           map[int]bool
	tryEmitted        []bool
	handled           map[int]bool
	labels            map[int]bool
	jumpLabels        map[int]bool
	suppressLabels    map[int]bool
	definedLabels     map[string]bool
	depth             int
	notes             []string
	forwardExits      []*forwardExitInfo
	generatorPending  string
	generatorAwaitN   int
	generatorVars     map[string]bool
	generatorModeSave map[uint32]Expr
	tryAt             map[int]int
}

func (d *dctx) snapshotEmitState() emitSnapshot {
	return emitSnapshot{
		env:               d.env.clone(),
		decls:             maps.Clone(d.decls),
		need:              maps.Clone(d.need),
		used:              maps.Clone(d.used),
		tempN:             d.tempN,
		loop:              d.loop,
		loopStack:         slices.Clone(d.loopStack),
		emitted:           maps.Clone(d.emitted),
		tryEmitted:        slices.Clone(d.tryEmitted),
		handled:           maps.Clone(d.handled),
		labels:            maps.Clone(d.labels),
		jumpLabels:        maps.Clone(d.jumpLabels),
		suppressLabels:    maps.Clone(d.suppressLabels),
		definedLabels:     maps.Clone(d.definedLabels),
		depth:             d.depth,
		notes:             slices.Clone(d.notes),
		forwardExits:      slices.Clone(d.forwardExits),
		generatorPending:  d.generatorPending,
		generatorAwaitN:   d.generatorAwaitN,
		generatorVars:     maps.Clone(d.generatorVars),
		generatorModeSave: maps.Clone(d.generatorModeSaved),
		tryAt:             maps.Clone(d.cfg.tryAt),
	}
}

func (d *dctx) restoreEmitState(s emitSnapshot) {
	d.env = s.env
	d.decls = s.decls
	d.need = s.need
	d.used = s.used
	d.tempN = s.tempN
	d.loop = s.loop
	d.loopStack = s.loopStack
	d.emitted = s.emitted
	d.tryEmitted = s.tryEmitted
	d.handled = s.handled
	d.labels = s.labels
	d.jumpLabels = s.jumpLabels
	d.suppressLabels = s.suppressLabels
	d.definedLabels = s.definedLabels
	d.depth = s.depth
	d.notes = s.notes
	d.forwardExits = s.forwardExits
	d.generatorPending = s.generatorPending
	d.generatorAwaitN = s.generatorAwaitN
	d.generatorVars = s.generatorVars
	d.generatorModeSaved = s.generatorModeSave
	d.cfg.tryAt = s.tryAt
}

// emitRethrowTry handles a try whose handlers all just rethrow the caught
// exception. The try wrapper is redundant, so the protected body is emitted
// normally and the handler blocks are consumed. If the body produces no
// statements the existing elision marker is kept so the dropped guard remains
// visible to readers.
func (d *dctx) emitRethrowTry(start, ti, hi int, lp *loop) int {
	reg := &d.cfg.tries[ti]
	snap := d.snapshotEmitState()
	body := d.capture(func() {
		d.emitTryBody(reg.blockStart, d.cfg.tryBodyEnd(reg, hi), lp)
	})
	normal := d.env.clone()
	if len(body) == 0 {
		d.emitEmptyTryHandlers(reg)
		d.env = normal
		next := reg.blockEnd
		if next <= start {
			next = start + 1
		}
		return next
	}
	if d.depth >= maxEmitDepth-2 {
		// Too deep to re-emit the range with the enclosing bound; keep the
		// captured body and consume the handler blocks instead.
		for _, st := range body {
			d.emit(st)
		}
		d.consumeRethrowHandlers(ti)
		d.env = normal
		next := reg.blockEnd
		if next <= start {
			next = start + 1
		}
		return next
	}
	d.restoreEmitState(snap)
	d.consumeRethrowHandlers(ti)
	if d.cfg.tryAt[start] == ti {
		if next := d.pendingTryAt(start, hi); next >= 0 {
			d.cfg.tryAt[start] = next
		} else {
			delete(d.cfg.tryAt, start)
		}
	}
	d.emitRange(start, hi, lp)
	return hi
}

// consumeRethrowHandlers marks the handlers of a rethrow-only try as handled
// and consumes their blocks so they are not emitted as unconditional code.
// Continuation blocks shared with normal flow are left for the normal walk,
// and handlers also used by a real catch region are left to that region.
func (d *dctx) consumeRethrowHandlers(ti int) {
	reg := &d.cfg.tries[ti]
	for _, h := range reg.catches {
		if h.start < 0 || h.start >= len(d.cfg.blocks) {
			continue
		}
		if d.handlerSharedWithNormal(h, reg) {
			d.handled[h.start] = true
			continue
		}
		if d.handlerSharedWithRealRegion(h, ti) {
			continue
		}
		d.handled[h.start] = true
		for b := h.start; b < d.cfg.handlerBodyEnd(h) && b < len(d.cfg.blocks); b++ {
			d.emitted[b] = true
		}
	}
}

// handlerSharedWithRealRegion reports whether the handler block is also used
// by a region that has a non-rethrow catch which still needs the handler code.
func (d *dctx) handlerSharedWithRealRegion(h tryCatch, ti int) bool {
	for tj := range d.cfg.tries {
		if tj == ti {
			continue
		}
		other := &d.cfg.tries[tj]
		if !regionOwnsCatch(other, h) {
			continue
		}
		if !d.allRethrow(other) {
			return true
		}
	}
	return false
}

func regionOwnsCatch(reg *tryRegion, h tryCatch) bool {
	for _, c := range reg.catches {
		if sameCatch(c, h) {
			return true
		}
	}
	return false
}

func sameCatch(a, b tryCatch) bool {
	return a.start == b.start && a.end == b.end && a.typeID == b.typeID && a.typeName == b.typeName
}

// protectedRangeEmitted reports whether every reachable block of the
// protected range has already been emitted.
func (d *dctx) protectedRangeEmitted(reg *tryRegion) bool {
	if reg.blockEnd <= reg.blockStart {
		return true
	}
	for b := reg.blockStart; b < reg.blockEnd && b < len(d.cfg.blocks); b++ {
		if d.cfg.reachable[b] && !d.emitted[b] {
			return false
		}
	}
	return true
}

// elideUnstructuredRethrow drops a standalone unstructured rethrow handler
// when every region that owns it is either an all-rethrow try whose protected
// code is already emitted or a degenerate zero-length range. Real catches and
// handlers shared with normal continuation are preserved.
func (d *dctx) elideUnstructuredRethrow(h tryCatch) bool {
	owners := 0
	shared := false
	for ti := range d.cfg.tries {
		reg := &d.cfg.tries[ti]
		if !regionOwnsCatch(reg, h) {
			continue
		}
		owners++
		if reg.blockEnd <= reg.blockStart {
			if !d.deadRethrow(h) {
				return false
			}
			if d.handlerSharedWithNormal(h, reg) {
				shared = true
			}
			continue
		}
		if !d.allRethrow(reg) {
			return false
		}
		if d.handlerSharedWithNormal(h, reg) {
			shared = true
		}
		if !d.protectedRangeEmitted(reg) {
			return false
		}
	}
	if owners == 0 {
		return false
	}
	d.handled[h.start] = true
	if shared {
		// The handler entry is also reachable through normal control flow, so
		// it is continuation code rather than an exception-only catch. Emit
		// the block normally under the bound exception and leave no
		// "unstructured catch" marker for iterator-protocol cleanup to treat
		// as compiler noise.
		if d.emitted[h.start] {
			return true
		}
		saved := d.env
		base := d.env.clone()
		base.acc = varExpr("$exception")
		d.need["$exception"] = true
		d.env = base
		d.emitRange(h.start, d.cfg.handlerBodyEnd(h), nil)
		d.env = saved
		return true
	}
	for b := h.start; b < d.cfg.handlerBodyEnd(h) && b < len(d.cfg.blocks); b++ {
		d.emitted[b] = true
	}
	return true
}

func (d *dctx) emitUnstructuredTry(start int, reg *tryRegion, hi int, lp *loop) int {
	end := d.cfg.tryBodyEnd(reg, hi)
	if end <= start || end > hi {
		end = hi
	}
	if end > start {
		d.emitRange(start, end, lp)
	}
	for _, h := range reg.catches {
		d.emitUnstructuredCatch(h)
	}
	next := reg.blockEnd
	if next <= start {
		next = start + 1
	}
	if next > hi {
		next = hi
	}
	return next
}

// allRethrow reports whether every handler of a region merely rethrows the
// caught exception (or is the compiler's implicit async rejection) and
// therefore needs no protected body to be meaningful.
func (d *dctx) allRethrow(reg *tryRegion) bool {
	if len(reg.catches) == 0 {
		return false
	}
	for _, h := range reg.catches {
		if !d.rethrowOnly(h) && !d.asyncRejectOnly(h) {
			return false
		}
	}
	return true
}

// allDeadRethrow reports whether every handler of a degenerate region merely
// rethrows the caught exception (possibly with dead register shuffling).
func (d *dctx) allDeadRethrow(reg *tryRegion) bool {
	if len(reg.catches) == 0 {
		return false
	}
	for _, h := range reg.catches {
		if !d.deadRethrow(h) {
			return false
		}
	}
	return true
}

// rethrowOnly reports whether a handler merely binds the caught exception and
// rethrows it, with no other side effect. The thrown value must trace back to
// the exception delivered to the handler; a handler that throws some other
// saved value or restores unrelated registers is a real cleanup path and must
// stay visible.
func (d *dctx) rethrowOnly(h tryCatch) bool {
	return pureRethrowHandler(d.cfg, h, false)
}

// deadRethrow is the relaxed form used for handlers of zero-length protected
// ranges. Such handlers are unreachable through the exception table, so the
// compiler's register shuffling around the rethrow does not need to survive;
// the throw value must still trace to the caught exception.
func (d *dctx) deadRethrow(h tryCatch) bool {
	return pureRethrowHandler(d.cfg, h, true)
}

// asyncRejectOnly reports whether a handler is the compiler's implicit async
// completion path: it restores the caught exception and returns the result of
// asyncfunctionreject. An async function rejects its returned promise for any
// uncaught exception, so this handler is source-level propagation, not a catch
// clause the source could contain. A user catch body never receives this
// opcode, so the classification cannot hide a real catch.
func (d *dctx) asyncRejectOnly(h tryCatch) bool {
	return pureAsyncRejectHandler(d.cfg, h)
}

func pureAsyncRejectHandler(c *cfg, h tryCatch) bool {
	if c == nil || h.start < 0 || h.end <= h.start || h.end > len(c.blocks) {
		return false
	}
	regEx := map[uint32]bool{}
	sawReject, sawReturn := false, false
	staCount, loadCount := 0, 0
	for b := h.start; b < h.end; b++ {
		for _, in := range c.blocks[b].insts {
			if sawReturn {
				return false
			}
			if in.Unknown || in.Insn == nil || in.Insn.Jump {
				return false
			}
			m := baseMnemonic(in.Insn.Mnemonic)
			switch m {
			case "poplexenv":
			case "sta":
				if len(in.Values) < 1 || staCount > 0 || sawReject {
					return false
				}
				regEx[in.Values[0].Reg] = true
				staCount++
			case "lda":
				if len(in.Values) < 1 || loadCount > 0 || sawReject {
					return false
				}
				if !regEx[in.Values[0].Reg] {
					return false
				}
				loadCount++
			case "asyncfunctionreject":
				if sawReject {
					return false
				}
				sawReject = true
			case "return":
				if !sawReject {
					return false
				}
				sawReturn = true
			default:
				return false
			}
		}
	}
	return sawReject && sawReturn
}

func pureRethrowHandler(c *cfg, h tryCatch, allowMoves bool) bool {
	if c == nil || h.start < 0 || h.end <= h.start || h.end > len(c.blocks) {
		return false
	}
	accEx := true
	regEx := map[uint32]bool{}
	sawThrow := false
	staCount := 0
	loaded := false
	for b := h.start; b < h.end; b++ {
		for _, in := range c.blocks[b].insts {
			if sawThrow {
				return false
			}
			if in.Unknown || in.Insn == nil || in.Insn.Jump {
				return false
			}
			m := baseMnemonic(in.Insn.Mnemonic)
			switch m {
			case "poplexenv":
			case "sta":
				if len(in.Values) < 1 {
					return false
				}
				v := in.Values[0].Reg
				if allowMoves {
					regEx[v] = accEx
					continue
				}
				if !accEx || staCount > 0 || loaded {
					return false
				}
				staCount++
				regEx[v] = true
			case "lda":
				if len(in.Values) < 1 {
					return false
				}
				v := in.Values[0].Reg
				if allowMoves {
					accEx = regEx[v]
					continue
				}
				if loaded || !regEx[v] {
					return false
				}
				loaded = true
				accEx = true
			case "mov":
				if !allowMoves || len(in.Values) < 2 {
					return false
				}
				regEx[in.Values[0].Reg] = regEx[in.Values[1].Reg]
			case "throw":
				if !accEx {
					return false
				}
				sawThrow = true
			default:
				return false
			}
		}
	}
	return sawThrow
}

// emitEmptyTryHandlers marks the handlers of a protected range that produced
// no statements when every handler merely rethrows. Without the try the
// exception propagates the same way, so the try is dropped, the handler is
// kept as a marker, and its blocks are consumed so they are not emitted as
// unconditional code.
func (d *dctx) emitEmptyTryHandlers(reg *tryRegion) {
	syntheticGuard := irTrySyntheticGuard(d.cfg, reg)
	for _, h := range reg.catches {
		if h.start < 0 || h.end <= h.start {
			continue
		}
		if !d.handled[h.start] {
			d.handled[h.start] = true
			if !syntheticGuard {
				d.emit(&Comment{Text: "catch (" + catchTypeLabel(h) + ") elided: protected range emitted no statements"})
			}
		}
		for b := h.start; b < d.cfg.handlerBodyEnd(h) && b < len(d.cfg.blocks); b++ {
			d.emitted[b] = true
		}
	}
}

func catchTypeLabel(h tryCatch) string {
	if h.typeName == "" {
		return "any"
	}
	return h.typeName
}

func exprAliasesException(e Expr, aliases map[string]bool) bool {
	v, ok := e.(*Var)
	return ok && aliases[v.Name]
}

func cloneBoolMap(in map[string]bool) map[string]bool {
	out := make(map[string]bool, len(in))
	maps.Copy(out, in)
	return out
}

// pureThrowCond reports whether a guard condition reads only variables and
// literals, so dropping the test cannot drop an observable side effect.
func pureThrowCond(e Expr) bool {
	switch x := e.(type) {
	case *Var, *Const:
		return true
	case *Un:
		return pureThrowCond(x.X)
	case *Bin:
		switch x.Op {
		case "&&", "||", "==", "!=", "===", "!==", "!", "!!":
			return pureThrowCond(x.L) && pureThrowCond(x.R)
		}
	}
	return false
}

// dropPureRethrowCatches removes an unstructured catch diagnostic together
// with a following pure rethrow. The handler was only reachable through the
// exception table; its emitted body always rethrows the caught exception, so
// omitting the linear fallback code preserves exception propagation exactly and
// removes the stale marker. Bodies with a call, store, or non-exception exit
// fail closed and keep their marker.
func dropPureRethrowCatches(stmts []Stmt) []Stmt {
	if len(stmts) == 0 {
		return stmts
	}
	out := make([]Stmt, 0, len(stmts))
	for i := 0; i < len(stmts); i++ {
		s := dropPureRethrowCatchesChildren(stmts[i])
		if c, ok := s.(*Comment); ok && c.Text == "unstructured catch" {
			j := i + 1
			for j < len(stmts) {
				c2, ok := stmts[j].(*Comment)
				if !ok || !strings.HasPrefix(c2.Text, "catch type ") {
					break
				}
				j++
			}
			if n, ok := pureRethrowPrefix(stmts[j:], map[string]bool{"$exception": true}); ok {
				i = j + n - 1
				continue
			}
		}
		out = append(out, s)
	}
	return out
}

func dropPureRethrowCatchesChildren(s Stmt) Stmt {
	switch x := s.(type) {
	case *If:
		x.Then = dropPureRethrowCatches(x.Then)
		x.Else = dropPureRethrowCatches(x.Else)
	case *While:
		x.Body = dropPureRethrowCatches(x.Body)
	case *DoWhile:
		x.Body = dropPureRethrowCatches(x.Body)
	case *For:
		x.Init = dropPureRethrowCatches(x.Init)
		x.Post = dropPureRethrowCatches(x.Post)
		x.Body = dropPureRethrowCatches(x.Body)
	case *ForOf:
		x.Body = dropPureRethrowCatches(x.Body)
	case *Switch:
		for i := range x.Cases {
			x.Cases[i].Body = dropPureRethrowCatches(x.Cases[i].Body)
		}
	case *Try:
		x.Body = dropPureRethrowCatches(x.Body)
		for i := range x.Catches {
			x.Catches[i].Body = dropPureRethrowCatches(x.Catches[i].Body)
		}
		x.Finally = dropPureRethrowCatches(x.Finally)
	}
	return s
}

// pureRethrowPrefix reports how many leading statements always rethrow the
// exception binding. Alias assignments and side-effect-free guard conditions
// count toward the prefix; the returned count ends after the terminal throw.
func pureRethrowPrefix(stmts []Stmt, aliases map[string]bool) (int, bool) {
	for i := range stmts {
		switch x := stmts[i].(type) {
		case *Comment:
			continue
		case *Let:
			if !exprAliasesException(x.Value, aliases) {
				return 0, false
			}
			aliases[x.Name] = true
		case *Assign:
			v, ok := x.Target.(*Var)
			if !ok || !exprAliasesException(x.Value, aliases) {
				return 0, false
			}
			aliases[v.Name] = true
		case *Throw:
			if exprAliasesException(x.Value, aliases) {
				return i + 1, true
			}
			return 0, false
		case *If:
			if !pureThrowCond(x.Cond) || len(x.Then) == 0 {
				return 0, false
			}
			if _, ok := pureRethrowPrefix(x.Then, cloneBoolMap(aliases)); !ok {
				return 0, false
			}
			if len(x.Else) > 0 {
				if _, ok := pureRethrowPrefix(x.Else, cloneBoolMap(aliases)); ok {
					return i + 1, true
				}
			}
			n, ok := pureRethrowPrefix(stmts[i+1:], aliases)
			if !ok {
				return 0, false
			}
			return i + 1 + n, true
		default:
			return 0, false
		}
	}
	return 0, false
}

// emitUnstructuredCatch preserves a handler that could not be attached to a
// lexical try statement. The handler code is still emitted, with an explicit
// marker and a bound $exception variable.
func (d *dctx) emitUnstructuredCatch(h tryCatch) {
	if h.start < 0 || h.start >= len(d.cfg.blocks) {
		return
	}
	if d.handled[h.start] {
		return
	}
	if d.elideUnstructuredRethrow(h) {
		return
	}
	if d.emitted[h.start] {
		d.handled[h.start] = true
		return
	}
	if d.handlerReachedNormally(h) {
		// The handler entry is also entered by normal control flow (for
		// example a tail-merged return/continuation targeted by an internal
		// branch). Emit it as ordinary code rather than an exception-only
		// catch marker; a structured try will still re-emit it as catch body.
		d.handled[h.start] = true
		d.emitRange(h.start, d.cfg.handlerBodyEnd(h), nil)
		d.handled[h.start] = false
		return
	}
	d.handled[h.start] = true
	saved := d.env
	base := d.env.clone()
	base.acc = varExpr("$exception")
	d.env = base
	body := d.capture(func() {
		d.emitRange(h.start, d.cfg.handlerBodyEnd(h), nil)
	})
	d.env = saved
	body = d.simplifyCatchStmts(body)
	d.need["$exception"] = true
	d.emit(&Comment{Text: "unstructured catch"})
	if h.typeName != "" && h.typeName != "any" {
		d.emit(&Comment{Text: "catch type " + h.typeName})
	}
	for _, st := range body {
		d.emit(st)
	}
}

// handlerReachedNormally reports whether a handler entry block has a
// reachable normal predecessor. Exception-table edges are not part of
// block.pred, so any predecessor is a real normal control-flow edge and the
// block is shared continuation code rather than an exception-only body.
func (d *dctx) handlerReachedNormally(h tryCatch) bool {
	b := h.start
	if d == nil || d.cfg == nil || b < 0 || b >= len(d.cfg.blocks) {
		return false
	}
	for _, p := range d.cfg.blocks[b].pred {
		if p != b && p >= 0 && p < len(d.cfg.reachable) && d.cfg.reachable[p] {
			return true
		}
	}
	return false
}

// simplifyCatchStmts normalizes compiler scaffolding that can wrap real catch
// logic: exact literal branch conditions and unused pure register staging.
func (d *dctx) simplifyCatchStmts(stmts []Stmt) []Stmt {
	out := simplifyCatchConstants(stmts)
	reads := map[string]int{}
	for _, s := range out {
		catchReadCounts(s, reads)
	}
	placeholder := func(name string) bool {
		if !isRegisterName(name) {
			return false
		}
		if d.debug != nil {
			if _, ok := d.debug.keyForName(name); ok {
				return false
			}
		}
		return true
	}
	keep := func(s Stmt) bool {
		switch x := s.(type) {
		case *Let:
			if placeholder(x.Name) && reads[x.Name] == 0 && (x.Value == nil || pureExpr(x.Value)) {
				return false
			}
		case *Assign:
			if v, ok := x.Target.(*Var); ok && placeholder(v.Name) && reads[v.Name] == 0 && (x.Value == nil || pureExpr(x.Value)) {
				return false
			}
		}
		return true
	}
	filtered := out[:0]
	for _, s := range out {
		if keep(s) {
			filtered = append(filtered, s)
		}
	}
	return filtered
}

func catchReadCounts(s Stmt, out map[string]int) {
	switch x := s.(type) {
	case *Let:
		catchExprReadCounts(x.Value, out)
	case *Assign:
		if _, ok := x.Target.(*Var); !ok {
			catchExprReadCounts(x.Target, out)
		}
		catchExprReadCounts(x.Value, out)
	case *ExprStmt:
		catchExprReadCounts(x.Value, out)
	case *Return:
		catchExprReadCounts(x.Value, out)
	case *Throw:
		catchExprReadCounts(x.Value, out)
	case *If:
		catchExprReadCounts(x.Cond, out)
		for _, st := range x.Then {
			catchReadCounts(st, out)
		}
		for _, st := range x.Else {
			catchReadCounts(st, out)
		}
	case *While:
		catchExprReadCounts(x.Cond, out)
		for _, st := range x.Body {
			catchReadCounts(st, out)
		}
	case *DoWhile:
		for _, st := range x.Body {
			catchReadCounts(st, out)
		}
		catchExprReadCounts(x.Cond, out)
	case *For:
		for _, st := range x.Init {
			catchReadCounts(st, out)
		}
		catchExprReadCounts(x.Cond, out)
		for _, st := range x.Post {
			catchReadCounts(st, out)
		}
		for _, st := range x.Body {
			catchReadCounts(st, out)
		}
	case *ForOf:
		catchExprReadCounts(x.Iterable, out)
		for _, st := range x.Body {
			catchReadCounts(st, out)
		}
	case *Switch:
		catchExprReadCounts(x.Discriminant, out)
		for _, c := range x.Cases {
			catchExprReadCounts(c.Value, out)
			for _, st := range c.Body {
				catchReadCounts(st, out)
			}
		}
	case *Try:
		for _, st := range x.Body {
			catchReadCounts(st, out)
		}
		for _, c := range x.Catches {
			for _, st := range c.Body {
				catchReadCounts(st, out)
			}
		}
		for _, st := range x.Finally {
			catchReadCounts(st, out)
		}
	}
}

func catchExprReadCounts(e Expr, out map[string]int) {
	if e == nil {
		return
	}
	switch x := e.(type) {
	case *Var:
		out[x.Name]++
	case *Prop:
		catchExprReadCounts(x.Obj, out)
	case *Index:
		catchExprReadCounts(x.Obj, out)
		catchExprReadCounts(x.Idx, out)
	case *Call:
		catchExprReadCounts(x.Callee, out)
		for _, a := range x.Args {
			catchExprReadCounts(a, out)
		}
	case *New:
		catchExprReadCounts(x.Callee, out)
		for _, a := range x.Args {
			catchExprReadCounts(a, out)
		}
	case *Bin:
		catchExprReadCounts(x.L, out)
		catchExprReadCounts(x.R, out)
	case *Un:
		catchExprReadCounts(x.X, out)
	case *Ternary:
		catchExprReadCounts(x.Cond, out)
		catchExprReadCounts(x.Then, out)
		catchExprReadCounts(x.Else, out)
	case *ObjectLit:
		for _, f := range x.Fields {
			catchExprReadCounts(f.Value, out)
		}
	case *ArrayLit:
		for _, el := range x.Elems {
			catchExprReadCounts(el, out)
		}
	case *Await:
		catchExprReadCounts(x.X, out)
	case *Cast:
		catchExprReadCounts(x.X, out)
	case *ProtocolExpr:
		catchExprReadCounts(x.Target, out)
	case *Arrow:
		catchExprReadCounts(x.Result, out)
		for _, st := range x.Body {
			catchReadCounts(st, out)
		}
	}
}

// simplifyCatchConstants removes branch wrappers whose condition is an exact
// boolean literal constant, such as the compiler's always-true "if (!false)"
// around an iterator-close path. Only literal boolean algebra is folded; any
// expression whose value depends on runtime state is left untouched.
func simplifyCatchConstants(stmts []Stmt) []Stmt {
	out := make([]Stmt, 0, len(stmts))
	for _, s := range stmts {
		switch x := s.(type) {
		case *If:
			if v, ok := boolConstExpr(x.Cond); ok {
				branch := x.Then
				if !v {
					branch = x.Else
				}
				out = append(out, simplifyCatchConstants(branch)...)
				continue
			}
			x.Then = simplifyCatchConstants(x.Then)
			x.Else = simplifyCatchConstants(x.Else)
			out = append(out, x)
		case *Try:
			x.Body = simplifyCatchConstants(x.Body)
			x.Finally = simplifyCatchConstants(x.Finally)
			for i := range x.Catches {
				x.Catches[i].Body = simplifyCatchConstants(x.Catches[i].Body)
			}
			out = append(out, x)
		case *While:
			x.Body = simplifyCatchConstants(x.Body)
			out = append(out, x)
		case *DoWhile:
			x.Body = simplifyCatchConstants(x.Body)
			out = append(out, x)
		case *For:
			x.Init = simplifyCatchConstants(x.Init)
			x.Post = simplifyCatchConstants(x.Post)
			x.Body = simplifyCatchConstants(x.Body)
			out = append(out, x)
		case *ForOf:
			x.Body = simplifyCatchConstants(x.Body)
			out = append(out, x)
		case *Switch:
			for i := range x.Cases {
				x.Cases[i].Body = simplifyCatchConstants(x.Cases[i].Body)
			}
			out = append(out, x)
		default:
			out = append(out, s)
		}
	}
	return out
}

// boolConstExpr evaluates literal boolean expressions. It reports false when
// the expression depends on any runtime value.
func boolConstExpr(e Expr) (bool, bool) {
	switch x := e.(type) {
	case *Const:
		switch x.Text {
		case "true":
			return true, true
		case "false":
			return false, true
		}
	case *Un:
		switch x.Op {
		case "!", "!!":
			v, ok := boolConstExpr(x.X)
			if !ok {
				return false, false
			}
			if x.Op == "!" {
				return !v, true
			}
			return v, true
		}
	case *Bin:
		if x.Op != "==" && x.Op != "===" && x.Op != "!=" && x.Op != "!==" {
			return false, false
		}
		left, lok := boolConstExpr(x.L)
		right, rok := boolConstExpr(x.R)
		if !lok || !rok {
			return false, false
		}
		eq := left == right
		if x.Op == "==" || x.Op == "===" {
			return eq, true
		}
		return !eq, true
	}
	return false, false
}
