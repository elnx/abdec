package decomp

import "maps"

import "strings"

// ArkTS lowers a finally block into a catch-all handler that runs the cleanup
// and then rethrows any pending exception. The handler is a small dispatcher:
// it saves the exception register, tests the completion value against the hole
// sentinel and either throws the saved exception or falls through to the
// continuation. This file recognizes that dispatcher at instruction level and
// extracts the user cleanup statements from it.

// finalizerSpan reports whether h is a compiler-generated finally dispatcher
// and returns the exclusive block end of the code belonging to it. It is pure
// CFG metadata: it reads blocks and instructions only, never emission state,
// so the classifier can run before the region tree exists. The span starts at
// the recorded handler and grows through the fallthrough blocks that continue
// the dispatcher. Those blocks may be shared with the normal completion path,
// which is why h.end alone is not enough.
func (c *cfg) finalizerSpan(h tryCatch) (int, bool) {
	if c == nil || catchTypeLabel(h) != "any" || h.start < 0 || h.start >= len(c.blocks) {
		return 0, false
	}
	prologue := c.finalizerEntry(h)
	end := max(c.handlerEnd(h), h.end)
	if end <= h.start {
		end = h.start + 1
	}
	pendingCheck := false
	for end < len(c.blocks) {
		b := end
		if !c.reachable[b] {
			break
		}
		nestedHandler := c.finalizerNestedHandler(b, h.start, end)
		if _, ok := c.handlerAt[b]; ok && !nestedHandler {
			break
		}
		// Once the pending-exception check has been included, its normal
		// continuation is outside the dispatcher. Its throw outcome may
		// follow in the next block, so stop at the first non-outcome block
		// after the check rather than swallowing the continuation.
		if pendingCheck && !terminalDispatchedBlock(c.blocks[b]) {
			break
		}
		if !nestedHandler && !c.reachedFromSpan(h.start, end, b) {
			break
		}
		end++
		if c.blockIsPendingExceptionCheck(b, len(c.blocks)) {
			pendingCheck = true
		}
	}
	// A trailing returnundefined is part of the dispatcher, not of the
	// continuation that follows it.
	for end < len(c.blocks) && returnUndefinedBlock(c.blocks[end]) {
		end++
	}
	if end > len(c.blocks) {
		end = len(c.blocks)
	}
	// A trailing bare jump to the continuation after the try is the
	// dispatcher's normal exit edge. Structured emission naturally continues
	// after the finally clause, so keeping that block inside the extracted
	// body would leak a synthetic goto marker and reject a valid finalizer.
	end = c.trimFinalizerExit(h.start, end)
	// The dispatcher only throws the pending exception or returns undefined.
	// A trailing value-returning block reached from it is the normal
	// continuation after the try/finally (common in async lowering, which
	// resolves the returned promise in the shared epilogue). Keep that block
	// outside the finalizer so structured emission emits "return ...;" after
	// the finally clause instead of rejecting the cleanup.
	if end > h.start+1 && returnValueBlock(c.blocks[end-1]) {
		end--
	}
	if !prologue && !c.finalizerMinimalEntry(h, end) {
		return 0, false
	}
	if !c.hasFinallySentinel(h.start, end) {
		return 0, false
	}
	return end, true
}

// finalizerEntry reports whether the handler's own entry begins with the
// compiler's finally completion test rather than user catch code. Real catch
// handlers can fall through into a shared continuation block that carries the
// dispatcher sentinels, so probing the expanded span alone would misclassify
// them as finalizers. The dispatcher binds the pending exception and compares
// the completion accumulator against undefined with no intervening property
// access, call, or branch.
func (c *cfg) finalizerEntry(h tryCatch) bool {
	if c == nil || h.start < 0 || h.start >= len(c.blocks) {
		return false
	}
	b := h.start
	for range 4 {
		if b < 0 || b >= len(c.blocks) {
			return false
		}
		blk := c.blocks[b]
		if len(blk.insts) == 0 {
			return false
		}
		sawUndefined := false
		for _, in := range blk.insts {
			if in.Insn == nil {
				return false
			}
			switch baseMnemonic(in.Insn.Mnemonic) {
			case "nop":
			case "sta", "mov", "lda":
			case "ldundefined", "ldhole":
				sawUndefined = true
			case "eq", "noteq":
				return sawUndefined
			default:
				return false
			}
		}
		// The completion test is reached through a straight-line fallthrough
		// (or a jump to the immediately following block). Anything else before
		// the test is real catch logic.
		if len(blk.succ) != 1 || blk.succ[0] <= b || blk.succ[0] > b+1 {
			return false
		}
		b = blk.succ[0]
	}
	return false
}

// finalizerMinimalEntry accepts a short finalizer handler that reaches the
// pending-exception check directly without the normal completion-value test.
// Some minimal finally lowerings save the exception and run cleanup before the
// ldhole/noteq rethrow guard; the handler entry itself (or an exception-bind
// block immediately before it) carries that guard. Real catch handlers that
// only fall through into a shared continuation dispatcher do not qualify.
func (c *cfg) finalizerMinimalEntry(h tryCatch, end int) bool {
	if c == nil || h.start < 0 || h.start >= len(c.blocks) {
		return false
	}
	if c.blockIsPendingExceptionCheck(h.start, end) {
		return true
	}
	blk := c.blocks[h.start]
	if len(blk.insts) == 0 || len(blk.insts) > 2 || len(blk.succ) != 1 || blk.succ[0] != h.start+1 {
		return false
	}
	for _, in := range blk.insts {
		if in.Insn == nil {
			return false
		}
		switch baseMnemonic(in.Insn.Mnemonic) {
		case "sta", "nop":
		default:
			return false
		}
	}
	return c.blockIsPendingExceptionCheck(h.start+1, end)
}

// trimFinalizerExit removes trailing pure-jump blocks that only exit the
// finalizer dispatcher to a block outside the dispatcher span. A jump whose
// target stays inside the span is dispatcher control flow and is kept.
func (c *cfg) trimFinalizerExit(start, end int) int {
	for end > start+1 {
		b := c.blocks[end-1]
		if len(b.insts) != 1 {
			break
		}
		in := b.insts[0]
		if in.Insn == nil || !in.Insn.Jump || in.Insn.Cond {
			break
		}
		t := c.blockAtOffset(in.Target)
		if t >= start && t < end-1 {
			break
		}
		end--
	}
	return end
}

// finalizerSpan normalizes the preclassified dispatcher span of h against the
// current emission state. The block-level classification is computed once from
// the CFG; here the stored span is only clamped where an earlier emission
// already consumed dispatcher blocks, and the sentinels are re-checked when
// clamping shortened the span. Handlers without classification (hand-built
// metadata) are probed once so they keep the previous behavior.
func (d *dctx) finalizerSpan(h tryCatch) (int, bool) {
	end, ok := h.finalizerEnd, h.finalizer
	if !ok {
		if d.cfg.finalizersKnown {
			return 0, false
		}
		end, ok = d.cfg.finalizerSpan(h)
		if !ok {
			return 0, false
		}
	}
	base := max(h.end, h.start+1)
	clamped := false
	if end < base {
		end = base
	}
	for b := base; b < end && b < len(d.cfg.blocks); b++ {
		if d.emitted[b] {
			end = b
			clamped = true
			break
		}
	}
	// A trailing returnundefined is part of the dispatcher, not of the
	// continuation that follows it.
	for end < len(d.cfg.blocks) && returnUndefinedBlock(d.cfg.blocks[end]) {
		end++
	}
	if end > len(d.cfg.blocks) {
		end = len(d.cfg.blocks)
	}
	if end <= h.start {
		return 0, false
	}
	if (clamped || !h.finalizer) && !d.cfg.hasFinallySentinel(h.start, end) {
		return 0, false
	}
	return end, true
}

// tryStartsAt reports whether a protected range begins at block b.
func (c *cfg) tryStartsAt(b int) bool {
	for ti := range c.tries {
		if c.tries[ti].blockStart == b {
			return true
		}
	}
	return false
}

// reachedFromSpan reports whether block b is entered from [lo,hi).
func (c *cfg) reachedFromSpan(lo, hi, b int) bool {
	for _, p := range c.blocks[b].pred {
		if p >= lo && p < hi {
			return true
		}
	}
	return false
}

// finalizerNestedHandler reports whether b is the handler entry of a try
// region nested inside the finalizer span [start,end). Cleanup code can itself
// contain a try/catch (for example closing a descriptor inside finally); its
// handler is reachable only through the exception table, not by normal
// fallthrough, but it is still part of the finalizer dispatcher. A handler of
// an unrelated outer try must not extend the span.
func (c *cfg) finalizerNestedHandler(b, start, end int) bool {
	if _, ok := c.handlerAt[b]; !ok {
		return false
	}
	if c.tryStartsAt(b) {
		return false
	}
	found := false
	for hi := range c.handlers {
		h := c.handlers[hi]
		if h.start != b {
			continue
		}
		found = true
		if h.tryIndex < 0 || h.tryIndex >= len(c.tries) {
			return false
		}
		reg := &c.tries[h.tryIndex]
		if reg.blockEnd <= reg.blockStart || reg.blockStart < start || reg.blockEnd > end {
			return false
		}
	}
	return found
}

func terminalDispatchedBlock(b *block) bool {
	if len(b.insts) == 0 {
		return false
	}
	last := b.insts[len(b.insts)-1]
	if last.Insn == nil {
		return false
	}
	switch baseMnemonic(last.Insn.Mnemonic) {
	case "throw", "return", "returnundefined", "throw.undefinedifhole", "throw.undefinedifholewithname":
		return true
	}
	return false
}

func returnUndefinedBlock(b *block) bool {
	if len(b.insts) == 0 {
		return false
	}
	for _, in := range b.insts {
		if in.Insn == nil {
			return false
		}
	}
	return baseMnemonic(b.insts[len(b.insts)-1].Insn.Mnemonic) == "returnundefined"
}

func returnValueBlock(b *block) bool {
	if len(b.insts) == 0 {
		return false
	}
	last := b.insts[len(b.insts)-1]
	if last.Insn == nil {
		return false
	}
	return baseMnemonic(last.Insn.Mnemonic) == "return"
}

// hasFinallySentinel reports whether [lo,hi) contains the compiler's finally
// dispatcher markers: the hole sentinel, the exception comparison and a
// throw-or-return outcome. Real catch-all handlers do not clear the hole
// register before examining the pending exception.
func (c *cfg) hasFinallySentinel(lo, hi int) bool {
	if lo < 0 || hi > len(c.blocks) || hi <= lo {
		return false
	}
	sawHole, sawNoteq, sawOutcome := false, false, false
	for b := lo; b < hi; b++ {
		for _, in := range c.blocks[b].insts {
			if in.Insn == nil {
				continue
			}
			switch baseMnemonic(in.Insn.Mnemonic) {
			case "ldhole":
				sawHole = true
			case "noteq":
				if sawHole {
					sawNoteq = true
				}
			case "throw", "returnundefined", "return":
				sawOutcome = true
			}
		}
	}
	return sawHole && sawNoteq && sawOutcome
}

// extractFinally emits the finalizer handlers of a region and returns their
// normalized cleanup statements together with the set of catch indexes that
// were consumed. Handlers that are not finally dispatchers stay with the
// regular catch construction.
func (d *dctx) extractFinally(reg *tryRegion, base *env) ([]Stmt, map[int]bool) {
	type pendingFinalizer struct {
		h   tryCatch
		end int
	}
	var finalizers []pendingFinalizer
	for _, h := range reg.catches {
		if !h.finalizer && d.cfg.finalizersKnown {
			// The CFG classifier already rejected this handler, so it does
			// not need another instruction scan.
			continue
		}
		end, ok := d.finalizerSpan(h)
		if !ok {
			continue
		}
		finalizers = append(finalizers, pendingFinalizer{h: h, end: end})
	}
	if len(finalizers) == 0 {
		return nil, nil
	}
	var out []Stmt
	consumed := map[int]bool{}
	for _, f := range finalizers {
		h := f.h
		// Extraction temporarily emits the handler range so the finalizer
		// body can be inspected and normalized. If normalization leaves a
		// label or goto, the handler is shared with surrounding control flow
		// and must stay a regular catch: moving the marker into finally would
		// make its target unreachable or undefined. Restore the complete
		// emission state in that case.
		snap := d.snapshotEmitState()
		d.handled[h.start] = true
		saved := d.env
		d.env = base.clone()
		d.env.acc = varExpr("$exception")
		bodyEnd := d.finalizerBodyEnd(h, f.end)
		body := d.capture(func() {
			d.emitRange(h.start, bodyEnd, nil)
		})
		d.env = saved
		body = stripFinallyList(body)
		body, droppedDecls := stripFinallyDeadLocalsDrop(body, d.finalizerStaleDebugNames(h, f.end))
		for _, name := range droppedDecls {
			if compilerStagingName(name) || strings.HasPrefix(name, "$") {
				continue
			}
			// The declaration was only staged in the finalizer. Let the
			// protected body or entry declarations recreate it in its real
			// scope instead of emitting reads as free identifiers.
			delete(d.decls, name)
			delete(d.declValued, name)
		}
		if finallyBodyHasControlMarkers(body) || finallyBodyHasUnstructured(body) ||
			finallyBodyHasException(body) || finallyBodyHasValueReturn(body) {
			d.restoreEmitState(snap)
			continue
		}
		for b := h.start; b < f.end && b < len(d.cfg.blocks); b++ {
			d.emitted[b] = true
		}
		for i, r := range reg.catches {
			if sameCatch(r, h) {
				consumed[i] = true
			}
		}
		out = append(out, body...)
	}
	if len(out) > 0 && strings.Contains(StmtsToString(out), "$exception") {
		d.need["$exception"] = true
	}
	return out, consumed
}

// finalizerBodyEnd returns the block where the dispatcher's pending-exception
// check begins. That check and its throw outcome are compiler bookkeeping
// stripped from the extracted finally body; the source-level finally clause
// already preserves pending exceptions implicitly. Ending the body before the
// check lets the cleanup completion guard structure normally, even when the
// check's non-throw edge jumps across an intervening catch handler to the
// continuation after the try.
func (d *dctx) finalizerBodyEnd(h tryCatch, end int) int {
	n := len(d.cfg.blocks)
	for b := h.start; b < end && b < n; b++ {
		if d.cfg.blockIsPendingExceptionCheck(b, end) {
			return b
		}
	}
	return end
}

func (c *cfg) blockIsPendingExceptionCheck(b, end int) bool {
	if c == nil || b < 0 || b >= len(c.blocks) {
		return false
	}
	blk := c.blocks[b]
	if len(blk.insts) == 0 {
		return false
	}
	last := blk.insts[len(blk.insts)-1]
	if last.Insn == nil || !last.Insn.Jump || !last.Insn.Cond {
		return false
	}
	sawHole, sawNoteq := false, false
	for _, in := range blk.insts {
		if in.Insn == nil {
			return false
		}
		switch baseMnemonic(in.Insn.Mnemonic) {
		case "ldhole":
			sawHole = true
		case "noteq", "eq":
			if sawHole {
				sawNoteq = true
			}
		}
	}
	if !sawHole || !sawNoteq {
		return false
	}
	// The check branches to a throw block that rethrows the pending exception.
	for _, s := range blk.succ {
		if s < 0 || s >= len(c.blocks) || s >= end {
			continue
		}
		sb := c.blocks[s]
		if len(sb.insts) == 0 {
			continue
		}
		tail := sb.insts[len(sb.insts)-1]
		if tail.Insn != nil && baseMnemonic(tail.Insn.Mnemonic) == "throw" {
			return true
		}
	}
	return false
}

// finallyBodyHasControlMarkers reports whether a normalized finalizer body
// contains an explicit label or goto. Those are continuation markers from the
// surrounding method, not finally cleanup; keeping them inside finally would
// make the corresponding goto target valid only inside the handler.
func finallyBodyHasControlMarkers(stmts []Stmt) bool {
	found := false
	forEachStmt(stmts, func(s Stmt) {
		switch s.(type) {
		case *Label, *Goto:
			found = true
		}
	})
	return found
}

// finallyBodyHasUnstructured reports whether extraction left an unstructured
// catch/jump marker inside the would-be finally body. That means the handler
// range also owns unrelated control flow; keeping it as a catch is safer than
// moving a partial catch into finally.
func finallyBodyHasUnstructured(stmts []Stmt) bool {
	found := false
	forEachStmt(stmts, func(s Stmt) {
		if c, ok := s.(*Comment); ok && strings.HasPrefix(c.Text, "unstructured") {
			found = true
		}
	})
	return found
}

// finallyBodyHasException rejects a would-be finalizer that still references
// a free catch binding. A source-level finally cannot see the outer handler's
// catch parameter, so such a body was a catch/continuation that the dispatcher
// heuristic mistook for cleanup. A nested try/catch inside the cleanup binds
// its own $exception parameter, which is valid finally source and does not
// count as a free reference.
func finallyBodyHasException(stmts []Stmt) bool {
	return finallyFreeException(stmts, map[string]bool{})
}

func finallyFreeException(stmts []Stmt, bound map[string]bool) bool {
	for _, s := range stmts {
		if finallyStmtFreeException(s, bound) {
			return true
		}
	}
	return false
}

func finallyStmtFreeException(s Stmt, bound map[string]bool) bool {
	switch x := s.(type) {
	case *Let:
		return finallyExprFreeException(x.Value, bound)
	case *Assign:
		return finallyExprFreeException(x.Target, bound) || finallyExprFreeException(x.Value, bound)
	case *ExprStmt:
		return finallyExprFreeException(x.Value, bound)
	case *Return:
		return finallyExprFreeException(x.Value, bound)
	case *Throw:
		return finallyExprFreeException(x.Value, bound)
	case *If:
		return finallyExprFreeException(x.Cond, bound) ||
			finallyFreeException(x.Then, bound) || finallyFreeException(x.Else, bound)
	case *While:
		return finallyExprFreeException(x.Cond, bound) || finallyFreeException(x.Body, bound)
	case *DoWhile:
		return finallyFreeException(x.Body, bound) || finallyExprFreeException(x.Cond, bound)
	case *For:
		if finallyFreeException(x.Init, bound) {
			return true
		}
		if finallyExprFreeException(x.Cond, bound) || finallyFreeException(x.Post, bound) {
			return true
		}
		return finallyFreeException(x.Body, bound)
	case *ForOf:
		return finallyExprFreeException(x.Iterable, bound) || finallyFreeException(x.Body, bound)
	case *Switch:
		if finallyExprFreeException(x.Discriminant, bound) {
			return true
		}
		for _, c := range x.Cases {
			if finallyExprFreeException(c.Value, bound) || finallyFreeException(c.Body, bound) {
				return true
			}
		}
	case *Try:
		if finallyFreeException(x.Body, bound) || finallyFreeException(x.Finally, bound) {
			return true
		}
		for _, c := range x.Catches {
			inner := bound
			if c.Param != "" && !bound[c.Param] {
				inner = make(map[string]bool, len(bound)+1)
				maps.Copy(inner, bound)
				inner[c.Param] = true
			}
			if finallyFreeException(c.Body, inner) {
				return true
			}
		}
	}
	return false
}

func finallyExprFreeException(e Expr, bound map[string]bool) bool {
	if e == nil {
		return false
	}
	switch x := e.(type) {
	case *Var:
		return x.Name == "$exception" && !bound[x.Name]
	case *Prop:
		return finallyExprFreeException(x.Obj, bound)
	case *Index:
		return finallyExprFreeException(x.Obj, bound) || finallyExprFreeException(x.Idx, bound)
	case *Call:
		if finallyExprFreeException(x.Callee, bound) {
			return true
		}
		for _, a := range x.Args {
			if finallyExprFreeException(a, bound) {
				return true
			}
		}
	case *New:
		if finallyExprFreeException(x.Callee, bound) {
			return true
		}
		for _, a := range x.Args {
			if finallyExprFreeException(a, bound) {
				return true
			}
		}
	case *Bin:
		return finallyExprFreeException(x.L, bound) || finallyExprFreeException(x.R, bound)
	case *Un:
		return finallyExprFreeException(x.X, bound)
	case *Ternary:
		return finallyExprFreeException(x.Cond, bound) ||
			finallyExprFreeException(x.Then, bound) || finallyExprFreeException(x.Else, bound)
	case *ObjectLit:
		for _, f := range x.Fields {
			if finallyExprFreeException(f.Value, bound) {
				return true
			}
		}
	case *ArrayLit:
		for _, el := range x.Elems {
			if finallyExprFreeException(el, bound) {
				return true
			}
		}
	case *Await:
		return finallyExprFreeException(x.X, bound)
	case *Cast:
		return finallyExprFreeException(x.X, bound)
	case *ProtocolExpr:
		return finallyExprFreeException(x.Target, bound)
	case *Arrow:
		inner := bound
		if len(x.Params) > 0 {
			inner = make(map[string]bool, len(bound)+len(x.Params))
			maps.Copy(inner, bound)
			for _, p := range x.Params {
				inner[p] = true
			}
		}
		if finallyExprFreeException(x.Result, inner) {
			return true
		}
		return finallyFreeException(x.Body, inner)
	}
	return false
}

// finallyBodyHasValueReturn rejects a finalizer that returns a value. The
// compiler's completion dispatcher returns only undefined; a value return means
// the handler also owns a real catch/continuation path.
func finallyBodyHasValueReturn(stmts []Stmt) bool {
	found := false
	forEachStmt(stmts, func(s Stmt) {
		if r, ok := s.(*Return); ok && r.Value != nil && !undefinedConst(r.Value) {
			found = true
		}
	})
	return found
}

// finalizerStaleDebugNames returns source debug local names whose live ranges
// lie entirely outside the finalizer handler span. The compiler reuses those
// registers as dispatcher completion scratch even though the debug info no
// longer has the local active. Branch materialization can otherwise name pure
// staging writebacks after the closed local (for example "f = $acc5"), which
// leaks an undeclared accumulator or creates a bogus source assignment.
func (d *dctx) finalizerStaleDebugNames(h tryCatch, end int) map[string]bool {
	if d == nil || d.debug == nil || d.cfg == nil || h.start < 0 || h.start >= len(d.cfg.blocks) {
		return nil
	}
	last := end - 1
	if last >= len(d.cfg.blocks) {
		last = len(d.cfg.blocks) - 1
	}
	if last < h.start {
		last = h.start
	}
	lo := d.cfg.blocks[h.start].start
	hi := d.cfg.blocks[last].end
	live := map[string]bool{}
	for _, ranges := range d.debug.ranges {
		for _, rg := range ranges {
			endPC := int(rg.end)
			if rg.end == 0 {
				endPC = int(^uint32(0))
			}
			if int(rg.start) < hi && endPC > lo {
				live[rg.name] = true
			}
		}
	}
	stale := map[string]bool{}
	for _, loc := range d.debug.byReg {
		if loc.name != "" && !live[loc.name] {
			stale[loc.name] = true
		}
	}
	if len(stale) == 0 {
		return nil
	}
	return stale
}

// stripFinallyDeadLocals removes pure dispatcher staging statements that were
// named after closed debug locals or compiler registers/accumulators. A
// side-effecting value is kept as a bare expression so cleanup calls survive.
func stripFinallyDeadLocals(stmts []Stmt, stale map[string]bool) []Stmt {
	out, _ := stripFinallyDeadLocalsDrop(stmts, stale)
	return out
}

func stripFinallyDeadLocalsDrop(stmts []Stmt, stale map[string]bool) ([]Stmt, []string) {
	drop := func(name string) bool {
		return compilerStagingName(name) || stale[name]
	}
	// A finalizer dispatcher can contain live lowering temporaries (for
	// example the promise argument of an await: let $t2 = call(); await $t2).
	// Only staging that no surviving statement reads may be removed; otherwise
	// dropping the declaration would leave an undefined temporary behind.
	reads := finallyLiveReadCounts(stmts, drop)
	return stripFinallyDeadLocalsWith(stmts, stale, reads)
}

func stripFinallyDeadLocalsWith(stmts []Stmt, stale map[string]bool, reads map[string]int) ([]Stmt, []string) {
	var dropped []string
	out := make([]Stmt, 0, len(stmts))
	for _, s := range stmts {
		switch x := s.(type) {
		case *Let:
			if compilerStagingName(x.Name) {
				if reads[x.Name] == 0 {
					if x.Value == nil || pureExpr(x.Value) {
						continue
					}
					out = append(out, &ExprStmt{Value: x.Value})
					continue
				}
				out = append(out, x)
				continue
			}
			if stale[x.Name] {
				if reads[x.Name] == 0 {
					dropped = append(dropped, x.Name)
					if x.Value != nil && !pureExpr(x.Value) {
						out = append(out, &ExprStmt{Value: x.Value})
					}
					continue
				}
				out = append(out, x)
				continue
			}
			out = append(out, x)
		case *Assign:
			if v, ok := x.Target.(*Var); ok && compilerStagingName(v.Name) {
				if reads[v.Name] == 0 {
					if x.Value == nil || pureExpr(x.Value) {
						continue
					}
					out = append(out, &ExprStmt{Value: x.Value})
					continue
				}
				out = append(out, x)
				continue
			}
			if v, ok := x.Target.(*Var); ok && stale[v.Name] {
				if reads[v.Name] == 0 {
					if x.Value != nil && !pureExpr(x.Value) {
						out = append(out, &ExprStmt{Value: x.Value})
					}
					continue
				}
				out = append(out, x)
				continue
			}
			out = append(out, x)
		case *If:
			x.Then, dropped = mergeDroppedDecls(x.Then, stale, reads, dropped)
			x.Else, dropped = mergeDroppedDecls(x.Else, stale, reads, dropped)
			out = append(out, x)
		case *Try:
			x.Body, dropped = mergeDroppedDecls(x.Body, stale, reads, dropped)
			x.Catches = append([]Catch(nil), x.Catches...)
			for i := range x.Catches {
				x.Catches[i].Body, dropped = mergeDroppedDecls(x.Catches[i].Body, stale, reads, dropped)
			}
			x.Finally, dropped = mergeDroppedDecls(x.Finally, stale, reads, dropped)
			out = append(out, x)
		case *While:
			x.Body, dropped = mergeDroppedDecls(x.Body, stale, reads, dropped)
			out = append(out, x)
		case *DoWhile:
			x.Body, dropped = mergeDroppedDecls(x.Body, stale, reads, dropped)
			out = append(out, x)
		case *For:
			x.Init, dropped = mergeDroppedDecls(x.Init, stale, reads, dropped)
			x.Post, dropped = mergeDroppedDecls(x.Post, stale, reads, dropped)
			x.Body, dropped = mergeDroppedDecls(x.Body, stale, reads, dropped)
			out = append(out, x)
		case *ForOf:
			x.Body, dropped = mergeDroppedDecls(x.Body, stale, reads, dropped)
			out = append(out, x)
		case *Switch:
			x.Cases = append([]SwitchCase(nil), x.Cases...)
			for i := range x.Cases {
				x.Cases[i].Body, dropped = mergeDroppedDecls(x.Cases[i].Body, stale, reads, dropped)
			}
			out = append(out, x)
		default:
			out = append(out, s)
		}
	}
	return out, dropped
}

// finallyLiveReadCounts computes the reads of statements that survive the
// staging filter. A pure droppable store is only kept, and its reads only
// counted, when its target is itself read by a surviving statement; this
// fixed point lets chains like "$acc = check; temp = $acc; cleanup()" shed
// the dead completion staging without dropping live lowering temporaries.
func finallyLiveReadCounts(stmts []Stmt, drop func(string) bool) map[string]int {
	var live map[string]int
	for {
		next := map[string]int{}
		finallyStagingReadCountsLive(stmts, drop, live, next)
		if equalReadCounts(live, next) {
			return next
		}
		live = next
	}
}

func equalReadCounts(a, b map[string]int) bool {
	if len(a) != len(b) {
		return false
	}
	for k, v := range a {
		if b[k] != v {
			return false
		}
	}
	return true
}

// finallyStagingReadCounts counts reads without target liveness pruning.
func finallyStagingReadCounts(stmts []Stmt, drop func(string) bool, out map[string]int) {
	finallyStagingReadCountsLive(stmts, drop, nil, out)
}

// finallyStagingReadCountsLive counts reads that survive the staging filter.
// A pure droppable store contributes its reads only when the target is live;
// effectful stores keep their side effect as a bare expression, so their
// reads always survive.
func finallyStagingReadCountsLive(stmts []Stmt, drop func(string) bool, live map[string]int, out map[string]int) {
	for _, s := range stmts {
		switch x := s.(type) {
		case *Let:
			if drop(x.Name) && (x.Value == nil || pureExpr(x.Value)) {
				if live[x.Name] > 0 {
					catchExprReadCounts(x.Value, out)
				}
				continue
			}
			catchExprReadCounts(x.Value, out)
		case *Assign:
			if v, ok := x.Target.(*Var); ok {
				if drop(v.Name) && (x.Value == nil || pureExpr(x.Value)) {
					if live[v.Name] > 0 {
						catchExprReadCounts(x.Value, out)
					}
					continue
				}
				catchExprReadCounts(x.Value, out)
				continue
			}
			catchExprReadCounts(x.Target, out)
			catchExprReadCounts(x.Value, out)
		case *ExprStmt:
			catchExprReadCounts(x.Value, out)
		case *Return:
			catchExprReadCounts(x.Value, out)
		case *Throw:
			catchExprReadCounts(x.Value, out)
		case *If:
			catchExprReadCounts(x.Cond, out)
			finallyStagingReadCountsLive(x.Then, drop, live, out)
			finallyStagingReadCountsLive(x.Else, drop, live, out)
		case *While:
			catchExprReadCounts(x.Cond, out)
			finallyStagingReadCountsLive(x.Body, drop, live, out)
		case *DoWhile:
			finallyStagingReadCountsLive(x.Body, drop, live, out)
			catchExprReadCounts(x.Cond, out)
		case *For:
			finallyStagingReadCountsLive(x.Init, drop, live, out)
			catchExprReadCounts(x.Cond, out)
			finallyStagingReadCountsLive(x.Post, drop, live, out)
			finallyStagingReadCountsLive(x.Body, drop, live, out)
		case *ForOf:
			catchExprReadCounts(x.Iterable, out)
			finallyStagingReadCountsLive(x.Body, drop, live, out)
		case *Switch:
			catchExprReadCounts(x.Discriminant, out)
			for _, c := range x.Cases {
				catchExprReadCounts(c.Value, out)
				finallyStagingReadCountsLive(c.Body, drop, live, out)
			}
		case *Try:
			finallyStagingReadCountsLive(x.Body, drop, live, out)
			for _, c := range x.Catches {
				finallyStagingReadCountsLive(c.Body, drop, live, out)
			}
			finallyStagingReadCountsLive(x.Finally, drop, live, out)
		}
	}
}

func mergeDroppedDecls(stmts []Stmt, stale map[string]bool, reads map[string]int, dst []string) ([]Stmt, []string) {
	out, more := stripFinallyDeadLocalsWith(stmts, stale, reads)
	return out, append(dst, more...)
}

// stripFinallyList removes the compiler's finally bookkeeping from the
// statements emitted for a finalizer handler. Only the shapes that the
// dispatcher is known to produce are removed; everything else is preserved so
// real cleanup code is never dropped.
func stripFinallyList(stmts []Stmt) []Stmt {
	// Unfold the completion check and drop the pending-exception rethrow
	// guard first: their conditions are the only readers of the accumulator
	// temporary, so the stores that remain afterwards are dispatcher
	// bookkeeping.
	stmts = stripFinallyWrappers(stmts, map[string]bool{})
	stmts = stripFinallyCompletionCopies(stmts)
	return stripFinallyAssigns(stmts)
}

// stripFinallyCompletionCopies removes pure completion-result copies such as
// "option = $acc6" where $acc6 currently holds the dispatcher's tautological
// completion check and the target local is never read in the finalizer. A
// live target keeps its store (and the accumulator stays live) so real values
// are never dropped.
func stripFinallyCompletionCopies(stmts []Stmt) []Stmt {
	reads := map[string]int{}
	for _, s := range stmts {
		catchReadCounts(s, reads)
	}
	return stripFinallyCompletionCopyList(stmts, map[string]bool{}, reads)
}

func stripFinallyCompletionCopyList(stmts []Stmt, taut map[string]bool, reads map[string]int) []Stmt {
	out := make([]Stmt, 0, len(stmts))
	for _, s := range stmts {
		switch x := s.(type) {
		case *Let:
			if v, ok := finallyCompletionValue(x.Value, taut); ok {
				if !compilerStagingName(x.Name) && !isAccumulatorName(x.Name) && reads[x.Name] == 0 {
					delete(taut, x.Name)
					continue
				}
				taut[x.Name] = v
				out = append(out, x)
				continue
			}
			delete(taut, x.Name)
			out = append(out, x)
		case *Assign:
			if tv, ok := x.Target.(*Var); ok {
				if v, ok := finallyCompletionValue(x.Value, taut); ok {
					if !compilerStagingName(tv.Name) && !isAccumulatorName(tv.Name) && reads[tv.Name] == 0 {
						delete(taut, tv.Name)
						continue
					}
					taut[tv.Name] = v
					out = append(out, x)
					continue
				}
				delete(taut, tv.Name)
			}
			out = append(out, x)
		case *If:
			x.Then = stripFinallyCompletionCopyList(x.Then, maps.Clone(taut), reads)
			x.Else = stripFinallyCompletionCopyList(x.Else, maps.Clone(taut), reads)
			out = append(out, x)
		case *While:
			x.Body = stripFinallyCompletionCopyList(x.Body, maps.Clone(taut), reads)
			out = append(out, x)
		case *DoWhile:
			x.Body = stripFinallyCompletionCopyList(x.Body, maps.Clone(taut), reads)
			out = append(out, x)
		case *For:
			x.Init = stripFinallyCompletionCopyList(x.Init, maps.Clone(taut), reads)
			x.Post = stripFinallyCompletionCopyList(x.Post, maps.Clone(taut), reads)
			x.Body = stripFinallyCompletionCopyList(x.Body, maps.Clone(taut), reads)
			out = append(out, x)
		case *ForOf:
			x.Body = stripFinallyCompletionCopyList(x.Body, maps.Clone(taut), reads)
			out = append(out, x)
		case *Switch:
			x.Cases = append([]SwitchCase(nil), x.Cases...)
			for i := range x.Cases {
				x.Cases[i].Body = stripFinallyCompletionCopyList(x.Cases[i].Body, maps.Clone(taut), reads)
			}
			out = append(out, x)
		case *Try:
			x.Body = stripFinallyCompletionCopyList(x.Body, maps.Clone(taut), reads)
			x.Catches = append([]Catch(nil), x.Catches...)
			for i := range x.Catches {
				x.Catches[i].Body = stripFinallyCompletionCopyList(x.Catches[i].Body, maps.Clone(taut), reads)
			}
			x.Finally = stripFinallyCompletionCopyList(x.Finally, maps.Clone(taut), reads)
			out = append(out, x)
		default:
			out = append(out, s)
		}
	}
	return out
}

// finallyCompletionValue reports whether e is exactly a compiler completion
// check: an undefined comparison or a variable currently carrying one.
func finallyCompletionValue(e Expr, taut map[string]bool) (bool, bool) {
	if e == nil {
		return false, false
	}
	if v, ok := e.(*Var); ok {
		if val, ok := taut[v.Name]; ok {
			return val, true
		}
		return false, false
	}
	if u, ok := e.(*Un); ok && (u.Op == "!" || u.Op == "!!") {
		if v, ok := finallyCompletionValue(u.X, taut); ok {
			if u.Op == "!" {
				return !v, true
			}
			return v, true
		}
	}
	if b, ok := e.(*Bin); ok {
		switch b.Op {
		case "==", "===", "!=", "!==":
			if undefinedConst(b.L) && undefinedConst(b.R) {
				return b.Op == "==" || b.Op == "===", true
			}
		}
	}
	return false, false
}

// stripFinallyWrappers unfolds the tautological completion test and drops the
// pending-exception rethrow guard. Tautology temporaries are tracked so an
// "if ($accN)" wrapper is recognized even when the comparison was stored in a
// local first.
func stripFinallyWrappers(stmts []Stmt, tautologyVars map[string]bool) []Stmt {
	out := make([]Stmt, 0, len(stmts))
	for _, s := range stmts {
		switch x := s.(type) {
		case *If:
			if v, ok := finallyConstCond(x.Cond, tautologyVars); ok {
				branch := x.Then
				if !v {
					branch = x.Else
				}
				out = append(out, stripFinallyWrappers(branch, tautologyVars)...)
				continue
			}
			if exceptionRethrowGuard(x) {
				continue
			}
			x.Then = stripFinallyWrappers(x.Then, tautologyVars)
			x.Else = stripFinallyWrappers(x.Else, tautologyVars)
			out = append(out, x)
		case *Let:
			if v, ok := finallyConstCond(x.Value, tautologyVars); ok && v {
				tautologyVars[x.Name] = true
			}
			out = append(out, x)
		case *Try:
			x.Body = stripFinallyWrappers(x.Body, tautologyVars)
			x.Finally = stripFinallyWrappers(x.Finally, tautologyVars)
			for i := range x.Catches {
				x.Catches[i].Body = stripFinallyWrappers(x.Catches[i].Body, tautologyVars)
			}
			out = append(out, x)
		default:
			out = append(out, s)
		}
	}
	return out
}

// stripFinallyAssigns drops accumulator stores that only fed the removed
// dispatcher checks. A store whose value has side effects is kept as a bare
// expression so cleanup calls survive, and the trailing return of the
// dispatcher is removed.
func stripFinallyAssigns(stmts []Stmt) []Stmt {
	accUses := map[string]int{}
	finallyStagingReadCounts(stmts, func(string) bool { return false }, accUses)
	out := stripFinallyAssignsWith(stmts, accUses)
	for len(out) > 0 {
		r, ok := out[len(out)-1].(*Return)
		if !ok || !discardableFinallyReturn(r) {
			break
		}
		out = out[:len(out)-1]
	}
	return out
}

func stripFinallyAssignsWith(stmts []Stmt, accUses map[string]int) []Stmt {
	out := make([]Stmt, 0, len(stmts))
	for _, s := range stmts {
		switch x := s.(type) {
		case *If:
			x.Then = stripFinallyAssignsWith(x.Then, accUses)
			x.Else = stripFinallyAssignsWith(x.Else, accUses)
			out = append(out, x)
		case *Let:
			if isAccumulatorName(x.Name) && accUses[x.Name] == 0 {
				if x.Value != nil && !pureExpr(x.Value) {
					out = append(out, &ExprStmt{Value: x.Value})
				}
				continue
			}
			out = append(out, x)
		case *Assign:
			if name, ok := accumulatorTarget(x.Target); ok && accUses[name] == 0 {
				if x.Value != nil && !pureExpr(x.Value) {
					out = append(out, &ExprStmt{Value: x.Value})
				}
				continue
			}
			out = append(out, x)
		case *Try:
			x.Body = stripFinallyAssignsWith(x.Body, accUses)
			x.Finally = stripFinallyAssignsWith(x.Finally, accUses)
			for i := range x.Catches {
				x.Catches[i].Body = stripFinallyAssignsWith(x.Catches[i].Body, accUses)
			}
			out = append(out, x)
		default:
			out = append(out, s)
		}
	}
	return out
}

func isAccumulatorName(name string) bool {
	return strings.HasPrefix(name, "$acc")
}

func accumulatorTarget(e Expr) (string, bool) {
	v, ok := e.(*Var)
	if !ok || !isAccumulatorName(v.Name) {
		return "", false
	}
	return v.Name, true
}

// finallyConstCond evaluates the constant conditions that the dispatcher's
// completion check folds into literal comparisons, either directly or through
// an accumulator temporary. It recognizes both tautologies
// (undefined == undefined, !false) and contradictions (undefined != undefined
// and false), which arise when the pending-exception sentinel collapses to
// undefined. Runtime-dependent conditions return ok=false.
func finallyConstCond(e Expr, vars map[string]bool) (bool, bool) {
	if e == nil {
		return false, false
	}
	if v, ok := boolConstExpr(e); ok {
		return v, true
	}
	if v, ok := e.(*Var); ok && vars[v.Name] {
		return true, true
	}
	if u, ok := e.(*Un); ok && (u.Op == "!" || u.Op == "!!") {
		if v, ok := finallyConstCond(u.X, vars); ok {
			if u.Op == "!" {
				return !v, true
			}
			return v, true
		}
	}
	if b, ok := e.(*Bin); ok {
		switch b.Op {
		case "==", "===", "!=", "!==":
			if undefinedConst(b.L) && undefinedConst(b.R) {
				return b.Op == "==" || b.Op == "===", true
			}
		}
	}
	return false, false
}

func undefinedConst(e Expr) bool {
	c, ok := e.(*Const)
	return ok && c.Text == "undefined"
}

// exceptionRethrowGuard matches the dispatcher's "if ($exception != undefined)
// throw $exception;" tail. The throw is what preserves the pending exception;
// it is not user cleanup.
func exceptionRethrowGuard(x *If) bool {
	if len(x.Else) != 0 || len(x.Then) != 1 {
		return false
	}
	th, ok := x.Then[0].(*Throw)
	if !ok {
		return false
	}
	b, ok := x.Cond.(*Bin)
	if !ok || (b.Op != "!=" && b.Op != "!==") {
		return false
	}
	// The bytecode computes input0 != acc, so the compiler can materialize
	// the hole on either side of the comparison ($exception != undefined or
	// undefined != $exception).
	exceptionSide := func(e Expr) bool {
		v, ok := e.(*Var)
		return ok && v.Name == "$exception"
	}
	if !((exceptionSide(b.L) && undefinedConst(b.R)) ||
		(undefinedConst(b.L) && exceptionSide(b.R))) {
		return false
	}
	vv, ok := th.Value.(*Var)
	return ok && vv.Name == "$exception"
}

func discardableFinallyReturn(r *Return) bool {
	return r.Value == nil || undefinedConst(r.Value)
}

// dropDuplicateFinally removes a trailing copy of the finalizer body from a
// protected body or catch body. The compiler sometimes leaves the cleanup
// inline on the normal path as well as in the dispatcher. Comparison is by
// normalized source and treats an assignment to a compiler temporary and the
// bare value expression as the same statement, because the duplicate copy may
// be wrapped in a temp-let around a call.
func dropDuplicateFinally(stmts, finally []Stmt) []Stmt {
	finally = finallyProjection(finally)
	if len(finally) == 0 {
		return stmts
	}
	// Nested lists are always visited even when this list is shorter than the
	// finalizer: an outer finally region commonly wraps a single nested try
	// whose body and catches contain the inlined cleanup copies.
	for _, s := range stmts {
		dropDuplicateFinallyNested(s, finally)
	}
	if len(stmts) < len(finally) {
		return stmts
	}
	// The compiler also inlines the cleanup before an early exit that leaves
	// the protected range, so a copy immediately before a return or throw is
	// equally redundant once the finally clause exists.
	if n := len(stmts); n > len(finally) && finallyTerminator(stmts[n-1]) {
		off := n - 1 - len(finally)
		if finallyCopyAt(stmts, off, finally) {
			return append(stmts[:off:off], stmts[off+len(finally):]...)
		}
	}
	if off := len(stmts) - len(finally); finallyCopyAt(stmts, off, finally) {
		return stmts[:off]
	}
	return stmts
}

// dropDuplicateFinallyNested applies the trailing-copy removal inside the
// statement lists that belong to s. Try bodies are included because an outer
// finally is commonly inlined into the nested try that it protects.
func dropDuplicateFinallyNested(s Stmt, finally []Stmt) {
	switch x := s.(type) {
	case *If:
		x.Then = dropDuplicateFinally(x.Then, finally)
		x.Else = dropDuplicateFinally(x.Else, finally)
	case *While:
		x.Body = dropDuplicateFinally(x.Body, finally)
	case *DoWhile:
		x.Body = dropDuplicateFinally(x.Body, finally)
	case *For:
		x.Init = dropDuplicateFinally(x.Init, finally)
		x.Post = dropDuplicateFinally(x.Post, finally)
		x.Body = dropDuplicateFinally(x.Body, finally)
	case *ForOf:
		x.Body = dropDuplicateFinally(x.Body, finally)
	case *Switch:
		for i := range x.Cases {
			x.Cases[i].Body = dropDuplicateFinally(x.Cases[i].Body, finally)
		}
	case *Try:
		if len(x.Finally) > 0 {
			// A nested try with its own finalizer already accounts for its
			// cleanup; the copies inside it are not ours to remove.
			break
		}
		x.Body = dropDuplicateFinally(x.Body, finally)
		for i := range x.Catches {
			x.Catches[i].Body = dropDuplicateFinally(x.Catches[i].Body, finally)
		}
	}
}

// finallyProjection narrows the extracted finalizer to the user cleanup
// sequence that the compiler also inlines into protected exit paths. Register
// completion bookkeeping can leave pure declarations/assignments around the
// user finally body (and debug-name recovery may spell those registers with
// source local names), so pure staging at the edges is ignored when matching.
// When the finalizer contains no effectful statement the full projection is
// kept, preserving the existing pure-assignment behavior.
func finallyProjection(stmts []Stmt) []Stmt {
	ess := finallyEssential(stmts)
	first, last := -1, -1
	for i, s := range ess {
		if finallyStagingStmt(s) {
			continue
		}
		if first < 0 {
			first = i
		}
		last = i
	}
	if first < 0 {
		return ess
	}
	return ess[first : last+1]
}

// finallyStagingStmt reports whether s is a pure local declaration or
// assignment used for completion-value staging rather than cleanup. Calls and
// other effectful statements are always kept.
func finallyStagingStmt(s Stmt) bool {
	switch x := s.(type) {
	case *Let:
		return x.Value == nil || pureExpr(x.Value)
	case *Assign:
		if _, ok := x.Target.(*Var); !ok {
			return false
		}
		return x.Value == nil || pureExpr(x.Value)
	}
	return false
}

// finallyEssential projects the extracted finalizer onto its user-visible
// statements. The dispatcher's register shuffling is a pure staging store
// that the general cleanup passes remove later; comparing it against the
// inlined copies would hide the duplicate cleanup call.
func finallyEssential(stmts []Stmt) []Stmt {
	out := make([]Stmt, 0, len(stmts))
	for _, s := range stmts {
		switch x := s.(type) {
		case *Let:
			if compilerStagingName(x.Name) && (x.Value == nil || pureExpr(x.Value)) {
				continue
			}
			out = append(out, x)
		case *Assign:
			if v, ok := x.Target.(*Var); ok && compilerStagingName(v.Name) && (x.Value == nil || pureExpr(x.Value)) {
				continue
			}
			out = append(out, x)
		case *If:
			cp := *x
			cp.Then = finallyEssential(x.Then)
			cp.Else = finallyEssential(x.Else)
			out = append(out, &cp)
		case *Try:
			cp := *x
			cp.Body = finallyEssential(x.Body)
			cp.Finally = finallyEssential(x.Finally)
			cp.Catches = append([]Catch(nil), x.Catches...)
			for i := range cp.Catches {
				cp.Catches[i].Body = finallyEssential(cp.Catches[i].Body)
			}
			out = append(out, &cp)
		default:
			out = append(out, s)
		}
	}
	return out
}

func compilerStagingName(name string) bool {
	return isCompilerTempName(name) || isRegisterName(name)
}

func isRegisterName(name string) bool {
	if len(name) < 2 || name[0] != 'v' {
		return false
	}
	for i := 1; i < len(name); i++ {
		if name[i] < '0' || name[i] > '9' {
			return false
		}
	}
	return true
}

func finallyCopyAt(stmts []Stmt, off int, finally []Stmt) bool {
	if off < 0 || off+len(finally) > len(stmts) {
		return false
	}
	for i := range finally {
		if finallyStmtKey(stmts[off+i]) != finallyStmtKey(finally[i]) {
			return false
		}
	}
	return true
}

// finallyTerminator reports whether s ends the surrounding statement list, so
// cleanup inlined right before it is redundant under a finally clause.
func finallyTerminator(s Stmt) bool {
	switch s.(type) {
	case *Return, *Throw, *Break, *Continue:
		return true
	}
	return false
}

func finallyStmtKey(s Stmt) string {
	switch x := s.(type) {
	case *Let:
		if x.Value != nil && isCompilerTempName(x.Name) {
			s = &ExprStmt{Value: x.Value}
		}
	case *Assign:
		if v, ok := x.Target.(*Var); ok && x.Value != nil && isCompilerTempName(v.Name) {
			s = &ExprStmt{Value: x.Value}
		}
	}
	return normalizeTempNames(StmtsToString([]Stmt{s}))
}

func isCompilerTempName(name string) bool {
	return strings.HasPrefix(name, "$t") || strings.HasPrefix(name, "$acc")
}

// normalizeTempNames replaces compiler-generated temp names with a placeholder
// so copies emitted in different contexts compare equal.
func normalizeTempNames(s string) string {
	var b strings.Builder
	for i := 0; i < len(s); {
		if s[i] == '$' && i+1 < len(s) {
			j := i + 1
			switch {
			case strings.HasPrefix(s[i:], "$acc"):
				j = i + len("$acc")
			case strings.HasPrefix(s[i:], "$t"):
				j = i + len("$t")
			default:
				b.WriteByte(s[i])
				i++
				continue
			}
			k := j
			for k < len(s) && s[k] >= '0' && s[k] <= '9' {
				k++
			}
			if k > j {
				b.WriteString("$tmp")
				i = k
				continue
			}
			b.WriteByte(s[i])
			i++
			continue
		}
		b.WriteByte(s[i])
		i++
	}
	return strings.Join(strings.Fields(b.String()), " ")
}
