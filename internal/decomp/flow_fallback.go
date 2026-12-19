package decomp

import (
	"fmt"
	"slices"
	"sort"
	"strconv"
	"strings"
)

// labeledBreak and labeledContinue express a jump that leaves a nested loop for
// an enclosing loop. They keep structured semantics instead of degrading to a
// label plus goto when the enclosing loop is already known.
type labeledBreak struct{ Label string }

func (s *labeledBreak) writeStmt(b *strings.Builder, indent int) {
	writeIndent(b, indent)
	b.WriteString("break ")
	b.WriteString(s.Label)
	b.WriteString(";\n")
}

type labeledContinue struct{ Label string }

func (s *labeledContinue) writeStmt(b *strings.Builder, indent int) {
	writeIndent(b, indent)
	b.WriteString("continue ")
	b.WriteString(s.Label)
	b.WriteString(";\n")
}

// This file implements the explicit fallback for control flow the structured
// emitter cannot express: labeled blocks, explicit gotos, and a coverage pass
// that emits every reachable block exactly once. The fallback keeps the
// original control flow auditable; it is not meant to be compilable ArkTS.

// blockLabel is the pseudo-ArkTS label of a CFG block. Deriving the name from
// the block index keeps labels, gotos, and diagnostics in sync.
func blockLabel(index int) string { return fmt.Sprintf("$L%d", index) }

// markJumpTarget records that the current pass jumps to block index and
// returns its label name. Recording the target lets the block print its label
// even when the jump is discovered after the block was emitted (backward
// edges), because the next emission pass pre-seeds d.labels from this set.
func (d *dctx) markJumpTarget(index int) string {
	if index < 0 || index >= len(d.cfg.blocks) {
		return ""
	}
	if d.jumpLabels == nil {
		d.jumpLabels = map[int]bool{}
	}
	d.jumpLabels[index] = true
	return blockLabel(index)
}

// needsLabel reports whether block index prints a label: it is a jump target
// discovered in this pass or one pre-seeded from a previous pass.
func (d *dctx) needsLabel(index int) bool {
	return d.jumpLabels[index] || d.labels[index]
}

// gotoStmt returns an explicit jump to block target. A target that is not a
// block cannot be expressed and degrades to a diagnostic comment.
func (d *dctx) gotoStmt(target int) Stmt {
	if name := d.markJumpTarget(target); name != "" {
		return &Goto{Name: name}
	}
	return &Comment{Text: fmt.Sprintf("bad jump target %d", target)}
}

// emitLabel prints the label of block index when it is a jump target or when
// note is non-empty (the coverage entry marker). A label is defined at most
// once per method: a shared catch handler is re-emitted for every clause, and
// a second definition would make the goto target ambiguous. When the first
// definition was emitted into a statement buffer that was later discarded,
// missingLabels/fixupLabels restore a definition so every goto still resolves.
func (d *dctx) emitLabel(index int, note string) {
	if note == "" && !d.needsLabel(index) {
		return
	}
	if d.suppressLabels[index] {
		return
	}
	name := blockLabel(index)
	if d.definedLabels == nil {
		d.definedLabels = map[string]bool{}
	}
	if d.definedLabels[name] {
		return
	}
	d.definedLabels[name] = true
	d.emit(&Label{Name: name, Note: note})
}

// remainingBlocks returns, in source order, the reachable blocks that no
// emission pass has claimed yet. It is the coverage invariant exposed as data:
// an empty result means every reachable block was emitted exactly once.
func (d *dctx) remainingBlocks() []int {
	var out []int
	for i := range d.cfg.blocks {
		if d.cfg.reachable[i] && !d.emitted[i] {
			out = append(out, i)
		}
	}
	return out
}

// emitRegionFallback is the region-tree driven fallback. Every opaque region
// the structured rebuild could not express contributes its unemitted reachable
// blocks in source order: each gets a unique label, and its successors are
// expressed with explicit gotos, so reachable code is never silently dropped.
// Blocks the structured walk already emitted are left alone, which keeps the
// pass idempotent with emitCoverage; the coverage pass remains the safety net
// for any block no region owns.
//
// The diagnostic note names the opaque range only on the first block the region
// actually contributes. A region whose blocks were all structured emits
// nothing, so a fully structured method gains no fallback markers.
func (d *dctx) emitRegionFallback() {
	if d.regions == nil {
		return
	}
	n := len(d.cfg.blocks)
	for _, r := range d.regions.opaqueRegions() {
		pending := d.regionPendingBlocks(r, n)
		hi := r.hi
		if hi <= 0 || hi > n {
			hi = n
		}
		noted := false
		for _, i := range pending {
			if d.emitted[i] {
				// A loop emitted from an earlier block of this region may have
				// claimed this one; changing blocks twice would duplicate code.
				continue
			}
			note := ""
			if !noted {
				note = regionFallbackNote(pending)
				noted = true
			}
			d.emitFallbackBlock(i, hi, note)
		}
	}
}

// regionPendingBlocks returns the reachable blocks an opaque region owns that
// the structured walk has not emitted, in source order. The region's block
// list is its ownership record; a region built from a bare range falls back to
// [lo,hi).
func (d *dctx) regionPendingBlocks(r *region, n int) []int {
	if r == nil {
		return nil
	}
	var out []int
	add := func(i int) {
		if i < 0 || i >= n || !d.cfg.reachable[i] || d.emitted[i] {
			return
		}
		out = append(out, i)
	}
	if len(r.blocks) == 0 {
		for i := max(r.lo, 0); i < min(r.hi, n); i++ {
			add(i)
		}
		return out
	}
	for _, i := range r.blocks {
		add(i)
	}
	return out
}

// regionFallbackNote describes the span an opaque region contributes. One note
// per region is enough: the individual blocks are visible as labeled entries,
// and a note on every block would bury the reconstructed code.
func regionFallbackNote(blocks []int) string {
	if len(blocks) == 1 {
		return fmt.Sprintf("unstructured region block %d", blocks[0])
	}
	return fmt.Sprintf("unstructured region blocks %d-%d", blocks[0], blocks[len(blocks)-1])
}

// emitFallbackBlock emits one reachable block the structured walk did not
// claim. A block that starts a loop ending at or before hi is emitted as a
// structured loop, so a coarse fallback region degrades to the linear coverage
// behaviour instead of flattening loops; everything else is emitted flat with
// explicit edges. note is attached to the block's label.
func (d *dctx) emitFallbackBlock(i, hi int, note string) {
	d.markJumpTarget(i)
	d.emitLabel(i, note)
	if l := d.cfg.loops[i]; l != nil && l.header == i && l.end > i && l.end <= hi {
		d.emitLoop(l)
		return
	}
	d.emitFlatBlock(i)
}

// emitCoverage emits every reachable block the structured walk left out. Each
// block gets an explicit label and entry marker, and its successors are
// expressed with gotos, so reachable code is never silently dropped.
func (d *dctx) emitCoverage() {
	n := len(d.cfg.blocks)
	for _, i := range d.remainingBlocks() {
		d.emitFallbackBlock(i, n, "unstructured entry")
	}
}

// emitFlatBlock emits one basic block without surrounding structure: the
// block body followed by explicit edges for every successor that is not the
// next block in the coverage scan.
func (d *dctx) emitFlatBlock(i int) {
	defer d.restoreGeneratorRegWrites()
	b := d.cfg.blocks[i]
	last := b.insts[len(b.insts)-1]
	d.emitted[i] = true
	if last.Insn != nil && last.Insn.Jump && last.Insn.Cond {
		d.emitBlock(b, true)
		cond := d.branchCond(&last)
		t := d.cfg.blockAtOffset(last.Target)
		if t < 0 {
			d.emit(&Comment{Text: fmt.Sprintf("bad jump target %d", last.Target)})
		} else if normal, _, ok := d.tryGeneratorResumeGuard(i, cond, t, i+1); ok {
			if normal == i+1 {
				d.emitFallthrough(i)
			} else if normal >= 0 {
				d.emit(d.gotoStmt(normal))
			}
			return
		} else {
			d.emit(&If{Cond: cond, Then: []Stmt{d.gotoStmt(t)}})
		}
		d.emitFallthrough(i)
		return
	}
	if last.Insn != nil && last.Insn.Jump {
		d.emitBlock(b, true)
		if t := d.cfg.blockAtOffset(last.Target); t < 0 {
			d.emit(&Comment{Text: fmt.Sprintf("bad jump target %d", last.Target)})
		} else {
			d.emit(d.gotoStmt(t))
		}
		return
	}
	d.emitBlock(b, false)
	if !isTerminator(last) {
		d.emitFallthrough(i)
	}
}

// emitFallthrough keeps the fallthrough edge visible when the next block was
// already emitted. A not-yet-emitted next block follows contiguously in the
// coverage scan, so its edge is implicit.
func (d *dctx) emitFallthrough(i int) {
	next := i + 1
	if next >= len(d.cfg.blocks) || !d.cfg.reachable[next] || !d.emitted[next] {
		return
	}
	d.emit(d.gotoStmt(next))
}

// verifyCoverage enforces the block-coverage invariant. emitCoverage normally
// emits every reachable block; anything still missing is emitted here with a
// label rather than being lost.
func (d *dctx) verifyCoverage() {
	for i := range d.cfg.blocks {
		if !d.cfg.reachable[i] || d.emitted[i] {
			continue
		}
		d.markJumpTarget(i)
		d.emit(&Comment{Text: fmt.Sprintf("block %d was not emitted by the structured walk", i)})
		d.emitLabel(i, "unstructured entry")
		d.emitFlatBlock(i)
	}
}

// missingLabels returns the recorded jump targets whose label does not appear
// anywhere in the emitted statements. A non-empty result triggers a second
// emission pass with the labels pre-seeded, which places labels correctly for
// backward edges (the target block is emitted before the jump is discovered).
func (d *dctx) missingLabels() []int {
	present := map[string]bool{}
	forEachStmt(d.stmts, func(s Stmt) {
		if l, ok := s.(*Label); ok {
			present[l.Name] = true
		}
	})
	var out []int
	for idx := range d.jumpLabels {
		if !present[blockLabel(idx)] {
			out = append(out, idx)
		}
	}
	sort.Ints(out)
	return out
}

// fixupLabels appends labels that no structured region printed. It is the last
// resort that keeps every goto referencing a defined label.
func (d *dctx) fixupLabels(missing []int) {
	for _, i := range missing {
		d.emit(&Label{Name: blockLabel(i), Note: "jump target outside the structured walk"})
	}
}

// constTruth reports the truthiness of a literal primitive. It accepts only
// text that is unambiguously a literal (keywords, quoted strings, and numeric
// literals); named primitives such as Infinity or NaN stay unknown because a
// local binding could shadow them and NaN is never equal to itself.
func constTruth(c *Const) (value, ok bool) {
	switch c.Text {
	case "true":
		return true, true
	case "false", "undefined", "null":
		return false, true
	}
	if strings.HasPrefix(c.Text, `"`) || strings.HasPrefix(c.Text, `'`) {
		s, err := strconv.Unquote(c.Text)
		if err != nil {
			return false, false
		}
		return s != "", true
	}
	if c.Text == "" || !strings.ContainsRune("0123456789+-.", rune(c.Text[0])) {
		return false, false
	}
	f, err := strconv.ParseFloat(c.Text, 64)
	if err != nil {
		return false, false
	}
	return f != 0, true
}

// constantCond evaluates a condition built only from literals. It is used by
// flushPath alone: the structured emitters keep their diagnostics because
// recovery passes recognize compiler guards by their tested expression. Every
// variable, property, call, or compound expression is unknown, so a side
// effect is never folded away.
func constantCond(cond Expr) (value, ok bool) {
	switch x := cond.(type) {
	case *Const:
		return constTruth(x)
	case *Un:
		switch x.Op {
		case "!":
			v, ok := constantCond(x.X)
			if !ok {
				return false, false
			}
			return !v, true
		case "!!":
			return constantCond(x.X)
		}
	case *Bin:
		switch x.Op {
		case "==", "===", "!=", "!==":
			l, lok := x.L.(*Const)
			r, rok := x.R.(*Const)
			if !lok || !rok || l.Text != r.Text {
				return false, false
			}
			if _, ls := constTruth(l); !ls {
				return false, false
			}
			if _, rs := constTruth(r); !rs {
				return false, false
			}
			equal := x.Op == "==" || x.Op == "==="
			return equal, true
		}
	}
	return false, false
}

// flushPath emits the successors of a conditional that has no usable join. The
// tested condition stays visible unless it is a literal: a constantly false
// guard has no live taken edge and is dropped, and a constantly true guard
// becomes the unconditional edge itself. The compiler's always-false
// iterator-close flag is the exception: its diagnostic is the evidence
// iterator-close recovery keys on, so the forward fallback keeps it.
//
// A forward target is emitted later by the linear walk (coverage emits it if
// no enclosing range reaches it). When the fallthrough blocks [f,t) form a
// closed, unclaimed region, the conditional has the exact shape
// if (!cond) { ... } and is emitted structurally; otherwise the fallthrough
// block is left to the enclosing emitRange so recovery passes keep seeing it.
//
// A backward target was already emitted and the walk cannot return to it, so
// the condition and both successors become explicit gotos. Neither branch can
// disappear.
func (d *dctx) flushPath(cond Expr, t, f, hi int, lp *loop) int {
	i := f - 1
	if t < 0 || t >= len(d.cfg.blocks) {
		d.emit(&Comment{Text: "unstructured conditional jump"})
		return -1
	}
	if t > i {
		if next, ok := d.emitForwardConditional(cond, i, t, hi, lp); ok {
			return next
		}
		if taken, ok := constantCond(cond); ok && !deadCloseFlag(cond) {
			return d.flushConstantPath(taken, t, f, lp)
		}
		if d.pureReturnUndefinedTarget(t) && !isIteratorCloseGuard(cond) && !deadCloseFlag(cond) {
			d.emit(&If{Cond: cond, Then: []Stmt{&Return{}}})
			return f
		}
		if !isIteratorCloseGuard(cond) && !deadCloseFlag(cond) {
			if body, ok := d.capturePureReturnValueTarget(t, f); ok {
				d.emit(&If{Cond: cond, Then: body})
				return f
			}
		}
		if lp != nil && !isIteratorCloseGuard(cond) && !deadCloseFlag(cond) && d.loopLatchTarget(lp, i, t) {
			d.emit(&If{Cond: cond, Then: []Stmt{&Continue{Latch: true, Target: t}}})
			return f
		}
		d.emit(&Comment{Text: fmt.Sprintf("unstructured conditional jump: if (%s) goto block %d", exprString(cond), t)})
		return -1
	}
	if taken, ok := constantCond(cond); ok {
		return d.flushConstantPath(taken, t, f, lp)
	}
	d.emit(&Comment{Text: "unstructured conditional jump"})
	d.emitExplicitConditional(cond, t, f)
	return -1
}

// pureReturnUndefinedTarget reports whether block t is a single
// returnundefined instruction reachable as a normal target. A guard that
// jumps there exits the function with undefined; expressing it as an early
// return preserves the edge without a goto into a shared tail block.
func (d *dctx) pureReturnUndefinedTarget(t int) bool {
	if d == nil || d.cfg == nil || t < 0 || t >= len(d.cfg.blocks) || !d.cfg.reachable[t] {
		return false
	}
	if _, ok := d.cfg.handlerAt[t]; ok {
		return false
	}
	return pureUndefinedReturnBlock(d.cfg.blocks[t])
}

// pureUndefinedReturnBlock recognizes blocks that only return undefined. In
// addition to the single returnundefined instruction, async lowering emits
// ldundefined followed by asyncfunctionresolve and return; both forms have no
// side effects and can be expressed as an inline early return.
func pureUndefinedReturnBlock(b *block) bool {
	if b == nil || len(b.insts) == 0 || len(b.insts) > 3 {
		return false
	}
	for i := range b.insts {
		in := &b.insts[i]
		if in.Insn == nil || in.Unknown {
			return false
		}
	}
	mnemonics := make([]string, len(b.insts))
	for i := range b.insts {
		mnemonics[i] = baseMnemonic(b.insts[i].Insn.Mnemonic)
	}
	switch len(mnemonics) {
	case 1:
		return mnemonics[0] == "returnundefined"
	case 3:
		return mnemonics[0] == "ldundefined" && mnemonics[1] == "asyncfunctionresolve" && mnemonics[2] == "return"
	}
	return false
}

// capturePureReturnValueTarget returns a structured early-exit branch for a
// guard whose target block computes a single return value and returns it. The
// target stays unclaimed and is emitted again by the normal walk for the other
// paths into the shared block, so every edge stays visible. The guard may not
// sit in protected code or target protected code: moving the return across a
// try boundary would change which catch handles a throw. Anything with control
// flow, a non-return terminal, or extra non-trivial statements fails closed and
// keeps the diagnostic fallback.
func (d *dctx) capturePureReturnValueTarget(t, f int) ([]Stmt, bool) {
	if d == nil || d.cfg == nil || t < 0 || t >= len(d.cfg.blocks) || !d.cfg.reachable[t] {
		return nil, false
	}
	if t <= f {
		return nil, false
	}
	alreadyEmitted := d.emitted[t]
	if !d.normalOuterTarget(t) || d.cfg.blockEndsTerminal(f) {
		return nil, false
	}
	if _, ok := d.cfg.handlerAt[t]; ok {
		return nil, false
	}
	if _, ok := d.cfg.tryAt[t]; ok {
		return nil, false
	}
	i := f - 1
	for _, h := range d.cfg.handlers {
		if h.start >= 0 && i >= h.start && i < h.end {
			return nil, false
		}
	}
	crossTry := false
	for ti := range d.cfg.tries {
		tr := &d.cfg.tries[ti]
		inI := tr.blockStart >= 0 && i >= tr.blockStart && i < tr.blockEnd
		inT := tr.blockStart >= 0 && t >= tr.blockStart && t < tr.blockEnd
		if inI != inT {
			crossTry = true
		}
	}
	for _, h := range d.cfg.handlers {
		if t < h.start || t >= h.end {
			continue
		}
		// A handler-span target is only a shared continuation when a normal
		// predecessor comes from outside the handler. A handler-only block
		// keeps the diagnostic path so its exception ownership stays visible.
		shared := false
		for _, p := range d.cfg.blocks[t].pred {
			if p < h.start || p >= h.end {
				shared = true
				break
			}
		}
		if !shared {
			return nil, false
		}
	}
	b := d.cfg.blocks[t]
	if b == nil || len(b.succ) != 0 || len(b.insts) < 2 {
		return nil, false
	}
	last := b.insts[len(b.insts)-1]
	if last.Insn == nil || last.Unknown || !last.Insn.Return ||
		baseMnemonic(last.Insn.Mnemonic) != "return" {
		return nil, false
	}
	savedEnv := d.env
	savedPC := d.pc
	savedTemp := d.tempN
	d.env = d.env.clone()
	body := d.capture(func() { d.emitBlock(b, false) })
	d.env = savedEnv
	d.pc = savedPC
	if len(body) == 0 {
		d.tempN = savedTemp
		return nil, false
	}
	for _, s := range body[:len(body)-1] {
		switch s.(type) {
		case *Let, *Assign, *ExprStmt, *Comment:
		default:
			d.tempN = savedTemp
			return nil, false
		}
	}
	ret, ok := body[len(body)-1].(*Return)
	if !ok || ret.Value == nil {
		d.tempN = savedTemp
		return nil, false
	}
	if crossTry || alreadyEmitted {
		// An already emitted target may only be duplicated when it is a
		// single pure value return: re-emitting side-effecting setup would run
		// it twice, while a constant or register return is idempotent and
		// keeps both guard edges visible without a label jump.
		if len(body) != 1 || !pureReturnAtom(ret.Value) {
			d.tempN = savedTemp
			return nil, false
		}
	}
	return body, true
}

// pureReturnAtom reports a return expression that cannot throw or have side
// effects, so moving it across a try-protected boundary changes no handler.
func pureReturnAtom(e Expr) bool {
	switch x := e.(type) {
	case *Const, *Var:
		return true
	case *Un:
		return (x.Op == "!" || x.Op == "!!") && pureReturnAtom(x.X)
	case *Bin:
		switch x.Op {
		case "==", "!=", "===", "!==":
			return pureReturnAtom(x.L) && pureReturnAtom(x.R)
		}
	}
	return false
}

// deadCloseFlag reports the compiler's always-false iterator-close flag. The
// diagnostic for that guard is the evidence iterator-close recovery uses, so
// the forward fallback keeps it rather than folding the dead edge away.
func deadCloseFlag(cond Expr) bool {
	return exprString(cond) == "!!false"
}

// flushConstantPath emits the single live edge of a literal condition. A false
// condition falls through to f, so no marker or statement is needed; a true
// condition jumps to t with the same break/continue/goto forms the ordinary
// unconditional jump uses. The condition block was already emitted, so these
// helpers never duplicate its side effects.
func (d *dctx) flushConstantPath(taken bool, t, f int, lp *loop) int {
	if !taken {
		// The taken edge is dead: control always reaches the fallthrough.
		return f
	}
	if t < 0 || t >= len(d.cfg.blocks) {
		d.emit(&Comment{Text: "unstructured conditional jump"})
		return -1
	}
	if t == f {
		// Both edges reach the same block; the fallthrough is implicit.
		return f
	}
	if lp != nil {
		switch {
		case t == lp.header:
			d.emit(&Continue{})
			return -1
		case !lp.body.has(t):
			if st, ok := d.ancestorLoopJump(lp, t); ok {
				d.emit(st)
			} else {
				d.emit(&Break{})
			}
			return -1
		}
	}
	d.emit(d.gotoStmt(t))
	return -1
}

// forwardExitInfo describes the forward targets outside a structured
// conditional region that the region may jump to.
type forwardExitInfo struct {
	targets map[int]bool
	regs    map[uint32]bool
	acc     string
}

// ownedByEnclosingRange reports whether target is already emitted or lies in
// an enclosing (outer) emission range, so the enclosing walk or its exception
// handling owns the target block instead of an unrelated coverage entry.
func (d *dctx) ownedByEnclosingRange(target int) bool {
	if target < 0 || target >= len(d.cfg.blocks) {
		return false
	}
	if d.emitted[target] {
		return true
	}
	for _, r := range slices.Backward(d.ranges) {
		if target >= r.lo && target <= r.hi {
			return true
		}
	}
	return false
}

// normalOuterTarget reports whether target is a reachable normal block that a
// forward branch may leave the current emission range to. Handler entries are
// exception-table roots, not normal joins, so they are excluded.
func (d *dctx) normalOuterTarget(target int) bool {
	if target < 0 || target >= len(d.cfg.blocks) || !d.cfg.reachable[target] {
		return false
	}
	if _, ok := d.cfg.handlerAt[target]; ok {
		return false
	}
	return true
}

// conditionalExitTarget reports whether a conditional may leave the current
// emission range to target as an explicit guard. A target that is itself a
// bare throw/return is an exception-prone tail join (often an iterator-close
// or rethrow wrapper) and stays on the conservative diagnostic path so
// recovery passes keep seeing the original conditional.
func (d *dctx) conditionalExitTarget(target int) bool {
	return d.normalOuterTarget(target) && !d.immediateTerminal(target)
}

// isIteratorCloseGuard reports whether cond is the compiler's iterator-close
// test (`undefined == iter.return`). The surrounding try body must keep its
// diagnostic comment so iterator-for-of recovery still recognizes the close
// protocol as noise.
func isIteratorCloseGuard(cond Expr) bool {
	return strings.Contains(exprString(cond), ".return")
}

// materializeLinearJoin commits live registers whose current symbolic
// expression is not yet bound to their canonical name when the linear walk
// falls into a block that another path already jumps to with a label. The
// assignment is emitted before the block's label, so the jumping paths keep
// their own value while the fallthrough path materializes its edge value.
func (d *dctx) materializeLinearJoin(i int) {
	if d == nil || d.cfg == nil || i < 0 || i >= len(d.cfg.blocks) {
		return
	}
	if !d.needsLabel(i) || d.emitted[i] || !d.cfg.reachable[i] {
		return
	}
	preds := 0
	for _, p := range d.cfg.blocks[i].pred {
		if p >= 0 && p < len(d.cfg.blocks) && d.cfg.reachable[p] {
			preds++
		}
	}
	if preds < 2 {
		return
	}
	other := d.entryEnv[i]
	if other == nil {
		return
	}
	model := d.liveness()
	in := model.liveIn(i)
	n := model.regCount()
	var regs map[uint32]bool
	for r, cur := range d.env.reg {
		if cur == nil {
			continue
		}
		if int(r) < n && !in.liveReg(r) {
			continue
		}
		name := d.activeRegName(r)
		if isVar(cur, name) {
			continue
		}
		// Materialize a literal edge value only when another incoming edge
		// supplies a different value. If every edge carries the same constant,
		// keeping the constant preserves constant-condition recovery and
		// compiler completion guards; differing edges need a phi variable.
		if _, ok := cur.(*Const); !ok {
			continue
		}
		prev, ok := other.reg[r]
		if !ok || exprEqual(prev, cur) {
			continue
		}
		// A symbolic object expression on the other edge (for example a
		// property load that was written back before a forward exit) is the
		// shape that needs a phi variable. Plain variables, raws and constants
		// already have a stable binding and materializing them here only
		// obscures dead compiler guards.
		switch pv := prev.(type) {
		case *Var:
			// A canonical binding can receive the literal edge value with an
			// assignment at this join; the other edge already reads the same
			// variable.
			if pv.Name != name {
				continue
			}
		case *Raw, *Const:
			continue
		}
		if regs == nil {
			regs = map[uint32]bool{}
		}
		regs[r] = true
	}
	if len(regs) > 0 {
		d.materialize(regs)
	}
}

// materializeExitRegs commits registers written by a forward-guard conditional
// block into their canonical variables. Keeping the writeback local to the
// branch block preserves its register state without inventing copies of
// unrelated live temporaries that recovery passes still need to recognize.
func (d *dctx) materializeExitRegs(i int) {
	written := d.cfg.writtenRegs(i, i+1)
	regs := map[uint32]bool{}
	for r := range written {
		cur, ok := d.env.reg[r]
		if ok && !isVar(cur, d.regName(r)) {
			regs[r] = true
		}
	}
	if len(regs) > 0 {
		d.materialize(regs)
	}
}

// forwardExitFor returns the outermost active forward-conditional region that
// can leave to target. Outer regions cover all registers of nested ones, so
// committing the outer region's state is sufficient for the jump.
func (d *dctx) forwardExitFor(target int) *forwardExitInfo {
	for _, fx := range d.forwardExits {
		if fx.targets[target] {
			return fx
		}
	}
	return nil
}

// sharedTerminalBlock reports whether block t is a shared straight-line
// terminal epilogue: several normal paths jump to it and it only prepares a
// return or throw. Such a block can be rendered inline at every explicit exit
// instead of becoming a label target, which keeps the branches structured and
// removes gotos. A single-predecessor terminal block stays an ordinary goto
// target; only a genuinely shared epilogue is duplicated.
func (d *dctx) sharedTerminalBlock(t int) bool {
	if d == nil || d.cfg == nil || t < 0 || t >= len(d.cfg.blocks) || !d.cfg.reachable[t] {
		return false
	}
	if _, ok := d.cfg.handlerAt[t]; ok {
		return false
	}
	if _, ok := d.cfg.tryAt[t]; ok {
		return false
	}
	b := d.cfg.blocks[t]
	if b == nil || len(b.succ) != 0 || len(b.pred) < 2 || len(b.insts) == 0 {
		return false
	}
	last := b.insts[len(b.insts)-1]
	if last.Insn == nil || last.Unknown || !isTerminator(last) {
		return false
	}
	for k := range len(b.insts) - 1 {
		in := &b.insts[k]
		if in.Insn == nil || in.Unknown || in.Insn.Jump || isTerminator(*in) {
			return false
		}
	}
	return true
}

// sameProtectedContext reports whether blocks a and b belong to the same try
// body and catch-handler nesting, so moving a terminal return or throw from b
// to an exit at a cannot cross an exception boundary.
func (d *dctx) sameProtectedContext(a, b int) bool {
	for ti := range d.cfg.tries {
		tr := &d.cfg.tries[ti]
		if (a >= tr.blockStart && a < tr.blockEnd) != (b >= tr.blockStart && b < tr.blockEnd) {
			return false
		}
	}
	for _, h := range d.cfg.handlers {
		end := d.cfg.handlerBodyEnd(h)
		if (a >= h.start && a < end) != (b >= h.start && b < end) {
			return false
		}
	}
	return true
}

// inlineTerminalExit reports whether a jump from from to target can be emitted
// as the target's return/throw statements instead of a goto. The target must
// be a shared terminal epilogue in the same try/handler context as the jump.
func (d *dctx) inlineTerminalExit(from, target int) bool {
	if from < 0 || from >= len(d.cfg.blocks) || !d.sharedTerminalBlock(target) {
		return false
	}
	return d.sameProtectedContext(from, target)
}

// terminalHasFallthroughPred reports whether a previous reachable block falls
// directly into t without an unconditional jump. Such a block must still be
// emitted at its layout position for that fallthrough path.
func (d *dctx) terminalHasFallthroughPred(t int) bool {
	if t <= 0 || t >= len(d.cfg.blocks) {
		return false
	}
	p := t - 1
	if !d.cfg.reachable[p] {
		return false
	}
	b := d.cfg.blocks[p]
	if len(b.insts) == 0 {
		return false
	}
	last := b.insts[len(b.insts)-1]
	if last.Insn == nil || isTerminator(last) {
		return false
	}
	if last.Insn.Jump && !last.Insn.Cond {
		return false
	}
	return slices.Contains(b.succ, t)
}

// captureTerminalBody emits the straight-line terminal block t into statements
// under a cloned environment. The caller decides whether the block is marked
// emitted; validation requires only setup statements followed by return/throw.
func (d *dctx) captureTerminalBody(t int) ([]Stmt, bool) {
	if !d.sharedTerminalBlock(t) {
		return nil, false
	}
	savedEnv := d.env
	savedPC := d.pc
	savedTemp := d.tempN
	d.env = d.env.clone()
	body := d.capture(func() { d.emitBlock(d.cfg.blocks[t], false) })
	d.env = savedEnv
	d.pc = savedPC
	if !validTerminalBody(body) {
		d.tempN = savedTemp
		return nil, false
	}
	return body, true
}

// validTerminalBody reports whether stmts are straight-line setup statements
// followed by a return or throw, the only shape safe to duplicate at exits.
func validTerminalBody(stmts []Stmt) bool {
	if len(stmts) == 0 {
		return false
	}
	for _, s := range stmts[:len(stmts)-1] {
		switch s.(type) {
		case *Let, *Assign, *ExprStmt, *Comment:
		default:
			return false
		}
	}
	switch stmts[len(stmts)-1].(type) {
	case *Return, *Throw:
		return true
	}
	return false
}

// terminalExitStmts emits a shared terminal epilogue at a jump site. It marks
// the target emitted when no fallthrough predecessor still needs its original
// layout position.
func (d *dctx) terminalExitStmts(from, target int) ([]Stmt, bool) {
	if !d.inlineTerminalExit(from, target) {
		return nil, false
	}
	body, ok := d.captureTerminalBody(target)
	if !ok {
		return nil, false
	}
	if !d.terminalHasFallthroughPred(target) {
		d.emitted[target] = true
	}
	return body, true
}

// forwardExitStmts commits the enclosing forward-conditional region's merged
// registers and accumulator before jumping out to target. When target is a
// shared terminal epilogue, the committed state feeds the inlined return or
// throw instead of a goto so outer exits stay structured.
func (d *dctx) forwardExitStmts(from, target int) []Stmt {
	fx := d.forwardExitFor(target)
	if fx == nil {
		if body, ok := d.terminalExitStmts(from, target); ok {
			return body
		}
		return []Stmt{d.gotoStmt(target)}
	}
	var out []Stmt
	var committed map[uint32]string
	for _, rr := range scope(fx.regs) {
		name := d.regName(rr)
		cur, ok := d.env.reg[rr]
		if ok && !isVar(cur, name) {
			out = append(out, &Assign{Target: varExpr(name), Value: cur})
			if committed == nil {
				committed = map[uint32]string{}
			}
			committed[rr] = name
		}
	}
	accCommit := false
	if d.env.acc != nil && !isVar(d.env.acc, fx.acc) {
		out = append(out, &Assign{Target: varExpr(fx.acc), Value: d.env.acc})
		accCommit = true
	}
	if d.inlineTerminalExit(from, target) {
		savedEnv := d.env
		d.env = d.env.clone()
		for rr, name := range committed {
			d.declare(name)
			d.env.reg[rr] = varExpr(name)
			if d.env.names == nil {
				d.env.names = map[uint32]string{}
			}
			d.env.names[rr] = name
		}
		if accCommit {
			d.env.acc = varExpr(fx.acc)
		}
		body, ok := d.captureTerminalBody(target)
		d.env = savedEnv
		if ok {
			if !d.terminalHasFallthroughPred(target) {
				d.emitted[target] = true
			}
			return append(out, body...)
		}
	}
	out = append(out, d.gotoStmt(target))
	return out
}

// emitForwardConditional structures "branch to t, else fall through the body"
// as if (!cond) { body } when [f,t) is a closed region owned by this branch.
// The body must not be entered from outside, must be fully reachable and
// unemitted, and may only leave to t, to enclosing loop continue/break
// targets, or to forward outer targets. Try exception regions are accepted
// only when [f,t) is exactly one self-contained try/catch statement, so the
// guard never swallows conditionals or nested constructs the region emitters
// own. Any uncertainty keeps the diagnostic fallback.
func (d *dctx) emitForwardConditional(cond Expr, i, t, hi int, lp *loop) (int, bool) {
	// Iterator-close guards are compiler protocol noise; for-of recovery needs
	// their diagnostic shape to elide the close handler, so keep them on the
	// fallback path instead of structuring them into ordinary conditionals.
	if isIteratorCloseGuard(cond) || deadCloseFlag(cond) {
		return 0, false
	}
	f := i + 1
	if t <= f || t >= len(d.cfg.blocks) {
		return 0, false
	}
	bodyEnd, ret := t, t
	if t > hi {
		// A range split at a pending try start leaves the guard's body or
		// target across the current range end. The body is structureable when
		// an enclosing range owns the whole span and a pending try sits at the
		// split, so the guard does not swallow unrelated sibling code.
		if !d.enclosingRangeCovers(f, t) || !d.forwardCrossTryContext(f, t) {
			return 0, false
		}
		if d.forwardTryCompletionToTarget(hi, t) {
			if _, ok := d.ownedForwardRange(f, hi, i, lp); ok {
				bodyEnd, ret = hi, hi
			}
		}
	}
	outers, ok := d.ownedForwardRange(f, bodyEnd, i, lp)
	if !ok {
		return 0, false
	}
	if !d.cfg.reachable[t] || d.emitted[t] {
		return 0, false
	}
	regs := d.cfg.writtenRegs(f, bodyEnd)
	d.materialize(regs)
	accName := fmt.Sprintf("$acc%d", d.tempN)
	d.tempN++
	d.setLet(accName, d.acc())
	base := d.env.clone()
	base.acc = varExpr(accName)
	d.env = base.clone()
	oldExits := len(d.forwardExits)
	if len(outers) > 0 {
		d.forwardExits = append(d.forwardExits, &forwardExitInfo{targets: outers, regs: regs, acc: accName})
	}
	body := d.capture(func() { d.emitRange(f, bodyEnd, lp) })
	d.forwardExits = d.forwardExits[:oldExits]
	if !endsTerminal(body) {
		for _, rr := range scope(regs) {
			name := d.regName(rr)
			cur, ok := d.env.reg[rr]
			if ok && !isVar(cur, name) {
				body = append(body, &Assign{Target: varExpr(name), Value: cur})
				d.env.reg[rr] = varExpr(name)
			}
		}
		if d.env.acc != nil && !isVar(d.env.acc, accName) {
			body = append(body, &Assign{Target: varExpr(accName), Value: d.env.acc})
		}
	}
	d.emit(&If{Cond: negate(cond), Then: body})
	for r := range regs {
		name := d.regName(r)
		d.declare(name)
		d.env.reg[r] = varExpr(name)
	}
	d.env.acc = varExpr(accName)
	return ret, true
}

// forwardTryCompletionToTarget reports whether the blocks between the end of
// the current try body and the guard target are only exception handlers of an
// already-emitted try plus side-effect-free completion jumps that reach target.
// A guard inside a protected body may then be structured inside that body and
// let the enclosing try emitter resume at its normal completion instead of
// jumping across the handler layout.
func (d *dctx) forwardTryCompletionToTarget(hi, target int) bool {
	if hi < 0 || target <= hi || target > len(d.cfg.blocks) {
		return false
	}
	for b := hi; b < target; b++ {
		if !d.cfg.reachable[b] {
			continue
		}
		if hidx, ok := d.cfg.handlerAt[b]; ok {
			if hidx < 0 || hidx >= len(d.cfg.handlers) {
				return false
			}
			ti := d.cfg.handlers[hidx].tryIndex
			if ti < 0 || ti >= len(d.tryEmitted) || !d.tryEmitted[ti] {
				return false
			}
			continue
		}
		if d.emitted[b] {
			return false
		}
		blk := d.cfg.blocks[b]
		if blk == nil || len(blk.insts) != 1 {
			return false
		}
		in := &blk.insts[0]
		if in.Insn == nil || in.Unknown || !in.Insn.Jump || in.Insn.Cond {
			return false
		}
		t := d.cfg.blockAtOffset(in.Target)
		if t <= b || t > target {
			return false
		}
	}
	return true
}

// forwardTryTouches reports whether a try region or one of its handler bodies
// intersects [lo,hi). The extended handler end is used so a handler walk that
// leaves its recorded range cannot hide an overlap.
func (d *dctx) forwardTryTouches(reg *tryRegion, lo, hi int) bool {
	if reg.blockStart < hi && reg.blockEnd > lo {
		return true
	}
	for _, h := range reg.catches {
		if h.start < hi && d.handlerEnd(h) > lo {
			return true
		}
	}
	return false
}

// forwardCrossTryContext reports whether the span [lo,hi] at a range boundary
// belongs to try emission: a pending try starts in the span, or the body
// starts inside a protected range whose completion tail crosses the current
// range end. A guard may cross the current range end only in that context, so
// an unrelated terminal tail join keeps the diagnostic fallback.
func (d *dctx) forwardCrossTryContext(lo, hi int) bool {
	if lo < 0 || hi < lo {
		return false
	}
	for ti := range d.cfg.tries {
		reg := &d.cfg.tries[ti]
		if len(reg.catches) == 0 {
			continue
		}
		if !d.tryEmitted[ti] && reg.blockStart >= lo && reg.blockStart <= hi {
			return true
		}
		if reg.blockStart <= lo && lo < reg.blockEnd {
			return true
		}
	}
	return false
}

// enclosingRangeCovers reports whether any active emission range contains
// [lo,hi). A guard may structure a body that falls beyond its current range
// only when an enclosing range owns the entire span and the current range ends
// exactly at the body start.
func (d *dctx) enclosingRangeCovers(lo, hi int) bool {
	for _, r := range d.ranges {
		if r.lo <= lo && hi <= r.hi {
			return true
		}
	}
	return false
}

// forwardTryPrelude reports whether [lo,k) is a guard prefix that flows into
// a protected range at k. Prefix blocks may fall through, jump forward inside
// the prefix or to hi, and may branch as a guard chain, but they may not skip
// into the protected range or cross a handler/try boundary.
func (d *dctx) forwardTryPrelude(lo, k, hi int) bool {
	if lo < 0 || k < lo || k > hi || hi > len(d.cfg.blocks) {
		return false
	}
	for b := lo; b < k; b++ {
		if !d.cfg.reachable[b] || d.emitted[b] {
			return false
		}
		if _, ok := d.cfg.tryAt[b]; ok {
			return false
		}
		if _, ok := d.cfg.handlerAt[b]; ok {
			return false
		}
		// A prelude branch may form a forward diamond (for example a ternary
		// value test) as long as every edge stays in the prefix, enters the
		// protected range at its start k, or leaves directly to the guard
		// target hi. Backward edges or jumps past the try start are rejected.
		for _, s := range d.cfg.blocks[b].succ {
			if s <= b || s < lo || s > k && s != hi {
				return false
			}
		}
	}
	return true
}

// forwardTryEncloses reports whether reg is a surrounding protected range
// that fully contains [lo,hi) and whose handlers all lie outside it. Such a try
// owns none of the guarded blocks, so it does not compete with an inner try
// that starts at lo.
func forwardTryEncloses(reg *tryRegion, lo, hi int) bool {
	if reg == nil || reg.blockStart >= lo || reg.blockEnd < hi {
		return false
	}
	for _, h := range reg.catches {
		if h.start < hi && h.end > lo {
			return false
		}
	}
	return true
}

// forwardStraightTail reports whether [lo,hi) is a continuation tail after a
// protected range: every reachable block falls through or jumps forward to the
// next block or straight to hi, with no branches, handlers, or nested tries.
// Empty ranges are trivially straight.
func (d *dctx) forwardStraightTail(lo, hi int) bool {
	if lo < 0 || hi < lo || hi > len(d.cfg.blocks) {
		return false
	}
	for b := lo; b < hi; b++ {
		if !d.cfg.reachable[b] || d.emitted[b] {
			return false
		}
		if _, ok := d.cfg.tryAt[b]; ok {
			return false
		}
		if _, ok := d.cfg.handlerAt[b]; ok {
			return false
		}
		if d.cfg.blockEndsConditional(b) {
			return false
		}
		if l := d.cfg.loops[b]; l != nil && l.header == b && l.end <= hi {
			return false
		}
		for _, s := range d.cfg.blocks[b].succ {
			if s != b+1 && s != hi {
				return false
			}
		}
	}
	return true
}

// forwardSuspendGuardBlock reports whether block b is part of a compiler
// suspend/resume state-machine guard in a generator or async method. Such
// conditionals encode await/yield dispatch and are safe inside a try body; a
// regular user conditional keeps the forward guard declined.
func (d *dctx) forwardSuspendGuardBlock(b int) bool {
	if !d.isGeneratorMethod() && !d.isAsyncMethod() {
		return false
	}
	if b < 0 || b >= len(d.cfg.blocks) {
		return false
	}
	for i := range d.cfg.blocks[b].insts {
		in := &d.cfg.blocks[b].insts[i]
		if in.Insn == nil {
			continue
		}
		switch baseMnemonic(in.Insn.Mnemonic) {
		case "suspendgenerator", "resumegenerator", "getresumemode", "asyncfunctionawaituncaught":
			return true
		}
	}
	return false
}

// forwardTryOwnsNested reports whether every other touching try is fully
// contained in the candidate's protected body or one of its catch handlers, so
// the candidate's try emitter owns both its own and the nested exception
// regions.
func (d *dctx) forwardTryOwnsNested(reg *tryRegion, ti int, touching []int) bool {
	if reg == nil || len(reg.catches) == 0 {
		return false
	}
	spans := []emitRangeSpan{{lo: reg.blockStart, hi: reg.blockEnd}}
	for _, h := range reg.catches {
		end := d.cfg.handlerBodyEnd(h)
		if end <= h.start {
			continue
		}
		spans = append(spans, emitRangeSpan{lo: h.start, hi: end})
	}
	for _, idx := range touching {
		if idx == ti {
			continue
		}
		other := &d.cfg.tries[idx]
		contained := false
		for _, sp := range spans {
			if other.blockStart >= sp.lo && other.blockEnd <= sp.hi {
				inner := true
				for _, h := range other.catches {
					end := d.cfg.handlerBodyEnd(h)
					if h.start < sp.lo || end > sp.hi {
						inner = false
						break
					}
				}
				if inner {
					contained = true
					break
				}
			}
		}
		if !contained {
			return false
		}
	}
	return true
}

// forwardTryBodyOnly reports whether [lo,hi) is one self-contained guarded
// try statement: the protected range starts at lo or after a straight guard
// prefix, its handlers tile the body or share the continuation at hi, and the
// only blocks after the last span are a straight completion tail. Compiler
// suspend guards are allowed inside the body; user conditionals and nested
// loops still decline so the region emitter keeps ownership. Such a body is
// fully owned by the try emitter, so a forward guard can structure it without
// swallowing a larger region. Every other shape keeps the diagnostic fallback.
func (d *dctx) forwardTryBodyOnly(lo, hi int) bool {
	if lo < 0 || hi <= lo || hi > len(d.cfg.blocks) {
		return false
	}
	var touching []int
	for idx := range d.cfg.tries {
		if d.tryEmitted[idx] {
			// An enclosing try that is already being emitted owns its
			// protected body and handlers; it does not compete with a nested
			// try that starts at lo.
			continue
		}
		reg := &d.cfg.tries[idx]
		if !d.forwardTryTouches(reg, lo, hi) {
			continue
		}
		if forwardTryEncloses(reg, lo, hi) {
			// A surrounding protected range that fully contains the guarded
			// body and keeps its handlers outside does not claim any block
			// inside it; only the innermost try starting at lo is emitted.
			continue
		}
		touching = append(touching, idx)
	}
	if len(touching) == 0 {
		return false
	}
	ti := -1
	for _, cand := range touching {
		reg := &d.cfg.tries[cand]
		if reg.blockStart < lo || reg.blockStart >= hi || reg.blockEnd <= reg.blockStart || reg.blockEnd > hi || len(reg.catches) == 0 {
			continue
		}
		// Nested tries fully contained in the candidate's protected body or
		// catch handler spans are emitted by the candidate's own try emitter;
		// they do not compete for ownership of the guard body.
		if d.forwardTryOwnsNested(reg, cand, touching) {
			if ti >= 0 {
				return false
			}
			ti = cand
		}
	}
	if ti < 0 {
		return false
	}
	reg := &d.cfg.tries[ti]
	nested := map[int]bool{}
	for _, idx := range touching {
		if idx != ti {
			nested[idx] = true
		}
	}
	// The body starts at the protected range or at a guard prefix that flows
	// into it, and holds at least one handler, otherwise the emitted try
	// would not be self-contained.
	if reg.blockStart < lo || reg.blockStart >= hi || reg.blockEnd <= reg.blockStart || reg.blockEnd > hi || len(reg.catches) == 0 {
		return false
	}
	if got, ok := d.cfg.tryAt[reg.blockStart]; !ok || got != ti {
		return false
	}
	if !d.forwardTryPrelude(lo, reg.blockStart, hi) {
		return false
	}
	spans := make([]emitRangeSpan, 1, len(reg.catches)+1)
	spans[0] = emitRangeSpan{lo: reg.blockStart, hi: reg.blockEnd}
	for _, h := range reg.catches {
		end := d.cfg.handlerBodyEnd(h)
		if h.start >= reg.blockEnd && h.start == hi && d.handlerSharedWithNormal(h, reg) {
			// The handler entry is the shared continuation the guard jumps
			// to. A shared handler is emitted as an empty catch clause and its
			// block stays for the normal walk after the guard, so it claims no
			// part of the guarded body.
			continue
		}
		if h.start < lo || end <= h.start || end > hi {
			return false
		}
		spans = append(spans, emitRangeSpan{lo: h.start, hi: end})
	}
	// The spans must tile [lo,hi) without gaps or overlaps. A straight-line
	// tail after the last span is accepted when every block can only fall
	// through to hi (for example the completion jump that ends a protected
	// range before a shared continuation).
	sort.Slice(spans, func(i, j int) bool { return spans[i].lo < spans[j].lo })
	if spans[0].lo != reg.blockStart {
		return false
	}
	for i := 1; i < len(spans); i++ {
		if spans[i].lo != spans[i-1].hi {
			return false
		}
	}
	tail := spans[len(spans)-1].hi
	if tail < lo || tail > hi {
		return false
	}
	if !d.forwardStraightTail(tail, hi) {
		return false
	}
	for b := lo; b < hi; b++ {
		if idx, ok := d.cfg.tryAt[b]; ok && (b != reg.blockStart || idx != ti) && !nested[idx] {
			return false
		}
		if hidx, ok := d.cfg.handlerAt[b]; ok {
			if hidx < 0 || hidx >= len(d.cfg.handlers) {
				return false
			}
			// Foreign and shared handler entries are not owned by this try;
			// handlers of contained nested tries are emitted by those tries.
			h := d.cfg.handlers[hidx]
			if (h.tryIndex != ti || h.start != b) && !nested[h.tryIndex] {
				return false
			}
		}
		// A compiler suspend/resume guard inside the try is safe to keep in
		// the structured body while both edges stay inside the guarded range
		// (or rejoin at hi). A user conditional in the prelude before the
		// protected range is also safe when both edges stay inside the range:
		// it is a plain guard around the try and emitRange structures it
		// without competing for try ownership. Any other conditional is user
		// control flow owned by the region emitter, so the guard must not
		// claim that range.
		if d.cfg.blockEndsConditional(b) {
			if !d.forwardSuspendGuardBlock(b) && b >= reg.blockStart {
				return false
			}
			for _, s := range d.cfg.blocks[b].succ {
				if s < lo || s > hi {
					return false
				}
			}
		}
	}
	for _, l := range d.cfg.loops {
		if l == nil || l.end <= lo || l.header >= hi {
			continue
		}
		if l.header < lo && l.end >= hi {
			continue // the enclosing loop
		}
		return false
	}
	return true
}

// handlerEnteredFromRange reports whether any block in [lo,hi) has a normal
// successor edge to handler block b.
func handlerEnteredFromRange(d *dctx, b, lo, hi int) bool {
	for x := lo; x < hi; x++ {
		if x < 0 || x >= len(d.cfg.blocks) || !d.cfg.reachable[x] {
			continue
		}
		if slices.Contains(d.cfg.blocks[x].succ, b) {
			return true
		}
	}
	return false
}

// forwardRangeTriesClosed reports whether every pending try that intersects
// [lo,hi) is either fully contained in that range or surrounds it with all
// handlers outside. A try that crosses the range boundary could not be emitted
// inside the arm without leaking ownership, so the range declines.
func (d *dctx) forwardRangeTriesClosed(lo, hi int) bool {
	for ti := range d.cfg.tries {
		if d.tryEmitted[ti] {
			continue
		}
		tr := &d.cfg.tries[ti]
		bodyTouch := tr.blockStart < hi && tr.blockEnd > lo
		handlerTouch := false
		for _, h := range tr.catches {
			end := d.cfg.handlerBodyEnd(h)
			if end <= h.start {
				end = h.end
			}
			if h.start < hi && end > lo {
				handlerTouch = true
				break
			}
		}
		if !bodyTouch && !handlerTouch {
			continue
		}
		if d.rangeOwnsTry(ti, lo, hi) {
			continue
		}
		// An enclosing try that covers the whole range and keeps its handlers
		// outside does not claim any block inside it.
		if tr.blockStart <= lo && tr.blockEnd >= hi {
			outside := true
			for _, h := range tr.catches {
				end := d.cfg.handlerBodyEnd(h)
				if end <= h.start {
					end = h.end
				}
				if h.start < hi && end > lo {
					outside = false
					break
				}
			}
			if outside {
				continue
			}
		}
		return false
	}
	return true
}

// rangeOwnsTry reports whether try ti and all its handlers lie inside [lo,hi)
// and the try has not been claimed by an earlier emission.
func (d *dctx) rangeOwnsTry(ti, lo, hi int) bool {
	if ti < 0 || ti >= len(d.cfg.tries) {
		return false
	}
	tr := &d.cfg.tries[ti]
	if tr.blockEnd <= tr.blockStart {
		// A degenerate try region has no protected blocks, so its handlers are
		// exception-table roots with no incoming edges. They can be owned by a
		// forward arm when their whole spans stay inside it: the arm emitter
		// elides pure rethrow handlers and preserves any real handler body.
		if tr.blockStart < lo || tr.blockStart > hi {
			return false
		}
		for _, h := range tr.catches {
			end := d.cfg.handlerBodyEnd(h)
			if h.start < lo || end > hi {
				return false
			}
		}
		return true
	}
	if tr.blockStart < lo || tr.blockEnd > hi {
		return false
	}
	for _, h := range tr.catches {
		end := d.cfg.handlerBodyEnd(h)
		if end <= h.start {
			end = h.end
		}
		if h.start < tr.blockEnd || h.start < lo || end <= h.start || end > hi {
			return false
		}
		// A conditional inside the protected body that branches to its own
		// handler entry is not a closed try arm: the target is the handler
		// shared continuation, not a normal post-try join. Such a shape keeps
		// the explicit fallback so the inner guard stays visible.
		if !d.handlerSharedWithNormal(h, tr) {
			for _, p := range d.cfg.blocks[h.start].pred {
				if p >= tr.blockStart && p < tr.blockEnd && d.cfg.blockEndsConditional(p) {
					return false
				}
			}
		}
	}
	return true
}

// rangeOwnsHandlerTry reports whether the handler at hidx belongs to a try
// fully inside [lo,hi).
func (d *dctx) rangeOwnsHandlerTry(hidx, lo, hi int) bool {
	if hidx < 0 || hidx >= len(d.cfg.handlers) {
		return false
	}
	return d.rangeOwnsTry(d.cfg.handlers[hidx].tryIndex, lo, hi)
}

// ownedForwardRange reports whether [lo,hi) is entered only from the branch at
// from and the branch at from is its only fallthrough entry, contains no
// already-emitted blocks, and only exits to hi, to the enclosing loop's
// continue/break targets, or forward to normal unemitted targets outside the
// region. Protected starts and handler entries are allowed only when [lo,hi)
// is exactly one self-contained try statement (see forwardTryBodyOnly). The
// returned set holds those outer targets; it is empty when every exit goes to
// hi or the loop. This keeps the rewrite conservative for nested loops and
// try/catch while allowing bodies that leave a nested range to an enclosing
// join.
func (d *dctx) ownedForwardRange(lo, hi, from int, lp *loop) (map[int]bool, bool) {
	n := len(d.cfg.blocks)
	if lo < 0 || hi <= lo || hi > n || from < 0 || from >= lo {
		return nil, false
	}
	allowTry := d.forwardTryBodyOnly(lo, hi)
	if !allowTry && lp == nil && !d.forwardRangeTriesClosed(lo, hi) {
		return nil, false
	}
	// Blocks of a sibling conditional arm are temporarily marked emitted while
	// this arm is being captured. They are not part of this arm's control flow,
	// so skip them unless the arm can actually reach them; an emitted block the
	// arm reaches still means the arm is incomplete and must stay on the
	// fallback path.
	inArm := make([]bool, n)
	inArm[lo] = true
	stack := []int{lo}
	for len(stack) > 0 {
		x := stack[len(stack)-1]
		stack = stack[:len(stack)-1]
		for _, s := range d.cfg.blocks[x].succ {
			if s >= lo && s < hi && s < n && !inArm[s] {
				inArm[s] = true
				stack = append(stack, s)
			}
		}
		for _, s := range d.cfg.exceptionSuccessors(x) {
			if s >= lo && s < hi && s < n && !inArm[s] {
				inArm[s] = true
				stack = append(stack, s)
			}
		}
	}
	var outers map[int]bool
	for b := lo; b < hi; b++ {
		if !d.cfg.reachable[b] {
			continue
		}
		if d.emitted[b] {
			if !inArm[b] {
				continue
			}
			// A handler block whose try wrapper was already elided (for
			// example a pure rethrow nested inside an awaiting guard arm) is
			// not part of the arm's normal flow. Skip it only when no normal
			// edge from inside this range can enter it.
			if _, ok := d.cfg.handlerAt[b]; ok && !handlerEnteredFromRange(d, b, lo, hi) {
				continue
			}
			return nil, false
		}
		if hidx, ok := d.cfg.handlerAt[b]; ok && !allowTry {
			if lp != nil || !d.rangeOwnsHandlerTry(hidx, lo, hi) {
				return nil, false
			}
		}
		if ti, ok := d.cfg.tryAt[b]; ok && !allowTry {
			if lp != nil || !d.rangeOwnsTry(ti, lo, hi) {
				return nil, false
			}
		}
		for _, p := range d.cfg.blocks[b].pred {
			if p < 0 || p >= n || !d.cfg.reachable[p] {
				continue
			}
			if b == lo && p == from {
				continue
			}
			if p >= lo && p < hi {
				continue
			}
			return nil, false
		}
		for _, s := range d.cfg.blocks[b].succ {
			if s == hi {
				continue
			}
			if s >= lo && s < hi {
				if d.emitted[s] && d.cfg.reachable[s] {
					return nil, false
				}
				continue
			}
			if lp != nil && (s == lp.header || s == lp.end || (s == lp.latch && d.loopLatchTarget(lp, b, s))) {
				continue
			}
			if s > hi && d.normalOuterTarget(s) && (!d.emitted[s] || d.inlineTerminalExit(b, s)) {
				if outers == nil {
					outers = map[int]bool{}
				}
				outers[s] = true
				continue
			}
			return nil, false
		}
	}
	return outers, true
}

// emitExplicitConditional renders a conditional whose edges the linear walk
// cannot express. The taken edge is always a goto; the other edge is the
// fallthrough when that block follows linearly and a goto otherwise.
func (d *dctx) emitExplicitConditional(cond Expr, t, f int) {
	switch {
	case t == f || f >= len(d.cfg.blocks) || !d.cfg.reachable[f]:
		// A single live successor: the conditional does not split the flow.
		d.emit(&If{Cond: cond, Then: []Stmt{d.gotoStmt(t)}})
	case d.emitted[f]:
		// Both edges leave the linear walk; keep them explicit.
		d.emit(&If{Cond: cond, Then: []Stmt{d.gotoStmt(t)}, Else: []Stmt{d.gotoStmt(f)}})
	default:
		// The false edge is the next block in the linear walk.
		d.emit(&If{Cond: cond, Then: []Stmt{d.gotoStmt(t)}})
	}
}

// forEachStmt visits every statement in a tree, including statements nested in
// structured constructs.
func forEachStmt(stmts []Stmt, fn func(Stmt)) {
	var walk func([]Stmt)
	walk = func(list []Stmt) {
		for _, s := range list {
			fn(s)
			switch x := s.(type) {
			case *If:
				walk(x.Then)
				walk(x.Else)
			case *While:
				walk(x.Body)
			case *DoWhile:
				walk(x.Body)
			case *For:
				walk(x.Init)
				walk(x.Post)
				walk(x.Body)
			case *ForOf:
				walk(x.Body)
			case *Switch:
				for _, c := range x.Cases {
					walk(c.Body)
				}
			case *Try:
				walk(x.Body)
				for _, c := range x.Catches {
					walk(c.Body)
				}
				walk(x.Finally)
			}
		}
	}
	walk(stmts)
}
