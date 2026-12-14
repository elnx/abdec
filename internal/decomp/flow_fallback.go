package decomp

import (
	"fmt"
	"sort"
)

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

// emitCoverage emits every reachable block the structured walk left out. Each
// block gets an explicit label and entry marker, and its successors are
// expressed with gotos, so reachable code is never silently dropped.
func (d *dctx) emitCoverage() {
	n := len(d.cfg.blocks)
	for i := range n {
		if !d.cfg.reachable[i] || d.emitted[i] {
			continue
		}
		d.markJumpTarget(i)
		d.emitLabel(i, "unstructured entry")
		if l := d.cfg.loops[i]; l != nil && l.header == i && l.end > i && l.end <= n {
			d.emitLoop(l)
			continue
		}
		d.emitFlatBlock(i)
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

// flushPath emits the successors of a conditional that has no usable join. The
// tested condition always stays visible.
//
// A forward target is emitted later by the linear walk (coverage emits it if
// no enclosing range reaches it). The fallthrough block is left to the
// enclosing emitRange, so it too keeps its own structure instead of being
// flattened into straight-line code. Rewriting a forward edge into a goto
// would break the recovery passes that consume these statements (for-of and
// switch), so the condition is recorded in the diagnostic comment instead.
//
// A backward target was already emitted and the walk cannot return to it, so
// the condition and both successors become explicit gotos. Neither branch can
// disappear.
func (d *dctx) flushPath(cond Expr, t, f, hi int, lp *loop) {
	_ = hi
	_ = lp
	i := f - 1
	if t < 0 || t >= len(d.cfg.blocks) {
		d.emit(&Comment{Text: "unstructured conditional jump"})
		return
	}
	if t > i {
		d.emit(&Comment{Text: fmt.Sprintf("unstructured conditional jump: if (%s) goto block %d", exprString(cond), t)})
		return
	}
	d.emit(&Comment{Text: "unstructured conditional jump"})
	d.emitExplicitConditional(cond, t, f)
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
			}
		}
	}
	walk(stmts)
}
