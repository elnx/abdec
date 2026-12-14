package decomp

import (
	"fmt"
	"maps"

	"github.com/elnx/abdec/internal/isa"
)

// shortCondTest is one truth test of a short-circuit condition: the operand
// that is tested and whether the branch is taken when it is truthy.
type shortCondTest struct {
	operand   Expr
	jumpTruth bool
}

// recoverShortCircuitCond recognizes a condition built from two adjacent
// short-circuit tests and emits the corresponding If. The normal emitter
// still owns every other conditional shape.
func (d *dctx) recoverShortCircuitCond(i, hi int, lp *loop, last isa.Inst) (int, bool) {
	if d.cfg == nil || lp != nil {
		return 0, false
	}
	blocks := d.cfg.blocks
	n := len(blocks)
	if i < 0 || i+1 >= n || i+2 >= n || i+2 > hi {
		return 0, false
	}
	if d.emitted[i] || d.emitted[i+1] {
		return 0, false
	}
	if !d.cfg.reachable[i] || !d.cfg.reachable[i+1] {
		return 0, false
	}
	// Never steal loop headers or protect-region entries.
	if d.cfg.loops[i] != nil || d.cfg.loops[i+1] != nil {
		return 0, false
	}
	if _, ok := d.cfg.tryAt[i]; ok {
		return 0, false
	}
	if _, ok := d.cfg.handlerAt[i]; ok {
		return 0, false
	}

	b1 := blocks[i]
	b2 := blocks[i+1]
	last2 := b2.insts[len(b2.insts)-1]
	if last2.Insn == nil || !last2.Insn.Jump || !last2.Insn.Cond {
		return 0, false
	}
	if last.Insn == nil || !last.Insn.Jump || !last.Insn.Cond {
		return 0, false
	}

	target1 := d.cfg.blockAtOffset(last.Target)
	target2 := d.cfg.blockAtOffset(last2.Target)
	fall2 := i + 2
	if target1 < 0 || target2 < 0 || fall2 >= n {
		return 0, false
	}
	// The block after the second test is the short-circuit success path. A
	// conditional there is another test of the same chain, not a body.
	if next := blocks[fall2]; len(next.insts) > 0 {
		if nl := next.insts[len(next.insts)-1]; nl.Insn != nil && nl.Insn.Jump && nl.Insn.Cond {
			return 0, false
		}
	}
	// Both tests must be forward branches; backward edges belong to loops.
	if target1 <= i || target2 <= i {
		return 0, false
	}

	// Probe the two test blocks in a scratch context: their non-branch
	// instructions must be side-effect free, so the operands can move into
	// the condition.
	probe := *d
	probe.env = d.env.clone()
	probe.stmts = nil
	probe.used = maps.Clone(d.used)
	probe.decls = maps.Clone(d.decls)
	probe.need = maps.Clone(d.need)
	test1, ok := probe.shortCondOperand(b1)
	if !ok {
		return 0, false
	}
	test2, ok := probe.shortCondOperand(b2)
	if !ok {
		return 0, false
	}

	var op string
	var trueBlk, falseBlk int
	switch {
	case target1 == target2 && target1 != fall2:
		// Both tests branch to the short-circuit outcome.
		if test1.jumpTruth != test2.jumpTruth {
			return 0, false
		}
		if test1.jumpTruth {
			op = "||"
			trueBlk, falseBlk = target1, fall2
		} else {
			op = "&&"
			trueBlk, falseBlk = fall2, target1
		}
	case target1 == fall2 && target1 != target2:
		// The first test's target is also the second test's fallthrough.
		if test1.jumpTruth == test2.jumpTruth {
			return 0, false
		}
		if test1.jumpTruth {
			op = "||"
			trueBlk, falseBlk = target1, target2
		} else {
			op = "&&"
			trueBlk, falseBlk = target2, target1
		}
	default:
		return 0, false
	}
	// Outcomes must not alias the test blocks.
	for _, blk := range []int{trueBlk, falseBlk} {
		if blk < 0 || blk >= n || blk == i || blk == i+1 || !d.cfg.reachable[blk] || d.emitted[blk] {
			return 0, false
		}
	}
	if trueBlk == falseBlk {
		return 0, false
	}
	// A conditional predecessor feeding this block is the head of a longer
	// test chain; only the first pair belongs to the same condition.
	outcomes := map[int]bool{trueBlk: true, falseBlk: true}
	for _, p := range b1.pred {
		if p < 0 || p >= len(blocks) || p+1 != i {
			continue
		}
		pb := blocks[p]
		if len(pb.insts) == 0 {
			continue
		}
		pl := pb.insts[len(pb.insts)-1]
		if pl.Insn == nil || !pl.Insn.Jump || !pl.Insn.Cond {
			continue
		}
		if outcomes[d.cfg.blockAtOffset(pl.Target)] {
			return 0, false
		}
	}

	cond := &Bin{Op: op, L: test1.operand, R: test2.operand}

	// Decide how the construct leaves the current range.
	join := -1
	if d.cfg.ipdom != nil {
		join = d.cfg.ipdom[i]
	}
	if join > hi || (join >= 0 && join <= i) {
		return 0, false
	}
	useJoin := join > i && join <= hi && join < n
	if useJoin && (trueBlk > join || falseBlk > join) {
		return 0, false
	}
	trueTerm := d.immediateTerminal(trueBlk)
	falseTerm := d.immediateTerminal(falseBlk)
	if !useJoin {
		if !trueTerm && !falseTerm {
			return 0, false
		}
	}
	// Split the branch bodies ahead of time so a failure cannot leave the
	// context half-mutated.
	var trueSet, falseSet map[int]bool
	if useJoin {
		if trueBlk != join {
			trueSet, ok = d.shortCondBranchSet(trueBlk, falseBlk, join)
			if !ok {
				return 0, false
			}
		}
		if falseBlk != join {
			falseSet, ok = d.shortCondBranchSet(falseBlk, trueBlk, join)
			if !ok {
				return 0, false
			}
		}
	}

	// Recognition is final: adopt the probed environment (it holds the
	// prologue register copies) and emit.
	d.env = probe.env
	d.env.acc = undefinedExpr()
	for r := range probe.used {
		d.used[r] = true
	}
	d.emitted[i] = true
	d.emitted[i+1] = true

	var next int
	if useJoin {
		next = d.emitShortCondJoin(cond, trueBlk, falseBlk, join, i, trueSet, falseSet)
	} else {
		next = d.emitShortCondExit(cond, trueBlk, falseBlk, trueTerm, falseTerm, i+1)
	}
	return next, true
}

// shortCondOperand executes the non-branch part of a test block in a scratch
// context and reports the tested operand and the branch polarity. The final
// istrue/isfalse conversion is folded into the polarity instead of the
// expression so the source operator stays bare.
func (d *dctx) shortCondOperand(b *block) (shortCondTest, bool) {
	insts := b.insts
	if len(insts) < 2 {
		return shortCondTest{}, false
	}
	body := insts[:len(insts)-1]
	lastBranch := insts[len(insts)-1].Insn
	if lastBranch == nil || !lastBranch.Jump || !lastBranch.Cond {
		return shortCondTest{}, false
	}
	branch := baseMnemonic(lastBranch.Mnemonic)
	norm := ""
	if last := body[len(body)-1].Insn; last != nil {
		if m := baseMnemonic(last.Mnemonic); m == "callruntime.istrue" || m == "callruntime.isfalse" {
			norm = m
			body = body[:len(body)-1]
		}
	}
	if len(body) == 0 {
		return shortCondTest{}, false
	}
	// The operand itself must be produced in this block.
	if last := body[len(body)-1].Insn; last == nil || (last.Acc != isa.AccOut && last.Acc != isa.AccInOut) {
		return shortCondTest{}, false
	}
	saved := d.stmts
	d.stmts = nil
	for idx := range body {
		in := &body[idx]
		if in.Insn == nil || in.Unknown || in.Insn.Jump {
			d.stmts = saved
			return shortCondTest{}, false
		}
		if !shortCondPure(baseMnemonic(in.Insn.Mnemonic)) {
			d.stmts = saved
			return shortCondTest{}, false
		}
		d.exec(in)
	}
	emitted := d.stmts
	d.stmts = saved
	if len(emitted) != 0 {
		return shortCondTest{}, false
	}

	var jumpTruth bool
	switch branch {
	case "jnez":
		jumpTruth = norm != "callruntime.isfalse"
	case "jeqz", "jstricteqz":
		jumpTruth = norm == "callruntime.isfalse"
	default:
		return shortCondTest{}, false
	}
	return shortCondTest{operand: d.acc(), jumpTruth: jumpTruth}, true
}

// shortCondPure reports whether an instruction only computes a value: these
// are safe to move into a condition expression.
func shortCondPure(m string) bool {
	switch m {
	case "nop", "mov", "sta", "lda", "ldai", "fldai", "lda.str",
		"lda.null", "lda.undefined", "ldtrue", "ldfalse", "ldnull",
		"ldhole", "ldnan", "ldinfinity":
		return true
	}
	return false
}

// emitShortCondJoin emits a two-outcome If whose branches meet at join.
func (d *dctx) emitShortCondJoin(cond Expr, trueBlk, falseBlk, join, i int, trueSet, falseSet map[int]bool) int {
	lo := min4(i+1, trueBlk, falseBlk, join)
	hii := max4(i+1, trueBlk, falseBlk, join)
	regs := d.cfg.writtenRegs(lo, hii)
	d.materialize(regs)
	accName := fmt.Sprintf("$acc%d", d.tempN)
	d.tempN++
	d.setLet(accName, d.acc())
	base := d.env.clone()
	base.acc = varExpr(accName)

	switch {
	case trueBlk == join:
		d.emit(&If{Cond: negate(cond), Then: d.shortCondBranchBody(falseBlk, join, falseSet, base, regs, accName)})
	case falseBlk == join:
		d.emit(&If{Cond: cond, Then: d.shortCondBranchBody(trueBlk, join, trueSet, base, regs, accName)})
	default:
		d.emit(&If{
			Cond: cond,
			Then: d.shortCondBranchBody(trueBlk, join, trueSet, base, regs, accName),
			Else: d.shortCondBranchBody(falseBlk, join, falseSet, base, regs, accName),
		})
	}
	for _, r := range scope(regs) {
		name := d.regName(r)
		d.declare(name)
		d.env.reg[r] = varExpr(name)
	}
	d.env.acc = varExpr(accName)
	return join
}

// shortCondBranchSet returns the blocks that belong to one side of a joined
// conditional: everything reachable from start before stop, excluding the
// other outcome. Blocks outside that set are not part of this branch even
// when they sit between the two outcomes in layout order.
func (d *dctx) shortCondBranchSet(start, other, stop int) (map[int]bool, bool) {
	blocks := d.cfg.blocks
	if start < 0 || start >= stop || start >= len(blocks) || other == start {
		return nil, false
	}
	seen := map[int]bool{}
	stack := []int{start}
	for len(stack) > 0 {
		x := stack[len(stack)-1]
		stack = stack[:len(stack)-1]
		if x == other || x < start || x >= stop || x >= len(blocks) || seen[x] {
			if x == other {
				return nil, false
			}
			continue
		}
		seen[x] = true
		for _, s := range blocks[x].succ {
			if s == stop {
				continue
			}
			if s == other {
				return nil, false
			}
			if s < start || s >= stop {
				continue
			}
			stack = append(stack, s)
		}
	}
	if len(seen) == 0 {
		return nil, false
	}
	return seen, true
}

// shortCondBranchBody emits one side of a joined conditional. Blocks that do
// not belong to the branch are hidden from emitRange so a linear scan cannot
// leak the other arm into this body.
func (d *dctx) shortCondBranchBody(start, stop int, set map[int]bool, base *env, regs map[uint32]bool, accName string) []Stmt {
	saved := d.env
	d.env = base.clone()
	var forced []int
	for x := start; x < stop && x < len(d.cfg.blocks); x++ {
		if set[x] || d.emitted[x] {
			continue
		}
		d.emitted[x] = true
		forced = append(forced, x)
	}
	out := d.capture(func() { d.emitRange(start, stop, nil) })
	if !endsTerminal(out) {
		for _, r := range scope(regs) {
			name := d.regName(r)
			cur, ok := d.env.reg[r]
			if ok && !isVar(cur, name) {
				out = append(out, &Assign{Target: varExpr(name), Value: cur})
				d.env.reg[r] = varExpr(name)
			}
		}
		if d.env.acc != nil && !isVar(d.env.acc, accName) {
			out = append(out, &Assign{Target: varExpr(accName), Value: d.env.acc})
		}
	}
	for _, x := range forced {
		d.emitted[x] = false
	}
	d.env = saved
	return out
}

// emitShortCondExit emits a joinless construct: either both outcomes are
// terminal and become Then/Else, or the terminal side becomes an early exit
// and the other side is the continuation.
func (d *dctx) emitShortCondExit(cond Expr, trueBlk, falseBlk int, trueTerm, falseTerm bool, minNext int) int {
	body := func(start int) []Stmt {
		saved := d.env
		d.env = d.env.clone()
		out := d.capture(func() { d.emitRange(start, start+1, nil) })
		d.env = saved
		return out
	}
	next := minNext
	switch {
	case trueTerm && falseTerm:
		d.emit(&If{Cond: cond, Then: body(trueBlk), Else: body(falseBlk)})
	case trueTerm:
		d.emit(&If{Cond: cond, Then: body(trueBlk)})
		next = falseBlk
	case falseTerm:
		d.emit(&If{Cond: negate(cond), Then: body(falseBlk)})
		next = trueBlk
	}
	d.env.acc = undefinedExpr()
	return next
}
