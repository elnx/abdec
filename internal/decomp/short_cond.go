package decomp

import (
	"fmt"
	"maps"
	"math/big"
	"strconv"
	"strings"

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
	if d.cfg == nil {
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
	// Never steal loop headers.
	if d.cfg.loops[i] != nil || d.cfg.loops[i+1] != nil {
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
	// The block after the second test is normally the short-circuit success
	// path, but a conditional there can be either another test in the same
	// chain or a nested conditional body. A join lets the branch-set proof
	// below distinguish them; only joinless early exits keep rejecting it.
	fall2Cond := false
	if next := blocks[fall2]; len(next.insts) > 0 {
		nl := next.insts[len(next.insts)-1]
		fall2Cond = nl.Insn != nil && nl.Insn.Jump && nl.Insn.Cond
	}
	// Both tests must be forward branches; backward edges belong to loops.
	if target1 <= i || target2 <= i {
		return 0, false
	}

	// Probe the two test blocks in a scratch context. The first test runs
	// unconditionally, so its prologue statements (such as a hoisted call
	// temporary) can be emitted before the conditional. The second test only
	// runs when the first does not short-circuit, so it must stay a pure
	// expression inlined into the condition.
	probe := *d
	probe.env = d.env.clone()
	probe.stmts = nil
	probe.notes = append([]string(nil), d.notes...)
	probe.used = maps.Clone(d.used)
	probe.decls = maps.Clone(d.decls)
	probe.need = maps.Clone(d.need)
	probe.declValued = maps.Clone(d.declValued)
	probe.scopeStack = append([]int(nil), d.scopeStack...)
	if d.scopeDecls != nil {
		probe.scopeDecls = make(map[string][]int, len(d.scopeDecls))
		for name, scopes := range d.scopeDecls {
			probe.scopeDecls[name] = append([]int(nil), scopes...)
		}
	}
	test1, prologue, ok := probe.shortCondOperand(b1, true)
	if !ok {
		return 0, false
	}
	// The second test only runs when the first does not short-circuit. Its
	// register writes are part of that conditional test expression and must
	// not leak into the post-condition environment or branch base state.
	probe2 := probe
	probe2.env = probe.env.clone()
	test2, _, ok := probe2.shortCondOperand(b2, false)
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

	// Inside a loop, only recover a condition whose outcomes stay within the
	// current loop body. A guard that leaves the loop is owned by the loop
	// emitter, which translates exits into break/continue.
	if lp != nil {
		if i == lp.header || trueBlk <= lp.header || trueBlk >= lp.end ||
			falseBlk <= lp.header || falseBlk >= lp.end {
			return 0, false
		}
	}

	// Decide how the construct leaves the current range.
	join := -1
	if d.cfg.ipdom != nil {
		join = d.cfg.ipdom[i]
	}
	if join >= 0 && join <= i {
		return 0, false
	}
	trueTerm := d.immediateTerminal(trueBlk)
	falseTerm := d.immediateTerminal(falseBlk)
	if join < 0 && !trueTerm && !falseTerm {
		// A branch arm that contains early returns has no single
		// postdominator, so ipdom is unavailable. Recover a forward join
		// when both short-circuit outcomes have closed arms that either
		// terminate or reach the same merge block.
		if j := d.shortCondJoinFallback(i, trueBlk, falseBlk); j > i {
			join = j
		}
	}
	useJoin := join > i && join <= hi && join < n
	if useJoin == false && join > hi && join < n && trueBlk < hi && falseBlk < hi {
		// A nested try start can split the enclosing try body just before a
		// short-circuit pair whose join lies in the outer range. Allow the
		// pair to own that full span only when the enclosing range owns the
		// join, mirroring guardArmJoin's nested-try split handling.
		if len(d.ranges) >= 2 {
			outer := d.ranges[len(d.ranges)-2]
			if join > outer.lo && join <= outer.hi {
				useJoin = true
			}
		}
	}
	if lp != nil && (!useJoin || join >= lp.end) {
		return 0, false
	}
	if fall2Cond && !useJoin {
		return 0, false
	}
	if useJoin && (trueBlk > join || falseBlk > join) {
		return 0, false
	}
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

	// Recognition is final: adopt the probed environment and its first-test
	// prologue, then emit.
	d.env = probe.env
	d.env.acc = undefinedExpr()
	d.stmts = append(d.stmts, prologue...)
	d.tempN = probe.tempN
	d.decls = probe.decls
	d.need = probe.need
	d.declValued = probe.declValued
	d.notes = probe.notes
	d.scopeDecls = probe.scopeDecls
	d.scopeStack = probe.scopeStack
	for r := range probe.used {
		d.used[r] = true
	}
	d.emitted[i] = true
	d.emitted[i+1] = true

	var next int
	if useJoin {
		next = d.emitShortCondJoin(cond, trueBlk, falseBlk, join, i, trueSet, falseSet, lp)
	} else {
		next = d.emitShortCondExit(cond, trueBlk, falseBlk, trueTerm, falseTerm, i+1, lp)
	}
	return next, true
}

// shortCondOperand executes the non-branch part of a test block in a scratch
// context and reports the tested operand, any unconditional prologue
// statements, and the branch polarity. The first test may emit prologue
// statements; the second test must stay expression-only so it can be inlined
// after the short-circuit operator. The final istrue/isfalse conversion is
// folded into the polarity instead of the expression so the source operator
// stays bare.
func (d *dctx) shortCondOperand(b *block, allowStmts bool) (shortCondTest, []Stmt, bool) {
	insts := b.insts
	if len(insts) < 2 {
		return shortCondTest{}, nil, false
	}
	body := insts[:len(insts)-1]
	lastBranch := insts[len(insts)-1].Insn
	if lastBranch == nil || !lastBranch.Jump || !lastBranch.Cond {
		return shortCondTest{}, nil, false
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
		// The test only normalizes the incoming accumulator; the operand was
		// produced by the predecessor blocks.
		if norm == "" || d.env.acc == nil {
			return shortCondTest{}, nil, false
		}
	}
	prevInline := d.inlineCalls
	d.inlineCalls = !allowStmts
	defer func() { d.inlineCalls = prevInline }()
	saved := d.stmts
	d.stmts = nil
	for idx := range body {
		in := &body[idx]
		if in.Insn == nil || in.Unknown || in.Insn.Jump || in.Insn.Return {
			d.stmts = saved
			return shortCondTest{}, nil, false
		}
		if m := baseMnemonic(in.Insn.Mnemonic); m == "throw" || m == "rethrow" {
			d.stmts = saved
			return shortCondTest{}, nil, false
		}
		d.exec(in)
	}
	emitted := d.stmts
	d.stmts = saved
	if !allowStmts && len(emitted) != 0 {
		return shortCondTest{}, nil, false
	}

	var jumpTruth bool
	switch branch {
	case "jnez":
		jumpTruth = norm != "callruntime.isfalse"
	case "jeqz", "jstricteqz":
		jumpTruth = norm == "callruntime.isfalse"
	default:
		return shortCondTest{}, nil, false
	}
	return shortCondTest{operand: d.acc(), jumpTruth: jumpTruth}, emitted, true
}

// shortCondJoinFallback finds a forward merge block for a short-circuit pair
// whose ipdom is unavailable because an arm contains early exits. Both outcomes
// must have closed arms: every normal edge stays forward inside the arm or
// reaches join, and an arm either terminates or reaches join. The search is
// deliberately conservative and declines at the first violating edge.
func (d *dctx) shortCondJoinFallback(i, trueBlk, falseBlk int) int {
	if d == nil || d.cfg == nil {
		return -1
	}
	n := len(d.cfg.blocks)
	reach := func(start int) map[int]bool {
		seen := map[int]bool{}
		stack := []int{start}
		for len(stack) > 0 {
			x := stack[len(stack)-1]
			stack = stack[:len(stack)-1]
			if x < 0 || x >= n || seen[x] || !d.cfg.reachable[x] {
				continue
			}
			seen[x] = true
			for _, s := range d.cfg.blocks[x].succ {
				stack = append(stack, s)
			}
		}
		return seen
	}
	ra, rb := reach(trueBlk), reach(falseBlk)
	for j := i + 1; j < n; j++ {
		if j == trueBlk || j == falseBlk || !ra[j] || !rb[j] || !d.cfg.reachable[j] {
			continue
		}
		if !d.shortCondArmClosed(i, trueBlk, falseBlk, j) ||
			!d.shortCondArmClosed(i, falseBlk, trueBlk, j) {
			continue
		}
		return j
	}
	return -1
}

// shortCondArmClosed reports whether every normal path from start either
// terminates or reaches join without crossing the sibling outcome or leaving
// the forward region (i, join).
func (d *dctx) shortCondArmClosed(i, start, other, join int) bool {
	n := len(d.cfg.blocks)
	seen := map[int]bool{}
	stack := []int{start}
	for len(stack) > 0 {
		x := stack[len(stack)-1]
		stack = stack[:len(stack)-1]
		if x == join {
			continue
		}
		if x <= i || x >= join || x == other || x >= n {
			return false
		}
		if seen[x] {
			continue
		}
		if !d.cfg.reachable[x] {
			continue
		}
		seen[x] = true
		succ := d.cfg.blocks[x].succ
		if len(succ) == 0 {
			continue
		}
		for _, s := range succ {
			if s == join {
				continue
			}
			if s == other || s <= i || s >= join || s <= x {
				return false
			}
			stack = append(stack, s)
		}
	}
	return seen[start]
}

// emitShortCondJoin emits a two-outcome If whose branches meet at join.
func (d *dctx) emitShortCondJoin(cond Expr, trueBlk, falseBlk, join, i int, trueSet, falseSet map[int]bool, lp *loop) int {
	lo := min(trueBlk, min(falseBlk, join))
	hii := max(join, max(trueBlk, falseBlk))
	regs := d.cfg.writtenRegs(lo, hii)
	if anonymousLambdaMethod(d.m) {
		d.materialize(regs)
	} else {
		subst := d.materializeSubst(regs)
		cond = replaceExprMap(cond, subst)
		d.env.acc = replaceExprMap(d.env.acc, subst)
	}
	accName := fmt.Sprintf("$acc%d", d.tempN)
	d.tempN++
	d.setLet(accName, d.acc())
	base := d.env.clone()
	base.acc = varExpr(accName)

	switch {
	case trueBlk == join:
		d.emit(&If{Cond: negate(cond), Then: d.shortCondBranchBody(falseBlk, join, falseSet, base, regs, accName, lp)})
	case falseBlk == join:
		d.emit(&If{Cond: cond, Then: d.shortCondBranchBody(trueBlk, join, trueSet, base, regs, accName, lp)})
	default:
		d.emit(&If{
			Cond: cond,
			Then: d.shortCondBranchBody(trueBlk, join, trueSet, base, regs, accName, lp),
			Else: d.shortCondBranchBody(falseBlk, join, falseSet, base, regs, accName, lp),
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
		for _, s := range d.cfg.exceptionSuccessors(x) {
			if s < start || s >= stop || !d.armOwnsHandler(s, start, stop) {
				continue
			}
			if s == other {
				return nil, false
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
func (d *dctx) shortCondBranchBody(start, stop int, set map[int]bool, base *env, regs map[uint32]bool, accName string, lp *loop) []Stmt {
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
	out := d.capture(func() { d.emitRange(start, stop, lp) })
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
func (d *dctx) emitShortCondExit(cond Expr, trueBlk, falseBlk int, trueTerm, falseTerm bool, minNext int, lp *loop) int {
	body := func(start int) []Stmt {
		saved := d.env
		d.env = d.env.clone()
		out := d.capture(func() { d.emitRange(start, start+1, lp) })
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

// simplifyBoolConditions folds compiler boolean materialization into source
// conditions. ArkTS lowers truthiness tests to `!!x`, boolean selects to
// `x ? true : false` / `x ? false : true`, and branch conditions often keep
// that form after control-flow recovery. In a condition context only truthiness
// matters, so `!!x` becomes `x` and a boolean ternary becomes `!x` or `x`; in
// value contexts only exact boolean rewrites are applied (for example
// `!!x ? false : true` -> `!x`).
func simplifyBoolConditions(stmts []Stmt) []Stmt {
	for _, s := range stmts {
		simplifyBoolStmt(s)
	}
	return foldCompilerConditions(stmts)
}

func simplifyBoolStmt(s Stmt) {
	switch x := s.(type) {
	case *Let:
		x.Value = simplifyBoolValue(x.Value)
	case *Assign:
		x.Target = simplifyBoolValue(x.Target)
		x.Value = simplifyBoolValue(x.Value)
	case *ExprStmt:
		x.Value = simplifyBoolValue(x.Value)
	case *Return:
		x.Value = simplifyBoolValue(x.Value)
	case *Throw:
		x.Value = simplifyBoolValue(x.Value)
	case *If:
		x.Cond = simplifyBoolCond(x.Cond)
		for _, c := range x.Then {
			simplifyBoolStmt(c)
		}
		for _, c := range x.Else {
			simplifyBoolStmt(c)
		}
	case *While:
		x.Cond = simplifyBoolCond(x.Cond)
		for _, c := range x.Body {
			simplifyBoolStmt(c)
		}
	case *DoWhile:
		x.Cond = simplifyBoolCond(x.Cond)
		for _, c := range x.Body {
			simplifyBoolStmt(c)
		}
	case *For:
		for _, c := range x.Init {
			simplifyBoolStmt(c)
		}
		x.Cond = simplifyBoolCond(x.Cond)
		for _, c := range x.Post {
			simplifyBoolStmt(c)
		}
		for _, c := range x.Body {
			simplifyBoolStmt(c)
		}
	case *ForOf:
		x.Iterable = simplifyBoolValue(x.Iterable)
		for _, c := range x.Body {
			simplifyBoolStmt(c)
		}
	case *Switch:
		x.Discriminant = simplifyBoolValue(x.Discriminant)
		for i := range x.Cases {
			x.Cases[i].Value = simplifyBoolValue(x.Cases[i].Value)
			for _, c := range x.Cases[i].Body {
				simplifyBoolStmt(c)
			}
		}
	case *Try:
		for _, c := range x.Body {
			simplifyBoolStmt(c)
		}
		for i := range x.Catches {
			for _, c := range x.Catches[i].Body {
				simplifyBoolStmt(c)
			}
		}
		for _, c := range x.Finally {
			simplifyBoolStmt(c)
		}
	}
}

// simplifyBoolCond returns an expression with the same truthiness as e.
func simplifyBoolCond(e Expr) Expr {
	switch x := e.(type) {
	case nil:
		return nil
	case *Un:
		switch x.Op {
		case "!!":
			return simplifyBoolCond(x.X)
		case "!":
			return negateTruthiness(simplifyBoolCond(x.X))
		}
	case *Ternary:
		cond := simplifyBoolCond(x.Cond)
		then := simplifyBoolCond(x.Then)
		els := simplifyBoolCond(x.Else)
		if v, ok := constCondition(cond); ok {
			if v {
				return then
			}
			return els
		}
		if exprEqual(then, els) && tempSafe(cond) {
			return then
		}
		if isBoolConstExpr(then, false) && isBoolConstExpr(els, true) {
			return negateTruthiness(cond)
		}
		if isBoolConstExpr(then, true) && isBoolConstExpr(els, false) {
			return cond
		}
		return &Ternary{Cond: cond, Then: then, Else: els}
	case *Bin:
		if x.Op == "&&" || x.Op == "||" {
			l := simplifyBoolCond(x.L)
			r := simplifyBoolCond(x.R)
			if v, ok := evalConstExpr(l); ok {
				if x.Op == "&&" && !v.truthy() {
					return l
				}
				if x.Op == "||" && v.truthy() {
					return l
				}
				return r
			}
			if v, ok := evalConstExpr(r); ok {
				if x.Op == "&&" && v.truthy() {
					return l
				}
				if x.Op == "||" && !v.truthy() {
					return l
				}
				if tempSafe(l) {
					return r
				}
			}
			return &Bin{Op: x.Op, L: l, R: r}
		}
	}
	return simplifyBoolValue(e)
}

// simplifyBoolValue returns an expression with the same exact value as e,
// applying only transformations that preserve a boolean result.
func simplifyBoolValue(e Expr) Expr {
	switch x := e.(type) {
	case nil, *Const, *Var, *Raw:
		return e
	case *Un:
		switch x.Op {
		case "!":
			return negateBoolValue(simplifyBoolCond(x.X))
		case "!!":
			return boolCoerce(simplifyBoolCond(x.X))
		default:
			x.X = simplifyBoolValue(x.X)
			return x
		}
	case *Ternary:
		cond := simplifyBoolCond(x.Cond)
		then := simplifyBoolValue(x.Then)
		els := simplifyBoolValue(x.Else)
		if v, ok := constCondition(cond); ok {
			if v {
				return then
			}
			return els
		}
		if exprEqual(then, els) && tempSafe(cond) {
			return then
		}
		if isBoolConstExpr(then, false) && isBoolConstExpr(els, true) {
			return negateBoolValue(cond)
		}
		if isBoolConstExpr(then, true) && isBoolConstExpr(els, false) {
			return boolCoerce(cond)
		}
		return &Ternary{Cond: cond, Then: then, Else: els}
	case *Bin:
		x.L = simplifyBoolValue(x.L)
		x.R = simplifyBoolValue(x.R)
		return x
	case *Prop:
		x.Obj = simplifyBoolValue(x.Obj)
		return x
	case *Index:
		x.Obj = simplifyBoolValue(x.Obj)
		x.Idx = simplifyBoolValue(x.Idx)
		return x
	case *Call:
		x.Callee = simplifyBoolValue(x.Callee)
		for i := range x.Args {
			x.Args[i] = simplifyBoolValue(x.Args[i])
		}
		return x
	case *New:
		x.Callee = simplifyBoolValue(x.Callee)
		for i := range x.Args {
			x.Args[i] = simplifyBoolValue(x.Args[i])
		}
		return x
	case *ObjectLit:
		for i := range x.Fields {
			x.Fields[i].Value = simplifyBoolValue(x.Fields[i].Value)
		}
		return x
	case *ArrayLit:
		for i := range x.Elems {
			x.Elems[i] = simplifyBoolValue(x.Elems[i])
		}
		return x
	case *Await:
		x.X = simplifyBoolValue(x.X)
		return x
	case *Cast:
		x.X = simplifyBoolValue(x.X)
		return x
	case *ProtocolExpr:
		x.Target = simplifyBoolValue(x.Target)
		return x
	}
	return e
}

// negateTruthiness returns an expression whose truthiness is the negation of
// e's truthiness.
func negateTruthiness(e Expr) Expr {
	if u, ok := e.(*Un); ok && u.Op == "!" {
		return u.X
	}
	if b, ok := flipEqualityOp(e); ok {
		return b
	}
	return &Un{Op: "!", X: e}
}

// negateBoolValue returns an expression with the exact boolean value of !e.
func negateBoolValue(e Expr) Expr {
	if u, ok := e.(*Un); ok {
		switch u.Op {
		case "!!":
			return &Un{Op: "!", X: u.X}
		case "!":
			return boolCoerce(u.X)
		}
	}
	if b, ok := flipEqualityOp(e); ok {
		return b
	}
	return &Un{Op: "!", X: e}
}

// boolCoerce returns an expression with the exact boolean value !!e.
func boolCoerce(e Expr) Expr {
	if isBoolValued(e) {
		return e
	}
	return &Un{Op: "!!", X: e}
}

// isBoolValued reports whether e always evaluates to a boolean. Logical
// operators are included only when both operands are boolean-valued, because
// `a || b` returns one of its operands.
func isBoolValued(e Expr) bool {
	switch x := e.(type) {
	case *Const:
		return x.Text == "true" || x.Text == "false"
	case *Un:
		return x.Op == "!" || x.Op == "!!"
	case *Bin:
		switch x.Op {
		case "==", "!=", "===", "!==", "<", ">", "<=", ">=", "in", "instanceof":
			return true
		case "&&", "||":
			return isBoolValued(x.L) && isBoolValued(x.R)
		}
	case *Ternary:
		return isBoolValued(x.Then) && isBoolValued(x.Else)
	}
	return false
}

func flipEqualityOp(e Expr) (Expr, bool) {
	b, ok := e.(*Bin)
	if !ok {
		return nil, false
	}
	switch b.Op {
	case "==":
		return &Bin{Op: "!=", L: b.L, R: b.R}, true
	case "!=":
		return &Bin{Op: "==", L: b.L, R: b.R}, true
	case "===":
		return &Bin{Op: "!==", L: b.L, R: b.R}, true
	case "!==":
		return &Bin{Op: "===", L: b.L, R: b.R}, true
	}
	return nil, false
}

func isBoolConstExpr(e Expr, v bool) bool {
	c, ok := e.(*Const)
	if !ok {
		return false
	}
	if v {
		return c.Text == "true"
	}
	return c.Text == "false"
}

// constValue is a primitive literal value used only for provable condition
// folding. Runtime references, property reads, calls and conversions are never
// treated as constants.
type constValue struct {
	kind uint8
	b    bool
	num  float64
	str  string
	big  *big.Int
}

const (
	constUndefined uint8 = iota
	constNull
	constBool
	constNumber
	constString
	constBigInt
)

func (v constValue) truthy() bool {
	switch v.kind {
	case constUndefined, constNull:
		return false
	case constBool:
		return v.b
	case constNumber:
		return v.num != 0
	case constString:
		return v.str != ""
	case constBigInt:
		return v.big != nil && v.big.Sign() != 0
	}
	return false
}

func (v constValue) typeName() string {
	switch v.kind {
	case constUndefined:
		return "undefined"
	case constNull:
		return "object"
	case constBool:
		return "boolean"
	case constNumber:
		return "number"
	case constString:
		return "string"
	case constBigInt:
		return "bigint"
	}
	return ""
}

func unquoteConstString(text string) (string, bool) {
	if len(text) < 2 || (text[0] != '"' && text[0] != '\'') || text[len(text)-1] != text[0] {
		return "", false
	}
	if text[0] == '\'' {
		text = `"` + strings.ReplaceAll(text[1:len(text)-1], `"`, `\"`) + `"`
	}
	s, err := strconv.Unquote(text)
	if err != nil {
		return "", false
	}
	return s, true
}

func parseConstValue(e Expr) (constValue, bool) {
	c, ok := e.(*Const)
	if !ok {
		return constValue{}, false
	}
	switch c.Text {
	case "undefined":
		return constValue{kind: constUndefined}, true
	case "null":
		return constValue{kind: constNull}, true
	case "true":
		return constValue{kind: constBool, b: true}, true
	case "false":
		return constValue{kind: constBool, b: false}, true
	}
	if s, ok := unquoteConstString(c.Text); ok {
		return constValue{kind: constString, str: s}, true
	}
	if text := strings.TrimSpace(c.Text); len(text) >= 2 && text[len(text)-1] == 'n' &&
		strings.ContainsRune("0123456789+-", rune(text[0])) {
		if b, ok := new(big.Int).SetString(text[:len(text)-1], 0); ok {
			return constValue{kind: constBigInt, big: b}, true
		}
	}
	if c.Text != "" && strings.ContainsRune("0123456789+-.", rune(c.Text[0])) {
		if f, err := strconv.ParseFloat(c.Text, 64); err == nil {
			return constValue{kind: constNumber, num: f}, true
		}
	}
	return constValue{}, false
}

// evalConstExpr evaluates an expression built only from literal primitives and
// operators whose result is independent of runtime bindings. Short-circuit
// operators may fold when their decisive left operand is known, because the
// unneeded right operand is not evaluated at runtime either.
func evalConstExpr(e Expr) (constValue, bool) {
	switch x := e.(type) {
	case *Const:
		return parseConstValue(x)
	case *Un:
		switch strings.TrimSpace(x.Op) {
		case "!":
			v, ok := evalConstExpr(x.X)
			if !ok {
				return constValue{}, false
			}
			return constValue{kind: constBool, b: !v.truthy()}, true
		case "!!":
			v, ok := evalConstExpr(x.X)
			if !ok {
				return constValue{}, false
			}
			return constValue{kind: constBool, b: v.truthy()}, true
		case "-":
			v, ok := evalConstExpr(x.X)
			if !ok {
				return constValue{}, false
			}
			if v.kind == constNumber {
				return constValue{kind: constNumber, num: -v.num}, true
			}
			if v.kind == constBigInt && v.big != nil {
				return constValue{kind: constBigInt, big: new(big.Int).Neg(v.big)}, true
			}
			return constValue{}, false
		case "+":
			v, ok := evalConstExpr(x.X)
			if !ok {
				return constValue{}, false
			}
			if v.kind == constNumber || v.kind == constBigInt {
				return v, true
			}
			return constValue{}, false
		case "typeof":
			v, ok := evalConstExpr(x.X)
			if !ok {
				return constValue{}, false
			}
			return constValue{kind: constString, str: v.typeName()}, true
		case "void":
			if _, ok := evalConstExpr(x.X); !ok {
				return constValue{}, false
			}
			return constValue{kind: constUndefined}, true
		}
	case *Bin:
		switch x.Op {
		case "&&":
			l, ok := evalConstExpr(x.L)
			if !ok {
				return constValue{}, false
			}
			if !l.truthy() {
				return l, true
			}
			return evalConstExpr(x.R)
		case "||":
			l, ok := evalConstExpr(x.L)
			if !ok {
				return constValue{}, false
			}
			if l.truthy() {
				return l, true
			}
			return evalConstExpr(x.R)
		case "===", "!==", "==", "!=":
			l, lok := evalConstExpr(x.L)
			r, rok := evalConstExpr(x.R)
			if !lok || !rok {
				return constValue{}, false
			}
			eq, ok := constEqual(l, r, x.Op == "==" || x.Op == "!=")
			if !ok {
				return constValue{}, false
			}
			if x.Op == "!==" || x.Op == "!=" {
				eq = !eq
			}
			return constValue{kind: constBool, b: eq}, true
		case "<", "<=", ">", ">=":
			l, lok := evalConstExpr(x.L)
			r, rok := evalConstExpr(x.R)
			if !lok || !rok {
				return constValue{}, false
			}
			if l.kind == constNumber && r.kind == constNumber {
				switch x.Op {
				case "<":
					return constValue{kind: constBool, b: l.num < r.num}, true
				case "<=":
					return constValue{kind: constBool, b: l.num <= r.num}, true
				case ">":
					return constValue{kind: constBool, b: l.num > r.num}, true
				case ">=":
					return constValue{kind: constBool, b: l.num >= r.num}, true
				}
			}
			if l.kind == constBigInt && r.kind == constBigInt && l.big != nil && r.big != nil {
				cmp := l.big.Cmp(r.big)
				switch x.Op {
				case "<":
					return constValue{kind: constBool, b: cmp < 0}, true
				case "<=":
					return constValue{kind: constBool, b: cmp <= 0}, true
				case ">":
					return constValue{kind: constBool, b: cmp > 0}, true
				case ">=":
					return constValue{kind: constBool, b: cmp >= 0}, true
				}
			}
			if l.kind == constString && r.kind == constString {
				switch x.Op {
				case "<":
					return constValue{kind: constBool, b: l.str < r.str}, true
				case "<=":
					return constValue{kind: constBool, b: l.str <= r.str}, true
				case ">":
					return constValue{kind: constBool, b: l.str > r.str}, true
				case ">=":
					return constValue{kind: constBool, b: l.str >= r.str}, true
				}
			}
		}
	}
	return constValue{}, false
}

// constEqual implements equality for literal primitives. Loose equality
// covers the same-kind and null/undefined cases; unsupported coercions stay
// unknown instead of guessing.
func constEqual(l, r constValue, loose bool) (bool, bool) {
	if !loose {
		if l.kind != r.kind {
			return false, true
		}
		switch l.kind {
		case constUndefined, constNull:
			return true, true
		case constBool:
			return l.b == r.b, true
		case constNumber:
			return l.num == r.num, true
		case constString:
			return l.str == r.str, true
		case constBigInt:
			return l.big != nil && r.big != nil && l.big.Cmp(r.big) == 0, true
		}
	}
	// Loose equality with null/undefined only matches null/undefined. Any
	// other primitive literal is never loosely equal to either.
	if (l.kind == constNull || l.kind == constUndefined) || (r.kind == constNull || r.kind == constUndefined) {
		ln := l.kind == constNull || l.kind == constUndefined
		rn := r.kind == constNull || r.kind == constUndefined
		return ln && rn, true
	}
	if l.kind != r.kind {
		return false, false
	}
	switch l.kind {
	case constUndefined, constNull:
		return true, true
	case constBool:
		return l.b == r.b, true
	case constNumber:
		return l.num == r.num, true
	case constString:
		return l.str == r.str, true
	case constBigInt:
		return l.big != nil && r.big != nil && l.big.Cmp(r.big) == 0, true
	}
	return false, false
}

func constCondition(e Expr) (bool, bool) {
	v, ok := evalConstExpr(e)
	if !ok {
		return false, false
	}
	return v.truthy(), true
}

// stmtsHaveControlFlow reports whether any nested statement defines or uses an
// unresolved label, or hides raw text that may reference one. Pruning a
// constant branch that carries such a statement could leave a goto without its
// target, so those branches stay unchanged. Plain control transfers
// (break/continue/return/throw) are local to the dead branch and do not block
// folding a provably constant condition.
func stmtsHaveControlFlow(stmts []Stmt) bool {
	found := false
	forEachStmt(stmts, func(s Stmt) {
		switch s.(type) {
		case *Label, *Goto, *RawStmt, *Throw:
			found = true
		}
	})
	return found
}

// simplifyBranchShapes folds provably constant If conditions and removes
// empty then branches without dropping condition evaluation. An
// if/then/else whose then arm is empty becomes the negated condition around
// the else arm; a lone empty then arm becomes the evaluated condition
// statement (which the later no-op pass drops when it is pure).
func simplifyBranchShapes(stmts []Stmt) []Stmt {
	out := make([]Stmt, 0, len(stmts))
	for _, s := range stmts {
		switch x := s.(type) {
		case *If:
			x.Then = simplifyBranchShapes(x.Then)
			x.Else = simplifyBranchShapes(x.Else)
			if v, ok := constCondition(x.Cond); ok {
				if v && !stmtsHaveControlFlow(x.Else) {
					out = append(out, x.Then...)
					continue
				}
				if !v && !stmtsHaveControlFlow(x.Then) {
					out = append(out, x.Else...)
					continue
				}
			}
			if len(x.Then) == 0 {
				if len(x.Else) == 0 {
					if !tempSafe(x.Cond) {
						out = append(out, &ExprStmt{Value: x.Cond})
					}
					continue
				}
				x.Cond = negateTruthiness(x.Cond)
				x.Then = x.Else
				x.Else = nil
			}
			out = append(out, x)
		case *While:
			x.Body = simplifyBranchShapes(x.Body)
			out = append(out, x)
		case *DoWhile:
			x.Body = simplifyBranchShapes(x.Body)
			out = append(out, x)
		case *For:
			x.Init = simplifyBranchShapes(x.Init)
			x.Post = simplifyBranchShapes(x.Post)
			x.Body = simplifyBranchShapes(x.Body)
			out = append(out, x)
		case *ForOf:
			x.Body = simplifyBranchShapes(x.Body)
			out = append(out, x)
		case *Switch:
			for i := range x.Cases {
				x.Cases[i].Body = simplifyBranchShapes(x.Cases[i].Body)
			}
			out = append(out, x)
		case *Try:
			x.Body = simplifyBranchShapes(x.Body)
			for i := range x.Catches {
				x.Catches[i].Body = simplifyBranchShapes(x.Catches[i].Body)
			}
			x.Finally = simplifyBranchShapes(x.Finally)
			out = append(out, x)
		default:
			out = append(out, s)
		}
	}
	return out
}
