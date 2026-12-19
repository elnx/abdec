package decomp

import (
	"slices"

	"github.com/elnx/abdec/internal/isa"
)

// regionShortIf represents a conditional whose condition is the short-circuit
// combination of two adjacent test blocks (blocks i and i+1). Legacy emission
// recovers this shape in recoverShortCircuitCond; the value IR models it as a
// dedicated region so the region tree owns every reachable block exactly once
// even when the two tests share an outcome block (the optional-chaining and
// nullish-check pattern).
//
// The region layout mirrors regionIf:
//   - cond is the first test block i; head is a sequence covering blocks i and
//     i+1 so coverage and walk see both leaves;
//   - then is the outcome when the combined condition is true and els is the
//     outcome when it is false (either may be nil when that outcome lands on
//     join);
//   - join is the merge block, equal to ipdom[i].
//
// The combined condition algebra works on the lifted IR branch conditions
// (true when the jump is taken):
//   - target1 == target2 != fall2: c1 || c2 (true -> target1, false -> fall2);
//   - target1 == fall2 != target2: c1 || !c2 (true -> fall2, false -> target2).
//
// The second test block must stay expression-only: its instructions are
// inlined into the right side of the combined condition so they evaluate only
// when the short-circuit operator requires, matching the original CFG order.
const regionShortIf regionKind = 6

type irShortPair struct {
	first, second     int
	join              int
	kind              string
	trueBlk, falseBlk int
	trueLo, trueHi    int
	falseLo, falseHi  int
}

// irShortPairAt recognizes a two-block short-circuit condition starting at
// block i within the range [lo,hi). It validates that both outcomes are closed
// forward arms inside (i, join) and returns the contiguous block range owned by
// each arm.
func irShortPairAt(c *cfg, i, hi int) (irShortPair, bool) {
	var pair irShortPair
	if c == nil || i < 0 || i+1 >= len(c.blocks) || i+2 >= len(c.blocks) {
		return pair, false
	}
	if hi > len(c.blocks) {
		hi = len(c.blocks)
	}
	if !c.reachable[i] || !c.reachable[i+1] {
		return pair, false
	}
	if c.loops[i] != nil || c.loops[i+1] != nil {
		return pair, false
	}
	if _, ok := c.handlerAt[i]; ok {
		return pair, false
	}
	if _, ok := c.handlerAt[i+1]; ok {
		return pair, false
	}
	if _, ok := c.tryAt[i+1]; ok {
		return pair, false
	}
	b1 := c.blocks[i]
	b2 := c.blocks[i+1]
	if len(b1.pred) != 0 {
		// Block i is the chain head only when it is not reached from the
		// second test itself; internal extra predecessors are still fine.
	}
	if len(b2.pred) != 1 || b2.pred[0] != i {
		return pair, false
	}
	l1, l2 := irBlockLastInst(b1), irBlockLastInst(b2)
	if l1 == nil || l2 == nil || !l1.Insn.Jump || !l1.Insn.Cond ||
		!l2.Insn.Jump || !l2.Insn.Cond {
		return pair, false
	}
	t1 := c.blockAtOffset(l1.Target)
	t2 := c.blockAtOffset(l2.Target)
	if t1 <= i+1 || t2 <= i+1 || t1 >= len(c.blocks) || t2 >= len(c.blocks) {
		return pair, false
	}
	fall2 := i + 2
	join := c.ipdom[i]
	if join <= i+1 || join > hi || join >= len(c.blocks) {
		return pair, false
	}
	var trueBlk, falseBlk int
	switch {
	case t1 == t2 && t1 != fall2:
		pair.kind = "or"
		trueBlk, falseBlk = t1, fall2
	case t1 == fall2 && t1 != t2:
		if t2 == join {
			// The false outcome is the join, so prefer the positive body
			// condition `c1 || !c2` and render a plain if without negation.
			pair.kind = "orNot"
			trueBlk, falseBlk = t1, t2
		} else {
			// Prefer the positive target as the true outcome so the combined
			// condition keeps the canonical "!== null && !== undefined" shape.
			pair.kind = "and"
			trueBlk, falseBlk = t2, fall2
		}
	default:
		return pair, false
	}
	if trueBlk == falseBlk || trueBlk < i+2 || falseBlk < i+2 {
		return pair, false
	}
	if trueBlk > join || falseBlk > join {
		return pair, false
	}
	pair.first, pair.second, pair.join = i, i+1, join
	pair.trueBlk, pair.falseBlk = trueBlk, falseBlk

	collectArm := func(start, other int) (map[int]bool, int, int, bool) {
		if start == join {
			return nil, -1, -1, true
		}
		if start < i+2 || start >= join || start >= len(c.blocks) || !c.reachable[start] {
			return nil, -1, -1, false
		}
		// The outcome block must be entered only from the two test blocks;
		// a phi merged with another path cannot be expressed by one arm.
		for _, p := range c.blocks[start].pred {
			if p != i && p != i+1 {
				return nil, -1, -1, false
			}
		}
		seen := map[int]bool{}
		stack := []int{start}
		for len(stack) > 0 {
			x := stack[len(stack)-1]
			stack = stack[:len(stack)-1]
			if x == join {
				continue
			}
			if x == other || x < i+2 || x >= join || x >= len(c.blocks) {
				return nil, -1, -1, false
			}
			if !c.reachable[x] || seen[x] {
				continue
			}
			seen[x] = true
			for _, s := range c.blocks[x].succ {
				if s == join {
					continue
				}
				stack = append(stack, s)
			}
		}
		if len(seen) == 0 {
			return nil, -1, -1, false
		}
		lo, hi2 := len(c.blocks), -1
		for x := range seen {
			if x < lo {
				lo = x
			}
			if x+1 > hi2 {
				hi2 = x + 1
			}
		}
		// Each arm must own a contiguous range of blocks so the regular
		// region parser can structure nested conditionals and loops inside.
		for x := lo; x < hi2; x++ {
			if c.reachable[x] && !seen[x] {
				return nil, -1, -1, false
			}
		}
		return seen, lo, hi2, true
	}
	tset, tlo, thi, ok := collectArm(trueBlk, falseBlk)
	if !ok {
		return pair, false
	}
	fset, flo, fhi, ok := collectArm(falseBlk, trueBlk)
	if !ok {
		return pair, false
	}
	for b := i + 2; b < join; b++ {
		if !c.reachable[b] {
			continue
		}
		inT := tset != nil && tset[b]
		inF := fset != nil && fset[b]
		if inT == inF {
			return pair, false
		}
	}
	hasEdge := func(pred, succ int) bool {
		return slices.Contains(c.blocks[pred].succ, succ)
	}
	if !hasEdge(i, trueBlk) && !hasEdge(i+1, trueBlk) {
		return pair, false
	}
	if !hasEdge(i, falseBlk) && !hasEdge(i+1, falseBlk) {
		return pair, false
	}
	pair.trueLo, pair.trueHi = tlo, thi
	pair.falseLo, pair.falseHi = flo, fhi
	return pair, true
}

func irBlockLastInst(b *block) *isa.Inst {
	if b == nil || len(b.insts) == 0 {
		return nil
	}
	return &b.insts[len(b.insts)-1]
}

// parseShortIf builds a regionShortIf when blocks i and i+1 form a short-circuit
// condition whose outcomes cover the block range up to their postdominator.
func (b *irRegionBuilder) parseShortIf(i, hi int) *region {
	pair, ok := irShortPairAt(b.c, i, hi)
	if !ok {
		return nil
	}
	if b.claimed[i] || b.claimed[i+1] {
		return nil
	}
	checkArm := func(lo, hi2 int) bool {
		if lo < 0 {
			return true
		}
		for x := lo; x < hi2; x++ {
			if x >= 0 && x < len(b.claimed) && b.c.reachable[x] && b.claimed[x] {
				return false
			}
		}
		return true
	}
	if !checkArm(pair.trueLo, pair.trueHi) || !checkArm(pair.falseLo, pair.falseHi) {
		return nil
	}
	var thenR, elsR *region
	if pair.trueLo >= 0 {
		thenR = b.parse(pair.trueLo, pair.trueHi)
	}
	if pair.falseLo >= 0 {
		elsR = b.parse(pair.falseLo, pair.falseHi)
	}
	b.claim(i)
	b.claim(i + 1)
	head := &region{kind: regionSeq, lo: i, hi: i + 2, children: []*region{
		{kind: regionBlock, lo: i, hi: i + 1},
		{kind: regionBlock, lo: i + 1, hi: i + 2},
	}}
	return &region{kind: regionShortIf, lo: i, hi: pair.join, cond: i, head: head, then: thenR, els: elsR, join: pair.join}
}

// emitShortIf renders a two-test short-circuit condition as a single If with a
// combined boolean expression and the two outcome arms.
func (e *irEmitter) emitShortIf(r *region, next int) bool {
	if e == nil || e.d == nil || e.d.cfg == nil || e.meth == nil || r == nil || r.kind != regionShortIf {
		return false
	}
	i := r.cond
	if i < 0 || r.lo != i || r.join <= i+1 || r.join >= len(e.meth.Blocks) {
		return false
	}
	pair, ok := irShortPairAt(e.d.cfg, i, r.join)
	if !ok || pair.join != r.join {
		return false
	}
	if pair.trueBlk == r.join {
		if r.then != nil {
			return false
		}
	} else if r.then == nil || r.then.lo != pair.trueBlk {
		return false
	}
	if pair.falseBlk == r.join {
		if r.els != nil {
			return false
		}
	} else if r.els == nil || r.els.lo != pair.falseBlk {
		return false
	}
	head := e.meth.Blocks[i]
	second := e.meth.Blocks[i+1]
	if head == nil || second == nil || head.Cond == nil || second.Cond == nil {
		return false
	}
	if len(second.Phis) != 0 {
		return false
	}
	// The second test expression is only evaluated when the first does not
	// short-circuit. Its instructions are inlined into the right side of the
	// combined condition, so every effect must belong to the condition chain
	// and its value must be single-use.
	if !irShortSecondInlinable(second) {
		return false
	}
	for _, in := range head.Insns {
		if !e.emitInsn(in) {
			return false
		}
	}
	c1 := e.expr(head.Cond)
	c2 := e.expr(second.Cond)
	var cond Expr
	switch pair.kind {
	case "or":
		cond = &Bin{Op: "||", L: c1, R: c2}
	case "orNot":
		cond = &Bin{Op: "||", L: c1, R: negate(c2)}
	case "and":
		cond = &Bin{Op: "&&", L: negate(c1), R: c2}
	default:
		return false
	}
	truePreds := irShortTestPreds(e.d.cfg.blocks, i, pair.trueBlk)
	falsePreds := irShortTestPreds(e.d.cfg.blocks, i, pair.falseBlk)
	thenBody, ok := e.captureShortArm(r.then, pair.trueBlk, pair.join, truePreds)
	if !ok {
		return false
	}
	elseBody, ok := e.captureShortArm(r.els, pair.falseBlk, pair.join, falsePreds)
	if !ok {
		return false
	}
	switch {
	case r.then == nil && r.els == nil:
		return false
	case r.then == nil:
		if len(thenBody) == 0 {
			if len(elseBody) == 0 {
				return true
			}
			e.d.emit(&If{Cond: negate(cond), Then: elseBody})
			return true
		}
		if len(elseBody) > 0 && endsTerminal(elseBody) {
			e.d.emit(&If{Cond: negate(cond), Then: elseBody})
			e.emitStmts(thenBody)
			return true
		}
		e.d.emit(&If{Cond: cond, Then: thenBody, Else: elseBody})
	case r.els == nil:
		if len(elseBody) == 0 {
			if len(thenBody) == 0 {
				return true
			}
			e.d.emit(&If{Cond: cond, Then: thenBody})
			return true
		}
		if len(thenBody) > 0 && endsTerminal(thenBody) {
			e.d.emit(&If{Cond: cond, Then: thenBody})
			e.emitStmts(elseBody)
			return true
		}
		e.d.emit(&If{Cond: cond, Then: thenBody, Else: elseBody})
	default:
		e.d.emit(&If{Cond: cond, Then: thenBody, Else: elseBody})
	}
	return true
}

func irShortTestPreds(blocks []*block, i, outcome int) []int {
	var out []int
	for _, p := range []int{i, i + 1} {
		if p < 0 || p >= len(blocks) {
			continue
		}
		if slices.Contains(blocks[p].succ, outcome) {
			out = append(out, p)
		}
	}
	return out
}

func (e *irEmitter) captureShortArm(child *region, outcome, join int, preds []int) ([]Stmt, bool) {
	saved := e.d.stmts
	e.d.stmts = nil
	ok := true
	if outcome == join {
		ok = e.emitShortDirectJoinWrites(join, preds)
		if !ok {
		}
	} else if child == nil {
		ok = false
	} else if outcome < 0 || outcome >= len(e.meth.Blocks) {
		ok = false
	} else if len(e.meth.Blocks[outcome].Phis) != 0 {
		// The outcome block is reached from both test edges; if they merge
		// differing values the combined condition cannot select between them.
		ok = false
	} else {
		ok = e.emitRegion(child, join)
		if !ok {
		}
	}
	out := e.d.stmts
	e.d.stmts = saved
	return out, ok
}

// emitShortDirectJoinWrites writes join Phis for an arm that lands directly on
// the join. When both test edges reach the join, their incoming values must be
// identical; otherwise the merged condition cannot choose between them.
func (e *irEmitter) emitShortDirectJoinWrites(join int, preds []int) bool {
	if join < 0 || join >= len(e.meth.Blocks) || len(preds) == 0 {
		return false
	}
	target := e.meth.Blocks[join]
	if target == nil {
		return false
	}
	if len(target.Phis) == 0 {
		return true
	}
	firstPred := -1
	firstIdx := -1
	for k, pi := range preds {
		if pi < 0 || pi >= len(e.meth.Blocks) {
			return false
		}
		pb := e.meth.Blocks[pi]
		idx := target.predIndex(pb)
		if idx < 0 {
			return false
		}
		if k == 0 {
			firstPred, firstIdx = pi, idx
			continue
		}
		for _, phi := range target.Phis {
			if firstIdx >= len(phi.Incoming) || idx >= len(phi.Incoming) {
				return false
			}
			if phi.Incoming[firstIdx] != phi.Incoming[idx] {
				return false
			}
		}
	}
	if firstPred < 0 || firstIdx < 0 {
		return false
	}
	e.emitPhiWrites(e.meth.Blocks[firstPred], target)
	return true
}

// irShortSecondInlinable reports whether the second short-circuit test block
// can be rendered purely as part of the combined condition expression. Every
// effectful instruction must feed the branch condition with a single inlined
// use; stores, throws, returns and materialized ordered reads cannot move into
// the condition without changing evaluation order or count.
func irShortSecondInlinable(second *irBlock) bool {
	if second == nil || second.Cond == nil {
		return false
	}
	condValues := map[*irValue]bool{}
	var addCond func(*irValue)
	addCond = func(v *irValue) {
		if v == nil || condValues[v] {
			return
		}
		condValues[v] = true
		if in := v.Def; in != nil {
			for _, a := range in.args {
				addCond(a)
			}
			addCond(in.recv)
		}
	}
	addCond(second.Cond)
	insnSet := map[*irInsn]bool{}
	for _, in := range second.Insns {
		insnSet[in] = true
	}
	for _, in := range second.Insns {
		switch in.op {
		case irOpStoreProp, irOpStoreIndex, irOpStoreGlobal, irOpStoreModule,
			irOpLexStore, irOpThrow, irOpReturn, irOpEffect:
			return false
		}
		if in.result == nil {
			if in.effect {
				return false
			}
			continue
		}
		if in.effect {
			if !condValues[in.result] {
				return false
			}
			uses := in.result.effectiveUses()
			if len(uses) > 1 {
				return false
			}
			for _, u := range uses {
				if u == nil || !insnSet[u] {
					return false
				}
			}
			continue
		}
		if in.result.materialize {
			return false
		}
	}
	return true
}
