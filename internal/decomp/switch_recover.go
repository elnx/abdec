package decomp

import (
	"maps"
	"sort"
	"strings"

	"github.com/elnx/abdec/internal/isa"
)

// switchTest is one equality test in a switch comparison chain: the
// conditional block, its constant case value, and the case body entry block.
type switchTest struct {
	block    int
	target   int
	value    Expr
	key      string
	inverted bool // taken branch is the no-match path; fallthrough is the case body
}

type switchClause struct {
	entry        int
	end          int  // exclusive end of the case body blocks
	value        Expr // nil means default
	continueLoop bool // exits go back to the enclosing loop header
}

type switchPlan struct {
	tests     []switchTest
	discrText string
	chainTail int // jump-to-default block consumed after the chain, or -1
	join      int // first block after the whole switch
	resume    int // block to continue emission from (join, or loop region end)
	clauses   []switchClause
}

// recoverSwitch recognizes a source-level switch from a chain of conditional
// blocks that compare one discriminant against distinct constants. It emits the
// switch and returns the first block after it; when the shape is not a switch
// it declines and lets the normal emitter handle the blocks.
func (d *dctx) recoverSwitch(i, hi int, lp *loop) (int, bool) {
	planHi := hi
	if d.switchPlanHi > planHi && i >= 0 && i < d.switchPlanHi && d.switchPlanHi <= len(d.cfg.blocks) {
		planHi = d.switchPlanHi
	}
	plan, ok := d.planSwitch(i, planHi, lp)
	if !ok {
		return 0, false
	}
	return d.emitSwitchPlan(plan, i, lp)
}

// emitSwitchPlan emits a validated switch plan. It replays the comparison-chain
// setup in the real context so the case labels and the discriminant match what
// the bytecode executes, then materializes any registers written by case
// bodies before emitting each clause.
func (d *dctx) emitSwitchPlan(plan *switchPlan, i int, lp *loop) (int, bool) {
	snap := d.snapshotSwitch()
	discr, ok := d.replaySwitchTests(plan)
	if !ok {
		d.rollbackSwitch(snap)
		return 0, false
	}
	if plan.chainTail >= 0 {
		tail := d.cfg.blocks[plan.chainTail]
		d.emitBlock(tail, true)
		d.emitted[plan.chainTail] = true
	}
	for _, t := range plan.tests {
		d.emitted[t.block] = true
	}
	loopJoin := lp != nil && plan.join == lp.header && plan.join <= i
	// Registers written inside case bodies must be materialized before the
	// switch and written back at the end of every non-terminal clause, exactly
	// like a conditional branch.
	syncRegs := map[uint32]bool{}
	for _, c := range plan.clauses {
		for r := range d.cfg.writtenRegs(c.entry, c.end) {
			syncRegs[r] = true
		}
	}
	base := d.env
	if len(syncRegs) > 0 {
		d.materialize(syncRegs)
		base = d.env
	}
	cases := make([]SwitchCase, 0, len(plan.clauses))
	for ci, c := range plan.clauses {
		// Multiple case labels can share one body block (source `case 1:
		// case 3:` grouped labels). Emit the earlier labels with an empty body
		// so the rendered switch falls through to the shared body emitted on
		// the last label of the group.
		if ci+1 < len(plan.clauses) && plan.clauses[ci+1].entry == c.entry {
			cases = append(cases, SwitchCase{Value: c.value})
			continue
		}
		d.env = base.clone()
		var body []Stmt
		continues := loopJoin || c.continueLoop
		switch {
		case continues:
			// Emitting the whole case range with the enclosing loop turns the
			// trailing back-edge to the loop header into a continue.
			body = d.capture(func() { d.emitRange(c.entry, c.end, lp) })
		case c.end > c.entry+1:
			// Multi-block case body: emit the complete CFG range so returns,
			// throws, and nested conditionals keep their structure. Jumps to the
			// switch join are the case break; rewrite them so the case does not
			// fall through into the next clause.
			body = d.capture(func() { d.emitRange(c.entry, c.end, lp) })
			body = switchCaseJoinBreak(body, plan.join)
		default:
			entry := d.cfg.blocks[c.entry]
			skipLast := switchBlockJumpsTo(entry)
			body = d.capture(func() { d.emitBlock(entry, skipLast) })
		}
		var writes []Stmt
		for _, r := range scope(syncRegs) {
			name := d.regName(r)
			cur, ok := d.env.reg[r]
			if ok && !isVar(cur, name) {
				writes = append(writes, &Assign{Target: varExpr(name), Value: cur})
				d.env.reg[r] = varExpr(name)
			}
		}
		if continues {
			if endsTerminal(body) {
				// A trailing continue still needs the register writeback before
				// it; return/throw paths have no following code.
				if n := len(body); n > 0 && len(writes) > 0 {
					if _, ok := body[n-1].(*Continue); ok {
						body = append(body[:n-1], append(writes, body[n-1])...)
					}
				}
			} else {
				body = append(body, writes...)
				body = append(body, &Continue{})
			}
		} else if !endsTerminal(body) {
			body = append(body, writes...)
			// A case that jumps/falls to the join breaks out of the switch. The
			// jump itself is not a statement, so make the break explicit;
			// without it the emitted case would fall through into the next
			// clause.
			body = append(body, &Break{})
		} else if n := len(body); n > 0 && len(writes) > 0 {
			// A multi-block case ending in a jump to the join was rewritten to
			// a trailing break; the merged-register writes still have to run
			// before leaving the clause.
			if _, ok := body[n-1].(*Break); ok {
				body = append(body[:n-1], append(writes, body[n-1])...)
			}
		}
		for k := c.entry; k < c.end; k++ {
			d.emitted[k] = true
		}
		cases = append(cases, SwitchCase{Value: c.value, Body: body})
	}
	d.env = base
	for r := range syncRegs {
		name := d.regName(r)
		d.declare(name)
		d.env.reg[r] = varExpr(name)
	}
	d.setAcc(undefinedExpr())
	d.emit(&Switch{Discriminant: discr, Cases: cases})
	hasDefault := false
	for _, c := range plan.clauses {
		if c.value == nil {
			hasDefault = true
			break
		}
	}
	if loopJoin && !hasDefault {
		// No clause matched and the chain fell through to the loop header;
		// make the header jump explicit so trailing code cannot be entered.
		d.emit(&Continue{})
	}
	return plan.resume, true
}

// planSwitch validates the comparison chain and case bodies without mutating
// the real emission state. A cloned context runs the test blocks symbolically so
// branch conditions can be evaluated exactly like the emitter does.
func (d *dctx) planSwitch(i, hi int, lp *loop) (*switchPlan, bool) {
	return d.planSwitchRegion(i, hi, lp, nil)
}

// planSwitchRegion is planSwitch with an optional region scope. When scope is
// non-nil the proven switch must consume exactly that region: the region cannot
// start before the chain, extend past the resume point, or intersect another
// structured construct whose span leaves the consumed range. The region emitter
// uses this to claim its node without rewriting a partial shape.
func (d *dctx) planSwitchRegion(i, hi int, lp *loop, scope *region) (plan *switchPlan, ok bool) {
	// The probe executes speculative code; a malformed block must decline the
	// switch, not abort the whole method.
	defer func() {
		if recover() != nil {
			plan, ok = nil, false
		}
	}()
	if hi > len(d.cfg.blocks) {
		hi = len(d.cfg.blocks)
	}
	if i < 0 || i >= hi || !d.cfg.reachable[i] || d.emitted[i] {
		return nil, false
	}
	first := d.cfg.blocks[i]
	if len(first.insts) == 0 {
		return nil, false
	}
	last := first.insts[len(first.insts)-1]
	if last.Insn == nil || !last.Insn.Jump || !last.Insn.Cond {
		return nil, false
	}
	probe := d.switchProbe()
	var tests []switchTest
	targets := map[int]bool{}
	keys := map[string]bool{}
	cursor := i
	discrText := ""
	inverted := false
	invertedTail := -1
	tailHeader := false
	for {
		if cursor < i || cursor >= hi {
			return nil, false
		}
		if !d.cfg.reachable[cursor] || d.emitted[cursor] {
			return nil, false
		}
		b := d.cfg.blocks[cursor]
		if len(b.insts) == 0 {
			return nil, false
		}
		cl := b.insts[len(b.insts)-1]
		if cl.Insn == nil || !cl.Insn.Jump || !cl.Insn.Cond {
			break
		}
		before := len(probe.stmts)
		cond := probe.probeCond(cursor)
		if cond == nil {
			return nil, false
		}
		// Generator resume guards compare $resumeMode and throw/return the
		// resumed value. Leave them to emitConditional/tryGeneratorResumeGuard
		// so the guard body is consumed instead of leaking into a switch.
		if switchExprHasResumeState(cond) || switchStmtsHaveResumeState(probe.stmts[before:]) {
			return nil, false
		}
		value, discr, ok := switchCaseCond(cond)
		if !ok {
			if lp == nil {
				break
			}
			// The branch may encode the inverse test: the taken path skips the
			// case and the fallthrough enters it. Two loop shapes use this:
			// a forward skip block (single-case switch with an explicit
			// default) and a backward jump to the loop header (the default path
			// only continues the enclosing loop, so it has no case body).
			altValue, altDiscr, altOK := switchCaseCond(negate(cond))
			if !altOK {
				if len(tests) == 0 {
					return nil, false
				}
				break
			}
			f := cursor + 1
			t := d.cfg.blockAtOffset(cl.Target)
			if t == lp.header && t < i {
				tailHeader = true
				if f >= hi || f >= len(d.cfg.blocks) || !d.cfg.reachable[f] || d.emitted[f] || targets[f] {
					return nil, false
				}
				text := exprString(altDiscr)
				if discrText == "" {
					discrText = text
				} else if text != discrText {
					return nil, false
				}
				if len(tests) == 0 && switchConstKey(altValue) == "" {
					return nil, false
				}
				key := switchCaseLabelKey(altValue)
				if key == "" || keys[key] {
					return nil, false
				}
				targets[f] = true
				keys[key] = true
				tests = append(tests, switchTest{block: cursor, target: f, value: altValue, key: key, inverted: true})
				cursor = f
				break
			}
			if len(tests) != 0 {
				return nil, false
			}
			// A single-case loop may test the inverse: the taken branch
			// skips the case and the fallthrough enters it.
			if f >= hi || f >= len(d.cfg.blocks) || !d.cfg.reachable[f] || d.emitted[f] {
				return nil, false
			}
			if t < 0 || t <= cursor || t >= hi || !d.cfg.reachable[t] || d.emitted[t] || t == f {
				return nil, false
			}
			if switchConstKey(altValue) == "" {
				return nil, false
			}
			key := switchCaseLabelKey(altValue)
			if key == "" {
				return nil, false
			}
			discrText = exprString(altDiscr)
			targets[f] = true
			keys[key] = true
			tests = append(tests, switchTest{block: cursor, target: f, value: altValue, key: key, inverted: true})
			inverted = true
			invertedTail = t
			break
		}
		// Only the first test block may produce setup statements. Later test
		// blocks must be pure comparisons, otherwise hoisting them ahead of the
		// switch would duplicate side effects.
		if len(tests) > 0 && len(probe.stmts) != before {
			return nil, false
		}
		text := exprString(discr)
		if discrText == "" {
			discrText = text
		} else if text != discrText {
			return nil, false
		}
		t := d.cfg.blockAtOffset(cl.Target)
		if t < 0 || t <= cursor || t >= hi || !d.cfg.reachable[t] || d.emitted[t] {
			return nil, false
		}
		key := switchCaseLabelKey(value)
		if key == "" || keys[key] {
			return nil, false
		}
		targets[t] = true
		keys[key] = true
		tests = append(tests, switchTest{block: cursor, target: t, value: value, key: key})
		cursor++
	}
	if tailHeader {
		if len(tests) == 0 || lp == nil || cursor >= hi {
			return nil, false
		}
		// The last test is inverted: its fallthrough is a case entry, so it is
		// expected to equal the cursor instead of being a separate chain tail.
		for _, t := range tests {
			if !t.inverted && t.target == cursor {
				return nil, false
			}
		}
	} else if inverted {
		if len(tests) != 1 {
			return nil, false
		}
	} else {
		if len(tests) == 0 {
			return nil, false
		}
		// A lone non-inverted equality test is indistinguishable from an
		// ordinary if/else (or if-without-else) and must stay on the
		// conditional path. Inverted single-test decode loops are handled by
		// the branch above; real switches have at least two case constants.
		if len(tests) < 2 {
			return nil, false
		}
		if cursor >= hi {
			return nil, false
		}
		for _, t := range tests {
			if t.target == cursor {
				return nil, false
			}
		}
	}

	cursorJump := -1
	if !inverted && !tailHeader {
		cursorBlock := d.cfg.blocks[cursor]
		if len(cursorBlock.insts) == 0 {
			return nil, false
		}
		clast := cursorBlock.insts[len(cursorBlock.insts)-1]
		if clast.Insn != nil && clast.Insn.Jump && !clast.Insn.Cond {
			cursorJump = d.cfg.blockAtOffset(clast.Target)
			if cursorJump < 0 {
				return nil, false
			}
		}
	}

	reserved := map[int]bool{}
	for _, t := range tests {
		reserved[t.block] = true
	}

	joinHint := -1
	if ip := d.cfg.ipdom[i]; ip > i && ip <= hi {
		joinHint = ip
	}
	join := -1
	chainTail := -1
	defaultEntry := -1
	if tailHeader {
		// The chain's no-match path is the loop header itself, so the switch
		// continues the enclosing loop when no clause matches.
		join = lp.header
	} else if !inverted {
		// A common join is the immediate postdominator of the first test. The
		// original emitter exposes it, so reuse that computation instead of
		// guessing a layout.
		if joinHint >= 0 {
			join = joinHint
			switch {
			case cursorJump >= 0:
				chainTail = cursor
				if cursorJump != join {
					defaultEntry = cursorJump
				}
			case cursor == join:
				// No default clause: the false path falls straight to the join.
			default:
				return nil, false
			}
		} else if lp != nil && cursorJump == lp.header {
			// The mismatch path jumps back to the enclosing loop header.
			chainTail = cursor
			join = lp.header
		} else {
			// No common postdominator: every case must terminate, or all
			// non-terminal exits must agree on one join after the case bodies.
			if cursorJump < 0 {
				return nil, false
			}
			chainTail = cursor
			defaultEntry = cursorJump
		}
	} else if joinHint >= 0 {
		join = joinHint
		if invertedTail != join {
			defaultEntry = invertedTail
		}
	} else if lp != nil && invertedTail == lp.header {
		join = lp.header
	} else {
		defaultEntry = invertedTail
	}

	if chainTail >= 0 {
		// The jump block is executed unconditionally before the switch; keep
		// it a bare jump so nothing from the default path runs early.
		if len(d.cfg.blocks[chainTail].insts) != 1 {
			return nil, false
		}
		reserved[chainTail] = true
	}
	if defaultEntry >= 0 && reserved[defaultEntry] {
		return nil, false
	}

	entries := make([]int, 0, len(tests)+1)
	seenEntry := map[int]bool{}
	for _, t := range tests {
		if seenEntry[t.target] {
			continue
		}
		seenEntry[t.target] = true
		entries = append(entries, t.target)
	}
	if defaultEntry >= 0 {
		if seenEntry[defaultEntry] {
			return nil, false
		}
		seenEntry[defaultEntry] = true
		entries = append(entries, defaultEntry)
	}
	for _, e := range entries {
		if e <= i || e >= hi || !d.cfg.reachable[e] || d.emitted[e] || reserved[e] {
			return nil, false
		}
	}

	baseConsumed := map[int]bool{}
	for _, t := range tests {
		baseConsumed[t.block] = true
	}
	if chainTail >= 0 {
		baseConsumed[chainTail] = true
	}
	for _, e := range entries {
		baseConsumed[e] = true
	}

	ranges := map[int]*switchRange{}
	owned := map[int]int{}
	for _, e := range entries {
		limit := hi
		for k := range baseConsumed {
			if k > e && k < limit {
				limit = k
			}
		}
		if joinHint > e && joinHint < limit {
			limit = joinHint
		}
		if join > i && join > e && join < limit {
			limit = join
		}
		r, ok := d.switchCaseRange(e, limit, baseConsumed, i, hi)
		if !ok {
			return nil, false
		}
		for k := range r.blocks {
			if prev, ok := owned[k]; ok && prev != e {
				return nil, false
			}
			owned[k] = e
		}
		ranges[e] = r
	}

	if join < 0 {
		found := -1
		hasHeader := false
		for _, e := range entries {
			for _, ex := range ranges[e].exits {
				if lp != nil && ex == lp.header {
					if lp.header > i {
						return nil, false
					}
					hasHeader = true
					continue
				}
				if found < 0 {
					found = ex
				} else if found != ex {
					return nil, false
				}
			}
		}
		switch {
		case found >= 0:
			join = found
		case hasHeader && lp != nil:
			join = lp.header
		default:
			join = i
			for k := range baseConsumed {
				if k+1 > join {
					join = k + 1
				}
			}
			for _, e := range entries {
				if ranges[e].end > join {
					join = ranges[e].end
				}
			}
		}
	}
	clauseContinue := map[int]bool{}
	for _, e := range entries {
		hasJoin := false
		hasHeader := false
		for _, ex := range ranges[e].exits {
			switch {
			case ex == join:
				hasJoin = true
			case lp != nil && ex == lp.header:
				if lp.header > i {
					return nil, false
				}
				hasHeader = true
			default:
				return nil, false
			}
		}
		if hasJoin && hasHeader && join != lp.header {
			return nil, false
		}
		clauseContinue[e] = hasHeader || (hasJoin && lp != nil && join == lp.header)
	}

	// A lone inverted equality test in loop context is a source switch only
	// when its mismatch path is the loop default/continue (decode-loop shape).
	// A plain if/else or if-without-else inside a loop produces the same
	// inverted test but joins inside the loop after both arms, so it must stay
	// a conditional.
	if inverted && len(tests) == 1 && !tailHeader && !(lp != nil && join == lp.header) {
		return nil, false
	}
	loopJoin := lp != nil && join == lp.header && join <= i
	if loopJoin {
		if i >= hi || lp.end <= i {
			return nil, false
		}
	} else if join <= i || join > hi || baseConsumed[join] || owned[join] > 0 {
		return nil, false
	}
	consumed := maps.Clone(baseConsumed)
	for k := range owned {
		consumed[k] = true
	}
	resume := join
	if loopJoin {
		resume = i
		for k := range consumed {
			if k+1 > resume {
				resume = k + 1
			}
		}
		if resume <= i || resume > hi {
			return nil, false
		}
	}
	for k := range consumed {
		if k < i || k >= hi {
			return nil, false
		}
		if !loopJoin && k >= resume {
			return nil, false
		}
	}
	// Never skip a reachable block. Every reachable block between the switch
	// start and the resume point must be owned by a test, case, or default.
	for k := i; k < resume; k++ {
		if d.emitted[k] {
			return nil, false
		}
		if d.cfg.reachable[k] && !consumed[k] {
			return nil, false
		}
	}
	if scope != nil {
		// The emitter must consume exactly the region it was handed; a plan
		// that stops early or runs past the region would desynchronize the tree.
		if scope.lo > i || scope.hi < resume || resume != scope.hi {
			return nil, false
		}
	}
	if d.switchStructuredConflict(i, resume) {
		return nil, false
	}

	clauses := make([]switchClause, 0, len(entries))
	for _, t := range tests {
		clauses = append(clauses, switchClause{
			entry:        t.target,
			end:          ranges[t.target].end,
			value:        t.value,
			continueLoop: clauseContinue[t.target],
		})
	}
	if defaultEntry >= 0 {
		clauses = append(clauses, switchClause{
			entry:        defaultEntry,
			end:          ranges[defaultEntry].end,
			continueLoop: clauseContinue[defaultEntry],
		})
	}
	sort.SliceStable(clauses, func(a, b int) bool { return clauses[a].entry < clauses[b].entry })

	return &switchPlan{
		tests:     tests,
		discrText: discrText,
		chainTail: chainTail,
		join:      join,
		resume:    resume,
		clauses:   clauses,
	}, true
}

// switchStructuredConflict reports whether a structured construct starts at or
// after the chain but extends beyond the consumed switch range. Emitting such a
// plan would claim part of a region that the if/loop/try emitters own, so the
// switch must decline instead. Regions entirely inside [i,resume) are nested in
// the case bodies and are emitted with them.
func (d *dctx) switchStructuredConflict(i, resume int) bool {
	if d.regions == nil {
		return false
	}
	conflict := false
	d.regions.walk(func(r *region) {
		if conflict {
			return
		}
		var start int
		switch r.kind {
		case regionIf:
			start = r.cond
		case regionLoop:
			if r.loop == nil {
				return
			}
			start = r.loop.header
		case regionTry:
			if r.try == nil {
				return
			}
			start = r.try.blockStart
		default:
			return
		}
		if start < i || start >= resume {
			return
		}
		if r.hi > resume {
			conflict = true
		}
	})
	return conflict
}

// replaySwitchTests executes the comparison-chain setup in the real context and
// re-derives every case condition. If a register holding the discriminant can
// be frozen into its own local, it is materialized once so the switch names the
// register the bytecode actually compares.
func (d *dctx) replaySwitchTests(plan *switchPlan) (Expr, bool) {
	var finalDiscr Expr
	discrText := ""
	freezeAttempted := false
	for idx, t := range plan.tests {
		b := d.cfg.blocks[t.block]
		cmp := switchCompareIndex(b)
		for j := range len(b.insts) - 1 {
			if idx == 0 && !freezeAttempted && j == cmp {
				freezeAttempted = true
				if r, ok := d.switchFreezeReg(&b.insts[j], plan.discrText); ok {
					d.materialize(map[uint32]bool{r: true})
				}
			}
			d.exec(&b.insts[j])
		}
		cond := d.branchCond(&b.insts[len(b.insts)-1])
		if t.inverted {
			cond = negate(cond)
		}
		value, discr, ok := switchCaseCond(cond)
		if !ok || switchCaseLabelKey(value) != t.key {
			return nil, false
		}
		text := exprString(discr)
		if idx == 0 {
			finalDiscr = discr
			discrText = text
			continue
		}
		if text != discrText {
			return nil, false
		}
	}
	if finalDiscr == nil {
		return nil, false
	}
	return finalDiscr, true
}

// switchFreezeReg returns the operand register of a comparison that currently
// holds the planned discriminant, so it can be materialized before the compare
// executes.
func (d *dctx) switchFreezeReg(in *isa.Inst, want string) (uint32, bool) {
	for _, r := range regsOf(in) {
		if e, ok := d.env.reg[r]; ok && exprString(e) == want {
			return r, true
		}
	}
	return 0, false
}

// probeCond executes a block's non-control instructions in the probe and
// returns the condition under which its conditional branch is taken.
func (d *dctx) probeCond(i int) Expr {
	b := d.cfg.blocks[i]
	last := b.insts[len(b.insts)-1]
	d.emitBlock(b, true)
	return d.branchCond(&last)
}

// switchProbe returns a context that shares the compiled method and CFG but has
// its own environment, statement buffer, and bookkeeping maps.
func (d *dctx) switchProbe() *dctx {
	return &dctx{
		f:           d.f,
		m:           d.m,
		cfg:         d.cfg,
		env:         d.env.clone(),
		decls:       maps.Clone(d.decls),
		need:        maps.Clone(d.need),
		used:        maps.Clone(d.used),
		tempN:       d.tempN,
		loop:        d.loop,
		emitted:     maps.Clone(d.emitted),
		tryEmitted:  append([]bool(nil), d.tryEmitted...),
		handled:     maps.Clone(d.handled),
		depth:       d.depth,
		moduleName:  d.moduleName,
		localNames:  d.localNames,
		exportNames: d.exportNames,
	}
}

// switchExprHasResumeState reports whether e mentions the synthetic generator
// resume state. Resume guards must stay on the conditional emitter path so
// tryGeneratorResumeGuard can consume the guard body.
func switchExprHasResumeState(e Expr) bool {
	if e == nil {
		return false
	}
	found := false
	forOfWalkExpr(e, func(x Expr) {
		if found {
			return
		}
		switch v := x.(type) {
		case *Var:
			if isResumeModeExpr(v) || v.Name == generatorResumeValue {
				found = true
			}
		case *Raw:
			if switchTextMentionsResume(v.Text) {
				found = true
			}
		}
	})
	return found
}

// switchStmtsHaveResumeState reports whether emitted probe statements mention
// the generator resume state, which can happen when a test block materializes
// the marker into a temporary before comparing it.
func switchStmtsHaveResumeState(stmts []Stmt) bool {
	if len(stmts) == 0 {
		return false
	}
	found := false
	walkBody(stmts, func(e Expr) {
		if found {
			return
		}
		switch v := e.(type) {
		case *Var:
			if isResumeModeExpr(v) || v.Name == generatorResumeValue {
				found = true
			}
		case *Raw:
			if switchTextMentionsResume(v.Text) {
				found = true
			}
		}
	}, func(text string) {
		if switchTextMentionsResume(text) {
			found = true
		}
	})
	return found
}

func switchTextMentionsResume(text string) bool {
	return mentionsIdent(text, generatorResumeMode) || mentionsIdent(text, generatorResumeValue)
}

// switchCaseCond splits an equality condition into its case label and
// discriminant expression. Literal labels are preferred so an ordinary
// comparison like x === 1 keeps the variable as discriminant; otherwise one
// side must be a constant-like identifier/property label (ENUM_MEMBER or
// Namespace.MEMBER) and the other a pure simple discriminant. Ordinary
// variable-to-variable equalities (x === y) are never claimed.
func switchCaseCond(cond Expr) (Expr, Expr, bool) {
	b, ok := cond.(*Bin)
	if !ok || (b.Op != "===" && b.Op != "==") {
		return nil, nil, false
	}
	litL, litR := switchConstKey(b.L) != "", switchConstKey(b.R) != ""
	if litL && !litR && switchSimpleDiscriminant(b.R) {
		return b.L, b.R, true
	}
	if litR && !litL && switchSimpleDiscriminant(b.L) {
		return b.R, b.L, true
	}
	if !litL && !litR {
		labelL, labelR := switchCaseLabelKey(b.L) != "", switchCaseLabelKey(b.R) != ""
		if labelL && !labelR && switchSimpleDiscriminantExpr(b.R) {
			return b.L, b.R, true
		}
		if labelR && !labelL && switchSimpleDiscriminantExpr(b.L) {
			return b.R, b.L, true
		}
	}
	return nil, nil, false
}

// switchCaseLabelKey returns a non-empty identity for a case label: an int,
// string, or boolean literal, or a constant-like identifier/property such as
// CB_TX_CONFIGED or ProbeState.RUNNING. The uppercase/leading-underscore leaf
// restriction keeps ordinary variable equalities out of switch recovery.
func switchCaseLabelKey(e Expr) string {
	if k := switchConstKey(e); k != "" {
		return k
	}
	if switchCaseIdentLabel(e) {
		return "id:" + exprString(e)
	}
	return ""
}

func switchCaseIdentLabel(e Expr) bool {
	switch x := e.(type) {
	case *Var:
		return switchCaseConstName(x.Name)
	case *Prop:
		if !switchCaseConstName(x.Name) {
			return false
		}
		switch obj := x.Obj.(type) {
		case *Var:
			return obj.Name != ""
		case *Prop:
			return switchCaseIdentLabel(obj)
		}
	}
	return false
}

func switchCaseConstName(name string) bool {
	if name == "" {
		return false
	}
	c := name[0]
	if c >= 'A' && c <= 'Z' || c == '_' {
		return true
	}
	// Enum members in ArkTS commonly use a lowercase "k" prefix followed by a
	// capitalized name (kContactAddSceneBottle). The prefix still keeps plain
	// local variables and ordinary property reads out of switch recovery.
	return c == 'k' && len(name) > 1 && name[1] >= 'A' && name[1] <= 'Z'
}

func switchSimpleDiscriminant(e Expr) bool {
	switch x := e.(type) {
	case *Var, *Raw:
		return true
	case *Un:
		return switchSimpleOperand(x.X)
	case *Bin:
		return switchSimpleOperand(x.L) && switchSimpleOperand(x.R)
	}
	return false
}

// switchSimpleDiscriminantExpr additionally allows property reads for
// constant-like identifier labels (enum switches like snap.state ===
// ProbeState.RUNNING). Literal case labels keep the stricter rule so ordinary
// if/else comparisons on properties are not rewritten as switches.
func switchSimpleDiscriminantExpr(e Expr) bool {
	switch x := e.(type) {
	case *Var, *Raw:
		return true
	case *Prop:
		return switchSimpleOperandWithProp(x.Obj)
	case *Un:
		return switchSimpleOperandWithProp(x.X)
	case *Bin:
		return switchSimpleOperandWithProp(x.L) && switchSimpleOperandWithProp(x.R)
	}
	return false
}

// switchSimpleOperand accepts the operands of a pure discriminant expression,
// such as the shift operand in "tag >> 3".
func switchSimpleOperand(e Expr) bool {
	switch x := e.(type) {
	case *Var, *Raw, *Const:
		return true
	case *Un:
		return switchSimpleOperand(x.X)
	case *Bin:
		return switchSimpleOperand(x.L) && switchSimpleOperand(x.R)
	}
	return false
}

func switchSimpleOperandWithProp(e Expr) bool {
	if p, ok := e.(*Prop); ok {
		return switchSimpleOperandWithProp(p.Obj)
	}
	switch x := e.(type) {
	case *Un:
		return switchSimpleOperandWithProp(x.X)
	case *Bin:
		return switchSimpleOperandWithProp(x.L) && switchSimpleOperandWithProp(x.R)
	}
	return switchSimpleOperand(e)
}

// switchConstKey returns a non-empty identity for int, string, and boolean
// literals; other constants are not switch case labels.
func switchConstKey(e Expr) string {
	c, ok := e.(*Const)
	if !ok {
		return ""
	}
	s := c.Text
	switch s {
	case "true", "false":
		return s
	}
	if len(s) >= 2 && (s[0] == '"' || s[0] == '\'') && s[len(s)-1] == s[0] {
		return s
	}
	if strings.HasPrefix(s, "-") {
		s = s[1:]
	}
	if s == "" {
		return ""
	}
	for _, r := range s {
		if r < '0' || r > '9' {
			return ""
		}
	}
	return c.Text
}

type switchRange struct {
	blocks map[int]bool
	end    int   // first block after the case body range
	exits  []int // block targets reachable from the case body
}

// switchCaseRange collects the blocks owned by one case body. Traversal stops
// at other switch blocks (tests, chain tail, clause entries), at the enclosing
// case limit, and at backward targets; every such edge is an exit that the
// caller must reconcile with the switch join.
// switchCaseExceptionSuccessors returns the exception handler entries for
// tries that start inside the case body span [entry,limit). An exception edge
// from a protected block whose owning try starts before entry belongs to the
// enclosing try and is ignored here. A try whose protected range crosses the
// case limit or whose handler escapes the span cannot be structured inside the
// case, so the call declines the switch.
func (d *dctx) switchCaseExceptionSuccessors(x, entry, limit int) ([]int, bool) {
	var out []int
	for _, e := range d.cfg.exceptions {
		if e.from != x {
			continue
		}
		if e.to < 0 || e.to >= len(d.cfg.blocks) || !d.cfg.reachable[e.to] {
			continue
		}
		if e.tryIndex < 0 || e.tryIndex >= len(d.cfg.tries) {
			return nil, false
		}
		tr := &d.cfg.tries[e.tryIndex]
		if tr.blockStart < entry {
			continue
		}
		if tr.blockStart >= limit || tr.blockEnd > limit {
			return nil, false
		}
		out = append(out, e.to)
	}
	return out, true
}

func (d *dctx) switchCaseRange(entry, limit int, stops map[int]bool, i, hi int) (r *switchRange, ok bool) {
	if entry < i || entry >= hi || entry >= limit {
		return nil, false
	}
	if !d.cfg.reachable[entry] || d.emitted[entry] {
		return nil, false
	}
	blocks := map[int]bool{entry: true}
	stack := []int{entry}
	maxBlock := entry
	var exits []int
	for len(stack) > 0 {
		x := stack[len(stack)-1]
		stack = stack[:len(stack)-1]
		b := d.cfg.blocks[x]
		if len(b.insts) == 0 {
			return nil, false
		}
		last := b.insts[len(b.insts)-1]
		if last.Insn == nil {
			return nil, false
		}
		if isTerminator(last) {
			continue
		}
		if len(b.succ) == 0 {
			return nil, false
		}
		for _, s := range b.succ {
			if s < entry || s >= limit || stops[s] {
				exits = append(exits, s)
				continue
			}
			if blocks[s] {
				continue
			}
			shared := false
			for _, p := range d.cfg.blocks[s].pred {
				if p != entry && stops[p] && !blocks[p] {
					shared = true
					break
				}
			}
			if shared {
				exits = append(exits, s)
				continue
			}
			if !d.cfg.reachable[s] {
				return nil, false
			}
			blocks[s] = true
			if s > maxBlock {
				maxBlock = s
			}
			stack = append(stack, s)
		}
		// Exception handlers of a try that starts inside the case body belong
		// to the case; handlers of an enclosing try (which starts before the
		// case) stay with the outer try emitter.
		exTargets, ok := d.switchCaseExceptionSuccessors(x, entry, limit)
		if !ok {
			return nil, false
		}
		for _, s := range exTargets {
			if s < entry || s >= limit || stops[s] || !d.cfg.reachable[s] {
				return nil, false
			}
			if blocks[s] {
				continue
			}
			blocks[s] = true
			if s > maxBlock {
				maxBlock = s
			}
			stack = append(stack, s)
		}
	}
	end := maxBlock + 1
	for k := entry; k < end; k++ {
		if k != entry && stops[k] {
			return nil, false
		}
		if !blocks[k] && d.cfg.reachable[k] {
			return nil, false
		}
		if d.emitted[k] && (blocks[k] || d.cfg.reachable[k]) {
			return nil, false
		}
	}
	// A lone conditional block has two live exits and no body range the
	// emitter can own; keep rejecting it like the old single-block path.
	if len(blocks) == 1 {
		b := d.cfg.blocks[entry]
		last := b.insts[len(b.insts)-1]
		if last.Insn.Jump && last.Insn.Cond {
			return nil, false
		}
	}
	return &switchRange{blocks: blocks, end: end, exits: exits}, true
}

// switchCaseJoinBreak replaces jumps to the switch join with a break. It only
// descends through statements that share the switch's break target: nested
// loops and switches bind their own break, and a break inside finally would
// override exceptional completion, so those stay untouched and make the caller
// keep the original goto for later validation.
func switchCaseJoinBreak(stmts []Stmt, join int) []Stmt {
	if len(stmts) == 0 {
		return stmts
	}
	label := blockLabel(join)
	out := make([]Stmt, 0, len(stmts))
	for i, s := range stmts {
		switch x := s.(type) {
		case *Goto:
			if x.Name == label {
				// Drop the "unstructured jump" note that described this exit.
				if n := len(out); n > 0 {
					if c, ok := out[n-1].(*Comment); ok &&
						strings.HasPrefix(c.Text, "unstructured jump to block ") {
						out = out[:n-1]
					}
				}
				out = append(out, &Break{})
				continue
			}
		case *If:
			cp := *x
			cp.Then = switchCaseJoinBreak(x.Then, join)
			cp.Else = switchCaseJoinBreak(x.Else, join)
			out = append(out, &cp)
			continue
		case *Try:
			cp := *x
			cp.Body = switchCaseJoinBreak(x.Body, join)
			cp.Catches = make([]Catch, len(x.Catches))
			for k, h := range x.Catches {
				cp.Catches[k] = Catch{Type: h.Type, Param: h.Param, Body: switchCaseJoinBreak(h.Body, join)}
			}
			out = append(out, &cp)
			continue
		}
		_ = i
		out = append(out, s)
	}
	return out
}

// switchBlockJumpsTo reports whether a case body block ends with an
// unconditional jump, which the emitter must skip.
func switchBlockJumpsTo(b *block) bool {
	if len(b.insts) == 0 {
		return false
	}
	last := b.insts[len(b.insts)-1]
	return last.Insn != nil && last.Insn.Jump && !last.Insn.Cond
}

// switchCompareIndex finds the comparison instruction that feeds the trailing
// conditional jump. It returns -1 when the test is not a plain comparison.
func switchCompareIndex(b *block) int {
	for j := len(b.insts) - 2; j >= 0 && j >= len(b.insts)-6; j-- {
		in := b.insts[j]
		if in.Insn == nil {
			continue
		}
		switch baseMnemonic(in.Insn.Mnemonic) {
		case "stricteq", "strictnoteq", "eq", "noteq":
			return j
		}
	}
	return -1
}

type switchSnapshot struct {
	env     *env
	stmts   []Stmt
	emitted map[int]bool
	decls   map[string]bool
	need    map[string]bool
	used    map[uint32]bool
	tempN   int
	notes   []string
}

func (d *dctx) snapshotSwitch() switchSnapshot {
	return switchSnapshot{
		env:     d.env,
		stmts:   d.stmts,
		emitted: maps.Clone(d.emitted),
		decls:   maps.Clone(d.decls),
		need:    maps.Clone(d.need),
		used:    maps.Clone(d.used),
		tempN:   d.tempN,
		notes:   d.notes,
	}
}

func (d *dctx) rollbackSwitch(s switchSnapshot) {
	d.env = s.env
	d.stmts = s.stmts
	d.emitted = s.emitted
	d.decls = s.decls
	d.need = s.need
	d.used = s.used
	d.tempN = s.tempN
	d.notes = s.notes
}
