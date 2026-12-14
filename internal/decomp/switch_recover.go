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
	block  int
	target int
	value  Expr
	key    string
}

type switchClause struct {
	entry int
	value Expr // nil means default
}

type switchPlan struct {
	tests     []switchTest
	discrText string
	chainTail int // jump-to-default block consumed after the chain, or -1
	join      int // first block after the whole switch
	clauses   []switchClause
}

// recoverSwitch recognizes a source-level switch from a chain of conditional
// blocks that compare one discriminant against distinct constants. It emits the
// switch and returns the first block after it; when the shape is not a switch
// it declines and lets the normal emitter handle the blocks.
func (d *dctx) recoverSwitch(i, hi int, lp *loop) (int, bool) {
	_ = lp // switches are recovered inside loops exactly like outside them
	plan, ok := d.planSwitch(i, hi)
	if !ok {
		return 0, false
	}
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
	// Registers written inside case bodies must be materialized before the
	// switch and written back at the end of every non-terminal clause, exactly
	// like a conditional branch.
	syncRegs := map[uint32]bool{}
	for _, c := range plan.clauses {
		for r := range d.cfg.writtenRegs(c.entry, c.entry+1) {
			syncRegs[r] = true
		}
	}
	base := d.env
	if len(syncRegs) > 0 {
		d.materialize(syncRegs)
		base = d.env
	}
	cases := make([]SwitchCase, 0, len(plan.clauses))
	for _, c := range plan.clauses {
		d.env = base.clone()
		entry := d.cfg.blocks[c.entry]
		skipLast := switchBlockJumpsTo(entry)
		body := d.capture(func() { d.emitBlock(entry, skipLast) })
		if !endsTerminal(body) {
			for _, r := range scope(syncRegs) {
				name := d.regName(r)
				cur, ok := d.env.reg[r]
				if ok && !isVar(cur, name) {
					body = append(body, &Assign{Target: varExpr(name), Value: cur})
					d.env.reg[r] = varExpr(name)
				}
			}
			// A case that jumps/falls to the join breaks out of the switch. The
			// jump itself is not a statement, so make the break explicit;
			// without it the emitted case would fall through into the next
			// clause.
			body = append(body, &Break{})
		}
		d.emitted[c.entry] = true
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
	return plan.join, true
}

// planSwitch validates the comparison chain and case bodies without mutating
// the real emission state. A cloned context runs the test blocks symbolically so
// branch conditions can be evaluated exactly like the emitter does.
func (d *dctx) planSwitch(i, hi int) (plan *switchPlan, ok bool) {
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
		value, discr, ok := switchCaseCond(cond)
		if !ok {
			if len(tests) == 0 {
				return nil, false
			}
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
		if targets[t] {
			return nil, false
		}
		key := switchConstKey(value)
		if key == "" || keys[key] {
			return nil, false
		}
		targets[t] = true
		keys[key] = true
		tests = append(tests, switchTest{block: cursor, target: t, value: value, key: key})
		cursor++
	}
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

	cursorBlock := d.cfg.blocks[cursor]
	clast := cursorBlock.insts[len(cursorBlock.insts)-1]
	cursorJump := -1
	if clast.Insn != nil && clast.Insn.Jump && !clast.Insn.Cond {
		cursorJump = d.cfg.blockAtOffset(clast.Target)
		if cursorJump < 0 {
			return nil, false
		}
	}

	reserved := map[int]bool{}
	for _, t := range tests {
		reserved[t.block] = true
	}

	join := -1
	chainTail := -1
	defaultEntry := -1
	// A common join is the immediate postdominator of the first test. The
	// original emitter exposes it, so reuse that computation instead of
	// guessing a layout.
	if ip := d.cfg.ipdom[i]; ip > i && ip <= hi {
		join = ip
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
	} else {
		// No common postdominator: every case must terminate, or all
		// non-terminal exits must agree on one join after the case bodies.
		if cursorJump < 0 {
			return nil, false
		}
		chainTail = cursor
		defaultEntry = cursorJump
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
	for _, t := range tests {
		entries = append(entries, t.target)
	}
	if defaultEntry >= 0 {
		entries = append(entries, defaultEntry)
	}
	seenEntry := map[int]bool{}
	for _, e := range entries {
		if e <= i || e >= hi || !d.cfg.reachable[e] || d.emitted[e] || reserved[e] || seenEntry[e] {
			return nil, false
		}
		seenEntry[e] = true
	}

	consumed := map[int]bool{}
	for _, t := range tests {
		consumed[t.block] = true
	}
	if chainTail >= 0 {
		consumed[chainTail] = true
	}
	for _, e := range entries {
		consumed[e] = true
	}

	if join < 0 {
		var exits []int
		for _, e := range entries {
			ex, ok := d.switchBlockExit(d.cfg.blocks[e])
			if !ok {
				return nil, false
			}
			if ex >= 0 {
				exits = append(exits, ex)
			}
		}
		if len(exits) == 0 {
			join = 0
			for k := range consumed {
				if k+1 > join {
					join = k + 1
				}
			}
		} else {
			join = exits[0]
			for _, ex := range exits[1:] {
				if ex != join {
					return nil, false
				}
			}
			if join <= i || join > hi || consumed[join] {
				return nil, false
			}
		}
	} else {
		for _, e := range entries {
			ex, ok := d.switchBlockExit(d.cfg.blocks[e])
			if !ok {
				return nil, false
			}
			if ex >= 0 && ex != join {
				return nil, false
			}
		}
	}
	if join <= i || join > hi || consumed[join] {
		return nil, false
	}
	for k := range consumed {
		if k < i || k >= join {
			return nil, false
		}
	}
	// Never skip a reachable block. Every reachable block between the switch
	// start and the join must be owned by a test, case, or default block.
	for k := i; k < join; k++ {
		if d.emitted[k] {
			return nil, false
		}
		if d.cfg.reachable[k] && !consumed[k] {
			return nil, false
		}
	}

	clauses := make([]switchClause, 0, len(entries))
	for _, t := range tests {
		clauses = append(clauses, switchClause{entry: t.target, value: t.value})
	}
	if defaultEntry >= 0 {
		clauses = append(clauses, switchClause{entry: defaultEntry})
	}
	sort.SliceStable(clauses, func(a, b int) bool { return clauses[a].entry < clauses[b].entry })

	return &switchPlan{
		tests:     tests,
		discrText: discrText,
		chainTail: chainTail,
		join:      join,
		clauses:   clauses,
	}, true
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
		value, discr, ok := switchCaseCond(cond)
		if !ok || switchConstKey(value) != t.key {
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

// switchCaseCond splits an equality condition into its constant case value and
// discriminant expression. Only simple discriminants are accepted.
func switchCaseCond(cond Expr) (Expr, Expr, bool) {
	b, ok := cond.(*Bin)
	if !ok || (b.Op != "===" && b.Op != "==") {
		return nil, nil, false
	}
	if switchConstKey(b.L) != "" && switchSimpleDiscriminant(b.R) {
		return b.L, b.R, true
	}
	if switchConstKey(b.R) != "" && switchSimpleDiscriminant(b.L) {
		return b.R, b.L, true
	}
	return nil, nil, false
}

func switchSimpleDiscriminant(e Expr) bool {
	switch e.(type) {
	case *Var, *Raw:
		return true
	}
	return false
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

// switchBlockExit classifies a case body entry. It reports the block control
// reaches after the body and whether the body terminates inside the block.
func (d *dctx) switchBlockExit(b *block) (int, bool) {
	if len(b.insts) == 0 {
		return -1, false
	}
	last := b.insts[len(b.insts)-1]
	if isTerminator(last) {
		return -1, true
	}
	if last.Insn != nil && last.Insn.Jump {
		if last.Insn.Cond {
			return -1, false
		}
		t := d.cfg.blockAtOffset(last.Target)
		if t < 0 {
			return -1, false
		}
		return t, true
	}
	if len(b.succ) == 1 {
		return b.succ[0], true
	}
	return -1, false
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
