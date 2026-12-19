package decomp

import "maps"

import "github.com/elnx/abdec/internal/isa"

// This file lifts the CFG into the value IR. Blocks are processed in reverse
// postorder, so every non-backedge predecessor's exit state is known before a
// join needs it. A join block gets one Phi per register that is live on entry
// and whose incoming values differ, plus one for the accumulator when it is
// live. Natural-loop headers get their live-in Phis before the body is lifted
// and their backedge incoming values are filled after every block exit state
// exists (see ir_loop.go). Registers that no lifted write overwrote keep one
// shared source-level value for the whole method, so an untouched register
// never creates a Phi.

// irState is the value of every tracked register and of the accumulator at a
// block boundary. A missing register entry means the register still holds its
// source-level value (see irLifter.implicitReg); a nil accumulator means no
// lifted instruction has written the accumulator.
type irState struct {
	regs map[uint32]*irValue
	acc  *irValue
}

func copyRegState(in map[uint32]*irValue) map[uint32]*irValue {
	out := make(map[uint32]*irValue, len(in))
	maps.Copy(out, in)
	return out
}

// irRPO returns the reverse-postorder block indices of the reachable CFG.
// Correctness does not require acyclicity: DFS ignores already seen blocks, so
// a loop backedge simply points at an earlier entry in the order. Every
// non-backedge predecessor precedes its successor, which is the order needed to
// build entry states; a loop header's backedge incoming values are filled after
// all blocks are lifted. An unreachable block makes the returned length differ
// from the block count and the caller fails closed.
func irRPO(c *cfg) []int {
	n := len(c.blocks)
	order := make([]int, 0, n)
	seen := make([]bool, n)
	var dfs func(int)
	dfs = func(i int) {
		if i < 0 || i >= n || seen[i] {
			return
		}
		seen[i] = true
		for _, s := range c.blocks[i].succ {
			dfs(s)
		}
		order = append(order, i)
	}
	// Visit handler roots before block 0. In reverse postorder the normal flow
	// from block 0 then comes first, so try-entry states are captured before
	// any handler needs them; handler roots and their shared continuation
	// blocks follow in a valid topological order.
	for _, root := range c.exceptionRoots() {
		dfs(root)
	}
	if n > 0 {
		dfs(0)
	}
	for i, j := 0, len(order)-1; i < j; i, j = i+1, j-1 {
		order[i], order[j] = order[j], order[i]
	}
	return order
}

// predBlocks returns the predecessors whose exit states must merge into block
// bi. Finalizer dispatcher interiors ignore normal-completion bridge preds so
// the pending-exception path stays recognizable to finalizer normalization.
func (l *irLifter) predBlocks(bi int) []int {
	preds := l.d.cfg.blocks[bi].pred
	span, ok := l.finalizerAt[bi]
	if !ok {
		return preds
	}
	filtered := make([]int, 0, len(preds))
	for _, p := range preds {
		if l.finalizerAt[p] == span {
			filtered = append(filtered, p)
		}
	}
	return filtered
}

// entryState turns the exit states of a block's predecessors into its entry
// state. A single predecessor hands its values through unchanged. With several
// predecessors, every live-in register and the live accumulator is merged: an
// identical incoming value is reused, differing values create a Phi.
func (l *irLifter) entryState(bi int, exits []*irState) (*irState, bool) {
	preds := l.predBlocks(bi)
	if len(preds) == 0 {
		return &irState{regs: map[uint32]*irValue{}}, true
	}
	if len(preds) == 1 {
		src := exits[preds[0]]
		if src == nil {
			return nil, false
		}
		return &irState{regs: copyRegState(src.regs), acc: src.acc}, true
	}
	model := l.d.liveness()
	live := model.liveIn(bi)
	nregs := model.regCount()
	out := &irState{regs: map[uint32]*irValue{}}
	for r := range nregs {
		reg := uint32(r)
		if !live.liveReg(reg) {
			continue
		}
		incoming := make([]*irValue, len(preds))
		for k, p := range preds {
			state := exits[p]
			if state == nil {
				return nil, false
			}
			if v, ok := state.regs[reg]; ok {
				incoming[k] = v
			} else {
				incoming[k] = l.implicitReg(reg)
			}
		}
		out.regs[reg] = l.mergeValue(l.meth.Blocks[bi], reg, false, incoming)
	}
	if live.acc {
		incoming := make([]*irValue, len(preds))
		for k, p := range preds {
			state := exits[p]
			if state == nil {
				return nil, false
			}
			if state.acc != nil {
				incoming[k] = state.acc
			} else {
				incoming[k] = l.undefinedValue()
			}
		}
		out.acc = l.mergeValue(l.meth.Blocks[bi], 0, true, incoming)
	}
	return out, true
}

// mergeValue returns the shared value when every predecessor supplies the same
// one, and otherwise creates a Phi on the join block.
func (l *irLifter) mergeValue(join *irBlock, reg uint32, acc bool, incoming []*irValue) *irValue {
	first := incoming[0]
	same := true
	for _, v := range incoming[1:] {
		if v != first {
			same = false
			break
		}
	}
	if same {
		return first
	}
	v := l.meth.newValue()
	join.Phis = append(join.Phis, &irPhi{Result: v, Incoming: incoming, Reg: reg, Acc: acc})
	l.meth.phiUse(incoming)
	return v
}

// handlerEntryState builds the conservative entry state of a catch or finally
// handler. The handler can be entered from any point of the protected range, so
// it starts from the try-entry state (the values visible before the try body)
// and receives the thrown exception in the accumulator. Ordered and identity
// values in that state are materialized at their definition point so evaluating
// them is never moved into a catch or finally arm.
func (l *irLifter) handlerEntryState(info irHandlerInfo) (*irState, bool) {
	te := l.tryEntry[info.tryIndex]
	if te == nil {
		return nil, false
	}
	regs := copyRegState(te.regs)
	for _, v := range regs {
		if v != nil && (v.ordered || v.identity) {
			v.materialize = true
		}
	}
	return &irState{regs: regs, acc: l.exceptionValue()}, true
}

// exceptionValue is the shared source-level accumulator value of a handler
// entry. Catch clauses bind it as $exception, matching the legacy emitter and
// the Try AST renderer.
func (l *irLifter) exceptionValue() *irValue {
	if l.exception != nil {
		return l.exception
	}
	in := &irInsn{index: l.meth.nextInsn, op: irOpReg, name: "$exception"}
	l.meth.nextInsn++
	v := l.meth.newValue()
	in.setResult(v)
	l.exception = v
	return v
}

// liftJump lowers the trailing jump of a block. An unconditional jmp is a pure
// CFG edge. A conditional jump records the condition value (true when the jump
// is taken) and the true target, using the same semantics as d.branchCond.
func (l *irLifter) liftJump(b *irBlock, in *isa.Inst) bool {
	if in == nil || in.Insn == nil {
		return false
	}
	if baseMnemonic(in.Insn.Mnemonic) == "jmp" {
		return true
	}
	cond, ok := l.branchCondValue(in)
	if !ok || cond == nil {
		return false
	}
	target := l.d.cfg.blockAtOffset(in.Target)
	if target < 0 || target >= len(l.meth.Blocks) {
		return false
	}
	b.Cond = cond
	b.Target = target
	return true
}

// branchCondValue mirrors d.branchCond on IR values. The result is true when
// the jump is taken; jeqz and jstricteqz negate, exactly like the legacy
// emitter.
func (l *irLifter) branchCondValue(in *isa.Inst) (*irValue, bool) {
	a := l.acc
	if a == nil {
		return nil, false
	}
	switch baseMnemonic(in.Insn.Mnemonic) {
	case "jnez", "jnstricteqz":
		return a, true
	case "jeqz", "jstricteqz":
		return l.negateValue(a), true
	case "jeqnull":
		return l.binary("===", a, l.constValue(nullExpr())), true
	case "jnenull":
		return l.binary("!==", a, l.constValue(nullExpr())), true
	case "jequndefined":
		return l.binary("===", a, l.constValue(undefinedExpr())), true
	case "jneundefined":
		return l.binary("!==", a, l.constValue(undefinedExpr())), true
	}
	var op string
	switch baseMnemonic(in.Insn.Mnemonic) {
	case "jeq":
		op = "=="
	case "jne":
		op = "!="
	case "jlt":
		op = "<"
	case "jgt":
		op = ">"
	case "jle":
		op = "<="
	case "jge":
		op = ">="
	case "jstricteq":
		op = "==="
	case "jnstricteq":
		op = "!=="
	default:
		return nil, false
	}
	regs := regsOf(in)
	if len(regs) == 0 {
		// Mirrors d.branchCond's fallback for a malformed encoding.
		return a, true
	}
	return l.binary(op, a, l.readReg(regs[0])), true
}
