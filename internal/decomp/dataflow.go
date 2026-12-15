package decomp

import (
	"slices"

	"github.com/elnx/abdec/internal/isa"
)

// This file adds a def-use and backward liveness layer over the CFG. It is
// analysis only: the emitter keeps its own symbolic environment and never
// consults these sets, so the reconstructed source is unchanged.
//
// The model is conservative wherever the bytecode alone cannot answer a
// question:
//
//   - An operand without an ISA direction (isa.DirNone) counts as both read and
//     written.
//   - An instruction the decoder could not decode (Inst.Unknown) reads and
//     writes every tracked register and the accumulator.
//   - The entry of an exception handler is fully live: a handler is reached
//     through the exception table, not through a normal edge, so a write in the
//     protected range can always be observed there.
//   - Every program point inside a block with an exception successor is fully
//     live, because an exception can transfer control between any two
//     instructions and the handler sees the register file at that point. This
//     keeps a write that is overwritten later in the same block from looking
//     dead.
//
// Registers are tracked by their encoded index, up to the highest index used by
// a decoded operand of the method.

// liveState is the liveness state of one program point: the registers a later
// instruction may read and whether it may read the accumulator.
type liveState struct {
	regs bitset
	acc  bool
}

// liveReg reports whether reg may be read later.
func (s liveState) liveReg(reg uint32) bool {
	if reg >= uint32(len(s.regs)*64) {
		return false
	}
	return s.regs.has(int(reg))
}

// instEffect is what one instruction reads and writes.
type instEffect struct {
	reads     bitset // registers read
	writes    bitset // registers written
	readsAcc  bool
	writesAcc bool
}

// instructionDefUse reports the registers and accumulator one decoded
// instruction reads and writes. nregs is the number of tracked registers. A nil
// or undecodable instruction reports every tracked register and the accumulator
// as both read and written. An operand with isa.DirNone is treated the same way,
// so an unknown direction never makes a value look dead.
func instructionDefUse(in *isa.Inst, nregs int) instEffect {
	eff := instEffect{reads: newBitset(nregs), writes: newBitset(nregs)}
	instDefUseInto(in, nregs, &eff)
	return eff
}

// instDefUseInto overwrites eff with the effect of in. eff's bitsets must have
// room for nregs bits.
func instDefUseInto(in *isa.Inst, nregs int, eff *instEffect) {
	clearBitset(eff.reads)
	clearBitset(eff.writes)
	eff.readsAcc, eff.writesAcc = false, false
	if in == nil || in.Insn == nil {
		setAllBits(eff.reads, nregs)
		setAllBits(eff.writes, nregs)
		eff.readsAcc, eff.writesAcc = true, true
		return
	}
	for i := range in.Values {
		v := &in.Values[i]
		if v.Kind != isa.Reg || int(v.Reg) >= nregs {
			continue
		}
		dir := isa.DirNone
		if i < len(in.Insn.Operands) {
			dir = in.Insn.Operands[i].Dir
		}
		if dir.Reads() {
			eff.reads.set(int(v.Reg))
		}
		if dir.Writes() {
			eff.writes.set(int(v.Reg))
		}
	}
	switch in.Insn.Acc {
	case isa.AccIn:
		eff.readsAcc = true
	case isa.AccOut:
		eff.writesAcc = true
	case isa.AccInOut:
		eff.readsAcc, eff.writesAcc = true, true
	}
}

// dataflow is the def-use and liveness model of one CFG. Build it once per
// method with newDataflow and reuse it for every query; queries never write to
// it, so the model can be shared by read-only passes but not queried
// concurrently with itself while a walk is in progress.
type dataflow struct {
	cfg   *cfg
	nregs int
	full  bitset // every tracked register, used for conservative answers

	use, def, in, out []bitset
	useAcc, defAcc    []bool
	inAcc, outAcc     []bool
	protected         []bool // has at least one exception successor
	handlerEntry      []bool // exception handler entry block
}

// newDataflow computes the per-block def-use sets and the backward liveness
// fixpoint of c.
func newDataflow(c *cfg) *dataflow {
	d := &dataflow{cfg: c, full: newBitset(0)}
	if c == nil {
		return d
	}
	n := len(c.blocks)
	d.nregs = c.trackedRegs()
	d.full = newBitset(d.nregs)
	setAllBits(d.full, d.nregs)
	d.use = make([]bitset, n)
	d.def = make([]bitset, n)
	d.in = make([]bitset, n)
	d.out = make([]bitset, n)
	d.useAcc = make([]bool, n)
	d.defAcc = make([]bool, n)
	d.inAcc = make([]bool, n)
	d.outAcc = make([]bool, n)
	for i := range n {
		d.use[i] = newBitset(d.nregs)
		d.def[i] = newBitset(d.nregs)
		d.in[i] = newBitset(d.nregs)
		d.out[i] = newBitset(d.nregs)
	}
	d.protected = make([]bool, n)
	d.handlerEntry = make([]bool, n)
	for _, h := range c.exceptionRoots() {
		if h >= 0 && h < n {
			d.handlerEntry[h] = true
		}
	}
	for i := range n {
		d.protected[i] = len(c.exceptionSuccessors(i)) > 0
	}
	d.computeBlockEffects()
	d.solve()
	return d
}

// regCount returns the number of tracked registers.
func (d *dataflow) regCount() int { return d.nregs }

// hasBlock reports whether b indexes a block of the model.
func (d *dataflow) hasBlock(b int) bool {
	return d.cfg != nil && b >= 0 && b < len(d.cfg.blocks)
}

// fullState is the conservative fully-live answer.
func (d *dataflow) fullState() liveState { return liveState{regs: d.full, acc: true} }

// computeBlockEffects fills the per-block use and def sets with the standard
// forward walk: a register is used when it is read before being written in the
// block, and defined when it is written at all.
func (d *dataflow) computeBlockEffects() {
	eff := instEffect{reads: newBitset(d.nregs), writes: newBitset(d.nregs)}
	for bi, b := range d.cfg.blocks {
		for i := range b.insts {
			instDefUseInto(&b.insts[i], d.nregs, &eff)
			d.use[bi].orAndNot(eff.reads, d.def[bi])
			d.def[bi].or(eff.writes)
			if eff.readsAcc && !d.defAcc[bi] {
				d.useAcc[bi] = true
			}
			if eff.writesAcc {
				d.defAcc[bi] = true
			}
		}
	}
}

// solve runs the backward liveness fixpoint. Live sets only grow, so each
// equation is applied as a monotone union and the sweep repeats while anything
// changed. Besides block.succ the walk follows the additive exception edges;
// handler entries and protected blocks stay pinned to fully live.
func (d *dataflow) solve() {
	n := len(d.cfg.blocks)
	for i := range n {
		switch {
		case d.protected[i]:
			d.in[i] = d.full.clone()
			d.out[i] = d.full.clone()
			d.inAcc[i], d.outAcc[i] = true, true
		case d.handlerEntry[i]:
			d.in[i] = d.full.clone()
			d.inAcc[i] = true
		}
	}
	for changed := true; changed; {
		changed = false
		for i := n - 1; i >= 0; i-- {
			if d.protected[i] {
				continue
			}
			if d.widenOut(i) {
				changed = true
			}
			if d.handlerEntry[i] {
				continue
			}
			if d.widenIn(i) {
				changed = true
			}
		}
	}
}

// widenOut adds the live-in state of every normal and exception successor to
// the live-out state of block b and reports whether it grew.
func (d *dataflow) widenOut(b int) bool {
	grew := false
	add := func(succs []int) {
		for _, s := range succs {
			if d.out[b].orInto(d.in[s]) {
				grew = true
			}
			if d.inAcc[s] && !d.outAcc[b] {
				d.outAcc[b] = true
				grew = true
			}
		}
	}
	add(d.cfg.blocks[b].succ)
	add(d.cfg.exceptionSuccessors(b))
	return grew
}

// widenIn applies the block transfer function in = use ∪ (out − def) and
// reports whether the live-in state grew.
func (d *dataflow) widenIn(b int) bool {
	grew := d.in[b].orAndNot(d.out[b], d.def[b])
	if d.in[b].orInto(d.use[b]) {
		grew = true
	}
	if (d.outAcc[b] && !d.defAcc[b] || d.useAcc[b]) && !d.inAcc[b] {
		d.inAcc[b] = true
		grew = true
	}
	return grew
}

// liveIn returns the registers and accumulator live before block b. The bitset
// belongs to the model; callers must not modify it. A block outside the model
// yields the conservative fully-live state.
func (d *dataflow) liveIn(b int) liveState {
	if !d.hasBlock(b) {
		return d.fullState()
	}
	return liveState{regs: d.in[b], acc: d.inAcc[b]}
}

// liveOut returns the registers and accumulator live after the last instruction
// of block b under the same ownership and bounds rules as liveIn.
func (d *dataflow) liveOut(b int) liveState {
	if !d.hasBlock(b) {
		return d.fullState()
	}
	return liveState{regs: d.out[b], acc: d.outAcc[b]}
}

// regLiveIn reports whether reg may be read after entering block b.
func (d *dataflow) regLiveIn(b int, reg uint32) bool { return d.liveIn(b).liveReg(reg) }

// regLiveOut reports whether reg may be read after leaving block b. A dead
// write is exactly a write whose register is not live after it.
func (d *dataflow) regLiveOut(b int, reg uint32) bool { return d.liveOut(b).liveReg(reg) }

// accLiveIn reports whether the accumulator may be read after entering block b.
func (d *dataflow) accLiveIn(b int) bool { return d.liveIn(b).acc }

// accLiveOut reports whether the accumulator may be read after leaving block b.
func (d *dataflow) accLiveOut(b int) bool { return d.liveOut(b).acc }

// blockUse returns the registers and accumulator a block reads before writing.
func (d *dataflow) blockUse(b int) liveState {
	if !d.hasBlock(b) {
		return d.fullState()
	}
	return liveState{regs: d.use[b], acc: d.useAcc[b]}
}

// blockDef returns the registers and accumulator a block writes.
func (d *dataflow) blockDef(b int) liveState {
	if !d.hasBlock(b) {
		return d.fullState()
	}
	return liveState{regs: d.def[b], acc: d.defAcc[b]}
}

// liveAfter returns the state live after instruction inst of block b, where inst
// indexes cfg.blocks[b].insts. An index outside the block yields the
// conservative fully-live state.
func (d *dataflow) liveAfter(b, inst int) liveState {
	if !d.instructionAt(b, inst) {
		return d.fullState()
	}
	var out liveState
	d.walkBlockBack(b, func(i int, after liveState) bool {
		if i != inst {
			return true
		}
		out = liveState{regs: after.regs.clone(), acc: after.acc}
		return false
	})
	return out
}

// liveBefore returns the state live before instruction inst of block b under
// the same bounds rules as liveAfter.
func (d *dataflow) liveBefore(b, inst int) liveState {
	if !d.instructionAt(b, inst) {
		return d.fullState()
	}
	if inst == 0 {
		return liveState{regs: d.in[b].clone(), acc: d.inAcc[b]}
	}
	after := d.liveAfter(b, inst-1)
	blk := d.cfg.blocks[b]
	eff := instructionDefUse(&blk.insts[inst], d.nregs)
	after.regs.andNot(eff.writes)
	after.regs.or(eff.reads)
	after.acc = after.acc && !eff.writesAcc || eff.readsAcc
	return after
}

// regLiveAfter reports whether reg may be read after instruction inst of block
// b. A dead write is exactly a write whose register is not live after it. An
// index outside the block reports true.
func (d *dataflow) regLiveAfter(b, inst int, reg uint32) bool {
	return d.liveAfter(b, inst).liveReg(reg)
}

// accLiveAfter reports whether the accumulator may be read after instruction
// inst of block b. An index outside the block reports true.
func (d *dataflow) accLiveAfter(b, inst int) bool { return d.liveAfter(b, inst).acc }

// instructionAt reports whether b and inst address an instruction.
func (d *dataflow) instructionAt(b, inst int) bool {
	if !d.hasBlock(b) {
		return false
	}
	return inst >= 0 && inst < len(d.cfg.blocks[b].insts)
}

// walkBlockBack reports liveness for every instruction of block b in reverse
// order, starting with the state after the last instruction. It calls fn with
// the instruction index and the state live after that instruction and stops
// when fn returns false. The state passed to fn is shared with the model or the
// walk; fn must neither modify it nor keep it after returning.
//
// This is the efficient entry point for a backward pass such as dead-write
// elimination: one sweep carries the live set across the whole block instead of
// recomputing the suffix per instruction.
func (d *dataflow) walkBlockBack(b int, fn func(inst int, after liveState) bool) {
	if !d.hasBlock(b) {
		return
	}
	blk := d.cfg.blocks[b]
	if len(blk.insts) == 0 {
		return
	}
	if d.protected[b] {
		// Every point of a protected block is fully live: an exception may
		// reach a handler between any two instructions.
		st := d.fullState()
		for i := range slices.Backward(blk.insts) {
			if !fn(i, st) {
				return
			}
		}
		return
	}
	live := liveState{regs: d.out[b].clone(), acc: d.outAcc[b]}
	eff := instEffect{reads: newBitset(d.nregs), writes: newBitset(d.nregs)}
	for i := range slices.Backward(blk.insts) {
		if !fn(i, live) {
			return
		}
		instDefUseInto(&blk.insts[i], d.nregs, &eff)
		live.regs.andNot(eff.writes)
		live.regs.or(eff.reads)
		live.acc = live.acc && !eff.writesAcc || eff.readsAcc
	}
}

// trackedRegs returns the number of registers the method can address: the
// highest register index used by a decoded operand plus one. Undecodable
// instructions carry no operands and therefore do not widen the range.
func (c *cfg) trackedRegs() int {
	maxReg := -1
	for _, b := range c.blocks {
		for i := range b.insts {
			in := &b.insts[i]
			for j := range in.Values {
				if in.Values[j].Kind == isa.Reg && int(in.Values[j].Reg) > maxReg {
					maxReg = int(in.Values[j].Reg)
				}
			}
		}
	}
	return maxReg + 1
}

// setAllBits sets the first n bits of s.
func setAllBits(s bitset, n int) {
	for i := range s {
		s[i] = ^uint64(0)
	}
	if n%64 != 0 && len(s) > 0 {
		s[len(s)-1] = uint64(1)<<uint(n%64) - 1
	}
}

// clearBitset zeroes s.
func clearBitset(s bitset) {
	for i := range s {
		s[i] = 0
	}
}

// andNot clears every bit of s that is set in other.
func (s bitset) andNot(other bitset) {
	for i := range s {
		s[i] &^= other[i]
	}
}

// orInto sets the bits of src in s and reports whether new bits were added.
func (s bitset) orInto(src bitset) bool {
	changed := false
	for i := range s {
		if next := s[i] | src[i]; next != s[i] {
			s[i] = next
			changed = true
		}
	}
	return changed
}

// orAndNot sets the bits of src that are clear in mask and reports whether new
// bits were added.
func (s bitset) orAndNot(src, mask bitset) bool {
	changed := false
	for i := range s {
		if next := s[i] | (src[i] &^ mask[i]); next != s[i] {
			s[i] = next
			changed = true
		}
	}
	return changed
}
