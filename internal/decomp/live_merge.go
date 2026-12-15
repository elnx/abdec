package decomp

// This file connects the emitter to the backward liveness model in
// dataflow.go. A join or loop backedge only has to carry the values a later
// instruction can still read: writing a merged register or accumulator that is
// dead afterwards would store a value nothing observes, and a dead accumulator
// would need a temporary of its own.
//
// The filter never narrows the pre-branch materialization or the final
// canonicalization of the environment, only the writeback statements emitted
// for an arm or a backedge.

// liveness returns the method's liveness model, building it on first use.
func (d *dctx) liveness() *dataflow {
	if d.flow == nil {
		d.flow = newDataflow(d.cfg)
	}
	return d.flow
}

// liveRegsAt returns the subset of regs that may still be read after entering
// block b. A register outside the subset is dead at b: its value is overwritten
// before any read, so emitting the merged write is unnecessary.
//
// An empty or nil input yields nil. A block outside the model reports every
// register live, keeping the caller conservative when the CFG cannot answer.
// A register beyond the model's tracked range is likewise kept live.
func (d *dctx) liveRegsAt(b int, regs map[uint32]bool) map[uint32]bool {
	if len(regs) == 0 {
		return nil
	}
	model := d.liveness()
	in := model.liveIn(b)
	n := model.regCount()
	out := make(map[uint32]bool, len(regs))
	for r := range regs {
		if int(r) >= n || in.liveReg(r) {
			out[r] = true
		}
	}
	return out
}

// accLiveAt reports whether block b may read the accumulator on entry. When it
// may not, a conditional join needs no accumulator temporary.
func (d *dctx) accLiveAt(b int) bool {
	return d.liveness().accLiveIn(b)
}
