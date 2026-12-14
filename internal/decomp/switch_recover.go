package decomp

// recoverSwitch recognizes a source-level switch from a chain of conditional
// blocks. The default declines and lets the normal emitter handle the blocks.
func (d *dctx) recoverSwitch(i, hi int, lp *loop) (int, bool) { return 0, false }
