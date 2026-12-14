package decomp

import "github.com/elnx/abdec/internal/isa"

// recoverShortCircuitCond recognizes a condition built from two short-circuit
// tests. The default declines and lets the normal conditional emitter run.
func (d *dctx) recoverShortCircuitCond(i, hi int, lp *loop, last isa.Inst) (int, bool) {
	return 0, false
}
