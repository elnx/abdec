package decomp

import "github.com/elnx/abdec/internal/isa"

// execProtocolOp handles iterator, spread, call-spread and property-iterator
// opcodes. The default declines so the normal fallback runs.
func (d *dctx) execProtocolOp(in *isa.Inst) bool { return false }
