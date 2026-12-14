package decomp

import "github.com/elnx/abdec/internal/isa"

// execGeneratorOp handles generator/async state-machine opcodes. The default
// declines so the normal fallback runs.
func (d *dctx) execGeneratorOp(in *isa.Inst) bool { return false }
