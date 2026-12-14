package decomp

import "github.com/elnx/abdec/internal/isa"

// execValueOp handles value/module/object opcodes that do not have a dedicated
// arm in exec/generic. The default declines so the normal fallback runs.
func (d *dctx) execValueOp(in *isa.Inst) bool { return false }
