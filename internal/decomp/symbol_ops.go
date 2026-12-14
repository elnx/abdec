package decomp

import "github.com/elnx/abdec/internal/isa"

// execSymbolOp resolves module and lexical-environment symbols. The default
// declines so the normal opcode handling runs.
func (d *dctx) execSymbolOp(in *isa.Inst) bool { return false }
