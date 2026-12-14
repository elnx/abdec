package decomp

import "github.com/elnx/abdec/internal/isa"

// execSymbolOp resolves module and lexical-environment symbols. The default
// declines so the normal opcode handling runs.
func (d *dctx) execSymbolOp(in *isa.Inst) bool { return false }

// execRawFallback handles callruntime instructions that would otherwise be
// rendered as a fabricated Runtime.* call. The default declines so the
// existing callruntime approximation remains in place.
func (d *dctx) execRawFallback(in *isa.Inst) bool { return false }
