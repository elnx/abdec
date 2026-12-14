package decomp

import "github.com/elnx/abdec/internal/isa"

// execSendableOp handles ArkTS sendable class/environment opcodes. The
// default declines so the normal opcode handling runs.
func (d *dctx) execSendableOp(in *isa.Inst) bool { return false }
