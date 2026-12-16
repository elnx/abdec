package decomp

import (
	"sync"

	"github.com/elnx/abdec/internal/abc"
	"github.com/elnx/abdec/internal/isa"
)

// decodedEntry memoizes the decoded instruction stream of one method. The
// decoder allocates the instruction slice and operand arena on every call, and
// the same method is inspected by the CFG builder, the IR precheck, module
// layout recovery, closure analysis and several post passes. Treating the
// decoded slice as immutable lets all of those consumers share one decode.
type decodedEntry struct {
	once  sync.Once
	insts []isa.Inst
}

var decodedMethodCache sync.Map // map[*abc.Method]*decodedEntry

// decodedInsts returns the shared decoded instruction stream for m. Callers
// must not mutate the returned slice or its instructions.
func decodedInsts(m *abc.Method) []isa.Inst {
	if m == nil || m.Code == nil || len(m.Code.Bytes) == 0 {
		return nil
	}
	v, _ := decodedMethodCache.LoadOrStore(m, &decodedEntry{})
	e := v.(*decodedEntry)
	e.once.Do(func() {
		e.insts = isa.Decode(m.Code.Bytes)
	})
	return e.insts
}
