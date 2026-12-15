package decomp

import "github.com/elnx/abdec/internal/abc"

// decompileIR is the straight-line value-IR backend. It is a deterministic
// replacement for decompileMethod, not a fallback inside it: the caller still
// chooses the old emitter whenever this returns false.
//
// The support contract is irSupportReason. A method is accepted only when every
// reachable bytecode block falls through to the next block, there are no jumps,
// loops, try regions, handlers, lexical environments, generator/async features,
// unknown opcodes or unsupported callruntime.* helpers. The opcode whitelist is
// irSupportedOps plus irSupportedRuntime.
//
// On success the returned dctx carries f, m, cfg, stmts, decls, need, used,
// tempN and notes, so the existing post-emission passes and source renderer can
// consume it exactly like the old emitter's context. On failure it returns
// nil,false and leaves f/m untouched; the old emitter remains the fallback.
func decompileIR(f *abc.File, m *abc.Method) (*dctx, bool) {
	if _, ok := irSupportReason(f, m); !ok {
		return nil, false
	}
	d := newDctx(f, m)
	meth, ok := liftIR(d)
	if !ok {
		return nil, false
	}
	if !emitIR(d, meth) {
		return nil, false
	}
	d.ir = true
	return d, true
}
