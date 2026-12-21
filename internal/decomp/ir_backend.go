package decomp

import "github.com/elnx/abdec/internal/abc"

// decompileIR is the structured value-IR backend. It is a deterministic
// replacement for decompileMethod, not a fallback inside it: the caller still
// chooses the old emitter whenever this returns false.
//
// The support contract is irPrecheck plus irCheckCFG. A method is accepted when
// it has no generator/async features, non-ignorable unreachable blocks, opaque
// region fallback, unknown opcodes or unsupported callruntime.* helpers;
// lexical environment frame stacks agree at every block boundary; every try
// table must be a renderable structured shape (see irValidateTries); and every
// cycle is a reducible natural loop with a preheader outside try. Forward
// conditional jumps, backward loop backedges and unconditional jumps are
// lifted; the opcode whitelist is irSupportedOps plus irSupportedRuntime.
//
// The CFG (and its region tree) is built exactly once by newDctx and shared with
// the remaining checks and the lifter. On success the returned dctx carries f,
// m, cfg, regions, stmts, decls, need, used, tempN and notes, so the existing
// post-emission passes and source renderer can consume it exactly like the old
// emitter's context. On failure it returns nil,false and leaves f/m untouched;
// the old emitter remains the fallback.
func decompileIR(f *abc.File, m *abc.Method) (*dctx, bool) {
	d, _, ok := decompileIRReason(f, m)
	return d, ok
}

// decompileIRReason is decompileIR with the deterministic reason the value-IR
// backend rejected the method. The reason is empty on success and always a
// fixed string from the support contract or backend stage, never formatted from
// map iteration or memory addresses.
func decompileIRReason(f *abc.File, m *abc.Method) (*dctx, string, bool) {
	// Decide the bytecode-only part first: an unsupported method must not pay
	// for a CFG.
	if reason, ok := irPrecheck(m); !ok {
		return nil, reason, false
	}
	d := newDctx(f, m)
	d.regions = irChooseRegionsMode(d.cfg, d.regions, !anonymousLambdaMethod(m))
	d.regionByStart = indexRegionStarts(d.regions)
	if reason, ok := irCheckCFG(d.cfg, d.regions); !ok {
		return nil, reason, false
	}
	meth, ok := liftIR(d)
	if !ok {
		return nil, "lift failed", false
	}
	irOptimize(meth)
	if !emitIR(d, meth) {
		return nil, "emit failed", false
	}
	d.ir = true
	return d, "", true
}
