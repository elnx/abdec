package decomp

import (
	"github.com/elnx/abdec/internal/abc"
	"github.com/elnx/abdec/internal/isa"
)

// This file defines the low-level, JADX-style value IR used by the straight-line
// backend. It is deliberately independent of the emitter's symbolic
// environment: every accumulator/register write creates a distinct value, and
// def-use links are explicit. The block model already carries successors,
// predecessors and a Phi slot so a later wave can lift branches without
// changing the value representation.

// irValueID identifies one value inside a method. IDs are assigned in offset
// order and are unique for the whole method.
type irValueID int

// irValue is one SSA-like value. A register that is overwritten twice yields
// two different values, even though both render with the same source name.
type irValue struct {
	ID   irValueID
	Def  *irInsn   // nil for a register read that has no bytecode definition
	Uses []*irInsn // instructions that read this value

	// ordered marks a value whose evaluation must not be reordered across an
	// effectful instruction (property/index reads and conversions, which may
	// run an accessor or user conversion code).
	ordered bool
	// identity marks a value whose evaluation produces a new object identity.
	// It is inlined at most once; two uses force a materialized temporary.
	identity bool

	// Code generation state. A materialized value has been assigned a
	// compiler temporary name.
	materialize bool
	name        string
	hasName     bool
}

// irPhi is a placeholder for the next wave. The straight-line lifter never
// creates one, but the block model already has a slot for it.
type irPhi struct {
	Result   *irValue
	Incoming []*irValue
}

// IR instruction kinds.
const (
	irOpConst  = "const"  // literal/opaque source expression
	irOpReg    = "reg"    // register read without a bytecode definition
	irOpCopy   = "copy"   // register/accumulator copy
	irOpBin    = "bin"    // binary expression, name is the operator
	irOpUn     = "un"     // unary expression, name is the operator
	irOpProp   = "prop"   // object.name read
	irOpIndex  = "index"  // object[key] read
	irOpCall   = "call"   // call/new/await-shaped value
	irOpNew    = "new"    // new expression
	irOpAwait  = "await"  // await expression
	irOpObject = "object" // object literal
	irOpArray  = "array"  // array literal
	irOpMethod = "method" // method/function reference

	irOpStoreProp   = "store.prop"   // args[0].name = args[1]
	irOpStoreIndex  = "store.index"  // args[0][args[1]] = args[2]
	irOpStoreGlobal = "store.global" // name = args[0]
	irOpStoreModule = "store.module" // exports.name or $module[imm] = args[0]
	irOpThrow       = "throw"        // throw args[0]
	irOpReturn      = "return"       // return args[0] (or nil)
	irOpEffect      = "effect"       // expression statement with no value
)

// irInsn is one lowered instruction. Instructions with a result define exactly
// one value; instructions without a result have an observable effect.
type irInsn struct {
	index  int
	op     string
	args   []*irValue
	result *irValue

	// recv is the explicit receiver of a callthis* instruction. name is a
	// property/method/global name. imm carries small immediates (module slots,
	// array indices).
	recv   *irValue
	name   string
	imm    int64
	reg    uint32
	expr   Expr
	effect bool

	// src is the bytecode instruction this IR instruction was lifted from, or
	// nil for synthetic instructions. It keeps diagnostics and tests attached
	// to the original offset.
	src *isa.Inst
}

// irBlock is a basic block in the value IR. Succ/Pred and Phis are unused by
// the straight-line slice but are ready for branch lifting.
type irBlock struct {
	Index int
	Insns []*irInsn
	Succ  []*irBlock
	Pred  []*irBlock
	Phis  []*irPhi
}

// irMethod is the lowered form of one method.
type irMethod struct {
	f      *abc.File
	m      *abc.Method
	Blocks []*irBlock
	Entry  *irBlock
	block  *irBlock // block receiving lifted instructions
	Values []*irValue

	nextID   irValueID
	nextInsn int
}

func newIRMethod(f *abc.File, m *abc.Method) *irMethod {
	b := &irBlock{Index: 0}
	return &irMethod{f: f, m: m, Blocks: []*irBlock{b}, Entry: b, block: b}
}

// newValue allocates a value with a fresh method-local ID.
func (ir *irMethod) newValue() *irValue {
	v := &irValue{ID: ir.nextID}
	ir.nextID++
	ir.Values = append(ir.Values, v)
	return v
}

// append adds an instruction to the method's straight-line block.
func (ir *irMethod) append(op string, src *isa.Inst) *irInsn {
	b := ir.block
	in := &irInsn{index: ir.nextInsn, op: op, src: src}
	ir.nextInsn++
	b.Insns = append(b.Insns, in)
	return in
}

// use records that in reads v.
func (in *irInsn) use(v *irValue) *irValue {
	if v == nil {
		return v
	}
	in.args = append(in.args, v)
	v.Uses = append(v.Uses, in)
	return v
}

// recordUse records that in reads v without adding v to the positional
// argument list (used for an explicit call receiver).
func (in *irInsn) recordUse(v *irValue) {
	if v != nil {
		v.Uses = append(v.Uses, in)
	}
}

// setResult attaches the defining value to in.
func (in *irInsn) setResult(v *irValue) {
	in.result = v
	v.Def = in
}

// effectiveUses returns the uses of v after looking through register copies.
// A copy is transparent: a property read stored into a register and read later
// is still the same evaluation, so materialization decisions must see the
// eventual consumers instead of the copy instruction.
func (v *irValue) effectiveUses() []*irInsn {
	var out []*irInsn
	seen := map[*irValue]bool{}
	var walk func(*irValue)
	walk = func(cur *irValue) {
		if cur == nil || seen[cur] {
			return
		}
		seen[cur] = true
		for _, u := range cur.Uses {
			if u.op == irOpCopy && u.result != nil {
				walk(u.result)
				continue
			}
			out = append(out, u)
		}
	}
	walk(v)
	return out
}
