package decomp

import (
	"github.com/elnx/abdec/internal/abc"
	"github.com/elnx/abdec/internal/isa"
)

// This file defines the low-level, JADX-style value IR used by the structured
// backend. It is deliberately independent of the emitter's symbolic
// environment: every accumulator/register write creates a distinct value, and
// def-use links are explicit. Blocks carry their CFG successors and
// predecessors, and a join block owns one Phi per merged register or for the
// accumulator.

// irValueID identifies one value inside a method. IDs are unique per method and
// are allocated in lift order: block by block, and Phi values at the join they
// merge into.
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
	// compiler temporary name. prefName is the stable debug-info name of the
	// register this value is stored into; it is promoted to name only when
	// materialization planning proves it unique and safe.
	materialize  bool
	name         string
	hasName      bool
	prefName     string
	prefConflict bool
}

// irPhi merges one register or the accumulator at a join block. Incoming has
// one entry per predecessor of the owning block, in the block's Pred order.
// Result renders as the phi's variable: a register phi reuses the register
// name, an accumulator phi gets a compiler temporary declared at method entry
// or by a pre-branch seed binding in the conditional's scope.
type irPhi struct {
	Result   *irValue
	Incoming []*irValue

	// Reg is the merged register index, or 0 together with Acc for the
	// accumulator.
	Reg uint32
	Acc bool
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
	irOpMethod = "method" // method/function reference; entity is irEntityMethod
	irOpField  = "field"  // field reference; entity is irEntityField
	irOpClass  = "class"  // class literal reference; entity is irEntityClass

	irOpStoreProp   = "store.prop"   // args[0].name = args[1]
	irOpStoreIndex  = "store.index"  // args[0][args[1]] = args[2]
	irOpStoreGlobal = "store.global" // name = args[0]
	irOpStoreModule = "store.module" // exports.name or $module[imm] = args[0]
	irOpLexLoad     = "lex.load"     // read a lexical environment cell by name
	irOpLexStore    = "lex.store"    // write a lexical environment cell by name
	irOpThrow       = "throw"        // throw args[0]
	irOpReturn      = "return"       // return args[0] (or nil)
	irOpEffect      = "effect"       // expression statement with no value
	irOpPhi         = "phi"          // synthetic use marker for phi incoming values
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

	// pin marks a register copy that materializes a source variable across a
	// try boundary. Its result renders as the register name, the copy survives
	// copy propagation, and code generation emits the assignment explicitly.
	pin bool

	// entity is the late-bound declaration behind a method/field/class
	// reference. It is resolved to a name only at code generation; name and
	// expr are the safe fallback for an unresolved reference.
	entity *irEntity

	// lexDecl marks a lexical cell name that code generation must declare
	// (synthetic $lex/$capture cells and method-local own-frame cells). A
	// captured source binding stays a free variable.
	lexDecl bool

	// src is the bytecode instruction this IR instruction was lifted from, or
	// nil for synthetic instructions. It keeps diagnostics and tests attached
	// to the original offset.
	src *isa.Inst
}

// irBlock is a basic block in the value IR.
type irBlock struct {
	Index int
	Insns []*irInsn
	Succ  []*irBlock
	Pred  []*irBlock
	Phis  []*irPhi

	// Cond is the lifted condition of a conditional jump. It is true when the
	// jump is taken, so code generation must not render it as a statement.
	// Target is the true target's block index; the fallthrough successor is
	// always Index+1.
	Cond   *irValue
	Target int
}

// predIndex returns the position of pred in the block's predecessor list, or
// -1 when pred is not a predecessor.
func (b *irBlock) predIndex(pred *irBlock) int {
	for i, p := range b.Pred {
		if p == pred {
			return i
		}
	}
	return -1
}

// irLoopInfo records a natural loop of the lifted CFG in IR block terms.
// Backedges maps every backedge predecessor block index to true, so code
// generation can tell a loop-header Phi initialization on a preheader edge
// from a Phi update on a backedge.
type irLoopInfo struct {
	Header    int
	End       int
	Body      []bool // indexed by block index; true for natural-loop members
	Backedges map[int]bool
}

// irMethod is the lowered form of one method.
type irMethod struct {
	f      *abc.File
	m      *abc.Method
	Blocks []*irBlock
	Entry  *irBlock
	block  *irBlock // block receiving lifted instructions
	Values []*irValue
	// Loops maps a loop header block index to its natural-loop metadata.
	Loops map[int]*irLoopInfo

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

// append adds an instruction to the method's current block.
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

// phiUse records that the incoming values of a phi are read at the
// predecessor's exit. The marker has no owning block and never renders: it only
// makes materialization planning see the phi edge as a use, so an ordered value
// such as a property read is evaluated before the branch instead of being
// inlined into an arm-end assignment.
func (ir *irMethod) phiUse(incoming []*irValue) {
	in := &irInsn{index: ir.nextInsn, op: irOpPhi}
	ir.nextInsn++
	for _, v := range incoming {
		in.recordUse(v)
	}
}

// setResult attaches the defining value to in.
func (in *irInsn) setResult(v *irValue) {
	in.result = v
	v.Def = in
}

// fallbackValue stores the legacy expression of an unresolved reference as a
// plain name when possible, so code generation needs no special case.
func (in *irInsn) fallbackValue(e Expr) {
	if v, ok := e.(*Var); ok {
		in.name = v.Name
		return
	}
	in.expr = e
}

// irValueOrdered reports whether v evaluates in an observable order relative
// to effects. A lexical slot read is always ordered: a captured closure may
// mutate the cell across an intervening call or store.
func irValueOrdered(v *irValue) bool {
	if v == nil {
		return false
	}
	if v.ordered {
		return true
	}
	return v.Def != nil && v.Def.op == irOpLexLoad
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
				if u.pin {
					out = append(out, u)
					continue
				}
				walk(u.result)
				continue
			}
			out = append(out, u)
		}
	}
	walk(v)
	return out
}
