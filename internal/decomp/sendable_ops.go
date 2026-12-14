package decomp

import (
	"fmt"
	"strings"
	"sync"

	"github.com/elnx/abdec/internal/abc"
	"github.com/elnx/abdec/internal/isa"
)

// sendableClassNames caches, per record class, the sendable class names
// defined by the callruntime.definesendableclass instructions of its methods.
// The sendable classes of an ArkTS module are dynamic definitions: only their
// initializer methods live in the record's method table, and the compiled
// initializer name carries the class name.
var sendableClassNames sync.Map // map[*abc.Class][]string

// execSendableOp lowers ArkTS sendable class and environment opcodes. The
// callruntime wide forms keep the modifier after the prefix
// (callruntime.widestsendablevar), so the prefix and the modifier are stripped
// here rather than by baseMnemonic. The default declines so the normal opcode
// handling runs.
func (d *dctx) execSendableOp(in *isa.Inst) bool {
	switch sendableOpName(in.Insn.Mnemonic) {
	case "newsendableenv":
		d.newSendableEnv(in)
		return true
	case "stsendablevar":
		d.storeSendableVar(in)
		return true
	case "ldsendablevar":
		d.loadSendableVar(in)
		return true
	case "ldsendableclass":
		d.loadSendableClass(in)
		return true
	case "definesendableclass":
		d.defineSendableClass(in)
		return true
	}
	return false
}

// sendableOpName strips the callruntime prefix and the wide modifier from a
// mnemonic, leaving e.g. "stsendablevar" for both regular and wide forms.
func sendableOpName(mnemonic string) string {
	name, ok := strings.CutPrefix(baseMnemonic(mnemonic), "callruntime.")
	if !ok {
		return ""
	}
	return strings.TrimPrefix(name, "wide")
}

// newSendableEnv creates a sendable lexical environment. The frame is tracked
// like a newlexenv frame so stsendablevar and ldsendablevar share the lexical
// slot resolution. The runtime also leaves the environment in the accumulator,
// but the compiler never consumes it.
func (d *dctx) newSendableEnv(in *isa.Inst) {
	d.env.lex = append(d.env.lex, make([]Expr, int(firstImm(in))))
	d.setAcc(undefinedExpr())
}

// storeSendableVar writes the accumulator into a sendable environment slot.
// imm1 is the environment level (0 = innermost), imm2 the slot.
func (d *dctx) storeSendableVar(in *isa.Inst) {
	imm := immsOf(in)
	if len(imm) < 2 {
		return
	}
	level, slot := int(imm[0].U), int(imm[1].U)
	idx := len(d.env.lex) - 1 - level
	if idx < 0 || idx >= len(d.env.lex) {
		return
	}
	for len(d.env.lex[idx]) <= slot {
		d.env.lex[idx] = append(d.env.lex[idx], nil)
	}
	d.env.lex[idx][slot] = d.acc()
}

// loadSendableVar reads a sendable environment slot. A standalone method has
// no frame for the module sendable environment, so the runtime hole guard that
// follows the read resolves the binding. Unresolved slots keep a stable
// $sendableN_M name and are declared instead of fabricating a runtime call.
func (d *dctx) loadSendableVar(in *isa.Inst) {
	imm := immsOf(in)
	if len(imm) < 2 {
		return
	}
	level, slot := int(imm[0].U), int(imm[1].U)
	idx := len(d.env.lex) - 1 - level
	if idx >= 0 && idx < len(d.env.lex) && slot < len(d.env.lex[idx]) && d.env.lex[idx][slot] != nil {
		d.setAcc(d.env.lex[idx][slot])
		return
	}
	if name := d.lexSlotGuardName(in); name != "" && validIdent(name) && !isReservedWord(name) {
		d.bindLexSlot(idx, slot, name)
		d.setAcc(varExpr(name))
		return
	}
	name := fmt.Sprintf("$sendable%d_%d", level, slot)
	d.need[name] = true
	if !d.decls[name] {
		// An unresolved environment slot is declared explicitly with an
		// initial value rather than left dangling.
		d.declare(name)
		d.emit(&Let{Name: name, Value: undefinedExpr(), Decl: true})
	}
	d.setAcc(varExpr(name))
}

// loadSendableClass loads the constructor of the sendable class enclosing the
// method; the immediate is the environment level, not a class id. A record can
// define several sendable classes, so the name is only taken from the record
// definitions when exactly one class is present; otherwise the enclosing
// record class name is used. The fallback is a declared $sendableClass<level>
// marker, never a fabricated runtime call.
func (d *dctx) loadSendableClass(in *isa.Inst) {
	if name := d.sendableOwnerClass(); name != "" {
		d.setAcc(varExpr(name))
		return
	}
	name := fmt.Sprintf("$sendableClass%d", firstImm(in))
	d.need[name] = true
	d.setAcc(varExpr(name))
}

// defineSendableClass defines a sendable class. The class body is a separate
// record when the compiler emits one and is rendered independently, so the
// definition lowers to the class binding the instruction yields. The class
// name comes from the initializer method referenced by the instruction.
func (d *dctx) defineSendableClass(in *isa.Inst) {
	name := d.sendableInitializerName(in)
	if name == "" {
		name = fmt.Sprintf("$sendableClass%d", firstImm(in))
		d.need[name] = true
		d.emit(&Comment{Text: fmt.Sprintf("unresolved sendable class definition (%s)", name)})
		d.setAcc(varExpr(name))
		return
	}
	// The class body is not declared here, so bind the definition result at
	// function entry to keep subsequent uses defined.
	d.need[name] = true
	d.setAcc(varExpr(name))
}

// sendableOwnerClass names the sendable class whose constructor
// ldsendableclass yields for the current method.
func (d *dctx) sendableOwnerClass() string {
	if d.f == nil || d.m == nil {
		return ""
	}
	c := d.f.ClassAt(d.m.ClassID)
	if c == nil {
		return ""
	}
	if names := classSendableNames(d.f, c); len(names) == 1 {
		return names[0]
	}
	if validIdent(c.Name) && c.Name != "Anonymous" && !isReservedWord(c.Name) {
		return c.Name
	}
	return ""
}

// sendableInitializerName resolves the class name carried by the initializer
// method of a definesendableclass instruction.
func (d *dctx) sendableInitializerName(in *isa.Inst) string {
	if d.f == nil || d.m == nil {
		return ""
	}
	return sendableClassName(methodOperand(d.f, d.m, in))
}

// classSendableNames returns the distinct sendable class names defined in the
// methods of one record class.
func classSendableNames(f *abc.File, c *abc.Class) []string {
	if v, ok := sendableClassNames.Load(c); ok {
		return v.([]string)
	}
	seen := map[string]bool{}
	var names []string
	for _, m := range c.Methods {
		if m.Code == nil || len(m.Code.Bytes) == 0 {
			continue
		}
		for _, in := range isa.Decode(m.Code.Bytes) {
			if in.Insn == nil || sendableOpName(in.Insn.Mnemonic) != "definesendableclass" {
				continue
			}
			name := sendableClassName(methodOperand(f, m, &in))
			if name != "" && !seen[name] {
				seen[name] = true
				names = append(names, name)
			}
		}
	}
	v, _ := sendableClassNames.LoadOrStore(c, names)
	return v.([]string)
}

// sendableClassName extracts the class name carried by a compiled initializer
// method name such as "#~@0=#Point" or the bare "TxFileManager" emitted by
// newer compilers.
func sendableClassName(m *abc.Method) string {
	if m == nil {
		return ""
	}
	name := sanitizeMember(m.Name)
	if !validIdent(name) || isReservedWord(name) {
		return ""
	}
	switch name {
	case "Anonymous", "constructor", "func_main_0", "static_initializer":
		return ""
	}
	return name
}

// methodOperand returns the method referenced by an instruction, if any.
func methodOperand(f *abc.File, m *abc.Method, in *isa.Inst) *abc.Method {
	for _, v := range in.Values {
		if v.Kind != isa.ID || v.IDKind != "method" {
			continue
		}
		off, ok := f.ResolveOffsetByIndex(m.ID, uint32(v.U))
		if !ok {
			return nil
		}
		return f.MethodAt(off)
	}
	return nil
}
