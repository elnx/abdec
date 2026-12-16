// Package disasm renders ArkCompiler bytecode instructions in a
// pandasm-compatible textual form. It is used for debugging and to annotate
// decompiled output.
package disasm

import (
	"fmt"
	"sort"
	"strings"

	"github.com/elnx/abdec/internal/abc"
	"github.com/elnx/abdec/internal/isa"
)

// Instruction renders a single decoded instruction, resolving string, method
// and literal-array ids against the containing ABC file.
func Instruction(f *abc.File, m *abc.Method, in *isa.Inst) string {
	if in.Unknown {
		return fmt.Sprintf("unknown 0x%02x", in.Opcode)
	}
	var b strings.Builder
	b.WriteString(in.Insn.Mnemonic)
	for i := range in.Values {
		if i == 0 {
			b.WriteByte(' ')
		} else {
			b.WriteString(", ")
		}
		b.WriteString(operand(f, m, &in.Values[i]))
	}
	return b.String()
}

func operand(f *abc.File, m *abc.Method, v *isa.Value) string {
	switch v.Kind {
	case isa.Reg:
		return RegName(m, v.Reg)
	case isa.Imm:
		switch v.Type {
		case isa.ImmF32, isa.ImmF64:
			return fmt.Sprintf("%g", v.F)
		case isa.ImmI8, isa.ImmI16, isa.ImmI32, isa.ImmI64:
			return fmt.Sprintf("%d", v.I)
		default:
			return fmt.Sprintf("%d", v.U)
		}
	case isa.ID:
		off, ok := f.ResolveOffsetByIndex(m.ID, uint32(v.U))
		if !ok || off == 0 {
			return fmt.Sprintf("id[%d]", v.U)
		}
		switch v.IDKind {
		case isa.IDKindString:
			return strconvQuote(f.String(off))
		case isa.IDKindMethod:
			return MethodRef(f, off)
		case isa.IDKindLiteralArray:
			return LiteralArray(f, off, 1)
		default:
			return fmt.Sprintf("0x%x", off)
		}
	}
	return "?"
}

// MethodRef renders a method entity as Class.method(params).
func MethodRef(f *abc.File, off uint32) string {
	m := f.MethodAt(off)
	if m == nil {
		return fmt.Sprintf("method@0x%x", off)
	}
	cls := ""
	if c := f.ClassAt(m.ClassID); c != nil {
		cls = c.Name
	}
	var params []string
	if m.Proto != nil {
		params = m.Proto.Params
	}
	return fmt.Sprintf("%s.%s(%s)", cls, m.Name, strings.Join(params, ","))
}

// LiteralArray renders a literal array, truncating long values. depth limits
// nested arrays.
func LiteralArray(f *abc.File, off uint32, depth int) string {
	vals, err := f.ParseLiteralArray(off)
	if err != nil {
		return fmt.Sprintf("literal@0x%x", off)
	}
	if depth <= 0 {
		return fmt.Sprintf("{ %d items }", len(vals))
	}
	var parts []string
	for i, v := range vals {
		if i == 8 && len(vals) > 12 {
			parts = append(parts, fmt.Sprintf("... %d more", len(vals)-8))
			break
		}
		parts = append(parts, literalValue(f, v, depth-1))
	}
	return "{ " + strings.Join(parts, ", ") + " }"
}

func literalValue(f *abc.File, v abc.LiteralValue, depth int) string {
	switch v.Tag {
	case abc.LitInt:
		return fmt.Sprintf("i32:%d", int32(v.U))
	case abc.LitBool:
		return fmt.Sprintf("u1:%d", v.U)
	case abc.LitFloat:
		return fmt.Sprintf("f32:%g", float32FromBits(v.U))
	case abc.LitDouble:
		return fmt.Sprintf("f64:%g", float64FromBits(v.U))
	case abc.LitString:
		return "string:" + strconvQuote(v.S)
	case abc.LitMethod:
		return "method:" + MethodRef(f, uint32(v.U))
	case abc.LitGenerator:
		return "generator:" + MethodRef(f, uint32(v.U))
	case abc.LitAsyncGen:
		return "async_generator:" + MethodRef(f, uint32(v.U))
	case abc.LitAccessor:
		return fmt.Sprintf("accessor:%d", v.U)
	case abc.LitMethodAff:
		return fmt.Sprintf("method_affiliate:%d", v.U)
	case abc.LitLiteralArray:
		if len(v.Sub) > 0 {
			return LiteralArray(f, uint32(v.U), depth)
		}
		return fmt.Sprintf("literal@0x%x", v.U)
	case abc.LitNull:
		return "null_value:0"
	case abc.LitBufferIndex:
		return fmt.Sprintf("literal_buffer_index:%d", v.U)
	case abc.LitBuiltinType:
		return fmt.Sprintf("builtin_type:%d", v.U)
	case abc.LitGetter:
		return "getter:" + MethodRef(f, uint32(v.U))
	case abc.LitSetter:
		return "setter:" + MethodRef(f, uint32(v.U))
	case abc.LitETSImpl:
		return "ets_implements:" + MethodRef(f, uint32(v.U))
	default:
		if v.Tag >= abc.LitArrayBase && v.Tag <= abc.LitArrayLast {
			return fmt.Sprintf("array:%d@0x%x", v.Tag-abc.LitArrayBase, v.U)
		}
		return fmt.Sprintf("tag0x%x:%d", v.Tag, v.U)
	}
}

// Method renders a whole method body in pandasm-like syntax.
func Method(f *abc.File, m *abc.Method, withOffsets bool) string {
	var b strings.Builder
	if m.Code == nil {
		fmt.Fprintf(&b, "// %s: no code (external=%v)\n", m.Name, m.External)
		return b.String()
	}
	insts := isa.Decode(m.Code.Bytes)
	labels := map[int]string{}
	for i := range insts {
		if insts[i].Insn != nil && insts[i].Insn.Jump {
			labels[insts[i].Target] = fmt.Sprintf("jump_label_%d", insts[i].Target)
		}
	}
	for i := range insts {
		pc := insts[i].Offset
		if l, ok := labels[pc]; ok {
			fmt.Fprintf(&b, "%s:\n", l)
		}
		fmt.Fprintf(&b, "\t%s", Instruction(f, m, &insts[i]))
		if withOffsets {
			fmt.Fprintf(&b, " # offset: 0x%x", pc)
		}
		if insts[i].Insn != nil && insts[i].Insn.Jump {
			fmt.Fprintf(&b, " -> 0x%x", insts[i].Target)
		}
		b.WriteByte('\n')
	}
	return b.String()
}

func strconvQuote(s string) string { return fmt.Sprintf("%q", s) }

// RegName renders a register as vN or aN, matching ark_disasm: registers at or
// above the method's vreg count are arguments.
func RegName(m *abc.Method, reg uint32) string {
	if m != nil && m.Code != nil && reg >= m.Code.NumVRegs {
		return fmt.Sprintf("a%d", reg-m.Code.NumVRegs)
	}
	return fmt.Sprintf("v%d", reg)
}

func float32FromBits(v uint64) float32 { return isa.ReadFloat32(uint32(v)) }
func float64FromBits(v uint64) float64 { return isa.ReadFloat64(v) }

// Labels returns sorted jump target offsets for a method, useful for
// diagnostics and tests.
func Labels(m *abc.Method) []int {
	if m.Code == nil {
		return nil
	}
	seen := map[int]bool{}
	for _, in := range isa.Decode(m.Code.Bytes) {
		if in.Insn != nil && in.Insn.Jump {
			seen[in.Target] = true
		}
	}
	out := make([]int, 0, len(seen))
	for k := range seen {
		out = append(out, k)
	}
	sort.Ints(out)
	return out
}
