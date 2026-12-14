package isa

// decoding helpers shared by the disassembler and decompiler.

// Value is a decoded operand.
type Value struct {
	Kind   OperandKind
	Type   string
	Name   string
	IDKind string
	Reg    uint32
	U      uint64
	I      int64
	F      float64
}

// Inst is one decoded instruction.
type Inst struct {
	Offset  int
	Opcode  uint16
	Insn    *Insn
	Values  []Value
	Target  int
	Unknown bool
}

// IsJump reports whether the instruction transfers control.
func (in *Inst) IsJump() bool { return in.Insn != nil && in.Insn.Jump }

// IsConditional reports whether the jump is conditional.
func (in *Inst) IsConditional() bool { return in.Insn != nil && in.Insn.Cond }

// IDValue returns the i-th ID operand's resolved offset value.
func (in *Inst) IDValue(f func(idx uint32) (uint32, bool)) uint32 {
	for _, v := range in.Values {
		if v.Kind == ID {
			if off, ok := f(uint32(v.U)); ok {
				return off
			}
			return 0
		}
	}
	return 0
}

// OperandValues returns operands by encoded name.
func (in *Inst) Operand(name string) *Value {
	for i := range in.Values {
		if in.Values[i].Name == name {
			return &in.Values[i]
		}
	}
	return nil
}
