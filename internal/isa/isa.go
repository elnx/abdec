package isa

// decoding helpers shared by the disassembler and decompiler.

// OpDir is the access direction of one instruction operand. The ISA table only
// annotates operands whose direction cannot be derived from the mnemonic, so
// DirNone is common and means "not specified" rather than "no access".
type OpDir uint8

const (
	// DirNone marks an operand without a direction annotation. Analyses must
	// treat it as both read and written so an unknown direction can never make
	// a value look dead.
	DirNone OpDir = iota
	// DirIn marks an operand the instruction only reads.
	DirIn
	// DirOut marks an operand the instruction only writes.
	DirOut
	// DirInOut marks an operand the instruction reads and writes.
	DirInOut
)

// Reads reports whether the operand is read. DirNone reports true.
func (d OpDir) Reads() bool { return d != DirOut }

// Writes reports whether the operand is written. DirNone reports true.
func (d OpDir) Writes() bool { return d != DirIn }

// ImmType classifies the encoding of an immediate operand. Keeping it as a
// small enum instead of the table's string avoids retaining three strings
// (and the GC pointer scan they require) per decoded operand.
type ImmType uint8

const (
	ImmNone ImmType = iota
	ImmU8
	ImmU16
	ImmU32
	ImmU64
	ImmI8
	ImmI16
	ImmI32
	ImmI64
	ImmF32
	ImmF64
)

func ParseImmType(s string) ImmType {
	switch s {
	case "u8":
		return ImmU8
	case "u16":
		return ImmU16
	case "u32":
		return ImmU32
	case "u64":
		return ImmU64
	case "i8":
		return ImmI8
	case "i16":
		return ImmI16
	case "i32":
		return ImmI32
	case "i64":
		return ImmI64
	case "f32":
		return ImmF32
	case "f64":
		return ImmF64
	}
	return ImmNone
}

func (t ImmType) IsSigned() bool { return t >= ImmI8 && t <= ImmF64 && t != ImmU64 }

func (t ImmType) IsFloat() bool { return t == ImmF32 || t == ImmF64 }

// IDKind classifies an ID operand. It is an enum rather than a string so the
// decoded operand arena stays free of pointers.
type IDKind uint8

const (
	IDKindNone IDKind = iota
	IDKindString
	IDKindMethod
	IDKindLiteralArray
)

func ParseIDKind(s string) IDKind {
	switch s {
	case "string":
		return IDKindString
	case "method":
		return IDKindMethod
	case "literalarray":
		return IDKindLiteralArray
	}
	return IDKindNone
}

// Value is a decoded operand.
type Value struct {
	Kind   OperandKind
	Type   ImmType
	IDKind IDKind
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
	if in.Insn == nil {
		return nil
	}
	for i := range in.Insn.Operands {
		if in.Insn.Operands[i].Name == name && i < len(in.Values) {
			return &in.Values[i]
		}
	}
	return nil
}
