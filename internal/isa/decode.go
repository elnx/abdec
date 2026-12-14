package isa

import (
	"fmt"
	"math"
)

// Decode decodes a method's bytecode into instructions. Malformed or unknown
// opcodes are represented by an Unknown instruction that consumes one byte
// (or two for a known prefix) so that decoding always advances.
func Decode(code []byte) []Inst {
	var out []Inst
	for pc := 0; pc < len(code); {
		if pc+1 > len(code) {
			break
		}
		primary := code[pc]
		key := uint16(primary)
		hdr := 1
		if primary >= 0xfb {
			if pc+1 >= len(code) {
				out = append(out, Inst{Offset: pc, Opcode: key, Unknown: true})
				break
			}
			key = uint16(primary)<<8 | uint16(code[pc+1])
			hdr = 2
		}
		insn, ok := Table[key]
		if !ok {
			out = append(out, Inst{Offset: pc, Opcode: key, Unknown: true})
			pc += hdr
			continue
		}
		size := int(insn.Size)
		if size < hdr || pc+size > len(code) {
			out = append(out, Inst{Offset: pc, Opcode: key, Insn: insn, Unknown: true})
			pc += hdr
			continue
		}
		raw := code[pc : pc+size]
		inst := Inst{Offset: pc, Opcode: key, Insn: insn}
		for _, op := range insn.Operands {
			bits := readBits(raw, op.Offset, op.Width)
			v := Value{Kind: op.Kind, Type: op.Type, Name: op.Name, IDKind: op.IDKind}
			switch op.Kind {
			case Reg:
				v.Reg = uint32(bits)
			case ID:
				v.U = bits
			case Imm:
				switch op.Type {
				case "f32":
					v.F = float64(float32FromBits(bits))
				case "f64":
					v.F = float64FromBits(bits)
				default:
					v.U = bits
					if isSignedType(op.Type) {
						v.I = signExtend(bits, op.Width)
					} else {
						v.I = int64(bits)
					}
				}
			}
			inst.Values = append(inst.Values, v)
		}
		if insn.Jump {
			for _, v := range inst.Values {
				if v.Kind == Imm && isSignedType(v.Type) {
					inst.Target = pc + int(v.I)
					break
				}
			}
		}
		out = append(out, inst)
		pc += size
	}
	return out
}

func isSignedType(t string) bool {
	return len(t) > 0 && (t[0] == 'i' || t[0] == 'f')
}

// ReadBits exposes the bit reader to other packages (testing).
func ReadBits(data []byte, offset, width uint8) uint64 { return readBits(data, offset, width) }

// SignExtend exposes sign extension (testing).
func SignExtend(v uint64, width uint8) int64 { return signExtend(v, width) }

// Name renders an operand name for diagnostics.
func (v Value) NameString() string {
	switch v.Kind {
	case Reg:
		return fmt.Sprintf("v%d", v.Reg)
	case Imm:
		if v.Type == "f32" || v.Type == "f64" {
			return fmt.Sprintf("%g", v.F)
		}
		return fmt.Sprintf("%d", v.I)
	case ID:
		return fmt.Sprintf("id(%d)", v.U)
	}
	return "?"
}

// Float helpers used by disassembly rendering.
func ReadFloat32(bits uint32) float32 { return math.Float32frombits(bits) }
func ReadFloat64(bits uint64) float64 { return math.Float64frombits(bits) }

func readBits(data []byte, bitOffset, width uint8) uint64 {
	if width == 0 {
		return 0
	}
	var v uint64
	for i := uint8(0); i < width; i++ {
		bit := bitOffset + i
		byteIdx := bit / 8
		if int(byteIdx) >= len(data) {
			return v
		}
		if data[byteIdx]>>(bit%8)&1 != 0 {
			v |= 1 << i
		}
	}
	return v
}

func signExtend(v uint64, width uint8) int64 {
	if width == 0 || width >= 64 {
		return int64(v)
	}
	shift := 64 - uint(width)
	return int64(v<<shift) >> shift
}

func float32FromBits(v uint64) float32 { return math.Float32frombits(uint32(v)) }
func float64FromBits(v uint64) float64 { return math.Float64frombits(v) }
