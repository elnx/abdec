package isa

import "testing"

func TestDecodeSimple(t *testing.T) {
	insts := Decode([]byte{0x3e, 0x64, 0x0d})
	if len(insts) != 1 {
		t.Fatalf("got %d instructions", len(insts))
	}
	in := insts[0]
	if in.Insn.Mnemonic != "lda.str" || in.Insn.Size != 3 {
		t.Fatalf("unexpected instruction %+v", in.Insn)
	}
	if len(in.Values) != 1 || in.Values[0].Kind != ID || in.Values[0].U != 0x0d64 {
		t.Fatalf("unexpected operand %+v", in.Values)
	}
}

func TestDecodePrefixAndJump(t *testing.T) {
	insts := Decode([]byte{0xfb, 0x13, 0x02, 0x51, 0x05})
	if len(insts) != 2 {
		t.Fatalf("got %d instructions", len(insts))
	}
	if insts[0].Insn.Mnemonic != "callruntime.istrue" || insts[0].Values[0].U != 2 {
		t.Fatalf("bad prefixed instruction %+v", insts[0])
	}
	if insts[1].Insn.Mnemonic != "jnez" || insts[1].Target != 8 {
		t.Fatalf("bad jump %+v", insts[1])
	}
}

func TestReadBits(t *testing.T) {
	// op_v1_4_v2_4: low nibble 3, high nibble 5.
	if got := readBits([]byte{0x00, 0x53}, 8, 4); got != 3 {
		t.Fatalf("low nibble = %d", got)
	}
	if got := readBits([]byte{0x00, 0x53}, 12, 4); got != 5 {
		t.Fatalf("high nibble = %d", got)
	}
}
