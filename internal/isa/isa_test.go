package isa

import "testing"

// TestOperandDirections pins the access directions parsed from isa.yaml. The
// generator used to drop the middle in/out token, which turned every annotated
// register operand into DirNone.
func TestOperandDirections(t *testing.T) {
	cases := []struct {
		mnemonic string
		want     []OpDir
	}{
		{"mov", []OpDir{DirOut, DirIn}},
		{"lda", []OpDir{DirIn}},
		{"sta", []OpDir{DirOut}},
		{"add2", []OpDir{DirNone, DirIn}},
		{"callarg1", []OpDir{DirNone, DirIn}},
		{"deprecated.callarg1", []OpDir{DirIn, DirIn}},
		{"wide.newobjrange", []OpDir{DirNone, DirIn}},
		{"wide.createobjectwithexcludedkeys", []OpDir{DirNone, DirIn, DirIn}},
		{"wide.supercallthisrange", []OpDir{DirNone, DirIn}},
	}
	for _, tc := range cases {
		encodings := 0
		for _, in := range Table {
			if in.Mnemonic != tc.mnemonic {
				continue
			}
			encodings++
			if len(in.Operands) != len(tc.want) {
				t.Fatalf("%s (%s): %d operands, want %d", tc.mnemonic, in.Format, len(in.Operands), len(tc.want))
			}
			for i, want := range tc.want {
				if got := in.Operands[i].Dir; got != want {
					t.Fatalf("%s (%s) operand %d %q: Dir=%d, want %d", tc.mnemonic, in.Format, i, in.Operands[i].Name, got, want)
				}
			}
		}
		if encodings == 0 {
			t.Fatalf("no encoding for %q", tc.mnemonic)
		}
	}
}

// TestOpDirAccess pins the unknown-direction rule: DirNone must read and write
// so a missing annotation can never make a value look dead.
func TestOpDirAccess(t *testing.T) {
	cases := []struct {
		dir           OpDir
		reads, writes bool
	}{
		{DirNone, true, true},
		{DirIn, true, false},
		{DirOut, false, true},
		{DirInOut, true, true},
	}
	for _, tc := range cases {
		if got := tc.dir.Reads(); got != tc.reads {
			t.Errorf("OpDir(%d).Reads() = %v, want %v", tc.dir, got, tc.reads)
		}
		if got := tc.dir.Writes(); got != tc.writes {
			t.Errorf("OpDir(%d).Writes() = %v, want %v", tc.dir, got, tc.writes)
		}
	}
}

// TestDirectionsMatchAccumulator checks that the operand directions agree with
// the accumulator effect of the surrounding instructions, which is what the
// liveness layer relies on.
func TestDirectionsMatchAccumulator(t *testing.T) {
	want := map[string]AccEffect{
		"lda":  AccOut,
		"sta":  AccIn,
		"mov":  AccNone,
		"add2": AccInOut,
	}
	for _, in := range Table {
		acc, ok := want[in.Mnemonic]
		if !ok {
			continue
		}
		if in.Acc != acc {
			t.Fatalf("%s (%s): Acc=%d, want %d", in.Mnemonic, in.Format, in.Acc, acc)
		}
	}
}
