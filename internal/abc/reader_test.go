package abc

import "testing"

func TestULEBAndSLEB(t *testing.T) {
	r := &reader{data: []byte{0xe5, 0x8e, 0x26, 0x7f, 0x80, 0x01}}
	if got := r.uleb(); got != 624485 {
		t.Fatalf("uleb = %d, want 624485", got)
	}
	if got := r.sleb(); got != -1 {
		t.Fatalf("sleb = %d, want -1", got)
	}
	if got := r.uleb(); got != 128 {
		t.Fatalf("uleb = %d, want 128", got)
	}
}

func TestDecodeMUTF8(t *testing.T) {
	cases := []struct {
		in   []byte
		want string
	}{
		{[]byte("Index"), "Index"},
		{[]byte{0xc0, 0x80}, "\x00"},
		{[]byte{0xed, 0xa0, 0xbd, 0xed, 0xb8, 0x80}, "\U0001F600"},
	}
	for _, c := range cases {
		if got := decodeMUTF8(c.in); got != c.want {
			t.Fatalf("decodeMUTF8(%x) = %q, want %q", c.in, got, c.want)
		}
	}
}

func TestOpenRejectsBadMagic(t *testing.T) {
	data := make([]byte, 0x40)
	copy(data, "NOTPANDA")
	if _, err := Open(data); err == nil {
		t.Fatal("Open accepted bad magic")
	}
}
