package decomp

import (
	"strings"
	"testing"

	"github.com/elnx/abdec/internal/abc"
)

func TestIRLiftsBigIntLiteral(t *testing.T) {
	f := irOpenFixture(t, "../../testdata/opcodes_value.abc")
	m := irFixtureMethod(t, f, "#*#big")
	d, ok := decompileIR(f, m)
	if !ok {
		reason, _ := irSupportReason(f, m)
		t.Fatalf("decompileIR rejected big: %s", reason)
	}
	if got := StmtsToString(d.stmts); !strings.Contains(got, "12345678901234567890n") {
		t.Fatalf("BigInt literal missing:\n%s", got)
	}
}

func TestIRShortCircuitSharedTargetCondition(t *testing.T) {
	// Two adjacent tests whose first jump target is the second test's
	// fallthrough: c1 || !c2 true -> v2 = 10, false -> v2 = 20, join -> return.
	code := []byte{
		0x60, 0x00, // lda v0
		0x4f, 0x07, // jeqz +7 -> offset 9
		0x60, 0x01, // lda v1
		0x9b, 0x0c, 0x00, // jnez +12 -> offset 18
		0x62, 0x0a, 0x00, 0x00, 0x00, // ldai 10
		0x61, 0x02, // sta v2
		0x4d, 0x09, // jmp +9 -> offset 25
		0x62, 0x14, 0x00, 0x00, 0x00, // ldai 20
		0x61, 0x02, // sta v2
		0x60, 0x02, // lda v2
		0x64, // return
	}
	m := &abc.Method{
		Name: "short_pair",
		Code: &abc.Code{
			NumVRegs: 3,
			CodeSize: uint32(len(code)),
			Bytes:    code,
		},
	}
	d, ok := decompileIR(&abc.File{}, m)
	if !ok {
		reason, _ := irSupportReason(&abc.File{}, m)
		t.Fatalf("decompileIR rejected short_pair: %s", reason)
	}
	got := StmtsToString(d.stmts)
	for _, want := range []string{"if (", "v2 = 10;", "v2 = 20;", "return v2;"} {
		if !strings.Contains(got, want) {
			t.Fatalf("short-circuit output missing %q:\n%s", want, got)
		}
	}
}
