package decomp

import (
	"os"
	"strings"
	"testing"

	"github.com/elnx/abdec/internal/abc"
)

const protocolFixturePath = "../../testdata/opcodes_protocol.abc"

// decompileProtocolFixture decompiles one method from the protocol fixture.
func decompileProtocolFixture(t *testing.T, name string) string {
	t.Helper()
	data, err := os.ReadFile(protocolFixturePath)
	if err != nil {
		t.Fatal(err)
	}
	f, err := abc.Open(data)
	if err != nil {
		t.Fatal(err)
	}
	for _, c := range f.Classes {
		for _, m := range c.Methods {
			if m.Name != name {
				continue
			}
			res, err := Method(f, m)
			if err != nil {
				t.Fatalf("decompile %s: %v", name, err)
			}
			return StmtsToString(res.Stmts)
		}
	}
	t.Fatalf("method %s not found", name)
	return ""
}

// TestProtocolFixtureHasNoUnsupportedComments covers every fixture method that
// uses an iterator, spread, rest-argument or property-enumeration opcode.
func TestProtocolFixtureHasNoUnsupportedComments(t *testing.T) {
	for _, name := range []string{"#~B=#B", "#*#call", "#*#keys", "#*#apply", "#*#spread", "#*#values", "#*#unmapped"} {
		got := decompileProtocolFixture(t, name)
		for _, bad := range []string{
			"unsupported getiterator", "unsupported getpropiterator",
			"unsupported getnextpropname", "unsupported starrayspread",
			"unsupported apply", "unsupported copyrestargs",
			"unsupported supercallspread", "unsupported getunmappedargs",
		} {
			if strings.Contains(got, bad) {
				t.Fatalf("%s keeps %q in:\n%s", name, bad, got)
			}
		}
	}
}

// TestProtocolFixtureApproximations checks that the fixture lowers to readable
// spread, rest, apply and super-call constructs instead of raw opcode text.
func TestProtocolFixtureApproximations(t *testing.T) {
	cases := []struct{ method, want string }{
		{"#*#spread", "$t0.splice(0, 0, ...a3);"},
		{"#*#spread", "$t0[$t0.length] = a4;"},
		{"#*#call", "args.slice(1)"},
		{"#*#call", "a3.apply(undefined,"},
		{"#*#apply", "a3.apply(null, a4);"},
		{"#*#values", "for (const v1 of a3)"},
		{"#*#unmapped", "return args;"},
		{"#~B=#B", "super(...$t0);"},
	}
	for _, tc := range cases {
		got := decompileProtocolFixture(t, tc.method)
		if !strings.Contains(got, tc.want) {
			t.Fatalf("%s missing %q in:\n%s", tc.method, tc.want, got)
		}
	}
}

// TestProtocolFixtureKeepsForInRecovery guards the for-in recognizer against
// changes to the property-enumeration expressions.
func TestProtocolFixtureKeepsForInRecovery(t *testing.T) {
	got := decompileProtocolFixture(t, "#*#keys")
	if !strings.Contains(got, "for (const $t3 in a3) {") {
		t.Fatalf("for-in not recovered:\n%s", got)
	}
}

func TestGetUnmappedArgsUsesArgsArray(t *testing.T) {
	d := newTestDctx()
	d.exec(testInst(0x006c))
	if got, want := exprString(d.acc()), "args"; got != want {
		t.Fatalf("acc = %s, want %s", got, want)
	}
}

func TestCopyRestArgsSlicesArgs(t *testing.T) {
	for _, tc := range []struct {
		key  uint16
		imm  uint64
		want string
	}{
		{0x00cf, 2, "args.slice(2)"},
		{0xfd0b, 1, "args.slice(1)"}, // wide.copyrestargs
	} {
		d := newTestDctx()
		d.exec(testInst(tc.key, immOperand(tc.imm)))
		if got := StmtsToString(d.stmts); !strings.Contains(got, tc.want) {
			t.Fatalf("opcode 0x%x: statements = %q, want %s", tc.key, got, tc.want)
		}
	}
}

func TestApplyRendersFunctionApply(t *testing.T) {
	d := newTestDctx()
	d.env.acc = varExpr("fn")
	d.env.reg[1] = varExpr("ctx")
	d.env.reg[2] = varExpr("list")
	d.exec(testInst(0x00ba, immOperand(3), regOperand(1), regOperand(2)))
	if got := StmtsToString(d.stmts); !strings.Contains(got, "fn.apply(ctx, list)") {
		t.Fatalf("statements = %q, want fn.apply(ctx, list)", got)
	}
}

func TestGetIteratorSyncKeepsRecoveryShape(t *testing.T) {
	d := newTestDctx()
	d.env.acc = varExpr("xs")
	d.exec(testInst(0x0067, immOperand(0)))
	marker, ok := d.acc().(*ProtocolExpr)
	if !ok {
		t.Fatalf("acc = %T, want *ProtocolExpr", d.acc())
	}
	if marker.Kind != ProtocolIterator || marker.Variant != 0 {
		t.Fatalf("marker = %+v, want sync iterator variant 0", marker)
	}
	if got, want := exprString(d.acc()), "getiterator(xs, 0)"; got != want {
		t.Fatalf("acc = %s, want %s", got, want)
	}
}

func TestGetIteratorOtherKindIsReadable(t *testing.T) {
	d := newTestDctx()
	d.env.acc = varExpr("xs")
	d.exec(testInst(0x00ab, immOperand(1))) // 16-bit immediate form
	marker, ok := d.acc().(*ProtocolExpr)
	if !ok {
		t.Fatalf("acc = %T, want *ProtocolExpr", d.acc())
	}
	if marker.Kind != ProtocolIterator || marker.Variant != 1 {
		t.Fatalf("marker = %+v, want iterator variant 1", marker)
	}
	if got, want := exprString(d.acc()), "getIterator(xs)"; got != want {
		t.Fatalf("acc = %s, want %s", got, want)
	}
}

func TestGetPropIteratorWrapsAccumulator(t *testing.T) {
	d := newTestDctx()
	d.env.acc = varExpr("o")
	d.exec(testInst(0x0066))
	marker, ok := d.acc().(*ProtocolExpr)
	if !ok {
		t.Fatalf("acc = %T, want *ProtocolExpr", d.acc())
	}
	if marker.Kind != ProtocolPropIterator {
		t.Fatalf("marker = %+v, want property iterator", marker)
	}
	if got, want := exprString(d.acc()), "getpropiterator(o)"; got != want {
		t.Fatalf("acc = %s, want %s", got, want)
	}
}

func TestGetNextPropNameWrapsEnumerator(t *testing.T) {
	d := newTestDctx()
	d.env.reg[2] = varExpr("it")
	d.exec(testInst(0x0036, regOperand(2)))
	if got, want := exprString(d.acc()), "getnextpropname(it)"; got != want {
		t.Fatalf("acc = %s, want %s", got, want)
	}
}

func TestStarArraySpreadSplicesIntoDestination(t *testing.T) {
	d := newTestDctx()
	d.env.acc = varExpr("src")
	d.env.reg[1] = varExpr("dst")
	d.env.reg[2] = intExpr(0)
	d.exec(testInst(0x00c6, regOperand(1), regOperand(2)))
	if got, want := strings.TrimSpace(StmtsToString(d.stmts)), "dst.splice(0, 0, ...src);"; got != want {
		t.Fatalf("statements = %q, want %q", got, want)
	}
	if got, want := exprString(d.acc()), "src"; got != want {
		t.Fatalf("acc = %s, want %s", got, want)
	}
}

func TestSuperCallSpreadEmitsSpreadCall(t *testing.T) {
	d := newTestDctx()
	d.env.acc = varExpr("this")
	d.env.reg[3] = varExpr("$t0")
	d.exec(testInst(0x00b9, immOperand(3), regOperand(3)))
	if got, want := strings.TrimSpace(StmtsToString(d.stmts)), "super(...$t0);"; got != want {
		t.Fatalf("statements = %q, want %q", got, want)
	}
	if got, want := exprString(d.acc()), "this"; got != want {
		t.Fatalf("acc = %s, want %s", got, want)
	}
}
