package decomp

import (
	"os"
	"strings"
	"testing"

	"github.com/elnx/abdec/internal/abc"
)

const sendableFixturePath = "../../testdata/sendable_ops.abc"

func openSendableFixture(t *testing.T) *abc.File {
	t.Helper()
	data, err := os.ReadFile(sendableFixturePath)
	if err != nil {
		t.Fatal(err)
	}
	f, err := abc.Open(data)
	if err != nil {
		t.Fatal(err)
	}
	return f
}

func sendableFixtureMethod(t *testing.T, f *abc.File, name string) *abc.Method {
	t.Helper()
	for _, c := range f.Classes {
		for _, m := range c.Methods {
			if m.Name == name {
				return m
			}
		}
	}
	t.Fatalf("method %s not found", name)
	return nil
}

func decompileSendableFixtureMethod(t *testing.T, f *abc.File, name string) *Result {
	t.Helper()
	res, err := Method(f, sendableFixtureMethod(t, f, name))
	if err != nil {
		t.Fatalf("decompile %s: %v", name, err)
	}
	return res
}

// TestSendableOpsFixtureNoUnsupported ensures the sendable opcodes are lowered
// instead of falling through to the unsupported comment.
func TestSendableOpsFixtureNoUnsupported(t *testing.T) {
	f := openSendableFixture(t)
	ops := []string{
		"unsupported callruntime.ldsendableclass",
		"unsupported callruntime.definesendableclass",
		"unsupported callruntime.newsendableenv",
		"unsupported callruntime.stsendablevar",
		"unsupported callruntime.ldsendablevar",
	}
	checked := 0
	for _, c := range f.Classes {
		for _, m := range c.Methods {
			if m.Code == nil || len(m.Code.Bytes) == 0 {
				continue
			}
			res, err := Method(f, m)
			if err != nil {
				t.Fatalf("decompile %s: %v", m.Name, err)
			}
			checked++
			text := StmtsToString(res.Stmts)
			for _, op := range ops {
				if strings.Contains(text, op) {
					t.Fatalf("%s still unsupported in %s:\n%s", op, m.Name, text)
				}
			}
			if strings.Contains(text, "Runtime.") {
				t.Fatalf("fabricated runtime call in %s:\n%s", m.Name, text)
			}
		}
	}
	if checked == 0 {
		t.Fatal("fixture has no methods")
	}
}

func TestSendableFixtureOutput(t *testing.T) {
	f := openSendableFixture(t)
	cases := []struct {
		method string
		want   []string
		reject []string
	}{
		{
			// ldsendableclass names the class whose constructor the runtime
			// returns.
			method: "#~@0<#origin",
			want:   []string{"return Point.instance;"},
			reject: []string{"$sendableClass", "$sendable"},
		},
		{
			// ldsendablevar resolves the module sendable environment slot from
			// the hole guard that follows the read.
			method: "#~@0>#static_initializer",
			want:   []string{"new Point(1, 2)"},
			reject: []string{"$sendable0_0", "unsupported"},
		},
		{
			// definesendableclass yields the class binding; the class body is
			// not duplicated in the module initializer.
			method: "func_main_0",
			want:   []string{"static_initializer.call(Point);"},
			reject: []string{"unsupported", "$sendableClass"},
		},
	}
	for _, c := range cases {
		t.Run(c.method, func(t *testing.T) {
			res := decompileSendableFixtureMethod(t, f, c.method)
			got := StmtsToString(res.Stmts)
			for _, want := range c.want {
				if !strings.Contains(got, want) {
					t.Fatalf("%s missing %q:\n%s", c.method, want, got)
				}
			}
			for _, reject := range c.reject {
				if strings.Contains(got, reject) {
					t.Fatalf("%s contains %q:\n%s", c.method, reject, got)
				}
			}
			if c.method == "func_main_0" {
				decls := strings.Join(res.Decls, ",")
				if !strings.Contains(decls, "Point") {
					t.Fatalf("sendable class binding not declared: %v", res.Decls)
				}
			}
		})
	}
}

func TestSendableEnvWideForms(t *testing.T) {
	d := newTestDctx()
	d.exec(testInst(0xfb0c, immOperand(3))) // callruntime.widenewsendableenv
	if got, want := len(d.env.lex), 2; got != want {
		t.Fatalf("sendable env frames = %d, want %d", got, want)
	}
	if got, want := len(d.env.lex[1]), 3; got != want {
		t.Fatalf("sendable env slots = %d, want %d", got, want)
	}
	if d.env.acc == nil {
		t.Fatal("newsendableenv left no accumulator value")
	}
	d.setAcc(nil)
	d.exec(testInst(0xfb0f, immOperand(0), immOperand(2))) // callruntime.widestsendablevar
	d.exec(testInst(0xfb10, immOperand(0), immOperand(2))) // callruntime.ldsendablevar
	if got, want := exprString(d.acc()), "undefined"; got != want {
		t.Fatalf("wide sendable slot = %s, want %s", got, want)
	}
}

func TestSendableVarRoundTrip(t *testing.T) {
	cases := []struct {
		name    string
		store   uint16
		load    uint16
		sendEnv uint16
	}{
		{"imm4", 0xfb0d, 0xfb10, 0xfb0b},
		{"imm8", 0xfb0e, 0xfb11, 0xfb0b},
		{"wide", 0xfb0f, 0xfb12, 0xfb0c},
	}
	for _, c := range cases {
		t.Run(c.name, func(t *testing.T) {
			d := newTestDctx()
			d.exec(testInst(c.sendEnv, immOperand(2)))
			d.setAcc(varExpr("captured"))
			d.exec(testInst(c.store, immOperand(0), immOperand(1)))
			d.setAcc(nil)
			d.exec(testInst(c.load, immOperand(0), immOperand(1)))
			if got, want := exprString(d.acc()), "captured"; got != want {
				t.Fatalf("loaded value = %s, want %s", got, want)
			}
		})
	}
}

func TestUnresolvedSendableVarIsDeclared(t *testing.T) {
	d := newTestDctx()
	d.exec(testInst(0xfb10, immOperand(0), immOperand(2)))
	out := StmtsToString(d.stmts)
	if !strings.Contains(out, "let $sendable0_2 = undefined;") {
		t.Fatalf("unresolved sendable slot is not declared:\n%s", out)
	}
	if got, want := exprString(d.acc()), "$sendable0_2"; got != want {
		t.Fatalf("acc = %s, want %s", got, want)
	}
	if !d.need["$sendable0_2"] {
		t.Fatalf("unresolved sendable slot is not registered: %v", d.need)
	}
}

func TestUnresolvedSendableClassMarkers(t *testing.T) {
	// ldsendableclass without an enclosing class falls back to its level
	// marker.
	d := newTestDctx()
	d.exec(testInst(0xfb08, immOperand(4)))
	if got, want := exprString(d.acc()), "$sendableClass4"; got != want {
		t.Fatalf("acc = %s, want %s", got, want)
	}
	if !d.need["$sendableClass4"] {
		t.Fatalf("sendable class marker is not declared: %v", d.need)
	}

	// An unresolved definesendableclass leaves a non-unsupported comment and
	// a declared placeholder instead of fabricating a runtime call.
	d = newTestDctx()
	d.exec(testInst(0xfb07, immOperand(5)))
	out := StmtsToString(d.stmts)
	if strings.Contains(out, "unsupported") {
		t.Fatalf("definesendableclass fell through to unsupported:\n%s", out)
	}
	if !strings.Contains(out, "$sendableClass5") {
		t.Fatalf("unresolved definition marker missing:\n%s", out)
	}
	if got, want := exprString(d.acc()), "$sendableClass5"; got != want {
		t.Fatalf("acc = %s, want %s", got, want)
	}
	if !d.need["$sendableClass5"] {
		t.Fatalf("definition marker is not declared: %v", d.need)
	}
}

// TestSendableOpNameNormalizesWide covers the callruntime wide spelling, where
// the modifier follows the prefix instead of preceding it.
func TestSendableOpNameNormalizesWide(t *testing.T) {
	cases := map[string]string{
		"callruntime.newsendableenv":      "newsendableenv",
		"callruntime.widenewsendableenv":  "newsendableenv",
		"callruntime.stsendablevar":       "stsendablevar",
		"callruntime.widestsendablevar":   "stsendablevar",
		"callruntime.ldsendablevar":       "ldsendablevar",
		"callruntime.wideldsendablevar":   "ldsendablevar",
		"callruntime.definesendableclass": "definesendableclass",
		"callruntime.ldsendableclass":     "ldsendableclass",
	}
	for mnemonic, want := range cases {
		if got := sendableOpName(mnemonic); got != want {
			t.Fatalf("sendableOpName(%q) = %q, want %q", mnemonic, got, want)
		}
	}
	if got := sendableOpName("lda"); got != "" {
		t.Fatalf("sendableOpName(lda) = %q, want empty", got)
	}
}
