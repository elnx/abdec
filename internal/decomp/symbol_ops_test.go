package decomp

import (
	"os"
	"strings"
	"testing"

	"github.com/elnx/abdec/internal/abc"
)

const (
	lazyImportFixturePath = "../../testdata/lazy_import.abc"
	closureFixturePath    = "../../testdata/closure.abc"
	lexGuardFixturePath   = "../../testdata/lexguard.abc"
)

func openSymbolFixture(t *testing.T, path string) *abc.File {
	t.Helper()
	data, err := os.ReadFile(path)
	if err != nil {
		t.Fatal(err)
	}
	f, err := abc.Open(data)
	if err != nil {
		t.Fatal(err)
	}
	return f
}

func symbolFixtureMethod(t *testing.T, f *abc.File, name string) *abc.Method {
	t.Helper()
	for _, c := range f.Classes {
		for _, m := range c.Methods {
			if m.Name == name || strings.Contains(m.Name, name) {
				return m
			}
		}
	}
	t.Fatalf("method %s not found", name)
	return nil
}

func decompileSymbolFixtureMethod(t *testing.T, path, name string) string {
	t.Helper()
	f := openSymbolFixture(t, path)
	m := symbolFixtureMethod(t, f, name)
	res, err := Method(f, m)
	if err != nil {
		t.Fatalf("decompile %s: %v", name, err)
	}
	return StmtsToString(res.Stmts)
}

// TestLazyModuleVarResolvesImportName checks that a lazy import read uses the
// local import name from the module record instead of a fabricated runtime
// call.
func TestLazyModuleVarResolvesImportName(t *testing.T) {
	out := decompileSymbolFixtureMethod(t, lazyImportFixturePath, "lazyValue")
	if !strings.Contains(out, "X") {
		t.Fatalf("lazy import name missing from output:\n%s", out)
	}
	if strings.Contains(out, "Runtime.") {
		t.Fatalf("fabricated runtime call in output:\n%s", out)
	}
	if strings.Contains(out, "ldlazymodulevar") {
		t.Fatalf("unresolved lazy module opcode in output:\n%s", out)
	}
}

func TestLazyModuleVarFallbackNames(t *testing.T) {
	cases := []struct {
		name    string
		opcode  uint16
		imm     uint64
		want    string
		wantKey string
	}{
		{"lazy", 0xfb15, 7, "$lazyImport7", "$lazyImport7"},
		{"wide lazy", 0xfb16, 300, "$lazyImport300", "$lazyImport300"},
		{"lazy sendable", 0xfb17, 5, "$lazyImport5", "$lazyImport5"},
		{"wide lazy sendable", 0xfb18, 300, "$lazyImport300", "$lazyImport300"},
		{"sendable external", 0xfb09, 5, "$import5", "$import5"},
		{"wide sendable external", 0xfb0a, 300, "$import300", "$import300"},
	}
	for _, c := range cases {
		t.Run(c.name, func(t *testing.T) {
			d := newTestDctx()
			d.exec(testInst(c.opcode, immOperand(c.imm)))
			if got := exprString(d.acc()); got != c.want {
				t.Fatalf("acc = %s, want %s", got, c.want)
			}
			if !d.need[c.wantKey] {
				t.Fatalf("%s not registered for declaration: %v", c.wantKey, d.need)
			}
			if got := StmtsToString(d.stmts); strings.Contains(got, "Runtime.") {
				t.Fatalf("fabricated runtime call: %s", got)
			}
		})
	}
}

func TestSendableLocalModuleVarFallback(t *testing.T) {
	d := newTestDctx()
	d.exec(testInst(0xfb1a, immOperand(0)))
	if got, want := exprString(d.acc()), "$module[0]"; got != want {
		t.Fatalf("acc = %s, want %s", got, want)
	}
	if !d.need["$module"] {
		t.Fatalf("$module not registered for declaration: %v", d.need)
	}
}

// TestNewLexEnvWithNameResolvesCaptures checks that a closure body whose
// environment is created by its parent still names captured slots through the
// enclosing scope-names arrays and hole guards.
func TestNewLexEnvWithNameResolvesCaptures(t *testing.T) {
	out := decompileSymbolFixtureMethod(t, closureFixturePath, "add")
	for _, want := range []string{"calls", "base"} {
		if !strings.Contains(out, want) {
			t.Fatalf("captured name %q missing from output:\n%s", want, out)
		}
	}
	if strings.Contains(out, "$lex") {
		t.Fatalf("unresolved lexical slot left in output:\n%s", out)
	}
	if strings.Contains(out, "newlexenvwithname") {
		t.Fatalf("unhandled newlexenvwithname in output:\n%s", out)
	}
}

// TestLexGuardAfterRegisterStore covers the release-compiler shape
// `ldlexvar; sta vN; throw.undefinedifholewithname`, where the guard no longer
// immediately follows the captured read.
func TestLexGuardAfterRegisterStore(t *testing.T) {
	out := decompileSymbolFixtureMethod(t, lexGuardFixturePath, "inner")
	if !strings.Contains(out, "captured") {
		t.Fatalf("guard name after register store was not resolved:\n%s", out)
	}
	if strings.Contains(out, "$lex") {
		t.Fatalf("unresolved lexical slot left in output:\n%s", out)
	}
}

func TestUnresolvedCaptureIsExplicitlyInitialized(t *testing.T) {
	// run's environment is created by func_main_0; the slot name is
	// ambiguous within the class, so it stays unresolved but initialized.
	out := decompileSymbolFixtureMethod(t, closureFixturePath, "run")
	if !strings.Contains(out, "let $lex0_0 = undefined;") {
		t.Fatalf("unresolved capture is not explicitly initialized:\n%s", out)
	}
	if strings.Contains(out, "let $lex0_0: any;") {
		t.Fatalf("dangling capture declaration remained:\n%s", out)
	}
}

func TestRawCallRuntimeFallbackIsExplicit(t *testing.T) {
	cases := []struct {
		name   string
		opcode uint16
		imm    uint64
		want   string
	}{
		{"ldsendableclass", 0xfb08, 0, "unsupported callruntime.ldsendableclass at 0x"},
		{"callinit", 0xfb06, 0, "unsupported callruntime.callinit at 0x"},
	}
	for _, c := range cases {
		t.Run(c.name, func(t *testing.T) {
			d := newTestDctx()
			d.exec(testInst(c.opcode, immOperand(c.imm)))
			out := StmtsToString(d.stmts)
			if !strings.Contains(out, c.want) {
				t.Fatalf("missing fallback marker %q in:\n%s", c.want, out)
			}
			if strings.Contains(out, "Runtime.") {
				t.Fatalf("fabricated runtime call in:\n%s", out)
			}
		})
	}
}

func TestReceiverIsNeverAnAssignmentTarget(t *testing.T) {
	stmts := []Stmt{
		&Assign{Target: varExpr("a0"), Value: varExpr("$t2")},
		&Let{Name: "a0", Value: varExpr("$t2"), Decl: true},
		&Assign{Target: &Prop{Obj: varExpr("a0"), Name: "x"}, Value: varExpr("a0")},
		&Return{Value: varExpr("a0")},
	}
	out := StmtsToString(renameStmts(stmts, map[string]string{"a0": "this"}))
	if strings.Contains(out, "this =") {
		t.Fatalf("receiver used as assignment target:\n%s", out)
	}
	if !strings.Contains(out, "a0 = $t2;") {
		t.Fatalf("assignment target lost its register name:\n%s", out)
	}
	if !strings.Contains(out, "let a0 = $t2;") {
		t.Fatalf("declaration target lost its register name:\n%s", out)
	}
	if !strings.Contains(out, "this.x = this;") {
		t.Fatalf("receiver reads were not renamed:\n%s", out)
	}
	if !strings.Contains(out, "return this;") {
		t.Fatalf("receiver read was not renamed:\n%s", out)
	}
}
