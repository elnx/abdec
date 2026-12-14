package decomp

import (
	"os"
	"strings"
	"testing"

	"github.com/elnx/abdec/internal/abc"
	"github.com/elnx/abdec/internal/isa"
)

const valueFixturePath = "../../testdata/opcodes_value.abc"

func openValueFixture(t *testing.T) *abc.File {
	t.Helper()
	data, err := os.ReadFile(valueFixturePath)
	if err != nil {
		t.Fatal(err)
	}
	f, err := abc.Open(data)
	if err != nil {
		t.Fatal(err)
	}
	return f
}

func valueFixtureMethod(t *testing.T, f *abc.File, name string) *abc.Method {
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

func decompileValueFixtureMethod(t *testing.T, f *abc.File, name string) *Result {
	t.Helper()
	res, err := Method(f, valueFixtureMethod(t, f, name))
	if err != nil {
		t.Fatalf("decompile %s: %v", name, err)
	}
	return res
}

// TestValueOpsFixtureNoUnsupported ensures every value opcode in the fixture is
// approximated instead of falling through to the unsupported comment.
func TestValueOpsFixtureNoUnsupported(t *testing.T) {
	f := openValueFixture(t)
	ops := []string{
		"ldbigint", "istrue", "isfalse", "getmodulenamespace",
		"dynamicimport", "delobjprop", "setobjectwithproto",
		"stownbyvaluewithnameset", "copydataproperties",
	}
	for _, c := range f.Classes {
		for _, m := range c.Methods {
			if m.Code == nil || len(m.Code.Bytes) == 0 {
				continue
			}
			res, err := Method(f, m)
			if err != nil {
				t.Fatalf("decompile %s: %v", m.Name, err)
			}
			text := StmtsToString(res.Stmts)
			for _, op := range ops {
				if strings.Contains(text, "// unsupported "+op) {
					t.Fatalf("%s still unsupported in %s:\n%s", op, m.Name, text)
				}
			}
		}
	}
}

func TestValueOpsFixtureOutput(t *testing.T) {
	f := openValueFixture(t)
	cases := []struct {
		method string
		want   []string
	}{
		{"#*#big", []string{"return 12345678901234567890n;"}},
		{"#*#del", []string{`return delete a3[a4];`}},
		{"#*#dyn", []string{`return import("./m");`}},
		{"#*#proto", []string{
			"Object.setPrototypeOf($t0, a3);",
			"return $t0;",
		}},
		{"#*#copy", []string{
			"Object.assign($t0, a3);",
			"return $t0;",
		}},
	}
	for _, c := range cases {
		t.Run(c.method, func(t *testing.T) {
			got := StmtsToString(decompileValueFixtureMethod(t, f, c.method).Stmts)
			for _, want := range c.want {
				if !strings.Contains(got, want) {
					t.Fatalf("%s missing %q:\n%s", c.method, want, got)
				}
			}
		})
	}

	// The module record is absent from the fixture, so the namespace slot must
	// surface as a declared placeholder rather than an unsupported comment.
	res := decompileValueFixtureMethod(t, f, "func_main_0")
	decls := strings.Join(res.Decls, ",")
	if !strings.Contains(decls, "$moduleNamespace") {
		t.Fatalf("namespace placeholder not declared: %v", res.Decls)
	}
}

func TestLdBigIntPreservesLiteral(t *testing.T) {
	f := openValueFixture(t)
	m := valueFixtureMethod(t, f, "#*#big")
	d := newTestDctx()
	d.f, d.m = f, m
	var ldbigint *isa.Inst
	for _, inst := range isa.Decode(m.Code.Bytes) {
		if baseMnemonic(inst.Insn.Mnemonic) == "ldbigint" {
			ldbigint = &inst
			break
		}
	}
	if ldbigint == nil {
		t.Fatal("ldbigint not found")
	}
	d.exec(ldbigint)
	if got, want := exprString(d.acc()), "12345678901234567890n"; got != want {
		t.Fatalf("acc = %s, want %s", got, want)
	}
}

func TestIsTrueAndIsFalseUseAccumulator(t *testing.T) {
	cases := []struct {
		key   uint16
		want  string
		label string
	}{
		{0x0023, "!!x", "istrue"},
		{0x0024, "!x", "isfalse"},
	}
	for _, c := range cases {
		t.Run(c.label, func(t *testing.T) {
			d := newTestDctx()
			d.env.acc = varExpr("x")
			d.exec(testInst(c.key))
			if got := exprString(d.acc()); got != c.want {
				t.Fatalf("acc = %s, want %s", got, c.want)
			}
		})
	}
}

func TestDelObjPropDeletesRegisterElement(t *testing.T) {
	d := newTestDctx()
	d.env.reg[1] = varExpr("obj")
	d.env.acc = stringExpr("key")
	d.exec(testInst(0x00c2, regOperand(1)))
	if got, want := exprString(d.acc()), `delete obj["key"]`; got != want {
		t.Fatalf("acc = %s, want %s", got, want)
	}
}

func TestDeprecatedDelObjPropUsesTwoRegisters(t *testing.T) {
	d := newTestDctx()
	d.env.reg[1] = varExpr("obj")
	d.env.reg[2] = varExpr("key")
	d.exec(testInst(0xfc16, regOperand(1), regOperand(2)))
	if got, want := exprString(d.acc()), "delete obj[key]"; got != want {
		t.Fatalf("acc = %s, want %s", got, want)
	}
}

func TestStOwnByValueWithNameSetStoresAccumulator(t *testing.T) {
	d := newTestDctx()
	d.env.reg[1] = varExpr("obj")
	d.env.reg[2] = varExpr("key")
	d.env.acc = varExpr("value")
	d.exec(testInst(0x0099, immOperand(0), regOperand(1), regOperand(2)))
	if got, want := StmtsToString(d.stmts), "obj[key] = value;\n"; got != want {
		t.Fatalf("statements = %q, want %q", got, want)
	}
	if got, want := exprString(d.acc()), "value"; got != want {
		t.Fatalf("acc = %s, want %s", got, want)
	}
}

func TestModuleNamespaceFallsBackToDeclaredPlaceholder(t *testing.T) {
	d := newTestDctx()
	d.exec(testInst(0x007b, immOperand(3)))
	if got, want := exprString(d.acc()), "$moduleNamespace3"; got != want {
		t.Fatalf("acc = %s, want %s", got, want)
	}
	if !d.need["$moduleNamespace3"] {
		t.Fatalf("namespace placeholder not declared: %v", d.need)
	}
}

func TestDynamicImportRendersImportExpression(t *testing.T) {
	d := newTestDctx()
	d.env.acc = stringExpr("./m")
	d.exec(testInst(0x00bd))
	if got, want := exprString(d.acc()), `import("./m")`; got != want {
		t.Fatalf("acc = %s, want %s", got, want)
	}
}
