package decomp

import (
	"os"
	"strings"
	"testing"

	"github.com/elnx/abdec/internal/abc"
)

const generatorFixturePath = "../../testdata/opcodes_generator.abc"

// decompileGeneratorFixture decompiles one method of the generator fixture.
func decompileGeneratorFixture(t *testing.T, name string) string {
	t.Helper()
	data, err := os.ReadFile(generatorFixturePath)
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

func TestGeneratorOpsNoUnsupportedComments(t *testing.T) {
	data, err := os.ReadFile(generatorFixturePath)
	if err != nil {
		t.Fatal(err)
	}
	f, err := abc.Open(data)
	if err != nil {
		t.Fatal(err)
	}
	methods := 0
	for _, c := range f.Classes {
		for _, m := range c.Methods {
			res, err := Method(f, m)
			if err != nil {
				t.Fatalf("decompile %s: %v", m.Name, err)
			}
			methods++
			got := StmtsToString(res.Stmts)
			for _, op := range []string{"suspendgenerator", "resumegenerator", "getresumemode"} {
				if strings.Contains(got, "unsupported "+op) {
					t.Fatalf("%s left an unsupported %s comment:\n%s", m.Name, op, got)
				}
				if strings.Contains(got, op) {
					t.Fatalf("%s still emits the raw opcode %q:\n%s", m.Name, op, got)
				}
			}
		}
	}
	if methods == 0 {
		t.Fatal("fixture has no methods")
	}
}

func TestGeneratorAsyncMethodKeepsAwait(t *testing.T) {
	got := decompileGeneratorFixture(t, "#*#af")
	if !strings.Contains(got, "await foo()") {
		t.Fatalf("await was lost:\n%s", got)
	}
	if !strings.Contains(got, "return") {
		t.Fatalf("return was lost:\n%s", got)
	}
	if strings.Count(got, "await") != 1 {
		t.Fatalf("await duplicated:\n%s", got)
	}
	if !strings.Contains(got, "$resumeMode") {
		t.Fatalf("resume mode marker missing:\n%s", got)
	}
}

func TestGeneratorMethodKeepsResumeChecks(t *testing.T) {
	got := decompileGeneratorFixture(t, "#*#gen")
	if !strings.Contains(got, "return") {
		t.Fatalf("return was lost:\n%s", got)
	}
	if !strings.Contains(got, "throw $resume") {
		t.Fatalf("throw branch was lost:\n%s", got)
	}
	if !strings.Contains(got, "$resumeMode") {
		t.Fatalf("resume mode marker missing:\n%s", got)
	}
}

func TestSuspendGeneratorEmitsYield(t *testing.T) {
	d := newTestDctx()
	d.env.acc = varExpr("v1")
	if !d.execGeneratorOp(testInst(0x00c3, regOperand(1))) {
		t.Fatal("suspendgenerator not handled")
	}
	if got, want := StmtsToString(d.stmts), "yield v1;\n"; got != want {
		t.Fatalf("statements = %q, want %q", got, want)
	}
	if got, want := exprString(d.acc()), "undefined"; got != want {
		t.Fatalf("acc = %s, want %s", got, want)
	}
}

func TestSuspendGeneratorEmitsAwaitOnce(t *testing.T) {
	d := newTestDctx()
	d.env.acc = &Await{X: &Call{Callee: varExpr("foo")}}
	if !d.execGeneratorOp(testInst(0x00c3, regOperand(1))) {
		t.Fatal("suspendgenerator not handled")
	}
	got := StmtsToString(d.stmts)
	if want := "await foo();\n"; got != want {
		t.Fatalf("statements = %q, want %q", got, want)
	}
	if strings.Count(got, "await") != 1 {
		t.Fatalf("await emitted more than once: %q", got)
	}
}

func TestSuspendGeneratorDropsUndefinedAndIntrinsicValues(t *testing.T) {
	for _, value := range []Expr{undefinedExpr(), &Raw{Text: "createiterresultobj(v1, v2)"}} {
		d := newTestDctx()
		d.env.acc = value
		if !d.execGeneratorOp(testInst(0x00c3, regOperand(1))) {
			t.Fatal("suspendgenerator not handled")
		}
		if len(d.stmts) != 0 {
			t.Fatalf("suspension of %s emitted %q, want nothing", exprString(value), StmtsToString(d.stmts))
		}
		if got, want := exprString(d.acc()), "undefined"; got != want {
			t.Fatalf("acc = %s, want %s", got, want)
		}
	}
}

func TestSuspendGeneratorDeprecatedUsesValueRegister(t *testing.T) {
	d := newTestDctx()
	d.env.acc = varExpr("stale")
	if !d.execGeneratorOp(testInst(0xfc17, regOperand(1), regOperand(2))) {
		t.Fatal("deprecated.suspendgenerator not handled")
	}
	if got, want := StmtsToString(d.stmts), "yield v2;\n"; got != want {
		t.Fatalf("statements = %q, want %q", got, want)
	}
}

func TestResumeGeneratorUsesDeclaredMarker(t *testing.T) {
	d := newTestDctx()
	if !d.execGeneratorOp(testInst(0x00bf)) {
		t.Fatal("resumegenerator not handled")
	}
	if got, want := exprString(d.acc()), "$resume"; got != want {
		t.Fatalf("acc = %s, want %s", got, want)
	}
	if !d.need["$resume"] {
		t.Fatal("$resume was not declared")
	}
	if len(d.stmts) != 0 {
		t.Fatalf("resumegenerator emitted statements: %s", StmtsToString(d.stmts))
	}
}

func TestGetResumeModeUsesDeclaredMarker(t *testing.T) {
	d := newTestDctx()
	if !d.execGeneratorOp(testInst(0x00c0)) {
		t.Fatal("getresumemode not handled")
	}
	if got, want := exprString(d.acc()), "$resumeMode"; got != want {
		t.Fatalf("acc = %s, want %s", got, want)
	}
	if !d.need["$resumeMode"] {
		t.Fatal("$resumeMode was not declared")
	}
	if len(d.stmts) != 0 {
		t.Fatalf("getresumemode emitted statements: %s", StmtsToString(d.stmts))
	}
}

func TestGeneratorOpsHandleDeprecatedPrefix(t *testing.T) {
	d := newTestDctx()
	if !d.execGeneratorOp(testInst(0xfc13, regOperand(1))) {
		t.Fatal("deprecated.resumegenerator not handled")
	}
	if got, want := exprString(d.acc()), "$resume"; got != want {
		t.Fatalf("acc = %s, want %s", got, want)
	}
	d = newTestDctx()
	if !d.execGeneratorOp(testInst(0xfc14, regOperand(1))) {
		t.Fatal("deprecated.getresumemode not handled")
	}
	if got, want := exprString(d.acc()), "$resumeMode"; got != want {
		t.Fatalf("acc = %s, want %s", got, want)
	}
}

func TestGeneratorOpReachesHookThroughExec(t *testing.T) {
	d := newTestDctx()
	d.env.acc = varExpr("v1")
	d.exec(testInst(0x00c3, regOperand(1)))
	if got, want := StmtsToString(d.stmts), "yield v1;\n"; got != want {
		t.Fatalf("statements = %q, want %q", got, want)
	}
}

func TestGeneratorOpDeclinesOtherOpcodes(t *testing.T) {
	d := newTestDctx()
	if d.execGeneratorOp(testInst(0x0000)) {
		t.Fatal("execGeneratorOp claimed ldundefined")
	}
}
