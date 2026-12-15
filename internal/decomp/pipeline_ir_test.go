package decomp

import (
	"strings"
	"testing"
)

// pipelinePass returns the named post pass so tests exercise the exact
// pipeline entry point that runPostPasses calls.
func pipelinePass(t *testing.T, name string) methodPass {
	t.Helper()
	for _, p := range postPasses() {
		if p.name == name {
			return p
		}
	}
	t.Fatalf("pass %q not found", name)
	return methodPass{}
}

// TestRecoverForOfStmtsSkipsIR verifies the legacy iterator recovery pass is a
// no-op for IR methods even when the statements look exactly like the compiler
// for-of protocol the pass rewrites, while legacy methods still run it.
func TestRecoverForOfStmtsSkipsIR(t *testing.T) {
	pass := pipelinePass(t, "recoverForOfStmts")

	irStmts := forOfDoneMarkerLoop()
	wantIR := StmtsToString(irStmts)
	dIR := &dctx{ir: true, stmts: irStmts}
	gotIR := StmtsToString(pass.run(dIR))
	if gotIR != wantIR {
		t.Fatalf("IR statements were rewritten:\n--- got ---\n%s\n--- want ---\n%s", gotIR, wantIR)
	}
	if strings.Contains(gotIR, "for (const ") {
		t.Fatalf("legacy for-of recovery ran on IR method:\n%s", gotIR)
	}

	legacyStmts := forOfDoneMarkerLoop()
	dLegacy := &dctx{stmts: legacyStmts}
	gotLegacy := StmtsToString(pass.run(dLegacy))
	if !strings.Contains(gotLegacy, "for (const v of xs) {") {
		t.Fatalf("legacy method did not run for-of recovery:\n%s", gotLegacy)
	}
}

// TestIRLoopPipelineSkipsForOfRecovery checks end to end that an IR method
// containing a natural loop still produces IR output through Method and is not
// rewritten by the legacy for-of recovery pass.
func TestIRLoopPipelineSkipsForOfRecovery(t *testing.T) {
	f := irOpenFixture(t, "../../testdata/control_flow.abc")
	m := irFixtureMethod(t, f, "#*#sum")
	res, err := Method(f, m)
	if err != nil {
		t.Fatal(err)
	}
	if !res.IR {
		t.Fatal("sum did not use the IR backend")
	}
	got := StmtsToString(res.Stmts)
	for _, want := range []string{
		"for (i = 0; i < a4; i = Number(i) + 1) {",
		"s = s + a3[i];",
		"return s;",
	} {
		if !strings.Contains(got, want) {
			t.Fatalf("IR loop output missing %q:\n%s", want, got)
		}
	}
	for _, bad := range []string{"for (const ", "getiterator", "getpropiterator"} {
		if strings.Contains(got, bad) {
			t.Fatalf("legacy for-of recovery touched IR output (%q):\n%s", bad, got)
		}
	}
}
