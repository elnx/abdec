package decomp

import (
	"strings"
	"testing"

	"github.com/elnx/abdec/internal/abc"
)

// TestCapturedGenericArgBindsOriginOwnCell checks that a closure reading an
// argument stored in its parent's own lexical frame reuses the parent's
// deterministic own-cell alias, and that the parent actually materializes that
// cell instead of dropping the store.
func TestCapturedGenericArgBindsOriginOwnCell(t *testing.T) {
	outer := lexConcat(
		lexNewEnv(1),
		lexLda(9), // outer a4
		lexStLexVar(0, 0),
		lexDefineFunc(4), // entry 2+2 -> inner method
		lexRet(),
	)
	inner := lexConcat(lexLdLexVar(0, 0), lexRet())
	f, c := lexSlotFixtureFile(t,
		lexSlotFixtureMethod{name: "#*#dummy", code: lexRet(), numVRegs: 1},
		lexSlotFixtureMethod{name: "#~@1>#outer", code: outer, numVRegs: 5, numArgs: 6},
		lexSlotFixtureMethod{name: "#~@1>@2**#inner", code: inner, numVRegs: 4, numArgs: 5},
	)
	outerRes, err := Method(f, c.Methods[1])
	if err != nil {
		t.Fatalf("outer: %v", err)
	}
	if !outerRes.IR {
		t.Fatal("outer did not use the IR backend")
	}
	outerOut := StmtsToString(outerRes.Stmts)
	if !strings.Contains(outerOut, "$capture_a4_e0s0 = a4;") {
		t.Fatalf("outer did not preserve captured own cell:\n%s", outerOut)
	}
	innerRes, err := Method(f, c.Methods[2])
	if err != nil {
		t.Fatalf("inner: %v", err)
	}
	innerOut := StmtsToString(innerRes.Stmts)
	if !strings.Contains(innerOut, "return $capture_a4_e0s0;") {
		t.Fatalf("inner did not bind origin own cell:\n%s", innerOut)
	}
	if strings.Contains(innerOut, "$capture_a4;") || strings.Contains(innerOut, "_l0s0") {
		t.Fatalf("inner kept a level-keyed capture alias:\n%s", innerOut)
	}
}

// TestModuleRecordClassViewIsNotModuleRecord guards the ArkUI false-positive
// fix: only the canonical record with moduleRecordIdx metadata is a module
// record, while shallow class-group views remain user classes.
func TestModuleRecordClassViewIsNotModuleRecord(t *testing.T) {
	rec := &abc.Class{ID: 0x100, Name: "module_1_0_0", Fields: []*abc.Field{{Name: "moduleRecordIdx"}}}
	f := &abc.File{ClassByID: map[uint32]*abc.Class{rec.ID: rec}}
	if !isModuleRecordClass(f, rec) {
		t.Fatal("canonical module record was not recognized")
	}
	view := *rec
	view.Name = "Home"
	if isModuleRecordClass(f, &view) {
		t.Fatal("class-group view was misclassified as a module record")
	}
}
