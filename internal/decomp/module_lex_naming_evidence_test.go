package decomp

import (
	"strings"
	"testing"

	"github.com/elnx/abdec/internal/abc"
)

func TestModuleLexFallbackUsesShortCollisionFreeName(t *testing.T) {
	const mainID = 14851281 // base36 "8ubbl"
	main := lexConcat(
		lexNewEnv(1),
		lexLda(0),
		lexStLexVar(0, 10),
		lexDefineFunc(3),
		lexRet(),
	)
	closure := lexConcat(lexLdLexVar(0, 10), lexRet())
	f, c := lexSlotFixtureFile(t,
		lexSlotFixtureMethod{name: "func_main_0", code: main, numVRegs: 1},
		lexSlotFixtureMethod{name: "#*#closure", code: closure, numVRegs: 1},
	)
	c.Methods[0].ID = mainID
	graph := buildClosureGraph(f, c)
	const want = "$moduleLex_8ubbl_a"
	if got := lexCaptureSlot(t, graph, c.Methods[1], 0, 10); got != want {
		t.Fatalf("closure capture = %q, want %s", got, want)
	}
	if !graph.isModuleLexCell(mainID, 0, 10) {
		t.Fatal("module lexical slot was not recorded as a module cell")
	}
	if out := renderModuleVars(f, []*abc.Class{c}, nil); !strings.Contains(out, "let "+want+": any;") {
		t.Fatalf("module declaration missing %s:\n%s", want, out)
	}
}

func TestModuleLexNameAvoidsExistingBinding(t *testing.T) {
	used := map[string]bool{"$moduleLex_8ubbl_a": true}
	if got := moduleLexCellName(14851281, 10, used); got != "$moduleLex_8ubbl_a_2" {
		t.Fatalf("collision fallback = %q, want $moduleLex_8ubbl_a_2", got)
	}
	if got := moduleLexCellName(14851281, 11, map[string]bool{}); got != "$moduleLex_8ubbl_b" {
		t.Fatalf("slot fallback = %q, want $moduleLex_8ubbl_b", got)
	}
}

func TestModuleLexDebugNameDoesNotRedeclareModuleSymbol(t *testing.T) {
	code := lexConcat(
		lexNewEnv(1),
		modLdTrue(),
		lexSta(0),
		lexStLexVar(0, 0),
		lexDefineFunc(3),
		lexRet(),
	)
	debug := &abc.DebugInfo{Locals: []abc.LocalVariable{
		{Name: "msg", Register: 0, StartPC: 0, EndPC: uint32(len(code))},
	}}
	closure := lexConcat(lexLdLexVar(0, 0), lexRet())
	f, c := lexSlotFixtureFile(t,
		lexSlotFixtureMethod{name: "func_main_0", code: code, numVRegs: 2, debugInfo: debug},
		lexSlotFixtureMethod{name: "#*#closure", code: closure, numVRegs: 1},
		lexSlotFixtureMethod{name: "#*#msg"},
	)
	_ = buildClosureGraph(f, c)
	if out := renderModuleVars(f, []*abc.Class{c}, nil); strings.Contains(out, "let msg: any;") {
		t.Fatalf("module cell redeclared an existing module symbol:\n%s", out)
	}
}

func TestModuleLexUsesDebugLocalProvenance(t *testing.T) {
	code := lexConcat(
		lexNewEnv(1),
		modLdTrue(),
		lexSta(0),
		lexStLexVar(0, 0),
		lexDefineFunc(3),
		lexRet(),
	)
	debug := &abc.DebugInfo{Locals: []abc.LocalVariable{
		{Name: "msg", Register: 0, StartPC: 0, EndPC: uint32(len(code))},
	}}
	closure := lexConcat(lexLdLexVar(0, 0), lexRet())
	f, c := lexSlotFixtureFile(t,
		lexSlotFixtureMethod{name: "func_main_0", code: code, numVRegs: 2, debugInfo: debug},
		lexSlotFixtureMethod{name: "#*#closure", code: closure, numVRegs: 1},
	)
	graph := buildClosureGraph(f, c)
	if got := lexCaptureSlot(t, graph, c.Methods[1], 0, 0); got != "msg" {
		t.Fatalf("closure capture = %q, want msg", got)
	}
	if graph.isModuleLexCell(c.Methods[0].ID, 0, 0) {
		t.Fatal("debug-named module slot should not allocate a synthetic cell")
	}
	if out := renderModuleVars(f, []*abc.Class{c}, nil); !strings.Contains(out, "let msg: any;") {
		t.Fatalf("debug-named module declaration missing:\n%s", out)
	}
	res, err := Method(f, c.Methods[1])
	if err != nil {
		t.Fatalf("decompile closure: %v", err)
	}
	out := StmtsToString(res.Stmts)
	if !strings.Contains(out, "return msg;") {
		t.Fatalf("closure did not bind debug-named module slot:\n%s", out)
	}
	if strings.Contains(out, "$moduleLex_") || strings.Contains(out, "$capture_") {
		t.Fatalf("closure kept a synthetic cell:\n%s", out)
	}
}
