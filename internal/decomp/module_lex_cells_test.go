package decomp

import (
	"strings"
	"testing"

	"github.com/elnx/abdec/internal/abc"
)

// TestModuleLexCellSharedByModuleMainAndClosure reproduces the shape of a
// bundled module (pako/index-style): func_main_0 creates its module lexical
// environment, stores an unnamed value into a slot, and defines a closure that
// reads that slot. Both sides must resolve to the same file-scope declaration
// instead of a local $lex cell and an uninitialized $capture_value alias.
func TestModuleLexCellSharedByModuleMainAndClosure(t *testing.T) {
	main := lexConcat(
		lexNewEnv(1),
		lexLda(0), // generic register value, no recoverable source name
		lexStLexVar(0, 0),
		lexDefineFunc(3), // entry 2+1 -> closure method
		lexRet(),
	)
	closure := lexConcat(lexLdLexVar(0, 0), lexRet())
	f, c := lexSlotFixtureFile(t,
		lexSlotFixtureMethod{name: "func_main_0", code: main, numVRegs: 1},
		lexSlotFixtureMethod{name: "#*#closure", code: closure, numVRegs: 1},
	)
	const want = "$moduleLex_0_0"
	graph := buildClosureGraph(f, c)
	if got := lexCaptureSlot(t, graph, c.Methods[1], 0, 0); got != want {
		t.Fatalf("closure capture = %q, want %s", got, want)
	}
	if !graph.isModuleLexCell(c.Methods[0].ID, 0, 0) {
		t.Fatal("module lexical slot was not recorded as a module cell")
	}
	if out := renderModuleVars(f, []*abc.Class{c}, nil); !strings.Contains(out, "let "+want+": any;") {
		t.Fatalf("module declaration missing %s:\n%s", want, out)
	}
	res, err := Method(f, c.Methods[1])
	if err != nil {
		t.Fatalf("decompile closure: %v", err)
	}
	out := StmtsToString(res.Stmts)
	if !strings.Contains(out, "return "+want+";") {
		t.Fatalf("closure did not bind the module cell:\n%s", out)
	}
	if strings.Contains(out, "$capture_") || strings.Contains(out, "$lex") {
		t.Fatalf("closure kept a synthetic capture or lex cell:\n%s", out)
	}
	if len(res.Decls) != 0 {
		t.Fatalf("closure declared local cells: %v", res.Decls)
	}
}

// TestPerfGuardNewCallRangeEncodingRecognized covers the newer compiler's
// callrange encoding (leading immediate 1, trailing argument count 4) used by
// the perf tracer guard, so module bindings after the guard are still hoisted.
func TestPerfGuardNewCallRangeEncodingRecognized(t *testing.T) {
	b, f, c := newPerfModuleFixture(t, false)
	main := c.Methods[2]
	scope := b.literalID(scopeNamesLit(map[int]string{0: "TAG"}))
	msg := b.stringID("HelloManagerNewRange")
	guard := func() []byte {
		code, jumpOff := modPerfTracerGuardPrefix(0, 5154)
		code = modConcat(code,
			modMov(3, 8), modMov(4, 9), modMov(5, 10), modMov(6, 0),
			modLda(2),
			[]byte{0x73, 1, 4, 3}, // callrange with leading immediate 1, arg count 4
			modLdUndefined(),
			modRet(),
		)
		target := len(code)
		code[jumpOff+1] = byte(target - jumpOff)
		return code
	}()
	code := modConcat(
		modNewLexWithName(1, scope),
		guard,
		modAssign(modLdaStr(msg), 0),
		modRetUndefined(),
	)
	main.Code.Bytes = code
	main.Code.CodeSize = uint32(len(code))

	decls, _ := moduleInitialDecls(f, c, main)
	for _, d := range decls {
		if d.name == "TAG" {
			if got := exprString(d.value); got != `"HelloManagerNewRange"` {
				t.Fatalf("TAG value = %s", got)
			}
			return
		}
	}
	t.Fatalf("module binding after new callrange perf guard was not hoisted: %+v", decls)
}

// TestProvenCaptureAliasAudit checks that a capture alias whose origin is a
// defining method argument is recognized as a proven closure capture, while an
// unresolved captured slot stays unproven.
func TestProvenCaptureAliasAudit(t *testing.T) {
	outer := lexConcat(
		lexNewEnv(1),
		lexLda(9), // outer a4 with NumVRegs=5, NumArgs=6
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
	res, err := Method(f, c.Methods[2])
	if err != nil {
		t.Fatalf("decompile inner: %v", err)
	}
	proven := provenCaptureBindings(f, c.Methods[2], res)
	const alias = "$capture_a4_e0s0"
	if !proven[alias] {
		t.Fatalf("argument-origin capture %s not proven: %v", alias, proven)
	}
	cache := newMethodCache()
	cache.audit = newAuditSession("entry/src/main/ets/Test.ets", nil)
	cache.m[c.Methods[2]] = &methodEntry{res: res}
	var b strings.Builder
	renderMethodBody(&b, f, c.Methods[2], cache)
	warnings, counts := cache.audit.result()
	if counts.UninitializedCapture != 0 {
		t.Fatalf("proven capture still warned: %+v", warnings)
	}

	// A captured slot with no recorded store has no proven origin.
	unseededOuter := lexConcat(lexNewEnv(1), lexDefineFunc(4), lexRet())
	f2, c2 := lexSlotFixtureFile(t,
		lexSlotFixtureMethod{name: "#*#dummy", code: lexRet(), numVRegs: 1},
		lexSlotFixtureMethod{name: "#~@1>#outer", code: unseededOuter, numVRegs: 1},
		lexSlotFixtureMethod{name: "#~@1>@2**#inner", code: inner, numVRegs: 1},
	)
	res2, err := Method(f2, c2.Methods[2])
	if err != nil {
		t.Fatalf("decompile unseeded inner: %v", err)
	}
	if proven2 := provenCaptureBindings(f2, c2.Methods[2], res2); len(proven2) != 0 {
		t.Fatalf("unseeded captured slot was treated as proven: %v", proven2)
	}
}
