package decomp

import (
	"encoding/binary"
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

// TestDefiningMethodNamesCapturedEnv checks that a closure decompiled on its
// own resolves its captured slot through the environment of the method that
// defines it: func_main_0 creates a named environment and defines run inside
// it, so run's captured slot is makeAdder even without a hole guard of its own.
func TestDefiningMethodNamesCapturedEnv(t *testing.T) {
	out := decompileSymbolFixtureMethod(t, closureFixturePath, "run")
	if !strings.Contains(out, "makeAdder") {
		t.Fatalf("defining method's capture name missing from output:\n%s", out)
	}
	if strings.Contains(out, "$lex") {
		t.Fatalf("unresolved lexical slot left in output:\n%s", out)
	}
}

func TestRawCallRuntimeFallbackIsExplicit(t *testing.T) {
	cases := []struct {
		name   string
		opcode uint16
		imm    uint64
		want   string
	}{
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

// lexSlotFixtureMethod is one method of the synthetic closure-capture fixture.
type lexSlotFixtureMethod struct {
	name      string
	code      []byte
	numVRegs  uint32
	numArgs   uint32
	debugInfo *abc.DebugInfo
}

// Synthetic bytecode for the closure-capture tests. The encodings come from the
// ISA table: newlexenv (0x09), ldlexvar (0x3c) and stlexvar (0x3d) with level
// and slot packed into nibbles, lda (0x60), sta (0x61), definefunc (0x33),
// throw.undefinedifholewithname (0xfe09 plus a 16-bit string id) and return
// (0x64).
func lexNewEnv(size int) []byte { return []byte{0x09, byte(size)} }

func lexLdLexVar(level, slot int) []byte { return []byte{0x3c, byte(level | slot<<4)} }

func lexStLexVar(level, slot int) []byte { return []byte{0x3d, byte(level | slot<<4)} }

func lexLda(reg int) []byte { return []byte{0x60, byte(reg)} }

func lexSta(reg int) []byte { return []byte{0x61, byte(reg)} }

// lexMov emits the 8-bit mov form (0x45, dst, src).
func lexMov(dst, src int) []byte { return []byte{0x45, byte(dst), byte(src)} }

// lexLdObjByName emits ldobjbyname with a 16-bit string-id table index.
func lexLdObjByName(stringIndex int) []byte {
	return []byte{0x42, 0x00, byte(stringIndex), byte(stringIndex >> 8)}
}

func lexRet() []byte { return []byte{0x64} }

func lexHoleGuard(stringID int) []byte {
	return []byte{0xfe, 0x09, byte(stringID), byte(stringID >> 8)}
}

// lexDefineFunc builds definefunc referencing an entry of the fixture id table;
// entry 2+i resolves to method i.
func lexDefineFunc(index int) []byte {
	return []byte{0x33, 0x00, byte(index), byte(index >> 8), 0x00}
}

func lexConcat(parts ...[]byte) []byte {
	var out []byte
	for _, p := range parts {
		out = append(out, p...)
	}
	return out
}

// lexSlotFixtureFile assembles a minimal in-memory ABC file whose single class
// holds the given methods. The capture scan only needs method bytecode, the
// id-to-entity table and the string table, so the fixture is built here instead
// of requiring an es2abc toolchain at test time. Id entries 0 and 1 are the
// strings "captured" and "other"; entry 2+i resolves to method i, which is what
// definefunc operands reference.
func lexSlotFixtureFile(t testing.TB, methods ...lexSlotFixtureMethod) (*abc.File, *abc.Class) {
	t.Helper()
	const (
		indexOff = 0x20
		captured = 0x60
		other    = 0x70
	)
	data := make([]byte, 0x400)
	putString := func(off int, s string) {
		data[off] = byte(len(s)<<1 | 1) // uleb tag: UTF-16 length plus ASCII flag
		copy(data[off+1:], s)
	}
	putString(captured, "captured")
	putString(other, "other")
	binary.LittleEndian.PutUint32(data[indexOff:], captured)
	binary.LittleEndian.PutUint32(data[indexOff+4:], other)

	c := &abc.Class{Name: "lexslot"}
	byOffset := map[uint32]*abc.Method{}
	for i, fm := range methods {
		m := &abc.Method{
			ID:        uint32(i),
			ClassID:   0,
			Name:      fm.name,
			DebugInfo: fm.debugInfo,
			Code: &abc.Code{
				NumVRegs: fm.numVRegs,
				NumArgs:  fm.numArgs,
				CodeSize: uint32(len(fm.code)),
				Bytes:    fm.code,
			},
		}
		c.Methods = append(c.Methods, m)
		off := uint32(0x1000 + i*0x10)
		binary.LittleEndian.PutUint32(data[indexOff+8+i*4:], off)
		byOffset[off] = m
	}
	f := &abc.File{
		Data:         data,
		Header:       abc.Header{FileSize: uint32(len(data))},
		IndexHeaders: []abc.IndexHeader{{Start: 0, End: 0x100, MethodIdxOff: indexOff, MethodIdxSize: 16}},
		Classes:      []*abc.Class{c},
		ClassByID:    map[uint32]*abc.Class{0: c},
		MethodByID:   byOffset,
	}
	return f, c
}

// lexCaptureSlot returns the name recorded for one slot of a method's captured
// environment, failing the test when the chain is missing.
func lexCaptureSlot(t *testing.T, info *closureGraph, m *abc.Method, level, slot int) string {
	t.Helper()
	chain := info.captures[m.ID]
	if chain == nil || level >= len(chain.levels) {
		t.Fatalf("no captured chain level %d for %s", level, m.Name)
	}
	return chain.levels[level][slot]
}

// lexSlotRead resolves one captured read through a dctx that only knows the
// method being decompiled, mirroring a standalone decompilation.
func lexSlotRead(f *abc.File, m *abc.Method, level, slot int) (*dctx, string) {
	d := newTestDctx()
	d.f, d.m = f, m
	d.loadLexVar(testInst(0x003c, immOperand(uint64(level)), immOperand(uint64(slot))))
	return d, StmtsToString(d.stmts)
}

// TestCapturedRegisterNameFromDefiningMethod covers the WeChat shape: the
// defining method stores one of its parameters into the environment it creates,
// and the lambda it defines reads that slot without a hole guard of its own.
func TestCapturedRegisterNameFromDefiningMethod(t *testing.T) {
	outer := lexConcat(lexNewEnv(1), lexLda(8), lexStLexVar(0, 0), lexDefineFunc(3), lexRet())
	inner := lexConcat(lexLdLexVar(0, 0), lexRet())
	f, c := lexSlotFixtureFile(t,
		lexSlotFixtureMethod{name: "#~@1>#outer", code: outer, numVRegs: 5},
		lexSlotFixtureMethod{name: "#~@1>@2**#inner", code: inner, numVRegs: 2},
	)
	info := buildClosureGraph(f, c)
	if got := lexCaptureSlot(t, info, c.Methods[1], 0, 0); got != "a3" {
		t.Fatalf("captured slot = %q, want a3", got)
	}
	d, stmts := lexSlotRead(f, c.Methods[1], 0, 0)
	if got, want := exprString(d.acc()), "a3"; got != want {
		t.Fatalf("captured read = %s, want %s", got, want)
	}
	if strings.Contains(stmts, "$lex") {
		t.Fatalf("unresolved capture declaration for a named slot:\n%s", stmts)
	}
}

// TestCapturedNameCollidesWithTargetArgument covers a capture named after the
// defining method's register that is also one of the target method's own
// arguments. The lambda's own a3 is its inferred receiver, so emitting the
// captured a3 would be rewritten to this. The capture must use a deterministic
// safe alias instead.
func TestCapturedNameCollidesWithTargetArgument(t *testing.T) {
	outer := lexConcat(lexNewEnv(1), lexLda(8), lexStLexVar(0, 0), lexDefineFunc(3), lexRet())
	inner := lexConcat(lexLdLexVar(0, 0), lexRet())
	f, c := lexSlotFixtureFile(t,
		lexSlotFixtureMethod{name: "#~@1>#outer", code: outer, numVRegs: 5, numArgs: 5},
		lexSlotFixtureMethod{name: "#~@1>@2**#inner", code: inner, numVRegs: 5, numArgs: 4},
	)
	// The defining method's capture is still traced correctly; only emitting a
	// name that the lambda itself binds is unsafe.
	info := buildClosureGraph(f, c)
	if got := lexCaptureSlot(t, info, c.Methods[1], 0, 0); got != "a3" {
		t.Fatalf("captured slot = %q, want a3", got)
	}
	d, stmts := lexSlotRead(f, c.Methods[1], 0, 0)
	const alias = "$capture_a3"
	if got, want := exprString(d.acc()), alias; got != want {
		t.Fatalf("colliding capture = %s, want %s", got, want)
	}
	if !strings.Contains(stmts, "let "+alias+": any;") {
		t.Fatalf("colliding capture alias is not declared:\n%s", stmts)
	}
	if strings.Contains(stmts, "$lex") {
		t.Fatalf("colliding capture kept an unknown placeholder:\n%s", stmts)
	}
	fresh := newTestDctx()
	fresh.f, fresh.m = f, c.Methods[1]
	if !fresh.lexNameCollides("a3") || fresh.lexNameCollides(alias) {
		t.Fatalf("alias %s is not distinct from target argument a3", alias)
	}
	res, err := Method(f, c.Methods[1])
	if err != nil {
		t.Fatalf("decompile colliding lambda: %v", err)
	}
	out := StmtsToString(res.Stmts)
	if strings.Contains(out, "this(") {
		t.Fatalf("colliding capture leaked into a this call:\n%s", out)
	}
	if !strings.Contains(out, alias) {
		t.Fatalf("colliding capture lost its safe alias:\n%s", out)
	}
	for _, tok := range identTokens(out) {
		if tok == "a3" || tok == "this" {
			t.Fatalf("colliding capture leaked target binding %q into the lambda body:\n%s", tok, out)
		}
	}
}

// TestUnrelatedGuardDoesNotNameCapture checks that another method using the same
// environment level and slot cannot rename a lambda's capture: its hole guard
// names its own binding, not the lambda's.
func TestUnrelatedGuardDoesNotNameCapture(t *testing.T) {
	outer := lexConcat(lexNewEnv(1), lexLda(8), lexStLexVar(0, 0), lexDefineFunc(3), lexRet())
	inner := lexConcat(lexLdLexVar(0, 0), lexRet())
	unrelated := lexConcat(lexLdLexVar(0, 0), lexSta(0), lexHoleGuard(1), lexRet())
	f, c := lexSlotFixtureFile(t,
		lexSlotFixtureMethod{name: "#~@1>#outer", code: outer, numVRegs: 5},
		lexSlotFixtureMethod{name: "#~@1>@2**#inner", code: inner, numVRegs: 2},
		lexSlotFixtureMethod{name: "#~@1>#other", code: unrelated, numVRegs: 2},
	)
	info := buildClosureGraph(f, c)
	if got := lexCaptureSlot(t, info, c.Methods[1], 0, 0); got != "a3" {
		t.Fatalf("captured slot = %q, want a3", got)
	}
	d, _ := lexSlotRead(f, c.Methods[1], 0, 0)
	if got, want := exprString(d.acc()), "a3"; got != want {
		t.Fatalf("captured read = %s, want %s", got, want)
	}
	if info.captures[c.Methods[2].ID] != nil {
		t.Fatalf("unrelated method gained a captured chain")
	}
}

// TestHoleGuardDoesNotCrossAnotherLoad checks that a hole guard after an
// unrelated load is not attributed to an earlier captured read. In release
// bytecode, `ldlexvar; sta; lda; call...; ldexternalmodulevar; sta;
// throw.undefinedifholewithname "hilog"` used to name the captured slot after
// the later module import.
func TestHoleGuardDoesNotCrossAnotherLoad(t *testing.T) {
	outer := lexConcat(
		lexNewEnv(2),
		lexLda(8), lexStLexVar(0, 0),
		lexLda(9), lexStLexVar(0, 1),
		lexDefineFunc(3),
		lexRet(),
	)
	inner := lexConcat(
		lexLdLexVar(0, 1),
		lexSta(0),
		lexLda(1),
		lexHoleGuard(1), // "other", belonging to the later load, not the capture
		lexRet(),
	)
	f, c := lexSlotFixtureFile(t,
		lexSlotFixtureMethod{name: "#~@1>#outer", code: outer, numVRegs: 7, numArgs: 6},
		lexSlotFixtureMethod{name: "#~@1>@2**#inner", code: inner, numVRegs: 2},
	)
	d := newTestDctx()
	d.f, d.m = f, c.Methods[1]
	d.loadLexVar(testInst(0x003c, immOperand(0), immOperand(1)))
	if got := exprString(d.acc()); got == "other" {
		t.Fatalf("later hole guard misattributed to capture: %s", got)
	}
	if got := exprString(d.acc()); got != "a2" {
		t.Fatalf("captured read = %s, want a2", got)
	}
}

// TestGuardValueCapturedByLambda checks that a value named by a hole guard in
// the defining method keeps that name when it is stored into the environment a
// lambda closes over.
func TestGuardValueCapturedByLambda(t *testing.T) {
	outer := lexConcat(
		lexNewEnv(1),
		lexLdLexVar(1, 0),
		lexSta(0),
		lexHoleGuard(0),
		lexLda(0),
		lexStLexVar(0, 0),
		lexDefineFunc(3),
		lexRet(),
	)
	inner := lexConcat(lexLdLexVar(0, 0), lexRet())
	f, c := lexSlotFixtureFile(t,
		lexSlotFixtureMethod{name: "#~@1>#outer", code: outer, numVRegs: 3},
		lexSlotFixtureMethod{name: "#~@1>@2**#inner", code: inner, numVRegs: 2},
	)
	info := buildClosureGraph(f, c)
	if got := lexCaptureSlot(t, info, c.Methods[1], 0, 0); got != "captured" {
		t.Fatalf("captured slot = %q, want captured", got)
	}
	d, stmts := lexSlotRead(f, c.Methods[1], 0, 0)
	if got, want := exprString(d.acc()), "captured"; got != want {
		t.Fatalf("captured read = %s, want %s", got, want)
	}
	if strings.Contains(stmts, "$lex") {
		t.Fatalf("unresolved capture declaration for a named slot:\n%s", stmts)
	}
}

// TestUnknownCaptureStaysExplicit checks that a slot whose value the defining
// method never names stays unresolved and is still explicitly initialized.
func TestUnknownCaptureStaysExplicit(t *testing.T) {
	outer := lexConcat(lexNewEnv(2), lexDefineFunc(3), lexRet())
	inner := lexConcat(lexLdLexVar(0, 1), lexRet())
	f, c := lexSlotFixtureFile(t,
		lexSlotFixtureMethod{name: "#~@1>#outer", code: outer, numVRegs: 2},
		lexSlotFixtureMethod{name: "#~@1>@2**#inner", code: inner, numVRegs: 2},
	)
	info := buildClosureGraph(f, c)
	if got := lexCaptureSlot(t, info, c.Methods[1], 0, 1); got != "" {
		t.Fatalf("unknown slot resolved to %q", got)
	}
	d, stmts := lexSlotRead(f, c.Methods[1], 0, 1)
	if got, want := exprString(d.acc()), "$lex0_1"; got != want {
		t.Fatalf("unknown read = %s, want %s", got, want)
	}
	if !strings.Contains(stmts, "let $lex0_1 = undefined;") {
		t.Fatalf("unknown capture is not explicitly initialized:\n%s", stmts)
	}
}

// TestNestedCapturePropagates checks that a capture read by an intermediate
// lambda and stored into a deeper environment keeps its name for the innermost
// lambda.
func TestNestedCapturePropagates(t *testing.T) {
	outer := lexConcat(lexNewEnv(1), lexLda(8), lexStLexVar(0, 0), lexDefineFunc(3), lexRet())
	mid := lexConcat(lexNewEnv(1), lexLdLexVar(1, 0), lexStLexVar(0, 0), lexDefineFunc(4), lexRet())
	leaf := lexConcat(lexLdLexVar(0, 0), lexRet())
	f, c := lexSlotFixtureFile(t,
		lexSlotFixtureMethod{name: "#~@1>#outer", code: outer, numVRegs: 5},
		lexSlotFixtureMethod{name: "#~@1>@2*#mid", code: mid, numVRegs: 2},
		lexSlotFixtureMethod{name: "#~@1>@2**#leaf", code: leaf, numVRegs: 2},
	)
	info := buildClosureGraph(f, c)
	if got := lexCaptureSlot(t, info, c.Methods[2], 0, 0); got != "a3" {
		t.Fatalf("nested captured slot = %q, want a3", got)
	}
	d, stmts := lexSlotRead(f, c.Methods[2], 0, 0)
	if got, want := exprString(d.acc()), "a3"; got != want {
		t.Fatalf("nested captured read = %s, want %s", got, want)
	}
	if strings.Contains(stmts, "$lex") {
		t.Fatalf("unresolved capture declaration for a nested slot:\n%s", stmts)
	}
}
