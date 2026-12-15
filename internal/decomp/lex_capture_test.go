package decomp

import (
	"encoding/binary"
	"strings"
	"testing"

	"github.com/elnx/abdec/internal/abc"
)

// TestCollidingCaptureAliasCoexistsWithTargetArgument renders a lambda that
// both reads a colliding outer capture and accesses its own a3 argument. The
// receiver rewrite turns the target's a3 into this, while the captured value
// keeps its distinct alias.
func TestCollidingCaptureAliasCoexistsWithTargetArgument(t *testing.T) {
	outer := lexConcat(lexNewEnv(1), lexLda(8), lexStLexVar(0, 0), lexDefineFunc(3), lexRet())
	inner := lexConcat(
		lexLdLexVar(0, 0),
		lexSta(0),
		lexLda(8), // target's own a3 (NumVRegs=5)
		lexLdObjByName(1),
		lexSta(1),
		lexLda(0),
		[]byte{0x2a, 0x00, 0x01}, // callarg1 0, v1
		lexRet(),
	)
	f, c := lexSlotFixtureFile(t,
		lexSlotFixtureMethod{name: "#~@1>#outer", code: outer, numVRegs: 5, numArgs: 5},
		lexSlotFixtureMethod{name: "#~@1>@2**#inner", code: inner, numVRegs: 5, numArgs: 4},
	)
	res, err := Method(f, c.Methods[1])
	if err != nil {
		t.Fatalf("decompile colliding lambda: %v", err)
	}
	cache := newMethodCache()
	cache.m[c.Methods[1]] = &methodEntry{res: res}
	var b strings.Builder
	renderMethodBody(&b, f, c.Methods[1], cache)
	out := b.String()
	if !strings.Contains(out, "let $capture_a3: any;") {
		t.Fatalf("missing capture alias declaration:\n%s", out)
	}
	if !strings.Contains(out, "this.other") {
		t.Fatalf("target receiver was not rewritten to this:\n%s", out)
	}
	if !strings.Contains(out, "$capture_a3(this.other)") {
		t.Fatalf("capture read did not use its alias:\n%s", out)
	}
	if strings.Contains(out, "this(") || strings.Contains(out, "args[3]") {
		t.Fatalf("colliding capture used the receiver binding:\n%s", out)
	}
	for _, tok := range identTokens(out) {
		if tok == "a3" {
			t.Fatalf("bare target argument a3 leaked into rendered body:\n%s", out)
		}
	}
}

// TestCapturedDebugLocalNameUsesFrameRegister checks that debug locals map to
// raw frame registers (v3), not to relative argument indexes, and that an
// argument register does not inherit a same-numbered local's name.
func TestCapturedDebugLocalNameUsesFrameRegister(t *testing.T) {
	outer := lexConcat(
		lexNewEnv(2),
		lexLda(3),
		lexStLexVar(0, 0),
		lexLda(8), // outer a3 (NumVRegs=5)
		lexStLexVar(0, 1),
		lexDefineFunc(3),
		lexRet(),
	)
	inner := lexConcat(lexLdLexVar(0, 0), lexRet())
	dbg := &abc.DebugInfo{Locals: []abc.LocalVariable{
		{Name: "v3name", Register: 3, StartPC: 2},
	}}
	f, c := lexSlotFixtureFile(t,
		lexSlotFixtureMethod{name: "#~@1>#outer", code: outer, numVRegs: 5, numArgs: 4, debugInfo: dbg},
		lexSlotFixtureMethod{name: "#~@1>@2**#inner", code: inner, numVRegs: 2},
	)
	graph := buildClosureGraph(f, c)
	if got := lexCaptureSlot(t, graph, c.Methods[1], 0, 0); got != "v3name" {
		t.Fatalf("slot 0 = %q, want v3name", got)
	}
	if got := lexCaptureSlot(t, graph, c.Methods[1], 0, 1); got != "a3" {
		t.Fatalf("slot 1 = %q, want a3", got)
	}
}

// TestCapturedDebugLocalNameRanges checks that register reuse is resolved by
// the live PC range of each debug local.
func TestCapturedDebugLocalNameRanges(t *testing.T) {
	outer := lexConcat(
		lexNewEnv(2),
		lexLda(3),
		lexStLexVar(0, 0),
		lexLda(3),
		lexStLexVar(0, 1),
		lexDefineFunc(3),
		lexRet(),
	)
	inner := lexConcat(lexLdLexVar(0, 0), lexRet())
	dbg := &abc.DebugInfo{Locals: []abc.LocalVariable{
		{Name: "first", Register: 3, StartPC: 0, EndPC: 6},
		{Name: "second", Register: 3, StartPC: 6},
	}}
	f, c := lexSlotFixtureFile(t,
		lexSlotFixtureMethod{name: "#~@1>#outer", code: outer, numVRegs: 5, numArgs: 4, debugInfo: dbg},
		lexSlotFixtureMethod{name: "#~@1>@2**#inner", code: inner, numVRegs: 2},
	)
	graph := buildClosureGraph(f, c)
	if got := lexCaptureSlot(t, graph, c.Methods[1], 0, 0); got != "first" {
		t.Fatalf("slot 0 = %q, want first", got)
	}
	if got := lexCaptureSlot(t, graph, c.Methods[1], 0, 1); got != "second" {
		t.Fatalf("slot 1 = %q, want second", got)
	}
}

// TestCapturedDebugLocalAmbiguousStaysFallback checks that overlapping debug
// names for one register do not guess a binding.
func TestCapturedDebugLocalAmbiguousStaysFallback(t *testing.T) {
	outer := lexConcat(lexNewEnv(1), lexLda(3), lexStLexVar(0, 0), lexDefineFunc(3), lexRet())
	inner := lexConcat(lexLdLexVar(0, 0), lexRet())
	dbg := &abc.DebugInfo{Locals: []abc.LocalVariable{
		{Name: "first", Register: 3},
		{Name: "second", Register: 3},
	}}
	f, c := lexSlotFixtureFile(t,
		lexSlotFixtureMethod{name: "#~@1>#outer", code: outer, numVRegs: 5, numArgs: 4, debugInfo: dbg},
		lexSlotFixtureMethod{name: "#~@1>@2**#inner", code: inner, numVRegs: 2},
	)
	graph := buildClosureGraph(f, c)
	if got := lexCaptureSlot(t, graph, c.Methods[1], 0, 0); got != "v3" {
		t.Fatalf("ambiguous debug local produced %q, want fallback v3", got)
	}
}

// TestCapturedDebugParamName checks positional parameter names are mapped to
// argument registers only when the parameter list covers all arguments.
func TestCapturedDebugParamName(t *testing.T) {
	outer := lexConcat(lexNewEnv(1), lexLda(8), lexStLexVar(0, 0), lexDefineFunc(3), lexRet())
	inner := lexConcat(lexLdLexVar(0, 0), lexRet())
	f, c := lexSlotFixtureFile(t,
		lexSlotFixtureMethod{
			name: "#~@1>#outer", code: outer, numVRegs: 5, numArgs: 4,
			debugInfo: &abc.DebugInfo{Params: []string{"f0", "f1", "f2", "payload"}},
		},
		lexSlotFixtureMethod{name: "#~@1>@2**#inner", code: inner, numVRegs: 2},
	)
	graph := buildClosureGraph(f, c)
	if got := lexCaptureSlot(t, graph, c.Methods[1], 0, 0); got != "payload" {
		t.Fatalf("parameter capture = %q, want payload", got)
	}

	f2, c2 := lexSlotFixtureFile(t,
		lexSlotFixtureMethod{
			name: "#~@1>#outer", code: outer, numVRegs: 5, numArgs: 4,
			debugInfo: &abc.DebugInfo{Params: []string{"payload"}},
		},
		lexSlotFixtureMethod{name: "#~@1>@2**#inner", code: inner, numVRegs: 2},
	)
	graph2 := buildClosureGraph(f2, c2)
	if got := lexCaptureSlot(t, graph2, c2.Methods[1], 0, 0); got != "a3" {
		t.Fatalf("mismatched parameter list produced %q, want fallback a3", got)
	}
}

// lexAttachTestModule installs a module record with one regular import, one
// namespace import and one local export on the fixture class.
func lexAttachTestModule(t *testing.T, f *abc.File, c *abc.Class) {
	t.Helper()
	const (
		xOff     = 0x180
		nsOff    = 0x190
		localOff = 0x1a0
		defOff   = 0x1b0
		expOff   = 0x1c0
		reqOff   = 0x1d0
		recOff   = 0x300
	)
	put := func(off int, s string) {
		f.Data[off] = byte(len(s)<<1 | 1)
		copy(f.Data[off+1:], s)
	}
	put(xOff, "X")
	put(nsOff, "ns")
	put(localOff, "localValue")
	put(defOff, "def")
	put(expOff, "exported")
	put(reqOff, "./m")
	pos := uint32(recOff)
	u32 := func(v uint32) {
		binary.LittleEndian.PutUint32(f.Data[pos:], v)
		pos += 4
	}
	u16 := func(v uint16) {
		binary.LittleEndian.PutUint16(f.Data[pos:], v)
		pos += 2
	}
	u32(0) // literal count
	u32(1) // requests
	u32(reqOff)
	u32(1) // regular imports
	u32(xOff)
	u32(defOff)
	u16(0)
	u32(1) // namespace imports
	u32(nsOff)
	u16(0)
	u32(1) // local exports
	u32(localOff)
	u32(expOff)
	u32(0) // indirect exports
	u32(0) // star exports
	c.Fields = append(c.Fields, &abc.Field{
		Name:  "moduleRecordIdx",
		Value: &abc.FieldValue{Kind: "u32", Uint: recOff},
	})
	f.Header.FileSize = uint32(len(f.Data))
}

// TestCapturedModuleAndGlobalNames checks module, lazy-module, namespace and
// global operands stored into a closure environment become capture names.
func TestCapturedModuleAndGlobalNames(t *testing.T) {
	outer := lexConcat(
		lexNewEnv(5),
		[]byte{0x7e, 0x00}, // ldexternalmodulevar 0
		lexStLexVar(0, 0),
		[]byte{0xfb, 0x15, 0x00}, // callruntime.ldlazymodulevar 0
		lexStLexVar(0, 1),
		[]byte{0x7d, 0x00}, // ldlocalmodulevar 0
		lexStLexVar(0, 2),
		[]byte{0x7b, 0x00}, // getmodulenamespace 0
		lexStLexVar(0, 3),
		[]byte{0x3f, 0x00, 0x04, 0x00}, // tryldglobalbyname id 4 ("Promise")
		lexStLexVar(0, 4),
		lexDefineFunc(3),
		lexRet(),
	)
	inner := lexConcat(lexLdLexVar(0, 0), lexRet())
	f, c := lexSlotFixtureFile(t,
		lexSlotFixtureMethod{name: "#~@1>#outer", code: outer, numVRegs: 5, numArgs: 5},
		lexSlotFixtureMethod{name: "#~@1>@2**#inner", code: inner, numVRegs: 2},
	)
	// String id 4 sits after the two fixture strings and two methods.
	const promiseOff = 0x120
	f.Data[promiseOff] = byte(len("Promise")<<1 | 1)
	copy(f.Data[promiseOff+1:], "Promise")
	binary.LittleEndian.PutUint32(f.Data[0x30:], promiseOff)
	lexAttachTestModule(t, f, c)

	graph := buildClosureGraph(f, c)
	want := []string{"X", "X", "localValue", "ns", "Promise"}
	for slot, name := range want {
		if got := lexCaptureSlot(t, graph, c.Methods[1], 0, slot); got != name {
			t.Fatalf("capture slot %d = %q, want %q", slot, got, name)
		}
	}
}

// TestCapturedModuleWithoutRecordStaysExplicit checks that missing module
// metadata leaves module operands unresolved instead of inventing names.
func TestCapturedModuleWithoutRecordStaysExplicit(t *testing.T) {
	outer := lexConcat(
		lexNewEnv(1),
		[]byte{0x7e, 0x00}, // ldexternalmodulevar 0
		lexStLexVar(0, 0),
		lexDefineFunc(3),
		lexRet(),
	)
	inner := lexConcat(lexLdLexVar(0, 0), lexRet())
	f, c := lexSlotFixtureFile(t,
		lexSlotFixtureMethod{name: "#~@1>#outer", code: outer, numVRegs: 3},
		lexSlotFixtureMethod{name: "#~@1>@2**#inner", code: inner, numVRegs: 2},
	)
	graph := buildClosureGraph(f, c)
	if got := lexCaptureSlot(t, graph, c.Methods[1], 0, 0); got != "" {
		t.Fatalf("module capture without record resolved to %q", got)
	}
	_, stmts := lexSlotRead(f, c.Methods[1], 0, 0)
	if !strings.Contains(stmts, "let $lex0_0 = undefined;") {
		t.Fatalf("unknown module capture is not explicitly initialized:\n%s", stmts)
	}
}

// TestCollidingCaptureAliasesDistinctSlots checks that two colliding slots
// with the same original name get distinct aliases and that repeated reads of
// one slot declare it once.
func TestCollidingCaptureAliasesDistinctSlots(t *testing.T) {
	outer := lexConcat(
		lexNewEnv(2),
		lexLda(8),
		lexStLexVar(0, 0),
		lexLda(8),
		lexStLexVar(0, 1),
		lexDefineFunc(3),
		lexRet(),
	)
	inner := lexConcat(
		lexLdLexVar(0, 0),
		lexSta(0),
		lexLdLexVar(0, 1),
		lexSta(1),
		lexLdLexVar(0, 0),
		lexSta(2),
		lexRet(),
	)
	f, c := lexSlotFixtureFile(t,
		lexSlotFixtureMethod{name: "#~@1>#outer", code: outer, numVRegs: 5, numArgs: 5},
		lexSlotFixtureMethod{name: "#~@1>@2**#inner", code: inner, numVRegs: 5, numArgs: 4},
	)
	res, err := Method(f, c.Methods[1])
	if err != nil {
		t.Fatalf("decompile: %v", err)
	}
	out := StmtsToString(res.Stmts)
	if !strings.Contains(out, "$capture_a3") || !strings.Contains(out, "$capture_a3_l0s1") {
		t.Fatalf("missing distinct capture aliases:\n%s", out)
	}
	if got := strings.Count(out, "let $capture_a3: any;"); got != 1 {
		t.Fatalf("alias declared %d times, want 1:\n%s", got, out)
	}
	if strings.Contains(out, "$lex") {
		t.Fatalf("colliding slots left unknown placeholders:\n%s", out)
	}
}

// TestDefineClassWithBufferRecordsMethodCaptures checks that class methods
// referenced by a class literal array capture the defining environment.
func TestDefineClassWithBufferRecordsMethodCaptures(t *testing.T) {
	outer := lexConcat(
		lexNewEnv(1),
		lexLda(8),
		lexStLexVar(0, 0),
		lexDefineClassWithBuffer(4),
		lexRet(),
	)
	inner := lexConcat(lexLdLexVar(0, 0), lexRet())
	f, c := lexSlotFixtureFile(t,
		lexSlotFixtureMethod{name: "#&@1=#outer", code: outer, numVRegs: 5, numArgs: 5},
		lexSlotFixtureMethod{name: "#&@1>#inner", code: inner, numVRegs: 5, numArgs: 4},
	)
	const arrayOff = 0x160
	pos := arrayOff
	binary.LittleEndian.PutUint32(f.Data[pos:], 2) // two count units per literal
	pos += 4
	f.Data[pos] = 0x06 // LiteralTag LitMethod
	binary.LittleEndian.PutUint32(f.Data[pos+1:], 0x1010)
	binary.LittleEndian.PutUint32(f.Data[0x30:], arrayOff)

	graph := buildClosureGraph(f, c)
	if got := lexCaptureSlot(t, graph, c.Methods[1], 0, 0); got != "a3" {
		t.Fatalf("class method capture = %q, want a3", got)
	}
	d, stmts := lexSlotRead(f, c.Methods[1], 0, 0)
	if got, want := exprString(d.acc()), "$capture_a3"; got != want {
		t.Fatalf("class method capture read = %s, want %s", got, want)
	}
	if !strings.Contains(stmts, "let $capture_a3: any;") {
		t.Fatalf("class method capture alias not declared:\n%s", stmts)
	}
}

// TestSuperCallReceiverCaptureAlias covers the constructor shape where the
// receiver is first stored from a register and later overwritten by the super
// call result.
func TestSuperCallReceiverCaptureAlias(t *testing.T) {
	outer := lexConcat(
		lexNewEnv(1),
		lexLda(6), // receiver argument a2 with NumVRegs=4
		lexStLexVar(0, 0),
		[]byte{0x32, 0x00, 0x00, 0x00}, // supercallthisrange 0, 0, v0
		lexSta(0),
		lexLda(0),
		lexStLexVar(0, 0),
		lexDefineFunc(3),
		lexRet(),
	)
	inner := lexConcat(lexLdLexVar(0, 0), lexRet())
	f, c := lexSlotFixtureFile(t,
		lexSlotFixtureMethod{name: "#&@1=#outer", code: outer, numVRegs: 4, numArgs: 3},
		lexSlotFixtureMethod{name: "#&@1>#inner", code: inner, numVRegs: 3, numArgs: 3},
	)
	graph := buildClosureGraph(f, c)
	if got := lexCaptureSlot(t, graph, c.Methods[1], 0, 0); got != "this" {
		t.Fatalf("receiver capture = %q, want this", got)
	}
	d, stmts := lexSlotRead(f, c.Methods[1], 0, 0)
	if got, want := exprString(d.acc()), "$capture_this"; got != want {
		t.Fatalf("receiver capture read = %s, want %s", got, want)
	}
	if !strings.Contains(stmts, "let $capture_this: any;") {
		t.Fatalf("receiver capture alias not declared:\n%s", stmts)
	}
	if strings.Contains(stmts, "$lex") || strings.Contains(stmts, "this(") {
		t.Fatalf("receiver capture leaked or stayed unknown:\n%s", stmts)
	}
}

// TestCreateObjectLiteralRecordsMethodCaptures checks that callbacks embedded
// in createobjectwithbuffer capture the defining environment.
func TestCreateObjectLiteralRecordsMethodCaptures(t *testing.T) {
	outer := lexConcat(
		lexNewEnv(1),
		lexLda(8),
		lexStLexVar(0, 0),
		[]byte{0x07, 0x00, 0x04, 0x00}, // createobjectwithbuffer 0, literal id 4
		lexRet(),
	)
	inner := lexConcat(lexLdLexVar(0, 0), lexRet())
	f, c := lexSlotFixtureFile(t,
		lexSlotFixtureMethod{name: "#~@0#outer", code: outer, numVRegs: 5, numArgs: 5},
		lexSlotFixtureMethod{name: "#~@0>#callback", code: inner, numVRegs: 5, numArgs: 4},
	)
	const arrayOff = 0x160
	pos := arrayOff
	binary.LittleEndian.PutUint32(f.Data[pos:], 2)
	pos += 4
	f.Data[pos] = 0x06 // LiteralTag LitMethod
	binary.LittleEndian.PutUint32(f.Data[pos+1:], 0x1010)
	binary.LittleEndian.PutUint32(f.Data[0x30:], arrayOff)

	graph := buildClosureGraph(f, c)
	if got := lexCaptureSlot(t, graph, c.Methods[1], 0, 0); got != "a3" {
		t.Fatalf("callback capture = %q, want a3", got)
	}
	d, stmts := lexSlotRead(f, c.Methods[1], 0, 0)
	if got, want := exprString(d.acc()), "$capture_a3"; got != want {
		t.Fatalf("callback capture read = %s, want %s", got, want)
	}
	if !strings.Contains(stmts, "let $capture_a3: any;") {
		t.Fatalf("callback capture alias not declared:\n%s", stmts)
	}
}

// lexDefineClassWithBuffer emits defineclasswithbuffer whose method operand is
// the fixture's second method (index 3) and whose literal array is litID.
func lexDefineClassWithBuffer(litID int) []byte {
	return []byte{0x35, 0x00, 0x03, 0x00, byte(litID), byte(litID >> 8), 0x00, 0x00, 0x00}
}

// TestUnrelatedScopeNamesDoNotNameOtherMethods verifies that scope-names
// arrays only name the environment they create, never another method's
// capture.
func TestUnrelatedScopeNamesDoNotNameOtherMethods(t *testing.T) {
	named := lexConcat(lexNewEnvWithName(4), lexRet())
	reader := lexConcat(lexLdLexVar(0, 0), lexRet())
	f, c := lexSlotFixtureFile(t,
		lexSlotFixtureMethod{name: "named", code: named, numVRegs: 2},
		lexSlotFixtureMethod{name: "reader", code: reader, numVRegs: 2},
	)
	const (
		nameOff  = 0x140
		arrayOff = 0x160
	)
	f.Data[nameOff] = byte(len("stolen")<<1 | 1)
	copy(f.Data[nameOff+1:], "stolen")
	// Literal array encoding: pair count (2 per literal), then
	// [LitInt 1, LitString "stolen", LitInt 0].
	pos := arrayOff
	binary.LittleEndian.PutUint32(f.Data[pos:], 6)
	pos += 4
	putLit := func(tag byte, value uint32) {
		f.Data[pos] = tag
		binary.LittleEndian.PutUint32(f.Data[pos+1:], value)
		pos += 5
	}
	putLit(0x02, 1)
	putLit(0x05, nameOff)
	putLit(0x02, 0)
	// Index entry 4 (after two strings and two methods) resolves the literal.
	binary.LittleEndian.PutUint32(f.Data[0x30:], arrayOff)

	graph := buildClosureGraph(f, c)
	if graph.captures[c.Methods[1].ID] != nil {
		t.Fatalf("unread method gained a capture chain")
	}
	_, stmts := lexSlotRead(f, c.Methods[1], 0, 0)
	if strings.Contains(stmts, "stolen") {
		t.Fatalf("unrelated scope name leaked into reader:\n%s", stmts)
	}
	if !strings.Contains(stmts, "let $lex0_0 = undefined;") {
		t.Fatalf("reader capture is not explicit:\n%s", stmts)
	}
}

// lexNewEnvWithName emits newlexenvwithname 0 referencing the given id.
func lexNewEnvWithName(id int) []byte {
	return []byte{0xb6, 0x00, byte(id), byte(id >> 8)}
}

// TestDefineFuncTargetNameCapturedByDeferredStore covers the Reflect-shaped
// defining method: a named function closure is stored into a lexical slot after
// the inner method was already defined, and the inner method reads the slot with
// no hole guard of its own.
func TestDefineFuncTargetNameCapturedByDeferredStore(t *testing.T) {
	outer := lexConcat(
		lexNewEnv(1),
		lexDefineFunc(3), // inner method, defined before the slot is stored
		lexDefineFunc(4), // target method 2: #***^1*#MakeDictionary
		lexStLexVar(0, 0),
		lexRet(),
	)
	inner := lexConcat(lexLdLexVar(0, 0), lexRet())
	named := lexRet()
	f, c := lexSlotFixtureFile(t,
		lexSlotFixtureMethod{name: "#***^1*#", code: outer, numVRegs: 2},
		lexSlotFixtureMethod{name: "#***^1*#^1", code: inner, numVRegs: 2},
		lexSlotFixtureMethod{name: "#***^1*#MakeDictionary", code: named, numVRegs: 2},
	)
	graph := buildClosureGraph(f, c)
	if got := lexCaptureSlot(t, graph, c.Methods[1], 0, 0); got != "MakeDictionary" {
		t.Fatalf("defined function capture = %q, want MakeDictionary", got)
	}
	d, stmts := lexSlotRead(f, c.Methods[1], 0, 0)
	if got, want := exprString(d.acc()), "MakeDictionary"; got != want {
		t.Fatalf("captured function read = %s, want %s", got, want)
	}
	if strings.Contains(stmts, "$lex") {
		t.Fatalf("named function capture stayed unresolved:\n%s", stmts)
	}
}

// TestAnonymousDefineFuncUsesExplicitSlotAlias checks that an anonymous target
// does not invent a source name and instead falls back to an explicit
// slot-identified capture alias.
func TestAnonymousDefineFuncUsesExplicitSlotAlias(t *testing.T) {
	outer := lexConcat(
		lexNewEnv(1),
		lexDefineFunc(4), // target method 2 is anonymous
		lexStLexVar(0, 0),
		lexDefineFunc(3),
		lexRet(),
	)
	inner := lexConcat(lexLdLexVar(0, 0), lexRet())
	f, c := lexSlotFixtureFile(t,
		lexSlotFixtureMethod{name: "#~@1>#outer", code: outer, numVRegs: 2},
		lexSlotFixtureMethod{name: "#~@1>@2**#inner", code: inner, numVRegs: 2},
		lexSlotFixtureMethod{name: "#~@1>@2**#", code: lexRet(), numVRegs: 2},
	)
	graph := buildClosureGraph(f, c)
	if got := lexCaptureSlot(t, graph, c.Methods[1], 0, 0); got != "" {
		t.Fatalf("anonymous function produced source name %q", got)
	}
	d, stmts := lexSlotRead(f, c.Methods[1], 0, 0)
	const alias = "$capture_value_l0s0"
	if got, want := exprString(d.acc()), alias; got != want {
		t.Fatalf("anonymous function capture = %s, want %s", got, want)
	}
	if !strings.Contains(stmts, "let "+alias+": any;") {
		t.Fatalf("fallback capture alias is not declared:\n%s", stmts)
	}
}

// TestGenericConflictKeepsSafeAlias checks that different generic register
// origins do not discard a captured slot; the resolver emits a safe alias.
func TestGenericConflictKeepsSafeAlias(t *testing.T) {
	outer := lexConcat(
		lexNewEnv(1),
		lexLda(0),
		lexStLexVar(0, 0),
		lexLda(1),
		lexStLexVar(0, 0),
		lexDefineFunc(3),
		lexRet(),
	)
	inner := lexConcat(lexLdLexVar(0, 0), lexRet())
	f, c := lexSlotFixtureFile(t,
		lexSlotFixtureMethod{name: "#~@1>#outer", code: outer, numVRegs: 2},
		lexSlotFixtureMethod{name: "#~@1>@2**#inner", code: inner, numVRegs: 1},
	)
	graph := buildClosureGraph(f, c)
	if got := lexCaptureSlot(t, graph, c.Methods[1], 0, 0); got != "v0" {
		t.Fatalf("generic conflict slot = %q, want first origin v0", got)
	}
	d, stmts := lexSlotRead(f, c.Methods[1], 0, 0)
	const alias = "$capture_v0"
	if got, want := exprString(d.acc()), alias; got != want {
		t.Fatalf("generic conflict read = %s, want %s", got, want)
	}
	if !strings.Contains(stmts, "let "+alias+": any;") || strings.Contains(stmts, "$lex") {
		t.Fatalf("generic conflict did not produce a safe alias:\n%s", stmts)
	}
}

// TestNonGenericNameBeatsGenericOrigin checks that a meaningful function name
// replaces an earlier generic register origin in the same slot.
func TestNonGenericNameBeatsGenericOrigin(t *testing.T) {
	outer := lexConcat(
		lexNewEnv(1),
		lexLda(0),
		lexStLexVar(0, 0),
		lexDefineFunc(4), // target method 2: MakeDictionary
		lexStLexVar(0, 0),
		lexDefineFunc(3),
		lexRet(),
	)
	inner := lexConcat(lexLdLexVar(0, 0), lexRet())
	f, c := lexSlotFixtureFile(t,
		lexSlotFixtureMethod{name: "#~@1>#outer", code: outer, numVRegs: 2},
		lexSlotFixtureMethod{name: "#~@1>@2**#inner", code: inner, numVRegs: 2},
		lexSlotFixtureMethod{name: "#~@1>#MakeDictionary", code: lexRet(), numVRegs: 2},
	)
	graph := buildClosureGraph(f, c)
	if got := lexCaptureSlot(t, graph, c.Methods[1], 0, 0); got != "MakeDictionary" {
		t.Fatalf("slot = %q, want MakeDictionary over generic origin", got)
	}
	d, _ := lexSlotRead(f, c.Methods[1], 0, 0)
	if got, want := exprString(d.acc()), "MakeDictionary"; got != want {
		t.Fatalf("captured read = %s, want %s", got, want)
	}
}

// TestGuardNamePreferredOverGenericCapture checks that a hole guard in the
// target method supplies a meaningful binding name instead of a captured
// fallback register origin.
func TestGuardNamePreferredOverGenericCapture(t *testing.T) {
	outer := lexConcat(
		lexNewEnv(1),
		lexLda(0),
		lexStLexVar(0, 0),
		lexDefineFunc(3),
		lexRet(),
	)
	inner := lexConcat(
		lexLdLexVar(0, 0),
		lexSta(0),
		lexHoleGuard(0), // "captured"
		lexRet(),
	)
	f, c := lexSlotFixtureFile(t,
		lexSlotFixtureMethod{name: "#~@1>#outer", code: outer, numVRegs: 2},
		lexSlotFixtureMethod{name: "#~@1>@2**#inner", code: inner, numVRegs: 1},
	)
	res, err := Method(f, c.Methods[1])
	if err != nil {
		t.Fatalf("decompile guarded capture: %v", err)
	}
	out := StmtsToString(res.Stmts)
	if !strings.Contains(out, "captured") {
		t.Fatalf("guarded capture did not use guard name:\n%s", out)
	}
	if strings.Contains(out, "$lex") || strings.Contains(out, "this(") || strings.Contains(out, "$capture_") {
		t.Fatalf("guarded capture collided or stayed unresolved:\n%s", out)
	}
}

// TestCapturedModuleBindingUsesDeferredStore checks module import provenance is
// captured even when the inner method is defined before the slot store.
func TestCapturedModuleBindingUsesDeferredStore(t *testing.T) {
	outer := lexConcat(
		lexNewEnv(1),
		lexDefineFunc(3),
		[]byte{0x7e, 0x00}, // ldexternalmodulevar 0
		lexStLexVar(0, 0),
		lexRet(),
	)
	inner := lexConcat(lexLdLexVar(0, 0), lexRet())
	f, c := lexSlotFixtureFile(t,
		lexSlotFixtureMethod{name: "#~@1>#outer", code: outer, numVRegs: 2},
		lexSlotFixtureMethod{name: "#~@1>@2**#inner", code: inner, numVRegs: 2},
	)
	lexAttachTestModule(t, f, c)
	graph := buildClosureGraph(f, c)
	if got := lexCaptureSlot(t, graph, c.Methods[1], 0, 0); got != "X" {
		t.Fatalf("module capture = %q, want X", got)
	}
	d, stmts := lexSlotRead(f, c.Methods[1], 0, 0)
	if got, want := exprString(d.acc()), "X"; got != want {
		t.Fatalf("module read = %s, want %s", got, want)
	}
	if strings.Contains(stmts, "$lex") {
		t.Fatalf("module capture stayed unresolved:\n%s", stmts)
	}
}

// TestUnnamedCaptureAliasNeverBecomesReceiver checks that an explicit fallback
// alias for an unnamed object capture stays distinct from the target receiver.
func TestUnnamedCaptureAliasNeverBecomesReceiver(t *testing.T) {
	outer := lexConcat(
		lexNewEnv(1),
		[]byte{0x04}, // createemptyobject
		lexStLexVar(0, 0),
		lexDefineFunc(3),
		lexRet(),
	)
	inner := lexConcat(
		lexLdLexVar(0, 0),
		lexSta(0),
		lexLda(8), // target a3 receiver (NumVRegs=5)
		lexLdObjByName(1),
		lexSta(1),
		lexLda(0),
		[]byte{0x2a, 0x00, 0x01}, // callarg1 0, v1
		lexRet(),
	)
	f, c := lexSlotFixtureFile(t,
		lexSlotFixtureMethod{name: "#~@1>#outer", code: outer, numVRegs: 2},
		lexSlotFixtureMethod{name: "#~@1>@2**#inner", code: inner, numVRegs: 5, numArgs: 4},
	)
	res, err := Method(f, c.Methods[1])
	if err != nil {
		t.Fatalf("decompile unnamed capture: %v", err)
	}
	cache := newMethodCache()
	cache.m[c.Methods[1]] = &methodEntry{res: res}
	var b strings.Builder
	renderMethodBody(&b, f, c.Methods[1], cache)
	out := b.String()
	const alias = "$capture_value_l0s0"
	if !strings.Contains(out, "let "+alias+": any;") {
		t.Fatalf("missing explicit slot alias declaration:\n%s", out)
	}
	if !strings.Contains(out, alias+"(this.other)") {
		t.Fatalf("alias was not used distinctly from this:\n%s", out)
	}
	if strings.Contains(out, "this(") || strings.Contains(out, "$lex") {
		t.Fatalf("unnamed capture leaked into receiver or placeholder:\n%s", out)
	}
}

// TestDefineClassWithBufferOrdersNestedClosureCaptures covers the definition
// graph where a method defined by a class/object literal defines another
// closure. The literal method must be simulated after its definer, otherwise
// the inner closure records an empty captured environment.
func TestDefineClassWithBufferOrdersNestedClosureCaptures(t *testing.T) {
	holder := lexConcat(
		lexNewEnv(1),
		lexLda(8),
		lexStLexVar(0, 0),
		[]byte{0x07, 0x00, 0x05, 0x00}, // createobjectwithbuffer 0, literal id 5
		lexRet(),
	)
	defined := lexConcat(lexDefineFunc(4), lexRet()) // target method 2
	inner := lexConcat(lexLdLexVar(0, 0), lexRet())
	f, c := lexSlotFixtureFile(t,
		lexSlotFixtureMethod{name: "#~@1>#defined", code: defined, numVRegs: 2},
		lexSlotFixtureMethod{name: "#~@0#holder", code: holder, numVRegs: 5},
		lexSlotFixtureMethod{name: "#~@0>#inner", code: inner, numVRegs: 2},
	)
	const arrayOff = 0x160
	pos := arrayOff
	binary.LittleEndian.PutUint32(f.Data[pos:], 2)
	pos += 4
	f.Data[pos] = 0x06                                    // LiteralTag LitMethod
	binary.LittleEndian.PutUint32(f.Data[pos+1:], 0x1000) // method 0 offset
	binary.LittleEndian.PutUint32(f.Data[0x34:], arrayOff)

	graph := buildClosureGraph(f, c)
	if got := lexCaptureSlot(t, graph, c.Methods[2], 0, 0); got != "a3" {
		t.Fatalf("nested closure capture = %q, want a3", got)
	}
	d, stmts := lexSlotRead(f, c.Methods[2], 0, 0)
	if got, want := exprString(d.acc()), "a3"; got != want {
		t.Fatalf("nested closure read = %s, want %s", got, want)
	}
	if strings.Contains(stmts, "$lex") {
		t.Fatalf("nested closure capture stayed unresolved:\n%s", stmts)
	}
}

// TestHandlerDefinedClosureCapturesHandlerSlot covers a closure defined in a
// catch handler. The handler is an exception-only root, but its stores still
// populate the environment captured by the closure it defines.
func TestHandlerDefinedClosureCapturesHandlerSlot(t *testing.T) {
	outer := lexConcat(
		lexNewEnv(2),      // @0
		lexLda(8),         // @2 try body start
		lexStLexVar(0, 0), // @4
		lexRet(),          // @6
		lexLda(8),         // @7 handler
		lexStLexVar(0, 1), // @9
		lexDefineFunc(3),  // @11 target inner method 1
		lexRet(),          // @16
	)
	inner := lexConcat(lexLdLexVar(0, 1), lexRet())
	f, c := lexSlotFixtureFile(t,
		lexSlotFixtureMethod{name: "#~@0#outer", code: outer, numVRegs: 5},
		lexSlotFixtureMethod{name: "#~@0>#inner", code: inner, numVRegs: 2},
	)
	c.Methods[0].Code.TryBlocks = []abc.TryBlock{{
		StartPC: 2,
		Length:  5,
		Catches: []abc.CatchBlock{{HandlerPC: 7}},
	}}
	graph := buildClosureGraph(f, c)
	if got := lexCaptureSlot(t, graph, c.Methods[1], 0, 1); got != "a3" {
		t.Fatalf("handler closure capture = %q, want a3", got)
	}
	d, stmts := lexSlotRead(f, c.Methods[1], 0, 1)
	if got, want := exprString(d.acc()), "a3"; got != want {
		t.Fatalf("handler closure read = %s, want %s", got, want)
	}
	if strings.Contains(stmts, "$lex") {
		t.Fatalf("handler closure capture stayed unresolved:\n%s", stmts)
	}
}

// TestBranchLocalEnvDoesNotShiftClosureCaptureFrames checks that a poplexenv
// on a returning branch does not pop an environment that remains active on the
// path reaching a closure definition.
func TestBranchLocalEnvDoesNotShiftClosureCaptureFrames(t *testing.T) {
	outer := lexConcat(
		lexNewEnv(1),       // @0
		lexLda(0),          // @2
		[]byte{0x4f, 0x06}, // @4 jeqz +6 -> @10
		lexLda(8),          // @6 returning branch
		[]byte{0x69},       // @8 poplexenv
		lexRet(),           // @9
		lexLda(8),          // @10 reachable path
		lexStLexVar(1, 0),  // @12 stores for the enclosing level
		lexDefineFunc(3),   // @14 target inner method 1
		lexRet(),           // @19
	)
	inner := lexConcat(lexLdLexVar(1, 0), lexRet())
	f, c := lexSlotFixtureFile(t,
		lexSlotFixtureMethod{name: "#~@0#outer", code: outer, numVRegs: 5},
		lexSlotFixtureMethod{name: "#~@0>#inner", code: inner, numVRegs: 2},
	)
	graph := buildClosureGraph(f, c)
	if got := lexCaptureSlot(t, graph, c.Methods[1], 1, 0); got != "a3" {
		t.Fatalf("closure capture = %q, want a3", got)
	}
	d, stmts := lexSlotRead(f, c.Methods[1], 1, 0)
	if got, want := exprString(d.acc()), "a3"; got != want {
		t.Fatalf("closure read = %s, want %s", got, want)
	}
	if strings.Contains(stmts, "$lex") {
		t.Fatalf("closure capture stayed unresolved:\n%s", stmts)
	}
}

// TestExtendedGuardAcrossTransportInstructions covers async state-machine
// blocks where saving registers inserts more than eight transport instructions
// between a lexical read and its hole guard.
func TestExtendedGuardAcrossTransportInstructions(t *testing.T) {
	outer := lexConcat(
		lexNewEnv(1),
		[]byte{0x04}, // createemptyobject -> unnamed concrete value
		lexStLexVar(0, 0),
		lexDefineFunc(3),
		lexRet(),
	)
	inner := lexConcat(lexLdLexVar(0, 0), lexSta(0))
	for range 9 {
		inner = append(inner, lexMov(1, 0)...)
	}
	inner = lexConcat(inner, lexHoleGuard(0), lexRet())
	f, c := lexSlotFixtureFile(t,
		lexSlotFixtureMethod{name: "#~@0#outer", code: outer, numVRegs: 2},
		lexSlotFixtureMethod{name: "#~@0>#inner", code: inner, numVRegs: 2},
	)
	res, err := Method(f, c.Methods[1])
	if err != nil {
		t.Fatalf("decompile delayed guard: %v", err)
	}
	out := StmtsToString(res.Stmts)
	if !strings.Contains(out, "captured") {
		t.Fatalf("delayed guard name was not used:\n%s", out)
	}
	if strings.Contains(out, "$lex") || strings.Contains(out, "$capture_value_") {
		t.Fatalf("delayed guard capture stayed anonymous:\n%s", out)
	}
}

// TestLinearEnvDriftRetriesCapturedLevel covers the resolver retry when the
// decompiler's linear environment stack under-counts own frames after a
// branch-local poplexenv, mapping a captured read to the wrong chain level.
func TestLinearEnvDriftRetriesCapturedLevel(t *testing.T) {
	outer := lexConcat(
		lexNewEnv(1),
		lexLda(8),
		lexStLexVar(0, 0),
		lexDefineFunc(3),
		lexRet(),
	)
	inner := lexConcat(
		lexNewEnv(1),       // @0 own frame
		lexLda(0),          // @2
		[]byte{0x4f, 0x06}, // @4 jeqz +6 -> @10
		lexLda(1),          // @6 returning branch
		[]byte{0x69},       // @8 poplexenv
		lexRet(),           // @9
		lexLdLexVar(1, 0),  // @10 reads captured level 0 through own depth 1
		lexRet(),           // @12
	)
	f, c := lexSlotFixtureFile(t,
		lexSlotFixtureMethod{name: "#~@0#outer", code: outer, numVRegs: 5},
		lexSlotFixtureMethod{name: "#~@0>@2*#inner", code: inner, numVRegs: 2},
	)
	res, err := Method(f, c.Methods[1])
	if err != nil {
		t.Fatalf("decompile drifted capture: %v", err)
	}
	out := StmtsToString(res.Stmts)
	if !strings.Contains(out, "a3") {
		t.Fatalf("drifted capture did not resolve to a3:\n%s", out)
	}
	if strings.Contains(out, "$lex") {
		t.Fatalf("drifted capture stayed unresolved:\n%s", out)
	}
}

// TestOwnEnvSlotResolvedAfterLinearDrift covers a read from the target
// method's own lexical environment after the decompiler lost that frame. The
// slot provenance comes from the target bytecode simulation.
func TestOwnEnvSlotResolvedAfterLinearDrift(t *testing.T) {
	target := lexConcat(
		lexNewEnv(2),       // @0 frame A
		lexLda(0),          // @2
		lexStLexVar(0, 0),  // @4 A[0] = v0 (generic register origin)
		lexNewEnv(1),       // @6 frame B
		lexLda(0),          // @8
		[]byte{0x4f, 0x07}, // @10 jeqz +7 -> @17
		lexLda(1),          // @12 returning branch
		[]byte{0x69},       // @14 poplexenv
		[]byte{0x69},       // @15 poplexenv
		lexRet(),           // @16
		lexLdLexVar(1, 0),  // @17 own frame A slot 0
		lexRet(),           // @19
	)
	f, c := lexSlotFixtureFile(t,
		lexSlotFixtureMethod{name: "#~@0>#target", code: target, numVRegs: 2},
	)
	res, err := Method(f, c.Methods[0])
	if err != nil {
		t.Fatalf("decompile own env slot: %v", err)
	}
	out := StmtsToString(res.Stmts)
	const alias = "$capture_v0_e0s0"
	if !strings.Contains(out, alias) {
		t.Fatalf("own env slot did not use its explicit alias %s:\n%s", alias, out)
	}
	if strings.Contains(out, "$lex") {
		t.Fatalf("own env slot stayed unresolved:\n%s", out)
	}
}

// TestOwnEnvUnnamedSlotUsesExplicitAlias checks that an assigned own-env slot
// with no source name gets an explicit slot-identified alias.
func TestOwnEnvUnnamedSlotUsesExplicitAlias(t *testing.T) {
	target := lexConcat(
		lexNewEnv(2),       // @0 frame A
		[]byte{0x04},       // @2 createemptyobject -> unnamed
		lexStLexVar(0, 1),  // @3 A[1] = unnamed object
		lexNewEnv(1),       // @5 frame B
		lexLda(0),          // @7
		[]byte{0x4f, 0x07}, // @9 jeqz +7 -> @16
		lexLda(1),          // @11 returning branch
		[]byte{0x69},       // @13 poplexenv
		[]byte{0x69},       // @14 poplexenv
		lexRet(),           // @15
		lexLdLexVar(1, 1),  // @16 own frame A slot 1
		lexRet(),           // @18
	)
	f, c := lexSlotFixtureFile(t,
		lexSlotFixtureMethod{name: "#~@0>#target", code: target, numVRegs: 2},
	)
	res, err := Method(f, c.Methods[0])
	if err != nil {
		t.Fatalf("decompile unnamed own env slot: %v", err)
	}
	out := StmtsToString(res.Stmts)
	const alias = "$capture_value_e0s1"
	if !strings.Contains(out, alias) {
		t.Fatalf("unnamed own env slot did not use %s:\n%s", alias, out)
	}
	if strings.Contains(out, "$lex") {
		t.Fatalf("unnamed own env slot stayed unresolved:\n%s", out)
	}
}
