package decomp

import (
	"bytes"
	"encoding/binary"
	"reflect"
	"strings"
	"sync"
	"testing"

	"github.com/elnx/abdec/internal/abc"
)

func setModuleRecordIdentity(c *abc.Class, f *abc.File, id uint32, name, desc string) {
	c.ID = id
	c.Name = name
	c.Descriptor = desc
	f.ClassByID = map[uint32]*abc.Class{id: c}
	f.Classes = []*abc.Class{c}
}
func modStObjByValue(objReg, keyReg int, imm byte) []byte {
	return []byte{0x38, imm, byte(objReg), byte(keyReg)}
}

func modRetUndefined() []byte { return []byte{0x65} }

// enumInitCode builds the compiler's "#%#Name" enum initializer shape:
// numeric members write obj[NAME] = value followed by obj[value] = "NAME",
// while string members write only obj[NAME] = "value".
func testEnumInitCode(b *modVarFixture, objReg int, members []struct {
	name string
	val  int32
	str  string
}) []byte {
	var code []byte
	rName, rVal := 0, 1
	for i, mem := range members {
		nameID := b.stringID(mem.name)
		code = append(code, modLdaStr(nameID)...)
		code = append(code, modSta(rName)...)
		if mem.str != "" {
			strID := b.stringID(mem.str)
			code = append(code, modLdaStr(strID)...)
			code = append(code, modStObjByValue(objReg, rName, byte(i*2))...)
			continue
		}
		code = append(code, modLdai(mem.val)...)
		code = append(code, modSta(rVal)...)
		code = append(code, modLda(rVal)...)
		code = append(code, modStObjByValue(objReg, rName, byte(i*2))...)
		code = append(code, modLdaStr(nameID)...)
		code = append(code, modStObjByValue(objReg, rVal, byte(i*2+1))...)
	}
	code = append(code, modRetUndefined()...)
	return code
}

func attachModuleExports(t *testing.T, b *modVarFixture, names ...string) {
	t.Helper()
	// Extend the fixture so module-record bytes do not collide with strings.
	b.f.Data = append(b.f.Data, make([]byte, 0x400)...)
	b.f.Header.FileSize = uint32(len(b.f.Data))
	offs := make([]uint32, len(names))
	for i, name := range names {
		offs[i] = b.writeString(name)
	}
	var buf bytes.Buffer
	u32 := func(v uint32) {
		var tmp [4]byte
		binary.LittleEndian.PutUint32(tmp[:], v)
		buf.Write(tmp[:])
	}
	u32(0)                     // literal array count prefix
	u32(0)                     // requests
	u32(0)                     // regular imports
	u32(0)                     // namespace imports
	u32(uint32(len(names)))    // local exports
	for _, off := range offs { // local exports: local name + export name
		u32(off)
		u32(off)
	}
	u32(0) // indirect exports
	u32(0) // star exports
	recOff := b.alloc(buf.Bytes())
	b.c.Fields = append(b.c.Fields, &abc.Field{
		Name:  "moduleRecordIdx",
		Value: &abc.FieldValue{Kind: "u32", Uint: uint64(recOff)},
	})
}

func TestModuleEnumRenderingWithFunctionsClassAndExports(t *testing.T) {
	b, f, c := newModVarFixture(t,
		lexSlotFixtureMethod{name: "#%#ProbeState", numVRegs: 2, numArgs: 4},
		lexSlotFixtureMethod{name: "#*#publish", numVRegs: 2},
		lexSlotFixtureMethod{name: "#~@0=#ProbeStore", numVRegs: 0, numArgs: 3},
		lexSlotFixtureMethod{name: "#~@0>#static_initializer", numVRegs: 0, numArgs: 3},
		lexSlotFixtureMethod{name: "func_main_0", numVRegs: 2, numArgs: 3},
	)
	setModuleRecordIdentity(c, f, 0x100, "probe", "L&entry/src/main/ets/util/probe&;")
	code := testEnumInitCode(b, 5, []struct {
		name string
		val  int32
		str  string
	}{
		{name: "IDLE", val: 3},
		{name: "RUNNING", val: 7},
		{name: "ERROR", str: "err"},
	})
	c.Methods[0].Code.Bytes = code
	c.Methods[0].Code.CodeSize = uint32(len(code))

	cache := newMethodCache()
	for _, m := range c.Methods {
		cache.m[m] = &methodEntry{res: &Result{}}
	}
	cache.m[c.Methods[3]] = &methodEntry{res: &Result{Stmts: []Stmt{
		&Assign{Target: &Prop{Obj: varExpr("a2"), Name: "state"}, Value: &Prop{Obj: varExpr("ProbeState"), Name: "IDLE"}},
		&Assign{Target: &Prop{Obj: varExpr("a2"), Name: "running"}, Value: boolExpr(false)},
		&Return{Value: varExpr("undefined")},
	}}}
	cache.m[c.Methods[1]] = &methodEntry{res: &Result{Stmts: []Stmt{
		&ExprStmt{Value: &Call{Callee: varExpr("hilog")}},
		&Return{Value: varExpr("undefined")},
	}}}

	layout := buildModuleLayout(c, nil)
	if layout.failSafe {
		t.Fatal("enum module unexpectedly fell back")
	}
	if len(layout.enums) != 1 || layout.enums[0].method != c.Methods[0] {
		t.Fatalf("enums = %+v", layout.enums)
	}
	exported := map[string]bool{"ProbeState": true, "publish": true, "ProbeStore": true}
	inline := map[string]bool{}
	var out strings.Builder
	renderModuleLayout(&out, f, c, layout, map[string]int{}, cache, &groupBuild{}, exported, inline)
	text := out.String()
	for _, want := range []string{
		"export function publish(...args: any[]): void {\n",
		"export enum ProbeState {\n  IDLE = 3,\n  RUNNING = 7,\n  ERROR = \"err\",\n}\n",
		"export class ProbeStore {\n",
		"  static state: ProbeState = ProbeState.IDLE;\n",
		"  static running: boolean = false;\n",
	} {
		if !strings.Contains(text, want) {
			t.Fatalf("missing %q in:\n%s", want, text)
		}
	}
	if strings.Contains(text, "class probe") || strings.Contains(text, "  publish(") {
		t.Fatalf("module layout flattened into a record class:\n%s", text)
	}
	fnAt := strings.Index(text, "function publish(")
	enumAt := strings.Index(text, "enum ProbeState {")
	classAt := strings.Index(text, "class ProbeStore {")
	if !(fnAt >= 0 && enumAt > fnAt && classAt > enumAt) {
		t.Fatalf("unexpected declaration order fn=%d enum=%d class=%d:\n%s", fnAt, enumAt, classAt, text)
	}
	for _, name := range []string{"ProbeState", "publish", "ProbeStore"} {
		if !inline[name] {
			t.Fatalf("%s was not marked for inline export: %v", name, inline)
		}
	}
	stripped := stripInlineModuleExports([]abc.ModuleExport{
		{Kind: "local", LocalName: "ProbeState", ExportName: "ProbeState"},
		{Kind: "local", LocalName: "ProbeStore", ExportName: "ProbeStore"},
		{Kind: "local", LocalName: "publish", ExportName: "publish"},
	}, inline)
	if len(stripped) != 0 {
		t.Fatalf("inline exported declarations kept duplicate export lines: %+v", stripped)
	}
	fresh := &abc.Method{ID: c.Methods[0].ID, ClassID: c.ID, Name: "#%#ProbeState"}
	if got := methodRefName(f, fresh); got != "ProbeState" {
		t.Fatalf("enum reference = %q, want ProbeState", got)
	}
}

func TestModuleEnumMembersCacheSharedAcrossViews(t *testing.T) {
	b, f, c := newModVarFixture(t,
		lexSlotFixtureMethod{name: "#%#ProbeState", numVRegs: 2, numArgs: 4},
		lexSlotFixtureMethod{name: "#~@0=#ProbeStore", numVRegs: 0, numArgs: 3},
		lexSlotFixtureMethod{name: "#~@0>#run", numVRegs: 0, numArgs: 3},
	)
	setModuleRecordIdentity(c, f, 0x1a0, "probe", "L&entry/src/main/ets/util/probe&;")
	code := testEnumInitCode(b, 5, []struct {
		name string
		val  int32
		str  string
	}{
		{name: "IDLE", val: 3},
		{name: "ERROR", str: "err"},
	})
	c.Methods[0].Code.Bytes = code
	c.Methods[0].Code.CodeSize = uint32(len(code))
	cache := newMethodCache()
	for _, m := range c.Methods {
		cache.m[m] = &methodEntry{res: &Result{}}
	}
	if cache.enumDecls != nil || cache.enumMembers != nil {
		t.Fatal("enum caches should be lazily allocated")
	}
	// Class-group rendering uses a shallow record copy with the same ID and a
	// method subset; enum recovery must hit the canonical record's cache.
	view := *c
	view.Name = "ProbeStore"
	view.Methods = []*abc.Method{c.Methods[1], c.Methods[2]}
	want := map[string]map[string]bool{
		"ProbeState": {"IDLE": true, "ERROR": true},
	}
	gotView := moduleEnumMembersForClass(f, cache, &view)
	if !reflect.DeepEqual(gotView, want) {
		t.Fatalf("enum members for view = %v, want %v", gotView, want)
	}
	if len(cache.enumMembers) != 1 || len(cache.enumDecls) != 1 {
		t.Fatalf("cache entries after view = members:%d decls:%d, want 1/1", len(cache.enumMembers), len(cache.enumDecls))
	}
	gotRecord := moduleEnumMembersForClass(f, cache, c)
	if !reflect.DeepEqual(gotRecord, want) {
		t.Fatalf("enum members for record = %v, want %v", gotRecord, want)
	}
	if len(cache.enumMembers) != 1 {
		t.Fatalf("canonical record created a second member cache entry: %d", len(cache.enumMembers))
	}
	gotMethod := moduleEnumMembersForMethod(f, cache, c.Methods[1])
	if !reflect.DeepEqual(gotMethod, want) {
		t.Fatalf("enum members for method = %v, want %v", gotMethod, want)
	}
	// Enum recovery reads bytecode only, so mutating the cached AST entry must
	// not invalidate or change the result.
	cache.m[c.Methods[0]].res.Stmts = []Stmt{&Return{}}
	if got := moduleEnumMembersForClass(f, cache, &view); !reflect.DeepEqual(got, want) {
		t.Fatalf("enum members changed after AST mutation = %v, want %v", got, want)
	}
	// Concurrent lookups for views of the same record share the cached map.
	var wg sync.WaitGroup
	results := make([]map[string]map[string]bool, 8)
	for i := range results {
		wg.Add(1)
		go func(i int) {
			defer wg.Done()
			results[i] = moduleEnumMembersForClass(f, cache, &view)
		}(i)
	}
	wg.Wait()
	for i, got := range results {
		if !reflect.DeepEqual(got, want) {
			t.Fatalf("concurrent enum members[%d] = %v, want %v", i, got, want)
		}
	}
	// A fresh method cache must recompute independently.
	fresh := newMethodCache()
	if got := moduleEnumMembersForClass(f, fresh, &view); !reflect.DeepEqual(got, want) {
		t.Fatalf("fresh cache enum members = %v, want %v", got, want)
	}
	if len(fresh.enumDecls) != 1 || len(fresh.enumMembers) != 1 {
		t.Fatalf("fresh cache entries = decls:%d members:%d, want 1/1", len(fresh.enumDecls), len(fresh.enumMembers))
	}
}

func TestExtractModuleEnumCacheCachesNegativeResult(t *testing.T) {
	_, f, c := newModVarFixture(t,
		lexSlotFixtureMethod{name: "#%#Weird", numVRegs: 2},
	)
	setModuleRecordIdentity(c, f, 0x1b0, "probe", "L&entry/src/main/ets/util/probe&;")
	code := modConcat(modLdai(1), modRet())
	c.Methods[0].Code.Bytes = code
	c.Methods[0].Code.CodeSize = uint32(len(code))
	cache := newMethodCache()
	for i := range 2 {
		if _, ok := extractModuleEnumCached(f, cache, c.Methods[0]); ok {
			t.Fatalf("call %d: ambiguous enum unexpectedly recovered", i)
		}
		if len(cache.enumDecls) != 1 {
			t.Fatalf("call %d: cached decls = %d, want 1", i, len(cache.enumDecls))
		}
	}
}

func TestModuleLayoutAmbiguousPercentMethodFallsBackAsFunction(t *testing.T) {
	_, f, c := newModVarFixture(t,
		lexSlotFixtureMethod{name: "#%#Weird", numVRegs: 2},
		lexSlotFixtureMethod{name: "#*#keep", numVRegs: 2},
	)
	setModuleRecordIdentity(c, f, 0x110, "mod", "L&entry/src/main/ets/util/mod&;")
	// A "#%#Name" method that does not match the enum initializer shape must
	// stay a top-level function with its user statements intact.
	code := modConcat(modLdai(1), modRet())
	c.Methods[0].Code.Bytes = code
	c.Methods[0].Code.CodeSize = uint32(len(code))
	cache := newMethodCache()
	for _, m := range c.Methods {
		cache.m[m] = &methodEntry{res: &Result{Stmts: []Stmt{&Return{Value: varExpr("undefined")}}}}
	}
	cache.m[c.Methods[0]] = &methodEntry{res: &Result{Stmts: []Stmt{
		&ExprStmt{Value: &Call{Callee: varExpr("userWork")}},
		&Return{Value: varExpr("undefined")},
	}}}
	layout := buildModuleLayout(c, nil)
	if layout.failSafe {
		t.Fatalf("ambiguous #%% method failed the whole layout: %+v", layout)
	}
	var out strings.Builder
	renderModuleLayout(&out, f, c, layout, map[string]int{}, cache, &groupBuild{}, nil, nil)
	text := out.String()
	if strings.Contains(text, "enum Weird") {
		t.Fatalf("ambiguous method was rendered as enum:\n%s", text)
	}
	for _, want := range []string{
		"function Weird(...args: any[]): void {\n",
		"userWork();",
		"function keep(...args: any[]): void {\n",
	} {
		if !strings.Contains(text, want) {
			t.Fatalf("missing %q in fallback output:\n%s", want, text)
		}
	}
}

func TestModuleLayoutNestedLambdaClassGroup(t *testing.T) {
	c := &abc.Class{
		ID: 0x300, Name: "probeUtil",
		Descriptor: "L&entry/src/main/ets/util/probeUtil&;",
		Methods: []*abc.Method{
			{ID: 0x301, ClassID: 0x300, Name: "#*#loadSA"},
			{ID: 0x302, ClassID: 0x300, Name: "#*@1*#"},
			{ID: 0x303, ClassID: 0x300, Name: "#*@1~@0=#LoadSACallbackStub"},
			{ID: 0x304, ClassID: 0x300, Name: "#*@1~@0>#onRemoteMessageRequest"},
			{ID: 0x305, ClassID: 0x300, Name: "func_main_0"},
		},
	}
	out, layout, _ := renderTestModule(t, c, nil, nil)
	if layout.failSafe {
		t.Fatalf("nested class group fell back: %+v", layout)
	}
	if len(layout.groups) != 1 || layout.groups[0].name != "LoadSACallbackStub" {
		t.Fatalf("groups = %+v", layout.groups)
	}
	for _, want := range []string{
		"function loadSA(...args: any[]): any {\n",
		"export class LoadSACallbackStub {\n",
		"  onRemoteMessageRequest(...args: any[]): any {\n",
	} {
		if !strings.Contains(out, want) {
			t.Fatalf("missing %q in:\n%s", want, out)
		}
	}
	f, _ := newModuleLayoutFixture(c)
	ctor := &abc.Method{ID: 0x303, ClassID: c.ID, Name: "#*@1~@0=#LoadSACallbackStub"}
	if got := methodRefName(f, ctor); got != "LoadSACallbackStub" {
		t.Fatalf("nested constructor reference = %q", got)
	}
}

func TestModuleVarsInEnumModuleFromHoleGuards(t *testing.T) {
	b, _, c := newModVarFixture(t,
		lexSlotFixtureMethod{name: "func_main_0", numVRegs: 6, numArgs: 3},
		lexSlotFixtureMethod{name: "#*#publish", numVRegs: 6, numArgs: 7},
		lexSlotFixtureMethod{name: "#%#ProbeState", numVRegs: 2, numArgs: 4},
	)
	setModuleRecordIdentity(c, b.f, 0x120, "probe", "L&entry/src/main/ets/util/probe&;")
	tagStr := b.stringID("CamTx25Race")
	domainGuard := b.stringID("DOMAIN")
	tagGuard := b.stringID("TAG")
	mainCode := modConcat(
		lexNewEnv(2),
		lexDefineFunc(3), // defines method 1 (#*#publish) inside the module env
		modLdai(53252), modSta(4), modLda(4), modStLex(0, 0),
		modLdaStr(tagStr), modSta(4), modLda(4), modStLex(0, 1),
		modRet(),
	)
	c.Methods[0].Code.Bytes = mainCode
	c.Methods[0].Code.CodeSize = uint32(len(mainCode))
	publishCode := modConcat(
		lexLdLexVar(0, 0), modSta(0), lexHoleGuard(int(domainGuard)),
		lexLdLexVar(0, 1), modSta(1), lexHoleGuard(int(tagGuard)),
		modRet(),
	)
	c.Methods[1].Code.Bytes = publishCode
	c.Methods[1].Code.CodeSize = uint32(len(publishCode))
	enumCode := testEnumInitCode(b, 5, []struct {
		name string
		val  int32
		str  string
	}{{name: "IDLE", val: 0}})
	c.Methods[2].Code.Bytes = enumCode
	c.Methods[2].Code.CodeSize = uint32(len(enumCode))

	out := renderModuleVars(b.f, []*abc.Class{c}, nil)
	want := "const DOMAIN: number = 53252;\nconst TAG: string = \"CamTx25Race\";\n\n"
	if out != want {
		t.Fatalf("module vars in enum module:\n%q\nwant:\n%q", out, want)
	}
}

func TestModuleVarsExportedStmodulevarConst(t *testing.T) {
	b, _, c := newModVarFixture(t,
		lexSlotFixtureMethod{name: "func_main_0", numVRegs: 2, numArgs: 3},
	)
	setModuleRecordIdentity(c, b.f, 0x130, "probeUtil", "L&entry/src/main/ets/util/probeUtil&;")
	attachModuleExports(t, b, "AIP_SA_ID")
	code := modConcat(
		lexNewEnv(1),
		modLdai(1305), modStModuleVar(),
		modRet(),
	)
	c.Methods[0].Code.Bytes = code
	c.Methods[0].Code.CodeSize = uint32(len(code))
	out := renderModuleVars(b.f, []*abc.Class{c}, nil)
	if out != "const AIP_SA_ID: number = 1305;\n\n" {
		t.Fatalf("exported stmodulevar const:\n%q", out)
	}
}

func TestModuleClassFieldEnumDefaults(t *testing.T) {
	b, _, c := newModVarFixture(t,
		lexSlotFixtureMethod{name: "#%#Phase", numVRegs: 2, numArgs: 4},
		lexSlotFixtureMethod{name: "#~@0=#Probe", numVRegs: 0, numArgs: 3},
	)
	setModuleRecordIdentity(c, b.f, 0x140, "probe", "L&entry/src/main/ets/util/probe&;")
	enumCode := testEnumInitCode(b, 5, []struct {
		name string
		val  int32
		str  string
	}{{name: "IDLE", val: 0}})
	c.Methods[0].Code.Bytes = enumCode
	c.Methods[0].Code.CodeSize = uint32(len(enumCode))
	c.Methods[1].Code = &abc.Code{NumArgs: 3}
	cache := newMethodCache()
	for _, m := range c.Methods {
		cache.m[m] = &methodEntry{res: &Result{}}
	}
	cache.m[c.Methods[1]] = &methodEntry{res: &Result{Stmts: []Stmt{
		&Assign{Target: &Prop{Obj: varExpr("this"), Name: "phase"}, Value: &Prop{Obj: varExpr("Phase"), Name: "IDLE"}},
		&Return{Value: varExpr("this")},
	}}}
	layout := buildModuleLayout(c, nil)
	if layout.failSafe {
		t.Fatal("enum class module fell back")
	}
	var out strings.Builder
	renderModuleLayout(&out, b.f, c, layout, map[string]int{}, cache, &groupBuild{}, nil, nil)
	text := out.String()
	if !strings.Contains(text, "  phase: Phase = Phase.IDLE;\n") {
		t.Fatalf("instance enum field default missing:\n%s", text)
	}
	if strings.Contains(text, "constructor(") {
		t.Fatalf("hoisted constructor was still emitted:\n%s", text)
	}
}

func TestModuleMainEnumWiringSuppressed(t *testing.T) {
	b, f, c := newModVarFixture(t,
		lexSlotFixtureMethod{name: "#%#ProbeState", numVRegs: 2, numArgs: 4},
		lexSlotFixtureMethod{name: "func_main_0", numVRegs: 2, numArgs: 3},
	)
	setModuleRecordIdentity(c, f, 0x150, "probe", "L&entry/src/main/ets/util/probe&;")
	attachModuleExports(t, b, "ProbeState")
	enumCode := testEnumInitCode(b, 5, []struct {
		name string
		val  int32
		str  string
	}{{name: "IDLE", val: 0}})
	c.Methods[0].Code.Bytes = enumCode
	c.Methods[0].Code.CodeSize = uint32(len(enumCode))
	cache := newMethodCache()
	for _, m := range c.Methods {
		cache.m[m] = &methodEntry{res: &Result{}}
	}
	enumMainStmts := []Stmt{
		&Assign{Target: &Prop{Obj: varExpr("exports"), Name: "ProbeState"}, Value: undefinedExpr()},
		&Let{Name: "$acc0", Value: &Un{Op: "!!", X: varExpr("ProbeState")}},
		&If{
			Cond: varExpr("ProbeState"),
			Then: []Stmt{&Assign{Target: varExpr("v1"), Value: varExpr("ProbeState")}},
			Else: []Stmt{
				&Let{Name: "$t0", Value: &ObjectLit{}},
				&Assign{Target: &Prop{Obj: varExpr("exports"), Name: "ProbeState"}, Value: varExpr("$t0")},
				&Assign{Target: varExpr("v1"), Value: varExpr("$t0")},
			},
		},
		&ExprStmt{Value: &Call{Callee: varExpr("ProbeState"), Args: []Expr{varExpr("v1")}}},
		&Return{Value: nil},
	}
	cache.m[c.Methods[1]] = &methodEntry{res: &Result{Stmts: enumMainStmts}}
	if !suppressModuleMainExtra(f, c, cache) {
		t.Fatal("pure enum wiring moduleMain was not suppressed")
	}
	// User work after the enum setup keeps moduleMain so no statement is lost.
	cache.m[c.Methods[1]] = &methodEntry{res: &Result{Stmts: append(append([]Stmt(nil), enumMainStmts[:len(enumMainStmts)-1]...),
		&ExprStmt{Value: &Call{Callee: varExpr("userWork")}},
		&Return{Value: nil},
	)}}
	if suppressModuleMainExtra(f, c, cache) {
		t.Fatal("moduleMain with user work was suppressed")
	}
}

func TestModuleMainExportedConstWiringSuppressed(t *testing.T) {
	b, f, c := newModVarFixture(t,
		lexSlotFixtureMethod{name: "func_main_0", numVRegs: 2, numArgs: 3},
	)
	setModuleRecordIdentity(c, f, 0x160, "probeUtil", "L&entry/src/main/ets/util/probeUtil&;")
	attachModuleExports(t, b, "AIP_SA_ID")
	code := modConcat(lexNewEnv(1), modLdai(1305), modStModuleVar(), modRet())
	c.Methods[0].Code.Bytes = code
	c.Methods[0].Code.CodeSize = uint32(len(code))
	cache := newMethodCache()
	cache.m[c.Methods[0]] = &methodEntry{res: &Result{Stmts: []Stmt{
		&Assign{Target: &Prop{Obj: varExpr("exports"), Name: "AIP_SA_ID"}, Value: intExpr(1305)},
		&Return{Value: nil},
	}}}
	if !suppressModuleMainExtra(f, c, cache) {
		t.Fatal("exported const moduleMain was not suppressed after recovery")
	}
	// A mismatched value means the constant was not recovered as rendered;
	// the export assignment must stay.
	cache.m[c.Methods[0]] = &methodEntry{res: &Result{Stmts: []Stmt{
		&Assign{Target: &Prop{Obj: varExpr("exports"), Name: "AIP_SA_ID"}, Value: intExpr(999)},
		&Return{Value: nil},
	}}}
	if suppressModuleMainExtra(f, c, cache) {
		t.Fatal("mismatched exported const assignment was suppressed")
	}
}

func TestModuleLayoutAnonymousFieldLambdaAlongsideConstructor(t *testing.T) {
	c := &abc.Class{
		ID: 0x310, Name: "Widget",
		Descriptor: "L&entry/src/main/ets/util/widget&;",
		Methods: []*abc.Method{
			{ID: 0x311, ClassID: 0x310, Name: "#~@0=@0*#"},
			{ID: 0x312, ClassID: 0x310, Name: "#~@0=#Widget"},
			{ID: 0x313, ClassID: 0x310, Name: "#~@0>#run"},
			{ID: 0x314, ClassID: 0x310, Name: "func_main_0"},
		},
	}
	out, layout, _ := renderTestModule(t, c, nil, nil)
	if layout.failSafe {
		t.Fatalf("anonymous field lambda beside named constructor fell back: %+v", layout)
	}
	if len(layout.groups) != 1 || layout.groups[0].name != "Widget" {
		t.Fatalf("groups = %+v", layout.groups)
	}
	for _, want := range []string{
		"export class Widget {\n",
		"  $lambda(...args: any[]): any {\n",
		"  run(...args: any[]): any {\n",
	} {
		if !strings.Contains(out, want) {
			t.Fatalf("missing %q in:\n%s", want, out)
		}
	}
}
