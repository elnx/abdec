package decomp

import (
	"bytes"
	"encoding/binary"
	"strings"
	"testing"

	"github.com/elnx/abdec/internal/abc"
)

// modVarFixture builds on lexSlotFixtureFile and adds a small allocator for
// string and literal-array entities referenced from synthetic bytecode.
type modVarFixture struct {
	t        *testing.T
	f        *abc.File
	c        *abc.Class
	tableIdx int
	dataPos  int
	indexOff int
}

func newModVarFixture(t *testing.T, methods ...lexSlotFixtureMethod) (*modVarFixture, *abc.File, *abc.Class) {
	t.Helper()
	f, c := lexSlotFixtureFile(t, methods...)
	b := &modVarFixture{t: t, f: f, c: c, tableIdx: 8, dataPos: 0x140, indexOff: 0x20}
	return b, f, c
}

func (b *modVarFixture) alloc(data []byte) uint32 {
	b.t.Helper()
	off := b.dataPos
	if off+len(data) > len(b.f.Data) {
		b.t.Fatalf("fixture data overflow at 0x%x (need %d, have %d)", off, len(data), len(b.f.Data))
	}
	copy(b.f.Data[off:], data)
	b.dataPos = off + len(data)
	return uint32(off)
}

func (b *modVarFixture) indexEntry(off uint32) uint16 {
	b.t.Helper()
	if b.tableIdx >= 16 {
		b.t.Fatalf("fixture index table full")
	}
	idx := b.tableIdx
	b.tableIdx++
	binary.LittleEndian.PutUint32(b.f.Data[b.indexOff+idx*4:], off)
	return uint16(idx)
}

func (b *modVarFixture) writeString(s string) uint32 {
	b.t.Helper()
	data := make([]byte, 1+len(s))
	data[0] = byte(len(s)<<1 | 1) // uleb UTF-16 length with ASCII flag
	copy(data[1:], s)
	return b.alloc(data)
}

func (b *modVarFixture) stringID(s string) uint16 {
	b.t.Helper()
	return b.indexEntry(b.writeString(s))
}

type modLit struct {
	tag abc.LiteralTag
	u   uint32
	s   string
	sub []modLit
}

func litInt(v int32) modLit  { return modLit{tag: abc.LitInt, u: uint32(v)} }
func litStr(s string) modLit { return modLit{tag: abc.LitString, s: s} }
func litBool(v bool) modLit {
	var u uint32
	if v {
		u = 1
	}
	return modLit{tag: abc.LitBool, u: u}
}
func litNull() modLit            { return modLit{tag: abc.LitNull} }
func litMethod(id uint32) modLit { return modLit{tag: abc.LitMethod, u: id} }

func (b *modVarFixture) writeLiteral(vals []modLit) uint32 {
	b.t.Helper()
	var body bytes.Buffer
	for _, v := range vals {
		body.WriteByte(byte(v.tag))
		switch v.tag {
		case abc.LitInt, abc.LitFloat, abc.LitMethod, abc.LitGenerator,
			abc.LitAsyncGen, abc.LitGetter, abc.LitSetter:
			var tmp [4]byte
			binary.LittleEndian.PutUint32(tmp[:], v.u)
			body.Write(tmp[:])
		case abc.LitLiteralArray:
			var tmp [4]byte
			binary.LittleEndian.PutUint32(tmp[:], b.writeLiteral(v.sub))
			body.Write(tmp[:])
		case abc.LitString:
			var tmp [4]byte
			binary.LittleEndian.PutUint32(tmp[:], b.writeString(v.s))
			body.Write(tmp[:])
		case abc.LitBool, abc.LitNull:
			body.WriteByte(byte(v.u))
		default:
			b.t.Fatalf("unsupported fixture literal tag 0x%x", v.tag)
		}
	}
	prefix := make([]byte, 4)
	binary.LittleEndian.PutUint32(prefix, uint32(len(vals)*2))
	return b.alloc(append(prefix, body.Bytes()...))
}

func (b *modVarFixture) literalID(vals []modLit) uint16 {
	b.t.Helper()
	return b.indexEntry(b.writeLiteral(vals))
}

func scopeNamesLit(names map[int]string) []modLit {
	maxSlot := -1
	for slot := range names {
		if slot > maxSlot {
			maxSlot = slot
		}
	}
	vals := []modLit{litInt(int32(len(names)))}
	for slot := 0; slot <= maxSlot; slot++ {
		name, ok := names[slot]
		if !ok {
			continue
		}
		vals = append(vals, litStr(name), litInt(int32(slot)))
	}
	return vals
}

func modNewLexWithName(size int, lit uint16) []byte {
	return []byte{0xb6, byte(size), byte(lit), byte(lit >> 8)}
}

func modLdai(v int32) []byte {
	return []byte{0x62, byte(v), byte(v >> 8), byte(v >> 16), byte(v >> 24)}
}

func modLdaStr(id uint16) []byte {
	return []byte{0x3e, byte(id), byte(id >> 8)}
}

func modLda(reg int) []byte           { return []byte{0x60, byte(reg)} }
func modSta(reg int) []byte           { return []byte{0x61, byte(reg)} }
func modRet() []byte                  { return []byte{0x64} }
func modLdTrue() []byte               { return []byte{0x02} }
func modCallArg0() []byte             { return []byte{0x29, 0x00} }
func modStLex(level, slot int) []byte { return []byte{0x3d, byte(level | slot<<4)} }

func modWideStLex(level, slot int) []byte {
	return []byte{0xfd, 0x0d, byte(level), byte(level >> 8), byte(slot), byte(slot >> 8)}
}

func modDeprecatedStLex(level, slot, reg int) []byte {
	return []byte{0xfc, 0x20, byte(level | slot<<4), byte(reg)}
}

func modCreateObjBuffer(lit uint16) []byte {
	return []byte{0x07, 0x00, byte(lit), byte(lit >> 8)}
}

func modCreateArrBuffer(lit uint16) []byte {
	return []byte{0x06, 0x00, byte(lit), byte(lit >> 8)}
}

func modStModuleVar() []byte { return []byte{0x7c, 0x00} }

func modConcat(parts ...[]byte) []byte {
	var out []byte
	for _, p := range parts {
		out = append(out, p...)
	}
	return out
}

func modAssign(lit []byte, slot int) []byte {
	return modConcat(lit, modSta(4), modLda(4), modStLex(0, slot))
}

func modLdFalse() []byte { return []byte{0x03} }

func modJmp(from, target int) []byte {
	return []byte{0x4d, byte(int8(target - from))}
}

func modJnez(from, target int) []byte {
	return []byte{0x51, byte(int8(target - from))}
}

func modTryLdGlobal(id uint16) []byte {
	return []byte{0x3f, 0x00, byte(id), byte(id >> 8)}
}

func modCallThis0(recv int) []byte {
	return []byte{0x2d, 0x00, byte(recv)}
}

func modCallThis1(recv, arg int) []byte {
	return []byte{0x2e, 0x00, byte(recv), byte(arg)}
}

func modDiv2(reg int) []byte {
	return []byte{0x0d, 0x00, byte(reg)}
}

func modDefinePropByName(stringID uint16, reg int) []byte {
	return []byte{0xdc, 0x00, byte(stringID), byte(stringID >> 8), byte(reg)}
}

func TestRenderModuleVarsScalarsAndSkip(t *testing.T) {
	b, _, _ := newModVarFixture(t,
		lexSlotFixtureMethod{name: "func_main_0", numVRegs: 6},
		lexSlotFixtureMethod{name: "#*#fn", numVRegs: 2, code: modRet()},
	)
	// Method table entry 3 is method 1 (#*#fn).
	scope := b.literalID(scopeNamesLit(map[int]string{
		0: "DOMAIN", 1: "TAG", 2: "FLAG", 3: "FN", 4: "CLS", 5: "UNUSED", 6: "OPAQUE",
	}))
	tagStr := b.stringID("AbnEffTx4Poc")
	// A dummy class method-list literal array.
	classLit := b.literalID(nil)
	code := modConcat(
		modNewLexWithName(7, scope),
		modAssign(modLdai(6417), 0),
		modAssign(modLdaStr(tagStr), 1),
		modAssign(modLdTrue(), 2),
		// Function slot from definefunc: not a constant value.
		[]byte{0x33, 0x00, 0x03, 0x00, 0x00}, modSta(4), modLda(4), modStLex(0, 3),
		// Class slot from defineclasswithbuffer: not a constant value.
		[]byte{0x35, 0x00, 0x03, 0x00, byte(classLit), byte(classLit >> 8), 0x00, 0x00, 0x00},
		modSta(4), modLda(4), modStLex(0, 4),
		// Opaque call result.
		modAssign(modConcat(modLdai(1), modCallArg0()), 6),
		modStModuleVar(),
		modRet(),
	)
	b.c.Methods[0].Code.Bytes = code
	b.c.Methods[0].Code.CodeSize = uint32(len(code))

	out := renderModuleVars(b.f, []*abc.Class{b.c}, nil)
	want := "const DOMAIN: number = 6417;\n" +
		"const TAG: string = \"AbnEffTx4Poc\";\n" +
		"const FLAG: boolean = true;\n\n"
	if out != want {
		t.Fatalf("output:\n%s\nwant:\n%s", out, want)
	}
	for _, bad := range []string{"FN", "CLS", "UNUSED", "OPAQUE", "exports"} {
		if strings.Contains(out, bad) {
			t.Fatalf("unexpected %q in output:\n%s", bad, out)
		}
	}
}

func TestRenderModuleVarsMutableLet(t *testing.T) {
	b, _, _ := newModVarFixture(t,
		lexSlotFixtureMethod{name: "func_main_0", numVRegs: 6},
		lexSlotFixtureMethod{
			name: "bump", numVRegs: 2,
			code: modConcat(modAssign(modLdai(1), 0), modRet()),
		},
	)
	scope := b.literalID(scopeNamesLit(map[int]string{0: "COUNTER", 1: "LIMIT", 2: "FIXED"}))
	fixed := b.stringID("fixed")
	code := modConcat(
		modNewLexWithName(3, scope),
		modAssign(modLdai(0), 0),
		modAssign(modLdai(10), 1),
		modAssign(modLdaStr(fixed), 2),
		// Define bump so its capture chain includes the module environment.
		[]byte{0x33, 0x00, 0x03, 0x00, 0x00},
		modRet(),
	)
	b.c.Methods[0].Code.Bytes = code
	b.c.Methods[0].Code.CodeSize = uint32(len(code))

	out := renderModuleVars(b.f, []*abc.Class{b.c}, nil)
	for _, want := range []string{
		"let COUNTER: number = 0;",
		"const LIMIT: number = 10;",
		"const FIXED: string = \"fixed\";",
	} {
		if !strings.Contains(out, want) {
			t.Fatalf("missing %q in output:\n%s", want, out)
		}
	}
	if strings.Contains(out, "const COUNTER") {
		t.Fatalf("mutable binding emitted as const:\n%s", out)
	}
}

func TestRenderModuleVarsWideAndDeprecatedStlexvar(t *testing.T) {
	b, _, _ := newModVarFixture(t,
		lexSlotFixtureMethod{name: "func_main_0", numVRegs: 6},
	)
	scope := b.literalID(scopeNamesLit(map[int]string{0: "WIDE", 1: "DEPR", 20: "BIG"}))
	deprStr := b.stringID("deprecated-value")
	code := modConcat(
		modNewLexWithName(21, scope),
		// wide.stlexvar 0, 0
		modLdai(5), modSta(4), modLda(4),
		modWideStLex(0, 0),
		// deprecated.stlexvar level 0 slot 1 from register v5
		modLdaStr(deprStr), modSta(5),
		modDeprecatedStLex(0, 1, 5),
		// wide.stlexvar 0, 20
		modLdai(77), modSta(4), modLda(4),
		modWideStLex(0, 20),
		modRet(),
	)
	b.c.Methods[0].Code.Bytes = code
	b.c.Methods[0].Code.CodeSize = uint32(len(code))

	out := renderModuleVars(b.f, []*abc.Class{b.c}, nil)
	for _, want := range []string{
		"const WIDE: number = 5;",
		"const DEPR: string = \"deprecated-value\";",
		"const BIG: number = 77;",
	} {
		if !strings.Contains(out, want) {
			t.Fatalf("missing %q in output:\n%s", want, out)
		}
	}
}

func TestRenderModuleVarsLiteralObjectAndArray(t *testing.T) {
	b, _, _ := newModVarFixture(t,
		lexSlotFixtureMethod{name: "func_main_0", numVRegs: 6},
	)
	scope := b.literalID(scopeNamesLit(map[int]string{
		0: "CFG", 1: "ARR", 2: "BADOBJ", 3: "BADARR",
	}))
	cfgLit := b.literalID([]modLit{
		litStr("a"), litInt(1),
		litStr("b"), litStr("x"),
	})
	arrLit := b.literalID([]modLit{litInt(1), litStr("two"), litBool(true), litNull()})
	badObjLit := b.literalID([]modLit{litStr("cb"), litMethod(2), litInt(0)})
	badArrLit := b.literalID([]modLit{litInt(1), litMethod(2)})
	code := modConcat(
		modNewLexWithName(4, scope),
		modAssign(modCreateObjBuffer(cfgLit), 0),
		modAssign(modCreateArrBuffer(arrLit), 1),
		modAssign(modCreateObjBuffer(badObjLit), 2),
		modAssign(modCreateArrBuffer(badArrLit), 3),
		modRet(),
	)
	b.c.Methods[0].Code.Bytes = code
	b.c.Methods[0].Code.CodeSize = uint32(len(code))

	out := renderModuleVars(b.f, []*abc.Class{b.c}, nil)
	for _, want := range []string{
		`const CFG: any = { a: 1, b: "x" };`,
		`const ARR: any = [1, "two", true, null];`,
	} {
		if !strings.Contains(out, want) {
			t.Fatalf("missing %q in output:\n%s", want, out)
		}
	}
	for _, bad := range []string{"BADOBJ", "BADARR", "method@"} {
		if strings.Contains(out, bad) {
			t.Fatalf("opaque literal leaked %q:\n%s", bad, out)
		}
	}
}

func TestRenderModuleVarsDuplicateMergeAndConflict(t *testing.T) {
	b, f, c := newModVarFixture(t,
		lexSlotFixtureMethod{name: "func_main_0", numVRegs: 6},
	)
	scope := b.literalID(scopeNamesLit(map[int]string{0: "DUP", 1: "ONLY"}))
	code := modConcat(
		modNewLexWithName(2, scope),
		modAssign(modLdai(1), 0),
		modAssign(modLdai(2), 1),
		modRet(),
	)
	c.Methods[0].Code.Bytes = code
	c.Methods[0].Code.CodeSize = uint32(len(code))

	// Second record with identical declarations merges into one set.
	m2 := &abc.Method{
		ID:   50,
		Name: "func_main_0",
		Code: &abc.Code{NumVRegs: 6, CodeSize: uint32(len(code)), Bytes: append([]byte(nil), code...)},
	}
	c2 := &abc.Class{ID: 2, Name: "dup2", Methods: []*abc.Method{m2}}
	f.Classes = append(f.Classes, c2)

	out := renderModuleVars(f, []*abc.Class{c, c2}, nil)
	if got := strings.Count(out, "const DUP: number = 1;"); got != 1 {
		t.Fatalf("DUP declared %d times:\n%s", got, out)
	}
	if got := strings.Count(out, "const ONLY: number = 2;"); got != 1 {
		t.Fatalf("ONLY declared %d times:\n%s", got, out)
	}

	// A conflicting duplicate value drops the name rather than guessing.
	scope2 := b.literalID(scopeNamesLit(map[int]string{0: "DUP"}))
	code2 := modConcat(
		modNewLexWithName(1, scope2),
		modAssign(modLdai(9), 0),
		modRet(),
	)
	m3 := &abc.Method{
		ID:   51,
		Name: "func_main_0",
		Code: &abc.Code{NumVRegs: 6, CodeSize: uint32(len(code2)), Bytes: code2},
	}
	c3 := &abc.Class{ID: 3, Name: "conflict", Methods: []*abc.Method{m3}}
	f.Classes = append(f.Classes, c3)
	out = renderModuleVars(f, []*abc.Class{c, c3}, nil)
	if strings.Contains(out, "DUP") {
		t.Fatalf("conflicting duplicate was emitted:\n%s", out)
	}
	if !strings.Contains(out, "const ONLY: number = 2;") {
		t.Fatalf("unrelated binding dropped:\n%s", out)
	}
}

func TestRenderModuleVarsNoGarbageForMalformedInput(t *testing.T) {
	b, _, _ := newModVarFixture(t,
		lexSlotFixtureMethod{name: "func_main_0", numVRegs: 6},
	)
	// Reserved/invalid scope names are skipped; no env scope names yields nothing.
	scope := b.literalID([]modLit{
		litInt(3), litStr("class"), litInt(0), litStr("1bad"), litInt(1), litStr("OK"), litInt(2),
	})
	code := modConcat(
		modNewLexWithName(3, scope),
		modAssign(modLdai(1), 0),
		modAssign(modLdai(2), 1),
		modAssign(modLdai(3), 2),
		modRet(),
	)
	b.c.Methods[0].Code.Bytes = code
	b.c.Methods[0].Code.CodeSize = uint32(len(code))
	out := renderModuleVars(b.f, []*abc.Class{b.c}, nil)
	if out != "const OK: number = 3;\n\n" {
		t.Fatalf("output:\n%q", out)
	}

	// No newlexenvwithname: fail closed, even if slots are written.
	plain := &abc.Class{
		ID: 9,
		Methods: []*abc.Method{{
			ID:   60,
			Name: "func_main_0",
			Code: &abc.Code{NumVRegs: 2, CodeSize: 4, Bytes: modConcat(modAssign(modLdai(1), 0), modRet())},
		}},
	}
	if got := renderModuleVars(b.f, []*abc.Class{plain}, nil); got != "" {
		t.Fatalf("missing scope names emitted %q", got)
	}
}

func TestRenderModuleVarsPrologueBranchUnconditionalStore(t *testing.T) {
	b, _, _ := newModVarFixture(t, lexSlotFixtureMethod{name: "func_main_0", numVRegs: 4})
	scope := b.literalID(scopeNamesLit(map[int]string{0: "X"}))
	code := modConcat(
		modNewLexWithName(1, scope), // 0..3
		modLdTrue(),                 // 4
		modJnez(5, 10),              // 5..6
		modLdFalse(),                // 7
		modJmp(8, 10),               // 8..9
		modAssign(modLdai(7), 0),    // 10..20, reached by both arms
		modRet(),                    // 21
	)
	b.c.Methods[0].Code.Bytes = code
	b.c.Methods[0].Code.CodeSize = uint32(len(code))

	out := renderModuleVars(b.f, []*abc.Class{b.c}, nil)
	if out != "const X: number = 7;\n\n" {
		t.Fatalf("unconditional store after prologue branch:\n%q", out)
	}
}

func TestRenderModuleVarsConditionalStoreBlocked(t *testing.T) {
	b, _, _ := newModVarFixture(t, lexSlotFixtureMethod{name: "func_main_0", numVRegs: 4})
	scope := b.literalID(scopeNamesLit(map[int]string{0: "X"}))
	code := modConcat(
		modNewLexWithName(1, scope), // 0..3
		modLdTrue(),                 // 4
		modJnez(5, 16),              // 5..6: skip the store when true
		modLdai(5),                  // 7..11
		modStLex(0, 0),              // 12..13
		modJmp(14, 16),              // 14..15
		modRet(),                    // 16
	)
	b.c.Methods[0].Code.Bytes = code
	b.c.Methods[0].Code.CodeSize = uint32(len(code))

	out := renderModuleVars(b.f, []*abc.Class{b.c}, nil)
	if out != "" {
		t.Fatalf("conditional store was emitted:\n%q", out)
	}
}

func TestRenderModuleVarsTryProtectedStoreBlocked(t *testing.T) {
	b, _, _ := newModVarFixture(t, lexSlotFixtureMethod{name: "func_main_0", numVRegs: 4})
	scope := b.literalID(scopeNamesLit(map[int]string{0: "PROT"}))
	code := modConcat(
		modNewLexWithName(1, scope), // 0..3
		modAssign(modLdai(9), 0),    // 4..14
		modRet(),                    // 15
	)
	b.c.Methods[0].Code.Bytes = code
	b.c.Methods[0].Code.CodeSize = uint32(len(code))
	b.c.Methods[0].Code.TryBlocks = []abc.TryBlock{{StartPC: 4, Length: 11}}

	out := renderModuleVars(b.f, []*abc.Class{b.c}, nil)
	if out != "" {
		t.Fatalf("try-protected store was emitted:\n%q", out)
	}
}

func TestRenderModuleVarsGlobalChainInitializer(t *testing.T) {
	b, _, _ := newModVarFixture(t, lexSlotFixtureMethod{name: "func_main_0", numVRegs: 4})
	scope := b.literalID(scopeNamesLit(map[int]string{0: "START"}))
	dateID := b.stringID("Date")
	nowID := b.stringID("now")
	code := modConcat(
		modNewLexWithName(1, scope),
		modTryLdGlobal(dateID),
		modSta(1),
		modLda(1),
		lexLdObjByName(int(nowID)),
		modSta(0),
		modLda(0),
		modCallThis0(1),
		modSta(0),
		modLda(0),
		modStLex(0, 0),
		modRet(),
	)
	b.c.Methods[0].Code.Bytes = code
	b.c.Methods[0].Code.CodeSize = uint32(len(code))

	out := renderModuleVars(b.f, []*abc.Class{b.c}, nil)
	if out != "const START: number = Date.now();\n\n" {
		t.Fatalf("global-chain initializer:\n%q", out)
	}
}

func TestRenderModuleVarsGlobalArithmeticCall(t *testing.T) {
	b, _, _ := newModVarFixture(t, lexSlotFixtureMethod{name: "func_main_0", numVRegs: 5})
	scope := b.literalID(scopeNamesLit(map[int]string{0: "V"}))
	mathID := b.stringID("Math")
	floorID := b.stringID("floor")
	code := modConcat(
		modNewLexWithName(1, scope),
		modTryLdGlobal(mathID),
		modSta(1),
		modLda(1),
		lexLdObjByName(int(floorID)),
		modSta(0),
		modLdai(200000),
		modSta(2),
		modLdai(200000),
		modDiv2(2),
		modSta(3),
		modLda(0),
		modCallThis1(1, 3),
		modSta(0),
		modLda(0),
		modStLex(0, 0),
		modRet(),
	)
	b.c.Methods[0].Code.Bytes = code
	b.c.Methods[0].Code.CodeSize = uint32(len(code))

	out := renderModuleVars(b.f, []*abc.Class{b.c}, nil)
	if out != "const V: number = Math.floor(200000 / 200000);\n\n" {
		t.Fatalf("global arithmetic call initializer:\n%q", out)
	}
}

func TestRenderModuleVarsWithoutLexEnv(t *testing.T) {
	b, f, c := newModVarFixture(t, lexSlotFixtureMethod{name: "func_main_0", numVRegs: 2, numArgs: 3})
	setModuleRecordIdentity(c, f, 0x190, "util", "L&entry/src/main/ets/util/util&;")
	attachModuleExports(t, b, "ANSWER")
	code := modConcat(
		modLdai(42),
		modStModuleVar(),
		modRet(),
	)
	c.Methods[0].Code.Bytes = code
	c.Methods[0].Code.CodeSize = uint32(len(code))
	out := renderModuleVars(f, []*abc.Class{c}, nil)
	if out != "const ANSWER: number = 42;\n\n" {
		t.Fatalf("module store without lexical env:\n%q", out)
	}
}

func TestRenderModuleVarsObjectPropertyStoreUpdatesLiteral(t *testing.T) {
	b, _, _ := newModVarFixture(t, lexSlotFixtureMethod{name: "func_main_0", numVRegs: 3})
	scope := b.literalID(scopeNamesLit(map[int]string{0: "CFG"}))
	cfgLit := b.literalID([]modLit{
		litStr("a"), litStr(""),
		litStr("b"), litNull(),
	})
	keyB := b.stringID("b")
	code := modConcat(
		modNewLexWithName(1, scope),
		modCreateObjBuffer(cfgLit),
		modSta(1),
		modLdai(-1),
		modDefinePropByName(keyB, 1),
		modLda(1),
		modStLex(0, 0),
		modRet(),
	)
	b.c.Methods[0].Code.Bytes = code
	b.c.Methods[0].Code.CodeSize = uint32(len(code))

	out := renderModuleVars(b.f, []*abc.Class{b.c}, nil)
	if out != "const CFG: any = { a: \"\", b: -1 };\n\n" {
		t.Fatalf("object property store left stale literal:\n%q", out)
	}
}

func modNewObjRange(count, startReg int) []byte {
	return []byte{0x08, 0x00, byte(count), byte(startReg)}
}

func modStOwnByIndex(objReg, idx int) []byte {
	return []byte{0x79, 0x00, byte(objReg), byte(idx), byte(idx >> 8)}
}

func TestRenderModuleVarsNewAndArrayOfNew(t *testing.T) {
	b, _, _ := newModVarFixture(t, lexSlotFixtureMethod{name: "func_main_0", numVRegs: 6})
	scope := b.literalID(scopeNamesLit(map[int]string{0: "probeLog", 1: "CASES"}))
	probeLogID := b.stringID("ProbeLog")
	caseID := b.stringID("Case")
	emptyArr := b.literalID(nil)
	code := modConcat(
		modNewLexWithName(2, scope),
		modTryLdGlobal(probeLogID), modSta(1), modLda(1),
		modNewObjRange(1, 1), modSta(0), modLda(0), modStLex(0, 0),
		modCreateArrBuffer(emptyArr), modSta(3),
		modTryLdGlobal(caseID), modSta(1),
		modLdai(7), modSta(2),
		modNewObjRange(2, 1),
		modStOwnByIndex(3, 0),
		modLda(3), modStLex(0, 1),
		modRet(),
	)
	b.c.Methods[0].Code.Bytes = code
	b.c.Methods[0].Code.CodeSize = uint32(len(code))

	out := renderModuleVars(b.f, []*abc.Class{b.c}, nil)
	for _, want := range []string{
		"const probeLog: ProbeLog = new ProbeLog();",
		"const CASES: any = [new Case(7)];",
	} {
		if !strings.Contains(out, want) {
			t.Fatalf("missing %q in:\n%s", want, out)
		}
	}
}

func TestRenderModuleVarsOpaqueNewFailsClosed(t *testing.T) {
	b, _, _ := newModVarFixture(t, lexSlotFixtureMethod{name: "func_main_0", numVRegs: 4})
	scope := b.literalID(scopeNamesLit(map[int]string{0: "BAD"}))
	code := modConcat(
		modNewLexWithName(1, scope),
		modLdai(5), modSta(1),
		modNewObjRange(1, 1),
		modSta(0), modLda(0), modStLex(0, 0),
		modRet(),
	)
	b.c.Methods[0].Code.Bytes = code
	b.c.Methods[0].Code.CodeSize = uint32(len(code))
	if out := renderModuleVars(b.f, []*abc.Class{b.c}, nil); out != "" {
		t.Fatalf("opaque constructor callee was emitted:\n%q", out)
	}
}

func TestRenderModuleVarsLazyImportConstructor(t *testing.T) {
	b, f, c := newModVarFixture(t, lexSlotFixtureMethod{name: "func_main_0", numVRegs: 4})
	scope := b.literalID(scopeNamesLit(map[int]string{0: "SIGNAL"}))
	attachPerfModuleRecord(t, b, []string{"SignalX"}, nil)
	code := modConcat(
		modNewLexWithName(1, scope),
		[]byte{0xfb, 0x15, 0x00}, // callruntime.ldlazymodulevar 0
		modSta(0), modMov(1, 0),
		modNewObjRange(1, 1),
		modSta(2), modLda(2), modStLex(0, 0),
		modRet(),
	)
	c.Methods[0].Code.Bytes = code
	c.Methods[0].Code.CodeSize = uint32(len(code))

	out := renderModuleVars(f, []*abc.Class{c}, nil)
	if want := "const SIGNAL: SignalX = new SignalX();\n\n"; out != want {
		t.Fatalf("lazy import constructor initializer:\n%q\nwant:\n%q", out, want)
	}
}
