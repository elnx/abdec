package decomp

import (
	"encoding/binary"
	"strings"
	"testing"

	"github.com/elnx/abdec/internal/abc"
)

type chTestImport struct {
	local      string
	importName string
	request    string
}

// attachClassHierarchyModule writes a regular-import/local-export module
// record into the synthetic fixture and links it from c.
func attachClassHierarchyModule(t *testing.T, b *modVarFixture, imports []chTestImport, exports []string) {
	t.Helper()
	if len(b.f.Data) < 0x1000 {
		b.f.Data = append(b.f.Data, make([]byte, 0x1000-len(b.f.Data))...)
	}
	var requests []string
	requestIndex := map[string]uint16{}
	addRequest := func(req string) uint16 {
		if i, ok := requestIndex[req]; ok {
			return i
		}
		i := uint16(len(requests))
		requests = append(requests, req)
		requestIndex[req] = i
		return i
	}
	localOffs := make([]uint32, len(imports))
	importOffs := make([]uint32, len(imports))
	importRequests := make([]uint16, len(imports))
	for i, imp := range imports {
		localOffs[i] = b.writeString(imp.local)
		importOffs[i] = b.writeString(imp.importName)
		importRequests[i] = addRequest(imp.request)
	}
	requestOffs := make([]uint32, len(requests))
	for i, req := range requests {
		requestOffs[i] = b.writeString(req)
	}
	exportOffs := make([]uint32, len(exports))
	for i, name := range exports {
		exportOffs[i] = b.writeString(name)
	}

	var buf []byte
	appendU32 := func(v uint32) {
		var tmp [4]byte
		binary.LittleEndian.PutUint32(tmp[:], v)
		buf = append(buf, tmp[:]...)
	}
	appendU16 := func(v uint16) {
		var tmp [2]byte
		binary.LittleEndian.PutUint16(tmp[:], v)
		buf = append(buf, tmp[:]...)
	}
	appendU32(0) // literal array count prefix
	appendU32(uint32(len(requestOffs)))
	for _, off := range requestOffs {
		appendU32(off)
	}
	appendU32(uint32(len(imports)))
	for i := range imports {
		appendU32(localOffs[i])
		appendU32(importOffs[i])
		appendU16(importRequests[i])
	}
	appendU32(0) // namespace imports
	appendU32(uint32(len(exports)))
	for _, off := range exportOffs {
		appendU32(off)
		appendU32(off)
	}
	appendU32(0) // indirect exports
	appendU32(0) // star exports
	recOff := b.alloc(buf)
	b.c.Fields = append(b.c.Fields, &abc.Field{
		Name:  "moduleRecordIdx",
		Value: &abc.FieldValue{Kind: "u32", Uint: uint64(recOff)},
	})
	b.f.Header.FileSize = uint32(len(b.f.Data))
}

// chMethodIndex maps a fixture method position to its method-index-table entry.
// lexSlotFixtureFile reserves entries 0 and 1 for its two strings.
func chMethodIndex(pos int) uint16 { return uint16(2 + pos) }

func chDefineClass(methodIdx, literalID uint16, superReg byte) []byte {
	return []byte{
		0x35, 0x00,
		byte(methodIdx), byte(methodIdx >> 8),
		byte(literalID), byte(literalID >> 8),
		0x00, 0x00,
		superReg,
	}
}

func chLdExternalModuleVar(slot byte) []byte { return []byte{0x7e, slot} }
func chLdLocalModuleVar(slot byte) []byte    { return []byte{0x7d, slot} }
func chLdLazyModuleVar(slot byte) []byte     { return []byte{0xfb, 0x15, slot} }
func chTryLdGlobal(id uint16) []byte {
	return []byte{0x3f, 0x00, byte(id), byte(id >> 8)}
}

func renderClassHierarchyFixture(t *testing.T, f *abc.File, c *abc.Class) string {
	t.Helper()
	cache := newMethodCache()
	for _, m := range c.Methods {
		cache.m[m] = &methodEntry{res: &Result{}}
	}
	layout := buildModuleLayout(c, nil)
	var b strings.Builder
	if layout.failSafe || layout.record == nil {
		renderClass(&b, f, c, map[string]int{}, cache, &groupBuild{})
	} else {
		renderModuleLayout(&b, f, c, layout, map[string]int{}, cache, &groupBuild{}, nil, nil)
	}
	return b.String()
}

func setHierarchyMethodCode(m *abc.Method, code []byte) {
	m.Code.Bytes = code
	m.Code.CodeSize = uint32(len(code))
}

func TestClassHierarchyModuleGroupExtendsImport(t *testing.T) {
	b, f, c := newModVarFixture(t,
		lexSlotFixtureMethod{name: "#~@0=#EntryAbility", numVRegs: 2, numArgs: 2},
		lexSlotFixtureMethod{name: "#~@1=#LazyChild", numVRegs: 2, numArgs: 2},
		lexSlotFixtureMethod{name: "func_main_0", numVRegs: 8, numArgs: 3},
	)
	setModuleRecordIdentity(c, f, 0x100, "EntryAbility", "L&entry/src/main/ets/entryability/EntryAbility&;")
	for _, m := range c.Methods {
		m.ClassID = c.ID
	}
	lit := b.literalID(nil)
	uiAbilityID := b.stringID("UIAbility")
	otherID := b.stringID("OtherBase")
	code := lexConcat(
		chLdExternalModuleVar(0),
		lexSta(6),
		lexHoleGuard(int(uiAbilityID)),
		chDefineClass(chMethodIndex(0), lit, 6),
		chLdLazyModuleVar(1),
		lexSta(7),
		lexHoleGuard(int(otherID)),
		chDefineClass(chMethodIndex(1), lit, 7),
		[]byte{0x65},
	)
	setHierarchyMethodCode(c.Methods[2], code)
	attachClassHierarchyModule(t, b, []chTestImport{
		{local: "UIAbility", importName: "UIAbility", request: "@kit.AbilityKit"},
		{local: "OtherBase", importName: "OtherBase", request: "./base"},
	}, nil)

	out := renderClassHierarchyFixture(t, f, c)
	for _, want := range []string{
		"export class EntryAbility extends UIAbility {",
		"export class LazyChild extends OtherBase {",
	} {
		if !strings.Contains(out, want) {
			t.Fatalf("missing %q in:\n%s", want, out)
		}
	}
}

func TestClassHierarchyGroupExtendsLocalChainAndNamespace(t *testing.T) {
	b, f, c := newModVarFixture(t,
		lexSlotFixtureMethod{name: "#~@0=#Proto", numVRegs: 2, numArgs: 2},
		lexSlotFixtureMethod{name: "#~@1=#LocalBase", numVRegs: 2, numArgs: 2},
		lexSlotFixtureMethod{name: "#~@2=#Child", numVRegs: 2, numArgs: 2},
		lexSlotFixtureMethod{name: "#~@3=#Chained", numVRegs: 2, numArgs: 2},
		lexSlotFixtureMethod{name: "func_main_0", numVRegs: 8, numArgs: 3},
		lexSlotFixtureMethod{name: "#&#defineProto", numVRegs: 8, numArgs: 3},
	)
	setModuleRecordIdentity(c, f, 0x110, "module", "L&entry/src/main/ets/module&;")
	for _, m := range c.Methods {
		m.ClassID = c.ID
	}
	lit := b.literalID(nil)
	protoNameID := b.stringID("$protobuf")
	pbBaseID := b.stringID("PbBase")

	mainCode := lexConcat(
		[]byte{0x70}, // ldhole (no superclass)
		lexSta(0),
		chDefineClass(chMethodIndex(1), lit, 0), // LocalBase
		lexSta(0),
		chDefineClass(chMethodIndex(3), lit, 0), // Chained extends LocalBase class value
		chLdLocalModuleVar(0),
		lexSta(1),
		chDefineClass(chMethodIndex(2), lit, 1), // Child extends local export
		[]byte{0x65},
	)
	setHierarchyMethodCode(c.Methods[4], mainCode)

	protoCode := lexConcat(
		lexNewEnv(1),
		lexLdLexVar(0, 0),
		lexSta(2),
		lexHoleGuard(int(protoNameID)),
		lexLda(2),
		lexLdObjByName(int(pbBaseID)),
		lexSta(3),
		chDefineClass(chMethodIndex(0), lit, 3), // Proto extends $protobuf.PbBase
		[]byte{0x65},
	)
	setHierarchyMethodCode(c.Methods[5], protoCode)
	attachClassHierarchyModule(t, b, nil, []string{"LocalBase"})

	out := renderClassHierarchyFixture(t, f, c)
	for _, want := range []string{
		"export class Proto extends $protobuf.PbBase {",
		"export class LocalBase {",
		"export class Chained extends LocalBase {",
		"export class Child extends LocalBase {",
	} {
		if !strings.Contains(out, want) {
			t.Fatalf("missing %q in:\n%s", want, out)
		}
	}
	if strings.Contains(out, "export class LocalBase extends") {
		t.Fatalf("hole superclass produced an extends edge:\n%s", out)
	}
}

func TestClassHierarchyOrdinaryClassExtendsGlobal(t *testing.T) {
	b, f, c := newModVarFixture(t,
		lexSlotFixtureMethod{name: "Child", numVRegs: 2, numArgs: 2},
		lexSlotFixtureMethod{name: "func_main_0", numVRegs: 4, numArgs: 3},
	)
	setModuleRecordIdentity(c, f, 0x120, "Child", "L&entry/src/main/ets/Child&;")
	for _, m := range c.Methods {
		m.ClassID = c.ID
	}
	lit := b.literalID(nil)
	baseID := b.stringID("BaseGlobal")
	code := lexConcat(
		chTryLdGlobal(baseID),
		lexSta(0),
		chDefineClass(chMethodIndex(0), lit, 0),
		[]byte{0x65},
	)
	setHierarchyMethodCode(c.Methods[1], code)

	out := renderClassHierarchyFixture(t, f, c)
	want := "export class Child extends BaseGlobal {"
	if !strings.Contains(out, want) {
		t.Fatalf("missing %q in:\n%s", want, out)
	}
}

func TestClassHierarchyFailsClosedOnAmbiguityAndUnresolved(t *testing.T) {
	t.Run("conflicting definitions", func(t *testing.T) {
		b, f, c := newModVarFixture(t,
			lexSlotFixtureMethod{name: "#~@0=#Ambiguous", numVRegs: 2, numArgs: 2},
			lexSlotFixtureMethod{name: "func_main_0", numVRegs: 4, numArgs: 3},
		)
		setModuleRecordIdentity(c, f, 0x130, "Ambiguous", "L&entry/src/main/ets/Ambiguous&;")
		for _, m := range c.Methods {
			m.ClassID = c.ID
		}
		lit := b.literalID(nil)
		aID := b.stringID("A")
		bID := b.stringID("B")
		code := lexConcat(
			chLdExternalModuleVar(0), lexSta(0), lexHoleGuard(int(aID)),
			chDefineClass(chMethodIndex(0), lit, 0),
			chLdExternalModuleVar(1), lexSta(0), lexHoleGuard(int(bID)),
			chDefineClass(chMethodIndex(0), lit, 0),
			[]byte{0x65},
		)
		setHierarchyMethodCode(c.Methods[1], code)
		attachClassHierarchyModule(t, b, []chTestImport{
			{local: "A", importName: "A", request: "./a"},
			{local: "B", importName: "B", request: "./b"},
		}, nil)

		out := renderClassHierarchyFixture(t, f, c)
		if strings.Contains(out, "extends") {
			t.Fatalf("ambiguous definitions emitted extends:\n%s", out)
		}
		if !strings.Contains(out, "export class Ambiguous {") {
			t.Fatalf("class header missing:\n%s", out)
		}
	})

	t.Run("unwritten register", func(t *testing.T) {
		b, f, c := newModVarFixture(t,
			lexSlotFixtureMethod{name: "#~@0=#Unknown", numVRegs: 2, numArgs: 2},
			lexSlotFixtureMethod{name: "#~@1=#Hole", numVRegs: 2, numArgs: 2},
			lexSlotFixtureMethod{name: "func_main_0", numVRegs: 8, numArgs: 3},
		)
		setModuleRecordIdentity(c, f, 0x131, "UnknownModule", "L&entry/src/main/ets/Unknown&;")
		for _, m := range c.Methods {
			m.ClassID = c.ID
		}
		lit := b.literalID(nil)
		code := lexConcat(
			chDefineClass(chMethodIndex(0), lit, 5),
			[]byte{0x70}, lexSta(0),
			chDefineClass(chMethodIndex(1), lit, 0),
			[]byte{0x65},
		)
		setHierarchyMethodCode(c.Methods[2], code)
		out := renderClassHierarchyFixture(t, f, c)
		if strings.Contains(out, "extends") {
			t.Fatalf("unresolved superclass emitted extends:\n%s", out)
		}
		for _, want := range []string{
			"export class Unknown {",
			"export class Hole {",
		} {
			if !strings.Contains(out, want) {
				t.Fatalf("missing %q in:\n%s", want, out)
			}
		}
	})
}

func TestClassHierarchyStructUnaffected(t *testing.T) {
	b, f, c := newModVarFixture(t,
		lexSlotFixtureMethod{name: "#~@0=#Foo", numVRegs: 2, numArgs: 2},
		lexSlotFixtureMethod{name: "#~@0>#build", numVRegs: 2, numArgs: 2},
		lexSlotFixtureMethod{name: "func_main_0", numVRegs: 4, numArgs: 3},
	)
	setModuleRecordIdentity(c, f, 0x140, "Foo", "L&entry/src/main/ets/Foo&;")
	for _, m := range c.Methods {
		m.ClassID = c.ID
	}
	lit := b.literalID(nil)
	viewID := b.stringID("ViewPU")
	observeID := b.stringID("observeComponentCreation2")
	setHierarchyMethodCode(c.Methods[1], lexConcat(modLdaStr(observeID), []byte{0x65}))
	code := lexConcat(
		chTryLdGlobal(viewID),
		lexSta(0),
		chDefineClass(chMethodIndex(0), lit, 0),
		[]byte{0x65},
	)
	setHierarchyMethodCode(c.Methods[2], code)

	out := renderClassHierarchyFixture(t, f, c)
	if !strings.Contains(out, "export struct Foo {") {
		t.Fatalf("struct header missing:\n%s", out)
	}
	if strings.Contains(out, "extends") {
		t.Fatalf("struct gained an extends edge:\n%s", out)
	}
}

func TestClassHierarchyPreservesSuperIDAndInterfaces(t *testing.T) {
	base := &abc.Class{ID: 0x200, Name: "Base"}
	iface := &abc.Class{ID: 0x201, Name: "IFoo"}
	child := &abc.Class{
		ID:         0x202,
		Name:       "Child",
		SuperID:    base.ID,
		Interfaces: []uint32{iface.ID},
		Methods: []*abc.Method{{
			ID: 0x203, ClassID: 0x202, Name: "run", Code: &abc.Code{},
		}},
	}
	f := &abc.File{
		Frozen: true,
		Classes: []*abc.Class{
			base, iface, child,
		},
		ClassByID: map[uint32]*abc.Class{
			base.ID: base, iface.ID: iface, child.ID: child,
		},
	}
	cache := newMethodCache()
	cache.m[child.Methods[0]] = &methodEntry{res: &Result{}}
	var out strings.Builder
	renderClass(&out, f, child, map[string]int{}, cache, &groupBuild{})
	want := "export class Child extends Base implements IFoo {"
	if !strings.Contains(out.String(), want) {
		t.Fatalf("missing %q in:\n%s", want, out.String())
	}
}
