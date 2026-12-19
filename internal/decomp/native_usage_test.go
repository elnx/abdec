package decomp

import (
	"encoding/binary"
	"reflect"
	"testing"

	"github.com/elnx/abdec/internal/abc"
)

// nativeUsageFixture builds a synthetic in-memory ABC file with one class, a
// module record containing named/default/namespace native imports plus one
// local export, and methods exercising direct loads, lazy loads, lexenv guards,
// aliases, member chains, dynamic constant keys and callthiswithname.
func nativeUsageFixture(t *testing.T) (*abc.File, *abc.Class) {
	t.Helper()
	const (
		dataSize = 0x1000
		idxOff   = 0x20
		recOff   = 0x800
	)
	names := []string{
		"libnative.so",
		"send", "emit", "bridge", "default", "api", "unused", "unusedExport",
		"open", "dyn", "member", "close", "dynDefault", "callMe",
		"exported", "exportedApi",
	}
	strOff := map[string]uint32{}
	strID := map[string]uint16{}
	data := make([]byte, dataSize)
	next := uint32(0x100)
	for i, name := range names {
		strOff[name] = next
		strID[name] = uint16(i)
		data[next] = byte(len(name)<<1 | 1)
		copy(data[next+1:], name)
		next += uint32(1 + len(name))
	}
	u32At := func(off uint32, v uint32) { binary.LittleEndian.PutUint32(data[off:], v) }
	// Method index table: all synthetic methods share id 0, and string ids
	// share the same table entries (matching the synthetic test convention).
	for i, name := range names {
		u32At(uint32(idxOff+i*4), strOff[name])
	}
	u16 := func(v uint16) []byte {
		return []byte{byte(v), byte(v >> 8)}
	}
	u32 := func(v uint32) []byte {
		return []byte{byte(v), byte(v >> 8), byte(v >> 16), byte(v >> 24)}
	}
	cat := func(parts ...[]byte) []byte {
		var out []byte
		for _, p := range parts {
			out = append(out, p...)
		}
		return out
	}
	rec := cat(
		u32(0), // literal count
		u32(1), // requests
		u32(strOff["libnative.so"]),
		u32(4), // regular imports: send, bridge, unused, exported
		u32(strOff["send"]), u32(strOff["emit"]), u16(0),
		u32(strOff["bridge"]), u32(strOff["default"]), u16(0),
		u32(strOff["unused"]), u32(strOff["unusedExport"]), u16(0),
		u32(strOff["exported"]), u32(strOff["exportedApi"]), u16(0),
		u32(1), // namespace imports: api
		u32(strOff["api"]), u16(0),
		u32(1), // local exports: exported
		u32(strOff["exported"]), u32(strOff["exported"]),
		u32(0), // indirect exports
		u32(0), // star exports
	)
	copy(data[recOff:], rec)

	ldExternal := func(slot int) []byte { return []byte{0x7e, byte(slot)} }
	ldLazy := func(slot int) []byte { return []byte{0xfb, 0x15, byte(slot)} }
	getNS := func(idx int) []byte { return []byte{0x7b, byte(idx)} }
	lda := func(r int) []byte { return []byte{0x60, byte(r)} }
	sta := func(r int) []byte { return []byte{0x61, byte(r)} }
	mov := func(dst, src int) []byte { return []byte{0x45, byte(dst), byte(src)} }
	guard := func(name string) []byte { return cat([]byte{0xfe, 0x09}, u16(strID[name])) }
	ldLex := func(level, slot int) []byte { return []byte{0x3c, byte(level | slot<<4)} }
	ldaStr := func(name string) []byte { return cat([]byte{0x3e}, u16(strID[name])) }
	ldObjName := func(name string) []byte {
		return cat([]byte{0x42, 0x00}, u16(strID[name]))
	}
	ldObjValue := func(reg int) []byte { return []byte{0x37, 0x00, byte(reg)} }
	callArg0 := func() []byte { return []byte{0x29, 0x00} }
	callArg1 := func(reg int) []byte { return []byte{0x2a, 0x00, byte(reg)} }
	callThis0WithName := func(name string, reg int) []byte {
		return cat([]byte{0xdd, 0x00}, u16(strID[name]), []byte{byte(reg)})
	}
	ret := []byte{0x65}

	// method1 exercises a lexenv-guarded namespace alias, member chains and a
	// dynamic constant-string property key.
	m1 := cat(
		ldLex(0, 0),
		sta(0),
		guard("api"),
		lda(0),
		ldObjName("open"),
		lda(0),
		ldObjName("member"),
		ldaStr("dyn"),
		sta(2),
		lda(0),
		sta(3),
		lda(2),
		ldObjValue(3),
		ret,
	)
	// method2 exercises a lazy named import load and direct call.
	m2 := cat(
		ldLazy(0),
		sta(0),
		guard("send"),
		lda(0),
		callArg1(0),
		ret,
	)
	// method3 exercises a default import through registers/mov alias and two
	// property reads.
	m3 := cat(
		ldExternal(1),
		sta(0),
		guard("bridge"),
		lda(0),
		mov(1, 0),
		lda(1),
		ldObjName("close"),
		lda(1),
		sta(2),
		ldaStr("dynDefault"),
		ldObjValue(2),
		ret,
	)
	// method4 exercises direct use (call) of the default export.
	m4 := cat(
		ldExternal(1),
		sta(0),
		guard("bridge"),
		lda(0),
		callArg0(),
		ret,
	)
	// method6 exercises getmodulenamespace plus callthiswithname.
	m6 := cat(
		getNS(0),
		sta(0),
		lda(0),
		callThis0WithName("callMe", 0),
		ret,
	)

	c := &abc.Class{
		ID:     0,
		Name:   "nativeProbe",
		Fields: []*abc.Field{{Name: "moduleRecordIdx", Value: &abc.FieldValue{Kind: "u32", Uint: recOff}}},
	}
	methods := []struct {
		name string
		code []byte
	}{
		{"func_main_0", ret},
		{"probeNamespace", m1},
		{"probeNamed", m2},
		{"probeDefault", m3},
		{"probeDefaultCall", m4},
		{"probeUnused", ret},
		{"probeCallName", m6},
	}
	byOffset := map[uint32]*abc.Method{}
	for i, fm := range methods {
		m := &abc.Method{
			ID:      0,
			ClassID: 0,
			Name:    fm.name,
			Code: &abc.Code{
				NumVRegs: 5,
				NumArgs:  2,
				CodeSize: uint32(len(fm.code)),
				Bytes:    fm.code,
			},
		}
		c.Methods = append(c.Methods, m)
		byOffset[uint32(0x1000+i*0x10)] = m
	}
	f := &abc.File{
		Data:         data,
		Header:       abc.Header{FileSize: uint32(len(data))},
		IndexHeaders: []abc.IndexHeader{{Start: 0, End: 1, MethodIdxOff: idxOff, MethodIdxSize: uint32(len(names))}},
		Classes:      []*abc.Class{c},
		ClassByID:    map[uint32]*abc.Class{0: c},
		MethodByID:   byOffset,
	}
	return f, c
}

func TestCollectNativeImportsUsage(t *testing.T) {
	f, c := nativeUsageFixture(t)
	imports := collectNativeImports(f, []*abc.Class{c})
	got := map[string]NativeImport{}
	for _, imp := range imports {
		if _, ok := got[imp.Local]; ok {
			t.Fatalf("duplicate native import %q: %+v", imp.Local, imports)
		}
		got[imp.Local] = imp
	}
	if len(got) != 5 {
		t.Fatalf("native imports = %+v", imports)
	}
	wantUsed := map[string][]string{
		"api":      {"callMe", "dyn", "member", "open"},
		"bridge":   {"close", "default", "dynDefault"},
		"exported": {"exportedApi"},
		"send":     {"emit"},
		"unused":   nil,
	}
	for local, want := range wantUsed {
		imp, ok := got[local]
		if !ok {
			t.Fatalf("missing native import %q in %+v", local, imports)
		}
		if !reflect.DeepEqual(imp.Used, want) {
			t.Errorf("%s used = %v, want %v", local, imp.Used, want)
		}
	}
	if !got["api"].Namespace {
		t.Errorf("api not marked namespace: %+v", got["api"])
	}
	if got["bridge"].Import != "default" {
		t.Errorf("bridge import = %q, want default", got["bridge"].Import)
	}
	if got["send"].Import != "emit" {
		t.Errorf("send import = %q, want emit", got["send"].Import)
	}
	if got["exported"].Used == nil || got["exported"].Used[0] != "exportedApi" {
		t.Errorf("exported local re-export missing usage: %+v", got["exported"])
	}
}

func TestNativeUsageDoesNotGuessDynamicProperty(t *testing.T) {
	f, c := nativeUsageFixture(t)
	// Replace probeDefault with a method that indexes the default import by a
	// non-constant key; no export name may be invented for the dynamic key.
	lda := func(r int) []byte { return []byte{0x60, byte(r)} }
	sta := func(r int) []byte { return []byte{0x61, byte(r)} }
	guard := []byte{0xfe, 0x09, 3, 0} // string id 3 = "bridge"
	m := c.Methods[3]
	// Object in v2 comes from the default root; key comes from v1 (unknown).
	code := []byte{0x7e, 0x01} // ldexternalmodulevar default bridge
	code = append(code, sta(0)...)
	code = append(code, guard...)
	code = append(code, lda(0)...) // root
	code = append(code, sta(2)...)
	code = append(code, lda(1)...)        // unknown dynamic key
	code = append(code, 0x37, 0x00, 0x02) // ldobjbyvalue 0, v2
	code = append(code, 0x65)
	m.Code.Bytes = code
	m.Code.CodeSize = uint32(len(m.Code.Bytes))
	imports := collectNativeImports(f, []*abc.Class{c})
	for _, imp := range imports {
		if imp.Local == "bridge" {
			for _, name := range imp.Used {
				if name != "default" {
					t.Fatalf("dynamic property guessed %q: %+v", name, imp)
				}
			}
		}
	}
}
