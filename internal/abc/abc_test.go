package abc

import (
	"encoding/binary"
	"os"
	"testing"
)

const fixturePath = "../../testdata/structure_default_api.abc"

func TestOpenFixture(t *testing.T) {
	data, err := os.ReadFile(fixturePath)
	if err != nil {
		t.Fatal(err)
	}
	f, err := Open(data)
	if err != nil {
		t.Fatal(err)
	}
	if got := f.Header.VersionString(); got != "12.0.2.0" {
		t.Fatalf("version = %s", got)
	}
	if len(f.Classes) != 3 {
		t.Fatalf("classes = %d", len(f.Classes))
	}
	if f.Classes[0].Name != "_ESModuleRecord" || f.Classes[2].Name != "_GLOBAL" {
		t.Fatalf("unexpected classes: %q, %q, %q", f.Classes[0].Name, f.Classes[1].Name, f.Classes[2].Name)
	}

	rec := f.Classes[0].Fields
	if len(rec) != 1 || rec[0].Name != "structure_beta.ts" || rec[0].TypeText != "number" {
		t.Fatalf("unexpected module record fields: %+v", rec)
	}
	if rec[0].Value == nil || rec[0].Value.Kind != "u32" || rec[0].Value.Uint != 796 {
		t.Fatalf("unexpected module record value: %+v", rec[0].Value)
	}

	global := f.Classes[2]
	wantMethods := []string{
		"create", "format", "summary", "category", "nickname",
		"BetaModel", "betaHelper", "func_main_0", "#5142001533805320181#nickname",
	}
	if len(global.Methods) != len(wantMethods) {
		t.Fatalf("methods = %d", len(global.Methods))
	}
	for i, want := range wantMethods {
		if global.Methods[i].Name != want {
			t.Fatalf("method %d = %q, want %q", i, global.Methods[i].Name, want)
		}
	}

	create := global.Methods[0]
	if create.Code == nil || len(create.Code.Bytes) != 15 || create.Code.NumVRegs != 2 || create.Code.NumArgs != 3 {
		t.Fatalf("unexpected create code: %+v", create.Code)
	}
	if m := f.MethodAt(create.ID); m == nil || m.Name != "create" {
		t.Fatalf("MethodAt(%#x) = %+v", create.ID, m)
	}
}

func TestSelfReferencingFieldType(t *testing.T) {
	f, err := Open(buildCyclicFieldABC())
	if err != nil {
		t.Fatal(err)
	}
	if len(f.Classes) != 1 {
		t.Fatalf("classes = %d", len(f.Classes))
	}
	c := f.Classes[0]
	if c.Name != "Node" || len(c.Fields) != 1 {
		t.Fatalf("unexpected class %+v", c)
	}
	if fl := c.Fields[0]; fl.Name != "next" || fl.TypeText != "Node" {
		t.Fatalf("field = %+v", fl)
	}
	if len(f.parsing) != 0 {
		t.Fatalf("in-progress classes leaked: %v", f.parsing)
	}
}

func FuzzOpen(f *testing.F) {
	data, err := os.ReadFile(fixturePath)
	if err != nil {
		f.Fatal(err)
	}
	f.Add(data)
	f.Add(buildCyclicFieldABC())
	f.Add(buildDebugInfoABC().data)
	f.Fuzz(func(t *testing.T, data []byte) {
		file, err := Open(data)
		if err != nil {
			return
		}
		for _, c := range file.Classes {
			for _, fl := range c.Fields {
				_ = fl.TypeText
			}
			for _, m := range c.Methods {
				_ = m.Code
				_ = m.DebugInfo
				_ = m.ParamNames()
				_, _ = m.LineForPC(0)
				if di := m.DebugInfo; di != nil {
					_ = di.Lines
					_ = di.Locals
					_ = di.Warnings
				}
			}
		}
	})
}

// buildCyclicFieldABC returns a minimal dynamic ABC with one class whose field
// has the class's own type. Resolving that type used to recurse into
// parseClass forever.
func buildCyclicFieldABC() []byte {
	data := make([]byte, headerSize)
	copy(data, "PANDA\x00\x00\x00")
	data[12] = 12 // version 12.0.0.0, dynamic

	classOff := uint32(headerSize + 4)
	desc := "LNode;"
	var class []byte
	class = appendULEB(class, uint32(len(desc))<<1|1)
	class = append(class, desc...)
	class = append(class, 0) // descriptor terminator
	class = binary.LittleEndian.AppendUint32(class, 0)
	class = appendULEB(class, 0) // access flags
	class = appendULEB(class, 1) // fields
	class = appendULEB(class, 0) // methods
	class = append(class, 0)     // end of class tags

	fieldAt := len(class)
	class = binary.LittleEndian.AppendUint16(class, 0) // class index
	class = binary.LittleEndian.AppendUint16(class, 0) // type index: this class
	class = binary.LittleEndian.AppendUint32(class, 0) // name offset, patched below
	class = appendULEB(class, 0)                       // access flags
	class = append(class, 0)                           // end of field tags

	name := "next"
	nameOff := classOff + uint32(len(class))
	binary.LittleEndian.PutUint32(class[fieldAt+4:], nameOff)
	nameEntity := appendULEB(nil, uint32(len(name))<<1|1)
	nameEntity = append(nameEntity, name...)

	// Class index section: one entry pointing at the class entity.
	data = binary.LittleEndian.AppendUint32(data, classOff)
	data = append(data, class...)
	data = append(data, nameEntity...)

	// One index header covering the class, with a single class index.
	idxTable := uint32(len(data))
	data = binary.LittleEndian.AppendUint32(data, classOff)
	indexOff := uint32(len(data))
	for _, v := range []uint32{
		classOff, classOff + 1, // start, end
		1, idxTable, // class index size, offset
		invalidOffset, invalidOffset, // method index
		invalidOffset, invalidOffset, // field index
		invalidOffset, invalidOffset, // proto index
	} {
		data = binary.LittleEndian.AppendUint32(data, v)
	}

	binary.LittleEndian.PutUint32(data[0x10:], uint32(len(data))) // file size
	binary.LittleEndian.PutUint32(data[0x1c:], 1)                 // classes
	binary.LittleEndian.PutUint32(data[0x20:], headerSize)        // class index offset
	binary.LittleEndian.PutUint32(data[0x34:], 1)                 // indexes
	binary.LittleEndian.PutUint32(data[0x38:], indexOff)          // index section offset
	return data
}

func appendULEB(dst []byte, v uint32) []byte {
	for v >= 0x80 {
		dst = append(dst, byte(v&0x7f)|0x80)
		v >>= 7
	}
	return append(dst, byte(v))
}
