package abc

import (
	"encoding/binary"
	"os"
	"testing"
)

func TestFixtureDebugInfo(t *testing.T) {
	data, err := os.ReadFile(fixturePath)
	if err != nil {
		t.Fatal(err)
	}
	f, err := Open(data)
	if err != nil {
		t.Fatal(err)
	}
	if f.Header.NumLNP != 9 {
		t.Fatalf("NumLNP = %d", f.Header.NumLNP)
	}
	global := f.Classes[2]
	methods := make(map[string]*Method, len(global.Methods))
	for _, m := range global.Methods {
		methods[m.Name] = m
	}

	create := methods["create"]
	if create == nil || create.DebugInfo == nil {
		t.Fatalf("create has no debug info: %+v", create)
	}
	di := create.DebugInfo
	if di.LineStart != 14 {
		t.Errorf("create LineStart = %d, want 14", di.LineStart)
	}
	if got, want := di.SourceFile, "structure_beta.ts"; got != want {
		t.Errorf("create SourceFile = %q, want %q", got, want)
	}
	wantLines := []LineEntry{{PC: 0, Line: 14}, {PC: 14, Line: 15}}
	if len(di.Lines) != len(wantLines) {
		t.Fatalf("create lines = %+v, want %+v", di.Lines, wantLines)
	}
	for i := range wantLines {
		if di.Lines[i] != wantLines[i] {
			t.Errorf("create line %d = %+v, want %+v", i, di.Lines[i], wantLines[i])
		}
	}
	if got := create.ParamNames(); len(got) != 0 {
		t.Errorf("create params = %q, want none", got)
	}
	if line, ok := create.LineForPC(0); !ok || line != 14 {
		t.Errorf("LineForPC(0) = %d, %v; want 14, true", line, ok)
	}
	if line, ok := create.LineForPC(13); !ok || line != 14 {
		t.Errorf("LineForPC(13) = %d, %v; want 14, true", line, ok)
	}
	if line, ok := create.LineForPC(14); !ok || line != 15 {
		t.Errorf("LineForPC(14) = %d, %v; want 15, true", line, ok)
	}
	if line, ok := create.LineForPC(4096); !ok || line != 15 {
		t.Errorf("LineForPC(4096) = %d, %v; want 15, true", line, ok)
	}
	if len(di.Warnings) != 0 {
		t.Errorf("create warnings = %q", di.Warnings)
	}

	// betaHelper exercises a different line program and line start.
	helper := methods["betaHelper"]
	if helper == nil || helper.DebugInfo == nil {
		t.Fatalf("betaHelper has no debug info: %+v", helper)
	}
	if helper.DebugInfo.LineStart != 3 {
		t.Errorf("betaHelper LineStart = %d, want 3", helper.DebugInfo.LineStart)
	}
	if helper.DebugInfo.SourceFile != "structure_beta.ts" {
		t.Errorf("betaHelper SourceFile = %q", helper.DebugInfo.SourceFile)
	}
	if line, ok := helper.LineForPC(0); !ok || line != 3 {
		t.Errorf("betaHelper LineForPC(0) = %d, %v; want 3, true", line, ok)
	}
}

func TestDebugInfoParamsLinesAndLocals(t *testing.T) {
	layout := buildDebugInfoABC()
	f, err := Open(layout.data)
	if err != nil {
		t.Fatal(err)
	}
	if len(f.Classes) != 1 || len(f.Classes[0].Methods) != 1 {
		t.Fatalf("unexpected structure: %+v", f.Classes)
	}
	m := f.Classes[0].Methods[0]
	if m.Name != "run" {
		t.Fatalf("method name = %q", m.Name)
	}
	di := m.DebugInfo
	if di == nil {
		t.Fatal("method has no debug info")
	}
	if di.LineStart != 10 || di.LineNumberProgramIndex != 0 {
		t.Errorf("LineStart = %d, LNP index = %d; want 10, 0", di.LineStart, di.LineNumberProgramIndex)
	}
	if got, want := m.ParamNames(), []string{"alpha", "beta"}; len(got) != len(want) || got[0] != want[0] || got[1] != want[1] {
		t.Errorf("params = %q, want %q", got, want)
	}
	if di.SourceFile != "demo.ets" {
		t.Errorf("SourceFile = %q, want demo.ets", di.SourceFile)
	}
	wantLines := []LineEntry{{PC: 0, Line: 10}, {PC: 8, Line: 13}}
	if len(di.Lines) != len(wantLines) {
		t.Fatalf("lines = %+v, want %+v", di.Lines, wantLines)
	}
	for i := range wantLines {
		if di.Lines[i] != wantLines[i] {
			t.Errorf("line %d = %+v, want %+v", i, di.Lines[i], wantLines[i])
		}
	}
	if len(di.Locals) != 1 {
		t.Fatalf("locals = %+v, want one", di.Locals)
	}
	lv := di.Locals[0]
	if lv.Name != "x" || lv.Type != "number" || lv.Signature != "" || lv.Register != 1 || lv.StartPC != 5 || lv.EndPC != 8 {
		t.Errorf("local = %+v", lv)
	}
	if len(di.Warnings) != 0 {
		t.Errorf("warnings = %q", di.Warnings)
	}
	if line, ok := m.LineForPC(7); !ok || line != 10 {
		t.Errorf("LineForPC(7) = %d, %v; want 10, true", line, ok)
	}
	if line, ok := m.LineForPC(8); !ok || line != 13 {
		t.Errorf("LineForPC(8) = %d, %v; want 13, true", line, ok)
	}
}

func TestDebugInfoMalformed(t *testing.T) {
	layout := buildDebugInfoABC()

	t.Run("bad line number program index", func(t *testing.T) {
		data := append([]byte(nil), layout.data...)
		binary.LittleEndian.PutUint32(data[layout.lnpIdxTableOff:], 0xfffffff0)
		f, err := Open(data)
		if err != nil {
			t.Fatal(err)
		}
		m := f.Classes[0].Methods[0]
		if m.DebugInfo == nil {
			t.Fatal("debug info dropped on malformed LNP")
		}
		if len(m.DebugInfo.Warnings) == 0 {
			t.Fatal("expected a warning for the bad LNP offset")
		}
		if got := m.ParamNames(); len(got) != 2 {
			t.Errorf("params = %q, want 2 entries preserved", got)
		}
		if len(m.DebugInfo.Lines) != 0 {
			t.Errorf("lines = %+v, want none", m.DebugInfo.Lines)
		}
	})

	t.Run("truncated constant pool", func(t *testing.T) {
		data := append([]byte(nil), layout.data...)
		data[layout.cpSizeOff] = 0x7f
		f, err := Open(data)
		if err != nil {
			t.Fatal(err)
		}
		m := f.Classes[0].Methods[0]
		if m.DebugInfo == nil {
			t.Fatal("debug info dropped on truncated constant pool")
		}
		if len(m.DebugInfo.Warnings) == 0 {
			t.Fatal("expected a warning for the truncated constant pool")
		}
		if got := m.ParamNames(); len(got) != 2 {
			t.Errorf("params = %q, want 2 entries preserved", got)
		}
	})
}

func TestDebugInfoAccessorsOnNil(t *testing.T) {
	var m *Method
	if got := m.ParamNames(); got != nil {
		t.Errorf("nil method params = %q", got)
	}
	if _, ok := m.LineForPC(0); ok {
		t.Error("nil method has a line")
	}
	var d *DebugInfo
	if _, ok := d.LineForPC(0); ok {
		t.Error("nil debug info has a line")
	}
}

type debugLayout struct {
	data           []byte
	debugOff       uint32
	cpSizeOff      uint32
	lnpIdxTableOff uint32
}

// buildDebugInfoABC builds a minimal dynamic ABC with one class and one method
// whose debug info has two parameters, one local and a line program.
func buildDebugInfoABC() debugLayout {
	data := make([]byte, headerSize)
	copy(data, "PANDA\x00\x00\x00")
	data[12] = 12 // version 12.0.0.0, dynamic

	const classOff = headerSize + 4
	var body []byte
	desc := "LDebugSample;"
	body = appendULEB(body, uint32(len(desc))<<1|1)
	body = append(body, desc...)
	body = append(body, 0)
	body = binary.LittleEndian.AppendUint32(body, 0) // super class
	body = appendULEB(body, 0)                       // access flags
	body = appendULEB(body, 0)                       // fields
	body = appendULEB(body, 1)                       // methods
	body = append(body, 0)                           // end of class tags

	body = binary.LittleEndian.AppendUint16(body, 0)              // class index
	body = binary.LittleEndian.AppendUint16(body, invalidIndex16) // proto index
	nameOffPos := len(body)
	body = binary.LittleEndian.AppendUint32(body, 0) // method name, patched
	body = appendULEB(body, 0)                       // access flags
	body = append(body, 5)                           // debug info tag
	debugIDPos := len(body)
	body = binary.LittleEndian.AppendUint32(body, 0) // debug info id, patched
	body = append(body, 0)                           // end of method tags

	addString := func(s string) uint32 {
		off := classOff + uint32(len(body))
		body = appendULEB(body, uint32(len(s))<<1|1)
		body = append(body, s...)
		return off
	}
	methodName := addString("run")
	paramAlpha := addString("alpha")
	paramBeta := addString("beta")
	localName := addString("x")
	localType := addString("number")
	sourceFile := addString("demo.ets")

	// Constant pool, consumed sequentially by the line program.
	var cp []byte
	cp = appendULEB(cp, sourceFile) // SET_FILE
	cp = appendULEB(cp, 5)          // ADVANCE_PC
	cp = appendSLEB(cp, 2)          // ADVANCE_LINE
	cp = appendULEB(cp, localName)  // START_LOCAL name
	cp = appendULEB(cp, localType)  // START_LOCAL type

	debugOff := classOff + uint32(len(body))
	di := appendULEB(nil, 10) // line start
	di = appendULEB(di, 2)    // number of parameters
	di = appendULEB(di, paramAlpha)
	di = appendULEB(di, paramBeta)
	cpSizeOffRel := len(di)
	di = appendULEB(di, uint32(len(cp)))
	di = append(di, cp...)
	di = appendULEB(di, 0) // line number program index
	body = append(body, di...)

	lnpOff := classOff + uint32(len(body))
	body = append(body,
		opSetFile,
		opAdvancePC,
		opAdvanceLine,
		opStartLocal,
		0x01, // register 1 (sleb in the program stream)
		0x3e, // special: advance 3 PCs, +1 line
		opEndLocal,
		0x01, // register 1
		opEndSequence,
	)

	lnpIdxTableOff := classOff + uint32(len(body))
	body = binary.LittleEndian.AppendUint32(body, lnpOff)

	idxSectionOff := classOff + uint32(len(body))
	index := binary.LittleEndian.AppendUint32(nil, classOff)    // start
	index = binary.LittleEndian.AppendUint32(index, classOff+1) // end
	index = binary.LittleEndian.AppendUint32(index, 1)          // class index size
	index = binary.LittleEndian.AppendUint32(index, headerSize) // class index offset
	for range 3 {
		index = binary.LittleEndian.AppendUint32(index, invalidOffset)
		index = binary.LittleEndian.AppendUint32(index, invalidOffset)
	}

	data = binary.LittleEndian.AppendUint32(data, classOff)
	data = append(data, body...)
	data = append(data, index...)

	binary.LittleEndian.PutUint32(data[classOff+uint32(nameOffPos):], methodName)
	binary.LittleEndian.PutUint32(data[classOff+uint32(debugIDPos):], debugOff)
	binary.LittleEndian.PutUint32(data[0x10:], uint32(len(data))) // file size
	binary.LittleEndian.PutUint32(data[0x1c:], 1)                 // classes
	binary.LittleEndian.PutUint32(data[0x20:], headerSize)        // class index offset
	binary.LittleEndian.PutUint32(data[0x24:], 1)                 // line programs
	binary.LittleEndian.PutUint32(data[0x28:], lnpIdxTableOff)    // line program index offset
	binary.LittleEndian.PutUint32(data[0x34:], 1)                 // indexes
	binary.LittleEndian.PutUint32(data[0x38:], idxSectionOff)     // index section offset

	return debugLayout{
		data:           data,
		debugOff:       debugOff,
		cpSizeOff:      debugOff + uint32(cpSizeOffRel),
		lnpIdxTableOff: lnpIdxTableOff,
	}
}

func appendSLEB(dst []byte, v int32) []byte {
	for {
		b := byte(v & 0x7f)
		v >>= 7
		if (v == 0 && b&0x40 == 0) || (v == -1 && b&0x40 != 0) {
			return append(dst, b)
		}
		dst = append(dst, b|0x80)
	}
}
