package abc

import (
	"encoding/binary"
	"fmt"
	"sort"
)

// Bounds for debug-info decoding. They are deliberately generous but keep a
// malformed entity from exhausting memory or spinning.
const (
	maxDebugParams    = 1 << 16
	maxDebugLocals    = 1 << 16
	maxDebugWarnings  = 16
	maxLineProgramOps = 1 << 20

	// LineNumberProgramItem constants; see line_number_program.h.
	lineOpcodeBase = 0x0c
	lineRange      = 15
	lineBase       = -4
)

// Line number program opcodes, matching LineNumberProgramItem::Opcode.
const (
	opEndSequence = iota
	opAdvancePC
	opAdvanceLine
	opStartLocal
	opStartLocalExtended
	opEndLocal
	opRestartLocal
	opSetPrologueEnd
	opSetEpilogueBegin
	opSetFile
	opSetSourceCode
	opSetColumn
)

// LineEntry maps a bytecode program counter to a source line.
type LineEntry struct {
	PC   uint32
	Line int32
}

// LocalVariable is one entry of a method's local variable table. StartPC and
// EndPC delimit the program-counter range in which the variable is live.
type LocalVariable struct {
	Name      string
	Type      string
	Signature string
	Register  int32
	StartPC   uint32
	EndPC     uint32
}

// DebugInfo is the debug information attached to a method through method tag 5.
// It is best effort: producers may omit parts, and unsupported or malformed
// line-number program opcodes are skipped and reported in Warnings instead of
// failing the whole file.
type DebugInfo struct {
	ID uint32
	// LineStart is the first line of the method as stored in the entity.
	LineStart int32
	// LineNumberProgramIndex is the raw index into the file's LNP table.
	LineNumberProgramIndex uint32
	// Params holds source-level parameter names in declaration order. Entries
	// are empty when the producer emitted no name for a parameter.
	Params []string
	// Lines maps PCs to source lines. The first entry is always the method
	// start (PC 0, LineStart); later entries come from special opcodes.
	Lines []LineEntry
	// Locals holds the decoded local variable table.
	Locals []LocalVariable
	// SourceFile is the last file name selected by a SET_FILE opcode, or empty.
	SourceFile string
	// Warnings records skipped or malformed parts of the debug info.
	Warnings []string
}

func (d *DebugInfo) warn(format string, args ...any) {
	if len(d.Warnings) >= maxDebugWarnings {
		return
	}
	d.Warnings = append(d.Warnings, fmt.Sprintf(format, args...))
}

// LineForPC returns the source line covering pc, using the last line-table
// entry whose PC is not greater than pc.
func (d *DebugInfo) LineForPC(pc uint32) (int32, bool) {
	if d == nil || len(d.Lines) == 0 {
		return 0, false
	}
	i := sort.Search(len(d.Lines), func(i int) bool { return d.Lines[i].PC > pc })
	if i == 0 {
		return 0, false
	}
	return d.Lines[i-1].Line, true
}

// ParamNames returns the source-level parameter names of the method, or nil
// when the method has no parsed debug info. The returned slice is shared and
// must not be modified.
func (m *Method) ParamNames() []string {
	if m == nil || m.DebugInfo == nil {
		return nil
	}
	return m.DebugInfo.Params
}

// LineForPC returns the source line for pc from the method's debug info.
func (m *Method) LineForPC(pc uint32) (int32, bool) {
	if m == nil || m.DebugInfo == nil {
		return 0, false
	}
	return m.DebugInfo.LineForPC(pc)
}

// debugString resolves a debug-info constant-pool string offset. Offset 0 is
// the format's "no value" sentinel.
func (f *File) debugString(off uint32) string {
	if off == 0 || !f.IsValidEntity(off) {
		return ""
	}
	return f.String(off)
}

// resolveLineNumberProgram returns the entity offset of an LNP table entry.
func (f *File) resolveLineNumberProgram(idx uint32) (uint32, bool) {
	h := &f.Header
	if idx >= h.NumLNP || h.LNPIdxOff < headerSize {
		return 0, false
	}
	at := uint64(h.LNPIdxOff) + uint64(idx)*4
	if at+4 > uint64(h.FileSize) || at+4 > uint64(len(f.Data)) {
		return 0, false
	}
	off := binary.LittleEndian.Uint32(f.Data[at:])
	if !f.IsValidEntity(off) {
		return 0, false
	}
	return off, true
}

// parseDebugInfo parses the debug info entity referenced by a method. It never
// panics: malformed input produces a partial DebugInfo with warnings.
func (f *File) parseDebugInfo(id uint32) (d *DebugInfo) {
	d = &DebugInfo{ID: id}
	defer func() {
		if r := recover(); r != nil {
			if pe, ok := r.(*parseError); ok {
				d.warn("malformed debug info: %s", pe.msg)
				return
			}
			panic(r)
		}
	}()
	if !f.IsValidEntity(id) {
		d.warn("debug info offset 0x%x out of range", id)
		return d
	}
	r := &reader{data: f.Data[:f.Header.FileSize], off: id}
	d.LineStart = int32(r.uleb())
	numParams := r.uleb()
	if numParams > maxDebugParams || numParams > r.remaining() {
		d.warn("parameter count %d out of range", numParams)
		return d
	}
	if numParams > 0 {
		d.Params = make([]string, 0, numParams)
	}
	for range numParams {
		d.Params = append(d.Params, f.debugString(r.uleb()))
	}
	cpSize := r.uleb()
	if cpSize > r.remaining() {
		d.warn("constant pool size %d out of range", cpSize)
		return d
	}
	constantPool := r.bytes(cpSize)
	d.LineNumberProgramIndex = r.uleb()
	off, ok := f.resolveLineNumberProgram(d.LineNumberProgramIndex)
	if !ok {
		d.warn("line number program index %d out of range", d.LineNumberProgramIndex)
		return d
	}
	f.decodeLineNumberProgram(d, off, constantPool)
	return d
}

// lineProgramState is the mutable state of one line-number program, mirroring
// LineProgramState in line_number_program.h. The constant pool is consumed
// sequentially, not by index.
type lineProgramState struct {
	pc   uint32
	line int32
	cp   *reader
}

// decodeLineNumberProgram decodes the opcode stream at off. Decoding stops at
// END_SEQUENCE, at the end of the file, or when the opcode/constant-pool budget
// is exhausted; unsupported opcodes are skipped with a warning.
func (f *File) decodeLineNumberProgram(d *DebugInfo, off uint32, constantPool []byte) {
	if !f.IsValidEntity(off) || off >= f.Header.FileSize {
		d.warn("line number program offset 0x%x out of range", off)
		return
	}
	prog := &reader{data: f.Data[:f.Header.FileSize], off: off}
	st := &lineProgramState{line: d.LineStart, cp: &reader{data: constantPool}}
	d.Lines = append(d.Lines, LineEntry{PC: 0, Line: d.LineStart})

	for ops := 0; prog.remaining() > 0; ops++ {
		if ops >= maxLineProgramOps {
			d.warn("line number program exceeds %d opcodes", maxLineProgramOps)
			return
		}
		op := prog.u8()
		if op == opEndSequence {
			break
		}
		switch op {
		case opAdvancePC:
			st.pc += st.cp.uleb()
		case opAdvanceLine:
			st.line += st.cp.sleb()
		case opSetFile:
			if fileOff := st.cp.uleb(); fileOff != 0 {
				if name := f.debugString(fileOff); name != "" {
					d.SourceFile = name
				}
			}
		case opSetSourceCode:
			st.cp.uleb() // source code text is not exposed
		case opSetPrologueEnd, opSetEpilogueBegin:
			// No operands and no effect on the line table.
		case opStartLocal, opStartLocalExtended:
			register := int32(prog.sleb())
			nameOff := st.cp.uleb()
			typeOff := st.cp.uleb()
			signature := ""
			if op == opStartLocalExtended {
				signature = f.debugString(st.cp.uleb())
			}
			if len(d.Locals) >= maxDebugLocals {
				d.warn("local variable table exceeds %d entries", maxDebugLocals)
				return
			}
			d.Locals = append(d.Locals, LocalVariable{
				Name:      f.debugString(nameOff),
				Type:      f.debugString(typeOff),
				Signature: signature,
				Register:  register,
				StartPC:   st.pc,
			})
		case opEndLocal:
			register := int32(prog.sleb())
			closed := false
			for i := len(d.Locals) - 1; i >= 0; i-- {
				if d.Locals[i].Register == register {
					d.Locals[i].EndPC = st.pc
					closed = true
					break
				}
			}
			if !closed {
				d.warn("end local for unknown register %d", register)
			}
		case opRestartLocal:
			register := prog.sleb()
			d.warn("unsupported restart local opcode for register %d", register)
		case opSetColumn:
			st.cp.uleb() // column table is not exposed
		default:
			adjust := int(op) - lineOpcodeBase
			st.pc += uint32(adjust / lineRange)
			st.line += int32(adjust%lineRange) + lineBase
			d.Lines = append(d.Lines, LineEntry{PC: st.pc, Line: st.line})
		}
	}

	// Open locals run to the end of the program, like ProcessVars in debug_info_extractor.cpp.
	for i := range d.Locals {
		if d.Locals[i].EndPC == 0 {
			d.Locals[i].EndPC = st.pc
		}
	}
}
