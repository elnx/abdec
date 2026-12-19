// Package abc implements a reader for the ArkCompiler bytecode (ABC) file
// format used by OpenHarmony ArkTS applications.
package abc

import (
	"encoding/binary"
	"fmt"
	"strings"
	"sync"
)

const (
	headerSize     = 0x3c
	magicSize      = 8
	invalidOffset  = 0xffffffff
	invalidIndex16 = 0xffff
	fileTypeOffset = 1
	fileTypeStatic = 1
	accStatic      = 0x0008
	accPublic      = 0x0001
	accPrivate     = 0x0002
	accProtected   = 0x0004
	accAbstract    = 0x0400
	accNative      = 0x0100
	accConstructor = 0x10000
	accSynthetic   = 0x1000
	accAnnotation  = 0x2000
	accInterface   = 0x0200
	accEnum        = 0x4000
)

// Header is the on-disk ABC file header.
type Header struct {
	Magic            [8]byte
	Checksum         uint32
	Version          [4]byte
	FileSize         uint32
	ForeignOff       uint32
	ForeignSize      uint32
	NumClasses       uint32
	ClassIdxOff      uint32
	NumLNP           uint32
	LNPIdxOff        uint32
	NumLiteralArrays uint32
	LiteralArrayOff  uint32
	NumIndexes       uint32
	IndexSectionOff  uint32
}

// VersionString renders the four version bytes, e.g. "24.0.0.0".
func (h Header) VersionString() string {
	return fmt.Sprintf("%d.%d.%d.%d", h.Version[0], h.Version[1], h.Version[2], h.Version[3])
}

// IsStatic reports whether this is a statically-typed libarkfile, whose format
// differs from the dynamic ArkTS ABC format.
func (h Header) IsStatic() bool {
	if h.Version[fileTypeOffset]&fileTypeStatic != 0 {
		return true
	}
	// Legacy static files used version 0.0.0.6.
	return h.Version == [4]byte{0, 0, 0, 6}
}

// IndexHeader describes one index-section entry: the entity range it applies
// to and the four 16-bit index arrays it owns.
type IndexHeader struct {
	Start         uint32
	End           uint32
	ClassIdxSize  uint32
	ClassIdxOff   uint32
	MethodIdxSize uint32
	MethodIdxOff  uint32
	FieldIdxSize  uint32
	FieldIdxOff   uint32
	ProtoIdxSize  uint32
	ProtoIdxOff   uint32
}

// TryBlock is an exception table entry.
type TryBlock struct {
	StartPC uint32
	Length  uint32
	Catches []CatchBlock
}

// CatchBlock is one catch handler of a TryBlock.
type CatchBlock struct {
	TypeID    uint32
	HandlerPC uint32
	CodeSize  uint32
}

// Code is a decoded code item.
type Code struct {
	NumVRegs  uint32
	NumArgs   uint32
	CodeSize  uint32
	Offset    uint32
	Bytes     []byte
	TryBlocks []TryBlock
}

// Proto is a method prototype. Modern ArkTS files reserve but do not store
// prototypes, in which case Proto is nil.
type Proto struct {
	Raw    uint32
	Return string
	Params []string
}

// Field is a class field.
type Field struct {
	ID          uint32
	ClassID     uint32
	TypeID      uint32
	TypeText    string
	Name        string
	AccessFlags uint32
	Value       *FieldValue
	Size        uint32
}

// FieldValue is a decoded constant field value.
type FieldValue struct {
	Kind  string // int, u32, f32, f64, i64, u64, string, bool
	Int   int64
	Uint  uint64
	Float float64
	Str   string
	Bool  bool
}

// Method is a class method.
type Method struct {
	ID          uint32
	ClassID     uint32
	ProtoID     uint32
	Name        string
	AccessFlags uint32
	SourceLang  uint8
	DebugInfoID uint32
	DebugInfo   *DebugInfo
	Code        *Code
	Proto       *Proto
	External    bool
	Size        uint32
}

// Class is a record in the ABC file.
type Class struct {
	ID          uint32
	Descriptor  string
	Name        string
	SuperID     uint32
	AccessFlags uint32
	Interfaces  []uint32
	SourceLang  uint8
	SourceFile  string
	Fields      []*Field
	Methods     []*Method
	Size        uint32
}

// IsStatic reports whether the method is static.
func (m *Method) IsStatic() bool { return m.AccessFlags&accStatic != 0 }

// IsPublic reports whether the method is public.
func (m *Method) IsPublic() bool { return m.AccessFlags&accPublic != 0 }

// IsConstructor reports whether the method is a constructor. Encoded ArkTS
// member names are authoritative: constructors carry "=#", while ordinary
// compiler-generated members such as "#~@6>#init" can also set
// ACC_CONSTRUCTOR in some records. The access flag is only a fallback for
// plain (unencoded) method names, and "<ctor>"/"constructor" names keep their
// historical handling in the decompiler.
func (m *Method) IsConstructor() bool {
	name := m.Name
	if strings.Contains(name, "=#") {
		return true
	}
	if strings.HasPrefix(name, "#") {
		return false
	}
	return m.AccessFlags&accConstructor != 0
}

// File is a parsed ABC file. Data is retained because code, literal arrays and
// strings are lazily decoded from it.
type File struct {
	Data         []byte
	Header       Header
	IndexHeaders []IndexHeader
	Classes      []*Class
	ClassByID    map[uint32]*Class
	MethodByID   map[uint32]*Method

	// Frozen is set after Open finishes parsing all classes. In frozen mode
	// ClassAt only serves cache hits; MethodAt may still parse a rare method
	// referenced only from bytecode, guarded by parseMu.
	Frozen  bool
	parseMu sync.RWMutex
	// frozenMethods is an immutable lookup table of all methods parsed by
	// Open. MethodAt reads it without locking; lazily parsed methods that were
	// absent at Open fall back to MethodByID under parseMu.
	frozenMethods map[uint32]*Method

	strings     sync.Map // map[uint32]string
	literals    sync.Map // map[uint32][]LiteralValue
	literalErr  sync.Map // map[uint32]error
	moduleCache sync.Map // map[uint32]*ModuleData

	// parsing holds classes whose parseClass call is still on the stack. Field
	// types may refer back to such a class, including the class itself, so
	// ClassAt returns the partial class instead of parsing it again. Only used
	// before Frozen is set, while Open is single-threaded.
	parsing map[uint32]*Class
}

// Open parses an ABC file from memory.
func Open(data []byte) (f *File, err error) {
	defer func() {
		if r := recover(); r != nil {
			if pe, ok := r.(*parseError); ok {
				err = pe
				return
			}
			panic(r)
		}
	}()
	if len(data) < headerSize {
		return nil, fmt.Errorf("abc: file too small (%d bytes)", len(data))
	}
	f = &File{
		Data:       data,
		ClassByID:  make(map[uint32]*Class),
		MethodByID: make(map[uint32]*Method),
	}
	f.parseHeader()
	if err := f.validate(); err != nil {
		return nil, err
	}
	f.parseIndexHeaders()
	f.parseClasses()
	f.indexParsedMethods()
	f.Frozen = true
	return f, nil
}

// indexParsedMethods registers eagerly parsed class methods for ID lookup and
// builds the immutable frozen snapshot. Classes and their methods are shared,
// so code referencing a method by entity ID receives the same definition
// without reparsing it under parseMu.
func (f *File) indexParsedMethods() {
	frozen := make(map[uint32]*Method, len(f.MethodByID))
	for _, c := range f.Classes {
		if c == nil {
			continue
		}
		for _, m := range c.Methods {
			if m == nil || m.ID == 0 {
				continue
			}
			if _, exists := frozen[m.ID]; !exists {
				frozen[m.ID] = m
			}
			if _, exists := f.MethodByID[m.ID]; !exists {
				f.MethodByID[m.ID] = m
			}
		}
	}
	f.frozenMethods = frozen
}

func (f *File) parseHeader() {
	r := &reader{data: f.Data}
	copy(f.Header.Magic[:], r.bytes(magicSize))
	f.Header.Checksum = r.u32()
	copy(f.Header.Version[:], r.bytes(4))
	f.Header.FileSize = r.u32()
	f.Header.ForeignOff = r.u32()
	f.Header.ForeignSize = r.u32()
	f.Header.NumClasses = r.u32()
	f.Header.ClassIdxOff = r.u32()
	f.Header.NumLNP = r.u32()
	f.Header.LNPIdxOff = r.u32()
	f.Header.NumLiteralArrays = r.u32()
	f.Header.LiteralArrayOff = r.u32()
	f.Header.NumIndexes = r.u32()
	f.Header.IndexSectionOff = r.u32()
}

func (f *File) validate() error {
	h := &f.Header
	if string(h.Magic[:5]) != "PANDA" {
		return fmt.Errorf("abc: invalid magic %q", h.Magic)
	}
	if h.IsStatic() {
		return fmt.Errorf("abc: static libarkfile (version %s) is not supported", h.VersionString())
	}
	if h.FileSize < headerSize || uint64(h.FileSize) > uint64(len(f.Data)) {
		return fmt.Errorf("abc: bad file size %d (have %d)", h.FileSize, len(f.Data))
	}
	if h.NumClasses > 0 && uint64(h.ClassIdxOff)+uint64(h.NumClasses)*4 > uint64(h.FileSize) {
		return fmt.Errorf("abc: class index out of range")
	}
	if h.NumIndexes > 0 && uint64(h.IndexSectionOff)+uint64(h.NumIndexes)*40 > uint64(h.FileSize) {
		return fmt.Errorf("abc: index section out of range")
	}
	return nil
}

func (f *File) parseIndexHeaders() {
	r := &reader{data: f.Data, off: f.Header.IndexSectionOff}
	for i := uint32(0); i < f.Header.NumIndexes; i++ {
		var h IndexHeader
		h.Start = r.u32()
		h.End = r.u32()
		h.ClassIdxSize = r.u32()
		h.ClassIdxOff = r.u32()
		h.MethodIdxSize = r.u32()
		h.MethodIdxOff = r.u32()
		h.FieldIdxSize = r.u32()
		h.FieldIdxOff = r.u32()
		h.ProtoIdxSize = r.u32()
		h.ProtoIdxOff = r.u32()
		f.IndexHeaders = append(f.IndexHeaders, h)
	}
}

// indexHeaderFor returns the index header covering an entity id.
func (f *File) indexHeaderFor(id uint32) *IndexHeader {
	for i := range f.IndexHeaders {
		if f.IndexHeaders[i].Start <= id && id < f.IndexHeaders[i].End {
			return &f.IndexHeaders[i]
		}
	}
	// Some producers emit entities slightly outside [start,end); fall back to
	// the only header when there is exactly one.
	if len(f.IndexHeaders) == 1 {
		return &f.IndexHeaders[0]
	}
	return nil
}

func (f *File) indexValue(off, size uint32, id, idx uint32) (uint32, bool) {
	if off == invalidOffset || size == invalidOffset || idx >= size {
		return 0, false
	}
	at := off + idx*4
	if uint64(at)+4 > uint64(f.Header.FileSize) {
		return 0, false
	}
	return binary.LittleEndian.Uint32(f.Data[at:]), true
}

// ResolveClassIndex resolves a 16-bit class index belonging to id.
func (f *File) ResolveClassIndex(id uint32, idx uint32) (uint32, bool) {
	h := f.indexHeaderFor(id)
	if h == nil {
		return 0, false
	}
	return f.indexValue(h.ClassIdxOff, h.ClassIdxSize, id, idx)
}

// ResolveMethodIndex resolves a 16-bit method index belonging to id.
func (f *File) ResolveMethodIndex(id uint32, idx uint32) (uint32, bool) {
	h := f.indexHeaderFor(id)
	if h == nil {
		return 0, false
	}
	return f.indexValue(h.MethodIdxOff, h.MethodIdxSize, id, idx)
}

// ResolveOffsetByIndex resolves a 16-bit id operand in bytecode. All id
// operand kinds share the method index table.
func (f *File) ResolveOffsetByIndex(id uint32, idx uint32) (uint32, bool) {
	return f.ResolveMethodIndex(id, idx)
}

// ResolveProtoIndex resolves a 16-bit proto index belonging to id.
func (f *File) ResolveProtoIndex(id uint32, idx uint32) (uint32, bool) {
	h := f.indexHeaderFor(id)
	if h == nil {
		return 0, false
	}
	return f.indexValue(h.ProtoIdxOff, h.ProtoIdxSize, id, idx)
}

// IsValidEntity reports whether off looks like a valid in-file entity offset.
func (f *File) IsValidEntity(off uint32) bool {
	return off > headerSize && off < f.Header.FileSize
}

// IsExternal reports whether off belongs to the foreign section.
func (f *File) IsExternal(off uint32) bool {
	begin := f.Header.ForeignOff
	end := begin + f.Header.ForeignSize
	return f.Header.ForeignSize != 0 && off >= begin && off < end
}

// String returns the string stored at an entity offset.
func (f *File) String(off uint32) string {
	if v, ok := f.strings.Load(off); ok {
		return v.(string)
	}
	s, err := f.readString(off)
	if err != nil {
		s = fmt.Sprintf("<string@0x%x>", off)
	}
	f.strings.Store(off, s)
	return s
}

func (f *File) readString(off uint32) (s string, err error) {
	defer func() {
		if r := recover(); r != nil {
			if pe, ok := r.(*parseError); ok {
				err = pe
				return
			}
			panic(r)
		}
	}()
	if !f.IsValidEntity(off) {
		return "", fmt.Errorf("abc: invalid string offset 0x%x", off)
	}
	r := &reader{data: f.Data, off: off}
	tag := r.uleb()
	length := tag >> 1
	isASCII := tag&1 != 0
	start := r.off
	if isASCII {
		r.need(length)
		return string(f.Data[start : start+length]), nil
	}
	// Non-ASCII strings use modified UTF-8 and are NUL terminated. The UTF-16
	// length is a hint only; scan to the terminator like Mutf8Size does.
	end := start
	for end < f.Header.FileSize && f.Data[end] != 0 {
		end++
	}
	if end >= f.Header.FileSize {
		return "", fmt.Errorf("abc: unterminated string at 0x%x", off)
	}
	return decodeMUTF8(f.Data[start:end]), nil
}

// Literal arrays --------------------------------------------------------------

// LiteralTag is the tag byte of a literal-array element.
type LiteralTag uint8

const (
	LitValue        LiteralTag = 0x00
	LitBool         LiteralTag = 0x01
	LitInt          LiteralTag = 0x02
	LitFloat        LiteralTag = 0x03
	LitDouble       LiteralTag = 0x04
	LitString       LiteralTag = 0x05
	LitMethod       LiteralTag = 0x06
	LitGenerator    LiteralTag = 0x07
	LitAccessor     LiteralTag = 0x08
	LitMethodAff    LiteralTag = 0x09
	LitArrayBase    LiteralTag = 0x0a
	LitArrayLast    LiteralTag = 0x15
	LitAsyncGen     LiteralTag = 0x16
	LitBufferIndex  LiteralTag = 0x17
	LitLiteralArray LiteralTag = 0x18
	LitBuiltinType  LiteralTag = 0x19
	LitGetter       LiteralTag = 0x1a
	LitSetter       LiteralTag = 0x1b
	LitETSImpl      LiteralTag = 0x1c
	LitNull         LiteralTag = 0xff
)

// LiteralValue is one decoded literal-array element. Depending on Tag, U, S or
// Sub is meaningful.
type LiteralValue struct {
	Tag LiteralTag
	U   uint64
	S   string
	Sub []LiteralValue
	Raw []byte
}

// ParseLiteralArray decodes a literal array at off. Results are cached.
func (f *File) ParseLiteralArray(off uint32) (vals []LiteralValue, err error) {
	if v, ok := f.literals.Load(off); ok {
		return v.([]LiteralValue), nil
	}
	if e, ok := f.literalErr.Load(off); ok {
		return nil, e.(error)
	}
	defer func() {
		if r := recover(); r != nil {
			if pe, ok := r.(*parseError); ok {
				err = pe
				f.literalErr.Store(off, pe)
				return
			}
			panic(r)
		}
	}()
	vals, err = f.parseLiteralArray(off, 0)
	if err != nil {
		f.literalErr.Store(off, err)
		return nil, err
	}
	f.literals.Store(off, vals)
	return vals, nil
}

func (f *File) parseLiteralArray(off uint32, depth int) ([]LiteralValue, error) {
	if depth > 32 {
		return nil, fmt.Errorf("abc: literal array nesting too deep at 0x%x", off)
	}
	if !f.IsValidEntity(off) {
		return nil, fmt.Errorf("abc: invalid literal array offset 0x%x", off)
	}
	r := &reader{data: f.Data, off: off}
	count := r.u32()
	if count > 1_000_000 {
		return nil, fmt.Errorf("abc: literal array too large at 0x%x", off)
	}
	out := make([]LiteralValue, 0, count/2)
	for i := uint32(0); i < count; i += 2 {
		tag := LiteralTag(r.u8())
		var v LiteralValue
		v.Tag = tag
		switch tag {
		case LitBool, LitAccessor, LitBuiltinType, LitNull:
			v.U = uint64(r.u8())
		case LitInt, LitFloat, LitString, LitMethod, LitGenerator,
			LitAsyncGen, LitBufferIndex, LitLiteralArray, LitGetter, LitSetter, LitETSImpl:
			v.U = uint64(r.u32())
		case LitDouble, LitMethodAff:
			if tag == LitDouble {
				v.U = r.u64()
			} else {
				v.U = uint64(r.u16())
			}
		case LitValue:
			v.U = uint64(r.u8())
		case LitArrayBase, LitArrayBase + 1, LitArrayBase + 2, LitArrayBase + 3,
			LitArrayBase + 4, LitArrayBase + 5, LitArrayBase + 6, LitArrayBase + 7,
			LitArrayBase + 8, LitArrayBase + 9, LitArrayBase + 10, LitArrayBase + 11:
			// A typed array item; the remaining data is an entity that needs a
			// different accessor. Preserve it verbatim.
			v.U = uint64(r.u32())
			out = append(out, v)
			return out, nil
		default:
			return nil, fmt.Errorf("abc: unknown literal tag 0x%x at 0x%x", tag, r.off-1)
		}
		switch tag {
		case LitString:
			v.S = f.String(uint32(v.U))
		case LitLiteralArray:
			if depth < 32 {
				if sub, err := f.parseLiteralArray(uint32(v.U), depth+1); err == nil {
					v.Sub = sub
				}
			}
		}
		out = append(out, v)
	}
	if len(out) != int(count/2) {
		return nil, fmt.Errorf("abc: literal array count mismatch at 0x%x", off)
	}
	return out, nil
}

// MethodAt returns a method by entity id, parsing it on demand. This also
// covers method ids encountered only in bytecode operands.
func (f *File) MethodAt(id uint32) *Method {
	if !f.Frozen {
		if m, ok := f.MethodByID[id]; ok {
			return m
		}
	} else {
		if m := f.frozenMethods[id]; m != nil {
			return m
		}
		f.parseMu.RLock()
		m, ok := f.MethodByID[id]
		f.parseMu.RUnlock()
		if ok {
			return m
		}
	}
	if !f.IsValidEntity(id) || f.IsExternal(id) {
		return nil
	}
	if !f.Frozen {
		m, err := f.parseMethod(0, id)
		if err != nil {
			return nil
		}
		f.MethodByID[id] = m
		return m
	}
	f.parseMu.Lock()
	defer f.parseMu.Unlock()
	if m, ok := f.MethodByID[id]; ok {
		return m
	}
	m, err := f.parseMethod(0, id)
	if err != nil {
		return nil
	}
	f.MethodByID[id] = m
	return m
}

// ClassAt returns a class by entity id, parsing it on demand.
func (f *File) ClassAt(id uint32) *Class {
	if c, ok := f.ClassByID[id]; ok {
		return c
	}
	if c, ok := f.parsing[id]; ok {
		return c
	}
	if f.Frozen || !f.IsValidEntity(id) || f.IsExternal(id) {
		return nil
	}
	c, err := f.parseClass(id)
	if err != nil {
		return nil
	}
	f.ClassByID[id] = c
	return c
}
