package abc

import (
	"fmt"
	"strings"
)

func (f *File) parseClasses() {
	if f.Header.NumClasses == 0 {
		return
	}
	r := &reader{data: f.Data, off: f.Header.ClassIdxOff}
	ids := make([]uint32, 0, f.Header.NumClasses)
	for range f.Header.NumClasses {
		ids = append(ids, r.u32())
	}
	for _, id := range ids {
		if !f.IsValidEntity(id) || f.IsExternal(id) {
			continue
		}
		c, err := f.parseClass(id)
		if err != nil {
			continue
		}
		f.Classes = append(f.Classes, c)
		f.ClassByID[id] = c
	}
}

func (f *File) parseClass(id uint32) (c *Class, err error) {
	defer func() {
		if r := recover(); r != nil {
			if pe, ok := r.(*parseError); ok {
				err = pe
				return
			}
			panic(r)
		}
	}()
	if existing, ok := f.ClassByID[id]; ok {
		return existing, nil
	}
	r := &reader{data: f.Data, off: id}
	c = &Class{ID: id}
	tag := r.uleb()
	nameBytes := int(tag >> 1)
	isASCII := tag&1 != 0
	if isASCII {
		c.Descriptor = string(r.bytes(uint32(nameBytes)))
		r.skip(1) // NUL terminator
	} else {
		c.Descriptor = f.readInlineMUTF8(r)
	}
	if c.Descriptor == "" {
		return nil, fmt.Errorf("abc: empty class descriptor at 0x%x", id)
	}
	c.Name = ArkTSClassName(c.Descriptor)
	if f.parsing == nil {
		f.parsing = map[uint32]*Class{}
	}
	f.parsing[id] = c
	defer delete(f.parsing, id)
	c.SuperID = r.u32()
	c.AccessFlags = r.uleb()
	numFields := r.uleb()
	numMethods := r.uleb()

	for {
		t := r.u8()
		if t == 0 {
			break
		}
		switch t {
		case 1: // interfaces
			n := r.uleb()
			if n > r.remaining()/2 {
				r.fail("interface count out of range")
			}
			for range n {
				idx := uint32(r.u16())
				if cid, ok := f.ResolveClassIndex(id, idx); ok {
					c.Interfaces = append(c.Interfaces, cid)
				}
			}
		case 2: // source language
			c.SourceLang = r.u8()
		case 3, 4, 5, 6: // annotations / type annotations
			r.skip(4)
		case 7: // source file
			c.SourceFile = f.String(r.u32())
		default:
			r.fail(fmt.Sprintf("unknown class tag 0x%x", t))
		}
	}

	for range numFields {
		if r.remaining() == 0 {
			r.fail("truncated field list")
		}
		fl, err := f.parseField(id, r)
		if err != nil {
			return nil, err
		}
		c.Fields = append(c.Fields, fl)
	}
	for range numMethods {
		if r.remaining() == 0 {
			r.fail("truncated method list")
		}
		m, err := f.parseMethod(id, r.off)
		if err != nil {
			return nil, err
		}
		// parseMethod advances a private reader; re-read the method size by
		// parsing tags through a shared cursor. parseMethod records the end in
		// Size, so advance exactly that many bytes.
		r.skip(m.Size)
		c.Methods = append(c.Methods, m)
	}
	c.Size = r.off - id
	return c, nil
}

func (f *File) readInlineMUTF8(r *reader) string {
	start := r.off
	for r.off < uint32(len(f.Data)) && f.Data[r.off] != 0 {
		r.off++
	}
	if r.off >= uint32(len(f.Data)) {
		r.fail("unterminated class descriptor")
	}
	s := decodeMUTF8(f.Data[start:r.off])
	r.off++ // NUL terminator
	return s
}

func (f *File) parseField(classID uint32, r *reader) (*Field, error) {
	start := r.off
	classIdx := uint32(r.u16())
	typeIdx := uint32(r.u16())
	nameOff := r.u32()
	af := r.uleb()
	classIDResolved, _ := f.ResolveClassIndex(classID, classIdx)
	typeID, _ := f.ResolveClassIndex(classID, typeIdx)
	fl := &Field{
		ID:          start,
		ClassID:     classIDResolved,
		TypeID:      typeID,
		TypeText:    f.fieldTypeText(typeID),
		Name:        f.String(nameOff),
		AccessFlags: af,
	}
	for {
		t := r.u8()
		if t == 0 {
			break
		}
		switch t {
		case 1: // signed integer value
			fl.Value = &FieldValue{Kind: "int", Int: int64(r.sleb())}
		case 2: // encoded value
			fl.Value = f.fieldValue(r, typeID)
		case 3, 4, 5, 6: // annotations
			r.skip(4)
		default:
			r.fail(fmt.Sprintf("unknown field tag 0x%x", t))
		}
	}
	fl.Size = r.off - start
	return fl, nil
}

func (f *File) fieldTypeText(enc uint32) string {
	// Field types use TypeId-2 as encoding. See Type::GetTypeFromFieldEncoding.
	switch enc {
	case 12:
		return "any"
	case 11:
		return "any"
	}
	if enc > 12 {
		if c := f.ClassAt(enc); c != nil {
			return ArkTSTypeName(c.Descriptor)
		}
		return "any"
	}
	return TypeName(enc + 2)
}

func (f *File) fieldValue(r *reader, typeID uint32) *FieldValue {
	if typeID == 11 || typeID > 12 {
		v := r.u32()
		if c := f.ClassAt(typeID); c != nil && strings.HasSuffix(c.Descriptor, "String;") {
			return &FieldValue{Kind: "string", Str: f.String(v)}
		}
		return &FieldValue{Kind: "offset", Uint: uint64(v)}
	}
	typ := typeID + 2
	switch typ {
	case 9: // f32
		bits := r.u32()
		return &FieldValue{Kind: "f32", Float: float64(float32FromBits(uint64(bits)))}
	case 10, 11, 12: // f64, i64, u64
		off := r.u32()
		if !f.IsValidEntity(off) {
			return &FieldValue{Kind: "offset", Uint: uint64(off)}
		}
		rr := &reader{data: f.Data, off: off}
		v := rr.u64()
		switch typ {
		case 10:
			return &FieldValue{Kind: "f64", Float: float64FromBits(v)}
		case 11:
			return &FieldValue{Kind: "i64", Int: int64(v)}
		default:
			return &FieldValue{Kind: "u64", Uint: v}
		}
	default:
		v := r.u32()
		if typ == 2 {
			return &FieldValue{Kind: "bool", Bool: v != 0}
		}
		return &FieldValue{Kind: "u32", Uint: uint64(v)}
	}
}

func (f *File) parseMethod(classID uint32, id uint32) (m *Method, err error) {
	defer func() {
		if r := recover(); r != nil {
			if pe, ok := r.(*parseError); ok {
				err = pe
				return
			}
			panic(r)
		}
	}()
	if existing, ok := f.MethodByID[id]; ok && existing.Name != "" {
		return existing, nil
	}
	if !f.IsValidEntity(id) {
		return nil, fmt.Errorf("abc: invalid method id 0x%x", id)
	}
	r := &reader{data: f.Data, off: id}
	start := r.off
	classIdx := uint32(r.u16())
	protoIdx := uint32(r.u16())
	nameOff := r.u32()
	af := r.uleb()
	m = &Method{
		ID:          id,
		ProtoID:     invalidIndex16,
		Name:        f.String(nameOff),
		AccessFlags: af,
	}
	if cid, ok := f.ResolveClassIndex(id, classIdx); ok {
		m.ClassID = cid
	} else {
		m.ClassID = classID
	}
	if protoIdx != invalidIndex16 {
		if pid, ok := f.ResolveProtoIndex(id, protoIdx); ok {
			m.ProtoID = pid
		}
	}
	var codeID uint32
	for {
		t := r.u8()
		if t == 0 {
			break
		}
		switch t {
		case 1:
			codeID = r.u32()
		case 2:
			m.SourceLang = r.u8()
		case 3, 6, 8, 9: // one annotation id per tag occurrence
			r.skip(4)
		case 4, 5, 7: // runtime param annotation / debug info / param annotation
			v := r.u32()
			if t == 5 {
				m.DebugInfoID = v
			}
		default:
			r.fail(fmt.Sprintf("unknown method tag 0x%x", t))
		}
	}
	m.Size = r.off - start
	if codeID != 0 && f.IsValidEntity(codeID) {
		m.Code = f.parseCode(codeID, id)
	}
	if m.ProtoID != invalidIndex16 && f.IsValidEntity(m.ProtoID) {
		m.Proto = f.parseProto(m.ProtoID)
	}
	if m.DebugInfoID != 0 {
		m.DebugInfo = f.parseDebugInfo(m.DebugInfoID)
	}
	return m, nil
}

func (f *File) parseCode(id uint32, methodID uint32) (c *Code) {
	defer func() {
		if r := recover(); r != nil {
			if _, ok := r.(*parseError); ok {
				c = nil
				return
			}
			panic(r)
		}
	}()
	r := &reader{data: f.Data, off: id}
	c = &Code{Offset: id}
	c.NumVRegs = r.uleb()
	c.NumArgs = r.uleb()
	c.CodeSize = r.uleb()
	tries := r.uleb()
	c.Bytes = r.bytes(c.CodeSize)
	for range tries {
		tb := TryBlock{}
		tb.StartPC = r.uleb()
		tb.Length = r.uleb()
		n := r.uleb()
		if n > 1_000_000 {
			r.fail("too many catch blocks")
		}
		for range n {
			cb := CatchBlock{}
			typeIdx := r.uleb()
			if typeIdx > 0 {
				cb.TypeID, _ = f.ResolveClassIndex(methodID, typeIdx-1)
			}
			cb.HandlerPC = r.uleb()
			cb.CodeSize = r.uleb()
			tb.Catches = append(tb.Catches, cb)
		}
		c.TryBlocks = append(c.TryBlocks, tb)
	}
	return c
}

func (f *File) parseProto(id uint32) (p *Proto) {
	defer func() {
		if r := recover(); r != nil {
			if _, ok := r.(*parseError); ok {
				p = nil
				return
			}
			panic(r)
		}
	}()
	r := &reader{data: f.Data, off: id}
	var types []uint32
	var refCount int
	v := uint32(r.u16())
	elem := 0
	for v != 0 {
		shift := uint((elem % 4) * 4)
		t := (v >> shift) & 0xf
		if t == 0 {
			break
		}
		types = append(types, t)
		if t >= 13 {
			refCount++
		}
		elem++
		if elem%4 == 0 {
			v = uint32(r.u16())
		}
	}
	_ = refCount
	var refs []string
	for _, t := range types {
		if t < 13 {
			refs = append(refs, "")
			continue
		}
		idx := uint32(r.u16())
		name := "any"
		if cid, ok := f.ResolveClassIndex(id, idx); ok {
			if c := f.ClassAt(cid); c != nil {
				name = ArkTSTypeName(c.Descriptor)
			} else {
				name = fmt.Sprintf("any /* class@0x%x */", cid)
			}
		}
		refs = append(refs, name)
	}
	p = &Proto{Raw: id}
	if len(types) == 0 {
		p.Return = "any"
		return p
	}
	p.Return = protoTypeName(types[0], refs[0])
	for i := 1; i < len(types); i++ {
		p.Params = append(p.Params, protoTypeName(types[i], refs[i]))
	}
	return p
}

func protoTypeName(t uint32, ref string) string {
	if t >= 13 {
		return ref
	}
	return TypeName(t)
}

// TypeName maps an ABC TypeId to an ArkTS spelling.
func TypeName(id uint32) string {
	switch id {
	case 1:
		return "void"
	case 2:
		return "boolean"
	case 3, 4, 5, 6, 7, 8, 9, 10, 11, 12:
		return "number"
	case 13:
		return "any"
	case 14:
		return "any"
	default:
		return "any"
	}
}

// ArkTSClassName extracts the source-level class name from a JVM-style
// descriptor such as Lcom/example/Foo;.
func ArkTSClassName(desc string) string {
	d := strings.Trim(strings.TrimSuffix(strings.TrimPrefix(desc, "L"), ";"), "&")
	if i := strings.LastIndexByte(d, '/'); i >= 0 {
		d = d[i+1:]
	}
	if d == "" {
		return "Anonymous"
	}
	// Generic instantiations look like Foo<bar.Baz>; keep the base name.
	if i := strings.IndexByte(d, '<'); i > 0 {
		d = d[:i]
	}
	return sanitizeIdent(d)
}

// ArkTSTypeName maps a descriptor or class name to a type spelling.
func ArkTSTypeName(desc string) string {
	if desc == "" {
		return "any"
	}
	if desc[0] == '[' {
		return ArkTSTypeName(desc[1:]) + "[]"
	}
	switch desc[0] {
	case 'L':
		return ArkTSClassName(desc)
	case 'Z':
		return "boolean"
	case 'B', 'S', 'I', 'J', 'F', 'D', 'C':
		return "number"
	case 'V':
		return "void"
	default:
		return sanitizeIdent(desc)
	}
}

func sanitizeIdent(s string) string {
	var b strings.Builder
	for i, r := range s {
		ok := r == '_' || r == '$' || r >= 'a' && r <= 'z' || r >= 'A' && r <= 'Z' || r >= '0' && r <= '9'
		if ok && !(i == 0 && r >= '0' && r <= '9') {
			b.WriteRune(r)
		} else {
			b.WriteByte('_')
		}
	}
	if b.Len() == 0 {
		return "Anonymous"
	}
	return b.String()
}
