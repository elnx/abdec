package decomp

import (
	"github.com/elnx/abdec/internal/abc"
	"github.com/elnx/abdec/internal/isa"
)

// This file defines the late-bound declaration references carried by the value
// IR. A reference is resolved to a source name only at code generation, when
// the owning dctx (and its class-level method-name cache) is available. That
// keeps a reference and the definition it points at on the same name map even
// when the two are parsed as different *abc.Method values.
//
// Field references are represented too, but the acyclic lifter does not create
// them: ldobjbyname/stobjbyname carry only a dynamic string and the receiver's
// static type is unknown, so attaching a field entity would be a guess. Such
// accesses keep their string name on the instruction. Only metadata that proves
// the field (a *abc.Field) may build an irEntityField; callers that later gain
// that metadata can use irFieldEntity.

// irEntityKind identifies the declaration an IR reference names.
type irEntityKind uint8

const (
	irEntityNone irEntityKind = iota
	irEntityMethod
	irEntityField
	irEntityClass
)

// irEntity is one declaration reference. Exactly one of the typed pointers is
// set when the entity was resolved; name is the source-level fallback used when
// the record is missing from the parsed file (a rare external or unresolved
// entity).
type irEntity struct {
	kind   irEntityKind
	method *abc.Method
	field  *abc.Field
	class  *abc.Class
	name   string
}

// irMethodEntity builds a method reference. A nil method is allowed for a
// fallback entity; irEntityName then uses name.
func irMethodEntity(m *abc.Method) *irEntity {
	return &irEntity{kind: irEntityMethod, method: m}
}

// irFieldEntity builds a field reference. The lifter currently only uses it
// when field metadata is available; see the file comment.
func irFieldEntity(f *abc.Field) *irEntity {
	return &irEntity{kind: irEntityField, field: f}
}

// irClassEntity builds a class reference. name is the source-level fallback
// used when no parsed *abc.Class matches the class literal.
func irClassEntity(c *abc.Class, name string) *irEntity {
	return &irEntity{kind: irEntityClass, class: c, name: name}
}

// irMethodEntityFor resolves the method operand of a definefunc/definemethod
// instruction. It mirrors d.methodRef but keeps the parsed declaration instead
// of resolving a name at lift time.
func (d *dctx) irMethodEntityFor(in *isa.Inst) *irEntity {
	m := d.irMethodOperand(in)
	if m == nil {
		return nil
	}
	return irMethodEntity(m)
}

// irClassEntityFor resolves a defineclasswithbuffer class reference when the
// constructor operand proves the class. A class literal's first string is not
// trusted as a class name: ArkTS class literals list method names there (for
// example "onReceiveMessage"), so a name taken from the literal can point at a
// method instead of the class. The safe proof is a constructor whose own
// compiler suffix names the class it belongs to: sanitizeMember(m.Name) must
// equal the class name. Anonymous class definitions whose constructor belongs
// to an enclosing class fail that check and fall back to the method entity,
// matching the legacy emitter.
func (d *dctx) irClassEntityFor(in *isa.Inst) *irEntity {
	if d == nil || d.f == nil || in == nil {
		return nil
	}
	target := d.irMethodOperand(in)
	if target == nil || !target.IsConstructor() {
		return nil
	}
	class := d.f.ClassAt(target.ClassID)
	if class == nil || class.Name == "" {
		return nil
	}
	name := sanitizeMember(class.Name)
	if sanitizeMember(target.Name) != name {
		return nil
	}
	return irClassEntity(class, name)
}

// irMethodOperand returns the method record named by the instruction's method
// entity operand, or nil when the operand is absent or unsupported.
func (d *dctx) irMethodOperand(in *isa.Inst) *abc.Method {
	if d == nil || d.f == nil || in == nil {
		return nil
	}
	for _, v := range in.Values {
		if v.Kind != isa.ID || v.IDKind != isa.IDKindMethod {
			continue
		}
		off, ok := d.f.ResolveOffsetByIndex(d.m.ID, uint32(v.U))
		if !ok {
			return nil
		}
		return d.f.MethodAt(off)
	}
	return nil
}

// irEntityName resolves an entity to the name code generation must emit. Method
// references go through the per-dctx method-name cache so a reference always
// matches the rendered definition. Field and class names are sanitized the same
// way as their declarations. A nil or unresolved entity returns the stored
// fallback name.
func (d *dctx) irEntityName(e *irEntity) string {
	if e == nil {
		return ""
	}
	switch e.kind {
	case irEntityMethod:
		if e.method != nil {
			if d != nil {
				return d.methodRefName(e.method)
			}
			return methodRefName(nil, e.method)
		}
	case irEntityField:
		if e.field != nil && e.field.Name != "" {
			return sanitizeMember(e.field.Name)
		}
	case irEntityClass:
		if e.class != nil && e.class.Name != "" {
			return sanitizeMember(e.class.Name)
		}
	}
	return e.name
}
