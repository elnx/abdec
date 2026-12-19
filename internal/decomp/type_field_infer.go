package decomp

import (
	"slices"
	"strings"

	"github.com/elnx/abdec/internal/abc"
)

// fieldInferType validates a recovered class-field spelling for use as return
// type evidence. Unknown/void spellings carry no evidence.
func fieldInferType(typ string) string {
	typ = strings.TrimSpace(typ)
	if typ == "" || typ == declAny || typ == "void" {
		return ""
	}
	if typ == declRecord {
		return typ
	}
	if !safeInferTypeSpelling(typ) {
		return ""
	}
	return typ
}

// safeInferTypeSpelling accepts only plain primitive, class and array type
// spellings, matching the declaration renderer's conservative alphabet.
func safeInferTypeSpelling(typ string) bool {
	if typ == declRecord {
		return true
	}
	base := typ
	for strings.HasSuffix(base, "[]") {
		base = strings.TrimSuffix(base, "[]")
		if base == "" {
			return false
		}
	}
	if base == declNumber || base == declString || base == declBoolean || base == declAny {
		return true
	}
	return validIdent(base) && !isReservedWord(base)
}

func methodOwnerClass(f *abc.File, m *abc.Method) *abc.Class {
	if f == nil || m == nil {
		return nil
	}
	if f.ClassByID != nil {
		if c := f.ClassByID[m.ClassID]; c != nil {
			return c
		}
	}
	for _, c := range f.Classes {
		if c == nil {
			continue
		}
		if c.ID == m.ClassID || slices.Contains(c.Methods, m) {
			return c
		}
	}
	return nil
}

// setClassFieldPlan records the recovered field plan for a class so return
// inference during rendering can use the same recovered field types that the
// field declarations emit.
func (c *methodCache) setClassFieldPlan(cls *abc.Class, plan *classFieldPlan) {
	if c == nil || cls == nil || plan == nil {
		return
	}
	if c.fieldPlans == nil {
		c.fieldPlans = map[*abc.Class]*classFieldPlan{}
	}
	c.fieldPlans[cls] = plan
	if c.methodFieldPlans == nil {
		c.methodFieldPlans = map[*abc.Method]*classFieldPlan{}
	}
	for _, m := range cls.Methods {
		if m != nil {
			c.methodFieldPlans[m] = plan
		}
	}
	c.fieldTypeCache = nil
}

// classFieldTypes returns the recovered field types visible on the method's
// receiver class hierarchy, keyed by field name. Derived fields shadow base
// fields, matching source lookup order.
func (c *methodCache) classFieldTypes(f *abc.File, m *abc.Method) map[string]string {
	if c == nil || f == nil || m == nil {
		return nil
	}
	plan := c.methodFieldPlans[m]
	if plan == nil {
		return nil
	}
	if c.fieldTypeCache != nil {
		if types, ok := c.fieldTypeCache[plan]; ok {
			return types
		}
	}
	out := map[string]string{}
	for name, field := range plan.byName {
		if field == nil {
			continue
		}
		if typ := fieldInferType(field.typ); typ != "" {
			out[name] = typ
		}
	}
	if c.fieldTypeCache == nil {
		c.fieldTypeCache = map[*classFieldPlan]map[string]string{}
	}
	c.fieldTypeCache[plan] = out
	if len(out) == 0 {
		return nil
	}
	return out
}

// inferReturnWithFieldTypes re-evaluates a method's return join with the
// recovered class field types available. Declaration types were inferred
// before class fields were planned, so this pass only adds field-backed
// evidence for expressions that were previously unknown.
func inferReturnWithFieldTypes(f *abc.File, m *abc.Method, cache *methodCache, mt methodTypes) string {
	if f == nil || m == nil || cache == nil {
		return ""
	}
	fields := cache.classFieldTypes(f, m)
	if len(fields) == 0 {
		return ""
	}
	e := cache.get(f, m)
	if e == nil || e.res == nil {
		return ""
	}
	c := &typeInfer{f: f, m: m, decls: mt.Decls, types: mt.Types, fieldTypes: fields}
	return c.inferMethodReturnType(e.normalizedStmts(f, m, cache))
}
