package decomp

import (
	"strconv"
	"strings"

	"github.com/elnx/abdec/internal/abc"
)

// Declaration-type lattice.
//
// Inference is deliberately narrow: a declaration gets one exact, printable
// type spelling or nothing. There are no unions, no guessed casts and no
// structural guesses. The lattice join therefore keeps a type only when both
// alternatives carry the same spelling and degrades to unknown otherwise;
// unknown is rendered as any.
const (
	declUnknown = ""
	declAny     = "any"
	declNumber  = "number"
	declString  = "string"
	declBoolean = "boolean"
	declRecord  = "Record<string, any>"
)

// typeJoin merges two alternative types. Unknown on either side means the
// alternative cannot be proven, and differing types cannot be reconciled
// without a union type that would be a guess.
func typeJoin(a, b string) string {
	if a == declUnknown || b == declUnknown || a != b {
		return declUnknown
	}
	return a
}

// arrayElemType splits a printable array spelling into its element type.
// Nested arrays keep their full element spelling (number[][] -> number[]).
func arrayElemType(typ string) (string, bool) {
	elem, ok := strings.CutSuffix(typ, "[]")
	if !ok || elem == "" {
		return "", false
	}
	return elem, true
}

// arrayLiteralType infers an element type only when every element agrees.
// An empty or spread array has unknown contents, and any single unknown or
// disagreeing element makes the whole element type unknown.
func (c *typeInfer) arrayLiteralType(a *ArrayLit, depth int) string {
	elem := declUnknown
	seen := false
	for i, e := range a.Elems {
		if i < len(a.Spread) && a.Spread[i] {
			return declAny + "[]"
		}
		typ := c.exprType(e, depth+1)
		if !seen {
			elem, seen = typ, true
			continue
		}
		elem = typeJoin(elem, typ)
	}
	if !seen || elem == declUnknown || elem == declAny {
		return declAny + "[]"
	}
	return elem + "[]"
}

// indexReadType resolves a[index] conservatively. A proven array yields its
// element type, a string yields string, and a string literal key on a class
// typed receiver is the same evidence as a property read. Anything else,
// including any[] and Record entries, is unknown.
func (c *typeInfer) indexReadType(x *Index, depth int) string {
	obj := c.exprType(x.Obj, depth+1)
	if elem, ok := arrayElemType(obj); ok {
		if elem == declAny {
			return declUnknown
		}
		return elem
	}
	if obj == declString {
		return declString
	}
	if key, ok := stringKey(x.Idx); ok {
		if cls := c.classOf(x.Obj, depth+1); cls != nil {
			if field := c.findField(cls, key); field != nil {
				return seedType(field.TypeText)
			}
		}
	}
	return declUnknown
}

// stringKey reports the unquoted value of a string literal expression.
func stringKey(e Expr) (string, bool) {
	c, ok := e.(*Const)
	if !ok || len(c.Text) < 3 {
		return "", false
	}
	quote := c.Text[0]
	if (quote != '"' && quote != '\'' && quote != '`') || c.Text[len(c.Text)-1] != quote {
		return "", false
	}
	inner := c.Text[1 : len(c.Text)-1]
	if s, err := strconv.Unquote(c.Text); err == nil {
		inner = s
	}
	if inner == "" {
		return "", false
	}
	return inner, true
}

// propReadType resolves property reads whose type follows from the
// receiver's proven type and a fixed runtime contract: the length of an
// array or string is a number.
func (c *typeInfer) propReadType(p *Prop, depth int) string {
	if p.Name != "length" {
		return declUnknown
	}
	obj := c.exprType(p.Obj, depth+1)
	if _, ok := arrayElemType(obj); ok {
		return declNumber
	}
	if obj == declString {
		return declNumber
	}
	return declUnknown
}

// callType recognises builtin calls and fixed builtin methods. Anything else
// is unknown: a user function's result type is not in the ABC unless a
// prototype carries it, and guessing would spread wrong declarations.
func (c *typeInfer) callType(call *Call) string {
	switch callee := call.Callee.(type) {
	case *Var:
		if c.decls[callee.Name] {
			// A local with the builtin's name shadows it.
			return declUnknown
		}
		switch callee.Name {
		case "String":
			return declString
		case "Number":
			return declNumber
		case "Boolean":
			return declBoolean
		case "parseInt", "parseFloat":
			return declNumber
		case "isNaN", "isFinite":
			return declBoolean
		case "isnull", "isundefined", "istrue", "isfalse":
			// Runtime helper spellings kept for the legacy emitter.
			return declBoolean
		}
	case *Prop:
		return c.methodCallType(callee, 0)
	}
	return declUnknown
}

// methodCallType resolves methods on a receiver whose type is proven. Only
// methods with a fixed standard-library result are listed; user-defined
// methods stay unknown because the ABC does not carry their result type.
func (c *typeInfer) methodCallType(p *Prop, depth int) string {
	if obj, ok := p.Obj.(*Var); ok && !c.decls[obj.Name] {
		if obj.Name == "Math" {
			return declNumber
		}
		if obj.Name == "Array" && p.Name == "isArray" {
			return declBoolean
		}
	}
	recv := c.exprType(p.Obj, depth+1)
	if recv == declUnknown {
		return declUnknown
	}
	switch recv {
	case declString:
		return stringMethodType(p.Name)
	case declNumber:
		return numberMethodType(p.Name)
	case declBoolean:
		if p.Name == "toString" {
			return declString
		}
		return declUnknown
	}
	if elem, ok := arrayElemType(recv); ok {
		return arrayMethodType(p.Name, elem, recv)
	}
	if p.Name == "toString" {
		return declString
	}
	return declUnknown
}

func stringMethodType(name string) string {
	switch name {
	case "toString", "valueOf", "charAt", "concat", "padEnd", "padStart",
		"repeat", "replace", "replaceAll", "slice", "substring", "substr",
		"toLowerCase", "toLocaleLowerCase", "toUpperCase", "toLocaleUpperCase",
		"trim", "trimStart", "trimEnd", "trimLeft", "trimRight", "normalize":
		return declString
	case "charCodeAt", "codePointAt", "indexOf", "lastIndexOf", "localeCompare", "search":
		return declNumber
	case "includes", "startsWith", "endsWith":
		return declBoolean
	case "split":
		return declString + "[]"
	}
	return declUnknown
}

func numberMethodType(name string) string {
	switch name {
	case "toString", "toFixed", "toExponential", "toPrecision", "toLocaleString":
		return declString
	case "valueOf":
		return declNumber
	}
	return declUnknown
}

func arrayMethodType(name, elem, recv string) string {
	switch name {
	case "push", "unshift", "indexOf", "lastIndexOf":
		return declNumber
	case "join":
		return declString
	case "includes", "some", "every":
		return declBoolean
	case "slice", "splice", "concat", "reverse", "sort", "filter", "fill", "copyWithin":
		return recv
	case "pop", "shift":
		if elem == declAny {
			return declUnknown
		}
		return elem
	}
	return declUnknown
}

// Use constraints.
//
// An assignment to a typed field and a return from a method with a prototype
// return type are places where the program itself states what type a value
// must have. They are used only to invalidate evidence: a proven mismatch
// means the declaration's inferred type cannot hold where it is used, so the
// declaration degrades to unknown exactly like conflicting assignments do.
// A compatible use adds no evidence, because a value assignable to the slot
// may still be a subclass or any.

// collectUses records the expected type of every declaration value that
// flows directly into a typed field or a typed return. The expected types are
// static (field and prototype spellings), so one collection pass before the
// fixpoint is enough; c.types should hold the seeds so receivers such as
// typed arguments can resolve their fields.
func (c *typeInfer) collectUses(stmts []Stmt) {
	c.uses = make(map[string][]string)
	forEachStmt(stmts, func(s Stmt) {
		switch x := s.(type) {
		case *Assign:
			c.addUse(x.Value, c.storeTargetType(x.Target))
		case *Return:
			c.addUse(x.Value, c.returnType())
		}
	})
}

func (c *typeInfer) addUse(value Expr, expected string) {
	if expected == declUnknown {
		return
	}
	v, ok := value.(*Var)
	if !ok || !c.decls[v.Name] {
		return
	}
	c.uses[v.Name] = append(c.uses[v.Name], expected)
}

// storeTargetType returns the declared type of an assignment target: a field
// for a property or string-key index write, an element type for an array
// write, unknown otherwise.
func (c *typeInfer) storeTargetType(target Expr) string {
	switch t := target.(type) {
	case *Prop:
		return c.propType(t, 0)
	case *Index:
		return c.indexReadType(t, 0)
	}
	return declUnknown
}

func (c *typeInfer) returnType() string {
	if c.m == nil || c.m.Proto == nil {
		return declUnknown
	}
	return seedType(c.m.Proto.Return)
}

// useConflicts reports whether a proven type contradicts a recorded use.
func (c *typeInfer) useConflicts(name, typ string) bool {
	if typ == declUnknown {
		return false
	}
	for _, expected := range c.uses[name] {
		if !c.typeAssignable(typ, expected) {
			return true
		}
	}
	return false
}

// typeAssignable reports whether a value proven to have src can flow into a
// slot whose expected type is dst. Unknown and any types are compatible with
// everything; only a proven mismatch is reported, so use constraints can
// only remove evidence.
func (c *typeInfer) typeAssignable(src, dst string) bool {
	if src == declUnknown || dst == declUnknown || src == declAny || dst == declAny || src == dst {
		return true
	}
	if se, ok := arrayElemType(src); ok {
		de, ok := arrayElemType(dst)
		if !ok {
			return false
		}
		return c.typeAssignable(se, de)
	}
	if _, ok := arrayElemType(dst); ok {
		return false
	}
	if isPrimitiveDeclType(src) || isPrimitiveDeclType(dst) {
		// Both are primitive spellings; equality was already handled, so
		// there is no implicit conversion left that ArkTS accepts.
		return false
	}
	if c.f == nil {
		return true
	}
	srcCls := classByName(c.f, src)
	dstCls := classByName(c.f, dst)
	if srcCls == nil || dstCls == nil {
		// One side names no class in this file; the relationship cannot be
		// proven either way.
		return true
	}
	return c.classAssignable(srcCls, dstCls)
}

// classAssignable reports whether src is dst or a subclass of dst.
func (c *typeInfer) classAssignable(src, dst *abc.Class) bool {
	seen := make(map[*abc.Class]bool, 4)
	for cls := src; cls != nil && !seen[cls]; cls = c.superClass(cls) {
		if cls == dst {
			return true
		}
		seen[cls] = true
		if len(seen) > maxTypeInferDepth*4 {
			break
		}
	}
	return false
}
