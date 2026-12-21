package decomp

import (
	"maps"
	"strconv"
	"strings"
	"sync"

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
			if field, owner := c.findField(cls, key); field != nil {
				if len(c.fieldTypes) > 0 && owner != nil && owner == c.thisClass() {
					if typ := c.fieldTypes[field.Name]; typ != "" {
						return typ
					}
				}
				return fieldDeclType(field)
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
	// Fixed global constant properties are numbers regardless of receiver
	// state; local declarations with the same name shadow the builtin.
	if obj, ok := p.Obj.(*Var); ok && !c.decls[obj.Name] {
		switch obj.Name {
		case "Math":
			switch p.Name {
			case "PI", "E", "LN2", "LN10", "LOG2E", "LOG10E", "SQRT1_2", "SQRT2":
				return declNumber
			}
		case "Number":
			switch p.Name {
			case "MAX_VALUE", "MIN_VALUE", "NaN", "NEGATIVE_INFINITY",
				"POSITIVE_INFINITY", "EPSILON", "MAX_SAFE_INTEGER", "MIN_SAFE_INTEGER":
				return declNumber
			}
		}
	}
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
		case "BigInt":
			return declUnknown
		case "parseInt", "parseFloat":
			return declNumber
		case "isNaN", "isFinite":
			return declBoolean
		case "isnull", "isundefined", "istrue", "isfalse":
			// Runtime helper spellings kept for the legacy emitter.
			return declBoolean
		case "Date":
			return declString
		}
	case *Prop:
		return c.methodCallType(callee, 0)
	}
	return declUnknown
}

// staticMethodCallType resolves fixed standard-library static methods whose
// result is defined by the language runtime and cannot depend on user code.
func (c *typeInfer) staticMethodCallType(obj *Var, name string) string {
	if obj == nil || c.decls[obj.Name] {
		return declUnknown
	}
	switch obj.Name {
	case "Math":
		return declNumber
	case "Array":
		switch name {
		case "isArray":
			return declBoolean
		case "from", "of":
			return declAny + "[]"
		}
	case "Object":
		switch name {
		case "keys":
			return declString + "[]"
		case "values", "entries":
			return declAny + "[]"
		case "hasOwn", "is", "isExtensible", "isFrozen", "isSealed", "preventExtensions", "freeze", "seal":
			return declBoolean
		}
	case "JSON":
		if name == "stringify" {
			return declString
		}
	case "Number":
		switch name {
		case "isNaN", "isFinite", "isInteger", "isSafeInteger":
			return declBoolean
		case "parseInt", "parseFloat":
			return declNumber
		}
	case "String":
		switch name {
		case "fromCharCode", "fromCodePoint", "raw":
			return declString
		}
	case "Promise":
		switch name {
		case "resolve", "reject", "all", "allSettled", "race", "any", "withResolvers":
			return "Promise"
		}
	case "Date":
		switch name {
		case "now", "parse", "UTC":
			return declNumber
		}
	case "RegExp":
		if name == "escape" {
			return declString
		}
	}
	return declUnknown
}

// methodCallType resolves methods on a receiver whose type is proven. Fixed
// standard-library results come first; calls on a class receiver known in the
// file use that method's prototype return through the class hierarchy and
// implemented interfaces. Anything else stays unknown.
func (c *typeInfer) methodCallType(p *Prop, depth int) string {
	if obj, ok := p.Obj.(*Var); ok {
		if typ := c.staticMethodCallType(obj, p.Name); typ != declUnknown {
			return typ
		}
	}
	if fileHasMethodProtos(c.f) {
		if cls := c.classOf(p.Obj, depth+1); cls != nil {
			if m, _ := c.findMethod(cls, p.Name); m != nil {
				if typ := methodReturnEvidence(m); typ != declUnknown {
					return typ
				}
				// A declared method with no usable result type is not the
				// builtin contract; leave its result unknown.
				return declUnknown
			}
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
	case "Promise":
		switch p.Name {
		case "then", "catch", "finally":
			return "Promise"
		}
		return declUnknown
	case "Date":
		switch p.Name {
		case "getTime", "getFullYear", "getMonth", "getDate", "getDay",
			"getHours", "getMinutes", "getSeconds", "getMilliseconds",
			"getUTCFullYear", "getUTCMonth", "getUTCDate", "getUTCDay",
			"getUTCHours", "getUTCMinutes", "getUTCSeconds",
			"getUTCMilliseconds", "getTimezoneOffset", "valueOf":
			return declNumber
		case "toISOString", "toJSON", "toDateString", "toTimeString",
			"toUTCString", "toLocaleString", "toLocaleDateString",
			"toLocaleTimeString", "toString":
			return declString
		}
		return declUnknown
	case "RegExp":
		if p.Name == "test" {
			return declBoolean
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

// fieldDeclType resolves a class field declaration type. TypeText is primary;
// a static constant field with an encoded literal value supplies a type when
// the metadata carries only any/empty.
func fieldDeclType(field *abc.Field) string {
	if field == nil {
		return declUnknown
	}
	if typ := seedType(field.TypeText); typ != declUnknown {
		return typ
	}
	if field.Value == nil {
		return declUnknown
	}
	switch field.Value.Kind {
	case "string":
		return declString
	case "bool":
		return declBoolean
	case "int", "i64", "u32", "u64", "f32", "f64":
		return declNumber
	}
	return declUnknown
}

// methodReturnEvidence returns the sanitized prototype return type of a
// method when that metadata is present and printable. Prototypes are absent
// in modern records, so callers must treat an empty result as unknown.
func methodReturnEvidence(m *abc.Method) string {
	if m == nil || m.Proto == nil {
		return declUnknown
	}
	return seedType(m.Proto.Return)
}

// methodArgType returns the prototype type of source argument i. Prototypes
// may describe only source parameters (with hidden receiver arguments in the
// register layout) or a synthetic table that matches NumArgs directly; both
// shapes are accepted, while any other layout fails closed.
func methodArgType(m *abc.Method, i int) string {
	if m == nil || m.Proto == nil || i < 0 {
		return declUnknown
	}
	params := m.Proto.Params
	if i >= len(params) {
		return declUnknown
	}
	n := 0
	if m.Code != nil {
		n = int(m.Code.NumArgs)
	}
	hidden := hiddenArgCount(m, n)
	if hidden == 0 {
		return seedType(params[i])
	}
	if len(params) == n-hidden {
		return seedType(params[i])
	}
	return declUnknown
}

// classAt resolves a class by id without triggering lazy parsing.
func (c *typeInfer) classAt(id uint32) *abc.Class {
	if c.f == nil || id == 0 {
		return nil
	}
	if c.f.ClassByID != nil {
		if cls := c.f.ClassByID[id]; cls != nil {
			return cls
		}
	}
	for _, cls := range c.f.Classes {
		if cls != nil && cls.ID == id {
			return cls
		}
	}
	return nil
}

// methodNameMatches reports whether m renders under source method name name.
func methodNameMatches(m *abc.Method, name string) bool {
	if m == nil || name == "" {
		return false
	}
	if m.Name == name {
		return true
	}
	return methodDisplayName(m, map[string]int{}) == name
}

// typeClassMethodIndexCache holds rendered-name method indexes per class.
// findMethod used to scan every method of a class for every call site; on
// large module classes with thousands of methods that dominated type
// inference. The index is built once per class and released with the ABC.
var typeClassMethodIndexCache sync.Map // map[*abc.Class]map[string]*abc.Method

// typeClassMethodIndex maps both raw and rendered method names to the first
// matching method in record order, matching methodNameMatches semantics.
func typeClassMethodIndex(c *abc.Class) map[string]*abc.Method {
	if c == nil {
		return nil
	}
	if v, ok := typeClassMethodIndexCache.Load(c); ok {
		return v.(map[string]*abc.Method)
	}
	idx := make(map[string]*abc.Method, len(c.Methods)*2)
	used := make(map[string]int, len(c.Methods))
	for _, m := range c.Methods {
		if m == nil {
			continue
		}
		display := methodDisplayName(m, used)
		if display != "" {
			if _, ok := idx[display]; !ok {
				idx[display] = m
			}
		}
		if m.Name != "" {
			if _, ok := idx[m.Name]; !ok {
				idx[m.Name] = m
			}
		}
	}
	actual, _ := typeClassMethodIndexCache.LoadOrStore(c, idx)
	return actual.(map[string]*abc.Method)
}

// findMethod locates a method by rendered name on cls, its superclass chain
// and implemented interfaces. The search is breadth-first, so a derived
// method shadows a base or interface declaration with the same name.
func (c *typeInfer) findMethod(cls *abc.Class, name string) (*abc.Method, *abc.Class) {
	if cls == nil || name == "" {
		return nil, nil
	}
	seen := map[*abc.Class]bool{cls: true}
	queue := []*abc.Class{cls}
	for len(queue) > 0 && len(seen) <= maxTypeInferDepth*4 {
		cur := queue[0]
		queue = queue[1:]
		if m := typeClassMethodIndex(cur)[name]; m != nil {
			return m, cur
		}
		push := func(next *abc.Class) {
			if next != nil && !seen[next] && len(seen) < maxTypeInferDepth*4 {
				seen[next] = true
				queue = append(queue, next)
			}
		}
		push(c.superClass(cur))
		for _, id := range cur.Interfaces {
			push(c.classAt(id))
		}
	}
	return nil, nil
}

// fileHasMethodProtos reports whether any method in f carries a prototype with
// return or parameter type metadata. Modern release records reserve but do not
// store prototypes; when none exist, call-site method resolution cannot add
// type evidence and the expensive expression walk is skipped.
var typeFileProtoCache sync.Map // map[*abc.File]bool

func fileHasMethodProtos(f *abc.File) bool {
	if f == nil {
		return false
	}
	if v, ok := typeFileProtoCache.Load(f); ok {
		return v.(bool)
	}
	has := false
	for _, cls := range f.Classes {
		if cls == nil {
			continue
		}
		for _, m := range cls.Methods {
			if m != nil && m.Proto != nil && (m.Proto.Return != "" || len(m.Proto.Params) > 0) {
				has = true
				break
			}
		}
		if has {
			break
		}
	}
	actual, _ := typeFileProtoCache.LoadOrStore(f, has)
	return actual.(bool)
}

// findConstructor locates cls's constructor definition, walking the superclass
// chain but not interfaces.
func (c *typeInfer) findConstructor(cls *abc.Class) *abc.Method {
	seen := map[*abc.Class]bool{}
	for cls != nil && !seen[cls] && len(seen) <= maxTypeInferDepth*4 {
		seen[cls] = true
		for _, m := range cls.Methods {
			if m != nil && m.IsConstructor() {
				return m
			}
		}
		cls = c.superClass(cls)
	}
	return nil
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
	case "push", "unshift", "indexOf", "lastIndexOf", "findIndex", "findLastIndex":
		return declNumber
	case "join", "toString", "toLocaleString":
		return declString
	case "includes", "some", "every":
		return declBoolean
	case "slice", "splice", "concat", "reverse", "sort", "filter", "fill", "copyWithin", "toSorted", "toReversed", "toSpliced":
		return recv
	case "pop", "shift":
		if elem == declAny {
			return declUnknown
		}
		return elem
	}
	return declUnknown
}

// Branch and condition constraints.
//
// The AST carries no Phi nodes, so branch joins are modeled by collecting each
// arm independently from the type accumulator at the branch entry and joining
// the results by equality. An assignment present on only one path therefore
// leaves that name unknown instead of leaking into the other path. Conditions
// proven by typeof, strict/loose literal equality and instanceof narrow the
// guarded operand while its branch is collected.

// typeAccFrame is one outer scope's observation delta. Branch collection builds
// a sparse delta over the effective outer observations instead of cloning the
// whole accumulated map per arm; effective values fold the frame chain.
type typeAccFrame struct {
	parent *typeAccFrame
	delta  map[string]*typeAccum
}

var unknownTypeAccum = &typeAccum{unknown: true}

func mergeAcc(base, obs *typeAccum) *typeAccum {
	if obs == nil {
		return base
	}
	if base == nil {
		return obs
	}
	if base.unknown || obs.unknown || base.typ == "" || obs.typ == "" || base.typ != obs.typ {
		return unknownTypeAccum
	}
	return base
}

func sameAcc(a, b *typeAccum) bool {
	if a == nil || b == nil {
		return a == b
	}
	return a.typ == b.typ && a.unknown == b.unknown
}

// observeAcc applies one type observation to an immutable accumulator chain.
func observeAcc(cur *typeAccum, typ string) *typeAccum {
	if typ == "" {
		return unknownTypeAccum
	}
	if cur == nil {
		return &typeAccum{typ: typ}
	}
	if cur.unknown {
		return cur
	}
	if cur.typ == "" {
		return &typeAccum{typ: typ}
	}
	if cur.typ != typ {
		return unknownTypeAccum
	}
	return cur
}

// deltaFor returns the delta that makes mergeAcc(base, delta) equal want.
// Accumulators are immutable, so shared pointers are safe.
func deltaFor(base, want *typeAccum) *typeAccum {
	if want == nil {
		return nil
	}
	if base == nil {
		return want
	}
	if sameAcc(base, want) {
		return nil
	}
	if want.unknown {
		return unknownTypeAccum
	}
	return unknownTypeAccum
}

func joinAcc(a, b *typeAccum) *typeAccum {
	if a == nil || b == nil {
		return unknownTypeAccum
	}
	if a.unknown || b.unknown || a.typ == "" || b.typ == "" || a.typ != b.typ {
		return unknownTypeAccum
	}
	return a
}

func (c *typeInfer) baseEffective(name string) *typeAccum {
	var v *typeAccum
	for f := c.accBase; f != nil; f = f.parent {
		v = mergeAcc(v, f.delta[name])
	}
	return v
}

func (c *typeInfer) collectIsolated(stmts []Stmt, cond Expr, truth bool) map[string]*typeAccum {
	savedBase := c.accBase
	savedAcc := c.acc
	c.accBase = &typeAccFrame{parent: savedBase, delta: savedAcc}
	c.acc = nil
	c.collectNarrowed(stmts, cond, truth)
	out := c.acc
	c.accBase = savedBase
	c.acc = savedAcc
	return out
}

// joinArms merges isolated branch deltas into the current scope's accumulator.
func (c *typeInfer) joinArms(arms []map[string]*typeAccum) {
	var results map[string]*typeAccum
	for _, arm := range arms {
		for name := range arm {
			if results != nil {
				if _, done := results[name]; done {
					continue
				}
			}
			baseVal := c.baseEffective(name)
			saved := mergeAcc(baseVal, c.acc[name])
			var joined *typeAccum
			first := true
			for _, a := range arms {
				v := saved
				if d, ok := a[name]; ok {
					v = mergeAcc(saved, d)
				}
				if first {
					joined = v
					first = false
				} else {
					joined = joinAcc(joined, v)
				}
			}
			if results == nil {
				results = map[string]*typeAccum{}
			}
			results[name] = joined
		}
	}
	if results == nil {
		return
	}
	for name, want := range results {
		baseVal := c.baseEffective(name)
		d := deltaFor(baseVal, want)
		if d == nil {
			if c.acc != nil {
				delete(c.acc, name)
			}
			continue
		}
		if c.acc == nil {
			c.acc = map[string]*typeAccum{}
		}
		c.acc[name] = d
	}
}

func (c *typeInfer) collectNarrowed(stmts []Stmt, cond Expr, truth bool) {
	if len(stmts) == 0 {
		return
	}
	c.collectWithTypes(stmts, c.conditionTypes(cond, truth))
}

func (c *typeInfer) collectWithTypes(stmts []Stmt, extra map[string]string) {
	if len(stmts) == 0 {
		return
	}
	if len(extra) == 0 {
		c.collect(stmts)
		return
	}
	old := c.types
	merged := make(map[string]string, len(old)+len(extra))
	maps.Copy(merged, old)
	changed := false
	for name, typ := range extra {
		if name == "" || typ == "" || typ == declAny {
			continue
		}
		cur := merged[name]
		switch {
		case cur == "" || cur == typ || cur == declAny:
			merged[name] = typ
			changed = true
		case c.typeAssignable(typ, cur):
			// The narrowed class is a subclass of the known declaration.
			merged[name] = typ
			changed = true
		}
	}
	if !changed {
		c.collect(stmts)
		return
	}
	c.types = merged
	c.collect(stmts)
	c.types = old
}

func (c *typeInfer) collectForOf(x *ForOf) {
	constraints := map[string]string{}
	if x.Decl != "" {
		switch {
		case x.Key:
			constraints[x.Decl] = declString
		default:
			iter := c.exprType(x.Iterable, 0)
			if iter == declString {
				constraints[x.Decl] = declString
			} else if elem, ok := arrayElemType(iter); ok && elem != declAny {
				constraints[x.Decl] = elem
			}
		}
	}
	c.collectWithTypes(x.Body, constraints)
}

func (c *typeInfer) collectSwitch(x *Switch) {
	if len(x.Cases) == 0 {
		return
	}
	arms := make([]map[string]*typeAccum, 0, len(x.Cases)+1)
	hasDefault := false
	for _, cs := range x.Cases {
		if cs.Value == nil {
			hasDefault = true
		}
		arms = append(arms, c.collectIsolated(cs.Body, nil, true))
	}
	if !hasDefault {
		// The no-match path keeps the entry state.
		arms = append(arms, nil)
	}
	c.joinArms(arms)
}

func (c *typeInfer) collectTry(x *Try) {
	arms := make([]map[string]*typeAccum, 0, len(x.Catches)+1)
	arms = append(arms, c.collectIsolated(x.Body, nil, true))
	for _, cs := range x.Catches {
		arms = append(arms, c.collectIsolated(cs.Body, nil, true))
	}
	c.joinArms(arms)
	if len(x.Finally) > 0 {
		c.collect(x.Finally)
	}
}

func (c *typeInfer) conditionTypes(cond Expr, truth bool) map[string]string {
	out := map[string]string{}
	c.addConditionTypes(out, cond, truth)
	return out
}

func narrowAdd(out map[string]string, name, typ string) {
	if name == "" || typ == "" || typ == declAny {
		return
	}
	if old, ok := out[name]; ok {
		if old != typ {
			out[name] = ""
		}
		return
	}
	out[name] = typ
}

func narrowMerge(dst, src map[string]string) {
	for name, typ := range src {
		if old, ok := dst[name]; ok {
			if old != typ {
				dst[name] = ""
			}
			continue
		}
		dst[name] = typ
	}
}

func (c *typeInfer) addConditionTypes(out map[string]string, cond Expr, truth bool) {
	if cond == nil {
		return
	}
	switch x := cond.(type) {
	case *Un:
		if x.Op == "!" {
			c.addConditionTypes(out, x.X, !truth)
		}
	case *Bin:
		switch x.Op {
		case "&&":
			if truth {
				left := c.conditionTypes(x.L, true)
				right := c.conditionTypes(x.R, true)
				narrowMerge(out, left)
				narrowMerge(out, right)
			}
		case "||":
			if !truth {
				left := c.conditionTypes(x.L, false)
				right := c.conditionTypes(x.R, false)
				narrowMerge(out, left)
				narrowMerge(out, right)
			}
		case "instanceof":
			if truth {
				if name, ok := condVarName(x.L); ok {
					if cls := c.condClassRef(x.R); cls != "" {
						narrowAdd(out, name, cls)
					}
				}
			}
		case "==", "===", "!=", "!==":
			eqOp := x.Op == "==" || x.Op == "==="
			if truth != eqOp {
				return
			}
			c.addEqualityTypes(out, x.L, x.R)
			c.addEqualityTypes(out, x.R, x.L)
		}
	}
}

func condVarName(e Expr) (string, bool) {
	v, ok := e.(*Var)
	if !ok || v.Name == "" || v.Name == "this" || v.Name == "super" || v.Name == "arguments" {
		return "", false
	}
	return v.Name, true
}

func (c *typeInfer) addEqualityTypes(out map[string]string, target, other Expr) {
	if name, ok := condVarName(target); ok {
		if typ := constTypeOf(other); typ != "" && typ != declAny {
			narrowAdd(out, name, typ)
		}
		return
	}
	u, ok := target.(*Un)
	if !ok || u.Op != "typeof" {
		return
	}
	v, ok := u.X.(*Var)
	if !ok || v.Name == "" {
		return
	}
	text, ok := constStringText(other)
	if !ok {
		return
	}
	switch text {
	case "string":
		narrowAdd(out, v.Name, declString)
	case "number":
		narrowAdd(out, v.Name, declNumber)
	case "boolean":
		narrowAdd(out, v.Name, declBoolean)
	}
}

func constTypeOf(e Expr) string {
	c, ok := e.(*Const)
	if !ok {
		return ""
	}
	return constType(c.Text)
}

func constStringText(e Expr) (string, bool) {
	c, ok := e.(*Const)
	if !ok {
		return "", false
	}
	return stringKey(c)
}

func (c *typeInfer) condClassRef(e Expr) string {
	if c == nil || c.f == nil {
		return ""
	}
	var name string
	switch x := e.(type) {
	case *Var:
		if c.decls[x.Name] {
			return ""
		}
		name = x.Name
	case *Prop:
		name = x.Name
	default:
		return ""
	}
	name = constructedType(name)
	if name == "" || classByName(c.f, name) == nil {
		return ""
	}
	return name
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
		case *Let:
			c.addExprUses(x.Value)
		case *Assign:
			c.addUse(x.Value, c.storeTargetType(x.Target))
			c.addExprUses(x.Value)
		case *Return:
			c.addUse(x.Value, c.returnType())
			c.addExprUses(x.Value)
		case *ExprStmt:
			c.addExprUses(x.Value)
		case *Throw:
			c.addExprUses(x.Value)
		case *If:
			c.addExprUses(x.Cond)
		case *While:
			c.addExprUses(x.Cond)
		case *DoWhile:
			c.addExprUses(x.Cond)
		case *For:
			c.addExprUses(x.Cond)
			for _, init := range x.Init {
				if a, ok := init.(*Assign); ok {
					c.addExprUses(a.Value)
				}
			}
			for _, post := range x.Post {
				if a, ok := post.(*Assign); ok {
					c.addExprUses(a.Value)
				}
			}
		case *ForOf:
			c.addExprUses(x.Iterable)
		case *Switch:
			c.addExprUses(x.Discriminant)
			for _, cs := range x.Cases {
				c.addExprUses(cs.Value)
			}
		}
	})
}

// addExprUses records call-site argument constraints for calls nested in e.
// Nested arrow bodies are skipped: their parameters and locals are a separate
// binding scope from the method declarations being inferred.
func (c *typeInfer) addExprUses(e Expr) {
	if !fileHasMethodProtos(c.f) {
		return
	}
	walkExprSites(e, func(call *Call) {
		callee, ok := call.Callee.(*Prop)
		if !ok {
			return
		}
		cls := c.classOf(callee.Obj, 0)
		if cls == nil {
			return
		}
		m, _ := c.findMethod(cls, callee.Name)
		if m == nil {
			return
		}
		for i, arg := range call.Args {
			if expected := methodArgType(m, i); expected != declUnknown {
				c.addUse(arg, expected)
			}
		}
	}, func(nw *New) {
		cls := c.classOf(nw.Callee, 0)
		if cls == nil {
			return
		}
		m := c.findConstructor(cls)
		if m == nil {
			return
		}
		for i, arg := range nw.Args {
			if expected := methodArgType(m, i); expected != declUnknown {
				c.addUse(arg, expected)
			}
		}
	})
}

// walkExprSites visits Call and New expressions in e without entering arrow
// bodies.
func walkExprSites(e Expr, onCall func(*Call), onNew func(*New)) {
	if e == nil {
		return
	}
	switch x := e.(type) {
	case *Call:
		if onCall != nil {
			onCall(x)
		}
		walkExprSites(x.Callee, onCall, onNew)
		for _, a := range x.Args {
			walkExprSites(a, onCall, onNew)
		}
	case *New:
		if onNew != nil {
			onNew(x)
		}
		walkExprSites(x.Callee, onCall, onNew)
		for _, a := range x.Args {
			walkExprSites(a, onCall, onNew)
		}
	case *Prop:
		walkExprSites(x.Obj, onCall, onNew)
	case *Index:
		walkExprSites(x.Obj, onCall, onNew)
		walkExprSites(x.Idx, onCall, onNew)
	case *Bin:
		walkExprSites(x.L, onCall, onNew)
		walkExprSites(x.R, onCall, onNew)
	case *Un:
		walkExprSites(x.X, onCall, onNew)
	case *Ternary:
		walkExprSites(x.Cond, onCall, onNew)
		walkExprSites(x.Then, onCall, onNew)
		walkExprSites(x.Else, onCall, onNew)
	case *ObjectLit:
		for _, f := range x.Fields {
			walkExprSites(f.Value, onCall, onNew)
		}
	case *ArrayLit:
		for _, el := range x.Elems {
			walkExprSites(el, onCall, onNew)
		}
	case *Await:
		walkExprSites(x.X, onCall, onNew)
	case *Cast:
		walkExprSites(x.X, onCall, onNew)
	case *ProtocolExpr:
		walkExprSites(x.Target, onCall, onNew)
	}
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

// classAssignable reports whether src is dst, a subclass of dst, or a class
// implementing dst directly or through a superclass/interface chain.
func (c *typeInfer) classAssignable(src, dst *abc.Class) bool {
	if src == nil || dst == nil {
		return false
	}
	seen := make(map[*abc.Class]bool, 4)
	var visit func(*abc.Class) bool
	visit = func(cls *abc.Class) bool {
		if cls == nil || seen[cls] || len(seen) > maxTypeInferDepth*4 {
			return false
		}
		if cls == dst {
			return true
		}
		seen[cls] = true
		if visit(c.superClass(cls)) {
			return true
		}
		for _, id := range cls.Interfaces {
			if visit(c.classAt(id)) {
				return true
			}
		}
		return false
	}
	return visit(src)
}
