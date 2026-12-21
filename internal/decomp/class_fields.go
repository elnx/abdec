package decomp

import (
	"fmt"
	"slices"
	"strings"

	"github.com/elnx/abdec/internal/abc"
)

// classField is one recovered field declaration. initText is a rendered
// initializer expression and is only set when emitting it is semantically
// safe (pure literals or a simple lambda reference consumed by the field).
type classField struct {
	name    string
	typ     string
	flags   uint32
	init    string
	hasInit bool
	decors  []string
}

// classFieldPlan is the result of recovering one class's fields and
// initializers from metadata, constructors, static_initializer methods and
// ordinary method assignments.
type classFieldPlan struct {
	fields []*classField
	byName map[string]*classField
	// hoisted records the constructor-hoist decision already computed while
	// planning fields, so the render loop does not repeat the analysis.
	hoisted map[*abc.Method]bool
	// consumed lists field lambdas already emitted as field initializers.
	consumed map[*abc.Method]bool
	// statePlan is the recovered ArkUI V1 state plan, reused to rewrite
	// build trees reconstructed before field planning.
	statePlan *arkuiStatePlan
}

func newClassFieldPlan() *classFieldPlan {
	return &classFieldPlan{
		byName:   map[string]*classField{},
		hoisted:  map[*abc.Method]bool{},
		consumed: map[*abc.Method]bool{},
	}
}

func (p *classFieldPlan) add(name, typ string, flags uint32) *classField {
	if !validClassFieldName(name) {
		return nil
	}
	if typ == "" {
		typ = "any"
	}
	if f := p.byName[name]; f != nil {
		if f.typ == "" || f.typ == "any" {
			if typ != "" && typ != "any" {
				f.typ = typ
			}
		}
		if flags&(accessStatic|accessPrivate|accessProtected|accessFinal) != 0 {
			f.flags |= flags & (accessStatic | accessPrivate | accessProtected | accessFinal)
		}
		return f
	}
	f := &classField{name: name, typ: typ, flags: flags}
	p.fields = append(p.fields, f)
	p.byName[name] = f
	return f
}

func (p *classFieldPlan) setInit(f *classField, init, typ string) {
	if f == nil || init == "" {
		return
	}
	f.init = init
	f.hasInit = true
	if f.typ == "" || f.typ == "any" {
		if typ != "" && typ != "any" {
			f.typ = typ
		}
	}
}

func (p *classFieldPlan) remove(name string) {
	if p == nil || name == "" {
		return
	}
	if _, ok := p.byName[name]; !ok {
		return
	}
	delete(p.byName, name)
	out := p.fields[:0]
	for _, f := range p.fields {
		if f != nil && f.name == name {
			continue
		}
		out = append(out, f)
	}
	p.fields = out
}

var scaffoldCompilerFields = map[string]bool{
	"pkgName":               true,
	"isCommonjs":            true,
	"hasTopLevelAwait":      true,
	"isSharedModule":        true,
	"scopeNames":            true,
	"moduleRecordIdx":       true,
	"moduleRequestPhaseIdx": true,
	"jsonFileContent":       true,
	"funcMain":              true,
}

var reservedFieldNames = map[string]bool{
	"break": true, "case": true, "catch": true, "class": true, "const": true,
	"continue": true, "debugger": true, "default": true, "delete": true,
	"do": true, "else": true, "enum": true, "export": true, "extends": true,
	"false": true, "finally": true, "for": true, "function": true, "if": true,
	"import": true, "in": true, "instanceof": true, "new": true, "null": true,
	"return": true, "super": true, "switch": true, "this": true, "throw": true,
	"true": true, "try": true, "typeof": true, "var": true, "void": true,
	"while": true, "with": true, "as": true, "is": true, "readonly": true,
	"static": true, "private": true, "protected": true, "public": true,
	"constructor": true,
}

func validClassFieldName(name string) bool {
	if name == "" || !validIdent(name) {
		return false
	}
	if strings.HasPrefix(name, "$") || strings.HasPrefix(name, "__") || strings.Contains(name, "@") || strings.Contains(name, "#") {
		return false
	}
	if scaffoldCompilerFields[name] || reservedFieldNames[name] {
		return false
	}
	return true
}

func cleanFieldType(typ string) string {
	typ = strings.TrimSpace(typ)
	if typ == "" {
		return "any"
	}
	if strings.ContainsAny(typ, "\n\r;") {
		return "any"
	}
	return typ
}

func isStaticInitializerMethod(m *abc.Method) bool {
	return m != nil && strings.Contains(m.Name, "static_initializer")
}

func methodGroupKey(name string) string {
	key, _, ok := moduleGroupMarker(name)
	if !ok {
		return ""
	}
	return key
}

func sameMethodGroup(a, b *abc.Method) bool {
	if a == nil || b == nil {
		return false
	}
	return methodGroupKey(a.Name) == methodGroupKey(b.Name)
}

// methodStaticMarker reports whether a class-group method name encodes a
// static method (<# or <@) rather than an instance method (># or >@).
func methodStaticMarker(m *abc.Method) bool {
	if m == nil {
		return false
	}
	n := m.Name
	_, after, ok := strings.Cut(n, "~@")
	if !ok {
		return false
	}
	rest := after
	j := 0
	for j < len(rest) && !strings.ContainsRune("=><#*", rune(rest[j])) {
		j++
	}
	if j >= len(rest) {
		return false
	}
	return rest[j] == '<'
}

// normalizeMethodStmtsBase produces the source-level statement view of a
// cached method (receiver aliases dropped, receiver/parameter renames applied)
// without mutating the cached Result or applying class-state rewrites.
func normalizeMethodStmtsBase(f *abc.File, m *abc.Method, cache *methodCache, e *methodEntry, w bodyRewrite) []Stmt {
	if e == nil || e.res == nil {
		return nil
	}
	stmts := e.res.Stmts
	if len(w.aliases) > 0 {
		stmts = dropReceiverAliasStmts(stmts, w.aliases)
	}
	stmts = renameStmts(stmts, w.renames)
	mt := methodTypesForEntry(f, m, e)
	return applyRewrittenCasts(f, m, stmts, mt, w.renames)
}

// normalizeMethodStmts produces the source-level statement view of a cached
// method and applies any recovered ArkUI V1 state-field rewrites for it.
func normalizeMethodStmts(f *abc.File, m *abc.Method, cache *methodCache, e *methodEntry, w bodyRewrite) []Stmt {
	stmts := normalizeMethodStmtsBase(f, m, cache, e, w)
	if stmts == nil {
		return nil
	}
	if plan := arkuiStatePlanForMethod(cache, m); plan != nil {
		stmts = plan.rewriteMethodStmts(m, stmts)
	}
	return stmts
}

func normalizedMethodStmts(f *abc.File, m *abc.Method, cache *methodCache) ([]Stmt, bodyRewrite, bool) {
	if m == nil || cache == nil {
		return nil, bodyRewrite{skipArg: -1}, false
	}
	e := cache.get(f, m)
	if e == nil || e.err != nil || e.res == nil {
		return nil, bodyRewrite{skipArg: -1}, false
	}
	w := cachedBodyRewrite(m, e)
	return e.normalizedStmts(f, m, cache), w, true
}

// buildClassFieldPlan recovers declarations for c. names maps methods to the
// rendered names used when resolving lambda initializers; when empty it is
// computed from c.
func buildClassFieldPlan(f *abc.File, c *abc.Class, cache *methodCache, names methodNames) *classFieldPlan {
	plan := newClassFieldPlan()
	if c == nil || cache == nil {
		return plan
	}
	if len(names.byPtr) == 0 {
		names = classMethodNamesCached(f, c)
	}
	statePlan := buildArkuiStatePlan(f, c, cache, names)
	plan.statePlan = statePlan
	// Field metadata first: it carries source types and access modifiers.
	for _, fl := range c.Fields {
		if fl == nil {
			continue
		}
		if statePlan.skipBackingField(fl.Name) {
			continue
		}
		field := plan.add(fl.Name, cleanFieldType(fl.TypeText), fl.AccessFlags)
		if field != nil && fl.Value != nil {
			if lit, ok := fieldValueLiteral(fl.Value); ok && !field.hasInit {
				field.init = lit
				field.hasInit = true
			}
		}
	}
	// Recovered ArkUI V1 state fields carry their source-level name, type,
	// initializer and inferred decorator.
	statePlan.applyFields(plan)
	// Static initializers provide static field declarations and initializers.
	enumMembers := moduleEnumMembersForClass(f, cache, c)
	for _, m := range c.Methods {
		if !isStaticInitializerMethod(m) {
			continue
		}
		res := analyzeStaticInitializer(f, c, m, cache, names, c.Name, enumMembers)
		for _, a := range res.assigns {
			if statePlan.skipBackingField(a.name) {
				continue
			}
			field := plan.add(a.name, a.typ, accessStatic)
			if res.pure {
				plan.setInit(field, a.init, a.typ)
				if a.lambda != nil && isFieldLambdaMethod(a.lambda) && sameMethodGroup(m, a.lambda) {
					if _, ok := names.byPtr[a.lambda]; ok {
						plan.consumed[a.lambda] = true
					}
				}
			}
		}
		for _, name := range res.fields {
			if statePlan.skipBackingField(name) {
				continue
			}
			plan.add(name, "any", accessStatic)
		}
		// When the static initializer is not fully representable, the
		// declarations are still emitted but carry no initializer; moduleMain
		// remains so the original effects stay explicit.
	}
	// Constructors: either hoist pure literal field initializers and suppress
	// the constructor, or declare fields and keep the constructor statements.
	for _, m := range c.Methods {
		if m == nil || !m.IsConstructor() {
			continue
		}
		hoist, inits := constructorHoistInitsInClass(f, c, m, cache, names)
		plan.hoisted[m] = hoist
		if hoist {
			for _, hi := range inits {
				field := plan.add(hi.name, hi.typ, 0)
				plan.setInit(field, hi.initText, hi.typ)
				if hi.lambda != nil && isFieldLambdaMethod(hi.lambda) && sameMethodGroup(m, hi.lambda) {
					if _, ok := names.byPtr[hi.lambda]; ok {
						plan.consumed[hi.lambda] = true
					}
				}
			}
			continue
		}
		stmts, _, ok := normalizedMethodStmts(f, m, cache)
		if !ok {
			continue
		}
		stmts, _ = normalizeConstructorReceiverCells(stmts)
		typeOf := methodFieldTypeResolver(f, m, cache)
		collectFieldAssignments(stmts, func(name string, value Expr, static bool) {
			if statePlan.skipBackingField(name) {
				return
			}
			flags := uint32(0)
			if static {
				flags = accessStatic
			}
			plan.add(name, typeOf(value), flags)
		}, "")
	}
	// Other methods: declarations only. Class-name targets and methods encoded
	// as static contribute static fields; this.x in instance methods contributes
	// instance fields.
	for _, m := range c.Methods {
		if m == nil || m.Code == nil || isStaticInitializerMethod(m) || m.IsConstructor() {
			continue
		}
		stmts, _, ok := normalizedMethodStmts(f, m, cache)
		if !ok {
			continue
		}
		staticMethod := methodStaticMarker(m)
		typeOf := methodFieldTypeResolver(f, m, cache)
		collectFieldAssignments(stmts, func(name string, value Expr, static bool) {
			if statePlan.skipBackingField(name) {
				return
			}
			if staticMethod {
				static = true
			}
			flags := uint32(0)
			if static {
				flags = accessStatic
			}
			plan.add(name, typeOf(value), flags)
		}, c.Name)
	}
	// Closure-converted nested class captures become private instance fields
	// initialized by the constructor.
	if capturePlan := nestedPlanForClass(cache, c); capturePlan != nil {
		for _, cf := range capturePlan.fields {
			plan.add(cf.field, cf.typ, accessPrivate)
		}
	}
	statePlan.pruneBackingFields(plan)
	for m := range statePlan.skip {
		if m != nil {
			plan.consumed[m] = true
		}
	}
	return plan
}

type staticInitAssign struct {
	name   string
	typ    string
	init   string
	lambda *abc.Method
}

type staticInitResult struct {
	pure    bool
	assigns []staticInitAssign
	fields  []string
}

// staticInitializerReceiverNames returns the variables in a static_initializer
// body that denote the class object (hidden receiver a2, its aliases, debug
// this, and literal this).
func staticInitializerReceiverNames(m *abc.Method, stmts []Stmt) map[string]bool {
	out := map[string]bool{"this": true}
	if m == nil || m.Code == nil {
		return out
	}
	n := int(m.Code.NumArgs)
	hidden := hiddenArgCount(m, n)
	slot := 2
	if hidden == 0 {
		slot = -1
	}
	if hidden == 3 && n > 2 {
		out[argVarName(2)] = true
	}
	if idx, ok := debugThisArg(m, n); ok {
		if idx >= 0 && idx < n {
			out[argVarName(idx)] = true
			slot = idx
		}
	} else if hidden == 0 {
		// Historical small fixtures may not reserve the three hidden args.
		slot = -1
	}
	if slot >= 0 {
		for alias, idx := range receiverAliases(stmts, n) {
			if idx == slot {
				out[alias] = true
			}
		}
	}
	return out
}

// analyzeStaticInitializer checks whether m contains only unconditional
// assignments to static fields with representable initializers (plus comments
// and a trivial return). When pure is true, every assignment can be emitted as
// a field initializer and the method's effects are fully recovered.
func analyzeStaticInitializer(f *abc.File, c *abc.Class, m *abc.Method, cache *methodCache, names methodNames, className string, enumMembers map[string]map[string]bool) staticInitResult {
	res := staticInitResult{}
	if m == nil || m.Code == nil {
		res.pure = true
		return res
	}
	e := cache.get(f, m)
	if e == nil || e.err != nil || e.res == nil {
		return res
	}
	stmts := e.normalizedStmts(f, m, cache)
	recv := staticInitializerReceiverNames(m, e.res.Stmts)
	// Include simple aliases of the class object/receiver defined at top level.
	for _, s := range stmts {
		if l, ok := s.(*Let); ok && l.Value != nil {
			if v, ok := l.Value.(*Var); ok && (recv[v.Name] || v.Name == className) {
				recv[l.Name] = true
			}
		}
	}
	forbidden := map[string]bool{"this": true, "args": true, "arguments": true}
	for name := range recv {
		forbidden[name] = true
	}
	if m.Code != nil {
		for i := range int(m.Code.NumArgs) {
			forbidden[argVarName(i)] = true
		}
	}
	pure := true
	for _, s := range stmts {
		switch x := s.(type) {
		case *Comment:
			continue
		case *Return:
			if moduleTrivialDefaultReturn(x.Value) {
				continue
			}
			pure = false
		case *Assign:
			name, ok := fieldTargetName(x.Target, recv, className)
			if !ok {
				pure = false
				continue
			}
			if !validClassFieldName(name) {
				pure = false
				continue
			}
			res.fields = append(res.fields, name)
			initText, typ, lambda, ok := staticFieldInitExpr(f, c, m, cache, names, className, enumMembers, x.Value, forbidden)
			if !ok {
				pure = false
				continue
			}
			res.assigns = append(res.assigns, staticInitAssign{name: name, typ: typ, init: initText, lambda: lambda})
		default:
			pure = false
		}
	}
	res.pure = pure
	return res
}

func fieldTargetName(target Expr, recv map[string]bool, className string) (string, bool) {
	switch x := target.(type) {
	case *Prop:
		obj, ok := x.Obj.(*Var)
		if !ok || (!recv[obj.Name] && (className == "" || obj.Name != className)) {
			return "", false
		}
		if x.Name == "" || !validIdent(x.Name) {
			return "", false
		}
		return x.Name, true
	case *Index:
		obj, ok := x.Obj.(*Var)
		if !ok || (!recv[obj.Name] && (className == "" || obj.Name != className)) {
			return "", false
		}
		if c, ok := x.Idx.(*Const); ok {
			name := unquoteFieldKey(c.Text)
			if name != "" && validIdent(name) {
				return name, true
			}
		}
	}
	return "", false
}

func unquoteFieldKey(text string) string {
	text = strings.TrimSpace(text)
	if len(text) >= 2 && (text[0] == '"' || text[0] == '\'' || text[0] == '`') && text[len(text)-1] == text[0] {
		return text[1 : len(text)-1]
	}
	return ""
}

func staticFieldInitExpr(f *abc.File, c *abc.Class, owner *abc.Method, cache *methodCache, names methodNames, className string, enumMembers map[string]map[string]bool, value Expr, forbidden map[string]bool) (string, string, *abc.Method, bool) {
	if text, ok := literalInitializer(value); ok {
		return text, fieldTypeForValue(value), nil, true
	}
	if typ, ok := moduleEnumMemberType(enumMembers, value); ok {
		return exprString(value), typ, nil, true
	}
	if v, ok := value.(*Var); ok {
		// A class-group lambda assigned to a static field is the source's
		// arrow-function field initializer. Consume it once its body can be
		// rendered as an arrow expression.
		if lm := findLambdaMethodForField(f, c, owner, cache, names, className, v.Name); lm != nil {
			if arrow, ok := renderLambdaArrow(f, lm, cache); ok {
				return arrow, "any", lm, true
			}
		}
	}
	// A static_initializer assignment may also carry an arbitrary initializer
	// expression such as `new Map()`, a call or a member read. The compiler
	// runs these assignments in declaration order, and the field plan preserves
	// that order, so a self-contained expression without receiver/argument
	// locals can be emitted directly as the field initializer.
	if staticFieldInitSafeExpr(value, forbidden) {
		return exprString(value), "", nil, true
	}
	return "", "", nil, false
}

// staticFieldInitSafeExpr reports whether e is self-contained enough to move
// from a static_initializer assignment into a field initializer: it reads no
// receiver, argument, local register or compiler capture and contains no raw
// or nested-function constructs that the emitter cannot place in a field.
func staticFieldInitSafeExpr(e Expr, forbidden map[string]bool) bool {
	if e == nil {
		return false
	}
	ok := true
	var walk func(Expr)
	walk = func(e Expr) {
		if !ok || e == nil {
			return
		}
		switch x := e.(type) {
		case *Const:
		case *Var:
			if x.Name == "" || forbidden[x.Name] || strings.HasPrefix(x.Name, "$") {
				ok = false
			}
		case *Prop:
			walk(x.Obj)
		case *Index:
			walk(x.Obj)
			walk(x.Idx)
		case *Call:
			walk(x.Callee)
			for _, a := range x.Args {
				walk(a)
			}
		case *New:
			walk(x.Callee)
			for _, a := range x.Args {
				walk(a)
			}
		case *Bin:
			walk(x.L)
			walk(x.R)
		case *Un:
			walk(x.X)
		case *Ternary:
			walk(x.Cond)
			walk(x.Then)
			walk(x.Else)
		case *ObjectLit:
			for _, fl := range x.Fields {
				walk(fl.Value)
			}
		case *ArrayLit:
			for i, el := range x.Elems {
				if i < len(x.Spread) && x.Spread[i] {
					ok = false
					return
				}
				walk(el)
			}
		case *Cast:
			walk(x.X)
		default:
			ok = false
		}
	}
	walk(e)
	return ok
}

// isFieldLambdaMethod reports whether m is a compiler lambda method usable as
// an arrow field initializer. Besides ordinary arrows, class-group field
// initializer lambdas are encoded with a "=@" tail.
func isFieldLambdaMethod(m *abc.Method) bool {
	if methodIsLambda(m) {
		return true
	}
	return m != nil && strings.Contains(m.Name, "=@")
}

func findLambdaMethodForField(f *abc.File, c *abc.Class, owner *abc.Method, cache *methodCache, names methodNames, className, refName string) *abc.Method {
	if c == nil || refName == "" {
		return nil
	}
	// Names may be built from a different class view; recompute only when the
	// candidate method is not present in the supplied map.
	for _, cand := range c.Methods {
		if cand == nil || cand == owner || !isFieldLambdaMethod(cand) {
			continue
		}
		if owner != nil && !sameMethodGroup(owner, cand) {
			continue
		}
		n, ok := names.byPtr[cand]
		if !ok {
			n = methodDisplayName(cand, map[string]int{})
		}
		if n != refName {
			continue
		}
		if f == nil || cache == nil {
			return nil
		}
		return cand
	}
	return nil
}

// renderSimpleLambdaArrow renders a lambda method as a single-line arrow
// function when its body consists only of a trivial return (or one literal
// return). Complex lambdas are left to the ordinary method renderer.
func renderSimpleLambdaArrow(f *abc.File, m *abc.Method, cache *methodCache) (string, bool) {
	if m == nil || m.Code == nil || cache == nil {
		return "", false
	}
	e := cache.get(f, m)
	if e == nil || e.err != nil || e.res == nil {
		return "", false
	}
	w := cachedBodyRewrite(m, e)
	stmts := e.normalizedStmts(f, m, cache)
	params := w.paramList()
	var ret Expr
	retCount := 0
	for _, s := range stmts {
		switch x := s.(type) {
		case *Comment:
			continue
		case *Return:
			retCount++
			ret = x.Value
			if retCount > 1 {
				return "", false
			}
		default:
			return "", false
		}
	}
	if retCount == 0 || moduleTrivialDefaultReturn(ret) && !(ret != nil && exprIsThis(ret)) {
		return "(" + params + ") => {}", true
	}
	if text, ok := literalInitializer(ret); ok {
		return "(" + params + ") => { return " + text + "; }", true
	}
	return "", false
}

func exprIsThis(e Expr) bool {
	v, ok := e.(*Var)
	return ok && v.Name == "this"
}

func literalInitializer(e Expr) (string, bool) {
	switch x := e.(type) {
	case nil:
		return "undefined", true
	case *Const:
		text := strings.TrimSpace(x.Text)
		if !isSimpleLiteralText(text) {
			return "", false
		}
		return text, true
	case *ArrayLit:
		for i, el := range x.Elems {
			if i < len(x.Spread) && x.Spread[i] {
				return "", false
			}
			if _, ok := literalInitializer(el); !ok {
				return "", false
			}
		}
		return exprString(x), true
	case *ObjectLit:
		for _, fl := range x.Fields {
			if _, ok := literalInitializer(fl.Value); !ok {
				return "", false
			}
		}
		return exprString(x), true
	case *Un:
		switch x.Op {
		case "-", "+", "!", "~":
		default:
			return "", false
		}
		if _, ok := literalInitializer(x.X); !ok {
			return "", false
		}
		return exprString(x), true
	case *Bin:
		switch x.Op {
		case "in", "instanceof":
			return "", false
		}
		if _, ok := literalInitializer(x.L); !ok {
			return "", false
		}
		if _, ok := literalInitializer(x.R); !ok {
			return "", false
		}
		return exprString(x), true
	}
	return "", false
}

func isSimpleLiteralText(text string) bool {
	if text == "" || strings.ContainsAny(text, "\n\r;") {
		return false
	}
	switch text {
	case "true", "false", "null", "undefined", "NaN", "Infinity":
		return true
	}
	if len(text) >= 2 && (text[0] == '"' || text[0] == '\'' || text[0] == '`') && text[len(text)-1] == text[0] {
		return true
	}
	first := text[0]
	if first == '-' || first == '+' || first == '.' || (first >= '0' && first <= '9') {
		for i, r := range text {
			if (r >= '0' && r <= '9') || r == '.' || r == '-' || r == '+' || r == 'x' || r == 'X' || r == 'a' || r <= 'f' || r == 'e' || r == 'E' {
				continue
			}
			if r == 'n' && i == len(text)-1 {
				continue
			}
			return false
		}
		return true
	}
	return false
}

func fieldTypeForValue(e Expr) string {
	switch x := e.(type) {
	case *Cast:
		if x.Type != "" {
			return cleanFieldType(x.Type)
		}
	case *Un:
		if x.Op == "!" {
			return "boolean"
		}
	case *Const:
		if x.Text == "null" || x.Text == "undefined" {
			return "any"
		}
	}
	return inferType(e)
}

// methodFieldTypeResolver returns a type resolver for field values observed in
// one method. It resolves the rendered source parameter/local names back to
// their argument register index so debug/prototype types can annotate fields.
func methodFieldTypeResolver(f *abc.File, m *abc.Method, cache *methodCache) func(Expr) string {
	if m == nil || cache == nil {
		return fieldTypeForValue
	}
	e := cache.get(f, m)
	if e == nil || e.res == nil {
		return fieldTypeForValue
	}
	w := cachedBodyRewrite(m, e)
	mt := methodTypesForEntry(f, m, e)
	byName := map[string]string{}
	if e.res.DeclTypes != nil {
		for name, typ := range e.res.DeclTypes {
			if typ != "" {
				byName[name] = cleanFieldType(typ)
			}
		}
	}
	if m.Code != nil {
		n := int(m.Code.NumArgs)
		for i := 0; i < n && i < len(mt.Params); i++ {
			if mt.Params[i] == "" {
				continue
			}
			name := argVarName(i)
			if renamed, ok := w.renames[name]; ok {
				name = renamed
			}
			byName[name] = cleanFieldType(mt.Params[i])
		}
	}
	return func(value Expr) string {
		if v, ok := value.(*Var); ok {
			if typ := byName[v.Name]; typ != "" {
				return typ
			}
		}
		return fieldTypeForValue(value)
	}
}

func fieldValueLiteral(v *abc.FieldValue) (string, bool) {
	if v == nil {
		return "", false
	}
	switch v.Kind {
	case "string":
		return fmt.Sprintf("%q", v.Str), true
	case "bool":
		return fmt.Sprintf("%t", v.Bool), true
	case "int", "i64":
		return fmt.Sprintf("%d", v.Int), true
	case "u32", "u64":
		return fmt.Sprintf("%d", v.Uint), true
	case "f32", "f64":
		return fmt.Sprintf("%g", v.Float), true
	}
	return "", false
}

// collectFieldAssignments scans a normalized statement tree for field writes.
// When className is non-empty, assignments through that class name are treated
// as static; this.x is classified through the static callback argument.
func collectFieldAssignments(stmts []Stmt, add func(name string, value Expr, static bool), className string) {
	var walk func([]Stmt)
	walk = func(list []Stmt) {
		for _, s := range list {
			switch x := s.(type) {
			case *Assign:
				name, objName, ok := assignmentFieldTarget(x.Target)
				if !ok {
					continue
				}
				static := false
				if className != "" && objName == className {
					static = true
				} else if objName != "this" && objName != "" {
					if className == "" || objName != className {
						continue
					}
				}
				add(name, x.Value, static)
			case *If:
				walk(x.Then)
				walk(x.Else)
			case *While:
				walk(x.Body)
			case *DoWhile:
				walk(x.Body)
			case *For:
				walk(x.Init)
				walk(x.Post)
				walk(x.Body)
			case *ForOf:
				walk(x.Body)
			case *Switch:
				for _, c := range x.Cases {
					walk(c.Body)
				}
			case *Try:
				walk(x.Body)
				for _, c := range x.Catches {
					walk(c.Body)
				}
				walk(x.Finally)
			}
		}
	}
	walk(stmts)
}

func assignmentFieldTarget(target Expr) (field, objName string, ok bool) {
	switch x := target.(type) {
	case *Prop:
		v, ok := x.Obj.(*Var)
		if !ok || x.Name == "" || !validClassFieldName(x.Name) {
			return "", "", false
		}
		return x.Name, v.Name, true
	case *Index:
		v, ok := x.Obj.(*Var)
		if !ok {
			return "", "", false
		}
		c, ok := x.Idx.(*Const)
		if !ok {
			return "", "", false
		}
		name := unquoteFieldKey(c.Text)
		if !validClassFieldName(name) {
			return "", "", false
		}
		return name, v.Name, true
	}
	return "", "", false
}

type ctorFieldInit struct {
	name     string
	typ      string
	initText string
	lambda   *abc.Method
}

// constructorHoistInits reports whether m is a constructor whose entire body
// is a sequence of unconditional field initializations plus compiler
// scaffolding. The class-aware analysis lives in constructorHoistInitsInClass;
// this wrapper resolves the owning class for callers that only hold f and m.
func constructorHoistInits(f *abc.File, m *abc.Method, cache *methodCache) (bool, []ctorFieldInit) {
	if f == nil || m == nil || cache == nil {
		return false, nil
	}
	c := f.ClassAt(m.ClassID)
	if c == nil {
		for _, cand := range f.Classes {
			if cand == nil {
				continue
			}
			if slices.Contains(cand.Methods, m) {
				c = cand
			}
			if c != nil {
				break
			}
		}
	}
	var names methodNames
	if c != nil {
		names = classMethodNamesCached(f, c)
	}
	return constructorHoistInitsInClass(f, c, m, cache, names)
}

// syntheticConstructor reports whether m is a compiler-emitted default
// constructor: an empty body, `return this`, or an arg-alias prologue plus
// returning the hidden receiver. Explicit constructors with parameters or user
// statements are preserved.
func syntheticConstructor(f *abc.File, m *abc.Method, cache *methodCache) bool {
	if m == nil || !m.IsConstructor() || m.Code == nil || cache == nil {
		return false
	}
	e := cache.get(f, m)
	if e == nil || e.err != nil || e.res == nil {
		return false
	}
	w := cachedBodyRewrite(m, e)
	if len(w.params) > 0 {
		return false
	}
	n := int(m.Code.NumArgs)
	stmts := e.normalizedStmts(f, m, cache)
	hasSuperForward := false
	for _, s := range stmts {
		if es, ok := s.(*ExprStmt); ok && isSuperArgumentsForward(es.Value) {
			hasSuperForward = true
		}
	}
	if hidden := hiddenArgCount(m, n); hidden > 0 && n > hidden && !hasSuperForward {
		return false
	}
	for _, s := range stmts {
		if !trivialConstructorStmt(s, n) {
			return false
		}
	}
	// Never drop a constructor whose assignments would be needed for field
	// initialization; only pure hoistable initializers are dropped elsewhere.
	for _, s := range stmts {
		if a, ok := s.(*Assign); ok {
			name, obj, ok := assignmentFieldTarget(a.Target)
			if ok && obj == "this" && validClassFieldName(name) {
				return false
			}
		}
	}
	return true
}

func trivialConstructorStmt(s Stmt, n int) bool {
	switch x := s.(type) {
	case *Comment:
		return true
	case *Let:
		if x.Name == "" {
			return false
		}
		if idx, ok := argIndex(x.Name, n); ok && idx >= 0 {
			return trivialArgsExpr(x.Value)
		}
		if strings.HasPrefix(x.Name, "$") {
			return x.Value == nil || trivialArgsExpr(x.Value)
		}
		return false
	case *Return:
		if moduleTrivialDefaultReturn(x.Value) {
			return true
		}
		if v, ok := x.Value.(*Var); ok {
			if v.Name == "this" || v.Name == "undefined" {
				return true
			}
			if _, ok := argIndex(v.Name, n); ok {
				return true
			}
		}
		return false
	case *ExprStmt:
		// A derived class without an explicit source constructor forwards
		// all arguments through super(...arguments). Omitting it is
		// equivalent to the implicit derived default constructor.
		return isSuperArgumentsForward(x.Value)
	}
	return false
}

func isSuperArgumentsForward(e Expr) bool {
	switch x := e.(type) {
	case *Raw:
		t := strings.TrimSpace(x.Text)
		return t == "super(...arguments)" || t == "super(...args)"
	case *Call:
		callee, ok := x.Callee.(*Var)
		if !ok || callee.Name != "super" || len(x.Args) != 1 {
			return false
		}
		arg := strings.TrimSpace(exprString(x.Args[0]))
		return arg == "...arguments" || arg == "...args"
	}
	return false
}

func trivialArgsExpr(e Expr) bool {
	switch x := e.(type) {
	case nil:
		return true
	case *Const, *Var:
		return true
	case *Index:
		if v, ok := x.Obj.(*Var); ok && v.Name == "args" {
			_, ok := x.Idx.(*Const)
			return ok
		}
	case *Prop:
		if v, ok := x.Obj.(*Var); ok && v.Name == "args" {
			return true
		}
	}
	return false
}

// isConsumedFieldLambda reports whether lambda method m is rendered inline as
// a static or constructor field initializer and therefore must not also appear
// as a method.
func isConsumedFieldLambda(f *abc.File, c *abc.Class, m *abc.Method, cache *methodCache) bool {
	if c == nil || m == nil || cache == nil || !isFieldLambdaMethod(m) {
		return false
	}
	names := classMethodNamesCached(f, c)
	if _, ok := names.byPtr[m]; !ok {
		return false
	}
	for _, sim := range c.Methods {
		if sim == nil || !isStaticInitializerMethod(sim) || !sameMethodGroup(sim, m) {
			continue
		}
		res := analyzeStaticInitializer(f, c, sim, cache, names, c.Name, moduleEnumMembersForClass(f, cache, c))
		if !res.pure {
			continue
		}
		for _, a := range res.assigns {
			if a.lambda == m {
				return true
			}
		}
	}
	for _, ctor := range c.Methods {
		if ctor == nil || !ctor.IsConstructor() || !sameMethodGroup(ctor, m) {
			continue
		}
		hoist, inits := constructorHoistInitsInClass(f, c, ctor, cache, names)
		if !hoist {
			continue
		}
		for _, hi := range inits {
			if hi.lambda == m {
				return true
			}
		}
	}
	return false
}
