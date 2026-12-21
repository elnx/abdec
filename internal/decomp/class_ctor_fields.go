package decomp

import (
	"fmt"
	"strings"

	"github.com/elnx/abdec/internal/abc"
)

// constructorReceiverCellNames finds top-level compiler receiver cells of the
// form `let $lex = a2; ... $lex = this;` (or the direct `let $lex = this;`
// variant). The returned drop indices cover the declaration and the redundant
// self-assignment. A cell is accepted only when the binding is never used
// before it holds `this`, is never reassigned anywhere else, and does not leak
// through raw text.
func constructorReceiverCellNames(stmts []Stmt) (map[string]bool, map[int]bool) {
	cells := map[string]bool{}
	drop := map[int]bool{}
	if len(stmts) == 0 {
		return cells, drop
	}
	rawRefs := rawIdentRefs(stmts)
	for i, s := range stmts {
		l, ok := s.(*Let)
		if !ok || l.Name == "" || !strings.HasPrefix(l.Name, "$lex") {
			continue
		}
		name := l.Name
		if _, dup := cells[name]; dup {
			continue
		}
		if rawRefs[name] {
			continue
		}
		declThis := false
		declOK := false
		switch v := l.Value.(type) {
		case nil:
			declOK = true
		case *Var:
			switch v.Name {
			case "this":
				declOK = true
				declThis = true
			case "a2":
				declOK = true
			}
		}
		if !declOK {
			continue
		}
		selfIdx := -1
		bad := false
		for j := i + 1; j < len(stmts); j++ {
			a, ok := stmts[j].(*Assign)
			if !ok {
				continue
			}
			target, ok := a.Target.(*Var)
			if !ok || target.Name != name {
				continue
			}
			rhs, ok := a.Value.(*Var)
			if !ok || rhs.Name != "this" || selfIdx >= 0 {
				bad = true
				break
			}
			selfIdx = j
		}
		if bad || (!declThis && selfIdx < 0) {
			continue
		}
		expectedWrites := 0
		if selfIdx >= 0 {
			expectedWrites = 1
		}
		if countBareVarAssignments(stmts, name) != expectedWrites {
			continue
		}
		beforeEnd := len(stmts)
		if selfIdx >= 0 {
			beforeEnd = selfIdx
		}
		if stmtsMentionVar(stmts[i+1:beforeEnd], name) {
			continue
		}
		cells[name] = true
		drop[i] = true
		if selfIdx >= 0 {
			drop[selfIdx] = true
		}
	}
	return cells, drop
}

func countBareVarAssignments(stmts []Stmt, name string) int {
	count := 0
	forEachStmt(stmts, func(s Stmt) {
		a, ok := s.(*Assign)
		if !ok {
			return
		}
		if v, ok := a.Target.(*Var); ok && v.Name == name {
			count++
		}
	})
	return count
}

func stmtsMentionVar(stmts []Stmt, name string) bool {
	found := false
	walkBody(stmts, func(e Expr) {
		if v, ok := e.(*Var); ok && v.Name == name {
			found = true
		}
	}, nil)
	return found
}

// normalizeConstructorReceiverCells rewrites compiler receiver cells in a
// constructor body to `this`, dropping the dead declaration and self
// assignment. It returns the original slice when no cell matches.
func normalizeConstructorReceiverCells(stmts []Stmt) ([]Stmt, bool) {
	cells, drop := constructorReceiverCellNames(stmts)
	if len(cells) == 0 {
		return stmts, false
	}
	out := make([]Stmt, 0, len(stmts))
	for i, s := range stmts {
		if drop[i] {
			continue
		}
		out = append(out, s)
	}
	renames := make(map[string]string, len(cells))
	for name := range cells {
		renames[name] = "this"
	}
	return renameStmts(out, renames), true
}

func hasConstructorReceiverCell(stmts []Stmt) bool {
	cells, _ := constructorReceiverCellNames(stmts)
	return len(cells) > 0
}

// constructorHasCompilerScaffold reports whether the constructor carries
// ArkUI template scaffolding (finalizeConstruction, setInitiallyProvidedValue,
// paramsGenerator_ or the elmtId/paramsLambda locals).
func constructorHasCompilerScaffold(stmts []Stmt) bool {
	found := false
	forEachStmt(stmts, func(s Stmt) {
		if found {
			return
		}
		switch x := s.(type) {
		case *Let:
			if isScaffoldLocalName(x.Name) {
				found = true
			}
		case *ExprStmt:
			if arkuiIsThisCall(x.Value, "finalizeConstruction") || arkuiIsThisCall(x.Value, "setInitiallyProvidedValue") {
				found = true
			}
		case *Assign:
			if isParamsGeneratorAssign(x) {
				found = true
			}
		}
	})
	return found
}

func isParamsGeneratorAssign(a *Assign) bool {
	if a == nil {
		return false
	}
	p, ok := a.Target.(*Prop)
	if !ok || p.Name != "paramsGenerator_" {
		return false
	}
	v, ok := p.Obj.(*Var)
	return ok && v.Name == "this"
}

func isDeadTempInit(e Expr) bool {
	_, ok := literalInitializer(e)
	return ok
}

// constructorFieldInitExpr renders one constructor field assignment as a
// class field initializer. Literals, arrays, objects, simple constant
// expressions and same-group lambda methods are representable.
func constructorFieldInitExpr(f *abc.File, c *abc.Class, m *abc.Method, cache *methodCache, names methodNames, locals map[string]bool, value Expr) (string, string, *abc.Method, bool) {
	if text, ok := literalInitializer(value); ok {
		return text, fieldTypeForValue(value), nil, true
	}
	if typ, ok := moduleEnumMemberType(moduleEnumMembersForMethod(f, cache, m), value); ok {
		return exprString(value), typ, nil, true
	}
	if v, ok := value.(*Var); ok {
		if lm := findLambdaMethodForField(f, c, m, cache, names, cName(c), v.Name); lm != nil {
			if arrow, ok := renderLambdaArrow(f, lm, cache); ok {
				return arrow, "any", lm, true
			}
			return "", "", nil, false
		}
	}
	if safeFieldInitExpr(value, locals) {
		return exprString(value), fieldTypeForValue(value), nil, true
	}
	return "", "", nil, false
}

func cName(c *abc.Class) string {
	if c == nil {
		return ""
	}
	return c.Name
}

// isSyntheticArgName reports whether name is one of the decompiler's rendered
// argument placeholders (arg0, arg1, ...). Such names denote method parameters
// and must never be treated as free globals when hoisting initializers.
func isSyntheticArgName(name string) bool {
	if len(name) < 4 || !strings.HasPrefix(name, "arg") {
		return false
	}
	for i := 3; i < len(name); i++ {
		if name[i] < '0' || name[i] > '9' {
			return false
		}
	}
	return true
}

// safeFieldInitExpr recognizes side-effect-free constant expressions that can
// move to a class field initializer without capturing constructor locals.
func safeFieldInitExpr(e Expr, locals map[string]bool) bool {
	switch x := e.(type) {
	case nil:
		return true
	case *Const:
		_, ok := literalInitializer(x)
		return ok
	case *Var:
		name := x.Name
		if name == "" || name == "this" || name == "super" || name == "args" || name == "arguments" {
			return false
		}
		if isArgVarName(name) || isSyntheticArgName(name) || strings.HasPrefix(name, "$") || locals[name] {
			return false
		}
		return true
	case *Prop:
		return validIdent(x.Name) && safeFieldInitExpr(x.Obj, locals)
	case *Index:
		return safeFieldInitExpr(x.Obj, locals) && safeFieldInitExpr(x.Idx, locals)
	case *ArrayLit:
		for i, el := range x.Elems {
			if i < len(x.Spread) && x.Spread[i] {
				return false
			}
			if !safeFieldInitExpr(el, locals) {
				return false
			}
		}
		return true
	case *ObjectLit:
		for _, fl := range x.Fields {
			if !safeFieldInitExpr(fl.Value, locals) {
				return false
			}
		}
		return true
	case *Un:
		switch x.Op {
		case "-", "+", "!", "~", "typeof":
		default:
			return false
		}
		return safeFieldInitExpr(x.X, locals)
	case *Bin:
		switch x.Op {
		case "in", "instanceof":
			return false
		}
		return safeFieldInitExpr(x.L, locals) && safeFieldInitExpr(x.R, locals)
	case *Ternary:
		return safeFieldInitExpr(x.Cond, locals) && safeFieldInitExpr(x.Then, locals) && safeFieldInitExpr(x.Else, locals)
	case *Cast:
		return safeFieldInitExpr(x.X, locals)
	}
	return false
}

// constructorHoistInitsInClass is the class-aware implementation of
// constructorHoistInits. It accepts a normalized constructor body whose only
// effects are field initializers plus recognized compiler scaffolding.
func constructorHoistInitsInClass(f *abc.File, c *abc.Class, m *abc.Method, cache *methodCache, names methodNames) (bool, []ctorFieldInit) {
	if m == nil || !m.IsConstructor() || m.Code == nil || cache == nil {
		return false, nil
	}
	if m.AccessFlags&(accessPrivate|accessProtected) != 0 {
		return false, nil
	}
	e := cache.get(f, m)
	if e == nil || e.err != nil || e.res == nil {
		return false, nil
	}
	w := cachedBodyRewrite(m, e)
	if len(w.params) > 0 {
		return false, nil
	}
	stmts := e.normalizedStmts(f, m, cache)
	stmts, _ = normalizeConstructorReceiverCells(stmts)
	compilerCtor := constructorHasCompilerScaffold(stmts)
	if !compilerCtor {
		n := int(m.Code.NumArgs)
		hidden := hiddenArgCount(m, n)
		if hidden > 0 && n > hidden {
			return false, nil
		}
		if hidden == 0 && n > 0 {
			return false, nil
		}
	}
	allRefs := referencedNames(stmts)
	locals := map[string]bool{}
	for name := range arkuiMethodParamNames(m, w) {
		locals[name] = true
	}
	forEachStmt(stmts, func(s Stmt) {
		switch x := s.(type) {
		case *Let:
			if x.Name != "" {
				locals[x.Name] = true
			}
		case *ForOf:
			if x.Decl != "" {
				locals[x.Decl] = true
			}
		case *Try:
			for _, catch := range x.Catches {
				if catch.Param != "" {
					locals[catch.Param] = true
				}
			}
		}
	})
	var out []ctorFieldInit
	seen := map[string]bool{}
	sawReturn := false
	for _, s := range stmts {
		if sawReturn {
			if _, ok := s.(*Comment); !ok {
				return false, nil
			}
			continue
		}
		switch x := s.(type) {
		case *Comment:
			continue
		case *Return:
			if !moduleTrivialDefaultReturn(x.Value) {
				return false, nil
			}
			sawReturn = true
		case *Let:
			if compilerCtor && isScaffoldLocalName(x.Name) {
				continue
			}
			if strings.HasPrefix(x.Name, "$t") && x.Value != nil && !allRefs[x.Name] && isDeadTempInit(x.Value) {
				continue
			}
			return false, nil
		case *ExprStmt:
			if compilerCtor && (arkuiIsSuperCall(x.Value) || arkuiIsThisCall(x.Value, "finalizeConstruction") || arkuiIsThisCall(x.Value, "setInitiallyProvidedValue")) {
				continue
			}
			return false, nil
		case *If:
			if compilerCtor && arkuiScaffoldIf(x) {
				continue
			}
			return false, nil
		case *Assign:
			if compilerCtor && isParamsGeneratorAssign(x) {
				continue
			}
			name, ok := fieldTargetName(x.Target, map[string]bool{"this": true}, "")
			if !ok || !validClassFieldName(name) || seen[name] {
				return false, nil
			}
			initText, typ, lambda, ok := constructorFieldInitExpr(f, c, m, cache, names, locals, x.Value)
			if !ok {
				return false, nil
			}
			seen[name] = true
			out = append(out, ctorFieldInit{name: name, typ: typ, initText: initText, lambda: lambda})
		default:
			return false, nil
		}
	}
	if len(out) == 0 && !compilerCtor {
		return false, nil
	}
	return true, out
}

// renderLambdaArrow renders a same-group lambda method as a field initializer
// arrow. Simple bodies keep the compact single-line form; complex bodies render
// as a block arrow with parameter/local bindings so no dangling $lambda
// reference remains.
func renderLambdaArrow(f *abc.File, m *abc.Method, cache *methodCache) (string, bool) {
	if text, ok := renderSimpleLambdaArrow(f, m, cache); ok {
		return text, ok
	}
	if m == nil || m.Code == nil || cache == nil {
		return "", false
	}
	e := cache.get(f, m)
	if e == nil || e.err != nil || e.res == nil {
		return "", false
	}
	w := cachedBodyRewrite(m, e)
	stmts := e.normalizedStmts(f, m, cache)
	if len(stmts) == 0 {
		return "", false
	}
	var b strings.Builder
	if stmtsHaveAwait(stmts) {
		b.WriteString("async ")
	}
	b.WriteString("(")
	b.WriteString(w.paramList())
	b.WriteString(") => {\n")
	mt := methodTypesForEntry(f, m, e)
	argNames := map[string]bool{}
	if m.Code != nil && m.Code.NumArgs > 0 {
		n := int(m.Code.NumArgs)
		for i := range n {
			argNames[argVarName(i)] = true
		}
		if !w.realParams {
			read := referencedNames(stmts)
			for i := range n {
				if i == w.skipArg {
					continue
				}
				orig := argVarName(i)
				name := orig
				if renamed, ok := w.renames[orig]; ok {
					name = renamed
				}
				if !read[name] {
					continue
				}
				writeIndent(&b, 2)
				b.WriteString("let ")
				b.WriteString(name)
				if i < len(mt.Params) && mt.Params[i] != "" {
					b.WriteString(": ")
					b.WriteString(mt.Params[i])
				}
				fmt.Fprintf(&b, " = args[%d];\n", i)
			}
		}
	}
	var locals []string
	for _, d := range e.res.Decls {
		if d != "" && !argNames[d] && !w.aliases[d] {
			locals = append(locals, d)
		}
	}
	if len(locals) > 0 {
		writeIndent(&b, 2)
		b.WriteString("let ")
		for i, d := range locals {
			if i > 0 {
				b.WriteString(", ")
			}
			b.WriteString(d)
			b.WriteString(": ")
			typ := e.res.DeclTypes[d]
			if typ == "" {
				typ = "any"
			}
			b.WriteString(typ)
		}
		b.WriteString(";\n")
	}
	for _, s := range stmts {
		s.writeStmt(&b, 2)
	}
	b.WriteString("  }")
	return b.String(), true
}
