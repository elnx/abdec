package decomp

import (
	"strconv"
	"strings"

	"github.com/elnx/abdec/internal/abc"
)

// moduleMainDecompiledDecls recovers module-scope pure literal bindings that
// the compiler inlined into a register during func_main_0 and therefore did
// not store into a lexical or module slot. Only a normalized top-level let
// with a side-effect-free literal initializer and a source-visible name is
// accepted; anything else stays in moduleMain.
func moduleMainDecompiledDecls(f *abc.File, c *abc.Class, m *abc.Method, cache *methodCache) []*modVarDecl {
	if f == nil || c == nil || m == nil || cache == nil || m.Name != "func_main_0" {
		return nil
	}
	stmts, _, ok := normalizedMethodStmts(f, m, cache)
	if !ok {
		return nil
	}
	declared := moduleDeclaredNames(c)
	seen := map[string]bool{}
	var out []*modVarDecl
	for _, s := range stmts {
		l, ok := s.(*Let)
		if !ok || l == nil || l.Name == "" || l.Value == nil {
			continue
		}
		name := l.Name
		if !validIdent(name) || isReservedWord(name) || moduleTempName(name) || declared[name] || seen[name] {
			continue
		}
		if _, ok := argIndex(name, 64); ok {
			continue
		}
		if _, ok := literalInitializer(l.Value); !ok {
			continue
		}
		typ := l.Type
		if typ == "" {
			typ = inferType(l.Value)
		}
		out = append(out, &modVarDecl{slot: -1, name: name, typ: typ, value: l.Value})
		seen[name] = true
	}
	return out
}

// appendDecompiledModuleVars merges pure bindings recovered from func_main_0
// statements into the bytecode-recovered module declarations.
func appendDecompiledModuleVars(f *abc.File, classes []*abc.Class, cache *methodCache, decls []*modVarDecl) []*modVarDecl {
	if f == nil || cache == nil || len(classes) == 0 {
		return decls
	}
	byName := make(map[string]*modVarDecl, len(decls))
	for _, d := range decls {
		if d != nil && d.name != "" {
			byName[d.name] = d
		}
	}
	for _, c := range classes {
		if c == nil {
			continue
		}
		for _, m := range c.Methods {
			if m == nil || m.Name != "func_main_0" || m.Code == nil || len(m.Code.Bytes) == 0 {
				continue
			}
			for _, d := range moduleMainDecompiledDecls(f, c, m, cache) {
				if d == nil || d.name == "" {
					continue
				}
				if prev := byName[d.name]; prev != nil {
					if exprString(prev.value) == exprString(d.value) {
						continue
					}
					continue
				}
				byName[d.name] = d
				decls = append(decls, d)
			}
		}
	}
	return decls
}

// moduleExprKey renders an expression after substituting recovered module
// bindings and temporary compiler aliases that hold concrete expressions.
// This lets moduleMain statement patterns compare equal even when the emitter
// kept a binding or temporary reference while bytecode simulation folded the
// same value.
func (ctx *moduleMainContext) exprKey(e Expr) string {
	if ctx == nil || e == nil {
		return ""
	}
	return exprString(unwrapPerfResourceRefExpr(moduleInlineModuleVars(e, ctx.byName, ctx.aliases, nil)))
}

func moduleInlineModuleVars(e Expr, byName map[string]*modVarDecl, aliases map[string]Expr, seen map[string]bool) Expr {
	if e == nil {
		return nil
	}
	if seen == nil {
		seen = map[string]bool{}
	}
	switch x := e.(type) {
	case *Var:
		if alias, ok := aliases[x.Name]; ok && alias != nil && !seen[x.Name] {
			seen[x.Name] = true
			out := moduleInlineModuleVars(alias, byName, aliases, seen)
			delete(seen, x.Name)
			return out
		}
		d := byName[x.Name]
		if d == nil || d.value == nil || seen[x.Name] {
			return x
		}
		seen[x.Name] = true
		out := moduleInlineModuleVars(d.value, byName, aliases, seen)
		delete(seen, x.Name)
		return out
	case *Prop:
		return &Prop{Obj: moduleInlineModuleVars(x.Obj, byName, aliases, seen), Name: x.Name}
	case *Index:
		return &Index{
			Obj: moduleInlineModuleVars(x.Obj, byName, aliases, seen),
			Idx: moduleInlineModuleVars(x.Idx, byName, aliases, seen),
		}
	case *Call:
		args := make([]Expr, len(x.Args))
		for i := range x.Args {
			args[i] = moduleInlineModuleVars(x.Args[i], byName, aliases, seen)
		}
		return &Call{Callee: moduleInlineModuleVars(x.Callee, byName, aliases, seen), Args: args}
	case *New:
		args := make([]Expr, len(x.Args))
		for i := range x.Args {
			args[i] = moduleInlineModuleVars(x.Args[i], byName, aliases, seen)
		}
		return &New{Callee: moduleInlineModuleVars(x.Callee, byName, aliases, seen), Args: args}
	case *Bin:
		return &Bin{
			Op: x.Op,
			L:  moduleInlineModuleVars(x.L, byName, aliases, seen),
			R:  moduleInlineModuleVars(x.R, byName, aliases, seen),
		}
	case *Un:
		return &Un{Op: x.Op, X: moduleInlineModuleVars(x.X, byName, aliases, seen)}
	case *Ternary:
		return &Ternary{
			Cond: moduleInlineModuleVars(x.Cond, byName, aliases, seen),
			Then: moduleInlineModuleVars(x.Then, byName, aliases, seen),
			Else: moduleInlineModuleVars(x.Else, byName, aliases, seen),
		}
	case *ObjectLit:
		fields := make([]ObjectField, len(x.Fields))
		for i, f := range x.Fields {
			fields[i] = ObjectField{Key: f.Key, Value: moduleInlineModuleVars(f.Value, byName, aliases, seen)}
		}
		return &ObjectLit{Fields: fields}
	case *ArrayLit:
		elems := make([]Expr, len(x.Elems))
		for i := range x.Elems {
			elems[i] = moduleInlineModuleVars(x.Elems[i], byName, aliases, seen)
		}
		return &ArrayLit{Elems: elems, Spread: append([]bool(nil), x.Spread...)}
	case *Await:
		return &Await{X: moduleInlineModuleVars(x.X, byName, aliases, seen)}
	case *Cast:
		return &Cast{X: moduleInlineModuleVars(x.X, byName, aliases, seen), Type: x.Type}
	case *ProtocolExpr:
		return &ProtocolExpr{Kind: x.Kind, Target: moduleInlineModuleVars(x.Target, byName, aliases, seen), Variant: x.Variant}
	}
	return e
}

// markAliasesUsed clears pending status for temporary expressions referenced
// by e once that expression has been matched to a recovered module binding.
func (ctx *moduleMainContext) markAliasesUsed(e Expr) {
	if ctx == nil || e == nil || len(ctx.pending) == 0 {
		return
	}
	seen := map[string]bool{}
	var walk func(Expr)
	walk = func(e Expr) {
		if e == nil {
			return
		}
		switch x := e.(type) {
		case *Var:
			if ctx.pending[x.Name] {
				delete(ctx.pending, x.Name)
			}
			if alias, ok := ctx.aliases[x.Name]; ok && alias != nil && !seen[x.Name] {
				seen[x.Name] = true
				walk(alias)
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
			for _, f := range x.Fields {
				walk(f.Value)
			}
		case *ArrayLit:
			for _, el := range x.Elems {
				walk(el)
			}
		case *Await:
			walk(x.X)
		case *Cast:
			walk(x.X)
		case *ProtocolExpr:
			walk(x.Target)
		}
	}
	walk(e)
}

// matchedModuleLiteralBuild recognizes the decompiler's temporary literal
// build sequence ($t = []; $t[0] = ...) and returns the rebuilt expression
// plus the next statement index.
func (ctx *moduleMainContext) matchedModuleLiteralBuild(stmts []Stmt, i int) (int, Expr, bool) {
	if i < 0 || i >= len(stmts) || ctx == nil {
		return i, nil, false
	}
	l, ok := stmts[i].(*Let)
	if !ok || l == nil || l.Name == "" || l.Value == nil || !moduleTempName(l.Name) {
		return i, nil, false
	}
	switch v := l.Value.(type) {
	case *ArrayLit:
		if len(v.Elems) != 0 || len(v.Spread) != 0 {
			return i, nil, false
		}
		elems := make([]Expr, 0)
		j := i + 1
		for j < len(stmts) {
			a, ok := stmts[j].(*Assign)
			if !ok || a == nil || a.Value == nil {
				break
			}
			idx, ok := moduleTempArrayIndexTarget(a.Target, l.Name)
			if !ok || idx != len(elems) {
				break
			}
			elems = append(elems, a.Value)
			j++
		}
		if len(elems) == 0 {
			return i, nil, false
		}
		return j, &ArrayLit{Elems: elems}, true
	case *ObjectLit:
		if len(v.Fields) != 0 {
			return i, nil, false
		}
		fields := make([]ObjectField, 0)
		j := i + 1
		for j < len(stmts) {
			a, ok := stmts[j].(*Assign)
			if !ok || a == nil || a.Value == nil {
				break
			}
			key, ok := moduleTempPropTarget(a.Target, l.Name)
			if !ok {
				break
			}
			updated := false
			for k := range fields {
				if fields[k].Key == key {
					fields[k].Value = a.Value
					updated = true
					break
				}
			}
			if !updated {
				fields = append(fields, ObjectField{Key: key, Value: a.Value})
			}
			j++
		}
		if len(fields) == 0 {
			return i, nil, false
		}
		return j, &ObjectLit{Fields: fields}, true
	}
	return i, nil, false
}

func moduleTempArrayIndexTarget(target Expr, temp string) (int, bool) {
	idx, ok := target.(*Index)
	if !ok || idx == nil {
		return 0, false
	}
	obj, ok := idx.Obj.(*Var)
	if !ok || obj.Name != temp {
		return 0, false
	}
	c, ok := idx.Idx.(*Const)
	if !ok {
		return 0, false
	}
	n, err := strconv.Atoi(strings.TrimSpace(c.Text))
	if err != nil || n < 0 {
		return 0, false
	}
	return n, true
}

func moduleTempPropTarget(target Expr, temp string) (string, bool) {
	switch x := target.(type) {
	case *Prop:
		obj, ok := x.Obj.(*Var)
		if !ok || obj.Name != temp || x.Name == "" {
			return "", false
		}
		return x.Name, true
	case *Index:
		obj, ok := x.Obj.(*Var)
		if !ok || obj.Name != temp {
			return "", false
		}
		c, ok := x.Idx.(*Const)
		if !ok {
			return "", false
		}
		key := unquoteFieldKey(c.Text)
		if key == "" {
			return "", false
		}
		return key, true
	}
	return "", false
}

func (ctx *moduleMainContext) namesForKey(key string) []string {
	if ctx == nil || key == "" {
		return nil
	}
	var out []string
	for name, d := range ctx.byName {
		if d != nil && d.value != nil && ctx.exprKey(d.value) == key {
			out = append(out, name)
		}
	}
	return out
}
