package decomp

import "github.com/elnx/abdec/internal/abc"

// prepareModuleStaticInitializers rewrites static_initializer.call(Class)
// wrappers in func_main_0 so the rendered module initializer never references
// the compiler-only static_initializer intrinsic.
//
// When the static initializer was fully recovered as class field initializers
// the wrapper is removed. When it has not been recovered (for example a static
// field initialized with a constructor call), the wrapper is replaced by
// explicit Class.field assignments at the same program point. Anything that
// cannot be translated safely is left untouched so moduleMain stays explicit.
func prepareModuleStaticInitializers(f *abc.File, c *abc.Class, m *abc.Method, cache *methodCache) {
	if f == nil || c == nil || m == nil || cache == nil || m.Name != "func_main_0" {
		return
	}
	e := cache.get(f, m)
	if e == nil || e.err != nil || e.res == nil {
		return
	}
	stmts := e.res.Stmts
	if len(stmts) == 0 {
		return
	}
	out := make([]Stmt, 0, len(stmts))
	changed := false
	for _, s := range stmts {
		es, ok := s.(*ExprStmt)
		if !ok {
			out = append(out, s)
			continue
		}
		className, ok := staticInitializerCallClass(es.Value)
		if !ok {
			out = append(out, s)
			continue
		}
		if repl, handled := moduleStaticInitReplacement(f, c, className, cache); handled {
			out = append(out, repl...)
			changed = true
			continue
		}
		out = append(out, s)
	}
	if changed {
		e.res.Stmts = out
		e.invalidateNormalized()
	}
}

func moduleStaticInitReplacement(f *abc.File, c *abc.Class, className string, cache *methodCache) ([]Stmt, bool) {
	if className == "" || !validIdent(className) || isReservedWord(className) {
		return nil, false
	}
	sim := findStaticInitializerForClass(c, className)
	if sim == nil {
		return nil, false
	}
	names := classMethodNamesCached(f, c)
	res := analyzeStaticInitializer(f, c, sim, cache, names, className, moduleEnumMembersForClass(f, cache, c))
	if res.pure {
		// Every assignment is already rendered as a class field initializer.
		return nil, true
	}
	return moduleStaticInitExplicitAssignments(f, c, sim, cache, className)
}

// moduleStaticInitExplicitAssignments translates a static initializer method
// whose assignments were not hoisted into class field declarations. Only a
// straight-line list of receiver field assignments is accepted; callers keep
// the original wrapper when anything else is present.
func moduleStaticInitExplicitAssignments(f *abc.File, c *abc.Class, sim *abc.Method, cache *methodCache, className string) ([]Stmt, bool) {
	if sim == nil || sim.Code == nil || cache == nil {
		return nil, false
	}
	e := cache.get(f, sim)
	if e == nil || e.err != nil || e.res == nil {
		return nil, false
	}
	stmts := e.normalizedStmts(f, sim, cache)
	recv := staticInitializerReceiverNames(sim, e.res.Stmts)
	for _, s := range stmts {
		l, ok := s.(*Let)
		if !ok || l.Value == nil {
			continue
		}
		if v, ok := l.Value.(*Var); ok && (recv[v.Name] || v.Name == className) {
			recv[l.Name] = true
		}
	}
	forbidden := map[string]bool{"this": true, "args": true}
	for name := range recv {
		forbidden[name] = true
	}
	for i := range int(sim.Code.NumArgs) {
		forbidden[argVarName(i)] = true
	}
	var out []Stmt
	for _, s := range stmts {
		switch x := s.(type) {
		case *Comment:
			continue
		case *Return:
			if !moduleTrivialDefaultReturn(x.Value) {
				return nil, false
			}
		case *Let:
			if x.Name != "" && recv[x.Name] {
				if v, ok := x.Value.(*Var); ok && (recv[v.Name] || v.Name == className) {
					continue
				}
			}
			return nil, false
		case *Assign:
			name, ok := fieldTargetName(x.Target, recv, className)
			if !ok || !validClassFieldName(name) || x.Value == nil {
				return nil, false
			}
			if exprHasLocalVar(x.Value, forbidden) {
				return nil, false
			}
			out = append(out, &Assign{
				Target: &Prop{Obj: varExpr(className), Name: name},
				Value:  x.Value,
			})
		default:
			return nil, false
		}
	}
	if len(out) == 0 {
		return nil, false
	}
	return out, true
}
