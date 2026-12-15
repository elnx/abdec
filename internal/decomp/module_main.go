package decomp

import (
	"strings"

	"github.com/elnx/abdec/internal/abc"
)

// suppressPureModuleMain implements suppressModuleMainExtra. Every statement in
// func_main_0 must be a compiler wiring operation that is already represented
// in the rendered output. Anything else (user calls, assignments, control
// flow, unverified exports, unrecovered static initializers) keeps moduleMain.
func suppressPureModuleMain(f *abc.File, c *abc.Class, cache *methodCache) bool {
	if f == nil || c == nil || cache == nil {
		return false
	}
	seen := false
	for _, m := range c.Methods {
		if m == nil || m.Name != "func_main_0" || m.Code == nil {
			continue
		}
		seen = true
		if !moduleMainStmtsPure(f, c, m, cache) {
			return false
		}
	}
	return seen
}

func moduleMainStmtsPure(f *abc.File, c *abc.Class, m *abc.Method, cache *methodCache) bool {
	stmts, _, ok := normalizedMethodStmts(f, m, cache)
	if !ok {
		return false
	}
	for _, s := range stmts {
		switch x := s.(type) {
		case *Comment:
			continue
		case *Return:
			if moduleTrivialDefaultReturn(x.Value) {
				continue
			}
			return false
		case *Let:
			if !moduleTrivialWiringLet(x) {
				return false
			}
		case *Assign:
			if !moduleMainExportAssign(f, c, x) {
				return false
			}
		case *ExprStmt:
			if !moduleMainStaticInitCall(f, c, x.Value, cache) {
				return false
			}
		case *RawStmt:
			if strings.TrimSpace(x.Text) == "" {
				continue
			}
			return false
		default:
			return false
		}
	}
	return true
}

func moduleTrivialWiringLet(l *Let) bool {
	if l == nil || l.Name == "" {
		return false
	}
	// Only compiler/argument plumbing may be ignored here. A user declaration
	// can carry observable binding state or rely on initializer side effects.
	if _, ok := argIndex(l.Name, 64); !ok && !strings.HasPrefix(l.Name, "$") {
		return false
	}
	switch v := l.Value.(type) {
	case nil:
		return true
	case *Const:
		return true
	case *Var:
		return v.Name == "undefined"
	case *Index:
		obj, ok := v.Obj.(*Var)
		if !ok || obj.Name != "args" {
			return false
		}
		_, ok = v.Idx.(*Const)
		return ok
	case *Prop:
		obj, ok := v.Obj.(*Var)
		return ok && obj.Name == "args"
	}
	return false
}

func moduleMainExportAssign(f *abc.File, c *abc.Class, a *Assign) bool {
	if a == nil {
		return false
	}
	prop, ok := a.Target.(*Prop)
	if !ok {
		return false
	}
	obj, ok := prop.Obj.(*Var)
	if !ok || obj.Name != "exports" || prop.Name == "" {
		return false
	}
	local, ok := a.Value.(*Var)
	if !ok || local.Name == "" {
		return false
	}
	md := f.ModuleDataForClass(c)
	if md == nil {
		return false
	}
	for _, ex := range md.Exports {
		if ex.Kind != "local" || ex.LocalName != local.Name {
			continue
		}
		if ex.ExportName == prop.Name || (ex.ExportName == "" && prop.Name == local.Name) {
			return true
		}
	}
	return false
}

func moduleMainStaticInitCall(f *abc.File, c *abc.Class, e Expr, cache *methodCache) bool {
	className, ok := staticInitializerCallClass(e)
	if !ok {
		return false
	}
	sim := findStaticInitializerForClass(c, className)
	if sim == nil {
		return false
	}
	names := classMethodNames(c)
	res := analyzeStaticInitializer(f, c, sim, cache, names, className)
	return res.pure
}

func staticInitializerCallClass(e Expr) (string, bool) {
	call, ok := e.(*Call)
	if !ok || len(call.Args) != 1 {
		return "", false
	}
	prop, ok := call.Callee.(*Prop)
	if !ok || prop.Name != "call" {
		return "", false
	}
	obj, ok := prop.Obj.(*Var)
	if !ok || obj.Name != "static_initializer" {
		return "", false
	}
	arg, ok := call.Args[0].(*Var)
	if !ok || arg.Name == "" {
		return "", false
	}
	return arg.Name, true
}

func findStaticInitializerForClass(c *abc.Class, className string) *abc.Method {
	if c == nil || className == "" {
		return nil
	}
	var matches []*abc.Method
	for _, m := range c.Methods {
		if !isStaticInitializerMethod(m) {
			continue
		}
		key := methodGroupKey(m.Name)
		if key == "" {
			if c.Name == className {
				matches = append(matches, m)
			}
			continue
		}
		for _, cm := range c.Methods {
			if cm == nil || !strings.Contains(cm.Name, "=#") || methodGroupKey(cm.Name) != key {
				continue
			}
			if moduleConstructorClassName(cm.Name) == className {
				matches = append(matches, m)
				break
			}
		}
	}
	if len(matches) == 1 {
		return matches[0]
	}
	if len(matches) == 0 {
		// Fail-safe records may only contain a single unnamed group; accept a
		// lone static_initializer when the call names the record class.
		var lone []*abc.Method
		for _, m := range c.Methods {
			if isStaticInitializerMethod(m) {
				lone = append(lone, m)
			}
		}
		if len(lone) == 1 && c.Name == className {
			return lone[0]
		}
	}
	return nil
}
