package decomp

import (
	"strconv"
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

type moduleMainContext struct {
	f       *abc.File
	c       *abc.Class
	cache   *methodCache
	layout  moduleLayout
	lexVars map[int]*modVarDecl
	byName  map[string]*modVarDecl
	decls   map[string]bool
	enums   map[string]bool
}

func newModuleMainContext(f *abc.File, c *abc.Class, m *abc.Method, cache *methodCache) *moduleMainContext {
	ctx := &moduleMainContext{
		f:       f,
		c:       c,
		cache:   cache,
		lexVars: map[int]*modVarDecl{},
		byName:  map[string]*modVarDecl{},
		decls:   map[string]bool{},
		enums:   map[string]bool{},
	}
	if c == nil {
		return ctx
	}
	ctx.layout = buildModuleLayout(c, nil)
	if !ctx.layout.failSafe {
		names := moduleClassMethodNames(c, ctx.layout)
		for _, t := range ctx.layout.tops {
			if !t.named && !t.reachable {
				continue
			}
			if name, ok := names.byPtr[t.method]; ok && name != "" {
				ctx.decls[name] = true
			}
		}
		for _, e := range ctx.layout.enums {
			if name, ok := names.byPtr[e.method]; ok && name != "" {
				ctx.decls[name] = true
				if _, isEnum := extractModuleEnum(f, e.method); isEnum {
					ctx.enums[name] = true
				}
			}
		}
		for i := range ctx.layout.groups {
			if name := ctx.layout.groups[i].name; name != "" {
				ctx.decls[name] = true
			}
		}
	}
	for _, d := range moduleVarsForFuncMain(f, c, m) {
		if d == nil || d.name == "" {
			continue
		}
		ctx.byName[d.name] = d
		if !d.moduleSlot {
			ctx.lexVars[d.slot] = d
		}
	}
	return ctx
}

func (ctx *moduleMainContext) coversVarValue(name string, value Expr) bool {
	d := ctx.byName[name]
	return d != nil && d.value != nil && value != nil && exprString(d.value) == exprString(value)
}

// letRepresented recognizes a module declaration that module_vars.go recovered
// and renderModuleVars emits at file scope. Declaration-only lets and lets
// carrying the recovered initializer are both wiring, not user work.
func (ctx *moduleMainContext) letRepresented(l *Let) bool {
	if l == nil || l.Name == "" {
		return false
	}
	d := ctx.byName[l.Name]
	if d == nil {
		return false
	}
	if l.Value == nil || moduleIsUndefinedExpr(l.Value) {
		return true
	}
	return d.value != nil && exprString(d.value) == exprString(l.Value)
}

// exprRepresented recognizes a standalone expression that matches the
// initializer of a recovered module binding. The emitter's dead-store cleanup
// leaves effectful initializers as expression statements; the file-scope
// declaration executes the same expression.
func (ctx *moduleMainContext) exprRepresented(e Expr, budget map[string]int) bool {
	if e == nil {
		return false
	}
	s := exprString(e)
	if budget[s] <= 0 {
		return false
	}
	budget[s]--
	return true
}

func moduleMainStmtsPure(f *abc.File, c *abc.Class, m *abc.Method, cache *methodCache) bool {
	stmts, _, ok := normalizedMethodStmts(f, m, cache)
	if !ok {
		return false
	}
	ctx := newModuleMainContext(f, c, m, cache)
	exprBudget := map[string]int{}
	for _, d := range ctx.byName {
		if d != nil && d.value != nil {
			exprBudget[exprString(d.value)]++
		}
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
			if !moduleTrivialWiringLet(x) && !ctx.letRepresented(x) {
				return false
			}
		case *Assign:
			if moduleMainExportAssign(f, c, x) {
				continue
			}
			if !ctx.assignRepresented(x) {
				return false
			}
		case *ExprStmt:
			if moduleMainStaticInitCall(f, c, x.Value, cache) {
				continue
			}
			if ctx.enumInitCall(x.Value) {
				continue
			}
			if ctx.exprRepresented(x.Value, exprBudget) {
				continue
			}
			return false
		case *If:
			if !ctx.enumInitIf(x) {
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

// assignRepresented recognizes compiler wiring whose effect is already present
// in the rendered declarations: module constant initializers recovered by
// module_vars.go, function/enum/class bindings stored in the module lexical
// environment, and export placeholders for recovered enums/constants.
func (ctx *moduleMainContext) assignRepresented(x *Assign) bool {
	if x == nil {
		return false
	}
	switch t := x.Target.(type) {
	case *Prop:
		obj, ok := t.Obj.(*Var)
		if !ok || obj.Name != "exports" || t.Name == "" {
			return false
		}
		if !moduleMainExportExists(ctx.f, ctx.c, t.Name) {
			return false
		}
		if ctx.enums[t.Name] && (x.Value == nil || moduleIsUndefinedExpr(x.Value)) {
			return true
		}
		if ctx.coversVarValue(t.Name, x.Value) {
			return true
		}
		return false
	case *Var:
		if level, slot, ok := moduleLexSlotName(t.Name); ok && level == 0 {
			if d := ctx.lexVars[slot]; d != nil && x.Value != nil && exprString(d.value) == exprString(x.Value) {
				return true
			}
		}
		if ctx.coversVarValue(t.Name, x.Value) {
			return true
		}
		if v, ok := x.Value.(*Var); ok && ctx.decls[v.Name] {
			return true
		}
		return false
	}
	return false
}

func moduleMainExportExists(f *abc.File, c *abc.Class, exportName string) bool {
	if f == nil || c == nil {
		return false
	}
	md := f.ModuleDataForClass(c)
	if md == nil {
		return false
	}
	for _, ex := range md.Exports {
		if ex.Kind != "local" {
			continue
		}
		if ex.ExportName == exportName || (ex.ExportName == "" && ex.LocalName == exportName) {
			return true
		}
	}
	return false
}

func moduleIsUndefinedExpr(e Expr) bool {
	switch v := e.(type) {
	case *Const:
		return strings.TrimSpace(v.Text) == "undefined"
	case *Var:
		return v.Name == "undefined"
	}
	return false
}

func moduleLexSlotName(name string) (level, slot int, ok bool) {
	rest, found := strings.CutPrefix(name, "$lex")
	if !found {
		return 0, 0, false
	}
	a, b, found := strings.Cut(rest, "_")
	if !found {
		return 0, 0, false
	}
	level, err := strconv.Atoi(a)
	if err != nil {
		return 0, 0, false
	}
	slot, err = strconv.Atoi(b)
	if err != nil {
		return 0, 0, false
	}
	return level, slot, true
}

func moduleTempName(name string) bool {
	if strings.HasPrefix(name, "$") {
		return true
	}
	if len(name) > 1 && name[0] == 'v' {
		for _, r := range name[1:] {
			if r < '0' || r > '9' {
				return false
			}
		}
		return true
	}
	return false
}

func (ctx *moduleMainContext) enumInitCall(e Expr) bool {
	call, ok := e.(*Call)
	if !ok || call == nil {
		return false
	}
	callee, ok := call.Callee.(*Var)
	if !ok || !ctx.enums[callee.Name] {
		return false
	}
	if len(call.Args) > 1 {
		return false
	}
	if len(call.Args) == 1 {
		arg, ok := call.Args[0].(*Var)
		if !ok || !moduleTempName(arg.Name) {
			return false
		}
	}
	return true
}

func (ctx *moduleMainContext) enumInitIf(x *If) bool {
	if x == nil {
		return false
	}
	cond, ok := x.Cond.(*Var)
	if !ok || !ctx.enums[cond.Name] {
		return false
	}
	if len(x.Then) == 0 && len(x.Else) == 0 {
		return false
	}
	if !ctx.enumInitBranch(x.Then, cond.Name) || !ctx.enumInitBranch(x.Else, cond.Name) {
		return false
	}
	return true
}

func (ctx *moduleMainContext) enumInitBranch(stmts []Stmt, enumName string) bool {
	for _, s := range stmts {
		switch x := s.(type) {
		case *Comment:
			continue
		case *Let:
			if !moduleTempName(x.Name) {
				return false
			}
			if x.Value == nil {
				continue
			}
			if _, ok := literalInitializer(x.Value); !ok {
				if v, ok := x.Value.(*Var); !ok || !moduleTempName(v.Name) {
					return false
				}
			}
		case *Assign:
			switch t := x.Target.(type) {
			case *Var:
				if !moduleTempName(t.Name) {
					return false
				}
				switch v := x.Value.(type) {
				case *Var:
					if v.Name != enumName && !moduleTempName(v.Name) {
						return false
					}
				default:
					if _, ok := literalInitializer(x.Value); !ok {
						return false
					}
				}
			case *Prop:
				obj, ok := t.Obj.(*Var)
				if !ok || obj.Name != "exports" || t.Name != enumName {
					return false
				}
				if x.Value == nil {
					continue
				}
				if _, ok := literalInitializer(x.Value); ok {
					continue
				}
				if v, ok := x.Value.(*Var); ok && moduleTempName(v.Name) {
					continue
				}
				return false
			default:
				return false
			}
		default:
			return false
		}
	}
	return true
}

// moduleTempPureExpr reports whether a compiler-temp initializer has no calls,
// construction, or property access that could carry observable side effects.
func moduleTempPureExpr(e Expr) bool {
	switch x := e.(type) {
	case nil, *Const:
		return true
	case *Var:
		return x.Name != ""
	case *Un:
		return moduleTempPureExpr(x.X)
	case *Bin:
		return moduleTempPureExpr(x.L) && moduleTempPureExpr(x.R)
	case *Index:
		return moduleTempPureExpr(x.Obj) && moduleTempPureExpr(x.Idx)
	case *ArrayLit:
		for i, el := range x.Elems {
			if i < len(x.Spread) && x.Spread[i] {
				return false
			}
			if !moduleTempPureExpr(el) {
				return false
			}
		}
		return true
	case *ObjectLit:
		for _, fl := range x.Fields {
			if !moduleTempPureExpr(fl.Value) {
				return false
			}
		}
		return true
	}
	return false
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
	if strings.HasPrefix(l.Name, "$") && moduleTempPureExpr(l.Value) {
		return true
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
	res := analyzeStaticInitializer(f, c, sim, cache, names, className, moduleEnumMembersForClass(f, c))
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
