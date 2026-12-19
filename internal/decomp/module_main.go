package decomp

import (
	"slices"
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
		prepareModuleStaticInitializers(f, c, m, cache)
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
	aliases map[string]Expr
	pending map[string]bool
	// perfTemps tracks compiler temporaries holding `$perfTracers[idx]`.
	perfTemps map[string]bool
}

func newModuleMainContext(f *abc.File, c *abc.Class, m *abc.Method, cache *methodCache) *moduleMainContext {
	ctx := &moduleMainContext{
		f:         f,
		c:         c,
		cache:     cache,
		lexVars:   map[int]*modVarDecl{},
		byName:    map[string]*modVarDecl{},
		decls:     map[string]bool{},
		enums:     map[string]bool{},
		aliases:   map[string]Expr{},
		pending:   map[string]bool{},
		perfTemps: map[string]bool{},
	}
	if c == nil {
		return ctx
	}
	ctx.layout = classLayoutBase(f, c)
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
				if _, isEnum := extractModuleEnumCached(f, cache, e.method); isEnum {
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
	for _, d := range moduleMainDecompiledDecls(f, c, m, cache) {
		if d == nil || d.name == "" || ctx.byName[d.name] != nil {
			continue
		}
		ctx.byName[d.name] = d
	}
	return ctx
}

func (ctx *moduleMainContext) coversVarValue(name string, value Expr) bool {
	d := ctx.byName[name]
	if d == nil || d.value == nil || value == nil {
		return false
	}
	if ctx.exprKey(d.value) != ctx.exprKey(value) {
		return false
	}
	ctx.markAliasesUsed(value)
	return true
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
	if d.value == nil || ctx.exprKey(d.value) != ctx.exprKey(l.Value) {
		return false
	}
	ctx.markAliasesUsed(l.Value)
	return true
}

// exprRepresented recognizes a standalone expression that matches the
// initializer of a recovered module binding. The emitter's dead-store cleanup
// leaves effectful initializers as expression statements; the file-scope
// declaration executes the same expression.
func (ctx *moduleMainContext) exprRepresented(e Expr, budget map[string]int) bool {
	if e == nil {
		return false
	}
	s := ctx.exprKey(e)
	if budget[s] <= 0 {
		return false
	}
	budget[s]--
	ctx.markAliasesUsed(e)
	return true
}

// modulePerfTracerBase, modulePerfTracerIndex, and modulePerfTargetClassBase
// recognize the compiler perf-support imports and indexed entries. They are
// shared with the module-variable bytecode analysis.
func modulePerfTracerBase(e Expr) bool {
	v, ok := e.(*Var)
	return ok && v.Name == "$perfTracers"
}

func modulePerfTracerIndex(e Expr) bool {
	x, ok := e.(*Index)
	return ok && x != nil && modulePerfTracerBase(x.Obj) && modulePerfIndexConst(x.Idx)
}

func modulePerfTargetClassBase(e Expr) bool {
	v, ok := e.(*Var)
	return ok && v.Name == "$perfTargetClasses"
}

func modulePerfTargetClassIndex(e Expr) bool {
	x, ok := e.(*Index)
	return ok && x != nil && modulePerfTargetClassBase(x.Obj) && modulePerfIndexConst(x.Idx)
}

func modulePerfIndexConst(e Expr) bool {
	c, ok := e.(*Const)
	if !ok || c == nil {
		return false
	}
	_, err := strconv.ParseInt(strings.TrimSpace(c.Text), 10, 64)
	return err == nil
}

func (ctx *moduleMainContext) perfTracerRef(e Expr) bool {
	if modulePerfTracerIndex(e) {
		return true
	}
	v, ok := e.(*Var)
	return ok && ctx.perfTemps[v.Name]
}

func (ctx *moduleMainContext) perfTraceStatesArg(e Expr) bool {
	v, ok := e.(*Var)
	if !ok || v.Name == "" {
		return false
	}
	if v.Name == "$perfTraceStates" {
		return true
	}
	if ctx == nil || ctx.c == nil {
		return false
	}
	for _, m := range ctx.c.Methods {
		if m == nil || m.Name != "#*#$perfTraceStates" {
			continue
		}
		if methodDisplayName(m, map[string]int{}) == v.Name {
			return true
		}
		if ctx.f != nil && methodRefName(ctx.f, m) == v.Name {
			return true
		}
	}
	return false
}

func modulePerfCallArgs(args []Expr) bool {
	if len(args) != 3 && len(args) != 4 {
		return false
	}
	for i := range 3 {
		v, ok := args[i].(*Var)
		if !ok || v.Name == "" {
			return false
		}
		idx, ok := argIndex(v.Name, 64)
		if !ok || idx != i {
			return false
		}
	}
	return true
}

func (ctx *moduleMainContext) perfTracerCall(e Expr) bool {
	call, ok := e.(*Call)
	if !ok || call == nil {
		return false
	}
	if !ctx.perfTracerRef(call.Callee) || !modulePerfCallArgs(call.Args) {
		return false
	}
	if len(call.Args) == 4 && !ctx.perfTraceStatesArg(call.Args[3]) {
		return false
	}
	return true
}

func (ctx *moduleMainContext) perfUndefinedNotEqual(e Expr) bool {
	bin, ok := e.(*Bin)
	if !ok || bin == nil || bin.Op != "!==" {
		return false
	}
	if moduleIsUndefinedExpr(bin.L) && ctx.perfTracerRef(bin.R) {
		return true
	}
	return moduleIsUndefinedExpr(bin.R) && ctx.perfTracerRef(bin.L)
}

// perfTracerGuard recognizes the compiler's perf tracer guard in either the
// early-return form (call tracer then return undefined) or the trailing
// call-only form. No other branch statements are accepted.
func (ctx *moduleMainContext) perfTracerGuard(x *If) bool {
	if x == nil || x.Cond == nil || len(x.Else) != 0 || !ctx.perfUndefinedNotEqual(x.Cond) {
		return false
	}
	sawCall := false
	sawReturn := false
	for _, s := range x.Then {
		switch y := s.(type) {
		case *Comment:
			continue
		case *ExprStmt:
			if sawCall || sawReturn || !ctx.perfTracerCall(y.Value) {
				return false
			}
			sawCall = true
		case *Return:
			if !sawCall || sawReturn || !moduleTrivialDefaultReturn(y.Value) {
				return false
			}
			sawReturn = true
		default:
			return false
		}
	}
	return sawCall
}

func (ctx *moduleMainContext) perfTargetClassAssign(x *Assign) bool {
	return x != nil && x.Value != nil && modulePerfTargetClassIndex(x.Target)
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
			exprBudget[ctx.exprKey(d.value)]++
		}
	}
	tempBindings := map[string][]string{}
	pendingDecls := map[string]bool{}
	for i := 0; i < len(stmts); {
		tempName := ""
		if l, ok := stmts[i].(*Let); ok && l != nil {
			tempName = l.Name
		}
		if next, built, ok := ctx.matchedModuleLiteralBuild(stmts, i); ok {
			key := ctx.exprKey(built)
			if exprBudget[key] > 0 {
				exprBudget[key]--
				if tempName != "" {
					tempBindings[tempName] = ctx.namesForKey(key)
				}
			} else if tempName != "" {
				ctx.aliases[tempName] = built
				ctx.pending[tempName] = true
			} else {
				return false
			}
			i = next
			continue
		}
		s := stmts[i]
		i++
		switch x := s.(type) {
		case *Comment:
			continue
		case *Return:
			if moduleTrivialDefaultReturn(x.Value) {
				continue
			}
			return false
		case *Let:
			if x.Name != "" && ctx.perfTemps[x.Name] {
				delete(ctx.perfTemps, x.Name)
			}
			if moduleTempName(x.Name) && modulePerfTracerIndex(x.Value) {
				ctx.perfTemps[x.Name] = true
				continue
			}
			if moduleTrivialWiringLet(x) || ctx.letRepresented(x) ||
				arkuiFinalizeTempLet(x) || ctx.classAliasLet(x) {
				continue
			}
			if x.Decl && (x.Value == nil || moduleIsUndefinedExpr(x.Value)) && validIdent(x.Name) && !isReservedWord(x.Name) {
				pendingDecls[x.Name] = true
				continue
			}
			return false
		case *Assign:
			if t, ok := x.Target.(*Var); ok && t.Name != "" {
				if moduleTempName(t.Name) && modulePerfTracerIndex(x.Value) {
					ctx.perfTemps[t.Name] = true
					continue
				}
				if ctx.perfTemps[t.Name] {
					delete(ctx.perfTemps, t.Name)
				}
			}
			accepted := moduleMainExportAssign(f, c, x) || ctx.defaultExportAlias(x) ||
				ctx.prototypeMethodAssign(x) || ctx.tempBindingAssign(f, c, x, tempBindings) ||
				ctx.perfTargetClassAssign(x)
			if !accepted && !ctx.assignRepresented(x) {
				return false
			}
			if t, ok := x.Target.(*Var); ok && pendingDecls[t.Name] {
				delete(pendingDecls, t.Name)
			}
		case *ExprStmt:
			if ctx.perfTracerCall(x.Value) {
				continue
			}
			if moduleMainStaticInitCall(f, c, x.Value, cache) {
				continue
			}
			if ctx.enumInitCall(x.Value) {
				continue
			}
			if arkuiRouteRegistrationCall(x.Value) || arkuiReflectFinalizeSet(x.Value) {
				continue
			}
			if ctx.exprRepresented(x.Value, exprBudget) {
				continue
			}
			return false
		case *If:
			if !ctx.enumInitIf(x) && !arkuiFinalizeInitIf(x) && !ctx.perfTracerGuard(x) {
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
	return len(ctx.pending) == 0 && len(pendingDecls) == 0
}

// defaultExportAlias recognizes the compiler's default-export wiring
// (`exports.default = ClassName`), whose local export name is a synthetic
// placeholder while the real top-level declaration is rendered by name.
func (ctx *moduleMainContext) defaultExportAlias(x *Assign) bool {
	if ctx == nil || x == nil {
		return false
	}
	prop, ok := x.Target.(*Prop)
	if !ok || prop == nil || prop.Name != "default" {
		return false
	}
	obj, ok := prop.Obj.(*Var)
	if !ok || obj.Name != "exports" {
		return false
	}
	local, ok := x.Value.(*Var)
	if !ok || local.Name == "" || !ctx.decls[local.Name] {
		return false
	}
	md := ctx.f.ModuleDataForClass(ctx.c)
	if md == nil {
		return false
	}
	for _, ex := range md.Exports {
		if ex.Kind != "local" || ex.ExportName != "default" {
			continue
		}
		if ex.LocalName == local.Name || !validIdent(ex.LocalName) || strings.HasPrefix(ex.LocalName, "*") {
			return true
		}
	}
	return false
}

// prototypeMethodAssign recognizes the compiler's slow-path class method
// wiring (`Class.prototype.method = method`) and static method wiring
// (`Class.method = method`) when the class is rendered via module layout and
// the target method is one of its rendered declarations.
func (ctx *moduleMainContext) prototypeMethodAssign(x *Assign) bool {
	if ctx == nil || x == nil || ctx.c == nil || ctx.layout.failSafe {
		return false
	}
	target, ok := x.Target.(*Prop)
	if !ok || target == nil || target.Name == "" {
		return false
	}
	var clsName string
	switch obj := target.Obj.(type) {
	case *Prop:
		if obj == nil || obj.Name != "prototype" {
			return false
		}
		cls, ok := obj.Obj.(*Var)
		if !ok {
			return false
		}
		clsName = cls.Name
	case *Var:
		// Static method registration: Class.method = method.
		clsName = obj.Name
	default:
		return false
	}
	if clsName == "" || !ctx.decls[clsName] {
		return false
	}
	val, ok := x.Value.(*Var)
	if !ok || val.Name != target.Name {
		return false
	}
	return ctx.classMethodDeclared(clsName, target.Name)
}

// classMethodDeclared reports whether className is a rendered class group and
// methodName is one of that group's rendered method definitions.
func (ctx *moduleMainContext) classMethodDeclared(className, methodName string) bool {
	if ctx == nil || ctx.c == nil || ctx.layout.failSafe || className == "" || methodName == "" {
		return false
	}
	names := moduleClassMethodNames(ctx.c, ctx.layout)
	for i := range ctx.layout.groups {
		g := &ctx.layout.groups[i]
		if g == nil || g.name != className {
			continue
		}
		for _, m := range g.methods {
			if m == nil {
				continue
			}
			if name, ok := names.byPtr[m]; ok && name == methodName {
				return true
			}
		}
		return false
	}
	return false
}

// tempBindingAssign recognizes the final store of a temporarily built
// literal into its recovered module binding or export slot.
func (ctx *moduleMainContext) tempBindingAssign(f *abc.File, c *abc.Class, x *Assign, tempBindings map[string][]string) bool {
	if ctx == nil || x == nil {
		return false
	}
	v, ok := x.Value.(*Var)
	if !ok || v.Name == "" {
		return false
	}
	names := tempBindings[v.Name]
	if len(names) == 0 {
		if alias, ok := ctx.aliases[v.Name]; ok && alias != nil {
			names = ctx.namesForKey(ctx.exprKey(alias))
		}
	}
	if len(names) == 0 {
		return false
	}
	has := func(name string) bool {
		return slices.Contains(names, name)
	}
	matched := false
	switch t := x.Target.(type) {
	case *Var:
		matched = has(t.Name)
	case *Prop:
		obj, ok := t.Obj.(*Var)
		if !ok || obj.Name != "exports" || !moduleMainExportExists(f, c, t.Name) {
			return false
		}
		matched = has(t.Name)
	}
	if matched {
		ctx.markAliasesUsed(x.Value)
	}
	return matched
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
			if t.Name != "" && ctx.byName[t.Name] == nil && !ctx.decls[t.Name] {
				ctx.aliases[t.Name] = x.Value
			}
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
	case *Raw:
		return strings.TrimSpace(v.Text) == "undefined"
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

// arkuiFinalizeTempLet recognizes the compiler's cached finalizeConstruction
// guard temp (`let $acc0 = !("finalizeConstruction" in ViewPU.prototype)`) in
// an ArkUI page's module initializer.
func arkuiFinalizeTempLet(l *Let) bool {
	if l == nil || !l.Decl || l.Name == "" || !strings.HasPrefix(l.Name, "$") || l.Value == nil {
		return false
	}
	return arkuiFinalizeCheckExpr(l.Value) && !exprHasSideEffect(l.Value)
}

// classAliasLet recognizes the compiler's local alias for an ArkUI base class
// (`let Index = ViewPU`) used only to assign page prototype/static methods.
func (ctx *moduleMainContext) classAliasLet(l *Let) bool {
	if l == nil || !l.Decl || l.Name == "" || !validIdent(l.Name) || isReservedWord(l.Name) {
		return false
	}
	v, ok := l.Value.(*Var)
	if !ok {
		return false
	}
	switch v.Name {
	case "ViewPU", "ViewV2", "View":
		return true
	}
	return false
}

// arkuiFinalizeInitIf recognizes the compiler's guarded
// `Reflect.set(ViewPU.prototype, "finalizeConstruction", $lambda)` wiring.
func arkuiFinalizeInitIf(x *If) bool {
	if x == nil || x.Cond == nil || !arkuiFinalizeCheckExpr(x.Cond) {
		return false
	}
	check := func(stmts []Stmt) bool {
		for _, s := range stmts {
			switch y := s.(type) {
			case *Comment:
				continue
			case *ExprStmt:
				if arkuiReflectFinalizeSet(y.Value) {
					continue
				}
				return false
			default:
				return false
			}
		}
		return true
	}
	return check(x.Then) && check(x.Else)
}

func arkuiReflectFinalizeSet(e Expr) bool {
	call, ok := e.(*Call)
	if !ok || len(call.Args) != 3 {
		return false
	}
	prop, ok := call.Callee.(*Prop)
	if !ok || prop.Name != "set" {
		return false
	}
	obj, ok := prop.Obj.(*Var)
	if !ok || obj.Name != "Reflect" {
		return false
	}
	proto, ok := call.Args[0].(*Prop)
	if !ok || proto.Name != "prototype" {
		return false
	}
	base, ok := proto.Obj.(*Var)
	if !ok {
		return false
	}
	switch base.Name {
	case "ViewPU", "ViewV2", "View":
	default:
		return false
	}
	c, ok := call.Args[1].(*Const)
	if !ok {
		return false
	}
	if strings.Trim(strings.TrimSpace(c.Text), "\"'") != "finalizeConstruction" {
		return false
	}
	if call.Args[2] == nil {
		return false
	}
	if _, ok := call.Args[2].(*Arrow); ok {
		return true
	}
	return moduleTempPureExpr(call.Args[2])
}

func arkuiRouteRegistrationCall(e Expr) bool {
	call, ok := e.(*Call)
	if !ok {
		return false
	}
	callee, ok := call.Callee.(*Var)
	return ok && callee.Name == "registerNamedRoute"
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
	names := classMethodNamesCached(f, c)
	res := analyzeStaticInitializer(f, c, sim, cache, names, className, moduleEnumMembersForClass(f, cache, c))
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
