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
		cleanupModuleMainStmts(f, c, m, cache)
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
	// classAliases maps a local alias variable (for example `State_2 = State`)
	// to the rendered class it names so class decorator/prototype wiring can
	// attach to the real declaration.
	classAliases map[string]string
}

func newModuleMainContext(f *abc.File, c *abc.Class, m *abc.Method, cache *methodCache) *moduleMainContext {
	ctx := &moduleMainContext{
		f:            f,
		c:            c,
		cache:        cache,
		lexVars:      map[int]*modVarDecl{},
		byName:       map[string]*modVarDecl{},
		decls:        map[string]bool{},
		enums:        map[string]bool{},
		aliases:      map[string]Expr{},
		pending:      map[string]bool{},
		perfTemps:    map[string]bool{},
		classAliases: map[string]string{},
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
	} else if c.Name != "" {
		// A fail-safe record renders its methods and fields as a single class
		// named after the record. Module wiring still references that class by
		// name for prototype/static registration.
		ctx.decls[c.Name] = true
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

// collectClassAliases records simple compiler aliases of rendered classes before
// decorator and prototype wiring is matched.
func (ctx *moduleMainContext) collectClassAliases(stmts []Stmt) {
	if ctx == nil {
		return
	}
	for _, s := range stmts {
		var target, value string
		switch x := s.(type) {
		case *Assign:
			if x == nil {
				continue
			}
			t, ok := x.Target.(*Var)
			v, ok2 := x.Value.(*Var)
			if !ok || !ok2 || t == nil || v == nil {
				continue
			}
			target, value = t.Name, v.Name
		case *Let:
			if x == nil || !x.Decl {
				continue
			}
			t, ok := x.Value.(*Var)
			if !ok || t == nil {
				continue
			}
			target, value = x.Name, t.Name
		default:
			continue
		}
		if target == "" || value == "" || target == value || strings.HasPrefix(target, "$") {
			continue
		}
		if ctx.byName[target] != nil {
			continue
		}
		if ctx.classRenderedRaw(value) {
			ctx.classAliases[target] = value
		}
	}
}

func (ctx *moduleMainContext) classRenderedRaw(name string) bool {
	if ctx == nil || name == "" {
		return false
	}
	if ctx.decls[name] || ctx.enums[name] {
		return true
	}
	return ctx.c != nil && ctx.c.Name == name
}

func (ctx *moduleMainContext) resolveRenderedClass(name string) string {
	if ctx == nil || name == "" {
		return ""
	}
	seen := map[string]bool{}
	for name != "" && !seen[name] {
		seen[name] = true
		if ctx.classRenderedRaw(name) {
			return name
		}
		next := ctx.classAliases[name]
		if next == "" {
			return ""
		}
		name = next
	}
	return ""
}

// classAliasAssign recognizes `alias = Class` where alias is a module-initializer
// local naming a rendered class for decorator/prototype registration.
func (ctx *moduleMainContext) classAliasAssign(x *Assign) bool {
	if ctx == nil || x == nil {
		return false
	}
	t, ok := x.Target.(*Var)
	v, ok2 := x.Value.(*Var)
	if !ok || !ok2 || t == nil || v == nil || t.Name == "" || v.Name == "" || t.Name == v.Name {
		return false
	}
	if strings.HasPrefix(t.Name, "$") || ctx.byName[t.Name] != nil || ctx.classRenderedRaw(t.Name) {
		return false
	}
	return ctx.resolveRenderedClass(v.Name) != ""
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

// cleanupModuleMainStmts removes proven compiler scaffold from func_main_0
// even when user initialization keeps the module initializer rendered. Every
// removed statement is either perf instrumentation, a compiler-only export
// assignment already represented by the module export list, or a binding
// duplicate of a hoisted module variable.
func cleanupModuleMainStmts(f *abc.File, c *abc.Class, m *abc.Method, cache *methodCache) {
	if f == nil || c == nil || m == nil || cache == nil || m.Name != "func_main_0" {
		return
	}
	e := cache.get(f, m)
	if e == nil || e.err != nil || e.res == nil {
		return
	}
	stmts, _, ok := normalizedMethodStmts(f, m, cache)
	if !ok || len(stmts) == 0 {
		return
	}
	ctx := newModuleMainContext(f, c, m, cache)
	out, changed := ctx.stripModuleMainStatements(f, c, stmts)
	if rewrote, ok := rewriteModuleSlotLocalAssigns(f, c, m, out); ok {
		changed = true
		out = rewrote
	}
	if stmtsMentionPerfResourceRef(out) {
		out = unwrapPerfResourceRefStmts(out)
		changed = true
	}
	if !changed {
		return
	}
	e.res.Stmts = out
	e.invalidateNormalized()
	// The cached signature rewrite and inferred types were computed from the
	// unstripped statements, where compiler scaffolding still referenced
	// hidden arguments. Recompute them from the cleaned body so the emitted
	// signature no longer falls back to a variadic args list.
	e.rewrite = nil
	e.types = nil
}

// rewriteModuleSlotLocalAssigns targets declaration-only module bindings at
// their file-scope let instead of the exports object, matching methods that
// read the recovered local name. Assignments for bindings with a recovered
// value were already dropped as represented by the module declaration.
func rewriteModuleSlotLocalAssigns(f *abc.File, c *abc.Class, m *abc.Method, stmts []Stmt) ([]Stmt, bool) {
	names := map[string]bool{}
	for _, d := range moduleVarsForFuncMain(f, c, m) {
		if d != nil && d.moduleSlot && d.declOnly && d.name != "" {
			names[d.name] = true
		}
	}
	if len(names) == 0 {
		return stmts, false
	}
	changed := false
	var walk func([]Stmt) []Stmt
	walk = func(list []Stmt) []Stmt {
		for _, s := range list {
			switch x := s.(type) {
			case *Assign:
				if x == nil {
					continue
				}
				prop, ok := x.Target.(*Prop)
				if !ok || prop == nil || prop.Name == "" || !names[prop.Name] {
					continue
				}
				if obj, ok := prop.Obj.(*Var); !ok || obj == nil || obj.Name != "exports" {
					continue
				}
				x.Target = varExpr(prop.Name)
				changed = true
			case *If:
				if x == nil {
					continue
				}
				x.Then = walk(x.Then)
				x.Else = walk(x.Else)
			case *While:
				if x != nil {
					x.Body = walk(x.Body)
				}
			case *DoWhile:
				if x != nil {
					x.Body = walk(x.Body)
				}
			case *For:
				if x == nil {
					continue
				}
				x.Init = walk(x.Init)
				x.Post = walk(x.Post)
				x.Body = walk(x.Body)
			case *ForOf:
				if x != nil {
					x.Body = walk(x.Body)
				}
			case *Switch:
				if x == nil {
					continue
				}
				for i := range x.Cases {
					x.Cases[i].Body = walk(x.Cases[i].Body)
				}
			case *Try:
				if x == nil {
					continue
				}
				x.Body = walk(x.Body)
				for i := range x.Catches {
					x.Catches[i].Body = walk(x.Catches[i].Body)
				}
				x.Finally = walk(x.Finally)
			}
		}
		return list
	}
	walk(stmts)
	return stmts, changed
}

type moduleMainPendingTemp struct {
	name    string
	indices []int
	perfLet *Let
}

func (ctx *moduleMainContext) stripModuleMainStatements(f *abc.File, c *abc.Class, stmts []Stmt) ([]Stmt, bool) {
	if ctx == nil || len(stmts) == 0 {
		return stmts, false
	}
	ctx.collectClassAliases(stmts)
	drop := make([]bool, len(stmts))
	var pending []moduleMainPendingTemp
	rangeIndices := func(from, to int) []int {
		out := make([]int, 0, to-from)
		for k := from; k < to; k++ {
			out = append(out, k)
		}
		return out
	}
	i := 0
	for i < len(stmts) {
		if next, ok := ctx.matchedFieldDecorator(stmts, i); ok {
			for k := i; k < next; k++ {
				drop[k] = true
			}
			i = next
			continue
		}
		if next, ok := ctx.matchedObservedDecorator(stmts, i); ok {
			for k := i; k < next; k++ {
				drop[k] = true
			}
			i = next
			continue
		}
		if next, ok := ctx.matchedMonitorDecorator(stmts, i); ok {
			for k := i; k < next; k++ {
				drop[k] = true
			}
			i = next
			continue
		}
		if next, ok := ctx.matchedPrototypeAlias(stmts, i); ok {
			for k := i; k < next; k++ {
				drop[k] = true
			}
			i = next
			continue
		}
		if next, built, ok := ctx.matchedModuleLiteralBuild(stmts, i); ok {
			if built != nil && len(ctx.namesForKey(ctx.exprKey(built))) > 0 {
				tempName := ""
				if l, ok := stmts[i].(*Let); ok && l != nil {
					tempName = l.Name
				}
				if tempName != "" {
					ctx.aliases[tempName] = built
					for k := i; k < next; k++ {
						drop[k] = true
					}
					pending = append(pending, moduleMainPendingTemp{name: tempName, indices: rangeIndices(i, next)})
					i = next
					continue
				}
			}
		}
		s := stmts[i]
		switch x := s.(type) {
		case *Let:
			if x != nil && x.Name != "" {
				if ctx.perfTemps[x.Name] {
					delete(ctx.perfTemps, x.Name)
				}
				if moduleTempName(x.Name) && modulePerfTracerIndex(x.Value) {
					ctx.perfTemps[x.Name] = true
					drop[i] = true
					pending = append(pending, moduleMainPendingTemp{name: x.Name, indices: []int{i}, perfLet: x})
					i++
					continue
				}
				if moduleTempName(x.Name) && x.Value != nil && len(ctx.namesForKey(ctx.exprKey(x.Value))) > 0 {
					ctx.aliases[x.Name] = x.Value
					drop[i] = true
					pending = append(pending, moduleMainPendingTemp{name: x.Name, indices: []int{i}})
					i++
					continue
				}
				if ctx.letRepresented(x) {
					drop[i] = true
					i++
					continue
				}
			}
		case *Assign:
			if x != nil {
				if v, ok := x.Target.(*Var); ok && v != nil && v.Name != "" {
					if moduleTempName(v.Name) && modulePerfTracerIndex(x.Value) {
						ctx.perfTemps[v.Name] = true
						drop[i] = true
						pending = append(pending, moduleMainPendingTemp{name: v.Name, indices: []int{i}})
						i++
						continue
					}
					if ctx.perfTemps[v.Name] {
						delete(ctx.perfTemps, v.Name)
					}
				}
				if ctx.perfTargetClassAssign(x) && moduleTempPureExpr(x.Value) {
					drop[i] = true
					i++
					continue
				}
				if ctx.prototypeMethodAssign(x) {
					drop[i] = true
					i++
					continue
				}
				if ctx.moduleMainAssignRemovable(f, c, x) {
					drop[i] = true
					i++
					continue
				}
			}
		case *ExprStmt:
			if x != nil && ctx.perfTracerCall(x.Value) {
				drop[i] = true
				i++
				continue
			}
		case *If:
			if x != nil && ctx.perfTracerGuard(x) {
				drop[i] = true
				i++
				continue
			}
		}
		i++
	}
	kept := make([]Stmt, 0, len(stmts))
	for idx, s := range stmts {
		if !drop[idx] {
			kept = append(kept, s)
		}
	}
	replacements := map[int]Stmt{}
	if len(pending) > 0 {
		for _, g := range pending {
			if !moduleMainStmtsUseName(kept, g.name) {
				continue
			}
			if g.perfLet != nil && len(g.indices) == 1 {
				// The perf tracer temporary is later reused as an ordinary
				// local by the compiler's register reuse. Keep only its
				// declaration so later uses stay bound without reintroducing
				// the perf import.
				decl := &Let{Name: g.perfLet.Name, Type: g.perfLet.Type, Decl: true}
				replacements[g.indices[0]] = decl
				drop[g.indices[0]] = false
				continue
			}
			for _, idx := range g.indices {
				if idx >= 0 && idx < len(drop) {
					drop[idx] = false
				}
			}
		}
	}
	out := make([]Stmt, 0, len(stmts))
	changed := false
	for idx, s := range stmts {
		if drop[idx] {
			changed = true
			continue
		}
		if repl, ok := replacements[idx]; ok {
			out = append(out, repl)
			changed = true
			continue
		}
		out = append(out, s)
	}
	if !changed {
		if next, pruned := dropDeadPerfTargetBaseAssigns(stmts); pruned {
			return next, true
		}
		return stmts, false
	}
	if next, pruned := dropDeadPerfTargetBaseAssigns(out); pruned {
		out = next
	}
	return out, true
}

// moduleMainStmtsUseName reports whether name is referenced by any statement
// outside inner scopes that redeclare it.
func moduleMainStmtsUseName(stmts []Stmt, name string) bool {
	if name == "" {
		return false
	}
	for _, s := range stmts {
		if moduleMainStmtUsesName(s, name) {
			return true
		}
	}
	return false
}

func moduleMainStmtUsesName(s Stmt, name string) bool {
	switch x := s.(type) {
	case nil:
		return false
	case *Comment:
		return false
	case *RawStmt:
		return moduleMainRawUsesName(x.Text, name)
	case *Let:
		if x.Name == name {
			return true
		}
		return moduleMainExprUsesName(x.Value, name)
	case *Assign:
		return moduleMainExprUsesName(x.Target, name) || moduleMainExprUsesName(x.Value, name)
	case *ExprStmt:
		return moduleMainExprUsesName(x.Value, name)
	case *Return:
		return moduleMainExprUsesName(x.Value, name)
	case *Throw:
		return moduleMainExprUsesName(x.Value, name)
	case *If:
		if moduleMainExprUsesName(x.Cond, name) {
			return true
		}
		return moduleMainBlockUsesName(x.Then, name) || moduleMainBlockUsesName(x.Else, name)
	case *While:
		if moduleMainExprUsesName(x.Cond, name) {
			return true
		}
		return moduleMainBlockUsesName(x.Body, name)
	case *DoWhile:
		return moduleMainBlockUsesName(x.Body, name) || moduleMainExprUsesName(x.Cond, name)
	case *For:
		if moduleMainBlockUsesName(x.Init, name) || moduleMainExprUsesName(x.Cond, name) {
			return true
		}
		return moduleMainBlockUsesName(x.Post, name) || moduleMainBlockUsesName(x.Body, name)
	case *ForOf:
		if x.Decl == name || moduleMainExprUsesName(x.Iterable, name) {
			return true
		}
		return moduleMainBlockUsesName(x.Body, name)
	case *Switch:
		if moduleMainExprUsesName(x.Discriminant, name) {
			return true
		}
		for _, c := range x.Cases {
			if moduleMainExprUsesName(c.Value, name) || moduleMainBlockUsesName(c.Body, name) {
				return true
			}
		}
	case *Try:
		if moduleMainBlockUsesName(x.Body, name) || moduleMainBlockUsesName(x.Finally, name) {
			return true
		}
		for _, h := range x.Catches {
			if h.Param != name && moduleMainBlockUsesName(h.Body, name) {
				return true
			}
		}
	case *Label, *Goto, *Break, *Continue:
	}
	return false
}

func moduleMainBlockUsesName(stmts []Stmt, name string) bool {
	for _, s := range stmts {
		switch x := s.(type) {
		case *Let:
			if x.Name == name {
				return false
			}
		case *ForOf:
			if x.Decl == name {
				return false
			}
		}
	}
	return moduleMainStmtsUseName(stmts, name)
}

func moduleMainRawUsesName(text, name string) bool {
	if text == "" || name == "" {
		return false
	}
	return slices.Contains(identTokens(text), name)
}

func moduleMainExprUsesName(e Expr, name string) bool {
	switch x := e.(type) {
	case nil, *Const:
		return false
	case *Var:
		return x.Name == name
	case *Raw:
		return moduleMainRawUsesName(x.Text, name)
	case *ProtocolExpr:
		return moduleMainExprUsesName(x.Target, name)
	case *Prop:
		return moduleMainExprUsesName(x.Obj, name)
	case *Index:
		return moduleMainExprUsesName(x.Obj, name) || moduleMainExprUsesName(x.Idx, name)
	case *Call:
		if moduleMainExprUsesName(x.Callee, name) {
			return true
		}
		for _, a := range x.Args {
			if moduleMainExprUsesName(a, name) {
				return true
			}
		}
	case *New:
		if moduleMainExprUsesName(x.Callee, name) {
			return true
		}
		for _, a := range x.Args {
			if moduleMainExprUsesName(a, name) {
				return true
			}
		}
	case *Bin:
		return moduleMainExprUsesName(x.L, name) || moduleMainExprUsesName(x.R, name)
	case *Un:
		return moduleMainExprUsesName(x.X, name)
	case *Ternary:
		return moduleMainExprUsesName(x.Cond, name) ||
			moduleMainExprUsesName(x.Then, name) ||
			moduleMainExprUsesName(x.Else, name)
	case *ObjectLit:
		for _, f := range x.Fields {
			if moduleMainExprUsesName(f.Value, name) {
				return true
			}
		}
	case *ArrayLit:
		for _, el := range x.Elems {
			if moduleMainExprUsesName(el, name) {
				return true
			}
		}
	case *Await:
		return moduleMainExprUsesName(x.X, name)
	case *Cast:
		return moduleMainExprUsesName(x.X, name)
	case *Arrow:
		if arrowBoundNames(x)[name] {
			return false
		}
		if x.Result != nil && moduleMainExprUsesName(x.Result, name) {
			return true
		}
		return moduleMainStmtsUseName(x.Body, name)
	}
	return false
}

func dropDeadPerfTargetBaseAssigns(stmts []Stmt) ([]Stmt, bool) {
	drop := map[int]bool{}
	for i, s := range stmts {
		a, ok := s.(*Assign)
		if !ok || a == nil || a.Value == nil {
			continue
		}
		t, ok := a.Target.(*Var)
		if !ok || t == nil || t.Name == "" || !moduleTempName(t.Name) {
			continue
		}
		if !modulePerfTargetClassBase(a.Value) {
			continue
		}
		used := false
		for _, next := range stmts[i+1:] {
			if moduleMainStmtUsesName(next, t.Name) {
				used = true
				break
			}
		}
		if !used {
			drop[i] = true
		}
	}
	if len(drop) == 0 {
		return stmts, false
	}
	out := make([]Stmt, 0, len(stmts))
	for i, s := range stmts {
		if drop[i] {
			continue
		}
		out = append(out, s)
	}
	return out, true
}

// moduleMainAssignRemovable reports whether a moduleMain assignment duplicates
// a hoisted module binding or a rendered module export. Arbitrary assignments
// to local aliases are deliberately rejected so retained initialization code
// is never dropped when the target is still observable.
func (ctx *moduleMainContext) moduleMainAssignRemovable(f *abc.File, c *abc.Class, x *Assign) bool {
	if ctx == nil || x == nil {
		return false
	}
	switch t := x.Target.(type) {
	case *Var:
		return t != nil && t.Name != "" && ctx.coversVarValue(t.Name, x.Value)
	case *Prop:
		if t == nil || t.Name == "" {
			return false
		}
		obj, ok := t.Obj.(*Var)
		if !ok || obj == nil || obj.Name != "exports" {
			return false
		}
		if moduleMainExportAssign(f, c, x) || ctx.defaultExportAlias(x) {
			return true
		}
		return ctx.assignRepresented(x)
	}
	return false
}

// stmtsMentionPerfResourceRef reports whether any expression in the tree still
// calls the compiler's perfTraceResourceRef identity wrapper.
func stmtsMentionPerfResourceRef(stmts []Stmt) bool {
	found := false
	walkBody(stmts, func(e Expr) {
		if found {
			return
		}
		if v, ok := e.(*Var); ok && v != nil && v.Name == "$perfTraceResourceRef" {
			found = true
		}
	}, func(text string) {
		if strings.Contains(text, "$perfTraceResourceRef") {
			found = true
		}
	})
	return found
}

// unwrapPerfResourceRefExpr replaces `$perfTraceResourceRef(x)` with `x`.
// lib_perfsupport exports perfTraceResourceRef as an identity function used
// only to record resource references for perf tracing.
func unwrapPerfResourceRefExpr(e Expr) Expr {
	if e == nil {
		return nil
	}
	return forOfRewriteExpr(e, func(x Expr) Expr {
		switch y := x.(type) {
		case *Call:
			if y != nil && len(y.Args) == 1 {
				if v, ok := y.Callee.(*Var); ok && v != nil && v.Name == "$perfTraceResourceRef" {
					return y.Args[0]
				}
			}
		case *Cast:
			if y != nil {
				inner := unwrapPerfResourceRefExpr(y.X)
				if inner != y.X {
					return &Cast{X: inner, Type: y.Type}
				}
			}
		case *Arrow:
			if y != nil {
				cp := *y
				if y.Result != nil {
					cp.Result = unwrapPerfResourceRefExpr(y.Result)
				}
				if len(y.Body) > 0 {
					cp.Body = unwrapPerfResourceRefStmts(y.Body)
				}
				return &cp
			}
		}
		return x
	})
}

func unwrapPerfResourceRefStmts(stmts []Stmt) []Stmt {
	if len(stmts) == 0 {
		return stmts
	}
	return forOfRewriteStmts(stmts, unwrapPerfResourceRefExpr)
}

func moduleMainStmtsPure(f *abc.File, c *abc.Class, m *abc.Method, cache *methodCache) bool {
	stmts, _, ok := normalizedMethodStmts(f, m, cache)
	if !ok {
		return false
	}
	ctx := newModuleMainContext(f, c, m, cache)
	ctx.collectClassAliases(stmts)
	exprBudget := map[string]int{}
	for _, d := range ctx.byName {
		if d != nil && d.value != nil {
			exprBudget[ctx.exprKey(d.value)]++
		}
	}
	tempBindings := map[string][]string{}
	pendingDecls := map[string]bool{}
	for i := 0; i < len(stmts); {
		if a, ok := stmts[i].(*Assign); ok && a != nil && moduleIsUndefinedExpr(a.Value) {
			if _, ok := ctx.namespaceExportTarget(a.Target); ok {
				i++
				continue
			}
			if v, ok := a.Target.(*Var); ok && v != nil && ctx.namespaceDeclared(v.Name) {
				i++
				continue
			}
		}
		if next, vars, ok := ctx.matchedNamespaceWiring(stmts, i); ok {
			for _, v := range vars {
				delete(pendingDecls, v)
			}
			i = next
			continue
		}
		if next, ok := ctx.matchedPrototypeAlias(stmts, i); ok {
			i = next
			continue
		}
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
				ctx.perfTargetClassAssign(x) || ctx.classAliasAssign(x)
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
	if ctx == nil || x == nil || ctx.c == nil {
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
	if !ok {
		return false
	}
	if val.Name == target.Name || val.Name == clsName {
		return ctx.classMethodDeclared(clsName, target.Name)
	}
	if !arkuiProtoWiringValueNameMatch(target.Name, val.Name) {
		return false
	}
	return ctx.classMethodDeclared(clsName, val.Name)
}

// classMethodDeclared reports whether className is a rendered class group and
// methodName is one of that group's rendered method definitions.
func (ctx *moduleMainContext) classMethodDeclared(className, methodName string) bool {
	if ctx == nil || ctx.c == nil || className == "" || methodName == "" {
		return false
	}
	if ctx.layout.failSafe {
		if className != ctx.c.Name {
			return false
		}
		for _, name := range classMethodNamesCached(ctx.f, ctx.c).byPtr {
			if name == methodName {
				return true
			}
		}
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
		if ctx.exportBindingAssign(t.Name, x.Value) {
			return true
		}
		return false
	case *Var:
		if ctx.classRendered(t.Name) && moduleIsUndefinedExpr(x.Value) {
			return true
		}
		if ctx.classAliasAssign(x) {
			return true
		}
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

// exportBindingAssign recognizes `exports.X = Binding` where the export list
// already renders the binding (including older records whose exported function
// names are stored through the module class binding).
func (ctx *moduleMainContext) exportBindingAssign(name string, value Expr) bool {
	if ctx == nil || name == "" || !moduleMainExportExists(ctx.f, ctx.c, name) {
		return false
	}
	v, ok := value.(*Var)
	if !ok || v == nil || v.Name == "" || !validIdent(v.Name) {
		return false
	}
	if v.Name == name {
		return true
	}
	if ctx.decls[v.Name] || ctx.byName[v.Name] != nil || (ctx.c != nil && v.Name == ctx.c.Name) {
		return true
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
		if !ok || (arg.Name != callee.Name && !moduleTempName(arg.Name)) {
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
		case *ExprStmt:
			if !ctx.enumInitCall(x.Value) {
				return false
			}
		case *Assign:
			switch t := x.Target.(type) {
			case *Var:
				if t.Name != enumName && !moduleTempName(t.Name) {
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
