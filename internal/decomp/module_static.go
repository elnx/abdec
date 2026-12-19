package decomp

import (
	"sort"
	"strings"

	"github.com/elnx/abdec/internal/abc"
)

// prepareModuleStaticInitializers rewrites static_initializer.call(Class)
// wrappers in func_main_0 so the rendered module initializer never references
// the compiler-only static_initializer intrinsic.
//
// When the static initializer was fully recovered as class field initializers
// the wrapper is removed. When it has not been recovered (for example a static
// field initialized with a constructor call), the wrapper is replaced by
// explicit Class.field assignments at the same program point. Complex
// initializers keep their control flow, side effects and order inside an
// immediately invoked function expression; anything that still cannot be
// translated safely is left untouched so moduleMain stays explicit.
func prepareModuleStaticInitializers(f *abc.File, c *abc.Class, m *abc.Method, cache *methodCache) {
	if f == nil || c == nil || m == nil || cache == nil || isStaticInitializerMethod(m) {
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
		// A fail-safe record can merge several class groups and their static
		// initializers into one class. When every candidate initializer is
		// fully represented as hoisted static fields, the wrapper is a no-op.
		cands := staticInitializerCandidatesForClass(c, className)
		if len(cands) > 1 {
			names := classMethodNamesCached(f, c)
			enumMembers := moduleEnumMembersForClass(f, cache, c)
			allPure := true
			for _, cand := range cands {
				if res := analyzeStaticInitializer(f, c, cand, cache, names, className, enumMembers); !res.pure {
					allPure = false
					break
				}
			}
			if allPure {
				return nil, true
			}
		}
		return nil, false
	}
	return moduleStaticInitReplacementForMethod(f, c, sim, cache, className)
}

// moduleStaticInitReplacementForMethod rewrites one known static initializer
// method: pure fields disappear, straight-line assignments expand in place,
// and complex statements run in an immediately invoked arrow function.
func moduleStaticInitReplacementForMethod(f *abc.File, c *abc.Class, sim *abc.Method, cache *methodCache, className string) ([]Stmt, bool) {
	if f == nil || c == nil || sim == nil || cache == nil {
		return nil, false
	}
	if className == "" || !validIdent(className) || isReservedWord(className) {
		return nil, false
	}
	names := classMethodNamesCached(f, c)
	res := analyzeStaticInitializer(f, c, sim, cache, names, className, moduleEnumMembersForClass(f, cache, c))
	if res.pure {
		// Every assignment is already rendered as a class field initializer.
		return nil, true
	}
	if repl, ok := moduleStaticInitExplicitAssignments(f, c, sim, cache, className); ok {
		return repl, true
	}
	if call, ok := moduleStaticInitClosureCall(f, c, sim, cache, className); ok {
		return []Stmt{&ExprStmt{Value: call}}, true
	}
	return nil, false
}

// prepareLegacyStaticInitializers handles fail-safe records from older
// compilers where several classes collapse into one record and their
// static_initializer methods no longer carry a class-group key. It maps the
// recorded call sites to the static initializer methods by their deterministic
// method/definition order and fails closed on any count or shape mismatch.
func prepareLegacyStaticInitializers(f *abc.File, c *abc.Class, cache *methodCache) bool {
	if f == nil || c == nil || cache == nil || c.Name == "" {
		return false
	}
	layout := classLayoutBase(f, c)
	if !layout.failSafe {
		return false
	}
	cands := staticInitializerCandidatesForClass(c, c.Name)
	if len(cands) < 2 {
		return false
	}
	type legacyCall struct {
		m         *abc.Method
		index     int
		className string
	}
	var calls []legacyCall
	for _, m := range c.Methods {
		if m == nil || m.Code == nil || isStaticInitializerMethod(m) {
			continue
		}
		e := cache.get(f, m)
		if e == nil || e.err != nil || e.res == nil {
			continue
		}
		for i, s := range e.res.Stmts {
			es, ok := s.(*ExprStmt)
			if !ok {
				continue
			}
			className, ok := legacyStaticInitializerCallClass(c, es.Value)
			if !ok {
				continue
			}
			calls = append(calls, legacyCall{m: m, index: i, className: className})
		}
	}
	if len(calls) != len(cands) {
		return false
	}
	type legacyPlan struct {
		call legacyCall
		repl []Stmt
	}
	plans := make([]legacyPlan, 0, len(calls))
	for i, call := range calls {
		repl, ok := moduleStaticInitReplacementForMethod(f, c, cands[i], cache, call.className)
		if !ok {
			return false
		}
		plans = append(plans, legacyPlan{call: call, repl: repl})
	}
	byMethod := map[*abc.Method][]legacyPlan{}
	for _, p := range plans {
		byMethod[p.call.m] = append(byMethod[p.call.m], p)
	}
	for m, list := range byMethod {
		e := cache.get(f, m)
		if e == nil || e.res == nil {
			continue
		}
		sort.SliceStable(list, func(i, j int) bool { return list[i].call.index > list[j].call.index })
		for _, p := range list {
			stmts := e.res.Stmts
			if p.call.index < 0 || p.call.index >= len(stmts) {
				continue
			}
			out := make([]Stmt, 0, len(stmts)-1+len(p.repl))
			out = append(out, stmts[:p.call.index]...)
			out = append(out, p.repl...)
			out = append(out, stmts[p.call.index+1:]...)
			e.res.Stmts = out
		}
		e.invalidateNormalized()
	}
	return true
}

// legacyStaticInitializerCallClass recognizes the older compiler's intrinsic
// call form where the method selector rendered as the record class name.
func legacyStaticInitializerCallClass(c *abc.Class, e Expr) (string, bool) {
	if className, ok := staticInitializerCallClass(e); ok {
		return className, true
	}
	if c == nil || c.Name == "" {
		return "", false
	}
	call, ok := e.(*Call)
	if !ok || call == nil || len(call.Args) != 1 {
		return "", false
	}
	prop, ok := call.Callee.(*Prop)
	if !ok || prop == nil || prop.Name != "call" {
		return "", false
	}
	obj, ok := prop.Obj.(*Var)
	if !ok || obj == nil || obj.Name != c.Name {
		return "", false
	}
	arg, ok := call.Args[0].(*Var)
	if !ok || arg == nil || arg.Name == "" {
		return "", false
	}
	return arg.Name, true
}

// staticInitializerCandidatesForClass returns every static_initializer method
// whose group resolves to className, in class-method order.
func staticInitializerCandidatesForClass(c *abc.Class, className string) []*abc.Method {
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
	return matches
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

// moduleStaticInitClosureCall wraps a complex static initializer in an
// immediately invoked arrow function. The receiver argument is replaced with
// the class binding so conditions, early returns, local declarations and call
// order stay intact without emitting the compiler intrinsic or losing the
// initializer when its method definition is skipped.
func moduleStaticInitClosureCall(f *abc.File, c *abc.Class, sim *abc.Method, cache *methodCache, className string) (Expr, bool) {
	if f == nil || c == nil || sim == nil || sim.Code == nil || cache == nil {
		return nil, false
	}
	if !validIdent(className) || isReservedWord(className) {
		return nil, false
	}
	e := cache.get(f, sim)
	if e == nil || e.err != nil || e.res == nil {
		return nil, false
	}
	body := e.normalizedStmts(f, sim, cache)
	if len(body) == 0 || stmtsHaveAwait(body) || stmtsHaveYield(body) {
		return nil, false
	}
	refs := referencedNames(body)
	raw := rawIdentRefs(body)
	if refs["arguments"] || refs["args"] {
		return nil, false
	}
	n := int(sim.Code.NumArgs)
	hidden := hiddenArgCount(sim, n)
	recvIdx := -1
	if idx, ok := debugThisArg(sim, n); ok && idx >= 0 && idx < n && (hidden == 0 || idx < hidden) {
		recvIdx = idx
	}
	if recvIdx < 0 && hidden == 3 && n > 2 {
		recvIdx = 2
	}
	renames := map[string]string{}
	if recvIdx >= 0 {
		name := argVarName(recvIdx)
		if raw[name] {
			return nil, false
		}
		renames[name] = className
	}
	if refs["this"] {
		if raw["this"] {
			return nil, false
		}
		renames["this"] = className
	}
	for name := range refs {
		idx, ok := argIndex(name, 64)
		if !ok || idx == recvIdx {
			continue
		}
		if idx < n || (hidden == 3 && idx < 3) {
			return nil, false
		}
	}
	bound := map[string]bool{}
	forEachStmt(body, func(s Stmt) {
		switch x := s.(type) {
		case *Let:
			if x.Name != "" {
				bound[x.Name] = true
			}
		case *ForOf:
			if x.Decl != "" {
				bound[x.Decl] = true
			}
		case *Try:
			for _, h := range x.Catches {
				if h.Param != "" {
					bound[h.Param] = true
				}
			}
		}
	})
	var prefix []Stmt
	for _, d := range e.res.Decls {
		if d == "" || bound[d] {
			continue
		}
		if _, renamed := renames[d]; renamed {
			continue
		}
		typ := e.res.DeclTypes[d]
		if typ == "" {
			typ = "any"
		}
		prefix = append(prefix, &Let{Name: d, Type: typ, Decl: true})
	}
	stmts := renameStmts(body, renames)
	if len(prefix) > 0 {
		joined := make([]Stmt, 0, len(prefix)+len(stmts))
		joined = append(joined, prefix...)
		joined = append(joined, stmts...)
		stmts = joined
	}
	if n := len(stmts); n > 0 {
		if ret, ok := stmts[n-1].(*Return); ok && moduleTrivialDefaultReturn(ret.Value) {
			stmts = stmts[:n-1]
		}
	}
	if stmtsMentionPerfResourceRef(stmts) {
		stmts = unwrapPerfResourceRefStmts(stmts)
	}
	call := &Call{Callee: &Arrow{Body: stmts}}
	return call, true
}
