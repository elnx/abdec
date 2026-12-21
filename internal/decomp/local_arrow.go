package decomp

import (
	"maps"
	"slices"
	"sort"
	"strconv"
	"strings"

	"github.com/elnx/abdec/internal/abc"
)

// local_arrow.go reconstructs lifted local arrow functions inside the method
// that defines them. ArkTS compiles a local `const f = (...) => ...` into a
// separate lambda method defined by the enclosing function; when the arrow
// captures enclosing locals its standalone top-level rendering leaves those
// names free. This pass recovers a local declaration in the defining method
// and suppresses the lifted function.

type localArrowCand struct {
	m     *abc.Method
	rec   *abc.Class
	name  string
	order int
}

type localArrowOcc struct {
	scope *localArrowScope
}

type localArrowScope struct {
	parent   *localArrowScope
	depth    int
	bindings map[string]bool
	target   *[]Stmt // nil when declarations cannot be inserted in this scope
}

func (s *localArrowScope) addBinding(name string) {
	if s == nil || name == "" {
		return
	}
	if s.bindings == nil {
		s.bindings = map[string]bool{}
	}
	s.bindings[name] = true
}

type parentScopeAnalysis struct {
	root          *localArrowScope
	bindingScopes map[string][]*localArrowScope
	occ           map[string][]localArrowOcc
	writes        map[string]bool
}

func newLocalArrowAnalysis(pe *methodEntry, parent *abc.Method, pw bodyRewrite) *parentScopeAnalysis {
	a := &parentScopeAnalysis{
		bindingScopes: map[string][]*localArrowScope{},
		occ:           map[string][]localArrowOcc{},
		writes:        map[string]bool{},
	}
	root := &localArrowScope{depth: 0, bindings: map[string]bool{}, target: &pe.res.Stmts}
	a.root = root
	if parent != nil && parent.Code != nil {
		n := int(parent.Code.NumArgs)
		hidden := hiddenArgCount(parent, n)
		for i := hidden; i < n; i++ {
			if i == pw.skipArg {
				continue
			}
			a.bindScope(root, argVarName(i))
		}
	}
	if pe != nil && pe.res != nil {
		for _, d := range pe.res.Decls {
			if d == "" || isMethodArgName(parent, d) || pw.aliases[d] || strings.HasPrefix(d, "$capture_") {
				continue
			}
			a.bindScope(root, d)
		}
		a.walkStmts(pe.res.Stmts, root)
	}
	return a
}

func (a *parentScopeAnalysis) bindScope(scope *localArrowScope, name string) {
	if a == nil || scope == nil || name == "" {
		return
	}
	scope.addBinding(name)
	if slices.Contains(a.bindingScopes[name], scope) {
		return
	}
	a.bindingScopes[name] = append(a.bindingScopes[name], scope)
}

func (a *parentScopeAnalysis) addOcc(name string, scope *localArrowScope, write bool) {
	if a == nil || name == "" || scope == nil {
		return
	}
	a.occ[name] = append(a.occ[name], localArrowOcc{scope: scope})
	if write {
		a.writes[name] = true
	}
}

func (a *parentScopeAnalysis) walkStmts(stmts []Stmt, scope *localArrowScope) {
	for _, s := range stmts {
		a.walkStmt(s, scope)
	}
}

func (a *parentScopeAnalysis) walkStmt(s Stmt, scope *localArrowScope) {
	switch x := s.(type) {
	case *Let:
		if x.Decl {
			a.bindScope(scope, x.Name)
		} else if x.Name != "" {
			a.addOcc(x.Name, scope, true)
		}
		a.walkExpr(x.Value, scope)
	case *Assign:
		if v, ok := x.Target.(*Var); ok {
			a.addOcc(v.Name, scope, true)
		} else {
			a.walkExpr(x.Target, scope)
		}
		a.walkExpr(x.Value, scope)
	case *ExprStmt:
		a.walkExpr(x.Value, scope)
	case *Return:
		a.walkExpr(x.Value, scope)
	case *Throw:
		a.walkExpr(x.Value, scope)
	case *If:
		a.walkExpr(x.Cond, scope)
		thenScope := &localArrowScope{parent: scope, depth: scope.depth + 1, bindings: map[string]bool{}, target: &x.Then}
		a.walkStmts(x.Then, thenScope)
		if len(x.Else) > 0 {
			elseScope := &localArrowScope{parent: scope, depth: scope.depth + 1, bindings: map[string]bool{}, target: &x.Else}
			a.walkStmts(x.Else, elseScope)
		}
	case *While:
		a.walkExpr(x.Cond, scope)
		body := &localArrowScope{parent: scope, depth: scope.depth + 1, bindings: map[string]bool{}, target: &x.Body}
		a.walkStmts(x.Body, body)
	case *DoWhile:
		body := &localArrowScope{parent: scope, depth: scope.depth + 1, bindings: map[string]bool{}, target: &x.Body}
		a.walkStmts(x.Body, body)
		a.walkExpr(x.Cond, scope)
	case *For:
		loop := &localArrowScope{parent: scope, depth: scope.depth + 1, bindings: map[string]bool{}}
		a.walkStmts(x.Init, loop)
		a.walkExpr(x.Cond, loop)
		a.walkStmts(x.Post, loop)
		body := &localArrowScope{parent: loop, depth: loop.depth + 1, bindings: map[string]bool{}, target: &x.Body}
		a.walkStmts(x.Body, body)
	case *ForOf:
		a.walkExpr(x.Iterable, scope)
		body := &localArrowScope{parent: scope, depth: scope.depth + 1, bindings: map[string]bool{}, target: &x.Body}
		if x.Decl != "" {
			a.bindScope(body, x.Decl)
		}
		a.walkStmts(x.Body, body)
	case *Switch:
		a.walkExpr(x.Discriminant, scope)
		for i := range x.Cases {
			a.walkExpr(x.Cases[i].Value, scope)
			cs := &localArrowScope{parent: scope, depth: scope.depth + 1, bindings: map[string]bool{}, target: &x.Cases[i].Body}
			a.walkStmts(x.Cases[i].Body, cs)
		}
	case *Try:
		body := &localArrowScope{parent: scope, depth: scope.depth + 1, bindings: map[string]bool{}, target: &x.Body}
		a.walkStmts(x.Body, body)
		for i := range x.Catches {
			cscope := &localArrowScope{parent: scope, depth: scope.depth + 1, bindings: map[string]bool{}, target: &x.Catches[i].Body}
			if x.Catches[i].Param != "" {
				a.bindScope(cscope, x.Catches[i].Param)
			}
			a.walkStmts(x.Catches[i].Body, cscope)
		}
		if len(x.Finally) > 0 {
			fin := &localArrowScope{parent: scope, depth: scope.depth + 1, bindings: map[string]bool{}, target: &x.Finally}
			a.walkStmts(x.Finally, fin)
		}
	}
}

func (a *parentScopeAnalysis) walkExpr(e Expr, scope *localArrowScope) {
	if e == nil || scope == nil {
		return
	}
	switch x := e.(type) {
	case *Var:
		a.addOcc(x.Name, scope, false)
	case *Prop:
		a.walkExpr(x.Obj, scope)
	case *Index:
		a.walkExpr(x.Obj, scope)
		a.walkExpr(x.Idx, scope)
	case *Call:
		a.walkExpr(x.Callee, scope)
		for _, arg := range x.Args {
			a.walkExpr(arg, scope)
		}
	case *New:
		a.walkExpr(x.Callee, scope)
		for _, arg := range x.Args {
			a.walkExpr(arg, scope)
		}
	case *Bin:
		a.walkExpr(x.L, scope)
		a.walkExpr(x.R, scope)
	case *Un:
		a.walkExpr(x.X, scope)
	case *Ternary:
		a.walkExpr(x.Cond, scope)
		a.walkExpr(x.Then, scope)
		a.walkExpr(x.Else, scope)
	case *ObjectLit:
		for _, f := range x.Fields {
			a.walkExpr(f.Value, scope)
		}
	case *ArrayLit:
		for _, el := range x.Elems {
			a.walkExpr(el, scope)
		}
	case *Await:
		a.walkExpr(x.X, scope)
	case *Cast:
		a.walkExpr(x.X, scope)
	case *ProtocolExpr:
		a.walkExpr(x.Target, scope)
	case *Arrow:
		inner := &localArrowScope{parent: scope, depth: scope.depth + 1, bindings: map[string]bool{}}
		if x.Result == nil {
			inner.target = &x.Body
		}
		for _, p := range x.Params {
			a.bindScope(inner, p)
		}
		if x.Result != nil {
			a.walkExpr(x.Result, inner)
		}
		a.walkStmts(x.Body, inner)
	}
}

type localNameEnv struct {
	target    map[string]string
	ambiguous map[string]bool
}

func newLocalNameEnv() *localNameEnv {
	return &localNameEnv{target: map[string]string{}, ambiguous: map[string]bool{}}
}

func (e *localNameEnv) add(raw, rendered string) {
	if e == nil || raw == "" || rendered == "" || rendered == "this" ||
		rendered == "args" || rendered == "arguments" || strings.HasPrefix(rendered, "$") {
		return
	}
	if e.ambiguous[rendered] {
		return
	}
	if prev, ok := e.target[rendered]; ok {
		if prev != raw {
			delete(e.target, rendered)
			e.ambiguous[rendered] = true
		}
		return
	}
	e.target[rendered] = raw
}

func localArrowParentEnv(parent *abc.Method, pe *methodEntry, pw bodyRewrite, analysis *parentScopeAnalysis) *localNameEnv {
	env := newLocalNameEnv()
	for raw, rendered := range pw.renames {
		env.add(raw, rendered)
	}
	if parent != nil && parent.Code != nil {
		n := int(parent.Code.NumArgs)
		hidden := hiddenArgCount(parent, n)
		for i := hidden; i < n; i++ {
			if i == pw.skipArg {
				continue
			}
			raw := argVarName(i)
			rendered := raw
			if r, ok := pw.renames[raw]; ok {
				rendered = r
			}
			env.add(raw, rendered)
		}
	}
	if pe != nil && pe.res != nil {
		for _, d := range pe.res.Decls {
			if d == "" || isMethodArgName(parent, d) || pw.aliases[d] || strings.HasPrefix(d, "$capture_") {
				continue
			}
			env.add(d, renameBinding(d, pw.renames))
		}
	}
	if analysis != nil {
		for raw := range analysis.bindingScopes {
			if isMethodArgName(parent, raw) {
				continue
			}
			rendered := renameBinding(raw, pw.renames)
			if strings.HasPrefix(rendered, "$capture_") || strings.HasPrefix(rendered, "$lex") {
				// Captured cell bindings owned by the parent are real visible
				// bindings; keep them so a child capture resolves to the same
				// cell instead of dropping through to a raw hidden argument.
				if _, exists := env.target[rendered]; !exists && !env.ambiguous[rendered] {
					env.target[rendered] = raw
				}
				continue
			}
			env.add(raw, rendered)
		}
	}
	return env
}

type localArrowPlan struct {
	cand        *localArrowCand
	arrow       *Arrow
	required    map[string]bool
	deps        []string
	insertScope *localArrowScope
}

func reconstructLocalArrowsInGroup(f *abc.File, records []*abc.Class, methodInfo map[*abc.Method]lambdaMethodInfo,
	allMethods []*abc.Method, cache *methodCache, globals map[string]bool,
	graph *lambdaCodeGraph, arkuiRec map[*abc.Class]bool, arkuiBuilder map[*abc.Method]bool,
	syntheticOnly, includeAll bool) {
	if f == nil || cache == nil || len(allMethods) == 0 {
		return
	}
	order := map[*abc.Method]int{}
	for i, m := range allMethods {
		order[m] = i
	}
	var cands []*localArrowCand
	for _, m := range allMethods {
		if m == nil || m.Code == nil || cache.inlined[m] {
			continue
		}
		info, ok := methodInfo[m]
		if !ok || info.name == "" || methodNameSkipped(m) || m.IsConstructor() {
			continue
		}
		if arkuiRec[info.rec] && (arkuiBuilder[m] || info.name == "build" || info.name == "initialRender") {
			continue
		}
		if !lambdaLikeMethod(m) && (graph == nil || !graph.hasCode) {
			// Named nested functions compiled by the bytecode backend are
			// local declarations too. Only accept them when the definefunc
			// graph can prove a single parent and no external references.
			continue
		}
		name := info.name
		if !validIdent(name) || isReservedWord(name) || name == "this" {
			continue
		}
		if !includeAll && syntheticOnly != strings.HasPrefix(name, "$") {
			continue
		}
		parent, ok := localArrowParentOf(f, m, info, methodInfo, allMethods, cache, graph)
		if !ok || parent == m || isMethodArgName(parent, name) {
			continue
		}
		if pinfo, ok := methodInfo[parent]; !ok || pinfo.name == "" || methodNameSkipped(parent) {
			continue
		}
		if pinfo, ok := methodInfo[parent]; ok && (pinfo.name == "initialRender" || pinfo.name == "build") {
			continue
		}
		if arkuiRec[methodInfo[parent].rec] && arkuiBuilder[parent] {
			// ArkUI builder/component lambdas are consumed by the page
			// reconstruction pass; mutating their statement trees would make
			// that parser fail closed. Ordinary callbacks and Promise
			// executors inside a struct are safe to reconstruct into.
			continue
		}
		if cache.inlined[parent] {
			continue
		}
		cands = append(cands, &localArrowCand{m: m, rec: info.rec, name: name, order: order[m]})
	}
	if len(cands) == 0 {
		return
	}
	// A synthetic lambda name that another method still references cannot be
	// moved into its parent as a local arrow: suppressing the standalone
	// definition would leave the other method with a dangling identifier.
	candNames := map[string]bool{}
	for _, c := range cands {
		if strings.HasPrefix(c.name, "$") {
			candNames[c.name] = true
		}
	}
	if len(candNames) > 0 {
		type localArrowNS struct {
			rec   *abc.Class
			group string
		}
		nsOf := func(m *abc.Method) localArrowNS {
			var rec *abc.Class
			if info, ok := methodInfo[m]; ok {
				rec = info.rec
			}
			return localArrowNS{rec: rec, group: parseModuleMethod(m).groupKey}
		}
		otherRef := map[localArrowNS]map[string]map[*abc.Method]bool{}
		for _, m := range allMethods {
			if m == nil || cache.inlined[m] {
				continue
			}
			e := cache.get(f, m)
			if e == nil || e.err != nil || e.res == nil {
				continue
			}
			ns := nsOf(m)
			for name := range referencedNames(e.res.Stmts) {
				if !candNames[name] {
					continue
				}
				if otherRef[ns] == nil {
					otherRef[ns] = map[string]map[*abc.Method]bool{}
				}
				if otherRef[ns][name] == nil {
					otherRef[ns][name] = map[*abc.Method]bool{}
				}
				otherRef[ns][name][m] = true
			}
		}
		filtered := cands[:0]
		for _, c := range cands {
			if !strings.HasPrefix(c.name, "$") {
				filtered = append(filtered, c)
				continue
			}
			parent, _ := localArrowParentOf(f, c.m, methodInfo[c.m], methodInfo, allMethods, cache, graph)
			ns := nsOf(parent)
			ok := true
			for m := range otherRef[ns][c.name] {
				if m != parent && m != c.m {
					ok = false
					break
				}
			}
			if ok {
				filtered = append(filtered, c)
			}
		}
		cands = filtered
		if len(cands) == 0 {
			return
		}
	}
	groups := map[*abc.Method][]*localArrowCand{}
	for _, c := range cands {
		parent, _ := localArrowParentOf(f, c.m, methodInfo[c.m], methodInfo, allMethods, cache, graph)
		if parent != nil {
			groups[parent] = append(groups[parent], c)
		}
	}
	// Process innermost parent groups first so a local arrow nested inside
	// another lifted arrow is already present when the outer arrow is built.
	heights := map[*abc.Method]int{}
	heightState := map[*abc.Method]int{}
	var groupHeight func(*abc.Method) (int, bool)
	groupHeight = func(p *abc.Method) (int, bool) {
		if heightState[p] == 1 {
			return 0, false
		}
		if heightState[p] == 2 {
			return heights[p], true
		}
		heightState[p] = 1
		h := 0
		for _, c := range groups[p] {
			if len(groups[c.m]) == 0 {
				continue
			}
			ch, ok := groupHeight(c.m)
			if !ok {
				heightState[p] = 0
				return 0, false
			}
			if ch+1 > h {
				h = ch + 1
			}
		}
		heightState[p] = 2
		heights[p] = h
		return h, true
	}
	type parentGroup struct {
		parent *abc.Method
		height int
		id     uint32
		name   string
	}
	var pgs []parentGroup
	for p, list := range groups {
		h, ok := groupHeight(p)
		if !ok {
			continue
		}
		list := list
		sort.SliceStable(list, func(i, j int) bool {
			li, lj := localArrowSourceLine(list[i].m), localArrowSourceLine(list[j].m)
			if li > 0 && lj > 0 && li != lj {
				return li < lj
			}
			if list[i].order != list[j].order {
				return list[i].order < list[j].order
			}
			return list[i].name < list[j].name
		})
		pgs = append(pgs, parentGroup{parent: p, height: h, id: p.ID, name: methodInfo[p].name})
	}
	sort.SliceStable(pgs, func(i, j int) bool {
		if pgs[i].height != pgs[j].height {
			return pgs[i].height < pgs[j].height
		}
		if pgs[i].id != pgs[j].id {
			return pgs[i].id < pgs[j].id
		}
		return pgs[i].name < pgs[j].name
	})
	for _, pg := range pgs {
		list := groups[pg.parent]
		processLocalArrowGroup(f, pg.parent, list, methodInfo, cache, globals, arkuiRec, graph)
	}
}

func localArrowSourceLine(m *abc.Method) int {
	if m == nil || m.DebugInfo == nil {
		return 0
	}
	if m.DebugInfo.LineStart > 0 {
		return int(m.DebugInfo.LineStart)
	}
	for _, entry := range m.DebugInfo.Lines {
		if entry.Line > 0 {
			return int(entry.Line)
		}
	}
	return 0
}

func localArrowParentOf(f *abc.File, m *abc.Method, info lambdaMethodInfo, methodInfo map[*abc.Method]lambdaMethodInfo,
	allMethods []*abc.Method, cache *methodCache, graph *lambdaCodeGraph) (*abc.Method, bool) {
	if graph != nil && graph.hasCode {
		if m.ID == 0 || graph.defCount[m.ID] != 1 {
			return nil, false
		}
		defs := graph.definers[m.ID]
		if len(defs) != 1 || defs[0] == nil || defs[0] == m {
			return nil, false
		}
		parent := defs[0]
		pinfo, ok := methodInfo[parent]
		if !ok || pinfo.rec != info.rec || pinfo.name == "" {
			return nil, false
		}
		if graph.refs[parent] == nil || graph.refs[parent][m.ID] == 0 {
			return nil, false
		}
		total := 0
		for caller, refs := range graph.refs {
			if n := refs[m.ID]; n > 0 {
				if caller != parent {
					return nil, false
				}
				total += n
			}
		}
		if total == 0 || total != graph.refCount[m.ID] {
			return nil, false
		}
		if eff := effectiveInlineParent(cache, parent); eff != nil {
			parent = eff
			if pinfo, ok := methodInfo[parent]; !ok || pinfo.rec != info.rec || pinfo.name == "" {
				return nil, false
			}
		}
		return parent, true
	}
	// Synthetic fixture fallback: prefer the unique ordinary method that
	// references the lambda; sibling lifted lambdas may also reference it.
	var parent, lambdaParent *abc.Method
	for _, caller := range allMethods {
		if caller == nil || caller == m || caller.Code == nil {
			continue
		}
		e := cache.get(f, caller)
		if e == nil || e.err != nil || e.res == nil {
			continue
		}
		if rawMentionsTarget(e.res.Stmts, info.name) {
			return nil, false
		}
		if countNamedVarRefs(e.res.Stmts, info.name) == 0 {
			continue
		}
		if _, ok := methodInfo[caller]; !ok {
			continue
		}
		if lambdaLikeMethod(caller) {
			if lambdaParent != nil && lambdaParent != caller {
				lambdaParent = nil
				break
			}
			lambdaParent = caller
			continue
		}
		if parent != nil && parent != caller {
			return nil, false
		}
		parent = caller
	}
	if parent != nil {
		return parent, true
	}
	if lambdaParent != nil {
		return lambdaParent, true
	}
	return nil, false
}

func processLocalArrowGroup(f *abc.File, parent *abc.Method, list []*localArrowCand,
	methodInfo map[*abc.Method]lambdaMethodInfo, cache *methodCache, globals map[string]bool, arkuiRec map[*abc.Class]bool, graph *lambdaCodeGraph) {
	pe := cache.get(f, parent)
	if pe == nil || pe.err != nil || pe.res == nil || len(pe.res.Stmts) == 0 {
		return
	}
	pw := cachedBodyRewrite(parent, pe)
	parentHasThis := callerUsesThis(parent, pe, pw)
	analysis := newLocalArrowAnalysis(pe, parent, pw)
	env := localArrowParentEnv(parent, pe, pw, analysis)
	capturedOwn := parentCapturedOwnNames(f, parent)

	siblings := map[string]bool{}
	var usable []*localArrowCand
	for _, c := range list {
		if c == nil || c.m == nil || cache.inlined[c.m] {
			continue
		}
		if localArrowNameCollides(c.name, analysis, env, pe) {
			continue
		}
		if strings.HasPrefix(c.name, "$") {
			if len(analysis.occ[c.name]) != 1 {
				continue
			}
			if le := cache.get(f, c.m); le != nil && le.res != nil && referencedNames(le.res.Stmts)[c.name] {
				continue
			}
		}
		siblings[c.name] = true
		usable = append(usable, c)
	}
	if len(usable) == 0 {
		return
	}

	var plans []*localArrowPlan
	for _, c := range usable {
		le := cache.get(f, c.m)
		if le == nil || le.err != nil || le.res == nil {
			continue
		}
		p, ok := buildLocalArrowPlan(f, parent, pe, pw, parentHasThis, env, analysis, siblings, c.m, le, c, globals, cache, graph)
		if !ok {
			continue
		}
		if capturedOwn[p.cand.name] {
			if !placeCapturedLocalArrowPlan(analysis, p) {
				continue
			}
		} else if !placeLocalArrowPlan(analysis, p) {
			continue
		}
		plans = append(plans, p)
	}
	if len(plans) == 0 {
		return
	}
	accepted := map[string]*localArrowPlan{}
	for _, p := range plans {
		accepted[p.cand.name] = p
	}
	for {
		var drop []string
		for _, p := range plans {
			name := p.cand.name
			if accepted[name] != p {
				continue
			}
			for _, dep := range p.deps {
				sp, ok := accepted[dep]
				if !ok || dep == name {
					continue
				}
				if !scopeAncestor(sp.insertScope, p.insertScope) {
					drop = append(drop, name)
					break
				}
			}
		}
		if len(drop) == 0 {
			break
		}
		for _, name := range drop {
			delete(accepted, name)
		}
	}
	if len(accepted) == 0 {
		return
	}
	var acceptedPlans []*localArrowPlan
	for _, p := range plans {
		if accepted[p.cand.name] == p {
			acceptedPlans = append(acceptedPlans, p)
		}
	}
	applyLocalArrowInsertions(acceptedPlans)
	if cache.inlined == nil {
		cache.inlined = map[*abc.Method]bool{}
	}
	if cache.inlineParent == nil {
		cache.inlineParent = map[*abc.Method]*abc.Method{}
	}
	for _, p := range acceptedPlans {
		cache.inlined[p.cand.m] = true
		cache.inlineParent[p.cand.m] = parent
	}
	pe.rewrite = nil
	pe.types = nil
	pe.invalidateNormalized()
}

// methodInlinedInto reports whether m's rendered body was merged into
// ancestor through a chain of call-site or local-arrow reconstructions.
func methodInlinedInto(cache *methodCache, m, ancestor *abc.Method) bool {
	if cache == nil || m == nil || ancestor == nil {
		return false
	}
	seen := map[*abc.Method]bool{}
	for m != nil && cache.inlined[m] && !seen[m] {
		seen[m] = true
		if m == ancestor {
			return true
		}
		next := cache.inlineParent[m]
		if next == nil || next == m {
			return false
		}
		m = next
	}
	return m == ancestor
}

// effectiveInlineParent follows methods whose bodies were copied into an
// enclosing rendered method (call-site inlining or local-arrow reconstruction)
// until reaching the method that actually contains the copied statements.
func effectiveInlineParent(cache *methodCache, m *abc.Method) *abc.Method {
	if cache == nil || m == nil || !cache.inlined[m] {
		return nil
	}
	seen := map[*abc.Method]bool{}
	for cache.inlined[m] && !seen[m] {
		seen[m] = true
		next := cache.inlineParent[m]
		if next == nil || next == m {
			return nil
		}
		m = next
	}
	if cache.inlined[m] || len(seen) == 0 {
		return nil
	}
	return m
}

func localArrowNameCollides(name string, analysis *parentScopeAnalysis, env *localNameEnv, pe *methodEntry) bool {
	if name == "" {
		return true
	}
	if analysis != nil {
		if len(analysis.bindingScopes[name]) > 0 || analysis.writes[name] {
			return true
		}
	}
	if env != nil {
		if _, ok := env.target[name]; ok || env.ambiguous[name] {
			return true
		}
	}
	if pe != nil && pe.res != nil && rawMentionsTarget(pe.res.Stmts, name) {
		return true
	}
	return false
}

// shadowedAncestorCapture reports whether lm's free name is actually captured
// from an ancestor frame even though parent has an own binding with the same
// spelling. That happens when a lifted child resolves a captured slot to its
// parent method's raw register name while the parent's own parameter uses the
// same register name after renaming. It returns the parent's capture-cell
// binding for that ancestor slot, or a derived origin-cell alias when the
// parent sits directly inside that origin and the cell is materialized there.
func shadowedAncestorCapture(f *abc.File, parent, lm *abc.Method, name string,
	pe *methodEntry, analysis *parentScopeAnalysis, env *localNameEnv, cache *methodCache, graph *lambdaCodeGraph) (cell string, shadowed, ok bool) {
	if f == nil || parent == nil || lm == nil || pe == nil || pe.res == nil || name == "" || strings.HasPrefix(name, "$") {
		return "", false, false
	}
	parentBinds := callerRawArgBinding(parent, name) || isMethodArgName(parent, name)
	if !parentBinds && analysis != nil && len(analysis.bindingScopes[name]) > 0 {
		parentBinds = true
	}
	if !parentBinds && env != nil {
		if _, exists := env.target[name]; exists {
			parentBinds = true
		}
	}
	if !parentBinds {
		return "", false, false
	}
	closure := methodClosureGraph(f, lm)
	if closure == nil {
		return "", false, false
	}
	chain := closure.captures[lm.ID]
	if chain == nil {
		return "", false, false
	}
	for level := range chain.levels {
		// Map iteration order must never decide which slot or alias binds a
		// shadowed ancestor capture: the selected cell is rendered verbatim,
		// so nondeterministic order makes identical inputs produce different
		// child-arrow bodies. Sort matching slots ascending and candidate
		// aliases lexically before choosing.
		var levelSlots []int
		for slot, n := range chain.levels[level] {
			if n == name {
				levelSlots = append(levelSlots, slot)
			}
		}
		sort.Ints(levelSlots)
		for _, slot := range levelSlots {
			var origin lexFrameOrigin
			if level < len(chain.origins) {
				origin = chain.origins[level]
			}
			if !origin.valid || origin.method == parent.ID {
				return "", false, false
			}
			if cache != nil {
				if om := methodByIDIn(f.ClassAt(parent.ClassID), origin.method); om != nil && methodInlinedInto(cache, om, parent) {
					// The origin frame belongs to a method already copied into
					// the effective parent, so the parent's own binding is the
					// same value rather than a colliding outer capture.
					return "", false, false
				}
			}
			// Find the parent's own capture-cell binding for that ancestor slot.
			var candidates []string
			addCandidate := func(b string) {
				if !strings.HasPrefix(b, "$capture_") && !strings.HasPrefix(b, "$lex") {
					return
				}
				src, ok := decodeCaptureAliasRaw(b)
				if !ok || src != name {
					return
				}
				if slices.Contains(candidates, b) {
					return
				}
				candidates = append(candidates, b)
			}
			for b := range analysis.bindingScopes {
				addCandidate(b)
			}
			for _, b := range pe.res.Decls {
				addCandidate(b)
			}
			sort.Strings(candidates)
			for _, b := range candidates {
				if _, _, cs, ok := parseCaptureAliasKey(b); ok && cs == slot {
					return b, true, true
				}
			}
			if len(candidates) == 1 {
				return candidates[0], true, true
			}
			if len(candidates) > 1 {
				return "", true, false
			}
			// No parent cell exists for this ancestor slot. When parent is
			// directly defined by the origin method, bind a collision-free alias
			// there so the reconstructed arrow references the ancestor value
			// instead of the parent's same-spelled parameter.
			if cache == nil || graph == nil {
				return "", true, false
			}
			var pdefs []*abc.Method
			pdefs = graph.definers[parent.ID]
			if len(pdefs) != 1 || pdefs[0] == nil || pdefs[0].ID != origin.method {
				return "", true, false
			}
			om := methodByIDIn(f.ClassAt(parent.ClassID), origin.method)
			if om == nil {
				return "", true, false
			}
			contained := isMethodArgName(om, name)
			if contained {
				i, _ := argIndex(name, int(om.Code.NumArgs))
				contained = i >= hiddenArgCount(om, int(om.Code.NumArgs))
			}
			oe := cache.get(f, om)
			if oe == nil || oe.res == nil {
				return "", true, false
			}
			if !contained && !methodEntryHasBinding(oe, name) {
				return "", true, false
			}
			if alias, ok := ensureOuterAliasBinding(oe, name); ok {
				return alias, true, true
			}
			return "", true, false
		}
	}
	return "", false, false
}

// methodEntryHasBinding reports whether name is declared or assigned at the
// top level of e's statement tree.
func methodEntryHasBinding(e *methodEntry, name string) bool {
	if e == nil || e.res == nil || name == "" {
		return false
	}
	if slices.Contains(e.res.Decls, name) {
		return true
	}
	for _, st := range e.res.Stmts {
		switch x := st.(type) {
		case *Let:
			if x.Name == name {
				return true
			}
		case *Assign:
			if v, ok := x.Target.(*Var); ok && v.Name == name {
				return true
			}
		}
	}
	return false
}

// ensureOuterAliasBinding adds a top-level alias in origin initialized from
// name, or reuses one already initialized from it, so a descendant arrow can
// refer to the ancestor binding without colliding with a parent parameter.
func ensureOuterAliasBinding(oe *methodEntry, name string) (string, bool) {
	if oe == nil || oe.res == nil || name == "" {
		return "", false
	}
	base := "outer_capture_" + lexAliasToken(name)
	initFrom := func(alias string) bool {
		for _, st := range oe.res.Stmts {
			l, ok := st.(*Let)
			if !ok || l.Name != alias {
				continue
			}
			if v, ok := l.Value.(*Var); ok && v.Name == name {
				return true
			}
		}
		return false
	}
	for n := range 1000 {
		alias := base
		if n > 0 {
			alias = base + "_" + strconv.Itoa(n+1)
		}
		if !validIdent(alias) || isReservedWord(alias) {
			continue
		}
		if methodEntryHasBinding(oe, alias) {
			if initFrom(alias) {
				return alias, true
			}
			continue
		}
		oe.res.Stmts = append([]Stmt{&Let{Name: alias, Value: varExpr(name), Decl: true}}, oe.res.Stmts...)
		oe.rewrite = nil
		oe.types = nil
		oe.invalidateNormalized()
		return alias, true
	}
	return "", false
}

func buildLocalArrowPlan(f *abc.File, parent *abc.Method, pe *methodEntry, pw bodyRewrite,
	parentHasThis bool, env *localNameEnv, analysis *parentScopeAnalysis, siblings map[string]bool,
	lm *abc.Method, le *methodEntry, cand *localArrowCand, globals map[string]bool, cache *methodCache, graph *lambdaCodeGraph) (*localArrowPlan, bool) {
	if lm == nil || lm.Code == nil || le == nil || le.res == nil {
		return nil, false
	}
	if lambdaHasUnsupported(le.res.Stmts) {
		return nil, false
	}
	lw := cachedBodyRewrite(lm, le)
	if lw.skipArg >= 0 {
		return nil, false
	}
	for _, to := range lw.renames {
		if to == "this" {
			return nil, false
		}
	}
	stmts := le.res.Stmts
	if len(lw.aliases) > 0 {
		stmts = dropReceiverAliasStmts(stmts, lw.aliases)
	}
	stmts = renameStmts(stmts, lw.renames)

	n := int(lm.Code.NumArgs)
	hidden := hiddenArgCount(lm, n)
	sourceCount := n - hidden
	if sourceCount < 0 || sourceCount > 12 {
		return nil, false
	}
	mt := methodTypesForEntry(f, lm, le)
	rawRefs := referencedNames(le.res.Stmts)
	afterRefs := referencedNames(stmts)
	usedNames := bodyIdentNames(le.res.Stmts)
	usedNames["this"] = true
	var params, paramTypes []string
	if lw.realParams {
		if len(lw.params) != sourceCount {
			return nil, false
		}
		for _, p := range lw.params {
			if p.name == "" || !validIdent(p.name) || isReservedWord(p.name) || strings.HasPrefix(p.name, "$") || isArgVarName(p.name) {
				return nil, false
			}
			if containsString(params, p.name) {
				return nil, false
			}
			params = append(params, p.name)
			typ := p.typ
			if typ == "" && hidden+len(params)-1 < len(mt.Params) {
				typ = mt.Params[hidden+len(params)-1]
			}
			if typ == "" {
				typ = mt.Types[argVarName(hidden+len(params)-1)]
			}
			paramTypes = append(paramTypes, typ)
		}
	} else {
		mapped := make([]string, sourceCount)
		allMapped := sourceCount > 0
		for i := range sourceCount {
			raw := argVarName(hidden + i)
			name := lw.renames[raw]
			if name == "" || name == "this" || !validIdent(name) || isReservedWord(name) || strings.HasPrefix(name, "$") || isArgVarName(name) {
				allMapped = false
				continue
			}
			mapped[i] = name
		}
		if allMapped {
			params = append(params, mapped...)
		} else {
			maxNeeded := -1
			for i := range sourceCount {
				raw := argVarName(hidden + i)
				if rawRefs[raw] || (mapped[i] != "" && afterRefs[mapped[i]]) {
					maxNeeded = i
				}
			}
			if maxNeeded >= 0 {
				for i := 0; i <= maxNeeded; i++ {
					name := mapped[i]
					if name == "" || usedNames[name] {
						name = uniqueGenericParam(i, usedNames)
					}
					params = append(params, name)
					usedNames[name] = true
				}
			}
		}
		for i := range params {
			typ := ""
			if hidden+i < len(mt.Params) {
				typ = mt.Params[hidden+i]
			}
			if typ == "" {
				typ = mt.Types[argVarName(hidden+i)]
			}
			paramTypes = append(paramTypes, typ)
		}
	}
	for i, p := range params {
		for j := range i {
			if params[j] == p {
				return nil, false
			}
		}
	}
	extraRenames := map[string]string{}
	for i := 0; i < len(params) && i < sourceCount; i++ {
		raw := argVarName(hidden + i)
		if lw.renames[raw] == params[i] {
			continue
		}
		extraRenames[raw] = params[i]
	}
	if len(extraRenames) > 0 {
		stmts = renameStmts(stmts, extraRenames)
	}
	combinedRenames := map[string]string{}
	maps.Copy(combinedRenames, lw.renames)
	maps.Copy(combinedRenames, extraRenames)

	stmts = resolveLocalCaptureAliases(stmts, le.res.Decls)
	aliasSet := collectCaptureAliases(stmts, le.res.Decls)
	if !captureAliasesSafe(stmts, aliasSet) {
		return nil, false
	}
	stmts = dropCaptureDecls(stmts, aliasSet)
	var declNames []string
	for _, d := range le.res.Decls {
		if d == "" || aliasSet[d] || isLambdaArgName(d, n) {
			continue
		}
		declNames = append(declNames, d)
	}
	stmts = applyRewrittenCasts(f, lm, stmts, mt, combinedRenames)
	free, boundFlat, ok := analyzeLambdaFreeNames(stmts, params, declNames)
	if !ok {
		return nil, false
	}
	for name := range free {
		if boundFlat[name] {
			return nil, false
		}
	}
	// A wholly local lambda binding may shadow the parent's recovered
	// parameter namespace. Alpha-rename it instead of duplicating the
	// parent's parameter name inside the arrow body.
	var collisions []string
	for name := range boundFlat {
		if callerEnvReserved(name, parent, pw, pe) {
			collisions = append(collisions, name)
		}
	}
	sort.Strings(collisions)
	rawRefsForRename := rawIdentRefs(stmts)
	var declTypeOverrides map[string]string
	for _, name := range collisions {
		if free[name] || rawArgBlocked(stmts, rawRefsForRename, name) {
			return nil, false
		}
		fresh := freshLambdaBoundName(name, params, free, boundFlat, globals, env.target, pw, stmts)
		if fresh == "" {
			return nil, false
		}
		stmts = alphaRenameLambdaStmts(stmts, name, fresh)
		for i := range params {
			if params[i] == name {
				params[i] = fresh
			}
		}
		for i, d := range declNames {
			if d == name {
				declNames[i] = fresh
				if typ := le.res.DeclTypes[name]; typ != "" {
					if declTypeOverrides == nil {
						declTypeOverrides = map[string]string{}
					}
					declTypeOverrides[fresh] = typ
				}
			}
		}
		delete(boundFlat, name)
		boundFlat[fresh] = true
	}
	names := make([]string, 0, len(free))
	for name := range free {
		names = append(names, name)
	}
	sort.Strings(names)
	sub := map[string]string{}
	required := map[string]bool{}
	var deps []string
	hasLocalRef := false
	for _, fname := range names {
		if fname == "this" {
			if !parentHasThis {
				return nil, false
			}
			hasLocalRef = true
			continue
		}
		if fname == "arguments" || fname == "args" {
			return nil, false
		}
		if isLambdaArgName(fname, n) {
			return nil, false
		}
		if strings.HasPrefix(fname, "$capture_") {
			raw, pok := translateCapturedAliasForCaller(f, lm, parent, fname, env.target, parentHasThis, pw)
			if !pok {
				raw, pok = resolveCaptureAliasTarget(fname, parent, env.target, parentHasThis, pw)
			}
			if !pok {
				return nil, false
			}
			if raw == "this" {
				if !parentHasThis {
					return nil, false
				}
				if raw != fname {
					sub[fname] = "this"
				}
				hasLocalRef = true
				continue
			}
			if raw == "args" {
				if pw.realParams {
					return nil, false
				}
				if boundFlat[fname] || boundFlat[raw] {
					return nil, false
				}
				sub[fname] = raw
				hasLocalRef = true
				continue
			}
			if isArgVarName(raw) && parent != nil && parent.Code != nil {
				if i, ok := argIndex(raw, int(parent.Code.NumArgs)); ok && i < hiddenArgCount(parent, int(parent.Code.NumArgs)) {
					if pw.realParams {
						return nil, false
					}
					if boundFlat[fname] || boundFlat[raw] {
						return nil, false
					}
					sub[fname] = raw
					hasLocalRef = true
					continue
				}
			}
			if raw == "" {
				return nil, false
			}
			if globals[raw] || knownGlobalNames[raw] {
				// A cell that only aliases a module/global binding does not
				// need a parent-scope declaration; rewrite the child to the
				// global name directly.
				if raw != fname {
					if boundFlat[fname] || boundFlat[raw] {
						return nil, false
					}
					sub[fname] = raw
				}
				continue
			}
			if strings.HasPrefix(raw, "$capture_") {
				if boundFlat[fname] || boundFlat[raw] || containsString(params, raw) {
					return nil, false
				}
				if raw != fname {
					sub[fname] = raw
				}
				if ensureCaptureAliasDeclared(pe, raw) {
					pe.rewrite = nil
					pe.types = nil
					pe.invalidateDerived()
				}
				if analysis != nil && len(analysis.bindingScopes[raw]) == 0 {
					analysis.bindScope(analysis.root, raw)
				}
				required[raw] = true
				hasLocalRef = true
				continue
			}
			if len(analysis.bindingScopes[raw]) == 0 {
				return nil, false
			}
			if raw != fname {
				if boundFlat[fname] || boundFlat[raw] {
					return nil, false
				}
				sub[fname] = raw
			}
			required[raw] = true
			hasLocalRef = true
			continue
		}
		if cell, shadowed, resolved := shadowedAncestorCapture(f, parent, lm, fname, pe, analysis, env, cache, graph); shadowed {
			if !resolved || boundFlat[fname] || boundFlat[cell] || containsString(params, cell) {
				return nil, false
			}
			if cell != fname {
				sub[fname] = cell
			}
			if analysis != nil && len(analysis.bindingScopes[cell]) > 0 {
				required[cell] = true
			}
			hasLocalRef = true
			continue
		}
		if siblings[fname] {
			if _, clash := env.target[fname]; clash {
				return nil, false
			}
			if fname != cand.name {
				deps = append(deps, fname)
			}
			hasLocalRef = true
			continue
		}
		if strings.HasPrefix(fname, "$") {
			if globals[fname] {
				continue
			}
			return nil, false
		}
		if raw, exists := env.target[fname]; exists {
			if env.ambiguous[fname] || raw == "" {
				return nil, false
			}
			if raw == "this" {
				if !parentHasThis {
					return nil, false
				}
				hasLocalRef = true
				continue
			}
			if len(analysis.bindingScopes[raw]) == 0 {
				return nil, false
			}
			if raw != fname {
				if boundFlat[fname] || boundFlat[raw] {
					return nil, false
				}
				sub[fname] = raw
			} else if boundFlat[fname] {
				return nil, false
			}
			required[raw] = true
			hasLocalRef = true
			continue
		}
		if globals[fname] || knownGlobalNames[fname] {
			continue
		}
		if callerRawArgBinding(parent, fname) {
			if boundFlat[fname] || containsString(params, fname) {
				return nil, false
			}
			hasLocalRef = true
			continue
		}
		if callerAllowsCapturePassThrough(f, parent, pe, fname) {
			hasLocalRef = true
			continue
		}
		if callerAllowsUnresolvedFree(f, parent, lm, le, pe, fname) {
			continue
		}
		return nil, false
	}
	if !hasLocalRef && !strings.HasPrefix(cand.name, "$") {
		return nil, false
	}
	if len(sub) > 0 {
		stmts = renameStmts(stmts, sub)
	}
	if len(declNames) > 0 {
		prefix := make([]Stmt, 0, len(declNames))
		for _, d := range declNames {
			typ := le.res.DeclTypes[d]
			if t, ok := declTypeOverrides[d]; ok {
				typ = t
			}
			prefix = append(prefix, &Let{Name: d, Type: typ, Decl: true})
		}
		combined := make([]Stmt, 0, len(prefix)+len(stmts))
		combined = append(combined, prefix...)
		combined = append(combined, stmts...)
		stmts = combined
	} else {
		stmts = append([]Stmt(nil), stmts...)
	}
	async := stmtsHaveAwait(stmts)
	stmts = trimArrowTrailingReturn(stmts)
	retType := methodReturnAnnotation(f, lm, cache, mt)
	if retType == "any" || retType == "void" || async {
		// Async arrows and void arrows keep the compact unannotated spelling;
		// class methods are the annotatable surface.
		retType = ""
	}
	arrow := &Arrow{Async: async, Params: params, ParamTypes: paramTypes, ReturnType: retType}
	if len(stmts) == 1 {
		if r, ok := stmts[0].(*Return); ok && r.Value != nil {
			arrow.Result = r.Value
			return &localArrowPlan{cand: cand, arrow: arrow, required: required, deps: deps}, true
		}
	}
	arrow.Body = stmts
	return &localArrowPlan{cand: cand, arrow: arrow, required: required, deps: deps}, true
}

// parentCapturedOwnNames lists the parent method's own lexical locals that a
// nested compiled lambda reads. Such a declaration must stay visible to the
// nested closure, so its local arrow cannot be sunk into a branch that only
// contains the direct reference.
func parentCapturedOwnNames(f *abc.File, parent *abc.Method) map[string]bool {
	out := map[string]bool{}
	graph := methodClosureGraph(f, parent)
	if graph == nil || parent == nil {
		return out
	}
	for key := range graph.capturedSlots {
		if key.method != parent.ID {
			continue
		}
		if info, ok := graph.ownSlots[key]; ok && !info.bad && info.name != "" {
			out[info.name] = true
		}
	}
	return out
}

// placeCapturedLocalArrowPlan places a local arrow that a nested lambda
// captures at the parent's root scope. Every binding it reads must also be
// visible at that root; otherwise the reconstruction fails closed rather than
// emitting a closure that cannot see the captured value.
func placeCapturedLocalArrowPlan(analysis *parentScopeAnalysis, p *localArrowPlan) bool {
	if analysis == nil || analysis.root == nil || p == nil {
		return false
	}
	for raw := range p.required {
		scopes := analysis.bindingScopes[raw]
		if len(scopes) != 1 || scopes[0] != analysis.root {
			return false
		}
	}
	p.insertScope = analysis.root
	return true
}

func placeLocalArrowPlan(analysis *parentScopeAnalysis, p *localArrowPlan) bool {
	if analysis == nil || p == nil {
		return false
	}
	refs := analysis.occ[p.cand.name]
	var lca *localArrowScope
	if len(refs) > 0 {
		lca = refs[0].scope
		for _, ref := range refs[1:] {
			lca = lcaLocalArrowScope(lca, ref.scope)
			if lca == nil {
				return false
			}
		}
	} else {
		lca = analysis.root
	}
	var bindScope *localArrowScope
	for raw := range p.required {
		scopes := analysis.bindingScopes[raw]
		if len(scopes) != 1 {
			return false
		}
		sc := scopes[0]
		if !scopeAncestor(sc, lca) {
			return false
		}
		if bindScope == nil || sc.depth > bindScope.depth {
			bindScope = sc
		}
	}
	if bindScope == nil {
		bindScope = analysis.root
	}
	// Collect the chain from lca up through bindScope. The declaration should
	// be created once in the shallowest scope where every captured binding is
	// visible, not inside whichever branch happens to reference it.
	var chain []*localArrowScope
	for cur := lca; cur != nil; cur = cur.parent {
		chain = append(chain, cur)
		if cur == bindScope {
			break
		}
	}
	if len(chain) == 0 || chain[len(chain)-1] != bindScope {
		return false
	}
	for _, cur := range slices.Backward(chain) {

		if cur.target != nil {
			p.insertScope = cur
			return true
		}
	}
	return false
}

func lcaLocalArrowScope(a, b *localArrowScope) *localArrowScope {
	for a != nil && b != nil {
		if a == b {
			return a
		}
		if a.depth > b.depth {
			a = a.parent
		} else if b.depth > a.depth {
			b = b.parent
		} else {
			a = a.parent
			b = b.parent
		}
	}
	return nil
}

func scopeAncestor(ancestor, desc *localArrowScope) bool {
	for cur := desc; cur != nil; cur = cur.parent {
		if cur == ancestor {
			return true
		}
	}
	return false
}

func applyLocalArrowInsertions(plans []*localArrowPlan) {
	type scopedPlans struct {
		scope *localArrowScope
		plans []*localArrowPlan
	}
	byScope := map[*localArrowScope]*scopedPlans{}
	var order []*scopedPlans
	for _, p := range plans {
		if p == nil || p.insertScope == nil || p.insertScope.target == nil {
			continue
		}
		sp := byScope[p.insertScope]
		if sp == nil {
			sp = &scopedPlans{scope: p.insertScope}
			byScope[p.insertScope] = sp
			order = append(order, sp)
		}
		sp.plans = append(sp.plans, p)
	}
	for _, sp := range order {
		stmts := *sp.scope.target
		type entry struct {
			idx   int
			line  int
			order int
			name  string
			deps  []string
			stmt  Stmt
		}
		entries := make([]entry, 0, len(sp.plans))
		for _, p := range sp.plans {
			entries = append(entries, entry{
				idx:   localArrowInsertPosition(stmts, p.required),
				line:  localArrowSourceLine(p.cand.m),
				order: p.cand.order,
				name:  p.cand.name,
				deps:  append([]string(nil), p.deps...),
				stmt:  &Let{Name: p.cand.name, Value: p.arrow, Decl: true},
			})
		}
		sortEntries := func() {
			sort.SliceStable(entries, func(i, j int) bool {
				if entries[i].idx != entries[j].idx {
					return entries[i].idx < entries[j].idx
				}
				if entries[i].line > 0 && entries[j].line > 0 && entries[i].line != entries[j].line {
					return entries[i].line < entries[j].line
				}
				if entries[i].order != entries[j].order {
					return entries[i].order < entries[j].order
				}
				return false
			})
		}
		sortEntries()
		nameIndex := func(name string) int {
			for i := range entries {
				if entries[i].name == name {
					return i
				}
			}
			return -1
		}
		// A dependent arrow must be declared after the sibling arrow it reads.
		// Promote its insertion point to the dependency's position when the
		// dependency is emitted in the same scope, then order equal-position
		// entries with dependencies first.
		for changed := true; changed; {
			changed = false
			for i := range entries {
				for _, dep := range entries[i].deps {
					if dep == entries[i].name {
						continue
					}
					j := nameIndex(dep)
					if j < 0 {
						continue
					}
					if entries[j].idx > entries[i].idx {
						entries[i].idx = entries[j].idx
						changed = true
					}
				}
			}
			if changed {
				sortEntries()
			}
		}
		for pass := 0; pass < len(entries)*len(entries)+1; pass++ {
			moved := false
			for i := range entries {
				for _, dep := range entries[i].deps {
					if dep == entries[i].name {
						continue
					}
					j := nameIndex(dep)
					if j <= i || entries[j].idx > entries[i].idx {
						continue
					}
					e := entries[j]
					copy(entries[i+1:j+1], entries[i:j])
					entries[i] = e
					moved = true
					break
				}
				if moved {
					break
				}
			}
			if !moved {
				break
			}
		}
		out := make([]Stmt, 0, len(stmts)+len(entries))
		ei := 0
		for pos := 0; pos <= len(stmts); pos++ {
			for ei < len(entries) && entries[ei].idx <= pos {
				out = append(out, entries[ei].stmt)
				ei++
			}
			if pos < len(stmts) {
				out = append(out, stmts[pos])
			}
		}
		for ei < len(entries) {
			out = append(out, entries[ei].stmt)
			ei++
		}
		*sp.scope.target = out
	}
}

func localArrowInsertPosition(stmts []Stmt, required map[string]bool) int {
	idx := 0
	for idx < len(stmts) {
		l, ok := stmts[idx].(*Let)
		if !ok || !l.Decl {
			break
		}
		if l.Value == nil && !required[l.Name] {
			break
		}
		idx++
	}
	// Required bindings may be declared after non-declaration statements; the
	// arrow must not be hoisted above the bindings its body reads.
	for i, s := range stmts {
		if l, ok := s.(*Let); ok && l.Decl && required[l.Name] && i >= idx {
			idx = i + 1
		}
	}
	// A required binding may be declared without a value and initialized by a
	// later top-level assignment (compiler capture cells such as
	// `$capture_a2_e0s2` follow this shape). Emit the closure after that
	// initializer so it never captures a placeholder before its binding exists.
	for name := range required {
		declIdx := -1
		for i, s := range stmts {
			l, ok := s.(*Let)
			if !ok || !l.Decl || l.Name != name {
				continue
			}
			if l.Value != nil {
				declIdx = -2
				break
			}
			declIdx = i
			break
		}
		if declIdx < 0 {
			continue
		}
		for i := declIdx + 1; i < len(stmts); i++ {
			a, ok := stmts[i].(*Assign)
			if !ok {
				continue
			}
			if v, ok := a.Target.(*Var); ok && v != nil && v.Name == name {
				if i+1 > idx {
					idx = i + 1
				}
				break
			}
		}
	}
	return idx
}
