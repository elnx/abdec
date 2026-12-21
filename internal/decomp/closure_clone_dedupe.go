package decomp

import (
	"reflect"
	"sort"
	"strings"

	"github.com/elnx/abdec/internal/abc"
)

// collapseClonedBuilderLambdas detects compiler-cloned nested lambdas and
// rewrites the clone reference to the canonical sibling definition instead of
// emitting two identical bodies. ArkUI's params-generator transform clones a
// component's inline builder lambda into a nested lambda inside the generated
// paramsLambda method: both methods live in the same rendering scope once the
// enclosing lambda is reconstructed, and the clone adds no distinct capture or
// binding semantics. Collapsing the clone keeps one definition and lets every
// generated params object reference it directly.
//
// The pass fails closed: a pair is only collapsed when both methods are named
// single-definition/single-reference lambdas with structurally identical
// bodies, the clone lives inside a lambda child of the canonical's defining
// parent, the clone's free names are not bound by that child lambda, and the
// clone's defining body needs no raw rewriting.
func collapseClonedBuilderLambdas(f *abc.File, methodInfo map[*abc.Method]lambdaMethodInfo,
	allMethods []*abc.Method, cache *methodCache, graph *lambdaCodeGraph,
	skip map[*abc.Method]bool) {
	if f == nil || cache == nil || graph == nil || !graph.hasCode || len(allMethods) == 0 {
		return
	}
	nameToMethod := make(map[string]*abc.Method, len(allMethods))
	nameCount := make(map[string]int, len(allMethods))
	for _, m := range allMethods {
		if m == nil {
			continue
		}
		info, ok := methodInfo[m]
		if !ok || info.name == "" {
			continue
		}
		nameCount[info.name]++
		nameToMethod[info.name] = m
	}
	for name, n := range nameCount {
		if n != 1 {
			delete(nameToMethod, name)
		}
	}
	// Only live methods with unique rendered names can be clone participants;
	// suppressed names must not resolve from later comparisons.
	for name, m := range nameToMethod {
		if m == nil || cache.inlined[m] {
			delete(nameToMethod, name)
		}
	}

	type clonePair struct {
		canonical *abc.Method
		clone     *abc.Method
		definer   *abc.Method
	}
	var pairs []clonePair
	for i, a := range allMethods {
		if skip[a] || !namedCloneCandidate(f, a, methodInfo, cache, graph) {
			continue
		}
		pa := singleMethodDefiner(graph, a)
		if pa == nil {
			continue
		}
		aInfo, ok := methodInfo[a]
		if !ok || aInfo.name == "" {
			continue
		}
		for j, b := range allMethods {
			if i == j || skip[b] || !namedCloneCandidate(f, b, methodInfo, cache, graph) {
				continue
			}
			if a.ClassID != b.ClassID || a.Code.NumArgs != b.Code.NumArgs {
				continue
			}
			bInfo, ok := methodInfo[b]
			if !ok || bInfo.name == "" {
				continue
			}
			if rawLambdaBaseName(a.Name) != rawLambdaBaseName(b.Name) {
				continue
			}
			q := singleMethodDefiner(graph, b)
			if q == nil || q == a || q == b || q == pa || skip[q] || !lambdaLikeMethod(q) {
				continue
			}
			if singleMethodDefiner(graph, q) != pa {
				continue
			}
			if _, ok := methodInfo[q]; !ok {
				continue
			}
			pairs = append(pairs, clonePair{canonical: a, clone: b, definer: q})
		}
	}
	if len(pairs) == 0 {
		return
	}
	sort.SliceStable(pairs, func(i, j int) bool {
		if pairs[i].canonical.ID != pairs[j].canonical.ID {
			return pairs[i].canonical.ID < pairs[j].canonical.ID
		}
		return pairs[i].clone.ID < pairs[j].clone.ID
	})
	pinned := map[*abc.Method]bool{}
	eqMemo := map[[2]uint32]bool{}
	for _, pair := range pairs {
		a, b, q := pair.canonical, pair.clone, pair.definer
		if cache.inlined[a] || cache.inlined[b] || cache.inlined[q] || pinned[b] {
			continue
		}
		ae := cache.get(f, a)
		be := cache.get(f, b)
		qe := cache.get(f, q)
		if ae == nil || ae.err != nil || ae.res == nil ||
			be == nil || be.err != nil || be.res == nil ||
			qe == nil || qe.err != nil || qe.res == nil {
			continue
		}
		if methodHasRawOrProtocol(ae.res.Stmts) || methodHasRawOrProtocol(be.res.Stmts) {
			continue
		}
		if !clonedLambdaFreeNamesSafe(f, q, qe, b, be, nameToMethod) {
			continue
		}
		visiting := map[[2]uint32]bool{}
		if !clonedMethodBodiesEqual(a, ae, b, be, cache, f, nameToMethod, eqMemo, visiting) {
			continue
		}
		aInfo, aok := methodInfo[a]
		bInfo, bok := methodInfo[b]
		if !aok || !bok || !validIdent(aInfo.name) || isReservedWord(aInfo.name) || aInfo.name == "this" {
			continue
		}
		if countNamedVarRefs(qe.res.Stmts, bInfo.name) != 1 ||
			rawMentionsTarget(qe.res.Stmts, bInfo.name) ||
			rawMentionsTarget(qe.res.Stmts, aInfo.name) {
			continue
		}
		if methodEntryHasBinding(qe, aInfo.name) || isMethodArgName(q, aInfo.name) ||
			methodBoundNames(f, q, qe, qe.res.Stmts)[aInfo.name] {
			continue
		}
		renamed := renameStmts(qe.res.Stmts, map[string]string{bInfo.name: aInfo.name})
		qe.res.Stmts = renamed
		qe.rewrite = nil
		qe.types = nil
		qe.invalidateNormalized()
		pinned[a] = true
		suppressClonedLambdaSubtree(allMethods, methodInfo, cache, graph, b, pinned)
	}
}

func namedCloneCandidate(f *abc.File, m *abc.Method, methodInfo map[*abc.Method]lambdaMethodInfo,
	cache *methodCache, graph *lambdaCodeGraph) bool {
	if m == nil || m.Code == nil || m.ID == 0 || cache.inlined[m] || m.IsConstructor() {
		return false
	}
	if !lambdaLikeMethod(m) || !graph.hasCode {
		return false
	}
	if graph.defCount[m.ID] != 1 || graph.refCount[m.ID] != 1 {
		return false
	}
	info, ok := methodInfo[m]
	if !ok || info.name == "" || strings.HasPrefix(info.name, "$") ||
		!validIdent(info.name) || isReservedWord(info.name) || info.name == "this" {
		return false
	}
	if f == nil || f.ClassAt(m.ClassID) == nil {
		return false
	}
	if raw := m.Name; raw == "" || strings.Contains(raw, "=#") || strings.Contains(raw, "<ctor>") {
		return false
	}
	return true
}

func singleMethodDefiner(graph *lambdaCodeGraph, m *abc.Method) *abc.Method {
	if graph == nil || m == nil || m.ID == 0 || graph.defCount[m.ID] != 1 {
		return nil
	}
	defs := graph.definers[m.ID]
	if len(defs) != 1 || defs[0] == nil || defs[0] == m {
		return nil
	}
	return defs[0]
}

func rawLambdaBaseName(raw string) string {
	raw = strings.TrimSpace(raw)
	if i := strings.LastIndexByte(raw, '#'); i >= 0 {
		raw = raw[i+1:]
	}
	return raw
}

func methodHasRawOrProtocol(stmts []Stmt) bool {
	bad := false
	forEachStmt(stmts, func(s Stmt) {
		if _, ok := s.(*RawStmt); ok {
			bad = true
		}
	})
	walkBody(stmts, func(e Expr) {
		switch e.(type) {
		case *Raw, *ProtocolExpr:
			bad = true
		}
	}, nil)
	return bad
}

// clonedLambdaFreeNamesSafe rejects a clone whose free references would bind
// to locals owned by the clone's defining lambda instead of the canonical
// definition's enclosing scope.
func clonedLambdaFreeNamesSafe(f *abc.File, q *abc.Method, qe *methodEntry,
	clone *abc.Method, cloneEntry *methodEntry, nameToMethod map[string]*abc.Method) bool {
	if clone == nil || cloneEntry == nil || cloneEntry.res == nil || qe == nil || qe.res == nil {
		return false
	}
	params := methodArgNames(clone)
	free, _, ok := analyzeLambdaFreeNames(cloneEntry.res.Stmts, params, cloneEntry.res.Decls)
	if !ok {
		return false
	}
	qBound := methodBoundNames(f, q, qe, qe.res.Stmts)
	for name := range free {
		if name == "" || name == "this" || name == "arguments" || name == "args" {
			continue
		}
		if _, isMethod := nameToMethod[name]; isMethod {
			continue
		}
		if isMethodArgName(q, name) || methodEntryHasBinding(qe, name) || qBound[name] {
			return false
		}
	}
	return true
}

func clonedMethodBodiesEqual(a *abc.Method, ae *methodEntry, b *abc.Method, be *methodEntry,
	cache *methodCache, f *abc.File, nameToMethod map[string]*abc.Method,
	memo, visiting map[[2]uint32]bool) bool {
	if a == b {
		return true
	}
	if a == nil || b == nil || a.ID == 0 || b.ID == 0 || ae == nil || be == nil || ae.res == nil || be.res == nil {
		return false
	}
	key := [2]uint32{a.ID, b.ID}
	if v, ok := memo[key]; ok {
		return v
	}
	if visiting[key] {
		return true
	}
	if a.Code == nil || b.Code == nil || a.Code.NumArgs != b.Code.NumArgs {
		memo[key] = false
		return false
	}
	if len(ae.res.Decls) != len(be.res.Decls) {
		memo[key] = false
		return false
	}
	visiting[key] = true
	ok := cloneValueEqual(reflect.ValueOf(ae.res.Stmts), reflect.ValueOf(be.res.Stmts),
		func(ma, mb *abc.Method) bool {
			if ma == nil || mb == nil {
				return true
			}
			ea, eb := cache.get(f, ma), cache.get(f, mb)
			return clonedMethodBodiesEqual(ma, ea, mb, eb, cache, f, nameToMethod, memo, visiting)
		}, nameToMethod, memo, visiting)
	delete(visiting, key)
	memo[key] = ok
	return ok
}

func cloneValueEqual(va, vb reflect.Value, methodEq func(*abc.Method, *abc.Method) bool,
	nameToMethod map[string]*abc.Method, memo, visiting map[[2]uint32]bool) bool {
	if !va.IsValid() || !vb.IsValid() {
		return va.IsValid() == vb.IsValid()
	}
	if va.Kind() == reflect.Interface {
		if va.IsNil() || vb.IsNil() {
			return va.IsNil() == vb.IsNil()
		}
		return cloneValueEqual(va.Elem(), vb.Elem(), methodEq, nameToMethod, memo, visiting)
	}
	if va.Kind() == reflect.Pointer {
		if va.IsNil() || vb.IsNil() {
			return va.IsNil() == vb.IsNil()
		}
		if va.Type() != vb.Type() {
			return false
		}
		return cloneValueEqual(va.Elem(), vb.Elem(), methodEq, nameToMethod, memo, visiting)
	}
	if va.Type() != vb.Type() {
		return false
	}
	switch va.Kind() {
	case reflect.Struct:
		if va.Type() == reflect.TypeFor[Var]() {
			na := va.FieldByName("Name").String()
			nb := vb.FieldByName("Name").String()
			if na == nb {
				return true
			}
			ma, oka := nameToMethod[na]
			mb, okb := nameToMethod[nb]
			if oka && okb {
				return methodEq(ma, mb)
			}
			return false
		}
		for i := 0; i < va.NumField(); i++ {
			if !cloneValueEqual(va.Field(i), vb.Field(i), methodEq, nameToMethod, memo, visiting) {
				return false
			}
		}
		return true
	case reflect.Slice:
		if va.Len() != vb.Len() {
			return false
		}
		for i := 0; i < va.Len(); i++ {
			if !cloneValueEqual(va.Index(i), vb.Index(i), methodEq, nameToMethod, memo, visiting) {
				return false
			}
		}
		return true
	case reflect.String:
		return va.String() == vb.String()
	case reflect.Bool:
		return va.Bool() == vb.Bool()
	case reflect.Int, reflect.Int8, reflect.Int16, reflect.Int32, reflect.Int64:
		return va.Int() == vb.Int()
	case reflect.Uint, reflect.Uint8, reflect.Uint16, reflect.Uint32, reflect.Uint64, reflect.Uintptr:
		return va.Uint() == vb.Uint()
	case reflect.Float32, reflect.Float64:
		return va.Float() == vb.Float()
	case reflect.Map:
		if va.Len() != vb.Len() {
			return false
		}
		iter := va.MapRange()
		for iter.Next() {
			k := iter.Key()
			vbItem := vb.MapIndex(k)
			if !vbItem.IsValid() {
				return false
			}
			if !cloneValueEqual(iter.Value(), vbItem, methodEq, nameToMethod, memo, visiting) {
				return false
			}
		}
		return true
	}
	if va.CanInterface() && vb.CanInterface() {
		return reflect.DeepEqual(va.Interface(), vb.Interface())
	}
	return false
}

func suppressClonedLambdaSubtree(allMethods []*abc.Method, methodInfo map[*abc.Method]lambdaMethodInfo,
	cache *methodCache, graph *lambdaCodeGraph, root *abc.Method, keep map[*abc.Method]bool) {
	if root == nil || graph == nil {
		return
	}
	suppressed := map[*abc.Method]bool{root: true}
	for changed := true; changed; {
		changed = false
		for _, m := range allMethods {
			if m == nil || m.Code == nil || suppressed[m] || keep[m] {
				continue
			}
			if _, ok := methodInfo[m]; !ok {
				continue
			}
			if graph.defCount[m.ID] != 1 {
				continue
			}
			defs := graph.definers[m.ID]
			if len(defs) != 1 || defs[0] == nil || !suppressed[defs[0]] {
				continue
			}
			anyRef, external := false, false
			for caller, refs := range graph.refs {
				if refs[m.ID] <= 0 {
					continue
				}
				anyRef = true
				if caller != m && !suppressed[caller] {
					external = true
					break
				}
			}
			if !anyRef || external {
				continue
			}
			suppressed[m] = true
			changed = true
		}
	}
	if cache.inlined == nil {
		cache.inlined = map[*abc.Method]bool{}
	}
	if cache.inlineParent == nil {
		cache.inlineParent = map[*abc.Method]*abc.Method{}
	}
	for m := range suppressed {
		cache.inlined[m] = true
		cache.inlineParent[m] = nil
	}
}
