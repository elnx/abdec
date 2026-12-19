package decomp

import (
	"fmt"
	"sort"
	"strings"

	"github.com/elnx/abdec/internal/abc"
)

// Nested classes in an ArkTS function compile to a class group in the module
// record. Their methods close over the lexical environment active where the
// class is defined. Because the renderer lifts a class group to module scope,
// those captured bindings would otherwise render as free identifiers. This
// pass closure-converts only proven captures into private fields initialized
// from extra constructor parameters and appends the captured values at the
// constructor call sites. Anything ambiguous fails closed.

type nestedCaptureOrigin struct {
	method uint32
	off    int
	slot   int
	valid  bool
}

type nestedClassCaptureField struct {
	source string
	field  string
	param  string
	typ    string
	origin nestedCaptureOrigin
}

type nestedClassCapturePlan struct {
	groupKey  string
	className string
	ctor      *abc.Method
	methods   []*abc.Method
	fields    []nestedClassCaptureField
}

// nestedPlanForClass returns the capture plan attached to a rendered class
// view, if any. The view is a shallow copy of the module record, so method
// pointers still identify the class group.
func nestedPlanForClass(cache *methodCache, c *abc.Class) *nestedClassCapturePlan {
	if cache == nil || c == nil || cache.nestedPlan == nil {
		return nil
	}
	for _, m := range c.Methods {
		if m == nil {
			continue
		}
		if plan := cache.nestedPlan[m]; plan != nil {
			return plan
		}
	}
	return nil
}

func nestedMethodEntry(f *abc.File, m *abc.Method, cache *methodCache) *methodEntry {
	if m == nil || cache == nil {
		return nil
	}
	if e, ok := cache.m[m]; ok {
		return e
	}
	if f == nil || m.Code == nil || len(m.Code.Bytes) == 0 {
		return nil
	}
	return cache.get(f, m)
}

func nestedClosureGraph(f *abc.File, m *abc.Method, e *methodEntry) *closureGraph {
	if e != nil && e.closure != nil {
		return e.closure
	}
	return methodClosureGraph(f, m)
}

// prepareNestedClassCaptures processes every module record in classes once.
func prepareNestedClassCaptures(f *abc.File, classes []*abc.Class, cache *methodCache) {
	if f == nil || cache == nil || len(classes) == 0 {
		return
	}
	if cache.nestedDone == nil {
		cache.nestedDone = map[*abc.Class]bool{}
	}
	for _, c := range classes {
		if c == nil || cache.nestedDone[c] {
			continue
		}
		cache.nestedDone[c] = true
		prepareNestedClassCapturesRecord(f, c, classes, cache)
	}
}

func prepareNestedClassCapturesRecord(f *abc.File, c *abc.Class, allRecords []*abc.Class, cache *methodCache) {
	if f == nil || c == nil || cache == nil {
		return
	}
	layout := moduleLayoutCached(f, cache, c, false)
	if layout.failSafe || len(layout.groups) == 0 {
		return
	}
	// Duplicate rendered class names make AST `new Name(...)` matching
	// ambiguous; those groups stay fail-closed.
	groupNameCount := map[string]int{}
	for _, rec := range allRecords {
		if rec == nil {
			continue
		}
		l := moduleLayoutCached(f, cache, rec, false)
		if l.failSafe {
			continue
		}
		for i := range l.groups {
			if n := l.groups[i].name; n != "" {
				groupNameCount[n]++
			}
		}
	}
	if len(groupNameCount) == 0 {
		for i := range layout.groups {
			if n := layout.groups[i].name; n != "" {
				groupNameCount[n]++
			}
		}
	}
	globals := collectGroupGlobals(f, allRecords, cache)
	definers := nestedClassDefiners(f, c, layout)
	parents := nestedInlinedParents(f, allRecords, cache)
	instantiationMethods := nestedRenderedMethods(f, allRecords, cache)

	// Re-run a bounded number of times so a later conversion can expose a
	// capture name inserted into an instantiation site of an earlier class.
	for range 3 {
		changed := false
		for i := range layout.groups {
			g := &layout.groups[i]
			if g.ctor == nil || g.name == "" || groupNameCount[g.name] != 1 {
				continue
			}
			if nestedApplyClassCapturePlan(f, c, g, layout, allRecords, instantiationMethods, globals, definers, parents, cache) {
				changed = true
			}
		}
		if !changed {
			break
		}
	}
}

// nestedClassDefiners returns the methods whose bytecode defines each class
// group (defineclasswithbuffer targeting the group's constructor or literal
// methods).
func nestedClassDefiners(f *abc.File, c *abc.Class, layout moduleLayout) map[string]map[uint32]bool {
	out := map[string]map[uint32]bool{}
	if f == nil || c == nil {
		return out
	}
	for _, m := range c.Methods {
		if m == nil || m.Code == nil || len(m.Code.Bytes) == 0 {
			continue
		}
		for _, in := range decodedInsts(m) {
			if in.Insn == nil || baseMnemonic(in.Insn.Mnemonic) != "defineclasswithbuffer" {
				continue
			}
			var targets []*abc.Method
			if t := definedMethod(f, m, &in); t != nil {
				targets = append(targets, t)
			}
			targets = append(targets, literalMethods(f, m, &in)...)
			for _, t := range targets {
				if t == nil {
					continue
				}
				info := parseModuleMethod(t)
				if info.kind != moduleMethodGroupCtor && info.kind != moduleMethodGroupMethod {
					continue
				}
				for gi := range layout.groups {
					if layout.groups[gi].key != info.groupKey {
						continue
					}
					if out[info.groupKey] == nil {
						out[info.groupKey] = map[uint32]bool{}
					}
					if m.ID != 0 {
						out[info.groupKey][m.ID] = true
					}
				}
			}
		}
	}
	return out
}

// nestedInlinedParents maps an inlined lambda method to the methods whose
// bytecode defines it. Lambda inlining only accepts a single definer.
func nestedInlinedParents(f *abc.File, classes []*abc.Class, cache *methodCache) map[uint32]map[uint32]bool {
	out := map[uint32]map[uint32]bool{}
	if f == nil || cache == nil || len(cache.inlined) == 0 {
		return out
	}
	inlinedIDs := map[uint32]bool{}
	for m, inlined := range cache.inlined {
		if inlined && m != nil && m.ID != 0 {
			inlinedIDs[m.ID] = true
		}
	}
	if len(inlinedIDs) == 0 {
		return out
	}
	for _, c := range classes {
		if c == nil {
			continue
		}
		for _, m := range c.Methods {
			if m == nil || m.Code == nil || len(m.Code.Bytes) == 0 {
				continue
			}
			for _, in := range decodedInsts(m) {
				if in.Insn == nil {
					continue
				}
				mn := baseMnemonic(in.Insn.Mnemonic)
				if mn != "definefunc" && mn != "definemethod" {
					continue
				}
				t := definedMethod(f, m, &in)
				if t == nil || t.ID == 0 || !inlinedIDs[t.ID] {
					continue
				}
				if out[t.ID] == nil {
					out[t.ID] = map[uint32]bool{}
				}
				if m.ID != 0 {
					out[t.ID][m.ID] = true
				}
			}
		}
	}
	return out
}

func nestedInlinedAncestor(targetID, methodID uint32, parents map[uint32]map[uint32]bool, cache *methodCache) bool {
	if targetID == 0 || methodID == 0 {
		return false
	}
	seen := map[uint32]bool{}
	queue := []uint32{targetID}
	for len(queue) > 0 {
		cur := queue[0]
		queue = queue[1:]
		if seen[cur] {
			continue
		}
		seen[cur] = true
		for parent := range parents[cur] {
			if parent == methodID {
				return true
			}
			if parent != 0 {
				queue = append(queue, parent)
			}
		}
	}
	return false
}

type nestedInstantiationMethod struct {
	m *abc.Method
	e *methodEntry
}

func nestedRenderedMethods(f *abc.File, classes []*abc.Class, cache *methodCache) []nestedInstantiationMethod {
	var out []nestedInstantiationMethod
	for _, c := range classes {
		if c == nil {
			continue
		}
		for _, m := range c.Methods {
			if m == nil || cache.inlined[m] || methodNameSkipped(m) {
				continue
			}
			e := nestedMethodEntry(f, m, cache)
			if e == nil || e.err != nil || e.res == nil || len(e.res.Stmts) == 0 {
				continue
			}
			out = append(out, nestedInstantiationMethod{m: m, e: e})
		}
	}
	return out
}

func nestedApplyClassCapturePlan(f *abc.File, c *abc.Class, g *moduleClassGroup, layout moduleLayout,
	allRecords []*abc.Class, instantiationMethods []nestedInstantiationMethod,
	globals map[string]bool, definersByGroup map[string]map[uint32]bool,
	parents map[uint32]map[uint32]bool, cache *methodCache) bool {
	if g == nil || g.ctor == nil || g.name == "" || cache == nil {
		return false
	}
	groupMethods := make([]*abc.Method, 0, len(g.methods))
	groupSet := map[*abc.Method]bool{}
	for _, m := range g.methods {
		if m == nil {
			continue
		}
		groupMethods = append(groupMethods, m)
		groupSet[m] = true
	}
	ctorEntry := nestedMethodEntry(f, g.ctor, cache)
	if ctorEntry == nil || ctorEntry.err != nil || ctorEntry.res == nil {
		return false
	}
	ctorGraph := nestedClosureGraph(f, g.ctor, ctorEntry)
	if ctorGraph == nil {
		return false
	}
	// The class-definition environment is the capture chain shared by the
	// class's methods. An empty constructor (the common compiler shape for a
	// local class used as a callback object) never reads a lexical variable and
	// therefore has no capture chain, so fall back to the first instance method
	// that does.
	var canonicalOrigins []lexFrameOrigin
	canonicalLevels := 0
	canonicalFound := false
	if ctorChain := ctorGraph.captures[g.ctor.ID]; ctorChain != nil {
		canonicalOrigins = append([]lexFrameOrigin(nil), ctorChain.origins...)
		canonicalLevels = len(ctorChain.levels)
		canonicalFound = true
	}
	if !canonicalFound {
		for _, m := range groupMethods {
			if m == nil || m == g.ctor || cache.inlined[m] {
				continue
			}
			e := nestedMethodEntry(f, m, cache)
			graph := nestedClosureGraph(f, m, e)
			if graph == nil {
				continue
			}
			chain := graph.captures[m.ID]
			if chain == nil || len(chain.origins) == 0 {
				continue
			}
			canonicalOrigins = append([]lexFrameOrigin(nil), chain.origins...)
			canonicalLevels = len(chain.levels)
			canonicalFound = true
			break
		}
	}
	if !canonicalFound {
		return false
	}

	isClassMethod := func(m *abc.Method, e *methodEntry) (*closureGraph, *lexCaptureChain, bool) {
		graph := nestedClosureGraph(f, m, e)
		if graph == nil {
			return nil, nil, false
		}
		chain := graph.captures[m.ID]
		if chain == nil {
			return graph, nil, false
		}
		if canonicalLevels > 0 {
			for level, co := range canonicalOrigins {
				if !co.valid {
					continue
				}
				if level >= len(chain.origins) {
					return graph, chain, false
				}
				mo := chain.origins[level]
				if !mo.valid || mo.method != co.method || mo.off != co.off {
					return graph, chain, false
				}
			}
		}
		return graph, chain, true
	}

	// Collect free reads/writes/raw tokens from the same class-env methods.
	// Only names that are both free here and visible in a capture chain can
	// become capture fields, so the chain scan below only records those names
	// instead of materializing a reference for every visible lexical slot.
	free := nestedFreeInfo{reads: map[string]bool{}, writes: map[string]bool{}, raw: map[string]bool{}}
	for _, m := range groupMethods {
		if cache.inlined[m] {
			continue
		}
		e := nestedMethodEntry(f, m, cache)
		if e == nil || e.err != nil || e.res == nil {
			continue
		}
		_, _, ok := isClassMethod(m, e)
		if !ok {
			continue
		}
		bound := nestedRawInitialBound(m, e, cache)
		nestedCollectFreeStmts(e.res.Stmts, bound, &free)
	}
	needed := map[string]bool{}
	for _, set := range []map[string]bool{free.reads, free.writes, free.raw} {
		for name := range set {
			if name == "" || globals[name] || !nestedCaptureSourceName(name) {
				continue
			}
			needed[name] = true
		}
	}
	if len(needed) == 0 {
		return false
	}

	type chainRef struct {
		name   string
		origin nestedCaptureOrigin
		flags  lexNameFlag
		order  int
	}
	type slotHit struct {
		slot int
		name string
	}
	var refsByName map[string][]chainRef
	var orderNames []string
	var orderSeen map[string]bool
	totalOrder := 0
	for _, m := range groupMethods {
		if cache.inlined[m] {
			continue
		}
		e := nestedMethodEntry(f, m, cache)
		if e == nil || e.err != nil || e.res == nil {
			continue
		}
		graph, chain, ok := isClassMethod(m, e)
		if !ok {
			continue
		}
		reads := graph.captureReads[m.ID]
		// Real closure graphs record exactly which captured slots each method
		// reads. A method that reads none (for example an empty constructor)
		// must not contribute ambient chain slots as capture fields.
		if graph.captureReads != nil && len(reads) == 0 {
			continue
		}
		for level := range chain.levels {
			var origin lexFrameOrigin
			if level < len(chain.origins) {
				origin = chain.origins[level]
			}
			var hits []slotHit
			for slot, name := range chain.levels[level] {
				if !needed[name] {
					continue
				}
				if graph.captureReads != nil {
					if !origin.valid {
						continue
					}
					key := lexOwnSlotKey{method: origin.method, off: origin.off, slot: slot}
					if !reads[key] {
						continue
					}
				}
				if free.writes[name] || free.raw[name] {
					// A direct binding write cannot be represented by a snapshot field
					// without a shared cell; raw text cannot be safely rewritten.
					return false
				}
				hits = append(hits, slotHit{slot: slot, name: name})
			}
			if len(hits) == 0 {
				continue
			}
			sort.Slice(hits, func(i, j int) bool { return hits[i].slot < hits[j].slot })
			for _, h := range hits {
				name := h.name
				ref := chainRef{
					name:   name,
					origin: nestedCaptureOrigin{method: origin.method, off: origin.off, slot: h.slot, valid: origin.valid},
					flags:  chain.flagsAt(level, h.slot),
					order:  totalOrder,
				}
				totalOrder++
				if refsByName == nil {
					refsByName = map[string][]chainRef{}
					orderSeen = map[string]bool{}
				}
				refsByName[name] = append(refsByName[name], ref)
				if !orderSeen[name] {
					orderSeen[name] = true
					orderNames = append(orderNames, name)
				}
			}
		}
	}
	if len(refsByName) == 0 {
		return false
	}

	// A compiler-recovered parameter register name (for example a4 for an
	// unnamed callback argument) carries the generic flag even though the
	// origin slot is provably initialized from a method argument. Accept it
	// when the defining slot has a recorded argument binding.
	captureNameProvable := func(ref chainRef) bool {
		if !ref.origin.valid {
			return false
		}
		if ref.flags&lexNameWeak != 0 {
			return false
		}
		if ref.flags&lexNameGeneric == 0 {
			return true
		}
		key := lexOwnSlotKey{method: ref.origin.method, off: ref.origin.off, slot: ref.origin.slot}
		_, ok := ctorGraph.slotArgs[key]
		return ok && !ctorGraph.slotArgBad[key]
	}
	var candidates []string
	for _, name := range orderNames {
		refs := refsByName[name]
		var origin nestedCaptureOrigin
		originSet := false
		bad := false
		for _, ref := range refs {
			if !captureNameProvable(ref) {
				bad = true
				break
			}
			if !originSet {
				origin = ref.origin
				originSet = true
			} else if origin != ref.origin {
				bad = true
				break
			}
		}
		if bad || !originSet {
			return false
		}
		candidates = append(candidates, name)
	}
	if len(candidates) == 0 {
		return false
	}
	// The same free name could be emitted by a method whose class chain uses
	// a different slot than the canonical reference; all agreeing refs were
	// checked above, but ensure each name has exactly one origin.
	originsFor := func(name string) (nestedCaptureOrigin, bool) {
		var origin nestedCaptureOrigin
		found := false
		for _, ref := range refsByName[name] {
			if !captureNameProvable(ref) {
				continue
			}
			if !found {
				origin = ref.origin
				found = true
			} else if origin != ref.origin {
				return nestedCaptureOrigin{}, false
			}
		}
		return origin, found
	}
	_ = originsFor

	// Reject self-instantiation inside the class's own methods.
	for _, entry := range instantiationMethods {
		if groupSet[entry.m] && nestedMentionsNewClass(entry.e.res.Stmts, g.name) {
			return false
		}
	}
	siteRendered := func(w bodyRewrite, name string) string {
		if r, ok := w.renames[name]; ok && r != "" {
			return r
		}
		return name
	}
	// Collect instantiation sites outside the class.
	type siteInfo struct {
		method *abc.Method
		entry  *methodEntry
	}
	var siteMethods []siteInfo
	siteSeen := map[*abc.Method]bool{}
	hasRawInstantiation := false
	for _, entry := range instantiationMethods {
		if groupSet[entry.m] {
			continue
		}
		if nestedRawMentionsClass(entry.e.res.Stmts, g.name) {
			hasRawInstantiation = true
		}
		if nestedMentionsNewClass(entry.e.res.Stmts, g.name) {
			if !siteSeen[entry.m] {
				siteSeen[entry.m] = true
				siteMethods = append(siteMethods, siteInfo{method: entry.m, entry: entry.e})
			}
		}
	}
	if hasRawInstantiation || len(siteMethods) == 0 {
		return false
	}

	// Only nested class groups (defined inside a function/lambda, not the
	// module initializer) are closure-converted. When bytecode has no definer
	// information (synthetic AST tests), fall back to the structural checks.
	definers := definersByGroup[g.key]
	hasDefiners := len(definers) > 0
	if hasDefiners {
		onlyMain := true
		for id := range definers {
			if id == 0 {
				continue
			}
			if methodByIDIn(c, id) == nil || methodByIDIn(c, id).Name != "func_main_0" {
				onlyMain = false
				break
			}
		}
		if onlyMain {
			return false
		}
	}
	_ = layout

	// Validate that each instantiation site has a provable value for every
	// captured binding. We collect the site methods' rendered bindings through
	// the AST; class method bodies still hold source capture names.
	type captureNeed struct {
		field  string
		origin nestedCaptureOrigin
	}
	needs := make([]captureNeed, 0, len(candidates))
	for _, name := range candidates {
		origin, ok := originsFor(name)
		if !ok {
			return false
		}
		needs = append(needs, captureNeed{field: name, origin: origin})
	}
	for _, site := range siteMethods {
		m := site.method
		e := site.entry
		// Verify enclosing closure provenance when bytecode provides it.
		if hasDefiners {
			allowed := false
			if definers[m.ID] {
				allowed = true
			} else {
				for did := range definers {
					if nestedInlinedAncestor(did, m.ID, parents, cache) {
						allowed = true
						break
					}
				}
			}
			if !allowed {
				return false
			}
		}
		w := cachedBodyRewrite(m, e)
		initialBound := nestedRenderedInitialBound(m, e, w)
		sites, rawRef, ok := nestedFindNewSites(e.res.Stmts, g.name, initialBound, w)
		if !ok || rawRef || len(sites) == 0 {
			return false
		}
		graph := nestedClosureGraph(f, m, e)
		var chain *lexCaptureChain
		if graph != nil {
			chain = graph.captures[m.ID]
		}
		renderedNeeds := make([]string, len(needs))
		for i, need := range needs {
			renderedNeeds[i] = siteRendered(w, need.field)
		}
		for _, siteBound := range sites {
			for i, need := range needs {
				name := need.field
				siteName := renderedNeeds[i]
				origin := need.origin
				_, boundVisible := siteBound[name]
				if !boundVisible && siteName != name {
					_, boundVisible = siteBound[siteName]
				}
				// Origin method that is part of this instantiation closure
				// (the defining method itself or an inlined definer) must be
				// visible as a rendered binding at the call site.
				originLocal := origin.method == m.ID
				if !originLocal && hasDefiners {
					for did := range definers {
						if origin.method == did && nestedInlinedAncestor(did, m.ID, parents, cache) {
							originLocal = true
							break
						}
					}
				}
				if originLocal {
					if !boundVisible {
						return false
					}
					continue
				}
				if !hasDefiners && boundVisible {
					// Synthetic AST fixtures carry no bytecode provenance;
					// a visible binding at the site is the only structural
					// proof available. Real bytecode always has definers.
					continue
				}
				// Outer capture: the instantiation method itself must capture
				// the same origin frame/slot under the same source name, and no
				// local binding may shadow it at the call site.
				if boundVisible {
					return false
				}
				if chain == nil || !nestedChainHasOrigin(chain, name, origin) {
					return false
				}
			}
		}
	}

	// Choose collision-free field and constructor parameter names.
	view := *c
	view.Name = g.name
	view.Methods = nil
	view.Methods = append(view.Methods, g.methods...)
	// Match renderModuleLayout's static initializer inclusion for field recovery.
	for _, sm := range c.Methods {
		if sm != nil && isStaticInitializerMethod(sm) && methodGroupKey(sm.Name) == g.key {
			view.Methods = append(view.Methods, sm)
		}
	}
	names := moduleClassMethodNames(c, layout)
	basePlan := buildClassFieldPlan(f, &view, cache, names)
	usedFields := map[string]bool{"constructor": true}
	for _, fl := range basePlan.fields {
		usedFields[fl.name] = true
	}
	for _, m := range groupMethods {
		if n, ok := names.lookup(m); ok && n != "" {
			usedFields[n] = true
		}
	}
	baseRewrite := cachedBodyRewrite(g.ctor, ctorEntry)
	if !baseRewrite.realParams {
		// A variadic constructor would need its existing user arguments
		// preserved by position. Only allow the empty/no-user-arg case where
		// the body does not depend on the synthetic args binding.
		n := 0
		if g.ctor.Code != nil {
			n = int(g.ctor.Code.NumArgs)
		}
		if n > hiddenArgCount(g.ctor, n) {
			return false
		}
		refs := referencedNames(ctorEntry.res.Stmts)
		raw := rawIdentRefs(ctorEntry.res.Stmts)
		if refs["args"] || refs["arguments"] || raw["args"] || raw["arguments"] {
			return false
		}
		hidden := hiddenArgCount(g.ctor, n)
		// A compiler-empty constructor commonly returns the hidden receiver
		// argument (a2). Rewrite that receiver to `this` so the augmented real
		// parameter list does not drop its only binding.
		if hidden == 3 && n >= hidden && refs[argVarName(2)] && !raw[argVarName(2)] {
			ctorEntry.res.Stmts = renameStmts(ctorEntry.res.Stmts, map[string]string{argVarName(2): "this"})
			refs = referencedNames(ctorEntry.res.Stmts)
			raw = rawIdentRefs(ctorEntry.res.Stmts)
		}
		for i := 0; i < n; i++ {
			if refs[argVarName(i)] || raw[argVarName(i)] {
				return false
			}
		}
	}
	usedParams := map[string]bool{"this": true, "super": true, "args": true, "arguments": true}
	for _, p := range baseRewrite.params {
		if p.name != "" {
			usedParams[p.name] = true
		}
	}
	for name := range nestedCtorLocalNames(ctorEntry.res.Stmts) {
		usedParams[name] = true
	}
	newFields := make([]nestedClassCaptureField, 0, len(candidates))
	for _, name := range candidates {
		origin, ok := originsFor(name)
		if !ok {
			return false
		}
		token := lexAliasToken(name)
		field := name
		if !validClassFieldName(field) || usedFields[field] {
			field = "capture_" + token
			for n := 2; usedFields[field] || !validClassFieldName(field); n++ {
				field = fmt.Sprintf("capture_%s_%d", token, n)
			}
		}
		usedFields[field] = true
		param := name
		if !validIdent(param) || isReservedWord(param) || usedParams[param] || param == "this" || param == "super" {
			param = "capture_" + token
			for n := 2; usedParams[param] || !validIdent(param) || isReservedWord(param); n++ {
				param = fmt.Sprintf("capture_%s_%d", token, n)
			}
		}
		usedParams[param] = true
		newFields = append(newFields, nestedClassCaptureField{
			source: name,
			field:  field,
			param:  param,
			typ:    "any",
			origin: origin,
		})
	}

	// Apply: rewrite class method captures to this.<field>, then augment the
	// constructor with parameters and field assignments.
	subs := make(map[string]string, len(newFields))
	for _, nf := range newFields {
		subs[nf.source] = nf.field
	}
	for _, m := range groupMethods {
		if cache.inlined[m] || methodNameSkipped(m) {
			continue
		}
		e := nestedMethodEntry(f, m, cache)
		if e == nil || e.err != nil || e.res == nil {
			continue
		}
		_, _, ok := isClassMethod(m, e)
		if !ok {
			continue
		}
		bound := nestedRawInitialBound(m, e, cache)
		e.res.Stmts = nestedRewriteFreeStmts(e.res.Stmts, subs, bound)
		if m == g.ctor {
			continue
		}
		e.rewrite = nil
		e.types = nil
		e.invalidateNormalized()
	}
	// Constructor: add assignments after super and extend its parameter list.
	assigns := make([]Stmt, 0, len(newFields))
	for _, nf := range newFields {
		assigns = append(assigns, &Assign{
			Target: &Prop{Obj: varExpr("this"), Name: nf.field},
			Value:  varExpr(nf.param),
		})
	}
	ctorStmts := ctorEntry.res.Stmts
	insertAt := nestedCtorInsertIndex(ctorStmts)
	updated := make([]Stmt, 0, len(ctorStmts)+len(assigns))
	updated = append(updated, ctorStmts[:insertAt]...)
	updated = append(updated, assigns...)
	updated = append(updated, ctorStmts[insertAt:]...)
	ctorEntry.res.Stmts = updated
	ctorEntry.types = nil
	ctorEntry.invalidateNormalized()
	newRewrite := baseRewrite
	newRewrite.realParams = true
	if len(baseRewrite.params) > 0 || baseRewrite.realParams {
		newRewrite.params = append(append([]argLocalParam(nil), baseRewrite.params...), func() []argLocalParam {
			out := make([]argLocalParam, len(newFields))
			for i, nf := range newFields {
				out[i] = argLocalParam{name: nf.param, typ: nf.typ}
			}
			return out
		}()...)
	} else {
		out := make([]argLocalParam, len(newFields))
		for i, nf := range newFields {
			out[i] = argLocalParam{name: nf.param, typ: nf.typ}
		}
		newRewrite.params = out
	}
	ctorEntry.rewrite = &newRewrite

	// Update every `new Class(...)` call site in the validated methods.
	argSources := make([]string, len(newFields))
	for i, nf := range newFields {
		argSources[i] = nf.source
	}
	for _, site := range siteMethods {
		site.entry.res.Stmts = nestedAppendNewArgs(site.entry.res.Stmts, g.name, argSources)
		site.entry.types = nil
		site.entry.invalidateNormalized()
		if site.method == g.ctor {
			continue
		}
		// Keep any existing rewrite if the caller's signature was computed
		// before the call-site mutation; renderer recomputes when unset.
	}

	// Store/merge the plan so field rendering and later passes can see it.
	if cache.nestedPlan == nil {
		cache.nestedPlan = map[*abc.Method]*nestedClassCapturePlan{}
	}
	plan := cache.nestedPlan[g.ctor]
	if plan == nil {
		plan = &nestedClassCapturePlan{groupKey: g.key, className: g.name, ctor: g.ctor}
	}
	plan.methods = groupMethods
	plan.fields = append(plan.fields, newFields...)
	for _, m := range groupMethods {
		cache.nestedPlan[m] = plan
	}
	return true
}

func nestedCaptureSourceName(name string) bool {
	if name == "" || !validIdent(name) || isReservedWord(name) || strings.HasPrefix(name, "$") {
		return false
	}
	switch name {
	case "this", "super", "args", "arguments":
		return false
	}
	return true
}

func methodByIDIn(c *abc.Class, id uint32) *abc.Method {
	if c == nil || id == 0 {
		return nil
	}
	for _, m := range c.Methods {
		if m != nil && m.ID == id {
			return m
		}
	}
	return nil
}

func nestedChainHasOrigin(chain *lexCaptureChain, name string, origin nestedCaptureOrigin) bool {
	if chain == nil || !origin.valid {
		return false
	}
	for level := range chain.levels {
		if level >= len(chain.origins) {
			continue
		}
		o := chain.origins[level]
		if !o.valid || o.method != origin.method || o.off != origin.off {
			continue
		}
		if chain.levels[level][origin.slot] == name && chain.flagsAt(level, origin.slot)&(lexNameGeneric|lexNameWeak) == 0 {
			return true
		}
	}
	return false
}

func nestedCtorInsertIndex(stmts []Stmt) int {
	for i, s := range stmts {
		es, ok := s.(*ExprStmt)
		if !ok {
			continue
		}
		call, ok := es.Value.(*Call)
		if !ok {
			continue
		}
		if v, ok := call.Callee.(*Var); ok && v.Name == "super" {
			return i + 1
		}
	}
	for i, s := range stmts {
		if _, ok := s.(*Comment); !ok {
			return i
		}
	}
	return len(stmts)
}

func nestedCtorLocalNames(stmts []Stmt) map[string]bool {
	out := map[string]bool{}
	forEachStmt(stmts, func(s Stmt) {
		switch x := s.(type) {
		case *Let:
			if x.Name != "" {
				out[x.Name] = true
			}
		case *ForOf:
			if x.Decl != "" {
				out[x.Decl] = true
			}
		case *Try:
			for _, c := range x.Catches {
				if c.Param != "" {
					out[c.Param] = true
				}
			}
		}
	})
	return out
}

func nestedMentionsNewClass(stmts []Stmt, className string) bool {
	found := false
	walkBody(stmts, func(e Expr) {
		n, ok := e.(*New)
		if !ok {
			return
		}
		if v, ok := n.Callee.(*Var); ok && v.Name == className {
			found = true
		}
	}, nil)
	return found
}

func nestedRawMentionsClass(stmts []Stmt, className string) bool {
	found := false
	walkBody(stmts, func(e Expr) {
		switch x := e.(type) {
		case *Raw:
			if mentionsIdent(x.Text, className) {
				found = true
			}
		case *ProtocolExpr:
			if mentionsIdent(exprString(x), className) {
				found = true
			}
		}
	}, func(text string) {
		if mentionsIdent(text, className) {
			found = true
		}
	})
	return found
}

// ---- free variable analysis and rewriting ----

type nestedFreeInfo struct {
	reads  map[string]bool
	writes map[string]bool
	raw    map[string]bool
}

func nestedRawInitialBound(m *abc.Method, e *methodEntry, cache *methodCache) map[string]bool {
	bound := map[string]bool{
		"this": true, "super": true, "args": true, "arguments": true,
		"undefined": true, "null": true, "true": true, "false": true,
	}
	if m != nil && m.Code != nil {
		for i := 0; i < int(m.Code.NumArgs); i++ {
			bound[argVarName(i)] = true
		}
	}
	if e != nil && e.res != nil {
		for _, d := range e.res.Decls {
			bound[d] = true
		}
	}
	if cache != nil && cache.nestedPlan != nil {
		if plan := cache.nestedPlan[m]; plan != nil {
			for _, nf := range plan.fields {
				if nf.param != "" {
					bound[nf.param] = true
				}
			}
		}
	}
	return bound
}

func nestedRenderedInitialBound(m *abc.Method, e *methodEntry, w bodyRewrite) map[string]bool {
	bound := map[string]bool{"this": true, "super": true, "args": true, "arguments": true}
	if w.realParams {
		for _, p := range w.params {
			if p.name != "" {
				bound[p.name] = true
			}
		}
	} else if m != nil && m.Code != nil {
		for i := 0; i < int(m.Code.NumArgs); i++ {
			name := argVarName(i)
			if r, ok := w.renames[name]; ok && r != "" && r != "this" {
				name = r
			}
			bound[name] = true
		}
		bound["args"] = true
	}
	for _, r := range w.renames {
		if r != "" && r != "this" {
			bound[r] = true
		}
	}
	if e != nil && e.res != nil {
		for _, d := range e.res.Decls {
			if d == "" {
				continue
			}
			name := d
			if r, ok := w.renames[name]; ok && r != "" {
				name = r
			}
			bound[name] = true
		}
	}
	return bound
}

func cloneBoolSet(in map[string]bool) map[string]bool {
	out := make(map[string]bool, len(in))
	for k, v := range in {
		if v {
			out[k] = true
		}
	}
	return out
}

func nestedCollectFreeStmts(stmts []Stmt, bound map[string]bool, info *nestedFreeInfo) {
	var walkExpr func(Expr, map[string]bool)
	var walkList func([]Stmt, map[string]bool) map[string]bool
	walkExpr = func(e Expr, b map[string]bool) {
		if e == nil {
			return
		}
		switch x := e.(type) {
		case *Var:
			if !b[x.Name] {
				info.reads[x.Name] = true
			}
		case *Raw:
			for _, tok := range identTokens(x.Text) {
				info.raw[tok] = true
			}
		case *ProtocolExpr:
			for _, tok := range identTokens(exprString(x)) {
				info.raw[tok] = true
			}
			walkExpr(x.Target, b)
		case *Prop:
			walkExpr(x.Obj, b)
		case *Index:
			walkExpr(x.Obj, b)
			walkExpr(x.Idx, b)
		case *Call:
			walkExpr(x.Callee, b)
			for _, a := range x.Args {
				walkExpr(a, b)
			}
		case *New:
			walkExpr(x.Callee, b)
			for _, a := range x.Args {
				walkExpr(a, b)
			}
		case *Bin:
			walkExpr(x.L, b)
			walkExpr(x.R, b)
		case *Un:
			walkExpr(x.X, b)
		case *Ternary:
			walkExpr(x.Cond, b)
			walkExpr(x.Then, b)
			walkExpr(x.Else, b)
		case *ObjectLit:
			for _, f := range x.Fields {
				walkExpr(f.Value, b)
			}
		case *ArrayLit:
			for _, el := range x.Elems {
				walkExpr(el, b)
			}
		case *Await:
			walkExpr(x.X, b)
		case *Cast:
			walkExpr(x.X, b)
		case *Arrow:
			nb := cloneBoolSet(b)
			for _, p := range x.Params {
				if p != "" {
					nb[p] = true
				}
			}
			if x.Result != nil {
				walkExpr(x.Result, nb)
			}
			walkList(x.Body, cloneBoolSet(nb))
		}
	}
	walkList = func(list []Stmt, b map[string]bool) map[string]bool {
		if b == nil {
			b = map[string]bool{}
		}
		for _, s := range list {
			switch x := s.(type) {
			case *Let:
				walkExpr(x.Value, b)
				if x.Decl {
					if x.Name != "" {
						b[x.Name] = true
					}
				} else if x.Name != "" && !b[x.Name] {
					info.writes[x.Name] = true
				}
			case *Assign:
				switch t := x.Target.(type) {
				case *Var:
					if !b[t.Name] {
						info.writes[t.Name] = true
					}
				default:
					walkExpr(x.Target, b)
				}
				walkExpr(x.Value, b)
			case *ExprStmt:
				walkExpr(x.Value, b)
			case *Return:
				walkExpr(x.Value, b)
			case *Throw:
				walkExpr(x.Value, b)
			case *If:
				walkExpr(x.Cond, b)
				walkList(x.Then, cloneBoolSet(b))
				walkList(x.Else, cloneBoolSet(b))
			case *While:
				walkExpr(x.Cond, b)
				walkList(x.Body, cloneBoolSet(b))
			case *DoWhile:
				walkList(x.Body, cloneBoolSet(b))
				walkExpr(x.Cond, b)
			case *For:
				fb := cloneBoolSet(b)
				fb = walkList(x.Init, fb)
				walkExpr(x.Cond, fb)
				walkList(x.Post, fb)
				walkList(x.Body, cloneBoolSet(fb))
			case *ForOf:
				walkExpr(x.Iterable, b)
				fb := cloneBoolSet(b)
				if x.Decl != "" {
					fb[x.Decl] = true
				}
				walkList(x.Body, fb)
			case *Switch:
				walkExpr(x.Discriminant, b)
				sb := cloneBoolSet(b)
				for _, c := range x.Cases {
					walkExpr(c.Value, sb)
					sb = walkList(c.Body, sb)
				}
			case *Try:
				walkList(x.Body, cloneBoolSet(b))
				for _, c := range x.Catches {
					cb := cloneBoolSet(b)
					if c.Param != "" {
						cb[c.Param] = true
					}
					walkList(c.Body, cb)
				}
				walkList(x.Finally, cloneBoolSet(b))
			case *RawStmt:
				for _, tok := range identTokens(x.Text) {
					info.raw[tok] = true
				}
			}
		}
		return b
	}
	walkList(stmts, bound)
}

func nestedRewriteFreeStmts(stmts []Stmt, fields map[string]string, bound map[string]bool) []Stmt {
	if len(fields) == 0 || len(stmts) == 0 {
		return stmts
	}
	fieldExpr := func(name string) (Expr, bool) {
		field, ok := fields[name]
		if !ok || field == "" {
			return nil, false
		}
		return &Prop{Obj: varExpr("this"), Name: field}, true
	}
	var rwExpr func(Expr, map[string]bool) Expr
	var rwList func([]Stmt, map[string]bool) []Stmt
	rwExpr = func(e Expr, b map[string]bool) Expr {
		if e == nil {
			return nil
		}
		switch x := e.(type) {
		case *Var:
			if !b[x.Name] {
				if rep, ok := fieldExpr(x.Name); ok {
					return rep
				}
			}
			return x
		case *Prop:
			obj := rwExpr(x.Obj, b)
			if obj == x.Obj {
				return x
			}
			return &Prop{Obj: obj, Name: x.Name}
		case *Index:
			obj := rwExpr(x.Obj, b)
			idx := rwExpr(x.Idx, b)
			if obj == x.Obj && idx == x.Idx {
				return x
			}
			return &Index{Obj: obj, Idx: idx}
		case *Call:
			callee := rwExpr(x.Callee, b)
			args := rwExprSlice(x.Args, b, rwExpr)
			if callee == x.Callee && sameExprSlice(args, x.Args) {
				return x
			}
			return &Call{Callee: callee, Args: args}
		case *New:
			callee := rwExpr(x.Callee, b)
			args := rwExprSlice(x.Args, b, rwExpr)
			if callee == x.Callee && sameExprSlice(args, x.Args) {
				return x
			}
			return &New{Callee: callee, Args: args}
		case *Bin:
			l := rwExpr(x.L, b)
			r := rwExpr(x.R, b)
			if l == x.L && r == x.R {
				return x
			}
			return &Bin{Op: x.Op, L: l, R: r}
		case *Un:
			inner := rwExpr(x.X, b)
			if inner == x.X {
				return x
			}
			return &Un{Op: x.Op, X: inner}
		case *Ternary:
			cond := rwExpr(x.Cond, b)
			then := rwExpr(x.Then, b)
			els := rwExpr(x.Else, b)
			if cond == x.Cond && then == x.Then && els == x.Else {
				return x
			}
			return &Ternary{Cond: cond, Then: then, Else: els}
		case *ObjectLit:
			changed := false
			nf := make([]ObjectField, len(x.Fields))
			for i, f := range x.Fields {
				nf[i] = ObjectField{Key: f.Key, Value: rwExpr(f.Value, b)}
				if nf[i].Value != f.Value {
					changed = true
				}
			}
			if !changed {
				return x
			}
			return &ObjectLit{Fields: nf}
		case *ArrayLit:
			elems := rwExprSlice(x.Elems, b, rwExpr)
			if sameExprSlice(elems, x.Elems) {
				return x
			}
			return &ArrayLit{Elems: elems, Spread: x.Spread}
		case *Await:
			inner := rwExpr(x.X, b)
			if inner == x.X {
				return x
			}
			return &Await{X: inner}
		case *Cast:
			inner := rwExpr(x.X, b)
			if inner == x.X {
				return x
			}
			return &Cast{X: inner, Type: x.Type}
		case *ProtocolExpr:
			target := rwExpr(x.Target, b)
			if target == x.Target {
				return x
			}
			cp := *x
			cp.Target = target
			return &cp
		case *Arrow:
			nb := cloneBoolSet(b)
			for _, p := range x.Params {
				if p != "" {
					nb[p] = true
				}
			}
			cp := *x
			if x.Result != nil {
				cp.Result = rwExpr(x.Result, nb)
			}
			if x.Body != nil {
				cp.Body = rwList(x.Body, cloneBoolSet(nb))
			}
			return &cp
		}
		return e
	}
	rwList = func(list []Stmt, b map[string]bool) []Stmt {
		if b == nil {
			b = map[string]bool{}
		}
		out := make([]Stmt, len(list))
		copy(out, list)
		cur := b
		for i, s := range list {
			switch x := s.(type) {
			case *Let:
				val := rwExpr(x.Value, cur)
				if x.Decl {
					if x.Name != "" {
						cur[x.Name] = true
					}
				}
				if val == x.Value {
					out[i] = x
				} else {
					out[i] = &Let{Name: x.Name, Type: x.Type, Value: val, Decl: x.Decl}
				}
			case *Assign:
				target := x.Target
				switch t := target.(type) {
				case *Var:
					if !cur[t.Name] {
						if rep, ok := fieldExpr(t.Name); ok {
							target = rep
						}
					}
				default:
					target = rwExpr(target, cur)
				}
				val := rwExpr(x.Value, cur)
				if target == x.Target && val == x.Value {
					out[i] = x
				} else {
					out[i] = &Assign{Target: target, Value: val}
				}
			case *ExprStmt:
				val := rwExpr(x.Value, cur)
				if val != x.Value {
					out[i] = &ExprStmt{Value: val}
				}
			case *Return:
				val := rwExpr(x.Value, cur)
				if val != x.Value {
					out[i] = &Return{Value: val}
				}
			case *Throw:
				val := rwExpr(x.Value, cur)
				if val != x.Value {
					out[i] = &Throw{Value: val}
				}
			case *If:
				cond := rwExpr(x.Cond, cur)
				then := rwList(x.Then, cloneBoolSet(cur))
				els := rwList(x.Else, cloneBoolSet(cur))
				if cond == x.Cond && sameStmtSlice(then, x.Then) && sameStmtSlice(els, x.Else) {
					out[i] = x
				} else {
					out[i] = &If{Cond: cond, Then: then, Else: els}
				}
			case *While:
				cond := rwExpr(x.Cond, cur)
				body := rwList(x.Body, cloneBoolSet(cur))
				if cond == x.Cond && sameStmtSlice(body, x.Body) {
					out[i] = x
				} else {
					out[i] = &While{Cond: cond, Body: body}
				}
			case *DoWhile:
				body := rwList(x.Body, cloneBoolSet(cur))
				cond := rwExpr(x.Cond, cur)
				if cond == x.Cond && sameStmtSlice(body, x.Body) {
					out[i] = x
				} else {
					out[i] = &DoWhile{Cond: cond, Body: body}
				}
			case *For:
				fb := cloneBoolSet(cur)
				init := rwList(x.Init, fb)
				for j, is := range init {
					if l, ok := is.(*Let); ok && l.Decl && j < len(x.Init) {
						fb[l.Name] = true
					}
				}
				cond := rwExpr(x.Cond, fb)
				post := rwList(x.Post, fb)
				body := rwList(x.Body, cloneBoolSet(fb))
				if cond == x.Cond && sameStmtSlice(init, x.Init) && sameStmtSlice(post, x.Post) && sameStmtSlice(body, x.Body) {
					out[i] = x
				} else {
					out[i] = &For{Init: init, Cond: cond, Post: post, Body: body}
				}
			case *ForOf:
				iter := rwExpr(x.Iterable, cur)
				fb := cloneBoolSet(cur)
				if x.Decl != "" {
					fb[x.Decl] = true
				}
				body := rwList(x.Body, fb)
				if iter == x.Iterable && sameStmtSlice(body, x.Body) {
					out[i] = x
				} else {
					out[i] = &ForOf{Decl: x.Decl, Key: x.Key, Iterable: iter, Body: body}
				}
			case *Switch:
				disc := rwExpr(x.Discriminant, cur)
				cases := make([]SwitchCase, len(x.Cases))
				sb := cloneBoolSet(cur)
				changed := disc != x.Discriminant
				for j, c := range x.Cases {
					val := rwExpr(c.Value, sb)
					body := rwList(c.Body, sb)
					cases[j] = SwitchCase{Value: val, Body: body}
					if val != c.Value || !sameStmtSlice(body, c.Body) {
						changed = true
					}
					for _, bs := range body {
						if l, ok := bs.(*Let); ok && l.Decl {
							sb[l.Name] = true
						}
					}
				}
				if !changed {
					out[i] = x
				} else {
					out[i] = &Switch{Discriminant: disc, Cases: cases}
				}
			case *Try:
				body := rwList(x.Body, cloneBoolSet(cur))
				catches := make([]Catch, len(x.Catches))
				changed := !sameStmtSlice(body, x.Body)
				for j, c := range x.Catches {
					cb := cloneBoolSet(cur)
					if c.Param != "" {
						cb[c.Param] = true
					}
					nb := rwList(c.Body, cb)
					if !sameStmtSlice(nb, c.Body) {
						changed = true
					}
					catches[j] = Catch{Type: c.Type, Param: c.Param, Body: nb}
				}
				fin := rwList(x.Finally, cloneBoolSet(cur))
				if !sameStmtSlice(fin, x.Finally) {
					changed = true
				}
				if !changed {
					out[i] = x
				} else {
					out[i] = &Try{Body: body, Catches: catches, Finally: fin}
				}
			}
		}
		return out
	}
	return rwList(stmts, cloneBoolSet(bound))
}

func rwExprSlice(in []Expr, bound map[string]bool, rw func(Expr, map[string]bool) Expr) []Expr {
	var out []Expr
	for i, e := range in {
		ne := rw(e, bound)
		if ne != e && out == nil {
			out = make([]Expr, len(in))
			copy(out, in[:i])
		}
		if out != nil {
			out[i] = ne
		}
	}
	if out == nil {
		return in
	}
	return out
}

// ---- instantiation-site discovery/rewrite ----

type nestedNewSiteInfo struct {
	bound map[string]bool
}

func nestedFindNewSites(stmts []Stmt, className string, initial map[string]bool, w bodyRewrite) ([]map[string]bool, bool, bool) {
	var sites []map[string]bool
	rawRef := false
	ok := true
	var walkExpr func(Expr, map[string]bool)
	var walkList func([]Stmt, map[string]bool)
	rendered := func(name string) string {
		if name == "" {
			return ""
		}
		if r, exists := w.renames[name]; exists && r != "" {
			return r
		}
		return name
	}
	walkExpr = func(e Expr, b map[string]bool) {
		if e == nil || !ok {
			return
		}
		switch x := e.(type) {
		case *Raw:
			if mentionsIdent(x.Text, className) {
				rawRef = true
			}
		case *ProtocolExpr:
			if mentionsIdent(exprString(x), className) {
				rawRef = true
			}
			walkExpr(x.Target, b)
		case *Prop:
			walkExpr(x.Obj, b)
		case *Index:
			walkExpr(x.Obj, b)
			walkExpr(x.Idx, b)
		case *Call:
			walkExpr(x.Callee, b)
			for _, a := range x.Args {
				walkExpr(a, b)
			}
		case *New:
			if v, isVar := x.Callee.(*Var); isVar && v.Name == className {
				sites = append(sites, cloneBoolSet(b))
			}
			walkExpr(x.Callee, b)
			for _, a := range x.Args {
				walkExpr(a, b)
			}
		case *Bin:
			walkExpr(x.L, b)
			walkExpr(x.R, b)
		case *Un:
			walkExpr(x.X, b)
		case *Ternary:
			walkExpr(x.Cond, b)
			walkExpr(x.Then, b)
			walkExpr(x.Else, b)
		case *ObjectLit:
			for _, f := range x.Fields {
				walkExpr(f.Value, b)
			}
		case *ArrayLit:
			for _, el := range x.Elems {
				walkExpr(el, b)
			}
		case *Await:
			walkExpr(x.X, b)
		case *Cast:
			walkExpr(x.X, b)
		case *Arrow:
			nb := cloneBoolSet(b)
			for _, p := range x.Params {
				if p != "" {
					nb[p] = true
				}
			}
			if x.Result != nil {
				walkExpr(x.Result, nb)
			}
			walkList(x.Body, cloneBoolSet(nb))
		}
	}
	walkList = func(list []Stmt, b map[string]bool) {
		if b == nil {
			b = map[string]bool{}
		}
		for _, s := range list {
			if !ok {
				return
			}
			switch x := s.(type) {
			case *Let:
				walkExpr(x.Value, b)
				if x.Decl && x.Name != "" {
					b[rendered(x.Name)] = true
				}
			case *Assign:
				walkExpr(x.Target, b)
				walkExpr(x.Value, b)
			case *ExprStmt:
				walkExpr(x.Value, b)
			case *Return:
				walkExpr(x.Value, b)
			case *Throw:
				walkExpr(x.Value, b)
			case *If:
				walkExpr(x.Cond, b)
				walkList(x.Then, cloneBoolSet(b))
				walkList(x.Else, cloneBoolSet(b))
			case *While:
				walkExpr(x.Cond, b)
				walkList(x.Body, cloneBoolSet(b))
			case *DoWhile:
				walkList(x.Body, cloneBoolSet(b))
				walkExpr(x.Cond, b)
			case *For:
				fb := cloneBoolSet(b)
				walkList(x.Init, fb)
				for _, is := range x.Init {
					if l, isLet := is.(*Let); isLet && l.Decl && l.Name != "" {
						fb[rendered(l.Name)] = true
					}
				}
				walkExpr(x.Cond, fb)
				walkList(x.Post, fb)
				walkList(x.Body, cloneBoolSet(fb))
			case *ForOf:
				walkExpr(x.Iterable, b)
				fb := cloneBoolSet(b)
				if x.Decl != "" {
					fb[x.Decl] = true
				}
				walkList(x.Body, fb)
			case *Switch:
				walkExpr(x.Discriminant, b)
				sb := cloneBoolSet(b)
				for _, c := range x.Cases {
					walkExpr(c.Value, sb)
					walkList(c.Body, sb)
				}
			case *Try:
				walkList(x.Body, cloneBoolSet(b))
				for _, c := range x.Catches {
					cb := cloneBoolSet(b)
					if c.Param != "" {
						cb[c.Param] = true
					}
					walkList(c.Body, cb)
				}
				walkList(x.Finally, cloneBoolSet(b))
			case *RawStmt:
				if mentionsIdent(x.Text, className) {
					rawRef = true
				}
			}
		}
	}
	walkList(stmts, cloneBoolSet(initial))
	return sites, rawRef, ok
}

func nestedAppendNewArgs(stmts []Stmt, className string, argSources []string) []Stmt {
	if len(stmts) == 0 || len(argSources) == 0 {
		return stmts
	}
	newArgs := func() []Expr {
		out := make([]Expr, len(argSources))
		for i, name := range argSources {
			out[i] = varExpr(name)
		}
		return out
	}
	var rwExpr func(Expr) Expr
	var rwList func([]Stmt) []Stmt
	rwExpr = func(e Expr) Expr {
		if e == nil {
			return nil
		}
		switch x := e.(type) {
		case *Prop:
			obj := rwExpr(x.Obj)
			if obj == x.Obj {
				return x
			}
			return &Prop{Obj: obj, Name: x.Name}
		case *Index:
			obj := rwExpr(x.Obj)
			idx := rwExpr(x.Idx)
			if obj == x.Obj && idx == x.Idx {
				return x
			}
			return &Index{Obj: obj, Idx: idx}
		case *Call:
			callee := rwExpr(x.Callee)
			args := rwExprList(x.Args, rwExpr)
			if callee == x.Callee && sameExprSlice(args, x.Args) {
				return x
			}
			return &Call{Callee: callee, Args: args}
		case *New:
			callee := rwExpr(x.Callee)
			args := rwExprList(x.Args, rwExpr)
			if v, ok := x.Callee.(*Var); ok && v.Name == className {
				args = append(append([]Expr(nil), args...), newArgs()...)
				return &New{Callee: callee, Args: args}
			}
			if callee == x.Callee && sameExprSlice(args, x.Args) {
				return x
			}
			return &New{Callee: callee, Args: args}
		case *Bin:
			l := rwExpr(x.L)
			r := rwExpr(x.R)
			if l == x.L && r == x.R {
				return x
			}
			return &Bin{Op: x.Op, L: l, R: r}
		case *Un:
			inner := rwExpr(x.X)
			if inner == x.X {
				return x
			}
			return &Un{Op: x.Op, X: inner}
		case *Ternary:
			cond := rwExpr(x.Cond)
			then := rwExpr(x.Then)
			els := rwExpr(x.Else)
			if cond == x.Cond && then == x.Then && els == x.Else {
				return x
			}
			return &Ternary{Cond: cond, Then: then, Else: els}
		case *ObjectLit:
			changed := false
			nf := make([]ObjectField, len(x.Fields))
			for i, f := range x.Fields {
				nf[i] = ObjectField{Key: f.Key, Value: rwExpr(f.Value)}
				if nf[i].Value != f.Value {
					changed = true
				}
			}
			if !changed {
				return x
			}
			return &ObjectLit{Fields: nf}
		case *ArrayLit:
			elems := rwExprList(x.Elems, rwExpr)
			if sameExprSlice(elems, x.Elems) {
				return x
			}
			return &ArrayLit{Elems: elems, Spread: x.Spread}
		case *Await:
			inner := rwExpr(x.X)
			if inner == x.X {
				return x
			}
			return &Await{X: inner}
		case *Cast:
			inner := rwExpr(x.X)
			if inner == x.X {
				return x
			}
			return &Cast{X: inner, Type: x.Type}
		case *ProtocolExpr:
			target := rwExpr(x.Target)
			if target == x.Target {
				return x
			}
			cp := *x
			cp.Target = target
			return &cp
		case *Arrow:
			cp := *x
			if x.Result != nil {
				cp.Result = rwExpr(x.Result)
			}
			if x.Body != nil {
				cp.Body = rwList(x.Body)
			}
			return &cp
		}
		return e
	}
	rwList = func(list []Stmt) []Stmt {
		out := make([]Stmt, len(list))
		copy(out, list)
		for i, s := range list {
			switch x := s.(type) {
			case *Let:
				val := rwExpr(x.Value)
				if val != x.Value {
					out[i] = &Let{Name: x.Name, Type: x.Type, Value: val, Decl: x.Decl}
				}
			case *Assign:
				target := rwExpr(x.Target)
				val := rwExpr(x.Value)
				if target != x.Target || val != x.Value {
					out[i] = &Assign{Target: target, Value: val}
				}
			case *ExprStmt:
				val := rwExpr(x.Value)
				if val != x.Value {
					out[i] = &ExprStmt{Value: val}
				}
			case *Return:
				val := rwExpr(x.Value)
				if val != x.Value {
					out[i] = &Return{Value: val}
				}
			case *Throw:
				val := rwExpr(x.Value)
				if val != x.Value {
					out[i] = &Throw{Value: val}
				}
			case *If:
				cond := rwExpr(x.Cond)
				then := rwList(x.Then)
				els := rwList(x.Else)
				if cond == x.Cond && sameStmtSlice(then, x.Then) && sameStmtSlice(els, x.Else) {
					out[i] = x
				} else {
					out[i] = &If{Cond: cond, Then: then, Else: els}
				}
			case *While:
				cond := rwExpr(x.Cond)
				body := rwList(x.Body)
				if cond == x.Cond && sameStmtSlice(body, x.Body) {
					out[i] = x
				} else {
					out[i] = &While{Cond: cond, Body: body}
				}
			case *DoWhile:
				body := rwList(x.Body)
				cond := rwExpr(x.Cond)
				if cond == x.Cond && sameStmtSlice(body, x.Body) {
					out[i] = x
				} else {
					out[i] = &DoWhile{Cond: cond, Body: body}
				}
			case *For:
				init := rwList(x.Init)
				cond := rwExpr(x.Cond)
				post := rwList(x.Post)
				body := rwList(x.Body)
				if cond == x.Cond && sameStmtSlice(init, x.Init) && sameStmtSlice(post, x.Post) && sameStmtSlice(body, x.Body) {
					out[i] = x
				} else {
					out[i] = &For{Init: init, Cond: cond, Post: post, Body: body}
				}
			case *ForOf:
				iter := rwExpr(x.Iterable)
				body := rwList(x.Body)
				if iter == x.Iterable && sameStmtSlice(body, x.Body) {
					out[i] = x
				} else {
					out[i] = &ForOf{Decl: x.Decl, Key: x.Key, Iterable: iter, Body: body}
				}
			case *Switch:
				disc := rwExpr(x.Discriminant)
				cases := make([]SwitchCase, len(x.Cases))
				changed := disc != x.Discriminant
				for j, c := range x.Cases {
					val := rwExpr(c.Value)
					body := rwList(c.Body)
					cases[j] = SwitchCase{Value: val, Body: body}
					if val != c.Value || !sameStmtSlice(body, c.Body) {
						changed = true
					}
				}
				if !changed {
					out[i] = x
				} else {
					out[i] = &Switch{Discriminant: disc, Cases: cases}
				}
			case *Try:
				body := rwList(x.Body)
				catches := make([]Catch, len(x.Catches))
				changed := !sameStmtSlice(body, x.Body)
				for j, c := range x.Catches {
					nb := rwList(c.Body)
					if !sameStmtSlice(nb, c.Body) {
						changed = true
					}
					catches[j] = Catch{Type: c.Type, Param: c.Param, Body: nb}
				}
				fin := rwList(x.Finally)
				if !sameStmtSlice(fin, x.Finally) {
					changed = true
				}
				if !changed {
					out[i] = x
				} else {
					out[i] = &Try{Body: body, Catches: catches, Finally: fin}
				}
			}
		}
		return out
	}
	return rwList(stmts)
}

func rwExprList(in []Expr, rw func(Expr) Expr) []Expr {
	var out []Expr
	for i, e := range in {
		ne := rw(e)
		if ne != e && out == nil {
			out = make([]Expr, len(in))
			copy(out, in[:i])
		}
		if out != nil {
			out[i] = ne
		}
	}
	if out == nil {
		return in
	}
	return out
}
