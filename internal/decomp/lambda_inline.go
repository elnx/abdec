package decomp

import (
	"fmt"
	"maps"
	"slices"
	"sort"
	"strconv"
	"strings"

	"github.com/elnx/abdec/internal/abc"
	"github.com/elnx/abdec/internal/isa"
)

// This file reconstructs simple anonymous arrow callbacks inline at their call
// sites. The compiler emits every arrow as a separate method referenced by a
// synthetic name ($lambda, $, $_2, ...); the prepass runs after all methods in
// a source group are decompiled and before rendering. It only inlines a
// conservative slice: a structurally anonymous lambda defined and referenced
// exactly once by the same method, used directly as a call/new argument, with
// only provably in-scope captures and no opaque/raw constructs.

type lambdaCandidate struct {
	m    *abc.Method
	rec  *abc.Class
	name string
}

type lambdaMethodInfo struct {
	rec  *abc.Class
	name string
}

type lambdaCodeGraph struct {
	refs     map[*abc.Method]map[uint32]int
	refCount map[uint32]int
	definers map[uint32][]*abc.Method
	defCount map[uint32]int
	hasCode  bool
}

type lambdaScanOcc struct {
	directArg  bool
	promiseArg bool
	unsafe     bool
	env        map[string]string // rendered caller name -> raw cached name
}

type lambdaScanState struct {
	target string
	w      bodyRewrite
	occ    []lambdaScanOcc
	// dropAssigns records dead staging stores `v = $lambda` whose value is
	// never read before v is overwritten or the block returns/throws. They
	// are not real lambda uses and are removed together with the inline.
	dropAssigns map[*Assign]bool
}

// inlineBatch shares one caller scan across sibling lambda candidates that all
// have the same caller and nesting depth. The caller rewrite and root bindings
// are snapshotted at batch start; if either changes or an inlined arrow mentions
// a pending target, that target falls back to an individual scan.
type inlineBatch struct {
	w      bodyRewrite
	env    map[string]string
	states map[string]*lambdaScanState
	active bool
}

func inlineLambdasInGroup(f *abc.File, classes []*abc.Class, cache *methodCache) {
	if f == nil || cache == nil || len(classes) == 0 {
		return
	}
	var records []*abc.Class
	methodInfo := map[*abc.Method]lambdaMethodInfo{}
	var allMethods []*abc.Method
	namesByRec := map[*abc.Class]methodNames{}
	arkuiRec := map[*abc.Class]bool{}
	for _, c := range classes {
		if c == nil {
			continue
		}
		records = append(records, c)
		names := classMethodNamesCached(f, c)
		namesByRec[c] = names
		arkuiRec[c] = arkuiClassInfoFor(f, c).Struct
		for _, m := range c.Methods {
			if m == nil {
				continue
			}
			n, _ := names.lookup(m)
			methodInfo[m] = lambdaMethodInfo{rec: c, name: n}
			allMethods = append(allMethods, m)
		}
	}
	resolveClosureOwnCells(f, records, cache)
	globals := collectGroupGlobals(f, records, cache)
	graph := buildLambdaCodeGraph(f, allMethods)

	// ArkUI struct records mix component-builder lambdas with user event and
	// status callbacks. Identify the builder lambdas from the page plan so
	// only non-builder handler lambdas are candidates; builder lambdas are
	// reconstructed by arkui_build and must stay standalone.
	arkuiBuilder := map[*abc.Method]bool{}
	for _, c := range records {
		if !arkuiRec[c] {
			continue
		}
		markArkUIComponentBuilders(f, c, cache, arkuiBuilder)
	}
	var cands []lambdaCandidate
	for _, c := range records {
		names := namesByRec[c]
		for _, m := range c.Methods {
			if m == nil {
				continue
			}
			anon := anonymousLambdaMethod(m)
			if !anon && !namedNestedCaptureMethod(f, m, cache, graph, methodInfo) {
				continue
			}
			if graph.hasCode && len(graph.definers[m.ID]) == 1 &&
				graph.definers[m.ID][0] != nil && methodNameSkipped(graph.definers[m.ID][0]) {
				// Module initializer scaffolding lambdas stay standalone so the
				// module-main suppression pass still recognizes the wiring.
				continue
			}
			if arkuiRec[c] && arkuiBuilder[m] {
				// Builder lambdas consumed by a reconstructed ArkUI page plan
				// must stay standalone until the build parser consumes them.
				continue
			}
			name, ok := names.lookup(m)
			if !ok || name == "" {
				continue
			}
			cands = append(cands, lambdaCandidate{m: m, rec: c, name: name})
		}
	}
	depthMemo := map[*abc.Method]int{}
	depthOf := func(m *abc.Method) int {
		return lambdaNestingDepth(graph, m, depthMemo, map[*abc.Method]bool{})
	}
	sort.SliceStable(cands, func(i, j int) bool {
		di, dj := depthOf(cands[i].m), depthOf(cands[j].m)
		if di != dj {
			return di > dj
		}
		if cands[i].rec.ID != cands[j].rec.ID {
			return cands[i].rec.ID < cands[j].rec.ID
		}
		if cands[i].m.ID != cands[j].m.ID {
			return cands[i].m.ID > cands[j].m.ID
		}
		return cands[i].name < cands[j].name
	})
	// Count how many methods in the group render each name. A name that
	// collides across class-group namespaces cannot be attributed by AST text
	// alone when multiple callers mention it.
	nameCount := map[string]int{}
	for _, m := range allMethods {
		if info, ok := methodInfo[m]; ok && info.name != "" {
			nameCount[info.name]++
		}
	}
	// Inline nested callbacks before the lambdas that define them. A lambda
	// defined inside another lambda has a greater nesting depth; once the
	// outer lambda is copied into its caller, later changes to the inner
	// standalone body would no longer be visible.
	refsCache := map[*abc.Method]map[string]bool{}
	depths := make([]int, len(cands))
	for i := range cands {
		depths[i] = depthOf(cands[i].m)
	}
	processed := make([]bool, len(cands))
	preCaller := make([]*abc.Method, len(cands))
	preDone := make([]bool, len(cands))
	quickCaller := func(i int) *abc.Method {
		if preDone[i] {
			return preCaller[i]
		}
		preDone[i] = true
		preCaller[i] = inlineCallerQuick(cands[i], methodInfo, cache, graph)
		return preCaller[i]
	}
	for i := 0; i < len(cands); i++ {
		if processed[i] {
			continue
		}
		if cache.inlined[cands[i].m] {
			processed[i] = true
			continue
		}
		caller := quickCaller(i)
		var groupIdx []int
		if caller != nil && graph.hasCode && identTokenName(cands[i].name) {
			groupIdx = append(groupIdx, i)
			names := map[string]bool{cands[i].name: true}
			for j := i + 1; j < len(cands); j++ {
				if depths[j] != depths[i] {
					break
				}
				if processed[j] || cache.inlined[cands[j].m] {
					continue
				}
				if !identTokenName(cands[j].name) || names[cands[j].name] {
					continue
				}
				if quickCaller(j) != caller {
					continue
				}
				groupIdx = append(groupIdx, j)
				names[cands[j].name] = true
			}
		}
		var batch *inlineBatch
		if len(groupIdx) >= 2 {
			if ce := cache.get(f, caller); ce != nil && ce.res != nil {
				w := cachedBodyRewrite(caller, ce)
				rootEnv, rootOK := callerRootBindings(f, caller, ce, w)
				if rootOK {
					states := make(map[string]*lambdaScanState, len(groupIdx))
					for _, idx := range groupIdx {
						states[cands[idx].name] = &lambdaScanState{target: cands[idx].name, w: w}
					}
					batchEnv := cloneEnv(rootEnv)
					scanCallerStmtsTargets(ce.res.Stmts, rootEnv, w, states)
					batch = &inlineBatch{w: w, env: batchEnv, states: states, active: true}
				}
			}
		}
		if batch == nil {
			processed[i] = true
			tryInlineLambda(f, cands[i], records, methodInfo, allMethods, cache, globals, graph, nameCount, arkuiRec, arkuiBuilder, refsCache, nil)
			continue
		}
		for _, idx := range groupIdx {
			processed[idx] = true
			if cache.inlined[cands[idx].m] {
				continue
			}
			tryInlineLambda(f, cands[idx], records, methodInfo, allMethods, cache, globals, graph, nameCount, arkuiRec, arkuiBuilder, refsCache, batch)
		}
	}
	// Reconstruct local arrows after call-site inlining so their lifted bodies
	// reflect any nested callbacks that were already inlined, then suppress the
	// standalone methods. Named arrows go first so anonymous lambdas can depend
	// on a reconstructed named binding.
	reconstructLocalArrowsInGroup(f, records, methodInfo, allMethods, cache, globals, graph, arkuiRec, arkuiBuilder, false, false)
	reconstructLocalArrowsInGroup(f, records, methodInfo, allMethods, cache, globals, graph, arkuiRec, arkuiBuilder, true, false)
}

// anonymousLambdaMethod recognizes compiler-emitted anonymous arrow methods by
// their encoded name structure, not merely by a rendered "$lambda" string.
func anonymousLambdaMethod(m *abc.Method) bool {
	if m == nil || m.Code == nil {
		return false
	}
	raw := strings.TrimSpace(m.Name)
	if raw == "" || m.IsConstructor() || strings.Contains(raw, "=#") || raw == "<ctor>" {
		return false
	}
	// Legacy/synthetic fixtures sometimes use a plain synthetic name.
	if raw == "$lambda" || strings.HasPrefix(raw, "$lambda_") {
		return true
	}
	last := strings.LastIndexByte(raw, '#')
	if last < 0 {
		return false
	}
	suffix := raw[last+1:]
	if !methodSuffixAnonymous(suffix) {
		// Named nested function/lambda: keep standalone.
		return false
	}
	if i := strings.Index(raw, "~@"); i >= 0 && lambdaMarkerBoundary(raw, i) {
		rest := raw[i+2:]
		j := 0
		for j < len(rest) && !strings.ContainsRune("=><#*", rune(rest[j])) {
			j++
		}
		if j == 0 {
			return false
		}
		tail := rest[j:]
		if strings.HasPrefix(tail, "=@") {
			// A group lambda/field initializer marker (`#~@0=@0*#`) is an
			// anonymous arrow method too; nested class group markers still
			// belong to their own group.
			inner := tail[2:]
			k := 0
			for k < len(inner) && isModuleHex(inner[k]) {
				k++
			}
			if k == 0 || k >= len(inner) || inner[k] != '*' || strings.Contains(tail, "~@") {
				return false
			}
			return true
		}
		if strings.HasPrefix(tail, "=") {
			return false
		}
		if !(strings.HasPrefix(tail, ">@") || strings.HasPrefix(tail, "<@")) {
			return false
		}
		// A nested class group marker inside the tail belongs to that group,
		// not to a method lambda of the current group.
		return !strings.Contains(tail, "~@")
	}
	if hashedAnonymousLambdaName(raw) {
		return true
	}
	if scopePrefixedAnonymousLambdaName(raw) {
		return true
	}
	return strings.HasPrefix(raw, "#*@") || strings.HasPrefix(raw, "#*#")
}

// scopePrefixedAnonymousLambdaName recognizes anonymous lambdas nested inside
// module scope segments, for example `#&@0*@1*#^1`. The suffix after the last
// '#' is an anonymous counter and the prefix is a valid compiler scope chain.
func scopePrefixedAnonymousLambdaName(raw string) bool {
	if raw == "" || raw[0] != '#' || strings.Contains(raw, "~@") {
		return false
	}
	last := strings.LastIndexByte(raw, '#')
	if last <= 0 || !methodSuffixAnonymous(raw[last+1:]) {
		return false
	}
	prefix := raw[:last]
	if !strings.Contains(prefix, "*@") && !strings.Contains(prefix, ">@") && !strings.Contains(prefix, "<@") {
		return false
	}
	return validModuleGroupPrefix(prefix)
}

// lambdaMarkerBoundary reports whether the `~@` marker at index i begins a
// lambda-name segment. Compiler class-group prefixes place one or more
// `&@<hex>` segments between the leading `#` and `~@` (for example
// `#&@0~@3=@3*#`), so accept that prefix chain as well as `#`/`*`.
func lambdaMarkerBoundary(raw string, i int) bool {
	for {
		if i == 0 || raw[i-1] == '#' || raw[i-1] == '*' {
			return true
		}
		k := i - 1
		for k >= 0 && isModuleHex(raw[k]) {
			k--
		}
		if k < 1 || k == i-1 || raw[k] != '@' || raw[k-1] != '&' {
			return false
		}
		i = k - 1
	}
}

// hashedAnonymousLambdaName recognizes compiler-hashed anonymous method names
// such as #14146176222598767573# (and the _N duplicate suffix form). They are
// emitted for anonymous callbacks in module records whose methods use
// ECMAScript class/static syntax.
func hashedAnonymousLambdaName(raw string) bool {
	if len(raw) < 3 || raw[0] != '#' || raw[len(raw)-1] != '#' {
		return false
	}
	inner := raw[1 : len(raw)-1]
	digit := false
	for i := range len(inner) {
		c := inner[i]
		switch {
		case c >= '0' && c <= '9':
			digit = true
		case c == '_' && i > 0 && i < len(inner)-1 && inner[i-1] != '_' && inner[i+1] != '_':
		default:
			return false
		}
	}
	return digit
}

// lambdaNestingDepth counts how many lambda methods define m through the
// definition graph. Methods defined by ordinary class/function methods have
// depth one, so deeper nested callbacks are inlined first.
func lambdaLikeMethod(m *abc.Method) bool {
	return methodIsLambda(m) || (m != nil && (strings.Contains(m.Name, "=@") ||
		hashedAnonymousLambdaName(m.Name) || scopePrefixedAnonymousLambdaName(m.Name)))
}

// namedNestedCaptureMethod reports whether m is a named nested function or
// object-literal callback method (for example the "onMessage" property method
// defined by createobjectwithbuffer) that is defined and referenced only once
// by its enclosing method and decompiles with an uninitialized capture alias.
// Such a method is lexically an arrow/method inside its parent; leaving it
// standalone drops the defining frame and forces the resolver to invent an
// uninitialized capture alias. Inlining it at its single direct use site keeps
// it inside the defining frame so the capture binds to the parent's binding.
func namedNestedCaptureMethod(f *abc.File, m *abc.Method, cache *methodCache, graph *lambdaCodeGraph,
	methodInfo map[*abc.Method]lambdaMethodInfo) bool {
	if f == nil || m == nil || m.Code == nil || cache == nil || graph == nil || !graph.hasCode {
		return false
	}
	if m.ID == 0 || m.IsConstructor() || strings.Contains(m.Name, "=#") || m.Name == "<ctor>" {
		return false
	}
	if !methodHasUninitializedCaptureAlias(f, m, cache) {
		return false
	}
	if graph.defCount[m.ID] != 1 || graph.refCount[m.ID] != 1 {
		return false
	}
	defs := graph.definers[m.ID]
	if len(defs) != 1 || defs[0] == nil || defs[0] == m || methodNameSkipped(defs[0]) {
		return false
	}
	// A parent lambda/arrow is consumed by the anonymous call-site inliner;
	// inlining a named child into it first would freeze free raw register
	// names into the parent body and can also orphan the child's local arrows.
	// Leave those children to their standalone rendering so the parent inline
	// stays unchanged.
	if lambdaLikeMethod(defs[0]) {
		return false
	}
	if graph.refs[defs[0]] == nil || graph.refs[defs[0]][m.ID] != 1 {
		return false
	}
	if graph.refs[m] != nil && graph.refs[m][m.ID] > 0 {
		return false
	}
	if _, ok := methodInfo[defs[0]]; !ok {
		return false
	}
	return true
}

func lambdaNestingDepth(graph *lambdaCodeGraph, m *abc.Method, memo map[*abc.Method]int, visiting map[*abc.Method]bool) int {
	if m == nil {
		return 0
	}
	if d, ok := memo[m]; ok {
		return d
	}
	if visiting[m] {
		return 0
	}
	visiting[m] = true
	depth := 1
	if graph != nil && graph.hasCode {
		if defs := graph.definers[m.ID]; len(defs) == 1 && defs[0] != nil && defs[0] != m {
			parent := defs[0]
			if lambdaLikeMethod(parent) {
				depth = lambdaNestingDepth(graph, parent, memo, visiting) + 1
			}
		}
	}
	delete(visiting, m)
	memo[m] = depth
	return depth
}

// lambdaNeedsCaptureInline reports whether a lambda body carries compiler
// capture cells that are worth resolving at the call site. ArkUI handler
// lambdas without captures already render as readable standalone methods and
// stay untouched so page build reconstruction is not disturbed.
func lambdaNeedsCaptureInline(f *abc.File, m *abc.Method, cache *methodCache) bool {
	if f == nil || m == nil || cache == nil {
		return false
	}
	e := cache.get(f, m)
	if e == nil || e.res == nil {
		return false
	}
	for _, d := range e.res.Decls {
		if strings.HasPrefix(d, "$capture_") || strings.HasPrefix(d, "$lex") {
			return true
		}
	}
	for name := range referencedNames(e.res.Stmts) {
		if strings.HasPrefix(name, "$capture_") || strings.HasPrefix(name, "$lex") {
			return true
		}
	}
	for _, s := range e.res.Stmts {
		if l, ok := s.(*Let); ok && (strings.HasPrefix(l.Name, "$capture_") || strings.HasPrefix(l.Name, "$lex")) {
			return true
		}
	}
	if graph := methodClosureGraph(f, m); graph != nil && len(graph.capturedNames(m.ID)) > 0 {
		return true
	}
	return false
}

// buildLambdaCodeGraph collects method-id operands and definefunc/definemethod
// definers from raw bytecode. It is the definition/reference ground truth for
// deciding single-use and the lexical definition site of a lambda.
func buildLambdaCodeGraph(f *abc.File, methods []*abc.Method) *lambdaCodeGraph {
	g := &lambdaCodeGraph{
		refs:     map[*abc.Method]map[uint32]int{},
		refCount: map[uint32]int{},
		definers: map[uint32][]*abc.Method{},
		defCount: map[uint32]int{},
	}
	for _, m := range methods {
		if m == nil || m.Code == nil || len(m.Code.Bytes) == 0 {
			continue
		}
		g.hasCode = true
		insts := decodedInsts(m)
		for i := range insts {
			in := &insts[i]
			if in.Insn == nil {
				continue
			}
			mn := baseMnemonic(in.Insn.Mnemonic)
			isDef := mn == "definefunc" || mn == "definemethod"
			// Object/array literal entries define lexical callbacks inside the
			// method that builds the literal. They are not direct method-id
			// operands, so resolve them from the literal array and count the
			// containing method as both definer and reference.
			if mn == "createobjectwithbuffer" || mn == "createarraywithbuffer" {
				for _, tm := range literalMethods(f, m, in) {
					if tm == nil {
						continue
					}
					id := tm.ID
					if id == 0 {
						if tm.Code == nil {
							continue
						}
						id = tm.Code.Offset
					}
					if g.refs[m] == nil {
						g.refs[m] = map[uint32]int{}
					}
					g.refs[m][id]++
					g.refCount[id]++
					g.definers[id] = append(g.definers[id], m)
					g.defCount[id]++
				}
			}
			for _, v := range in.Values {
				if v.Kind != isa.ID || v.IDKind != isa.IDKindMethod {
					continue
				}
				off, ok := f.ResolveOffsetByIndex(m.ID, uint32(v.U))
				if !ok {
					continue
				}
				tm := f.MethodAt(off)
				if tm == nil {
					continue
				}
				id := tm.ID
				if id == 0 {
					id = off
				}
				if g.refs[m] == nil {
					g.refs[m] = map[uint32]int{}
				}
				g.refs[m][id]++
				g.refCount[id]++
				if isDef {
					g.definers[id] = append(g.definers[id], m)
					g.defCount[id]++
				}
			}
		}
	}
	return g
}

func collectGroupGlobals(f *abc.File, records []*abc.Class, cache *methodCache) map[string]bool {
	if cache != nil && len(records) == 1 && records[0] != nil {
		if g, ok := cache.groupGlobals[records[0]]; ok {
			return g
		}
	}
	globals := map[string]bool{}
	for name := range builtinGlobalNames {
		globals[name] = true
	}
	for _, c := range records {
		if c == nil {
			continue
		}
		if c.Name != "" && c.Name != "Anonymous" && validIdent(c.Name) && !isReservedWord(c.Name) {
			globals[c.Name] = true
		}
		if md := f.ModuleDataForClass(c); md != nil {
			for _, imp := range md.Imports {
				if imp.LocalName != "" {
					globals[imp.LocalName] = true
				}
			}
			for _, slotName := range md.LocalExportNames() {
				if slotName != "" {
					globals[slotName] = true
				}
			}
		}
		layout := moduleLayoutCached(f, cache, c, false)
		names := moduleClassMethodNames(c, layout)
		for _, t := range layout.tops {
			if t.named && t.method != nil {
				if n, ok := names.lookup(t.method); ok && n != "" {
					globals[n] = true
				}
			}
		}
		for _, m := range c.Methods {
			if m == nil || m.Code == nil {
				continue
			}
			if n, ok := names.lookup(m); ok && n != "" && validIdent(n) && !isReservedWord(n) {
				globals[n] = true
			}
		}
		for i := range layout.groups {
			if g := layout.groups[i]; g.name != "" && validIdent(g.name) {
				globals[g.name] = true
			}
		}
	}
	for _, v := range collectModuleVars(f, records) {
		if v != nil && v.name != "" {
			globals[v.name] = true
		}
	}
	if cache != nil && len(records) == 1 && records[0] != nil {
		if cache.groupGlobals == nil {
			cache.groupGlobals = map[*abc.Class]map[string]bool{}
		}
		cache.groupGlobals[records[0]] = globals
	}
	return globals
}

var builtinGlobalNames = map[string]bool{
	"Array": true, "ArrayBuffer": true, "BigInt": true, "Boolean": true,
	"DataView": true, "Date": true, "Error": true, "EvalError": true,
	"Float32Array": true, "Float64Array": true, "Function": true,
	"Infinity": true, "Int16Array": true, "Int32Array": true, "Int8Array": true,
	"JSON": true, "Map": true, "Math": true, "NaN": true, "Number": true,
	"Object": true, "Promise": true, "Proxy": true, "RangeError": true,
	"ReferenceError": true, "Reflect": true, "RegExp": true, "Set": true,
	"String": true, "Symbol": true, "SyntaxError": true, "TypeError": true,
	"URIError": true, "Uint16Array": true, "Uint32Array": true, "Uint8Array": true,
	"Uint8ClampedArray": true, "WeakMap": true, "WeakSet": true,
	"clearInterval": true, "clearTimeout": true, "console": true,
	"decodeURI": true, "decodeURIComponent": true, "encodeURI": true,
	"encodeURIComponent": true, "eval": true, "exports": true,
	"getContext": true, "globalThis": true, "isFinite": true, "isNaN": true, "module": true,
	"parseFloat": true, "parseInt": true, "queueMicrotask": true,
	"require": true, "setInterval": true, "setTimeout": true,
	"structuredClone": true, "undefined": true,
}

func identTokenName(s string) bool {
	if s == "" {
		return false
	}
	for i := 0; i < len(s); i++ {
		if !identByte(s[i]) {
			return false
		}
	}
	return true
}

// inlineCallerQuick performs the cheap graph-only checks needed to group
// sibling candidates by caller without scanning the caller AST.
func inlineCallerQuick(cand lambdaCandidate, methodInfo map[*abc.Method]lambdaMethodInfo,
	cache *methodCache, graph *lambdaCodeGraph) *abc.Method {
	lm := cand.m
	if lm == nil || cache == nil || cache.inlined[lm] || graph == nil || !graph.hasCode {
		return nil
	}
	if lm.ID == 0 || graph.defCount[lm.ID] != 1 || graph.refCount[lm.ID] != 1 {
		return nil
	}
	defs := graph.definers[lm.ID]
	if len(defs) != 1 || defs[0] == nil {
		return nil
	}
	caller := defs[0]
	if graph.refs[caller] == nil || graph.refs[caller][lm.ID] != 1 {
		return nil
	}
	if graph.refs[lm] != nil && graph.refs[lm][lm.ID] > 0 {
		return nil
	}
	if caller == lm {
		return nil
	}
	if info, ok := methodInfo[caller]; ok {
		if info.name == "initialRender" || info.name == "build" {
			return nil
		}
	}
	return caller
}

func bodyRewriteEqual(a, b bodyRewrite) bool {
	if a.skipArg != b.skipArg || a.realParams != b.realParams || !maps.Equal(a.renames, b.renames) || !maps.Equal(a.aliases, b.aliases) || len(a.params) != len(b.params) {
		return false
	}
	for i := range a.params {
		if a.params[i] != b.params[i] {
			return false
		}
	}
	return true
}

func tryInlineLambda(f *abc.File, cand lambdaCandidate, records []*abc.Class,
	methodInfo map[*abc.Method]lambdaMethodInfo,
	allMethods []*abc.Method, cache *methodCache, globals map[string]bool,
	graph *lambdaCodeGraph, nameCount map[string]int, arkuiRec map[*abc.Class]bool,
	arkuiBuilder map[*abc.Method]bool, refsCache map[*abc.Method]map[string]bool, batch *inlineBatch) {
	lm := cand.m
	if cache.inlined[lm] {
		return
	}
	le := cache.get(f, lm)
	if le == nil || le.err != nil || le.res == nil {
		return
	}
	// Determine the caller/definer and enforce single use.
	var caller *abc.Method
	if graph.hasCode {
		if lm.ID == 0 {
			return
		}
		if graph.defCount[lm.ID] != 1 || graph.refCount[lm.ID] != 1 {
			return
		}
		defs := graph.definers[lm.ID]
		if len(defs) != 1 || defs[0] == nil {
			return
		}
		caller = defs[0]
		if graph.refs[caller] == nil || graph.refs[caller][lm.ID] != 1 {
			return
		}
		if graph.refs[lm] != nil && graph.refs[lm][lm.ID] > 0 {
			return // recursive
		}
	} else {
		// Synthetic test fixtures have no bytecode bytes. Fall back to a
		// unique AST reference across the source group.
		var refMethod *abc.Method
		refs := 0
		for _, m := range allMethods {
			e := cache.get(f, m)
			if e == nil || e.err != nil || e.res == nil {
				continue
			}
			n := countNamedVarRefs(e.res.Stmts, cand.name)
			if rawMentionsTarget(e.res.Stmts, cand.name) {
				return
			}
			if n > 0 {
				if refMethod != nil && refMethod != m {
					return
				}
				refs += n
				refMethod = m
			}
		}
		if refs == 0 || refMethod == nil {
			return
		}
		caller = refMethod
	}
	if caller == nil || caller == lm {
		return
	}
	if info, ok := methodInfo[caller]; ok {
		// The initialRender method of a successfully reconstructed ArkUI page
		// is consumed by the page parser; keep it intact. Failed page plans
		// are never parsed again, so their initialRender builders can inline.
		if arkuiRec[info.rec] && (info.name == "build" || info.name == "initialRender" && arkuiBuilder[caller]) {
			return
		}
	}
	ce := cache.get(f, caller)
	if ce == nil || ce.err != nil || ce.res == nil {
		return
	}
	w := cachedBodyRewrite(caller, ce)
	// Verify the caller's rendering context.
	callerHasThis := callerUsesThis(caller, ce, w)
	rootEnv, rootOK := callerRootBindings(f, caller, ce, w)
	if !rootOK {
		return
	}
	var state *lambdaScanState
	scanSingle := true
	if batch != nil && batch.active {
		if !bodyRewriteEqual(w, batch.w) || !maps.Equal(rootEnv, batch.env) {
			batch.active = false
			batch.states = nil
		} else if st := batch.states[cand.name]; st != nil {
			state = st
			delete(batch.states, cand.name)
			scanSingle = false
		}
	}
	if scanSingle {
		state = &lambdaScanState{target: cand.name, w: w}
		scanCallerStmts(caller, ce.res.Stmts, rootEnv, state)
	}
	occs := state.occ
	if !lambdaOccurrencesUsable(occs) {
		return
	}
	// In bytecode mode, ensure no other method mentions a unique synthetic
	// name without a matching reference (which would leave a dangling name).
	if graph.hasCode && nameCount[cand.name] == 1 {
		for _, m := range allMethods {
			if m == caller || m == lm {
				continue
			}
			refs, ok := refsCache[m]
			if !ok {
				e := cache.get(f, m)
				if e != nil && e.err == nil && e.res != nil {
					refs = referencedNames(e.res.Stmts)
				}
				refsCache[m] = refs
			}
			if refs != nil && refs[cand.name] {
				return
			}
		}
	}
	arrows := make([]Expr, 0, len(occs))
	promiseCtx := false
	for _, o := range occs {
		if o.promiseArg {
			promiseCtx = true
		}
	}
	for _, o := range occs {
		arrow, ok := buildInlinedArrow(f, caller, ce, w, callerHasThis, o.env, lm, le, globals, promiseCtx)
		if !ok {
			return
		}
		arrows = append(arrows, arrow)
	}
	var dropAssigns map[*Assign]bool
	if state != nil {
		dropAssigns = state.dropAssigns
	}
	newStmts, replaced := replaceLambdaArg(ce.res.Stmts, cand.name, arrows, dropAssigns)
	if !replaced {
		return
	}
	declsChanged := false
	for _, alias := range arrowFreeCaptureAliases(arrows) {
		if ensureCaptureAliasDeclared(ce, alias) {
			declsChanged = true
		}
	}
	if declsChanged {
		ce.rewrite = nil
		ce.types = nil
		ce.invalidateDerived()
	}
	if batch != nil && batch.active && len(batch.states) > 0 {
		for _, arrow := range arrows {
			for n := range referencedNames([]Stmt{&ExprStmt{Value: arrow}}) {
				if _, ok := batch.states[n]; ok {
					delete(batch.states, n)
				}
			}
		}
	}
	for _, arrow := range arrows {
		ce.applyInlineUpdates(cand.name, arrow)
	}
	ce.res.Stmts = newStmts
	// The caller's cached rewrite/types were derived from the old tree.
	ce.rewrite = nil
	ce.types = nil
	ce.invalidateDerived()
	delete(refsCache, caller)
	if cache.inlined == nil {
		cache.inlined = map[*abc.Method]bool{}
	}
	if cache.inlineParent == nil {
		cache.inlineParent = map[*abc.Method]*abc.Method{}
	}
	cache.inlined[lm] = true
	cache.inlineParent[lm] = caller
}

// simpleDeadStagingAssign reports whether the simple store `v = <lambda>` at
// list[idx] is dead within its block: no following statement reads v before v
// is overwritten or control leaves the block through return/throw. Complex
// control flow fails closed.
func simpleDeadStagingAssign(list []Stmt, idx int, v string) bool {
	for i := idx + 1; i < len(list); i++ {
		s := list[i]
		switch x := s.(type) {
		case *Assign:
			if tv, ok := x.Target.(*Var); ok && tv.Name == v {
				if exprReadsVar(x.Value, v) {
					return false
				}
				return true
			}
			if lexStmtReadsName(s, v) {
				return false
			}
		case *Let:
			if x.Name == v {
				if x.Value != nil && exprReadsVar(x.Value, v) {
					return false
				}
				return true
			}
			if x.Value != nil && exprReadsVar(x.Value, v) {
				return false
			}
		case *ExprStmt:
			if exprReadsVar(x.Value, v) {
				return false
			}
		case *Return:
			return x.Value == nil || !exprReadsVar(x.Value, v)
		case *Throw:
			return x.Value == nil || !exprReadsVar(x.Value, v)
		default:
			if lexStmtReadsName(s, v) {
				return false
			}
			// Nested control flow can skip the remaining statements or
			// continue after a partial read; stay conservative.
			return false
		}
	}
	return false
}

func exprReadsVar(e Expr, name string) bool {
	if e == nil || name == "" {
		return false
	}
	return referencedNames([]Stmt{&ExprStmt{Value: e}})[name]
}

func countNamedVarRefs(stmts []Stmt, name string) int {
	n := 0
	walkBody(stmts, func(e Expr) {
		if v, ok := e.(*Var); ok && v.Name == name {
			n++
		}
	}, nil)
	return n
}

func rawMentionsTarget(stmts []Stmt, name string) bool {
	found := false
	walkBody(stmts, func(e Expr) {
		switch x := e.(type) {
		case *Raw:
			if mentionsIdent(x.Text, name) {
				found = true
			}
		case *ProtocolExpr:
			if mentionsIdent(exprString(x), name) {
				found = true
			}
		}
	}, func(text string) {
		if mentionsIdent(text, name) {
			found = true
		}
	})
	return found
}

func callerUsesThis(m *abc.Method, e *methodEntry, w bodyRewrite) bool {
	if m == nil || e == nil || e.res == nil || isTopLevelModuleMethod(m) {
		return false
	}
	if methodHasInstanceReceiver(m) {
		return true
	}
	// A non-top-level lambda closes over its defining class instance's this
	// even when its own body never mentions it (for example an ArkUI builder
	// lambda that only receives handler references).
	if lambdaLikeMethod(m) && !strings.Contains(m.Name, "<@") {
		return true
	}
	for _, to := range w.renames {
		if to == "this" {
			if m.IsConstructor() {
				return stmtsUseThis(e.res.Stmts)
			}
			return true
		}
	}
	if len(w.aliases) > 0 {
		if m.IsConstructor() {
			return stmtsUseThis(e.res.Stmts)
		}
		return true
	}
	return stmtsUseThis(e.res.Stmts)
}

// callerRootBindings builds the caller's root lexical bindings translated to
// the raw names present in the cached AST: rendered name -> raw name.
func callerRootBindings(f *abc.File, m *abc.Method, e *methodEntry, w bodyRewrite) (map[string]string, bool) {
	env := map[string]string{}
	if argNames := methodArgNames(m); len(argNames) > 0 {
		hidden := hiddenArgCount(m, len(argNames))
		for i := range argNames {
			if i < hidden {
				continue
			}
			orig := argVarName(i)
			rendered := orig
			if r, ok := w.renames[orig]; ok {
				rendered = r
			}
			if rendered == "this" || i == w.skipArg {
				continue
			}
			env[rendered] = orig
		}
	}
	for _, d := range e.res.Decls {
		if d == "" || isMethodArgName(m, d) || w.aliases[d] {
			continue
		}
		if rendered := renameBinding(d, w.renames); rendered != "" && rendered != "this" {
			env[rendered] = d
		}
	}
	for raw, rendered := range w.renames {
		if rendered == "this" || rendered == "" {
			continue
		}
		if _, exists := env[rendered]; !exists {
			env[rendered] = raw
		}
	}
	return env, true
}

// callerRawArgBinding reports whether name is one of the caller's user
// argument registers. A nested lambda may capture the raw aN register; leaving
// it untouched is safe because the caller's own render/inline rewrite renames
// or binds that argument in the same namespace.
func callerRawArgBinding(caller *abc.Method, name string) bool {
	if caller == nil || caller.Code == nil || !isArgVarName(name) {
		return false
	}
	n := int(caller.Code.NumArgs)
	i, ok := argIndex(name, n)
	return ok && i >= hiddenArgCount(caller, n)
}

// isMethodArgName reports whether name is one of m's actual argument
// registers. A local variable can legitimately render as a7178 even though
// isArgVarName matches it syntactically; only indexes below NumArgs are
// arguments.
func isMethodArgName(m *abc.Method, name string) bool {
	if m == nil || m.Code == nil || name == "" {
		return false
	}
	_, ok := argIndex(name, int(m.Code.NumArgs))
	return ok
}

func methodArgNames(m *abc.Method) []string {
	if m == nil || m.Code == nil || m.Code.NumArgs == 0 {
		return nil
	}
	out := make([]string, int(m.Code.NumArgs))
	for i := range out {
		out[i] = argVarName(i)
	}
	return out
}

func cloneEnv(in map[string]string) map[string]string {
	out := make(map[string]string, len(in))
	maps.Copy(out, in)
	return out
}

// scanCallerStmts records every reference to target in the caller AST with its
// lexical environment. Only a bare Var in direct Call/New argument position can
// be inlined; raw/opaque mentions and other positions fail closed.
func scanCallerStmts(m *abc.Method, stmts []Stmt, rootEnv map[string]string, st *lambdaScanState) {
	scanCallerStmtsTargets(stmts, rootEnv, st.w, map[string]*lambdaScanState{st.target: st})
}

// scanCallerStmtsTargets scans once for multiple target names. A single-target
// call keeps the original mentionsIdent boundary semantics; multi-target scans
// tokenize raw text once and are only used for pure identifier target names.
func scanCallerStmtsTargets(stmts []Stmt, rootEnv map[string]string, w bodyRewrite, states map[string]*lambdaScanState) {
	if len(states) == 0 {
		return
	}
	var single *lambdaScanState
	if len(states) == 1 {
		for _, st := range states {
			single = st
		}
	}
	unsafeMention := func(text string) {
		if single != nil {
			if mentionsIdent(text, single.target) {
				single.occ = append(single.occ, lambdaScanOcc{unsafe: true})
			}
			return
		}
		var seen map[string]bool
		for _, tok := range identTokens(text) {
			if states[tok] == nil || seen[tok] {
				continue
			}
			if seen == nil {
				seen = map[string]bool{}
			}
			seen[tok] = true
			states[tok].occ = append(states[tok].occ, lambdaScanOcc{unsafe: true})
		}
	}
	var scanExpr func(e Expr, direct bool, env map[string]string)
	var scanExprPromise func(e Expr, direct, promise bool, env map[string]string)
	var scanStmts func(list []Stmt, env map[string]string)
	use := func(name string, direct, promise bool, env map[string]string) {
		if st := states[name]; st != nil {
			st.occ = append(st.occ, lambdaScanOcc{directArg: direct, promiseArg: promise, env: cloneEnv(env)})
		}
	}
	scanExpr = func(e Expr, direct bool, env map[string]string) {
		scanExprPromise(e, direct, false, env)
	}
	scanExprPromise = func(e Expr, direct, promise bool, env map[string]string) {
		if e == nil {
			return
		}
		switch x := e.(type) {
		case *Var:
			use(x.Name, direct, promise, env)
		case *Raw:
			unsafeMention(x.Text)
		case *ProtocolExpr:
			unsafeMention(exprString(x))
			scanExpr(x.Target, false, env)
		case *Prop:
			scanExpr(x.Obj, false, env)
		case *Index:
			scanExpr(x.Obj, false, env)
			scanExpr(x.Idx, false, env)
		case *Call:
			scanExpr(x.Callee, false, env)
			for _, a := range x.Args {
				scanExpr(a, true, env)
			}
		case *New:
			scanExpr(x.Callee, false, env)
			promise := false
			if v, ok := x.Callee.(*Var); ok && v.Name == "Promise" {
				promise = true
			}
			for i, a := range x.Args {
				if promise && i == 0 {
					scanExprPromise(a, true, true, env)
				} else {
					scanExpr(a, true, env)
				}
			}
		case *Bin:
			scanExpr(x.L, false, env)
			scanExpr(x.R, false, env)
		case *Un:
			scanExpr(x.X, false, env)
		case *Ternary:
			scanExpr(x.Cond, false, env)
			scanExpr(x.Then, false, env)
			scanExpr(x.Else, false, env)
		case *ObjectLit:
			for _, f := range x.Fields {
				scanExpr(f.Value, true, env)
			}
		case *ArrayLit:
			for _, el := range x.Elems {
				scanExpr(el, true, env)
			}
		case *Await:
			scanExpr(x.X, false, env)
		case *Cast:
			scanExpr(x.X, false, env)
		case *Arrow:
			inner := cloneEnv(env)
			for _, p := range x.Params {
				if p != "" {
					inner[p] = p
				}
			}
			if x.Result != nil {
				scanExpr(x.Result, false, inner)
			}
			scanStmts(x.Body, cloneEnv(inner))
		}
	}
	scanStmts = func(list []Stmt, env map[string]string) {
		for i, s := range list {
			switch x := s.(type) {
			case *Let:
				scanExpr(x.Value, true, env)
				if x.Decl && x.Name != "" {
					if !w.aliases[x.Name] {
						rendered := renameBinding(x.Name, w.renames)
						if rendered != "" && rendered != "this" {
							env[rendered] = x.Name
						}
					}
				} else if !x.Decl {
					use(x.Name, false, false, env)
				}
			case *Assign:
				targetName := ""
				switch t := x.Target.(type) {
				case *Var:
					targetName = t.Name
					use(t.Name, false, false, env)
				default:
					scanExpr(x.Target, false, env)
				}
				if v, ok := x.Value.(*Var); ok {
					if st := states[v.Name]; st != nil && targetName != "" && simpleDeadStagingAssign(list, i, targetName) {
						if st.dropAssigns == nil {
							st.dropAssigns = map[*Assign]bool{}
						}
						st.dropAssigns[x] = true
						break
					}
				}
				scanExpr(x.Value, true, env)
			case *ExprStmt:
				scanExpr(x.Value, false, env)
			case *Return:
				scanExpr(x.Value, true, env)
			case *Throw:
				scanExpr(x.Value, true, env)
			case *If:
				scanExpr(x.Cond, false, env)
				scanStmts(x.Then, cloneEnv(env))
				scanStmts(x.Else, cloneEnv(env))
			case *While:
				scanExpr(x.Cond, false, env)
				scanStmts(x.Body, cloneEnv(env))
			case *DoWhile:
				scanStmts(x.Body, cloneEnv(env))
				scanExpr(x.Cond, false, env)
			case *For:
				inner := cloneEnv(env)
				scanStmts(x.Init, inner)
				scanExpr(x.Cond, false, inner)
				scanStmts(x.Post, inner)
				scanStmts(x.Body, cloneEnv(inner))
			case *ForOf:
				scanExpr(x.Iterable, false, env)
				inner := cloneEnv(env)
				if x.Decl != "" {
					inner[x.Decl] = x.Decl
				}
				scanStmts(x.Body, inner)
			case *Switch:
				scanExpr(x.Discriminant, false, env)
				for _, c := range x.Cases {
					scanExpr(c.Value, false, env)
					scanStmts(c.Body, cloneEnv(env))
				}
			case *Try:
				scanStmts(x.Body, cloneEnv(env))
				for _, c := range x.Catches {
					inner := cloneEnv(env)
					if c.Param != "" {
						inner[c.Param] = c.Param
					}
					scanStmts(c.Body, inner)
				}
				scanStmts(x.Finally, cloneEnv(env))
			case *RawStmt:
				unsafeMention(x.Text)
			}
		}
	}
	scanStmts(stmts, rootEnv)
}

// lambdaOccurrencesUsable reports whether every recorded reference to a lambda
// can be replaced by an inline arrow. A single direct value use is accepted.
// Multiple uses are accepted only for Promise executor arguments, where the
// function object identity is not observable and compiler spills may duplicate
// the reference; other multi-use lambdas stay standalone to preserve identity.
func lambdaOccurrencesUsable(occ []lambdaScanOcc) bool {
	if len(occ) == 0 {
		return false
	}
	if len(occ) == 1 {
		return !occ[0].unsafe && occ[0].directArg
	}
	hasPromise := false
	for _, o := range occ {
		if o.unsafe || !o.directArg {
			return false
		}
		if o.promiseArg {
			hasPromise = true
		}
	}
	return hasPromise
}

// replaceLambdaArg replaces every direct value reference Var named target with
// the next arrow from arrows. It returns a copy-on-write statement list.
func replaceLambdaArg(stmts []Stmt, target string, arrows []Expr, dropAssigns map[*Assign]bool) ([]Stmt, bool) {
	var replExprCtx func(e Expr, direct bool) (Expr, bool)
	var replStmtsCtx func([]Stmt) ([]Stmt, bool)
	nextArrow := 0
	replExprCtx = func(e Expr, direct bool) (Expr, bool) {
		if e == nil {
			return e, false
		}
		if v, ok := e.(*Var); ok {
			if v.Name == target {
				if direct && nextArrow < len(arrows) {
					arrow := arrows[nextArrow]
					nextArrow++
					return arrow, true
				}
				return e, false
			}
			return e, false
		}
		switch x := e.(type) {
		case *Prop:
			o, changed := replExprCtx(x.Obj, false)
			if !changed {
				return e, false
			}
			return &Prop{Obj: o, Name: x.Name}, true
		case *Index:
			o, c1 := replExprCtx(x.Obj, false)
			i, c2 := replExprCtx(x.Idx, false)
			if !c1 && !c2 {
				return e, false
			}
			return &Index{Obj: o, Idx: i}, true
		case *Call:
			callee, c := replExprCtx(x.Callee, false)
			args := make([]Expr, len(x.Args))
			changed := c
			for i, a := range x.Args {
				na, nc := replExprCtx(a, true)
				args[i] = na
				changed = changed || nc
			}
			if !changed {
				return e, false
			}
			return &Call{Callee: callee, Args: args}, true
		case *New:
			callee, c := replExprCtx(x.Callee, false)
			args := make([]Expr, len(x.Args))
			changed := c
			for i, a := range x.Args {
				na, nc := replExprCtx(a, true)
				args[i] = na
				changed = changed || nc
			}
			if !changed {
				return e, false
			}
			return &New{Callee: callee, Args: args}, true
		case *Bin:
			l, c1 := replExprCtx(x.L, false)
			r, c2 := replExprCtx(x.R, false)
			if !c1 && !c2 {
				return e, false
			}
			return &Bin{Op: x.Op, L: l, R: r}, true
		case *Un:
			inner, c := replExprCtx(x.X, false)
			if !c {
				return e, false
			}
			return &Un{Op: x.Op, X: inner}, true
		case *Ternary:
			cond, c1 := replExprCtx(x.Cond, false)
			then, c2 := replExprCtx(x.Then, false)
			els, c3 := replExprCtx(x.Else, false)
			if !c1 && !c2 && !c3 {
				return e, false
			}
			return &Ternary{Cond: cond, Then: then, Else: els}, true
		case *ObjectLit:
			fields := make([]ObjectField, len(x.Fields))
			changed := false
			for i, f := range x.Fields {
				nv, c := replExprCtx(f.Value, true)
				fields[i] = ObjectField{Key: f.Key, Value: nv}
				changed = changed || c
			}
			if !changed {
				return e, false
			}
			return &ObjectLit{Fields: fields}, true
		case *ArrayLit:
			elems := make([]Expr, len(x.Elems))
			changed := false
			for i, el := range x.Elems {
				ne, c := replExprCtx(el, true)
				elems[i] = ne
				changed = changed || c
			}
			if !changed {
				return e, false
			}
			return &ArrayLit{Elems: elems, Spread: x.Spread}, true
		case *Await:
			inner, c := replExprCtx(x.X, false)
			if !c {
				return e, false
			}
			return &Await{X: inner}, true
		case *Cast:
			inner, c := replExprCtx(x.X, false)
			if !c {
				return e, false
			}
			return &Cast{X: inner, Type: x.Type}, true
		case *Arrow:
			if x.Result != nil {
				nr, c := replExprCtx(x.Result, false)
				if !c {
					return e, false
				}
				cp := *x
				cp.Result = nr
				return &cp, true
			}
			nb, c := replStmtsCtx(x.Body)
			if !c {
				return e, false
			}
			cp := *x
			cp.Body = nb
			return &cp, true
		}
		return e, false
	}
	replStmtsCtx = func(list []Stmt) ([]Stmt, bool) {
		out := make([]Stmt, 0, len(list))
		changed := false
		for _, s := range list {
			if a, ok := s.(*Assign); ok && dropAssigns != nil && dropAssigns[a] {
				changed = true
				continue
			}
			var ns Stmt
			sc := false
			switch x := s.(type) {
			case *Let:
				nv, c := replExprCtx(x.Value, true)
				if c {
					sc = true
					cp := *x
					cp.Value = nv
					ns = &cp
				}
			case *Assign:
				nt, c1 := replExprCtx(x.Target, false)
				nv, c2 := replExprCtx(x.Value, true)
				if c1 || c2 {
					sc = true
					ns = &Assign{Target: nt, Value: nv}
				}
			case *ExprStmt:
				nv, c := replExprCtx(x.Value, false)
				if c {
					sc = true
					ns = &ExprStmt{Value: nv}
				}
			case *Return:
				nv, c := replExprCtx(x.Value, true)
				if c {
					sc = true
					ns = &Return{Value: nv}
				}
			case *Throw:
				nv, c := replExprCtx(x.Value, true)
				if c {
					sc = true
					ns = &Throw{Value: nv}
				}
			case *If:
				nc, c1 := replExprCtx(x.Cond, false)
				nt, c2 := replStmtsCtx(x.Then)
				ne, c3 := replStmtsCtx(x.Else)
				if c1 || c2 || c3 {
					sc = true
					ns = &If{Cond: nc, Then: nt, Else: ne}
				}
			case *While:
				nc, c1 := replExprCtx(x.Cond, false)
				nb, c2 := replStmtsCtx(x.Body)
				if c1 || c2 {
					sc = true
					ns = &While{Cond: nc, Body: nb}
				}
			case *DoWhile:
				nc, c1 := replExprCtx(x.Cond, false)
				nb, c2 := replStmtsCtx(x.Body)
				if c1 || c2 {
					sc = true
					ns = &DoWhile{Cond: nc, Body: nb}
				}
			case *For:
				ni, c1 := replStmtsCtx(x.Init)
				nc, c2 := replExprCtx(x.Cond, false)
				np, c3 := replStmtsCtx(x.Post)
				nb, c4 := replStmtsCtx(x.Body)
				if c1 || c2 || c3 || c4 {
					sc = true
					ns = &For{Init: ni, Cond: nc, Post: np, Body: nb}
				}
			case *ForOf:
				ni, c1 := replExprCtx(x.Iterable, false)
				nb, c2 := replStmtsCtx(x.Body)
				if c1 || c2 {
					sc = true
					ns = &ForOf{Decl: x.Decl, Key: x.Key, Iterable: ni, Body: nb}
				}
			case *Switch:
				nd, c1 := replExprCtx(x.Discriminant, false)
				cases := make([]SwitchCase, len(x.Cases))
				cc := false
				for i, scase := range x.Cases {
					nv, c2 := replExprCtx(scase.Value, false)
					nb, c3 := replStmtsCtx(scase.Body)
					cases[i] = SwitchCase{Value: nv, Body: nb}
					cc = cc || c2 || c3
				}
				if c1 || cc {
					sc = true
					ns = &Switch{Discriminant: nd, Cases: cases}
				}
			case *Try:
				nb, c1 := replStmtsCtx(x.Body)
				catches := make([]Catch, len(x.Catches))
				cc := false
				for i, c := range x.Catches {
					ncb, c2 := replStmtsCtx(c.Body)
					catches[i] = Catch{Type: c.Type, Param: c.Param, Body: ncb}
					cc = cc || c2
				}
				nf, c3 := replStmtsCtx(x.Finally)
				if c1 || cc || c3 {
					sc = true
					ns = &Try{Body: nb, Catches: catches, Finally: nf}
				}
			case *Comment, *Label, *Goto, *Break, *Continue, *RawStmt:
			}
			if sc {
				out = append(out, ns)
				changed = true
			} else {
				out = append(out, s)
			}
		}
		if !changed {
			return list, false
		}
		return out, true
	}
	res, changed := replStmtsCtx(stmts)
	if changed && nextArrow != len(arrows) {
		return stmts, false
	}
	return res, changed
}

func lambdaHasUnsupported(stmts []Stmt) bool {
	bad := false
	forEachStmt(stmts, func(s Stmt) {
		switch s.(type) {
		case *RawStmt:
			bad = true
		}
	})
	if bad {
		return true
	}
	walkBody(stmts, func(e Expr) {
		switch x := e.(type) {
		case *Raw:
			if _, ok := rawExprIdentifiers(x.Text); !ok {
				bad = true
			}
		}
	}, nil)
	return bad
}

// rawExprFreeIdentifiers scans an opaque raw expression for identifier
// references that must participate in lambda capture analysis. It skips
// strings, comments, property names and object keys. Opaque forms that cannot
// be renamed or analyzed safely (statement separators, arrows, interpolated
// templates, unterminated literals) fail closed.
func rawExprIdentifiers(text string) ([]string, bool) {
	if text == "" {
		return nil, true
	}
	var out []string
	prevNonSpace := func(i int) byte {
		for j := i - 1; j >= 0; j-- {
			if text[j] != ' ' && text[j] != '\t' && text[j] != '\r' && text[j] != '\n' {
				return text[j]
			}
		}
		return 0
	}
	nextNonSpace := func(i int) byte {
		for j := i; j < len(text); j++ {
			if text[j] != ' ' && text[j] != '\t' && text[j] != '\r' && text[j] != '\n' {
				return text[j]
			}
		}
		return 0
	}
	for i := 0; i < len(text); {
		c := text[i]
		switch {
		case c == ' ' || c == '\t' || c == '\r' || c == '\n':
			i++
		case c == '/' && i+1 < len(text) && text[i+1] == '/':
			i += 2
			for i < len(text) && text[i] != '\n' {
				i++
			}
		case c == '/' && i+1 < len(text) && text[i+1] == '*':
			j := i + 2
			for j+1 < len(text) && !(text[j] == '*' && text[j+1] == '/') {
				j++
			}
			if j+1 >= len(text) {
				return nil, false
			}
			i = j + 2
		case c == '\'' || c == '"':
			j, ok := skipRawQuoted(text, i, c)
			if !ok {
				return nil, false
			}
			i = j
		case c == '`':
			j, ok := skipRawTemplate(text, i)
			if !ok {
				return nil, false
			}
			if strings.Contains(text[i:j], "${") {
				return nil, false
			}
			i = j
		case c == ';':
			return nil, false
		case c == '=' && i+1 < len(text) && text[i+1] == '>':
			return nil, false
		case rawIdentStart(c):
			j := i + 1
			for j < len(text) && rawIdentByte(text[j]) {
				j++
			}
			tok := text[i:j]
			prev := prevNonSpace(i)
			next := nextNonSpace(j)
			if prev == '.' || (next == ':' && (prev == '{' || prev == ',')) || rawExprKeyword(tok) {
				i = j
				continue
			}
			out = append(out, tok)
			i = j
		default:
			i++
		}
	}
	return out, true
}

func rawExprKeyword(tok string) bool {
	switch tok {
	case "true", "false", "null", "undefined", "NaN", "Infinity",
		"typeof", "instanceof", "in", "new", "delete", "void",
		"await", "yield", "function", "class", "return", "if", "else",
		"for", "while", "do", "switch", "case", "default", "break",
		"continue", "var", "let", "const", "async", "of", "as":
		return true
	}
	return false
}

// resolveLocalCaptureAliases rewrites capture-cell placeholders that name a
// variable already declared inside the lambda itself (for example a catch
// block writing back into a lambda-local through `$capture_w_l0s4`) to that
// local. The placeholder declaration is dropped and the inner-scope writes
// become ordinary assignments to the lambda local.
func resolveLocalCaptureAliases(stmts []Stmt, decls []string) []Stmt {
	if len(stmts) == 0 {
		return stmts
	}
	local := map[string]bool{}
	addLocal := func(name string) {
		if name == "" || strings.HasPrefix(name, "$") || strings.HasPrefix(name, "__") {
			return
		}
		if isArgVarName(name) {
			return
		}
		if _, ok := argIndex(name, 64); ok {
			return
		}
		local[name] = true
	}
	for _, d := range decls {
		addLocal(d)
	}
	forEachStmt(stmts, func(s Stmt) {
		switch x := s.(type) {
		case *Let:
			if x != nil && x.Decl {
				addLocal(x.Name)
			}
		case *ForOf:
			if x != nil {
				addLocal(x.Decl)
			}
		}
	})
	if len(local) == 0 {
		return stmts
	}
	sub := map[string]string{}
	consider := func(name string) {
		if !strings.HasPrefix(name, "$capture_") || sub[name] != "" {
			return
		}
		src, ok := decodeCaptureAliasRaw(name)
		if !ok || !local[src] {
			return
		}
		sub[name] = src
	}
	for _, d := range decls {
		consider(d)
	}
	badDecl := false
	forEachStmt(stmts, func(s Stmt) {
		l, ok := s.(*Let)
		if ok && l != nil && l.Decl && strings.HasPrefix(l.Name, "$capture_") {
			if l.Value != nil {
				badDecl = true
				return
			}
			consider(l.Name)
		}
	})
	if badDecl || len(sub) == 0 {
		return stmts
	}
	stmts = dropCaptureAliasLetDecls(stmts, sub)
	return renameStmts(stmts, sub)
}

func dropCaptureAliasLetDecls(stmts []Stmt, aliases map[string]string) []Stmt {
	if len(aliases) == 0 || len(stmts) == 0 {
		return stmts
	}
	out := make([]Stmt, 0, len(stmts))
	for _, s := range stmts {
		switch x := s.(type) {
		case *Let:
			if x != nil && x.Decl && aliases[x.Name] != "" && x.Value == nil {
				continue
			}
		case *If:
			cp := *x
			cp.Then = dropCaptureAliasLetDecls(x.Then, aliases)
			cp.Else = dropCaptureAliasLetDecls(x.Else, aliases)
			s = &cp
		case *While:
			cp := *x
			cp.Body = dropCaptureAliasLetDecls(x.Body, aliases)
			s = &cp
		case *DoWhile:
			cp := *x
			cp.Body = dropCaptureAliasLetDecls(x.Body, aliases)
			s = &cp
		case *For:
			cp := *x
			cp.Init = dropCaptureAliasLetDecls(x.Init, aliases)
			cp.Post = dropCaptureAliasLetDecls(x.Post, aliases)
			cp.Body = dropCaptureAliasLetDecls(x.Body, aliases)
			s = &cp
		case *ForOf:
			cp := *x
			cp.Body = dropCaptureAliasLetDecls(x.Body, aliases)
			s = &cp
		case *Switch:
			cp := *x
			cp.Cases = append([]SwitchCase(nil), x.Cases...)
			for i := range cp.Cases {
				cp.Cases[i].Body = dropCaptureAliasLetDecls(cp.Cases[i].Body, aliases)
			}
			s = &cp
		case *Try:
			cp := *x
			cp.Body = dropCaptureAliasLetDecls(x.Body, aliases)
			cp.Catches = append([]Catch(nil), x.Catches...)
			for i := range cp.Catches {
				cp.Catches[i].Body = dropCaptureAliasLetDecls(cp.Catches[i].Body, aliases)
			}
			cp.Finally = dropCaptureAliasLetDecls(x.Finally, aliases)
			s = &cp
		}
		out = append(out, s)
	}
	return out
}

func collectCaptureAliases(stmts []Stmt, decls []string) map[string]bool {
	out := map[string]bool{}
	walkBody(stmts, func(e Expr) {
		if v, ok := e.(*Var); ok && strings.HasPrefix(v.Name, "$capture_") {
			out[v.Name] = true
		}
	}, nil)
	forEachStmt(stmts, func(s Stmt) {
		if l, ok := s.(*Let); ok && strings.HasPrefix(l.Name, "$capture_") {
			out[l.Name] = true
		}
	})
	for _, d := range decls {
		if strings.HasPrefix(d, "$capture_") {
			out[d] = true
		}
	}
	return out
}

func captureAliasesSafe(stmts []Stmt, aliases map[string]bool) bool {
	if len(aliases) == 0 {
		return true
	}
	safe := true
	forEachStmt(stmts, func(s Stmt) {
		switch x := s.(type) {
		case *Let:
			if aliases[x.Name] && x.Value != nil {
				safe = false
			}
		case *Assign:
			if v, ok := x.Target.(*Var); ok && aliases[v.Name] {
				safe = false
			}
		case *ForOf:
			if aliases[x.Decl] {
				safe = false
			}
		case *Try:
			for _, c := range x.Catches {
				if aliases[c.Param] {
					safe = false
				}
			}
		}
	})
	return safe
}

// dropCaptureDecls removes capture-cell placeholder declarations and writes
// to the listed aliases. Nested statement nodes are cloned before their child
// lists are rewritten so speculative callers (lambda inlining and local arrow
// planning) can discard their result without mutating the cached method tree.
func dropCaptureDecls(stmts []Stmt, aliases map[string]bool) []Stmt {
	if len(aliases) == 0 || len(stmts) == 0 {
		return stmts
	}
	out := make([]Stmt, 0, len(stmts))
	for _, s := range stmts {
		switch x := s.(type) {
		case *Let:
			if aliases[x.Name] && x.Value == nil {
				continue
			}
		case *Assign:
			if v, ok := x.Target.(*Var); ok && aliases[v.Name] {
				continue
			}
		case *If:
			cp := *x
			cp.Then = dropCaptureDecls(x.Then, aliases)
			cp.Else = dropCaptureDecls(x.Else, aliases)
			s = &cp
		case *While:
			cp := *x
			cp.Body = dropCaptureDecls(x.Body, aliases)
			s = &cp
		case *DoWhile:
			cp := *x
			cp.Body = dropCaptureDecls(x.Body, aliases)
			s = &cp
		case *For:
			cp := *x
			cp.Init = dropCaptureDecls(x.Init, aliases)
			cp.Post = dropCaptureDecls(x.Post, aliases)
			cp.Body = dropCaptureDecls(x.Body, aliases)
			s = &cp
		case *ForOf:
			cp := *x
			cp.Body = dropCaptureDecls(x.Body, aliases)
			s = &cp
		case *Switch:
			cp := *x
			cp.Cases = append([]SwitchCase(nil), x.Cases...)
			for i := range cp.Cases {
				cp.Cases[i].Body = dropCaptureDecls(cp.Cases[i].Body, aliases)
			}
			s = &cp
		case *Try:
			cp := *x
			cp.Body = dropCaptureDecls(x.Body, aliases)
			cp.Catches = append([]Catch(nil), x.Catches...)
			for i := range cp.Catches {
				cp.Catches[i].Body = dropCaptureDecls(cp.Catches[i].Body, aliases)
			}
			cp.Finally = dropCaptureDecls(x.Finally, aliases)
			s = &cp
		}
		out = append(out, s)
	}
	return out
}

func decodeCaptureAliasRaw(name string) (string, bool) {
	const prefix = "$capture_"
	if !strings.HasPrefix(name, prefix) {
		return "", false
	}
	rest := name[len(prefix):]
	if rest == "" {
		return "", false
	}
	if i := strings.IndexByte(rest, '_'); i >= 0 {
		suf := rest[i:]
		if !validCaptureSlotSuffix(suf) {
			return "", false
		}
		if rest[:i] == "value" {
			// $capture_value_lXsY is lexResolver's explicit unknown slot alias.
			return "", false
		}
		rest = rest[:i]
	}
	if rest == "" {
		return "", false
	}
	var b strings.Builder
	for i := 0; i < len(rest); {
		c := rest[i]
		if c == '$' {
			if i+1 >= len(rest) {
				return "", false
			}
			switch rest[i+1] {
			case 'd':
				b.WriteByte('_')
				i += 2
			case 's':
				b.WriteByte('$')
				i += 2
			default:
				return "", false
			}
			continue
		}
		if !(c >= 'a' && c <= 'z' || c >= 'A' && c <= 'Z' || c >= '0' && c <= '9') {
			return "", false
		}
		b.WriteByte(c)
		i++
	}
	out := b.String()
	if !validIdent(out) || isReservedWord(out) || out == "this" ||
		strings.HasPrefix(out, "$") {
		return "", false
	}
	return out, true
}

func decodeCaptureAlias(name string) (string, bool) {
	out, ok := decodeCaptureAliasRaw(name)
	if !ok || out == "args" || out == "arguments" {
		return "", false
	}
	return out, true
}

// ownCaptureAliasName maps a captured-slot alias to the parent method's own
// environment alias for the same level and slot (for example
// $capture_a2_l0s2 -> $capture_a2_e0s2). Sharing the parent cell keeps default
// writes and uninitialized-capture checks intact while still inlining the
// nested callback.
func ownCaptureAliasName(name string) string {
	captured, _, _, ok := parseCaptureAliasKey(name)
	if !ok || !captured {
		return ""
	}
	const prefix = "$capture_"
	rest := name[len(prefix):]
	i := strings.IndexByte(rest, '_')
	if i < 0 {
		return ""
	}
	pos := len(prefix) + i
	if pos+1 >= len(name) || name[pos] != '_' || name[pos+1] != 'l' {
		return ""
	}
	return name[:pos+1] + "e" + name[pos+2:]
}

// uniqueOwnCaptureAlias finds the parent method's own capture cell for a
// legacy unsuffixed alias such as $capture_a3. Only a single unambiguous own
// cell matches; otherwise callers fall back to their other capture rules.
func uniqueOwnCaptureAlias(callerEnv map[string]string, name string) (string, bool) {
	const prefix = "$capture_"
	if !strings.HasPrefix(name, prefix) {
		return "", false
	}
	rest := name[len(prefix):]
	if rest == "" || strings.IndexByte(rest, '_') >= 0 {
		return "", false
	}
	ownPrefix := prefix + rest + "_e"
	found := ""
	for k, raw := range callerEnv {
		if !strings.HasPrefix(k, ownPrefix) {
			continue
		}
		if !validCaptureSlotSuffix("_e"+k[len(ownPrefix):]) || raw == "" {
			continue
		}
		if found != "" && found != raw {
			return "", false
		}
		found = raw
	}
	return found, found != ""
}

func validCaptureSlotSuffix(s string) bool {
	if !(strings.HasPrefix(s, "_l") || strings.HasPrefix(s, "_e")) {
		return false
	}
	rest := s[2:]
	k := strings.IndexByte(rest, 's')
	if k <= 0 || k == len(rest)-1 {
		return false
	}
	for _, part := range []string{rest[:k], rest[k+1:]} {
		for i := range part {
			if part[i] < '0' || part[i] > '9' {
				return false
			}
		}
	}
	return true
}

// translateCapturedAliasForCaller rewrites a level-keyed capture alias in a
// lambda body to the corresponding binding or alias in its immediate caller.
// The alias level addresses the lambda's captured environment chain; when the
// origin frame belongs to the caller itself the slot maps to the caller's own
// binding, and when it belongs to an ancestor the alias advances to the
// caller's chain level so later inlining can continue resolving it without
// collapsing two same-named argument cells into the intermediate frame.
func translateCapturedAliasForCaller(f *abc.File, lm, caller *abc.Method, name string,
	callerEnv map[string]string, callerHasThis bool, w bodyRewrite) (string, bool) {
	captured, level, slot, ok := parseCaptureAliasKey(name)
	if !ok || !captured || f == nil || lm == nil || caller == nil || lm.ClassID != caller.ClassID {
		return "", false
	}
	if f.ClassAt(lm.ClassID) == nil {
		return "", false
	}
	g := methodClosureGraph(f, lm)
	if g == nil {
		return "", false
	}
	chain := g.captures[lm.ID]
	if chain == nil || level < 0 || level >= len(chain.levels) || level >= len(chain.origins) {
		return "", false
	}
	origin := chain.origins[level]
	if !origin.valid {
		return "", false
	}
	raw := ""
	if level < len(chain.levels) {
		raw = chain.levels[level][slot]
	}
	if origin.method == caller.ID {
		if raw == "" || raw == "this" || strings.HasPrefix(raw, "$") {
			return "", false
		}
		if !lexSourceName(raw) {
			return "", false
		}
		if raw == "args" || raw == "arguments" {
			if w.realParams {
				return "", false
			}
			return "args", true
		}
		if isArgVarName(raw) && caller.Code != nil {
			n := int(caller.Code.NumArgs)
			if i, ok := argIndex(raw, n); ok {
				if i < hiddenArgCount(caller, n) && w.realParams {
					return "", false
				}
				return raw, true
			}
		}
		if !methodStaticNameCollides(caller, raw) {
			return raw, true
		}
		return "", false
	}
	cg := methodClosureGraph(f, caller)
	if cg == nil {
		return "", false
	}
	cchain := cg.captures[caller.ID]
	if cchain == nil {
		return "", false
	}
	l2 := -1
	for i := range cchain.origins {
		o := cchain.origins[i]
		if o.valid && o.method == origin.method && o.off == origin.off {
			l2 = i
			break
		}
	}
	if l2 < 0 {
		return "", false
	}
	craw := ""
	if l2 < len(cchain.levels) {
		craw = cchain.levels[l2][slot]
	}
	if craw == "" {
		craw = raw
	}
	if craw == "" || craw == "this" || strings.HasPrefix(craw, "$") {
		return "", false
	}
	if !lexSourceName(craw) {
		return "", false
	}
	generic := cchain.isGeneric(l2, slot)
	weak := cchain.isWeak(l2, slot)
	if craw == "a2" && generic && callerHasThis {
		return "this", true
	}
	if !generic && !weak && craw != "args" && craw != "arguments" {
		if !methodStaticNameCollides(caller, craw) {
			return craw, true
		}
	}
	if craw == "args" || craw == "arguments" {
		if w.realParams {
			return "", false
		}
		return lexAliasBase(craw, lexAliasKey{captured: true, level: l2, slot: slot}), true
	}
	return lexAliasBase(craw, lexAliasKey{captured: true, level: l2, slot: slot}), true
}

// arrowFreeCaptureAliases lists free capture-cell aliases referenced by an
// inlined arrow body. Such aliases represent captures of the caller's own
// lexical chain and need a declaration at the caller method root unless the
// caller already binds them.
func arrowFreeCaptureAliases(arrows []Expr) []string {
	seen := map[string]bool{}
	for _, a := range arrows {
		if a == nil {
			continue
		}
		for name := range referencedNames([]Stmt{&ExprStmt{Value: a}}) {
			if strings.HasPrefix(name, "$capture_") {
				seen[name] = true
			}
		}
	}
	if len(seen) == 0 {
		return nil
	}
	out := make([]string, 0, len(seen))
	for name := range seen {
		out = append(out, name)
	}
	sort.Strings(out)
	return out
}

// ensureCaptureAliasDeclared adds a function-root declaration for a free
// capture alias introduced by inlining, unless the caller already declares or
// binds that name. The declaration keeps standalone rendering from leaving an
// unbound identifier; when the caller is itself inlined later the alias is
// resolved and the declaration is dropped again.
func ensureCaptureAliasDeclared(e *methodEntry, name string) bool {
	if e == nil || e.res == nil || name == "" || !strings.HasPrefix(name, "$capture_") {
		return false
	}
	if slices.Contains(e.res.Decls, name) {
		return false
	}
	declared := false
	forEachStmt(e.res.Stmts, func(s Stmt) {
		if declared {
			return
		}
		switch x := s.(type) {
		case *Let:
			if x.Name == name {
				declared = true
			}
		case *ForOf:
			if x.Decl == name {
				declared = true
			}
		case *Try:
			for _, c := range x.Catches {
				if c.Param == name {
					declared = true
				}
			}
		}
	})
	if declared {
		return false
	}
	e.res.Decls = append(e.res.Decls, name)
	return true
}

func resolveCaptureAliasTarget(name string, caller *abc.Method, callerEnv map[string]string, callerHasThis bool, w bodyRewrite) (string, bool) {
	if raw, ok := callerEnv[name]; ok {
		if raw == "this" {
			if !callerHasThis {
				return "", false
			}
		}
		return raw, true
	}
	if name == "$capture_this" || strings.HasPrefix(name, "$capture_this_") {
		if !callerHasThis {
			return "", false
		}
		return "this", true
	}
	if own := ownCaptureAliasName(name); own != "" && own != name {
		if raw, ok := callerEnv[own]; ok {
			if raw == "this" {
				if !callerHasThis {
					return "", false
				}
				return "this", true
			}
			return raw, true
		}
	}
	if raw, ok := uniqueOwnCaptureAlias(callerEnv, name); ok {
		if raw == "this" {
			if !callerHasThis {
				return "", false
			}
			return "this", true
		}
		return raw, true
	}
	if captureArgToken(name) == "a2" && callerHasThis {
		return "this", true
	}
	src, ok := decodeCaptureAliasRaw(name)
	if !ok {
		return "", false
	}
	if src == "args" || src == "arguments" {
		if caller == nil || caller.Code == nil || w.realParams {
			return "", false
		}
		return "args", true
	}
	if raw, ok := callerEnv[src]; ok {
		if raw == "this" {
			if !callerHasThis {
				return "", false
			}
			return "this", true
		}
		return raw, true
	}
	if isArgVarName(src) && caller != nil && caller.Code != nil {
		n := int(caller.Code.NumArgs)
		if i, ok := argIndex(src, n); ok {
			if i < hiddenArgCount(caller, n) && w.realParams {
				// Hidden arguments have no rendered binding when the caller
				// uses a recovered parameter list instead of `...args`. The
				// inferred receiver is the exception: it renders as this and
				// the caller's rewrite renames its argument register.
				if i == w.skipArg {
					return src, true
				}
				return "", false
			}
			return src, true
		}
	}
	return "", false
}

func isLambdaArgName(name string, n int) bool {
	for i := range n {
		if name == argVarName(i) {
			return true
		}
	}
	return false
}

func uniqueGenericParam(i int, used map[string]bool) string {
	base := "p" + strconv.Itoa(i)
	name := base
	for suffix := 2; used[name] || isReservedWord(name) || name == "this" || isArgVarName(name); suffix++ {
		name = fmt.Sprintf("%s_%d", base, suffix)
	}
	return name
}

func containsString(list []string, want string) bool {
	return slices.Contains(list, want)
}

func trimArrowTrailingReturn(stmts []Stmt) []Stmt {
	for len(stmts) > 0 {
		r, ok := stmts[len(stmts)-1].(*Return)
		if !ok || !isUndefinedReturn(r.Value) {
			break
		}
		stmts = stmts[:len(stmts)-1]
	}
	return stmts
}

func isUndefinedReturn(e Expr) bool {
	if e == nil {
		return true
	}
	switch x := e.(type) {
	case *Const:
		return x.Text == "undefined"
	case *Var:
		return x.Name == "undefined"
	}
	return false
}

func analyzeLambdaFreeNames(stmts []Stmt, params, declNames []string) (map[string]bool, map[string]bool, bool) {
	free := map[string]bool{}
	boundFlat := map[string]bool{}
	type scope map[string]bool
	var scopes []scope
	push := func() { scopes = append(scopes, scope{}) }
	pop := func() { scopes = scopes[:len(scopes)-1] }
	declare := func(name string) {
		if name == "" {
			return
		}
		boundFlat[name] = true
		if len(scopes) > 0 {
			scopes[len(scopes)-1][name] = true
		}
	}
	isBound := func(name string) bool {
		for _, scope := range slices.Backward(scopes) {
			if scope[name] {
				return true
			}
		}
		return false
	}
	record := func(name string) {
		if name == "" {
			return
		}
		if !isBound(name) {
			free[name] = true
		}
	}
	push()
	seenParam := map[string]bool{}
	for _, p := range params {
		if p == "" {
			continue
		}
		if seenParam[p] {
			return nil, nil, false
		}
		seenParam[p] = true
		declare(p)
	}
	for _, d := range declNames {
		if d == "" {
			continue
		}
		if seenParam[d] {
			return nil, nil, false
		}
		declare(d)
	}
	valid := true
	var visitExpr func(e Expr)
	var visitStmts func(list []Stmt)
	visitExpr = func(e Expr) {
		if e == nil {
			return
		}
		switch x := e.(type) {
		case *Var:
			record(x.Name)
		case *Prop:
			visitExpr(x.Obj)
		case *Index:
			visitExpr(x.Obj)
			visitExpr(x.Idx)
		case *Call:
			visitExpr(x.Callee)
			for _, a := range x.Args {
				visitExpr(a)
			}
		case *New:
			visitExpr(x.Callee)
			for _, a := range x.Args {
				visitExpr(a)
			}
		case *Bin:
			visitExpr(x.L)
			visitExpr(x.R)
		case *Un:
			visitExpr(x.X)
		case *Ternary:
			visitExpr(x.Cond)
			visitExpr(x.Then)
			visitExpr(x.Else)
		case *ObjectLit:
			for _, f := range x.Fields {
				visitExpr(f.Value)
			}
		case *ArrayLit:
			for _, el := range x.Elems {
				visitExpr(el)
			}
		case *Await:
			visitExpr(x.X)
		case *Cast:
			visitExpr(x.X)
		case *ProtocolExpr:
			visitExpr(x.Target)
		case *Raw:
			text := strings.TrimSpace(x.Text)
			if text == x.Text && validIdent(text) {
				record(text)
				break
			}
			ids, ok := rawExprIdentifiers(x.Text)
			if !ok {
				valid = false
				return
			}
			for _, id := range ids {
				record(id)
			}
		case *Arrow:
			push()
			for _, p := range x.Params {
				declare(p)
			}
			if x.Result != nil {
				visitExpr(x.Result)
			}
			visitStmts(x.Body)
			pop()
		}
	}
	visitStmts = func(list []Stmt) {
		// Lexical declarations in a block are in scope for the whole block
		// (subject to TDZ), so closures may reference a later local declaration
		// without it becoming a free variable. Predeclare block-level lets so
		// forward-referenced local arrows are not misclassified as free/bound
		// collisions.
		for _, s := range list {
			if l, ok := s.(*Let); ok && l != nil && l.Decl && l.Name != "" {
				declare(l.Name)
			}
		}
		for _, s := range list {
			switch x := s.(type) {
			case *Let:
				visitExpr(x.Value)
				if x.Decl {
					declare(x.Name)
				} else {
					record(x.Name)
				}
			case *Assign:
				if v, ok2 := x.Target.(*Var); ok2 {
					record(v.Name)
				} else {
					visitExpr(x.Target)
				}
				visitExpr(x.Value)
			case *ExprStmt:
				visitExpr(x.Value)
			case *Return:
				visitExpr(x.Value)
			case *Throw:
				visitExpr(x.Value)
			case *If:
				visitExpr(x.Cond)
				push()
				visitStmts(x.Then)
				pop()
				push()
				visitStmts(x.Else)
				pop()
			case *While:
				visitExpr(x.Cond)
				push()
				visitStmts(x.Body)
				pop()
			case *DoWhile:
				push()
				visitStmts(x.Body)
				pop()
				visitExpr(x.Cond)
			case *For:
				push()
				visitStmts(x.Init)
				visitExpr(x.Cond)
				visitStmts(x.Post)
				push()
				visitStmts(x.Body)
				pop()
				pop()
			case *ForOf:
				visitExpr(x.Iterable)
				push()
				if x.Decl != "" {
					declare(x.Decl)
				}
				visitStmts(x.Body)
				pop()
			case *Switch:
				visitExpr(x.Discriminant)
				push()
				for _, c := range x.Cases {
					visitExpr(c.Value)
					visitStmts(c.Body)
				}
				pop()
			case *Try:
				push()
				visitStmts(x.Body)
				pop()
				for _, c := range x.Catches {
					push()
					if c.Param != "" {
						declare(c.Param)
					}
					visitStmts(c.Body)
					pop()
				}
				push()
				visitStmts(x.Finally)
				pop()
			}
		}
	}
	visitStmts(stmts)
	if !valid {
		return nil, nil, false
	}
	return free, boundFlat, true
}

func buildInlinedArrow(f *abc.File, caller *abc.Method, ce *methodEntry, w bodyRewrite,
	callerHasThis bool, callerEnv map[string]string, lm *abc.Method, le *methodEntry,
	globals map[string]bool, promiseCtx bool) (*Arrow, bool) {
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
	rawRefs := referencedNames(le.res.Stmts)
	afterRefs := referencedNames(stmts)
	usedNames := bodyIdentNames(le.res.Stmts)
	usedNames["this"] = true
	var params []string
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
	}
	// Ensure no duplicate or colliding parameter names.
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

	// Apply the lambda's own metadata-proven casts before substituting its
	// names into the caller's raw argument namespace.
	mt := methodTypesForEntry(f, lm, le)
	stmts = applyRewrittenCasts(f, lm, stmts, mt, combinedRenames)
	free, boundFlat, ok := analyzeLambdaFreeNames(stmts, params, declNames)
	if !ok {
		return nil, false
	}
	// Parameter/local bindings must not collide with the caller's recoverable
	// parameter names, otherwise invalidating and recomputing the caller's
	// rewrite could lose source parameter recovery. A binding that is wholly
	// local to the lambda (never used free) can instead be alpha-renamed to a
	// fresh name, keeping the inline safe while preserving both the caller's
	// source parameter and the lambda's binding.
	var collisions []string
	for name := range boundFlat {
		if callerEnvReserved(name, caller, w, ce) {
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
		fresh := freshLambdaBoundName(name, params, free, boundFlat, globals, callerEnv, w, stmts)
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
	targetOwner := map[string]string{}
	for _, name := range names {
		if name == "this" {
			if !callerHasThis {
				return nil, false
			}
			continue
		}
		if name == "arguments" || name == "args" {
			return nil, false
		}
		if isLambdaArgName(name, n) {
			return nil, false
		}
		if strings.HasPrefix(name, "$capture_") {
			raw, pok := translateCapturedAliasForCaller(f, lm, caller, name, callerEnv, callerHasThis, w)
			if !pok {
				raw, pok = resolveCaptureAliasTarget(name, caller, callerEnv, callerHasThis, w)
			}
			if !pok {
				if src, ok := decodeCaptureAlias(name); ok &&
					callerAllowsCapturePassThrough(f, caller, ce, src) {
					raw, pok = src, true
				}
			}
			if !pok {
				return nil, false
			}
			if raw != "this" {
				if boundFlat[raw] || containsString(params, raw) {
					return nil, false
				}
				if prev, exists := targetOwner[raw]; exists && prev != name {
					return nil, false
				}
				targetOwner[raw] = name
			}
			if raw != name {
				if boundFlat[name] {
					return nil, false
				}
				sub[name] = raw
			}
			continue
		}
		if strings.HasPrefix(name, "$") {
			if globals[name] {
				continue
			}
			return nil, false
		}
		if raw, exists := callerEnv[name]; exists {
			if raw == "this" && !callerHasThis {
				return nil, false
			}
			if raw != "this" {
				if boundFlat[raw] || containsString(params, raw) {
					return nil, false
				}
				if prev, exists := targetOwner[raw]; exists && prev != name {
					return nil, false
				}
				targetOwner[raw] = name
			}
			if raw != name {
				if boundFlat[name] {
					return nil, false
				}
				sub[name] = raw
			}
			continue
		}
		if callerRawArgBinding(caller, name) {
			if boundFlat[name] || containsString(params, name) {
				return nil, false
			}
			continue
		}
		if globals[name] || knownGlobalNames[name] {
			continue
		}
		if callerAllowsCapturePassThrough(f, caller, ce, name) {
			continue
		}
		if callerAllowsUnresolvedFree(f, caller, lm, le, ce, name) {
			continue
		}
		if promiseCtx && callerAllowsPromiseFree(f, caller, ce, name) {
			continue
		}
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
	arrow := &Arrow{Async: async, Params: params}
	if len(stmts) == 1 {
		if r, ok := stmts[0].(*Return); ok && r.Value != nil {
			arrow.Result = r.Value
			return arrow, true
		}
	}
	arrow.Body = stmts
	return arrow, true
}

// callerAllowsCapturePassThrough reports whether a lambda's free name is
// already an unbound capture of the caller, so inlining can leave it to be
// resolved when the caller itself is inlined or rendered. A caller local with
// the same name shadows the capture and fails closed.
func callerAllowsCapturePassThrough(f *abc.File, caller *abc.Method, ce *methodEntry, name string) bool {
	if caller == nil || ce == nil || ce.res == nil || name == "" || strings.HasPrefix(name, "$") {
		return false
	}
	if ce.boundNames(f, caller)[name] {
		return false
	}
	if ce.refNames()[name] {
		return true
	}
	own, graph := ce.capturedSets(f, caller)
	if own[name] || graph[name] {
		return true
	}
	return false
}

// callerAllowsUnresolvedFree permits a lifted top-level lambda to keep an
// unresolved free name when it is inlined into a top-level module function and
// the name is neither bound nor captured by the caller. Both methods share the
// module scope, so an otherwise-unbound name (for example a decompiler-created
// catch-register artifact) resolves identically after inlining. Captured names
// remain fail-closed because they must bind through the caller's environment.
func callerAllowsUnresolvedFree(f *abc.File, caller, lm *abc.Method, le *methodEntry, ce *methodEntry, name string) bool {
	if !isTopLevelModuleMethod(caller) || !isTopLevelModuleMethod(lm) {
		return false
	}
	return callerAllowsSharedScopeFree(f, caller, lm, le, ce, name)
}

// callerAllowsPromiseFree is the Promise-executor variant: it requires the
// caller not to bind or capture the name, but accepts closure metadata that
// maps the name to a module/outer slot no longer materialized in the lambda.
func callerAllowsPromiseFree(f *abc.File, caller *abc.Method, ce *methodEntry, name string) bool {
	if caller == nil || ce == nil || ce.res == nil || name == "" || strings.HasPrefix(name, "$") {
		return false
	}
	if ce.boundNames(f, caller)[name] {
		return false
	}
	if ce.refNames()[name] {
		return true
	}
	own, graph := ce.capturedSets(f, caller)
	return !own[name] && !graph[name]
}

// callerAllowsSharedScopeFree checks whether an unresolved free name is
// neither bound nor captured by the caller or lambda. It is additionally
// enabled for Promise executor lambdas, whose call site proves the name is a
// shared module/global reference rather than a missing capture.
func callerAllowsSharedScopeFree(f *abc.File, caller, lm *abc.Method, le *methodEntry, ce *methodEntry, name string) bool {
	if caller == nil || lm == nil || ce == nil || ce.res == nil || name == "" {
		return false
	}
	if ce.boundNames(f, caller)[name] {
		return false
	}
	if ce.refNames()[name] {
		return true
	}
	own, graph := ce.capturedSets(f, caller)
	if own[name] || graph[name] {
		return false
	}
	if le != nil {
		lown, lgraph := le.capturedSets(f, lm)
		if le.closure != nil {
			if lown[name] {
				return false
			}
		} else if lgraph[name] {
			return false
		}
	}
	return true
}

// callerEnvReserved reports whether name is one of the caller's recovered
// rendered parameter/alias names. Lambda bindings must stay disjoint from these
// so recomputing the caller rewrite after mutation preserves parameter names.
func callerEnvReserved(name string, caller *abc.Method, w bodyRewrite, ce *methodEntry) bool {
	if name == "" || name == "$" {
		return false
	}
	for raw, rendered := range w.renames {
		if rendered == name {
			return true
		}
		if raw == name {
			return true
		}
	}
	for _, p := range w.params {
		if p.name == name {
			return true
		}
	}
	return false
}

// freshLambdaBoundName picks an identifier for alpha-renaming a lambda-bound
// name so it cannot collide with any name visible at the inline site or inside
// the lambda body.
func freshLambdaBoundName(old string, params []string, free, boundFlat, globals map[string]bool,
	callerEnv map[string]string, w bodyRewrite, stmts []Stmt) string {
	var bodyNames map[string]bool
	used := func(name string) bool {
		if free[name] || boundFlat[name] || globals[name] {
			return true
		}
		if slices.Contains(params, name) {
			return true
		}
		for rendered, raw := range callerEnv {
			if rendered == name || raw == name {
				return true
			}
		}
		for raw, rendered := range w.renames {
			if raw == name || rendered == name {
				return true
			}
		}
		for _, p := range w.params {
			if p.name == name {
				return true
			}
		}
		if bodyNames == nil {
			bodyNames = bodyIdentNames(stmts)
		}
		return bodyNames[name]
	}
	base := strings.TrimLeft(old, "$")
	if base == "" {
		base = "value"
	}
	for i := 2; i < 1000; i++ {
		candidate := base + "_" + strconv.Itoa(i)
		if used(candidate) || isReservedWord(candidate) || candidate == "this" ||
			candidate == "arguments" || candidate == "args" || isArgVarName(candidate) ||
			!validIdent(candidate) {
			continue
		}
		return candidate
	}
	return ""
}

// alphaRenameLambdaStmts renames every occurrence of old to fresh in a lambda
// body. Callers only use it when old is bound inside the body and never read
// free, so all declarations and references form one alpha-equivalent binding
// graph even when an inner scope shadows the outer binding.
func alphaRenameLambdaStmts(stmts []Stmt, old, fresh string) []Stmt {
	if old == "" || fresh == "" || old == fresh || len(stmts) == 0 {
		return stmts
	}
	return alphaRenameStmtList(stmts, old, fresh)
}

func alphaRenameStmtList(stmts []Stmt, old, fresh string) []Stmt {
	var out []Stmt
	for i, s := range stmts {
		ns := alphaRenameStmt(s, old, fresh)
		if ns != s && out == nil {
			out = make([]Stmt, len(stmts))
			copy(out, stmts[:i])
		}
		if out != nil {
			out[i] = ns
		}
	}
	if out == nil {
		return stmts
	}
	return out
}

func alphaRenameStmt(s Stmt, old, fresh string) Stmt {
	switch x := s.(type) {
	case *Let:
		name := x.Name
		if name == old {
			name = fresh
		}
		val := alphaRenameExpr(x.Value, old, fresh)
		if name == x.Name && val == x.Value {
			return x
		}
		return &Let{Name: name, Type: x.Type, Value: val, Decl: x.Decl}
	case *Assign:
		target := alphaRenameExpr(x.Target, old, fresh)
		val := alphaRenameExpr(x.Value, old, fresh)
		if target == x.Target && val == x.Value {
			return x
		}
		return &Assign{Target: target, Value: val}
	case *ExprStmt:
		val := alphaRenameExpr(x.Value, old, fresh)
		if val == x.Value {
			return x
		}
		return &ExprStmt{Value: val}
	case *Return:
		val := alphaRenameExpr(x.Value, old, fresh)
		if val == x.Value {
			return x
		}
		return &Return{Value: val}
	case *If:
		cond := alphaRenameExpr(x.Cond, old, fresh)
		then := alphaRenameStmtList(x.Then, old, fresh)
		els := alphaRenameStmtList(x.Else, old, fresh)
		if cond == x.Cond && sameStmtSlice(then, x.Then) && sameStmtSlice(els, x.Else) {
			return x
		}
		return &If{Cond: cond, Then: then, Else: els}
	case *While:
		cond := alphaRenameExpr(x.Cond, old, fresh)
		body := alphaRenameStmtList(x.Body, old, fresh)
		if cond == x.Cond && sameStmtSlice(body, x.Body) {
			return x
		}
		return &While{Cond: cond, Body: body}
	case *DoWhile:
		cond := alphaRenameExpr(x.Cond, old, fresh)
		body := alphaRenameStmtList(x.Body, old, fresh)
		if cond == x.Cond && sameStmtSlice(body, x.Body) {
			return x
		}
		return &DoWhile{Cond: cond, Body: body}
	case *For:
		init := alphaRenameStmtList(x.Init, old, fresh)
		cond := alphaRenameExpr(x.Cond, old, fresh)
		post := alphaRenameStmtList(x.Post, old, fresh)
		body := alphaRenameStmtList(x.Body, old, fresh)
		if cond == x.Cond && sameStmtSlice(init, x.Init) && sameStmtSlice(post, x.Post) && sameStmtSlice(body, x.Body) {
			return x
		}
		return &For{Init: init, Cond: cond, Post: post, Body: body}
	case *ForOf:
		decl := x.Decl
		if decl == old {
			decl = fresh
		}
		iter := alphaRenameExpr(x.Iterable, old, fresh)
		body := alphaRenameStmtList(x.Body, old, fresh)
		if decl == x.Decl && iter == x.Iterable && sameStmtSlice(body, x.Body) {
			return x
		}
		return &ForOf{Decl: decl, Key: x.Key, Iterable: iter, Body: body}
	case *Switch:
		disc := alphaRenameExpr(x.Discriminant, old, fresh)
		changed := disc != x.Discriminant
		cases := make([]SwitchCase, len(x.Cases))
		for i, c := range x.Cases {
			value := alphaRenameExpr(c.Value, old, fresh)
			body := alphaRenameStmtList(c.Body, old, fresh)
			if value != c.Value || !sameStmtSlice(body, c.Body) {
				changed = true
			}
			cases[i] = SwitchCase{Value: value, Body: body}
		}
		if !changed {
			return x
		}
		return &Switch{Discriminant: disc, Cases: cases}
	case *Throw:
		val := alphaRenameExpr(x.Value, old, fresh)
		if val == x.Value {
			return x
		}
		return &Throw{Value: val}
	case *Try:
		body := alphaRenameStmtList(x.Body, old, fresh)
		changed := !sameStmtSlice(body, x.Body)
		catches := make([]Catch, len(x.Catches))
		for i, c := range x.Catches {
			param := c.Param
			if param == old {
				param = fresh
			}
			nb := alphaRenameStmtList(c.Body, old, fresh)
			if param != c.Param || !sameStmtSlice(nb, c.Body) {
				changed = true
			}
			catches[i] = Catch{Type: c.Type, Param: param, Body: nb}
		}
		finally := alphaRenameStmtList(x.Finally, old, fresh)
		if !sameStmtSlice(finally, x.Finally) {
			changed = true
		}
		if !changed {
			return x
		}
		return &Try{Body: body, Catches: catches, Finally: finally}
	}
	return s
}

func alphaRenameExpr(e Expr, old, fresh string) Expr {
	switch x := e.(type) {
	case nil:
		return nil
	case *Var:
		if x.Name == old {
			return &Var{Name: fresh}
		}
		return x
	case *Prop:
		obj := alphaRenameExpr(x.Obj, old, fresh)
		if obj == x.Obj {
			return x
		}
		return &Prop{Obj: obj, Name: x.Name}
	case *Index:
		obj := alphaRenameExpr(x.Obj, old, fresh)
		idx := alphaRenameExpr(x.Idx, old, fresh)
		if obj == x.Obj && idx == x.Idx {
			return x
		}
		return &Index{Obj: obj, Idx: idx}
	case *Call:
		callee := alphaRenameExpr(x.Callee, old, fresh)
		args := alphaRenameExprs(x.Args, old, fresh)
		if callee == x.Callee && sameExprSlice(args, x.Args) {
			return x
		}
		return &Call{Callee: callee, Args: args}
	case *New:
		callee := alphaRenameExpr(x.Callee, old, fresh)
		args := alphaRenameExprs(x.Args, old, fresh)
		if callee == x.Callee && sameExprSlice(args, x.Args) {
			return x
		}
		return &New{Callee: callee, Args: args}
	case *Bin:
		l := alphaRenameExpr(x.L, old, fresh)
		r := alphaRenameExpr(x.R, old, fresh)
		if l == x.L && r == x.R {
			return x
		}
		return &Bin{Op: x.Op, L: l, R: r}
	case *Un:
		inner := alphaRenameExpr(x.X, old, fresh)
		if inner == x.X {
			return x
		}
		return &Un{Op: x.Op, X: inner}
	case *Ternary:
		cond := alphaRenameExpr(x.Cond, old, fresh)
		then := alphaRenameExpr(x.Then, old, fresh)
		els := alphaRenameExpr(x.Else, old, fresh)
		if cond == x.Cond && then == x.Then && els == x.Else {
			return x
		}
		return &Ternary{Cond: cond, Then: then, Else: els}
	case *ObjectLit:
		changed := false
		fields := make([]ObjectField, len(x.Fields))
		for i, f := range x.Fields {
			value := alphaRenameExpr(f.Value, old, fresh)
			if value != f.Value {
				changed = true
			}
			fields[i] = ObjectField{Key: f.Key, Value: value}
		}
		if !changed {
			return x
		}
		return &ObjectLit{Fields: fields}
	case *ArrayLit:
		elems := alphaRenameExprs(x.Elems, old, fresh)
		if sameExprSlice(elems, x.Elems) {
			return x
		}
		return &ArrayLit{Elems: elems, Spread: x.Spread}
	case *Await:
		inner := alphaRenameExpr(x.X, old, fresh)
		if inner == x.X {
			return x
		}
		return &Await{X: inner}
	case *Cast:
		inner := alphaRenameExpr(x.X, old, fresh)
		if inner == x.X {
			return x
		}
		return &Cast{X: inner, Type: x.Type}
	case *Raw:
		if renamed, ok := renameRawText(x.Text, map[string]string{old: fresh}); ok && renamed != x.Text {
			return &Raw{Text: renamed}
		}
		return x
	case *ProtocolExpr:
		target := alphaRenameExpr(x.Target, old, fresh)
		if target == x.Target {
			return x
		}
		cp := *x
		cp.Target = target
		return &cp
	case *Arrow:
		params := x.Params
		if slices.Contains(params, old) {
			params = append([]string(nil), params...)
			for i, p := range params {
				if p == old {
					params[i] = fresh
				}
			}
		}
		if x.Result != nil {
			res := alphaRenameExpr(x.Result, old, fresh)
			if res == x.Result && sameStringSlice(params, x.Params) {
				return x
			}
			cp := *x
			cp.Params = params
			cp.Result = res
			return &cp
		}
		body := alphaRenameStmtList(x.Body, old, fresh)
		if sameStmtSlice(body, x.Body) && sameStringSlice(params, x.Params) {
			return x
		}
		cp := *x
		cp.Params = params
		cp.Body = body
		return &cp
	}
	return e
}

func alphaRenameExprs(list []Expr, old, fresh string) []Expr {
	var out []Expr
	for i, e := range list {
		ne := alphaRenameExpr(e, old, fresh)
		if ne != e && out == nil {
			out = make([]Expr, len(list))
			copy(out, list[:i])
		}
		if out != nil {
			out[i] = ne
		}
	}
	if out == nil {
		return list
	}
	return out
}

func sameStringSlice(a, b []string) bool {
	if len(a) != len(b) {
		return false
	}
	for i := range a {
		if a[i] != b[i] {
			return false
		}
	}
	return true
}

// resolveClosureOwnCells resolves method-owned lexical cells (IR/legacy $lex
// names and own-environment $capture_*_e* init aliases) before lambda inlining,
// without touching receiver or captured-chain aliases that ArkUI candidate
// selection still keys on.
func resolveClosureOwnCells(f *abc.File, classes []*abc.Class, cache *methodCache) {
	if f == nil || cache == nil || len(classes) == 0 {
		return
	}
	for _, c := range classes {
		if c == nil {
			continue
		}
		graph := groupClosureGraph(f, c)
		for _, m := range c.Methods {
			if m == nil || m.Code == nil || cache.inlined[m] {
				continue
			}
			e := cache.get(f, m)
			if e == nil || e.err != nil || e.res == nil || len(e.res.Stmts) == 0 {
				continue
			}
			if e.closure == nil {
				e.closure = graph
			}
			resolveOwnClosureCellAliases(m, e, graph)
		}
	}
}

// lexLegacyFrameOffsets lists newlexenv creation offsets in bytecode order;
// legacy $lex<idx>_<slot> cells index the own env stack from 1.
func lexLegacyFrameOffsets(m *abc.Method) []int {
	if m == nil || m.Code == nil || len(m.Code.Bytes) == 0 {
		return nil
	}
	var out []int
	insts := decodedInsts(m)
	for i := range insts {
		in := &insts[i]
		if in.Insn == nil {
			continue
		}
		switch baseMnemonic(in.Insn.Mnemonic) {
		case "newlexenv", "newlexenvwithname":
			out = append(out, in.Offset)
		}
	}
	return out
}

func parseLexCellName(name string) (id, slot int, ok bool) {
	if !strings.HasPrefix(name, "$lex") {
		return 0, 0, false
	}
	rest := name[len("$lex"):]
	i := strings.IndexByte(rest, '_')
	if i <= 0 || i >= len(rest)-1 {
		return 0, 0, false
	}
	id, err1 := strconv.Atoi(rest[:i])
	slot, err2 := strconv.Atoi(rest[i+1:])
	if err1 != nil || err2 != nil || id < 0 || slot < 0 {
		return 0, 0, false
	}
	return id, slot, true
}

func resolveOwnClosureCellAliases(m *abc.Method, e *methodEntry, graph *closureGraph) {
	if m == nil || e == nil || e.res == nil || graph == nil {
		return
	}
	stmts := e.res.Stmts
	refs := referencedNames(stmts)
	names := make(map[string]bool, len(refs))
	for n := range refs {
		names[n] = true
	}
	for _, d := range e.res.Decls {
		names[d] = true
	}
	forEachStmt(stmts, func(s Stmt) {
		switch x := s.(type) {
		case *Let:
			if strings.HasPrefix(x.Name, "$lex") || strings.HasPrefix(x.Name, "$capture_") {
				names[x.Name] = true
			}
		case *ForOf:
			if strings.HasPrefix(x.Decl, "$lex") || strings.HasPrefix(x.Decl, "$capture_") {
				names[x.Decl] = true
			}
		case *Try:
			for _, c := range x.Catches {
				if strings.HasPrefix(c.Param, "$lex") || strings.HasPrefix(c.Param, "$capture_") {
					names[c.Param] = true
				}
			}
		}
	})
	rawRefs := rawIdentRefs(stmts)
	bound := methodBoundNames(nil, m, e, stmts)
	var offsets []int
	if !e.res.IR {
		offsets = lexLegacyFrameOffsets(m)
	}
	renames := map[string]string{}
	drop := map[string]bool{}
	for name := range names {
		if rawRefs[name] {
			continue
		}
		if strings.HasPrefix(name, "$capture_") {
			if !strings.Contains(name, "_e") && !strings.Contains(name, "_l") {
				continue
			}
			if !strings.Contains(name, "_e") {
				continue
			}
			rhs, ok := captureAliasInitVar(stmts, name)
			if !ok {
				continue
			}
			target := resolveCaptureInitTarget(rhs, m, false, bound)
			if target == "" && usableCaptureBindingName(rhs) {
				target = rhs
			}
			if target == "" || target == name {
				continue
			}
			renames[name] = target
			drop[name] = true
			continue
		}
		id, slot, ok := parseLexCellName(name)
		if !ok {
			continue
		}
		off := 0
		if e.res.IR {
			off = id
		} else {
			if id < 1 || id-1 >= len(offsets) {
				continue
			}
			off = offsets[id-1]
		}
		info, ok := graph.ownSlotInfo(m.ID, off, slot)
		if !ok || info.bad || info.name == "" {
			continue
		}
		if rhs, ok := captureAliasInitVar(stmts, name); ok {
			target := resolveCaptureInitTarget(rhs, m, false, bound)
			if target == "" && info.name == rhs && usableCaptureBindingName(rhs) {
				target = rhs
			}
			if target == "" && info.flags&lexNameGeneric != 0 {
				if _, argOK := argIndex(info.name, int(m.Code.NumArgs)); argOK && rhs == info.name {
					target = rhs
				}
			}
			if target != "" && target != name {
				renames[name] = target
				drop[name] = true
				continue
			}
		}
		if info.flags&(lexNameGeneric|lexNameWeak) != 0 {
			continue
		}
		target := info.name
		if !usableCaptureBindingName(target) || target == name {
			continue
		}
		collision := false
		for b := range bound {
			if b != name && b == target {
				collision = true
				break
			}
		}
		if collision {
			continue
		}
		renames[name] = target
	}
	if len(renames) == 0 {
		return
	}
	var dropped map[string]bool
	if len(drop) > 0 {
		dropped = drop
		stmts = dropCaptureDecls(stmts, dropped)
	}
	stmts = renameStmts(stmts, renames)
	e.res.Stmts = stmts
	e.res.Decls = filterDroppedDecls(e.res.Decls, dropped)
	for name := range drop {
		if e.res.DeclTypes != nil {
			delete(e.res.DeclTypes, name)
		}
	}
	e.rewrite = nil
	e.types = nil
	e.invalidateNormalized()
}

// resolveGroupCaptures rewrites closure receiver and capture-cell aliases that
// survive lambda inlining into readable bindings. A standalone lambda in a
// class/module class-group/ArkUI struct has no enclosing source scope, but its
// hidden receiver capture ($capture_a2, $capture_this) is still the instance
// `this`. Module globals captured by a lambda keep their source names, and an
// explicit $capture_value_lXsY slot is resolved only when the closure graph
// proves a single source binding. Top-level module functions/lambdas never map
// a2 or this to `this`; unresolved cells stay fail-closed.
func resolveGroupCaptures(f *abc.File, classes []*abc.Class, cache *methodCache) {
	if f == nil || cache == nil || len(classes) == 0 {
		return
	}
	var records []*abc.Class
	var allMethods []*abc.Method
	for _, c := range classes {
		if c == nil {
			continue
		}
		records = append(records, c)
		for _, m := range c.Methods {
			if m != nil {
				allMethods = append(allMethods, m)
			}
		}
	}
	globals := collectGroupGlobals(f, records, cache)
	var graph *lambdaCodeGraph
	var graphBuilt bool
	getGraph := func() *lambdaCodeGraph {
		if !graphBuilt {
			graph = buildLambdaCodeGraph(f, allMethods)
			graphBuilt = true
		}
		return graph
	}
	for _, c := range records {
		layout := moduleLayoutCached(f, cache, c, false)
		var closure *closureGraph
		getClosure := func() *closureGraph {
			if closure == nil {
				closure = groupClosureGraph(f, c)
			}
			return closure
		}
		for _, m := range c.Methods {
			if m == nil || m.Code == nil || cache.inlined[m] {
				continue
			}
			e := cache.get(f, m)
			if e == nil || e.err != nil || e.res == nil {
				continue
			}
			instance := methodInstanceReceiverContext(m, layout)
			rewriteMethodCaptureAliases(f, c, m, e, instance, globals, getGraph, getClosure)
			resolveMutableCaptureCells(m, e, instance)
		}
	}
}

// methodInstanceReceiverContext reports whether m has an instance receiver
// whose hidden a2/lex capture can be rendered as `this`. Top-level module
// functions and lambdas (#*# / #*@), enums and compiler helpers have no
// instance receiver; static `<#`/`<@` class methods are also excluded.
func methodInstanceReceiverContext(m *abc.Method, layout moduleLayout) bool {
	if m == nil || methodNameSkipped(m) {
		return false
	}
	switch parseModuleMethod(m).kind {
	case moduleMethodTopNamed, moduleMethodTopAnon, moduleMethodEnum, moduleMethodSkipped:
		return false
	case moduleMethodGroupMethod, moduleMethodGroupCtor:
		if strings.Contains(m.Name, "<#") || strings.Contains(m.Name, "<@") {
			return false
		}
		return true
	}
	if strings.HasPrefix(m.Name, "#*") {
		return false
	}
	// A fail-safe record is an ordinary class (or a module record with plain
	// class methods); its receiver argument is the instance object.
	return layout.failSafe
}

func isReceiverCaptureAlias(name string) bool {
	if name == "$capture_this" || strings.HasPrefix(name, "$capture_this_") {
		return true
	}
	return captureArgToken(name) == "a2"
}

// captureAliasReadOnly reports whether name is only read and declared as an
// uninitialized compiler cell, so it can be renamed/dropped safely.
func captureAliasReadOnly(stmts []Stmt, name string) bool {
	safe := true
	forEachStmt(stmts, func(s Stmt) {
		switch x := s.(type) {
		case *Let:
			if x.Name == name && x.Value != nil {
				safe = false
			}
		case *Assign:
			if v, ok := x.Target.(*Var); ok && v.Name == name {
				safe = false
			}
		case *ForOf:
			if x.Decl == name {
				safe = false
			}
		case *Try:
			for _, c := range x.Catches {
				if c.Param == name {
					safe = false
				}
			}
		}
	})
	return safe
}

// captureCellStore describes one assignment into a $capture_* compiler cell.
// directTop marks a store executed by a top-level method statement;
// defaultIf marks a store in the then-branch of `if (cell === undefined)`.
type captureCellStore struct {
	value     Expr
	topIndex  int
	directTop bool
	defaultIf bool
}

type captureCellScan struct {
	stores     []captureCellStore
	decls      []int
	bad        bool
	nestedDecl bool
}

// scanCaptureCellStores classifies every write to a capture alias. It is
// deliberately syntactic and fail-closed: loop declarations, catch parameters
// and declarations with initializers mark the cell bad.
func scanCaptureCellStores(stmts []Stmt, name string) captureCellScan {
	var out captureCellScan
	var walk func([]Stmt, int, bool, bool)
	walk = func(list []Stmt, parentTop int, directTop, defaultIf bool) {
		for i, st := range list {
			topIdx := parentTop
			direct := false
			if directTop {
				topIdx = i
				direct = true
			}
			switch x := st.(type) {
			case *Let:
				if x.Name != name {
					continue
				}
				if x.Value == nil && x.Decl {
					if direct {
						out.decls = append(out.decls, topIdx)
					} else {
						out.nestedDecl = true
					}
					continue
				}
				out.bad = true
			case *Assign:
				if v, ok := x.Target.(*Var); ok && v.Name == name {
					out.stores = append(out.stores, captureCellStore{
						value:     x.Value,
						topIndex:  topIdx,
						directTop: direct,
						defaultIf: defaultIf,
					})
				}
			case *If:
				if isUndefinedCaptureCheck(x.Cond, name) {
					walk(x.Then, topIdx, false, true)
					walk(x.Else, topIdx, false, defaultIf)
				} else {
					walk(x.Then, topIdx, false, defaultIf)
					walk(x.Else, topIdx, false, defaultIf)
				}
			case *While:
				walk(x.Body, topIdx, false, defaultIf)
			case *DoWhile:
				walk(x.Body, topIdx, false, defaultIf)
			case *For:
				walk(x.Init, topIdx, false, defaultIf)
				walk(x.Post, topIdx, false, defaultIf)
				walk(x.Body, topIdx, false, defaultIf)
			case *ForOf:
				if x.Decl == name {
					out.bad = true
				}
				walk(x.Body, topIdx, false, defaultIf)
			case *Switch:
				for _, c := range x.Cases {
					walk(c.Body, topIdx, false, defaultIf)
				}
			case *Try:
				walk(x.Body, topIdx, false, defaultIf)
				for _, c := range x.Catches {
					if c.Param == name {
						out.bad = true
					}
					walk(c.Body, topIdx, false, defaultIf)
				}
				walk(x.Finally, topIdx, false, defaultIf)
			}
		}
	}
	walk(stmts, -1, true, false)
	if cellWrittenInNestedArrows(stmts, name) {
		out.bad = true
	}
	return out
}

// cellWrittenInNestedArrows reports whether an arrow expression inside stmts
// assigns the capture cell. Top-level stores are handled by the caller's scan;
// closure-side writes need explicit handling and keep this pass fail-closed.
func cellWrittenInNestedArrows(stmts []Stmt, name string) bool {
	written := false
	var checkBody func([]Stmt)
	checkBody = func(list []Stmt) {
		forEachStmt(list, func(s Stmt) {
			switch x := s.(type) {
			case *Assign:
				if v, ok := x.Target.(*Var); ok && v.Name == name {
					written = true
				}
			case *Let:
				if x.Name == name {
					written = true
				}
			case *ForOf:
				if x.Decl == name {
					written = true
				}
			case *Try:
				for _, c := range x.Catches {
					if c.Param == name {
						written = true
					}
				}
			}
		})
		walkBody(list, func(e Expr) {
			if a, ok := e.(*Arrow); ok {
				checkBody(a.Body)
			}
		}, nil)
	}
	walkBody(stmts, func(e Expr) {
		if a, ok := e.(*Arrow); ok {
			checkBody(a.Body)
		}
	}, nil)
	return written
}

// isUndefinedCaptureCheck reports whether cond tests `name === undefined` (or
// the loose/commuted spellings) used by compiler default-parameter cells.
func isUndefinedCaptureCheck(cond Expr, name string) bool {
	b, ok := cond.(*Bin)
	if !ok || (b.Op != "===" && b.Op != "==") {
		return false
	}
	isName := func(e Expr) bool {
		v, ok := e.(*Var)
		return ok && v.Name == name
	}
	isUndef := func(e Expr) bool {
		switch x := e.(type) {
		case *Const:
			return x.Text == "undefined"
		case *Var:
			return x.Name == "undefined"
		}
		return false
	}
	return isName(b.L) && isUndef(b.R) || isUndef(b.L) && isName(b.R)
}

// captureCellAssignedElsewhere reports whether target is assigned anywhere in
// stmts. Unifying a mutable capture cell with a parameter is only done when
// the parameter is not independently rewritten by the method body.
func captureCellAssignedElsewhere(stmts []Stmt, target string) bool {
	found := false
	forEachStmt(stmts, func(s Stmt) {
		switch x := s.(type) {
		case *Assign:
			if v, ok := x.Target.(*Var); ok && v.Name == target {
				found = true
			}
		case *Let:
			if x.Name == target && x.Value != nil {
				found = true
			}
		case *ForOf:
			if x.Decl == target {
				found = true
			}
		case *Try:
			for _, c := range x.Catches {
				if c.Param == target {
					found = true
				}
			}
		}
	})
	return found
}

// resolveMutableCaptureCells resolves two compiler-cell shapes that the
// read-only/single-write alias pass must leave untouched:
//
//   - receiver cells whose only stores are a2/this, rendered as `this`;
//   - defaulted parameter cells initialized from a visible user argument and
//     then conditionally defaulted in `if (cell === undefined)`, rendered by
//     rewriting reads/writes to that argument and preserving the default.
//
// Both require the cell not to be mentioned by raw text and fail closed on any
// unexpected write, nested declaration or shadowing that leaves the old name
// behind after rewriting.
func resolveMutableCaptureCells(m *abc.Method, e *methodEntry, instance bool) {
	if m == nil || e == nil || e.res == nil || len(e.res.Stmts) == 0 {
		return
	}
	stmts := e.res.Stmts
	names := map[string]bool{}
	for _, d := range e.res.Decls {
		if strings.HasPrefix(d, "$capture_") {
			names[d] = true
		}
	}
	for _, s := range stmts {
		if l, ok := s.(*Let); ok && strings.HasPrefix(l.Name, "$capture_") {
			names[l.Name] = true
		}
	}
	if len(names) == 0 {
		return
	}
	list := make([]string, 0, len(names))
	for name := range names {
		list = append(list, name)
	}
	sort.Strings(list)
	rawRefs := rawIdentRefs(stmts)
	bound := methodBoundNames(nil, m, e, stmts)
	changed := false
	dropped := map[string]bool{}
	for _, name := range list {
		if rawRefs[name] {
			continue
		}
		scan := scanCaptureCellStores(stmts, name)
		if scan.bad || scan.nestedDecl || len(scan.decls) > 1 || len(scan.stores) == 0 {
			continue
		}
		// Receiver cell: every store is a2 or this and the method has an
		// instance receiver.
		if instance && captureCellStoresReceiver(scan.stores) {
			next := dropCaptureDecls(stmts, map[string]bool{name: true})
			next = renameStmts(next, map[string]string{name: "this"})
			if referencedNames(next)[name] || rawIdentRefs(next)[name] {
				continue
			}
			stmts = next
			dropped[name] = true
			changed = true
			continue
		}
		target, initIdx, ok := resolveDefaultedCaptureCell(scan, m, instance, bound, stmts)
		if !ok {
			target, initIdx, ok = resolveInitializedCaptureCell(scan, m, instance, bound, stmts)
		}
		if !ok {
			continue
		}
		next := rewriteDefaultedCaptureCell(stmts, name, target, initIdx)
		if referencedNames(next)[name] || rawIdentRefs(next)[name] {
			continue
		}
		stmts = next
		dropped[name] = true
		changed = true
	}
	if !changed {
		return
	}
	e.res.Stmts = stmts
	e.res.Decls = filterDroppedDecls(e.res.Decls, dropped)
	if e.res.DeclTypes != nil {
		for name := range dropped {
			delete(e.res.DeclTypes, name)
		}
	}
	e.rewrite = nil
	e.types = nil
	e.invalidateNormalized()
}

func captureCellStoresReceiver(stores []captureCellStore) bool {
	for _, w := range stores {
		if !w.directTop {
			return false
		}
		v, ok := w.value.(*Var)
		if !ok || (v.Name != "this" && v.Name != "a2") {
			return false
		}
	}
	return len(stores) > 0
}

// resolveDefaultedCaptureCell recognizes a parameter-defaulting cell:
// one top-level initialization from a visible user argument followed only by
// writes guarded by `if (cell === undefined)`, all before any other store.
func resolveDefaultedCaptureCell(scan captureCellScan, m *abc.Method, instance bool, bound map[string]bool, stmts []Stmt) (string, int, bool) {
	initIndex := -1
	initCount := 0
	for i := range scan.stores {
		w := &scan.stores[i]
		if !w.defaultIf {
			if !w.directTop || w.topIndex < 0 {
				return "", 0, false
			}
			initIndex = i
			initCount++
		}
	}
	if initCount != 1 || initIndex < 0 {
		return "", 0, false
	}
	init := &scan.stores[initIndex]
	src, ok := init.value.(*Var)
	if !ok || src.Name == "" {
		return "", 0, false
	}
	for i := range scan.stores {
		if i == initIndex {
			continue
		}
		w := &scan.stores[i]
		if !w.defaultIf || w.topIndex <= init.topIndex || w.value == nil {
			return "", 0, false
		}
	}
	target := resolveCaptureInitTarget(src.Name, m, instance, bound)
	if target == "" || target == "this" || !isArgVarName(target) {
		return "", 0, false
	}
	if captureCellAssignedElsewhere(stmts, target) {
		return "", 0, false
	}
	return target, init.topIndex, true
}

// resolveInitializedCaptureCell recognizes a mutable compiler cell whose first
// store is `cell = <user arg>` and which is not otherwise represented by a
// visible binding. Later writes/reads may normalize or mutate the captured
// parameter; unifying the cell with the argument is safe only when the argument
// register has no other occurrence in the method body (so the cell is the sole
// lexical binding for that value).
func resolveInitializedCaptureCell(scan captureCellScan, m *abc.Method, instance bool, bound map[string]bool, stmts []Stmt) (string, int, bool) {
	initIndex := -1
	for i := range scan.stores {
		w := &scan.stores[i]
		if w.defaultIf || !w.directTop || w.topIndex < 0 {
			continue
		}
		if initIndex < 0 || w.topIndex < scan.stores[initIndex].topIndex {
			initIndex = i
		}
	}
	if initIndex < 0 {
		return "", 0, false
	}
	init := &scan.stores[initIndex]
	// The initializing store must precede every other store; mutating before
	// the cell is seeded has no single visible source binding.
	for i := range scan.stores {
		if i == initIndex {
			continue
		}
		if scan.stores[i].topIndex <= init.topIndex {
			return "", 0, false
		}
	}
	src, ok := init.value.(*Var)
	if !ok || src.Name == "" {
		return "", 0, false
	}
	target := resolveCaptureInitTarget(src.Name, m, instance, bound)
	if target == "" || target == "this" || !isArgVarName(target) {
		return "", 0, false
	}
	if countNamedVarRefs(stmts, target) != 1 {
		return "", 0, false
	}
	if captureCellAssignedElsewhere(stmts, target) {
		return "", 0, false
	}
	return target, init.topIndex, true
}

// rewriteDefaultedCaptureCell drops the cell declaration and its redundant
// initialization, then renames remaining reads, writes and the defaulting
// condition to the parameter binding. The defaulting assignment stays in place
// so the rendered parameter still receives its default value.
func rewriteDefaultedCaptureCell(stmts []Stmt, name, target string, initIdx int) []Stmt {
	out := make([]Stmt, 0, len(stmts))
	for i, s := range stmts {
		if i == initIdx {
			continue
		}
		if l, ok := s.(*Let); ok && l.Name == name && l.Value == nil && l.Decl {
			continue
		}
		out = append(out, s)
	}
	return renameStmts(out, map[string]string{name: target})
}

func methodBoundNames(f *abc.File, m *abc.Method, e *methodEntry, stmts []Stmt) map[string]bool {
	bound := map[string]bool{"args": true, "arguments": true}
	if e != nil && e.res != nil {
		for _, d := range e.res.Decls {
			if d != "" && !strings.HasPrefix(d, "$capture_") && !strings.HasPrefix(d, "$lex") {
				bound[d] = true
			}
		}
	}
	if m != nil && m.Code != nil {
		for i := range int(m.Code.NumArgs) {
			bound[argVarName(i)] = true
		}
	}
	if m != nil && e != nil && e.res != nil {
		w := cachedBodyRewrite(m, e)
		for _, p := range w.params {
			if p.name != "" {
				bound[p.name] = true
			}
		}
		for _, rendered := range w.renames {
			if rendered != "" && rendered != "this" {
				bound[rendered] = true
			}
		}
	}
	forEachStmt(stmts, func(s Stmt) {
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
			for _, c := range x.Catches {
				if c.Param != "" {
					bound[c.Param] = true
				}
			}
		}
	})
	return bound
}

func rewriteMethodCaptureAliases(f *abc.File, c *abc.Class, m *abc.Method, e *methodEntry,
	instance bool, globals map[string]bool, getGraph func() *lambdaCodeGraph,
	getClosure func() *closureGraph) {
	if e == nil || e.res == nil || len(e.res.Stmts) == 0 {
		return
	}
	changed := false
	stmts := e.res.Stmts
	bound := methodBoundNames(f, m, e, stmts)

	// Pass 1: $capture_* aliases (receiver, module globals and proven slots).
	refs := referencedNames(stmts)
	names := make(map[string]bool, len(refs)+len(e.res.Decls))
	for n := range refs {
		names[n] = true
	}
	for _, d := range e.res.Decls {
		names[d] = true
	}
	forEachStmt(stmts, func(s Stmt) {
		switch x := s.(type) {
		case *Let:
			if strings.HasPrefix(x.Name, "$capture_") || strings.HasPrefix(x.Name, "$lex") {
				names[x.Name] = true
			}
		case *ForOf:
			if strings.HasPrefix(x.Decl, "$capture_") || strings.HasPrefix(x.Decl, "$lex") {
				names[x.Decl] = true
			}
		case *Try:
			for _, c := range x.Catches {
				if strings.HasPrefix(c.Param, "$capture_") || strings.HasPrefix(c.Param, "$lex") {
					names[c.Param] = true
				}
			}
		}
	})
	rawRefs := rawIdentRefs(stmts)
	renames := map[string]string{}
	drop := map[string]bool{}
	for name := range names {
		if !strings.HasPrefix(name, "$capture_") {
			continue
		}
		if rawRefs[name] {
			continue
		}
		target := resolveCaptureCellTarget(name, f, c, m, instance, globals, getGraph, getClosure, bound)
		if target == name {
			continue
		}
		if !captureAliasReadOnly(stmts, name) {
			rhs, ok := captureAliasInitVar(stmts, name)
			if !ok {
				continue
			}
			if target == "" {
				target = resolveCaptureInitTarget(rhs, m, instance, bound)
				if target == "" && !instance && rhs == "a2" && m != nil && m.Code != nil &&
					m.Code.NumArgs >= 3 && !argAssigned(stmts, rhs) {
					// Top-level/module functions and lambdas without a source
					// receiver render the hidden argument registers through the
					// variadic args prologue, so a single invariant alias of a2
					// can safely read a2 directly. Keep the alias when any nested
					// binding shadows the name.
					if _, localBound, ok := analyzeLambdaFreeNames(stmts, nil, nil); ok && !localBound[rhs] {
						target = rhs
					}
				}
			}
		}
		if target == "" || target == name {
			continue
		}
		renames[name] = target
		drop[name] = true
	}
	if len(renames) > 0 {
		stmts = dropCaptureDecls(stmts, drop)
		stmts = renameStmts(stmts, renames)
		e.res.Decls = filterDroppedDecls(e.res.Decls, drop)
		changed = true
	}

	// Pass 2: legacy $lex cells initialized once from an enclosing arg/local.
	lexRenames, dropCells := mapLexCellAliases(stmts, m, instance, bound)
	if len(lexRenames) > 0 {
		stmts = dropLexCellInits(stmts, dropCells)
		stmts = renameStmts(stmts, lexRenames)
		e.res.Decls = filterDroppedDecls(e.res.Decls, dropCells)
		changed = true
	}

	if changed {
		e.res.Stmts = stmts
		e.rewrite = nil
		e.types = nil
		e.invalidateNormalized()
		if e.res.DeclTypes != nil {
			for name := range drop {
				delete(e.res.DeclTypes, name)
			}
			for name := range dropCells {
				delete(e.res.DeclTypes, name)
			}
		}
	}
}

func filterDroppedDecls(decls []string, drop map[string]bool) []string {
	if len(decls) == 0 || len(drop) == 0 {
		return decls
	}
	out := make([]string, 0, len(decls))
	for _, d := range decls {
		if !drop[d] {
			out = append(out, d)
		}
	}
	return out
}

// captureAliasInitVar returns the RHS variable of the single top-level
// initialization assignment of a capture cell, when the cell has no other
// write anywhere in the method.
func captureAliasInitVar(stmts []Stmt, name string) (string, bool) {
	var topVal Expr
	found := false
	for _, s := range stmts {
		switch x := s.(type) {
		case *Let:
			if x.Name == name && x.Value != nil {
				return "", false
			}
		case *Assign:
			if v, ok := x.Target.(*Var); ok && v.Name == name {
				if found {
					return "", false
				}
				found = true
				topVal = x.Value
			}
		}
	}
	if !found {
		return "", false
	}
	writes := 0
	safe := true
	forEachStmt(stmts, func(s Stmt) {
		switch x := s.(type) {
		case *Let:
			if x.Name == name && x.Value != nil {
				writes++
			}
		case *Assign:
			if v, ok := x.Target.(*Var); ok && v.Name == name {
				writes++
			}
		case *ForOf:
			if x.Decl == name {
				safe = false
			}
		case *Try:
			for _, c := range x.Catches {
				if c.Param == name {
					safe = false
				}
			}
		}
	})
	if !safe || writes != 1 {
		return "", false
	}
	rhs, ok := topVal.(*Var)
	if !ok || rhs.Name == "" {
		return "", false
	}
	return rhs.Name, true
}

func resolveCaptureInitTarget(rhs string, m *abc.Method, instance bool, bound map[string]bool) string {
	switch {
	case rhs == "this":
		if instance {
			return "this"
		}
	case rhs == "a2":
		if instance {
			return "this"
		}
	case isArgVarName(rhs):
		if m != nil && m.Code != nil {
			i, ok := argIndex(rhs, int(m.Code.NumArgs))
			hidden := hiddenArgCount(m, int(m.Code.NumArgs))
			if ok && i >= hidden {
				return rhs
			}
		}
	case bound[rhs] && usableCaptureBindingName(rhs):
		return rhs
	}
	return ""
}

func usableCaptureBindingName(name string) bool {
	if name == "" || name == "this" || !validIdent(name) || isReservedWord(name) ||
		strings.HasPrefix(name, "$") || isArgVarName(name) || name == "args" || name == "arguments" {
		return false
	}
	return true
}

// parseCaptureAliasKey extracts the captured-chain level and slot encoded in
// a $capture_<token>[_lL sS|_eE sS] alias.
func parseCaptureAliasKey(name string) (captured bool, level, slot int, ok bool) {
	const prefix = "$capture_"
	if !strings.HasPrefix(name, prefix) || name == "$capture_this" || strings.HasPrefix(name, "$capture_this_") {
		return false, 0, 0, false
	}
	rest := name[len(prefix):]
	i := strings.IndexByte(rest, '_')
	if i < 0 {
		return true, 0, 0, true
	}
	suf := rest[i:]
	if !validCaptureSlotSuffix(suf) {
		return false, 0, 0, false
	}
	captured = suf[1] == 'l'
	body := suf[2:]
	k := strings.IndexByte(body, 's')
	if k <= 0 || k >= len(body)-1 {
		return false, 0, 0, false
	}
	level, err1 := strconv.Atoi(body[:k])
	slot, err2 := strconv.Atoi(body[k+1:])
	if err1 != nil || err2 != nil {
		return false, 0, 0, false
	}
	return captured, level, slot, true
}

func resolveCaptureCellTarget(name string, f *abc.File, c *abc.Class, m *abc.Method,
	instance bool, globals map[string]bool, getGraph func() *lambdaCodeGraph,
	getClosure func() *closureGraph, bound map[string]bool) string {
	if isReceiverCaptureAlias(name) {
		if instance {
			return "this"
		}
		return ""
	}
	if strings.HasPrefix(name, "$capture_value_l") {
		captured, level, slot, ok := parseCaptureAliasKey(name)
		if !ok || !captured {
			return ""
		}
		chain := captureChainFor(getClosure(), m)
		if chain == nil || level < 0 || level >= len(chain.levels) {
			return ""
		}
		raw := chain.levels[level][slot]
		if raw == "this" || raw == "a2" {
			if instance {
				return "this"
			}
			return ""
		}
		if chain.isGeneric(level, slot) || chain.isWeak(level, slot) || lexGenericTempName(raw) {
			return ""
		}
		if usableCaptureBindingName(raw) && !bound[raw] {
			return raw
		}
		return ""
	}
	src, ok := decodeCaptureAlias(name)
	if !ok {
		return ""
	}
	if !usableCaptureBindingName(src) || bound[src] {
		return ""
	}
	captured, level, slot, keyOK := parseCaptureAliasKey(name)
	if keyOK && captured {
		chain := captureChainFor(getClosure(), m)
		if chain != nil && level >= 0 && level < len(chain.levels) {
			// The closure graph, not a possibly crossed hole guard, is the
			// authority for which captured slot an alias stands for. In
			// particular a receiver slot captured from the enclosing method
			// must render as this instead of a colliding module name.
			raw := chain.levels[level][slot]
			if raw == "this" || raw == "a2" {
				if instance {
					return "this"
				}
				return ""
			}
			if raw != "" && raw != src && !chain.isGeneric(level, slot) && !chain.isWeak(level, slot) &&
				usableCaptureBindingName(raw) && !bound[raw] {
				return raw
			}
		}
	}
	if globals[src] {
		return src
	}
	if !keyOK || !captured {
		return ""
	}
	chain := captureChainFor(getClosure(), m)
	if chain == nil || level < 0 || level >= len(chain.levels) {
		return ""
	}
	if chain.levels[level][slot] != src || chain.isGeneric(level, slot) || chain.isWeak(level, slot) {
		return ""
	}
	_ = f
	_ = c
	return src
}

// groupClosureGraph returns the shared class-wide closure graph, matching the
// graph used while decompiling methods so capture slots agree on both sides.
func groupClosureGraph(f *abc.File, c *abc.Class) *closureGraph {
	if f == nil || c == nil {
		return nil
	}
	v, _ := classGraphCache.LoadOrStore(c, &classGraphEntry{})
	e := v.(*classGraphEntry)
	e.once.Do(func() { e.graph = buildClosureGraph(f, c) })
	return e.graph
}

func captureChainFor(g *closureGraph, m *abc.Method) *lexCaptureChain {
	if g == nil || m == nil || m.ID == 0 {
		return nil
	}
	return g.captures[m.ID]
}

// mapLexCellAliases resolves top-level compiler $lex cells that are defined
// exactly once from an enclosing argument/local (or the hidden receiver a2 in
// an instance context). Unknown or mutated cells stay fail-closed.
func mapLexCellAliases(stmts []Stmt, m *abc.Method, instance bool, bound map[string]bool) (map[string]string, map[string]bool) {
	decls := map[string]bool{}
	defs := map[string]int{}
	topAssign := map[string]Expr{}
	for _, s := range stmts {
		switch x := s.(type) {
		case *Let:
			if x.Decl && x.Value == nil && strings.HasPrefix(x.Name, "$lex") {
				decls[x.Name] = true
			}
		case *Assign:
			if v, ok := x.Target.(*Var); ok && strings.HasPrefix(v.Name, "$lex") {
				topAssign[v.Name] = x.Value
			}
		}
	}
	forEachStmt(stmts, func(s Stmt) {
		switch x := s.(type) {
		case *Let:
			if strings.HasPrefix(x.Name, "$lex") && !(x.Decl && x.Value == nil) {
				defs[x.Name]++
			}
		case *Assign:
			if v, ok := x.Target.(*Var); ok && strings.HasPrefix(v.Name, "$lex") {
				defs[v.Name]++
			}
		}
	})
	renames := map[string]string{}
	drop := map[string]bool{}
	for name := range decls {
		if defs[name] != 1 {
			continue
		}
		rhs, ok := topAssign[name].(*Var)
		if !ok || rhs.Name == "" {
			continue
		}
		target := ""
		switch {
		case rhs.Name == "this" && instance:
			target = "this"
		case rhs.Name == "a2":
			if instance {
				target = "this"
			}
		case isArgVarName(rhs.Name):
			if m != nil && m.Code != nil {
				i, ok := argIndex(rhs.Name, int(m.Code.NumArgs))
				hidden := hiddenArgCount(m, int(m.Code.NumArgs))
				if ok && i >= hidden {
					target = rhs.Name
				}
			}
		case bound[rhs.Name] && usableCaptureBindingName(rhs.Name):
			target = rhs.Name
		}
		if target == "" || target == name {
			continue
		}
		renames[name] = target
		drop[name] = true
	}
	return renames, drop
}

func dropLexCellInits(stmts []Stmt, drop map[string]bool) []Stmt {
	if len(drop) == 0 || len(stmts) == 0 {
		return stmts
	}
	out := make([]Stmt, 0, len(stmts))
	for _, s := range stmts {
		switch x := s.(type) {
		case *Let:
			if x.Decl && x.Value == nil && drop[x.Name] {
				continue
			}
		case *Assign:
			if v, ok := x.Target.(*Var); ok && drop[v.Name] {
				continue
			}
		}
		out = append(out, s)
	}
	return out
}
