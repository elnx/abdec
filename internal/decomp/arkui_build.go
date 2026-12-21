package decomp

import (
	"fmt"
	"maps"
	"slices"
	"sort"
	"strconv"
	"strings"

	"github.com/elnx/abdec/internal/abc"
)

// arkui_build.go reconstructs a source-like ArkUI build() method from the
// compiler-generated initialRender method and its builder lambdas.
//
// The ArkTS frontend lowers
//
//	Column() {
//	  Text("x").fontSize(20)
//	}.width("100%")
//
// into an initialRender method that calls observeComponentCreation2 with one
// lambda per component, and lambdas that issue imperative create/attribute
// calls:
//
//	Column.create();
//	Column.width("100%");
//	Text.create("x");
//	Text.fontSize(20);
//	Text.pop();
//	Column.pop();
//
// Reconstruction is partial and preserves source order: recognized component
// trees are emitted as builder chains while unrecognized statements or
// lambdas remain as raw statements at their original position/scope. When a
// component class has an initialRender, a build() method is always emitted
// instead of leaving the compiler-lowered initialRender body in the output.

type arkuiBuildAttr struct {
	Name string
	Args []Expr
}

type arkuiBuildNode struct {
	Name     string
	Args     []Expr
	Attrs    []arkuiBuildAttr
	Children []*arkuiBuildNode

	// Raw holds an unrecognized statement (or statement list) preserved in
	// place. RawBefore/RawAfter preserve side-effect statements found in a
	// component builder lambda before/after the recognized create/attributes.
	Raw       []Stmt
	RawBefore []Stmt
	RawAfter  []Stmt

	// If nodes render as an ArkUI conditional block: IfCond is the source
	// condition and IfThen/IfElse hold the lowered branch children.
	IfCond Expr
	IfThen []*arkuiBuildNode
	IfElse []*arkuiBuildNode

	// ForEach nodes render as ForEach(arr, itemLambda, keyLambda). Children
	// hold the item builder's component tree.
	ForEachArr    Expr
	ForEachParams []string
	ForEachKey    Expr
	ForEachKeyPar []string

	// skip marks a compiler helper local declaration that was consumed by
	// the reconstructed component tree and must not be emitted.
	skip bool
}

// arkuiLambdaRef identifies a builder/branch callback either as an ABC method
// or as an already-reconstructed inline arrow expression.
type arkuiLambdaRef struct {
	method *abc.Method
	arrow  *Arrow
	local  *arkuiLocalBinding
}

func (r arkuiLambdaRef) valid() bool {
	return r.method != nil || r.arrow != nil
}

// arkuiLocalBinding tracks a local-arrow binding declared in a parsed
// statement sequence. Declaration statements are preserved unless the
// reconstructed tree consumes the binding.
type arkuiLocalBinding struct {
	ref       arkuiLambdaRef
	declNodes []*arkuiBuildNode
}

type arkuiBuildResult struct {
	Roots          []*arkuiBuildNode
	InitialRender  *abc.Method
	BuilderLambdas map[*abc.Method]bool
}

type arkuiBuildCtx struct {
	f      *abc.File
	cache  *methodCache
	byName map[string]*abc.Method
	recv   map[string]bool
	result *arkuiBuildResult

	// itemBuilder is the enclosing ForEach item generator while its subtree
	// is parsed; itemArgNames maps its argument registers to reconstructed
	// parameter names so nested builder lambdas can replace capture aliases
	// with the rendered ForEach parameters.
	itemBuilder  *abc.Method
	itemArgNames map[int]string

	// keepCaptureDecls preserves uninitialized $capture_ declarations in a
	// builder method/function preamble instead of treating them as compiler
	// scaffolding, because user preamble statements may still read them.
	keepCaptureDecls bool

	// bindings maps lexical environment slots of enclosing rendered builder
	// scopes to the identifier emitted for them in the reconstructed tree.
	// Nested builder lambdas use it to resolve capture aliases to an existing
	// binding instead of redeclaring an uninitialized placeholder.
	bindings map[lexOwnSlotKey]string
	// boundNames tracks identifiers already bound by enclosing rendered builder
	// scopes so nested ForEach item builders avoid shadowing a captured name.
	boundNames map[string]bool
}

// arkuiAugmentClassInfo extends arkuiClassInfoFor with an initialRender-based
// check for module class-group views whose superclass is recovered from
// defineclasswithbuffer rather than Class.SuperID. A ViewPU/ViewV2 subclass with
// initialRender is a component even when its only build body is a call to a
// @Builder method.
func arkuiAugmentClassInfo(f *abc.File, c *abc.Class, info arkuiClassInfo, cache *methodCache) arkuiClassInfo {
	if f == nil || c == nil || info.Struct || c.AccessFlags&accessAbstract != 0 {
		return info
	}
	if isModuleRecordClass(f, c) {
		return info
	}
	names := classMethodNamesCached(f, c)
	hasInitial := false
	hasEntry := false
	for m, n := range names.byPtr {
		if m == nil {
			continue
		}
		switch {
		case arkuiMethodIsInitialRender(n):
			hasInitial = true
		case n == arkuiEntryMarkerMethod:
			hasEntry = true
		}
	}
	if !hasInitial {
		return info
	}
	base := info.Base
	if base == "" {
		base = classSuperclassName(f, c, cache)
	}
	switch base {
	case "ViewPU", "View", "ViewV2":
	default:
		return info
	}
	info.Base = base
	info.Component = true
	info.Struct = true
	if base == "ViewV2" {
		info.ComponentV2 = true
	}
	if hasEntry {
		info.Entry = true
	}
	return info
}

func (ctx *arkuiBuildCtx) mark(m *abc.Method) {
	if ctx != nil && m != nil && ctx.result != nil {
		ctx.result.BuilderLambdas[m] = true
	}
}

func (ctx *arkuiBuildCtx) markRef(ref arkuiLambdaRef) {
	if ctx == nil {
		return
	}
	if ref.method != nil {
		ctx.mark(ref.method)
	}
	if ref.local != nil {
		for _, n := range ref.local.declNodes {
			if n != nil {
				n.skip = true
			}
		}
		if ref.arrow != nil {
			ref.local.ref = arkuiLambdaRef{arrow: ref.arrow}
		}
	}
}

func (ctx *arkuiBuildCtx) lambdaStmts(ref arkuiLambdaRef) ([]Stmt, bodyRewrite, bool) {
	if ctx == nil || !ref.valid() {
		return nil, bodyRewrite{}, false
	}
	if ref.method != nil {
		return ctx.builderStmts(ref.method)
	}
	if ref.arrow.Result != nil {
		return []Stmt{&Return{Value: ref.arrow.Result}}, bodyRewrite{}, true
	}
	stmts := append([]Stmt(nil), ref.arrow.Body...)
	if renames := captureReceiverRenames(stmts, ctx.recv); len(renames) > 0 {
		stmts = renameStmts(stmts, renames)
	}
	return stmts, bodyRewrite{}, true
}

// callableFromExpr resolves a callback expression to an ABC method or inline
// arrow, honoring local-arrow bindings first.
func (ctx *arkuiBuildCtx) callableFromExpr(e Expr, locals map[string]*arkuiLocalBinding) (arkuiLambdaRef, bool) {
	if ctx == nil {
		return arkuiLambdaRef{}, false
	}
	switch x := e.(type) {
	case *Var:
		if b := locals[x.Name]; b != nil {
			ref := b.ref
			ref.local = b
			return ref, true
		}
		if m := ctx.byName[x.Name]; m != nil && m != ctx.result.InitialRender {
			return arkuiLambdaRef{method: m}, true
		}
	case *Arrow:
		return arkuiLambdaRef{arrow: x}, true
	}
	return arkuiLambdaRef{}, false
}

// localCallableForStmt recognizes compiler-reconstructed local arrow bindings
// and alias assignments inside a statement sequence.
func (ctx *arkuiBuildCtx) localCallableForStmt(st Stmt, locals map[string]*arkuiLocalBinding) (declName string, aliasName string, ref arkuiLambdaRef, ok bool) {
	switch s := st.(type) {
	case *Let:
		if !s.Decl || s.Value == nil {
			return "", "", arkuiLambdaRef{}, false
		}
		switch v := s.Value.(type) {
		case *Arrow:
			return s.Name, "", arkuiLambdaRef{arrow: v}, true
		case *Var:
			if b := locals[v.Name]; b != nil {
				return s.Name, "", b.ref, true
			}
			if m := ctx.byName[v.Name]; m != nil && m != ctx.result.InitialRender {
				return s.Name, "", arkuiLambdaRef{method: m}, true
			}
		}
	case *Assign:
		t, ok := s.Target.(*Var)
		if !ok {
			return "", "", arkuiLambdaRef{}, false
		}
		switch v := s.Value.(type) {
		case *Var:
			if b := locals[v.Name]; b != nil {
				return "", t.Name, b.ref, true
			}
			if m := ctx.byName[v.Name]; m != nil && m != ctx.result.InitialRender {
				return "", t.Name, arkuiLambdaRef{method: m}, true
			}
		case *Arrow:
			return "", t.Name, arkuiLambdaRef{arrow: v}, true
		}
	}
	return "", "", arkuiLambdaRef{}, false
}

func addArkUIBuildNode(roots *[]*arkuiBuildNode, stack []*arkuiBuildNode, node *arkuiBuildNode) {
	if node == nil {
		return
	}
	if len(stack) > 0 {
		parent := stack[len(stack)-1]
		parent.Children = append(parent.Children, node)
		return
	}
	*roots = append(*roots, node)
}

func addArkUIRawStmt(roots *[]*arkuiBuildNode, stack []*arkuiBuildNode, st Stmt) *arkuiBuildNode {
	n := &arkuiBuildNode{Raw: []Stmt{st}}
	addArkUIBuildNode(roots, stack, n)
	return n
}

type arkuiPagePlan struct {
	build         *arkuiBuildResult
	skip          map[*abc.Method]bool
	ctorFilter    map[*abc.Method]bool
	builderBodies map[*abc.Method]*arkuiBuilderBody
	suppressMain  bool
}

// arkuiBuilderBody is a recovered component tree for one ArkUI builder method
// or top-level builder function. Preamble and unrecognized statements remain
// as raw nodes in root order, so only the component stream is rewritten.
type arkuiBuilderBody struct {
	Roots []*arkuiBuildNode
	// Builder records compiler-emitted component-stream evidence for an
	// inferred @Builder method decorator. It is never set from names alone.
	Builder bool
}

// renderedStmtsFor applies the same source-level receiver/argument rewrite that
// renderMethodBody uses, without argument binding or local declarations. It is
// used to parse method bodies consistently with their rendered form.
func renderedStmtsFor(f *abc.File, m *abc.Method, cache *methodCache) ([]Stmt, bodyRewrite, bool) {
	if m == nil || cache == nil {
		return nil, bodyRewrite{}, false
	}
	e := cache.get(f, m)
	if e == nil || e.err != nil || e.res == nil {
		return nil, bodyRewrite{}, false
	}
	w := planBodyRewrite(m, e.res)
	base := e.res.Stmts
	if len(w.aliases) > 0 {
		base = dropReceiverAliasStmts(base, w.aliases)
	}
	return renameStmts(base, w.renames), w, true
}

// builderStmts renders a builder-lambda body for the ArkUI page parser with
// receiver aliases rewritten to this and captured item-builder slots rewritten
// to the enclosing ForEach parameter names.
func (ctx *arkuiBuildCtx) builderStmts(m *abc.Method) ([]Stmt, bodyRewrite, bool) {
	stmts, w, ok := renderedStmtsFor(ctx.f, m, ctx.cache)
	if !ok {
		return nil, w, false
	}
	renames := map[string]string{}
	if r := ctx.itemCaptureRenames(m); len(r) > 0 {
		maps.Copy(renames, r)
	}
	if r := ctx.captureBindingRenames(m, stmts); len(r) > 0 {
		maps.Copy(renames, r)
	}
	if len(renames) > 0 {
		stmts = applyCaptureBindingRenames(stmts, renames)
	}
	if renames := captureReceiverRenames(stmts, ctx.recv); len(renames) > 0 {
		stmts = renameStmts(stmts, renames)
	}
	return stmts, w, true
}

func arkuiBuilderArgNames(m *abc.Method) (map[int]string, []string) {
	args := map[int]string{}
	var order []string
	if m == nil || m.Code == nil {
		return args, order
	}
	n := int(m.Code.NumArgs)
	hidden := hiddenArgCount(m, n)
	count := max(n-hidden, 0)
	debugNames := arkuiDebugRegisterNames(m)
	used := map[string]bool{}
	for i := range count {
		argIdx := hidden + i
		name := debugNames[argIdx]
		if name == "" || !validIdent(name) || isReservedWord(name) || used[name] {
			switch i {
			case 0:
				name = "item"
			case 1:
				name = "index"
			default:
				name = "arg" + strconv.Itoa(i)
			}
			for used[name] {
				name += "_"
			}
		}
		used[name] = true
		args[argIdx] = name
		order = append(order, name)
	}
	return args, order
}

func (ctx *arkuiBuildCtx) itemCaptureRenames(lm *abc.Method) map[string]string {
	if ctx == nil || ctx.f == nil || ctx.itemBuilder == nil || lm == nil || lm == ctx.itemBuilder || lm.Code == nil {
		return nil
	}
	graph := methodClosureGraph(ctx.f, lm)
	if graph == nil {
		return nil
	}
	chain := graph.captures[lm.ID]
	if chain == nil {
		return nil
	}
	itemGraph := methodClosureGraph(ctx.f, ctx.itemBuilder)
	if itemGraph == nil {
		return nil
	}
	legacy := methodHasCapturedOwnLocals(ctx.f, ctx.itemBuilder)
	out := map[string]string{}
	for level := range chain.levels {
		if level >= len(chain.origins) {
			continue
		}
		origin := chain.origins[level]
		if !origin.valid || origin.method != ctx.itemBuilder.ID {
			continue
		}
		envIdx := origin.env
		if legacy {
			envIdx++
		}
		for slot := range chain.levels[level] {
			key := lexOwnSlotKey{method: origin.method, off: origin.off, slot: slot}
			target := ""
			if arg, ok := itemGraph.slotArgs[key]; ok && !itemGraph.slotArgBad[key] {
				target = ctx.itemArgNames[arg]
			}
			raw := chain.levels[level][slot]
			if target == "" && raw != "" && !chain.isGeneric(level, slot) && lexSourceName(raw) && raw != "this" && !strings.HasPrefix(raw, "$") {
				target = raw
			}
			if target == "" {
				continue
			}
			add := func(candidate string) {
				if candidate != "" && candidate != target {
					out[candidate] = target
				}
			}
			if lexSourceName(raw) && raw != "this" && raw != "args" && raw != "arguments" && !strings.HasPrefix(raw, "$") {
				add(lexAliasBase(raw, lexAliasKey{captured: true, level: level, slot: slot}))
				add(lexAliasBase(raw, lexAliasKey{env: envIdx, slot: slot}))
			} else if chain.seenAt(level, slot) {
				add(fmt.Sprintf("$capture_value_l%ds%d", level, slot))
				add(fmt.Sprintf("$capture_value_e%ds%d", envIdx, slot))
			}
		}
	}
	if len(out) == 0 {
		return nil
	}
	return out
}

// arkuiRenderedArgNames maps each visible argument register of m to the
// identifier emitted in its rendered signature for rewrite w.
func arkuiRenderedArgNames(m *abc.Method, w bodyRewrite) map[int]string {
	out := map[int]string{}
	if m == nil || m.Code == nil {
		return out
	}
	n := int(m.Code.NumArgs)
	hidden := hiddenArgCount(m, n)
	for argIdx := hidden; argIdx < n; argIdx++ {
		i := argIdx - hidden
		name := ""
		if w.realParams && i >= 0 && i < len(w.params) {
			name = w.params[i].name
		}
		if name == "" {
			if renamed, ok := w.renames[argVarName(argIdx)]; ok && renamed != "" {
				name = renamed
			}
		}
		if name == "" {
			name = argVarName(argIdx)
		}
		if name == "" || name == "this" || !validIdent(name) {
			continue
		}
		out[argIdx] = name
	}
	return out
}

// arkuiSlotArgBindings returns the rendered names of the argument-backed
// lexical slots defined by m. Nested closures can then replace their capture
// aliases with the binding visible in the reconstructed builder tree.
func arkuiSlotArgBindings(f *abc.File, m *abc.Method, argNames map[int]string) map[lexOwnSlotKey]string {
	out := map[lexOwnSlotKey]string{}
	if f == nil || m == nil || len(argNames) == 0 {
		return out
	}
	graph := methodClosureGraph(f, m)
	if graph == nil {
		return out
	}
	for key, arg := range graph.slotArgs {
		if key.method != m.ID || graph.slotArgBad[key] {
			continue
		}
		name := argNames[arg]
		if name == "" || name == "this" || strings.HasPrefix(name, "$") {
			continue
		}
		out[key] = name
	}
	return out
}

// installBuilderMethodBindings records the rendered argument names of a
// recovered builder method so nested builder lambdas can resolve lexical
// captures to those parameters instead of declaring dangling placeholders.
func (ctx *arkuiBuildCtx) installBuilderMethodBindings(m *abc.Method, w bodyRewrite, stmts []Stmt) {
	if ctx == nil || ctx.f == nil || m == nil {
		return
	}
	argNames := arkuiRenderedArgNames(m, w)
	// A variadic-rendered top-level builder function also binds the hidden
	// receiver/argument registers it references in its prologue
	// (`let a2 = args[2]`). Captured slots backed by those registers must
	// resolve to the same rendered names.
	if !w.realParams && m.Code != nil {
		n := int(m.Code.NumArgs)
		read := referencedNames(stmts)
		for i := range n {
			if i == w.skipArg {
				continue
			}
			if _, exists := argNames[i]; exists {
				continue
			}
			name := argVarName(i)
			if renamed, ok := w.renames[argVarName(i)]; ok && renamed != "" {
				name = renamed
			}
			if name == "" || name == "this" || !validIdent(name) || !read[name] {
				continue
			}
			argNames[i] = name
		}
	}
	if len(argNames) == 0 {
		return
	}
	for key, name := range arkuiSlotArgBindings(ctx.f, m, argNames) {
		if ctx.bindings == nil {
			ctx.bindings = map[lexOwnSlotKey]string{}
		}
		ctx.bindings[key] = name
	}
	if ctx.boundNames == nil {
		ctx.boundNames = map[string]bool{}
	}
	for _, name := range argNames {
		ctx.boundNames[name] = true
	}
}

func captureAssignedNames(stmts []Stmt) map[string]bool {
	out := map[string]bool{}
	for _, st := range stmts {
		a, ok := st.(*Assign)
		if !ok {
			continue
		}
		if v, ok := a.Target.(*Var); ok && v.Name != "" {
			out[v.Name] = true
		}
	}
	return out
}

func captureLocalBoundNames(stmts []Stmt) map[string]bool {
	out := map[string]bool{}
	for _, st := range stmts {
		switch s := st.(type) {
		case *Let:
			if s.Decl && s.Value == nil && strings.HasPrefix(s.Name, "$capture_") {
				continue
			}
			if s.Name != "" && !strings.HasPrefix(s.Name, "$") {
				out[s.Name] = true
			}
		case *Assign:
			if v, ok := s.Target.(*Var); ok && v.Name != "" && !strings.HasPrefix(v.Name, "$") {
				out[v.Name] = true
			}
		}
	}
	return out
}

// captureBindingRenames resolves a builder lambda's capture aliases to the
// rendered identifiers recorded for enclosing builder scopes. It handles both
// explicit $capture_* aliases and bare register-like names that the IR left as
// the nearest frame's capture spelling.
func (ctx *arkuiBuildCtx) captureBindingRenames(lm *abc.Method, stmts []Stmt) map[string]string {
	if ctx == nil || ctx.f == nil || lm == nil || lm.Code == nil || len(ctx.bindings) == 0 {
		return nil
	}
	graph := methodClosureGraph(ctx.f, lm)
	if graph == nil {
		return nil
	}
	chain := graph.captures[lm.ID]
	if chain == nil {
		return nil
	}
	assigned := captureAssignedNames(stmts)
	localBound := captureLocalBoundNames(stmts)
	legacyCache := map[uint32]bool{}
	legacyOf := func(om *abc.Method) bool {
		if om == nil {
			return false
		}
		if v, ok := legacyCache[om.ID]; ok {
			return v
		}
		v := methodHasCapturedOwnLocals(ctx.f, om)
		legacyCache[om.ID] = v
		return v
	}
	out := map[string]string{}
	bare := map[string]string{}
	for level := range chain.levels {
		if level >= len(chain.origins) {
			continue
		}
		origin := chain.origins[level]
		if !origin.valid {
			continue
		}
		envIdx := origin.env
		if legacyOf(ctx.f.MethodAt(origin.method)) {
			envIdx++
		}
		for slot, raw := range chain.levels[level] {
			key := lexOwnSlotKey{method: origin.method, off: origin.off, slot: slot}
			target := ctx.bindings[key]
			if target == "" || target == "this" || strings.HasPrefix(target, "$") {
				continue
			}
			addAlias := func(candidate string) {
				if candidate == "" || candidate == target || assigned[candidate] {
					return
				}
				out[candidate] = target
			}
			if lexSourceName(raw) && raw != "this" && raw != "args" && raw != "arguments" && !strings.HasPrefix(raw, "$") {
				addAlias(lexAliasBase(raw, lexAliasKey{captured: true, level: level, slot: slot}))
				addAlias(lexAliasBase(raw, lexAliasKey{env: envIdx, slot: slot}))
				if raw != target && !assigned[raw] && !localBound[raw] && !isReservedWord(raw) {
					if _, exists := bare[raw]; !exists {
						bare[raw] = target
					}
				}
			} else if chain.seenAt(level, slot) {
				addAlias(fmt.Sprintf("$capture_value_l%ds%d", level, slot))
				addAlias(fmt.Sprintf("$capture_value_e%ds%d", envIdx, slot))
			}
		}
	}
	for name, target := range bare {
		if name != "" && target != "" && name != target && out[name] == "" {
			out[name] = target
		}
	}
	if len(out) == 0 {
		return nil
	}
	return out
}

// applyCaptureBindingRenames removes declaration-only capture placeholders that
// now refer to an enclosing rendered binding and rewrites their reads.
func applyCaptureBindingRenames(stmts []Stmt, renames map[string]string) []Stmt {
	if len(renames) == 0 || len(stmts) == 0 {
		return stmts
	}
	assigned := captureAssignedNames(stmts)
	drop := false
	for _, st := range stmts {
		l, ok := st.(*Let)
		if !ok || !l.Decl || l.Value != nil || !strings.HasPrefix(l.Name, "$capture_") {
			continue
		}
		if target := renames[l.Name]; target != "" && target != l.Name && !assigned[l.Name] {
			drop = true
			break
		}
	}
	if drop {
		filtered := make([]Stmt, 0, len(stmts))
		for _, st := range stmts {
			if l, ok := st.(*Let); ok && l.Decl && l.Value == nil && strings.HasPrefix(l.Name, "$capture_") {
				if target := renames[l.Name]; target != "" && target != l.Name && !assigned[l.Name] {
					continue
				}
			}
			filtered = append(filtered, st)
		}
		stmts = filtered
	}
	return renameStmts(stmts, renames)
}

// arkuiGeneratedMethodSuffix parses a compiler duplicate-numbered method name
// such as initialRender_2 for base "initialRender".
func arkuiGeneratedMethodSuffix(base, name string) (int, bool) {
	rest, ok := strings.CutPrefix(name, base+"_")
	if !ok || rest == "" {
		return 0, false
	}
	for i := range len(rest) {
		if rest[i] < '0' || rest[i] > '9' {
			return 0, false
		}
	}
	n, err := strconv.Atoi(rest)
	if err != nil || n <= 0 {
		return 0, false
	}
	return n, true
}

func arkuiMethodIsInitialRender(name string) bool {
	if name == "initialRender" {
		return true
	}
	_, ok := arkuiGeneratedMethodSuffix("initialRender", name)
	return ok
}

func arkuiProtoWiringValueNameMatch(target, value string) bool {
	if target == "" || value == "" {
		return false
	}
	if value == target {
		return true
	}
	_, ok := arkuiGeneratedMethodSuffix(target, value)
	return ok
}

// arkuiFindInitialRenderMethod picks the initialRender builder method for a
// rendered class view, accepting a compiler duplicate-numbered name when the
// base-name method was not emitted into this view.
func arkuiFindInitialRenderMethod(byName map[string]*abc.Method) *abc.Method {
	if m := byName["initialRender"]; m != nil {
		return m
	}
	var best *abc.Method
	bestSuffix := 0
	for name, m := range byName {
		if m == nil {
			continue
		}
		n, ok := arkuiGeneratedMethodSuffix("initialRender", name)
		if !ok {
			continue
		}
		if best == nil || n < bestSuffix || (n == bestSuffix && methodNameIndexOrder(m, best)) {
			best = m
			bestSuffix = n
		}
	}
	return best
}

func methodNameIndexOrder(m, old *abc.Method) bool {
	if m.ID != old.ID {
		if m.ID == 0 {
			return false
		}
		if old.ID == 0 {
			return true
		}
		return m.ID < old.ID
	}
	return m.Name < old.Name
}

// methodNameIndex maps rendered method names to their defining method for one
// rendered class view. Module record layouts use separate top-level and
// per-group duplicate-name namespaces, so a top-level lambda and a group method
// can render under the same name. Resolving through c.Methods keeps the lookup
// scoped to the class view being rendered and removes map-iteration
// nondeterminism; record order is the tie-breaker when a view still contains
// duplicate rendered names. Without a view, methods are ordered by method ID.
func methodNameIndex(c *abc.Class, names methodNames) map[string]*abc.Method {
	idx := make(map[string]*abc.Method, len(names.byPtr))
	add := func(m *abc.Method, name string) {
		if m == nil || name == "" {
			return
		}
		if _, exists := idx[name]; !exists {
			idx[name] = m
		}
	}
	if c != nil && len(c.Methods) > 0 {
		for _, m := range c.Methods {
			if m == nil {
				continue
			}
			if name, ok := names.byPtr[m]; ok {
				add(m, name)
				continue
			}
			if name, ok := names.lookup(m); ok {
				add(m, name)
			}
		}
		return idx
	}
	methods := make([]*abc.Method, 0, len(names.byPtr))
	for m := range names.byPtr {
		if m != nil {
			methods = append(methods, m)
		}
	}
	sort.SliceStable(methods, func(i, j int) bool {
		if methods[i].ID != methods[j].ID {
			return methods[i].ID < methods[j].ID
		}
		return methods[i].Name < methods[j].Name
	})
	for _, m := range methods {
		add(m, names.byPtr[m])
	}
	return idx
}

func receiverArgTokens(w bodyRewrite, raw []Stmt) map[string]bool {
	out := map[string]bool{}
	for k, v := range w.renames {
		if v == "this" && isArgVarName(k) {
			out[k] = true
		}
	}
	for alias := range w.aliases {
		if tok := captureArgToken(alias); tok != "" {
			out[tok] = true
		}
	}
	if len(out) == 0 {
		// Fall back to the receiver spelling visible in the unrerewritten body.
		for _, s := range raw {
			es, ok := s.(*ExprStmt)
			if !ok {
				continue
			}
			call, ok := es.Value.(*Call)
			if !ok {
				continue
			}
			prop, ok := call.Callee.(*Prop)
			if !ok {
				continue
			}
			if v, ok := prop.Obj.(*Var); ok {
				if isArgVarName(v.Name) {
					out[v.Name] = true
				} else if tok := captureArgToken(v.Name); tok != "" {
					out[tok] = true
				}
			}
			break
		}
	}
	return out
}

func isArgVarName(s string) bool {
	if len(s) < 2 || s[0] != 'a' {
		return false
	}
	for i := 1; i < len(s); i++ {
		if s[i] < '0' || s[i] > '9' {
			return false
		}
	}
	return true
}

func captureArgToken(name string) string {
	const prefix = "$capture_"
	if !strings.HasPrefix(name, prefix) {
		return ""
	}
	rest := name[len(prefix):]
	if k := strings.IndexByte(rest, '_'); k >= 0 {
		rest = rest[:k]
	}
	if isArgVarName(rest) {
		return rest
	}
	return ""
}

// captureReceiverRenames maps lexical capture cells that hold the enclosing
// method's receiver argument back to this. The ArkTS compiler names those
// cells $capture_a2 (sometimes with a lexical suffix) in nested lambdas.
func captureReceiverRenames(stmts []Stmt, recv map[string]bool) map[string]string {
	if len(recv) == 0 {
		return nil
	}
	renames := map[string]string{}
	for name := range referencedNames(stmts) {
		if name == "$capture_this" {
			renames[name] = "this"
			continue
		}
		const prefix = "$capture_"
		if !strings.HasPrefix(name, prefix) {
			continue
		}
		rest := name[len(prefix):]
		for tok := range recv {
			if rest == tok || strings.HasPrefix(rest, tok+"_") {
				renames[name] = "this"
				break
			}
		}
	}
	if len(renames) == 0 {
		return nil
	}
	return renames
}

// markArkUIComponentBuilders adds the initialRender and component-builder
// lambdas of every ArkUI struct class group in c to out. Module records keep
// top-level helper lambdas in the same method table as class-group methods, so
// names must be resolved in the class group's own namespace; otherwise a
// top-level helper can shadow a builder lambda with the same rendered name.
func markArkUIComponentBuilders(f *abc.File, c *abc.Class, cache *methodCache, out map[*abc.Method]bool) {
	if f == nil || c == nil || cache == nil || out == nil {
		return
	}
	mark := func(result *arkuiBuildResult) {
		if result == nil {
			return
		}
		out[result.InitialRender] = true
		for m := range result.BuilderLambdas {
			out[m] = true
		}
	}
	layout := classLayoutBase(f, c)
	if layout.failSafe || layout.record == nil {
		info := arkuiAugmentClassInfo(f, c, arkuiClassInfoFor(f, c), cache)
		if !info.Struct {
			return
		}
		mark(reconstructArkUIBuild(f, c, classMethodNamesCached(f, c), cache))
		return
	}
	for i := range layout.groups {
		g := &layout.groups[i]
		if g == nil || g.name == "" {
			continue
		}
		view := *c
		view.Name = g.name
		view.Methods = g.methods
		info := arkuiAugmentClassInfo(f, &view, arkuiClassInfoFor(f, &view), cache)
		if !info.Struct {
			continue
		}
		mark(reconstructArkUIBuild(f, &view, classMethodNamesCached(f, &view), cache))
	}
}

func reconstructArkUIBuild(f *abc.File, c *abc.Class, names methodNames, cache *methodCache) *arkuiBuildResult {
	if f == nil || c == nil || cache == nil {
		return nil
	}
	byName := methodNameIndex(c, names)
	initial := arkuiFindInitialRenderMethod(byName)
	if initial == nil {
		return nil
	}
	if byName["build"] != nil && byName["build"] != initial {
		return nil
	}
	e := cache.get(f, initial)
	if e == nil || e.err != nil || e.res == nil {
		return nil
	}
	raw := e.res.Stmts
	stmts, w, ok := renderedStmtsFor(f, initial, cache)
	if !ok {
		return nil
	}
	recv := receiverArgTokens(w, raw)
	res := &arkuiBuildResult{
		InitialRender:  initial,
		BuilderLambdas: map[*abc.Method]bool{},
	}
	ctx := &arkuiBuildCtx{
		f:      f,
		cache:  cache,
		byName: byName,
		recv:   recv,
		result: res,
	}
	roots, _ := parseArkUISequence(ctx, stmts, "", nil)
	res.Roots = roots
	return res
}

// reconstructArkUIBuilderMethods recovers component streams in @Builder-style
// methods of an ArkUI struct. initialRender/build are handled separately; user
// methods with compiler-emitted observeComponentCreation2 statements are
// parsed with the same sequence parser, preserving preamble declarations and
// unrecognized statements in place.
func reconstructArkUIBuilderMethods(f *abc.File, c *abc.Class, names methodNames, cache *methodCache, build *arkuiBuildResult) map[*abc.Method]*arkuiBuilderBody {
	if f == nil || c == nil || cache == nil || build == nil {
		return nil
	}
	byName := methodNameIndex(c, names)
	var out map[*abc.Method]*arkuiBuilderBody
	for _, m := range c.Methods {
		if m == nil || m.Code == nil || build.BuilderLambdas[m] {
			continue
		}
		mn, ok := names.byPtr[m]
		if !ok || !arkuiBuilderMethodNameEligible(m, mn, build) {
			continue
		}
		body, ok := parseArkUIBuilderMethodBody(f, cache, byName, build, m)
		if !ok {
			continue
		}
		body.Builder = true
		if out == nil {
			out = map[*abc.Method]*arkuiBuilderBody{}
		}
		out[m] = body
	}
	return out
}

func arkuiBuilderMethodNameEligible(m *abc.Method, mn string, build *arkuiBuildResult) bool {
	if m == nil || mn == "" || strings.HasPrefix(mn, "$") {
		return false
	}
	if build != nil && m == build.InitialRender {
		return false
	}
	if mn == "build" || mn == "initialRender" || mn == "constructor" || m.IsConstructor() {
		return false
	}
	switch mn {
	case "rerender", arkuiEntryMarkerMethod, arkuiV2ResetMethod:
		return false
	}
	return true
}

func parseArkUIBuilderMethodBody(f *abc.File, cache *methodCache, byName map[string]*abc.Method, result *arkuiBuildResult, m *abc.Method) (*arkuiBuilderBody, bool) {
	if f == nil || cache == nil || m == nil || m.Code == nil {
		return nil, false
	}
	e := cache.get(f, m)
	if e == nil || e.err != nil || e.res == nil {
		return nil, false
	}
	if !arkuiStmtsHaveBuilderObserve(e.res.Stmts) {
		return nil, false
	}
	stmts, w, ok := renderedStmtsFor(f, m, cache)
	if !ok || !arkuiStmtsHaveBuilderObserve(stmts) {
		return nil, false
	}
	ctx := &arkuiBuildCtx{
		f:                f,
		cache:            cache,
		byName:           byName,
		recv:             receiverArgTokens(w, e.res.Stmts),
		result:           result,
		keepCaptureDecls: true,
	}
	ctx.installBuilderMethodBindings(m, w, stmts)
	nodes, _ := parseArkUISequence(ctx, stmts, "", nil)
	if !arkuiRecoveredComponentNode(nodes) {
		return nil, false
	}
	return &arkuiBuilderBody{Roots: nodes, Builder: true}, true
}

// arkuiStmtsHaveBuilderObserve reports whether a statement list contains a
// top-level component observation (possibly inside a plain if branch). Arrow
// bodies are not searched, so an ordinary method with an embedded callback is
// not mistaken for a builder stream.
func arkuiStmtsHaveBuilderObserve(stmts []Stmt) bool {
	for _, st := range stmts {
		switch s := st.(type) {
		case *ExprStmt:
			if call, ok := s.Value.(*Call); ok {
				if prop, ok := call.Callee.(*Prop); ok && prop.Name == arkuiObserveComponentCall {
					return true
				}
			}
		case *If:
			if arkuiStmtsHaveBuilderObserve(s.Then) || arkuiStmtsHaveBuilderObserve(s.Else) {
				return true
			}
		}
	}
	return false
}

func arkuiRecoveredComponentNode(nodes []*arkuiBuildNode) bool {
	for _, n := range nodes {
		if n == nil || n.skip {
			continue
		}
		if len(n.Raw) > 0 {
			if arkuiRecoveredComponentNode(n.Children) {
				return true
			}
			continue
		}
		if n.Name != "" {
			return true
		}
		if arkuiRecoveredComponentNode(n.Children) ||
			arkuiRecoveredComponentNode(n.IfThen) ||
			arkuiRecoveredComponentNode(n.IfElse) {
			return true
		}
	}
	return false
}

// arkuiBuilderBodyForRender resolves a recovered builder body for a struct
// method from the page plan cache or lazily for a top-level module builder
// function. Ordinary methods return nil without parsing.
func arkuiBuilderBodyForRender(f *abc.File, m *abc.Method, cache *methodCache) *arkuiBuilderBody {
	if f == nil || m == nil || cache == nil || m.Code == nil {
		return nil
	}
	if body := cache.arkuiBuilderBody(m); body != nil {
		return body
	}
	if parseModuleMethod(m).kind != moduleMethodTopNamed {
		return nil
	}
	if m.Name == "func_main_0" || strings.HasPrefix(m.Name, "$") {
		return nil
	}
	c := f.ClassAt(m.ClassID)
	if c == nil {
		for _, cand := range f.Classes {
			if cand != nil && slices.Contains(cand.Methods, m) {
				c = cand
				break
			}
		}
	}
	if c == nil {
		return nil
	}
	names := classMethodNamesCached(f, c)
	body, ok := parseArkUIBuilderMethodBody(f, cache, methodNameIndex(c, names), &arkuiBuildResult{BuilderLambdas: map[*abc.Method]bool{}}, m)
	if !ok {
		return nil
	}
	body.Builder = true
	cache.setArkuiBuilderBody(m, body)
	return body
}

func (c *methodCache) arkuiBuilderBody(m *abc.Method) *arkuiBuilderBody {
	if c == nil || m == nil || len(c.arkuiBodies) == 0 {
		return nil
	}
	return c.arkuiBodies[m]
}

func (c *methodCache) setArkuiBuilderBody(m *abc.Method, body *arkuiBuilderBody) {
	if c == nil || m == nil || body == nil {
		return
	}
	if c.arkuiBodies == nil {
		c.arkuiBodies = map[*abc.Method]*arkuiBuilderBody{}
	}
	c.arkuiBodies[m] = body
}

// arkuiRewriteBuilderBodies applies recovered ArkUI V1 state rewrites to
// builder method trees after the class field plan is known.
func arkuiRewriteBuilderBodies(bodies map[*abc.Method]*arkuiBuilderBody, sp *arkuiStatePlan) {
	if len(bodies) == 0 || sp == nil || len(sp.safeByBacking) == 0 {
		return
	}
	for _, body := range bodies {
		if body == nil {
			continue
		}
		sp.rewriteArkuiBuildResult(&arkuiBuildResult{Roots: body.Roots})
	}
}

// arkuiMethodDecorators adds @Builder only when a recovered component stream
// proves the method is an ArkUI builder method.
func arkuiMethodDecorators(f *abc.File, c *abc.Class, mn string, plan *arkuiPagePlan, m *abc.Method) []string {
	decors := moduleMethodDecorators(f, c, mn)
	if plan == nil || m == nil {
		return decors
	}
	body := plan.builderBodies[m]
	if body == nil || !body.Builder {
		return decors
	}
	for _, decor := range decors {
		if strings.TrimSpace(decor) == "@Builder" {
			return decors
		}
	}
	return append(append([]string(nil), decors...), "@Builder")
}

// arkuiRenderBuilderBodyText renders recovered component nodes at the given
// indentation for use inside a method or function body.
func arkuiRenderBuilderBodyText(roots []*arkuiBuildNode, indent int) string {
	var b strings.Builder
	for _, n := range roots {
		if n == nil || n.skip {
			continue
		}
		writeArkUIComponentNode(&b, n, indent)
		b.WriteByte('\n')
	}
	return b.String()
}

// arkuiIsCanRetakeCall reports whether e is a call to If.canRetake(...).
func arkuiIsCanRetakeCall(e Expr) bool {
	call, ok := e.(*Call)
	if !ok {
		return false
	}
	prop, ok := call.Callee.(*Prop)
	if !ok || prop.Name != "canRetake" {
		return false
	}
	recv, ok := prop.Obj.(*Var)
	return ok && recv.Name == "If"
}

// arkuiIfIsCanRetakeGuard recognizes the compiler's conditional-retake guard
// `if (!If.canRetake(id)) { ... }` around a conditional component subtree.
func arkuiIfIsCanRetakeGuard(s *If) bool {
	if s == nil || s.Cond == nil || len(substantiveStmts(s.Else)) != 0 {
		return false
	}
	un, ok := s.Cond.(*Un)
	if !ok || strings.TrimSpace(un.Op) != "!" {
		return false
	}
	return arkuiIsCanRetakeCall(un.X)
}

// arkuiNodesRecovered reports whether a parsed sequence contains at least one
// recovered component node and no top-level unknown raw statement. Unknown
// statements nested inside recovered component children stay in place.
func arkuiNodesRecovered(nodes []*arkuiBuildNode) bool {
	found := false
	for _, n := range nodes {
		if n == nil || n.skip {
			continue
		}
		if len(n.Raw) > 0 || n.Name == "" {
			return false
		}
		found = true
	}
	return found
}

// parseArkUIPlainIf handles source-level if statements that survive in a
// builder sequence. `if (!If.canRetake(id))` guards are unwrapped when the
// guarded body is entirely recovered component nodes; ordinary conditions are
// preserved as ArkUI If nodes with recursively parsed branches.
func (ctx *arkuiBuildCtx) parseArkUIPlainIf(s *If, locals map[string]*arkuiLocalBinding) ([]*arkuiBuildNode, bool) {
	if s == nil || s.Cond == nil {
		return nil, false
	}
	var saved map[*abc.Method]bool
	if ctx.result != nil {
		saved = maps.Clone(ctx.result.BuilderLambdas)
	}
	restore := func() {
		if ctx.result != nil && saved != nil {
			ctx.result.BuilderLambdas = saved
		}
	}
	thenNodes, _ := parseArkUISequence(ctx, s.Then, "", locals)
	if arkuiIfIsCanRetakeGuard(s) {
		if !arkuiNodesRecovered(thenNodes) {
			restore()
			return nil, false
		}
		return thenNodes, true
	}
	var elseNodes []*arkuiBuildNode
	if len(s.Else) > 0 {
		elseNodes, _ = parseArkUISequence(ctx, s.Else, "", locals)
	}
	if !arkuiNodesRecovered(thenNodes) && !arkuiNodesRecovered(elseNodes) {
		restore()
		return nil, false
	}
	return []*arkuiBuildNode{{
		Name:   "If",
		IfCond: s.Cond,
		IfThen: thenNodes,
		IfElse: elseNodes,
	}}, true
}

// parseArkUISequence parses the observeComponentCreation2/pop statement
// stream shared by initialRender, If branch lambdas, and ForEach item
// builders. Recognized component trees are returned in order; unrecognized
// statements are preserved as raw nodes at the current scope.
func parseArkUISequence(ctx *arkuiBuildCtx, stmts []Stmt, allowEmptyPopComp string, locals map[string]*arkuiLocalBinding) ([]*arkuiBuildNode, bool) {
	scope := maps.Clone(locals)
	if scope == nil {
		scope = map[string]*arkuiLocalBinding{}
	}
	var roots []*arkuiBuildNode
	var stack []*arkuiBuildNode
	for _, st := range stmts {
		switch s := st.(type) {
		case *Comment:
			continue
		case *Return:
			if s.Value != nil {
				addArkUIRawStmt(&roots, stack, s)
			}
			continue
		case *Let:
			if s.Decl && s.Value == nil && strings.HasPrefix(s.Name, "$capture_") {
				if ctx.keepCaptureDecls {
					addArkUIRawStmt(&roots, stack, s)
				}
				continue
			}
			if declName, _, ref, ok := ctx.localCallableForStmt(s, scope); ok && declName != "" {
				n := addArkUIRawStmt(&roots, stack, s)
				b := &arkuiLocalBinding{ref: ref, declNodes: []*arkuiBuildNode{n}}
				scope[declName] = b
				continue
			}
			// An unrecognized declaration is preserved in place; later
			// statements may still reference its binding.
			addArkUIRawStmt(&roots, stack, s)
			continue
		case *Assign:
			if _, aliasName, ref, ok := ctx.localCallableForStmt(s, scope); ok && aliasName != "" {
				rhs, _ := s.Value.(*Var)
				if rhs != nil {
					if b := scope[rhs.Name]; b != nil {
						n := addArkUIRawStmt(&roots, stack, s)
						b.declNodes = append(b.declNodes, n)
						scope[aliasName] = b
						continue
					}
				}
				n := addArkUIRawStmt(&roots, stack, s)
				b := &arkuiLocalBinding{ref: ref, declNodes: []*arkuiBuildNode{n}}
				scope[aliasName] = b
				continue
			}
			addArkUIRawStmt(&roots, stack, s)
			continue
		case *If:
			if nodes, ok := ctx.parseArkUIPlainIf(s, scope); ok {
				for _, n := range nodes {
					addArkUIBuildNode(&roots, stack, n)
				}
				continue
			}
			addArkUIRawStmt(&roots, stack, s)
			continue
		case *ExprStmt:
			call, ok := s.Value.(*Call)
			if !ok {
				addArkUIRawStmt(&roots, stack, s)
				continue
			}
			prop, ok := call.Callee.(*Prop)
			if !ok {
				addArkUIRawStmt(&roots, stack, s)
				continue
			}
			if prop.Name == "observeComponentCreation2" {
				compName, custom, compOK := "", false, false
				if len(call.Args) == 2 {
					compName, custom, compOK = arkuiObserveComponentName(call.Args[1])
					ref, refOK := ctx.callableFromExpr(call.Args[0], scope)
					if compOK && refOK {
						var saved map[*abc.Method]bool
						if ctx.result != nil {
							saved = maps.Clone(ctx.result.BuilderLambdas)
						}
						if node, ok := parseArkUIComponentNode(ctx, ref, compName, custom, scope); ok {
							addArkUIBuildNode(&roots, stack, node)
							ctx.markRef(ref)
							stack = append(stack, node)
							continue
						}
						if ctx.result != nil && saved != nil {
							ctx.result.BuilderLambdas = saved
						}
					}
				}
				placeholder := &arkuiBuildNode{Raw: []Stmt{s}}
				if compOK && compName != "" {
					placeholder.Name = compName
				}
				addArkUIBuildNode(&roots, stack, placeholder)
				if placeholder.Name != "" {
					stack = append(stack, placeholder)
				}
				continue
			}
			if prop.Name == "pop" && len(call.Args) == 0 {
				compVar, ok := prop.Obj.(*Var)
				if !ok {
					addArkUIRawStmt(&roots, stack, s)
					continue
				}
				idx := -1
				for i, s := range slices.Backward(stack) {
					if s.Name == compVar.Name {
						idx = i
						break
					}
				}
				if idx < 0 {
					if allowEmptyPopComp != "" && compVar.Name == allowEmptyPopComp {
						continue
					}
					addArkUIRawStmt(&roots, stack, s)
					continue
				}
				// Some leaf components (for example TextArea) do not emit an
				// explicit pop. Closing them here is safe: their children, if
				// any, were already attached when created.
				stack = stack[:idx]
				continue
			}
			addArkUIRawStmt(&roots, stack, s)
			continue
		default:
			addArkUIRawStmt(&roots, stack, s)
			continue
		}
	}
	return roots, true
}

// arkuiObserveComponentName extracts the observed component name from the
// second observeComponentCreation2 argument. Built-in components use a bare
// component identifier; custom components use a metadata object carrying
// `name`.
func arkuiObserveComponentName(e Expr) (string, bool, bool) {
	switch x := e.(type) {
	case *Var:
		if arkuiComponentNameOK(x.Name) {
			return x.Name, false, true
		}
	case *ObjectLit:
		for _, f := range x.Fields {
			if f.Key != "name" {
				continue
			}
			c, ok := f.Value.(*Const)
			if !ok {
				continue
			}
			name, err := strconv.Unquote(c.Text)
			if err != nil || !arkuiComponentNameOK(name) {
				continue
			}
			return name, true, true
		}
	}
	return "", false, false
}

// parseArkUIComponentNode dispatches one observed component to its builder
// lambda shape. Special builder components (If/ForEach), custom components,
// and deep-render optimizations are handled explicitly; everything else uses
// the ordinary create/attribute lambda parser.
func parseArkUIComponentNode(ctx *arkuiBuildCtx, ref arkuiLambdaRef, comp string, custom bool, locals map[string]*arkuiLocalBinding) (*arkuiBuildNode, bool) {
	if custom {
		if node, ok := parseArkUICustomComponentNode(ctx, ref, comp, locals); ok {
			return node, true
		}
		return parseArkUIBuilderLambda(ctx, ref, comp, locals)
	}
	switch comp {
	case "If":
		return parseArkUIIfNode(ctx, ref, comp, locals)
	case "ForEach":
		return parseArkUIForEachNode(ctx, ref, comp, locals)
	}
	if deep, ok := arkuiDeepRenderFunction(ctx, ref, comp, locals); ok {
		return parseArkUIDeepRenderNode(ctx, ref, deep, comp, locals)
	}
	return parseArkUIBuilderLambda(ctx, ref, comp, locals)
}

func arkuiComponentNameOK(name string) bool {
	if name == "" || !validIdent(name) {
		return false
	}
	switch name {
	case "If", "ForEach":
		return true
	case "LazyForEach", "Repeat", "ContentSlot":
		return false
	}
	r := rune(name[0])
	if r >= 'A' && r <= 'Z' {
		return true
	}
	// Compiler-internal wrapper components such as __Common__ use a leading
	// underscore prefix followed by an uppercase component name.
	rest := strings.TrimLeft(name, "_")
	if len(rest) < len(name) && rest != "" {
		rr := rune(rest[0])
		return rr >= 'A' && rr <= 'Z'
	}
	return false
}

type builderLambdaState struct {
	comp        string
	createArgs  []Expr
	hasCreate   bool
	attrs       []arkuiBuildAttr
	temps       map[string]Expr
	createTemps map[string]string
	localNames  map[string]bool
	declaredNil map[string]bool
	declaredUse map[string]int
	animParams  Expr
	bad         bool
}

func newBuilderLambdaState(comp string, ctx *arkuiBuildCtx, lm *abc.Method) *builderLambdaState {
	st := &builderLambdaState{
		comp:        comp,
		temps:       map[string]Expr{},
		createTemps: map[string]string{},
		localNames:  map[string]bool{},
		declaredNil: map[string]bool{},
		declaredUse: map[string]int{},
	}
	if ctx != nil && ctx.cache != nil && lm != nil {
		if e := ctx.cache.get(ctx.f, lm); e != nil && e.res != nil {
			for _, d := range e.res.Decls {
				if d != "" && !strings.HasPrefix(d, "$capture_") {
					st.localNames[d] = true
				}
			}
		}
	}
	return st
}

func newBuilderLambdaStateRef(comp string, ctx *arkuiBuildCtx, ref arkuiLambdaRef) *builderLambdaState {
	return newBuilderLambdaState(comp, ctx, ref.method)
}

// letStmt records a compiler local temporary. The special create-function
// temporary is tracked separately for the later `t.call(Comp, ...)` form.
func (st *builderLambdaState) letStmt(s *Let) bool {
	if s.Decl && s.Value == nil && strings.HasPrefix(s.Name, "$capture_") {
		return true
	}
	st.localNames[s.Name] = true
	if s.Value == nil {
		st.declaredNil[s.Name] = true
		return true
	}
	val := st.inlineExpr(s.Value)
	if st.bad {
		return false
	}
	if prop, ok := val.(*Prop); ok {
		if recv, ok := prop.Obj.(*Var); ok && recv.Name == st.comp && (prop.Name == "create" || prop.Name == "createWithLabel") {
			st.createTemps[s.Name] = st.comp
			return true
		}
	}
	if _, exists := st.temps[s.Name]; exists {
		return false
	}
	st.temps[s.Name] = val
	return true
}

// arkuiBuilderPureRead reports whether e is a side-effect-free property path
// or literal. The ArkTS compiler leaves bare reads such as `this.viewModel;`
// between create and attribute calls when lowering conditionals; skipping
// them lets the surrounding chain stay recoverable without reordering any
// effectful statement.
func arkuiBuilderPureRead(e Expr) bool {
	switch x := e.(type) {
	case *Const, *Var:
		return true
	case *Prop:
		return arkuiBuilderPureRead(x.Obj)
	case *Index:
		return arkuiBuilderPureRead(x.Obj) && arkuiBuilderPureRead(x.Idx)
	}
	return false
}

func parseArkUIBuilderLambda(ctx *arkuiBuildCtx, ref arkuiLambdaRef, comp string, locals map[string]*arkuiLocalBinding) (*arkuiBuildNode, bool) {
	stmts, _, ok := ctx.lambdaStmts(ref)
	if !ok {
		return nil, false
	}
	st := newBuilderLambdaStateRef(comp, ctx, ref)
	var rawBefore, rawAfter []Stmt
	splitRaw := false
	addUnknown := func(raw Stmt) {
		if st.hasCreate {
			splitRaw = true
			rawAfter = append(rawAfter, raw)
			return
		}
		rawBefore = append(rawBefore, raw)
	}
	for _, raw := range stmts {
		if splitRaw {
			switch s := raw.(type) {
			case *Comment:
				continue
			case *Return:
				if s.Value != nil {
					rawAfter = append(rawAfter, raw)
				}
				continue
			default:
				rawAfter = append(rawAfter, raw)
				continue
			}
		}
		switch s := raw.(type) {
		case *Comment:
			continue
		case *Return:
			if s.Value != nil {
				addUnknown(raw)
			}
			continue
		case *Let:
			if s.Decl && s.Value == nil && strings.HasPrefix(s.Name, "$capture_") {
				if ctx.keepCaptureDecls {
					addUnknown(raw)
				}
				continue
			}
			if s.Decl {
				if _, isArrow := s.Value.(*Arrow); isArrow {
					addUnknown(raw)
					continue
				}
			}
			if !st.letStmt(s) {
				return nil, false
			}
		case *Assign:
			if !st.assignStmt(s) {
				addUnknown(raw)
			}
		case *If:
			if !st.ifStmt(s) {
				addUnknown(raw)
			}
		case *ExprStmt:
			if !st.exprStmt(s.Value) {
				if arkuiBuilderPureRead(s.Value) {
					continue
				}
				addUnknown(raw)
			}
		default:
			addUnknown(raw)
		}
	}
	if st.bad || !st.hasCreate || st.animParams != nil {
		return nil, false
	}
	if len(rawAfter) > 0 && arkuiRawUsesConsumedTemp(rawAfter, st) {
		return nil, false
	}
	for name := range st.declaredNil {
		if st.declaredUse[name] > 0 {
			return nil, false
		}
	}
	node := &arkuiBuildNode{Name: comp, Args: st.createArgs, Attrs: st.attrs, RawBefore: rawBefore, RawAfter: rawAfter}
	for _, e := range node.Args {
		if exprHasLocalVar(e, st.localNames) {
			return nil, false
		}
	}
	for _, a := range node.Attrs {
		for _, e := range a.Args {
			if exprHasLocalVar(e, st.localNames) {
				return nil, false
			}
		}
	}
	if arkuiTempSideEffectRepeated(node, st.temps) {
		return nil, false
	}
	return node, true
}

// arkuiRawUsesConsumedTemp reports whether preserved raw statements reference
// a local temporary whose initializer was folded into the emitted component
// chain. Emitting such a reference would leave it undeclared, so the builder
// falls back to raw output instead.
func arkuiRawUsesConsumedTemp(stmts []Stmt, st *builderLambdaState) bool {
	refs := referencedNames(stmts)
	for name := range refs {
		if _, ok := st.temps[name]; ok {
			return true
		}
		if _, ok := st.createTemps[name]; ok {
			return true
		}
	}
	return false
}

// arkuiTempSideEffectRepeated reports whether an expression with side effects
// that came from an inlined temporary survives more than once in the emitted
// tree. The final tree is checked instead of substitution-time use counts so
// dead initializers overwritten by a folded conditional do not count.
func arkuiTempSideEffectRepeated(node *arkuiBuildNode, temps map[string]Expr) bool {
	sideEffect := map[Expr]bool{}
	for _, value := range temps {
		if exprHasSideEffect(value) {
			sideEffect[value] = true
		}
	}
	if len(sideEffect) == 0 {
		return false
	}
	seen := map[Expr]int{}
	var walk func(Expr) bool
	walk = func(e Expr) bool {
		if e == nil {
			return false
		}
		if sideEffect[e] {
			seen[e]++
			if seen[e] > 1 {
				return true
			}
		}
		var found bool
		switch x := e.(type) {
		case *Prop:
			found = walk(x.Obj)
		case *Index:
			found = walk(x.Obj) || walk(x.Idx)
		case *Call:
			if walk(x.Callee) {
				return true
			}
			if slices.ContainsFunc(x.Args, walk) {
				return true
			}
		case *New:
			if walk(x.Callee) {
				return true
			}
			if slices.ContainsFunc(x.Args, walk) {
				return true
			}
		case *Bin:
			found = walk(x.L) || walk(x.R)
		case *Un:
			found = walk(x.X)
		case *Ternary:
			found = walk(x.Cond) || walk(x.Then) || walk(x.Else)
		case *ObjectLit:
			for _, f := range x.Fields {
				if walk(f.Value) {
					return true
				}
			}
		case *ArrayLit:
			if slices.ContainsFunc(x.Elems, walk) {
				return true
			}
		case *Await:
			found = walk(x.X)
		case *Cast:
			found = walk(x.X)
		case *ProtocolExpr:
			found = walk(x.Target)
		}
		return found
	}
	check := func(e Expr) bool {
		if walk(e) {
			return true
		}
		return false
	}
	if slices.ContainsFunc(node.Args, check) {
		return true
	}
	for _, a := range node.Attrs {
		if slices.ContainsFunc(a.Args, check) {
			return true
		}
	}
	return false
}

// ifStmt folds the compiler's if/else lowering of a conditional expression or
// nested conditional chain back into temporary expressions. Branches may
// declare and assign branch-local temporaries, contain nested conditionals,
// and leave a branch empty (falling back to the old value when one exists).
func (st *builderLambdaState) ifStmt(s *If) bool {
	if arkuiEmptyIf(s) {
		return !exprHasSideEffect(s.Cond)
	}
	_, ok := st.foldIfTarget(s)
	return ok
}

func arkuiEmptyIf(s *If) bool {
	if s == nil {
		return false
	}
	return len(substantiveStmts(s.Then)) == 0 && len(substantiveStmts(s.Else)) == 0
}

func (st *builderLambdaState) isKnownLocal(name string) bool {
	if name == "" {
		return false
	}
	if st.localNames[name] || st.declaredNil[name] {
		return true
	}
	_, ok := st.temps[name]
	return ok
}

func assignedVarsInStmts(stmts []Stmt, out map[string]bool) {
	for _, s := range stmts {
		switch x := s.(type) {
		case *Assign:
			if v, ok := x.Target.(*Var); ok {
				out[v.Name] = true
			}
		case *If:
			assignedVarsInStmts(x.Then, out)
			assignedVarsInStmts(x.Else, out)
		}
	}
}

// conditionalTarget picks the local whose value is produced by an if/else
// expression lowering. When both branches assign, it must be the sole shared
// assigned local; a single-branch conditional targets a known local assigned
// in that branch.
func (st *builderLambdaState) conditionalTarget(s *If) (string, bool) {
	thenVars := map[string]bool{}
	elseVars := map[string]bool{}
	assignedVarsInStmts(s.Then, thenVars)
	assignedVarsInStmts(s.Else, elseVars)
	var cand []string
	if len(elseVars) > 0 {
		for name := range thenVars {
			if elseVars[name] && st.isKnownLocal(name) {
				cand = append(cand, name)
			}
		}
	} else {
		for name := range thenVars {
			if st.isKnownLocal(name) {
				cand = append(cand, name)
			}
		}
	}
	if len(cand) != 1 {
		return "", false
	}
	return cand[0], true
}

func (st *builderLambdaState) foldIfTarget(s *If) (string, bool) {
	target, ok := st.conditionalTarget(s)
	if !ok {
		return "", false
	}
	cond := st.inlineExpr(s.Cond)
	if st.bad {
		return "", false
	}
	old, hadOld := st.temps[target]
	thenVal, _, ok := st.evalBranchValue(s.Then, target, old, hadOld)
	if !ok {
		return "", false
	}
	elseVal, _, ok := st.evalBranchValue(s.Else, target, old, hadOld)
	if !ok {
		return "", false
	}
	self := map[string]bool{target: true}
	if exprHasLocalVar(cond, self) || exprHasLocalVar(thenVal, self) || exprHasLocalVar(elseVal, self) {
		return "", false
	}
	st.localNames[target] = true
	delete(st.declaredNil, target)
	st.temps[target] = &Ternary{Cond: cond, Then: thenVal, Else: elseVal}
	return target, true
}

func (st *builderLambdaState) cloneForBranch() *builderLambdaState {
	child := &builderLambdaState{
		comp:        st.comp,
		temps:       make(map[string]Expr, len(st.temps)),
		createTemps: make(map[string]string, len(st.createTemps)),
		localNames:  make(map[string]bool, len(st.localNames)),
		declaredNil: make(map[string]bool, len(st.declaredNil)),
		declaredUse: make(map[string]int, len(st.declaredUse)),
		animParams:  st.animParams,
		bad:         st.bad,
	}
	maps.Copy(child.temps, st.temps)
	maps.Copy(child.createTemps, st.createTemps)
	maps.Copy(child.localNames, st.localNames)
	maps.Copy(child.declaredNil, st.declaredNil)
	maps.Copy(child.declaredUse, st.declaredUse)
	return child
}

// evalBranchValue executes one conditional branch in an isolated copy of the
// temporary state and returns the value assigned to target. Branch-local lets
// are inlined only inside that branch.
func (st *builderLambdaState) evalBranchValue(stmts []Stmt, target string, old Expr, hadOld bool) (Expr, bool, bool) {
	child := st.cloneForBranch()
	assigned := false
	var result Expr
	for _, raw := range stmts {
		switch s := raw.(type) {
		case *Comment:
			continue
		case *Return:
			if s.Value != nil {
				return nil, false, false
			}
			continue
		case *Let:
			if s.Decl && s.Value == nil && strings.HasPrefix(s.Name, "$capture_") {
				continue
			}
			child.localNames[s.Name] = true
			if s.Value == nil {
				child.declaredNil[s.Name] = true
				continue
			}
			val := child.inlineExpr(s.Value)
			if child.bad {
				return nil, false, false
			}
			if _, exists := child.temps[s.Name]; exists {
				return nil, false, false
			}
			child.temps[s.Name] = val
			if s.Name == target {
				assigned = true
				result = val
			}
		case *Assign:
			var name string
			if t, ok := s.Target.(*Var); ok {
				name = t.Name
				if !child.isKnownLocal(t.Name) && !child.declaredNil[t.Name] {
					return nil, false, false
				}
			}
			if !child.assignStmt(s) {
				return nil, false, false
			}
			if name == target {
				assigned = true
				result = child.temps[name]
			}
		case *If:
			if arkuiEmptyIf(s) {
				if exprHasSideEffect(s.Cond) {
					return nil, false, false
				}
				continue
			}
			innerTarget, ok := child.foldIfTarget(s)
			if !ok {
				return nil, false, false
			}
			if innerTarget == target {
				assigned = true
				result = child.temps[target]
			}
		default:
			return nil, false, false
		}
	}
	if child.bad {
		return nil, false, false
	}
	if assigned {
		return result, true, true
	}
	if hadOld {
		return old, false, true
	}
	if len(substantiveStmts(stmts)) == 0 {
		return undefinedExpr(), false, true
	}
	return nil, false, false
}

func (st *builderLambdaState) assignStmt(s *Assign) bool {
	switch t := s.Target.(type) {
	case *Var:
		if !st.isKnownLocal(t.Name) {
			return false
		}
		val := st.inlineExpr(s.Value)
		if st.bad {
			return false
		}
		st.localNames[t.Name] = true
		st.temps[t.Name] = val
		delete(st.declaredNil, t.Name)
		return true
	case *Prop:
		obj, ok := t.Obj.(*Var)
		if !ok {
			return false
		}
		cur, ok := st.temps[obj.Name]
		if !ok {
			return false
		}
		val := st.inlineExpr(s.Value)
		if st.bad {
			return false
		}
		next, ok := setObjectLitField(cur, t.Name, val)
		if !ok {
			return false
		}
		st.temps[obj.Name] = next
		return true
	case *Index:
		obj, ok := t.Obj.(*Var)
		if !ok {
			return false
		}
		cur, ok := st.temps[obj.Name]
		if !ok {
			return false
		}
		idxExpr := st.inlineExpr(t.Idx)
		if st.bad {
			return false
		}
		idxConst, ok := idxExpr.(*Const)
		if !ok {
			return false
		}
		idx, err := strconv.Atoi(strings.TrimSpace(idxConst.Text))
		if err != nil || idx < 0 {
			return false
		}
		val := st.inlineExpr(s.Value)
		if st.bad {
			return false
		}
		next, ok := setArrayLitIndex(cur, idx, val)
		if !ok {
			return false
		}
		st.temps[obj.Name] = next
		return true
	}
	return false
}

func setObjectLitField(e Expr, key string, value Expr) (Expr, bool) {
	obj, ok := e.(*ObjectLit)
	if !ok {
		return nil, false
	}
	fields := make([]ObjectField, len(obj.Fields))
	copy(fields, obj.Fields)
	for i := range fields {
		if fields[i].Key == key {
			fields[i].Value = value
			return &ObjectLit{Fields: fields}, true
		}
	}
	fields = append(fields, ObjectField{Key: key, Value: value})
	return &ObjectLit{Fields: fields}, true
}

func setArrayLitIndex(e Expr, idx int, value Expr) (Expr, bool) {
	arr, ok := e.(*ArrayLit)
	if !ok || idx < 0 {
		return nil, false
	}
	elems := make([]Expr, len(arr.Elems))
	copy(elems, arr.Elems)
	for len(elems) <= idx {
		elems = append(elems, undefinedExpr())
	}
	elems[idx] = value
	return &ArrayLit{Elems: elems, Spread: arr.Spread}, true
}

func (st *builderLambdaState) exprStmt(e Expr) bool {
	call, ok := e.(*Call)
	if !ok {
		return false
	}
	// Bound attribute form: Comp.attr.bind(this)(args).
	if bindCall, ok := call.Callee.(*Call); ok {
		bindProp, ok := bindCall.Callee.(*Prop)
		if !ok || bindProp.Name != "bind" || len(bindCall.Args) != 1 {
			return false
		}
		attrProp, ok := bindProp.Obj.(*Prop)
		if !ok {
			return false
		}
		recv, ok := attrProp.Obj.(*Var)
		if !ok || recv.Name != st.comp || !st.hasCreate || attrProp.Name == "pop" {
			return false
		}
		args := make([]Expr, len(call.Args))
		for i, a := range call.Args {
			args[i] = st.inlineExpr(a)
		}
		if st.bad {
			return false
		}
		st.attrs = append(st.attrs, arkuiBuildAttr{Name: attrProp.Name, Args: args})
		return true
	}
	prop, ok := call.Callee.(*Prop)
	if !ok {
		return false
	}
	// Implicit-animation wrapper: globalThis.Context.animation(params) ...
	// globalThis.Context.animation(null). The compiler uses it to bracket the
	// attributes corresponding to a source `.animation(params)` chain link.
	if prop.Name == "animation" && len(call.Args) == 1 {
		obj := st.inlineExpr(prop.Obj)
		if st.bad || !arkuiIsGlobalThisContext(obj) {
			return false
		}
		arg := st.inlineExpr(call.Args[0])
		if st.bad || arg == nil {
			return false
		}
		if isArkUINullExpr(arg) {
			params := st.animParams
			st.animParams = nil
			if params == nil {
				params = arg
			}
			st.attrs = append(st.attrs, arkuiBuildAttr{Name: "animation", Args: []Expr{params}})
			return true
		}
		if st.animParams != nil {
			return false
		}
		st.animParams = arg
		return true
	}
	if recv, ok := prop.Obj.(*Var); ok {
		if recv.Name == st.comp && (prop.Name == "create" || prop.Name == "createWithLabel") {
			if st.hasCreate {
				return false
			}
			args := make([]Expr, len(call.Args))
			for i, a := range call.Args {
				args[i] = st.inlineExpr(a)
			}
			if st.bad {
				return false
			}
			st.createArgs = args
			st.hasCreate = true
			return true
		}
		if recv.Name == st.comp && st.hasCreate && prop.Name != "pop" {
			args := make([]Expr, len(call.Args))
			for i, a := range call.Args {
				args[i] = st.inlineExpr(a)
			}
			if st.bad {
				return false
			}
			st.attrs = append(st.attrs, arkuiBuildAttr{Name: prop.Name, Args: args})
			return true
		}
	}
	if prop.Name == "call" {
		// The compiler emits `let t = Comp.create; t.call(Comp, ...)` and,
		// for attributes, either `Comp.attr.call(Comp, ...)` or a temporary
		// holding `Comp.attr` followed by `t.call(Comp, ...)`.
		if len(call.Args) == 0 {
			return false
		}
		first, ok := call.Args[0].(*Var)
		if !ok || first.Name != st.comp {
			return false
		}
		var target *Prop
		switch obj := prop.Obj.(type) {
		case *Var:
			if st.createTemps[obj.Name] == st.comp {
				target = &Prop{Obj: varExpr(st.comp), Name: "create"}
			} else if p, ok := st.temps[obj.Name].(*Prop); ok {
				target = p
			}
		case *Prop:
			target = obj
		}
		if target == nil {
			return false
		}
		recv, ok := target.Obj.(*Var)
		if !ok || recv.Name != st.comp {
			return false
		}
		args := make([]Expr, len(call.Args)-1)
		for i, a := range call.Args[1:] {
			args[i] = st.inlineExpr(a)
		}
		if st.bad {
			return false
		}
		if target.Name == "create" || target.Name == "createWithLabel" {
			if st.hasCreate {
				return false
			}
			st.createArgs = args
			st.hasCreate = true
			return true
		}
		if !st.hasCreate || target.Name == "pop" {
			return false
		}
		st.attrs = append(st.attrs, arkuiBuildAttr{Name: target.Name, Args: args})
		return true
	}
	return false
}

func arkuiIsGlobalThisContext(e Expr) bool {
	p, ok := e.(*Prop)
	if !ok || p.Name != "Context" {
		return false
	}
	v, ok := p.Obj.(*Var)
	return ok && v.Name == "globalThis"
}

func isArkUINullExpr(e Expr) bool {
	c, ok := e.(*Const)
	return ok && strings.TrimSpace(c.Text) == "null"
}

func (st *builderLambdaState) inlineExpr(e Expr) Expr {
	return inlineTempsExpr(e, st)
}

type arkuiIfArmKind int

const (
	arkuiIfArmEmpty arkuiIfArmKind = iota
	arkuiIfArmUpdate
	arkuiIfArmNested
)

type arkuiIfUpdate struct {
	idx    int // -1 when the branch index is not a constant
	stmt   Stmt
	ref    arkuiLambdaRef
	hasRef bool
}

type arkuiIfArm struct {
	kind   arkuiIfArmKind
	update arkuiIfUpdate
	nested *If
}

// parseArkUIIfNode reconstructs an ArkUI if block. The compiler lowers
//
//	if (cond) { A } else if (cond2) { B } else { C }
//
// into If.create() plus nested condition branches that call
// ifElseBranchUpdateFunction with branch lambdas or inline arrows. Both
// branches are parsed as partial builder sequences so unrecognized statements
// survive in place.
func parseArkUIIfNode(ctx *arkuiBuildCtx, ref arkuiLambdaRef, comp string, locals map[string]*arkuiLocalBinding) (*arkuiBuildNode, bool) {
	stmts, _, ok := ctx.lambdaStmts(ref)
	if !ok {
		return nil, false
	}
	st := newBuilderLambdaStateRef(comp, ctx, ref)
	scope := maps.Clone(locals)
	if scope == nil {
		scope = map[string]*arkuiLocalBinding{}
	}
	hasCreate := false
	var lowered *If
	loweredAt := -1
	var rawBefore []Stmt
	for i, raw := range stmts {
		switch s := raw.(type) {
		case *Comment:
			continue
		case *Return:
			if s.Value != nil {
				return nil, false
			}
			continue
		case *Let:
			if s.Decl && s.Value == nil && strings.HasPrefix(s.Name, "$capture_") {
				if ctx.keepCaptureDecls {
					return nil, false
				}
				continue
			}
			if declName, _, lref, ok := ctx.localCallableForStmt(s, scope); ok && declName != "" {
				scope[declName] = &arkuiLocalBinding{ref: lref}
				continue
			}
			if !st.letStmt(s) {
				return nil, false
			}
		case *Assign:
			if _, aliasName, lref, ok := ctx.localCallableForStmt(s, scope); ok && aliasName != "" {
				scope[aliasName] = &arkuiLocalBinding{ref: lref}
				continue
			}
			if !st.assignStmt(s) {
				return nil, false
			}
		case *ExprStmt:
			call, ok := s.Value.(*Call)
			if !ok {
				if arkuiBuilderPureRead(s.Value) {
					continue
				}
				return nil, false
			}
			prop, ok := call.Callee.(*Prop)
			if !ok {
				return nil, false
			}
			if lowered != nil && prop.Name == "ifElseBranchUpdateFunction" && len(call.Args) == 2 {
				// Early-return lowering places the fallback branch-update
				// after the guard if. It is parsed after the loop from the
				// immutable tail.
				continue
			}
			if prop.Name != "create" || len(call.Args) != 0 {
				return nil, false
			}
			recv, ok := prop.Obj.(*Var)
			if !ok || recv.Name != comp || hasCreate {
				return nil, false
			}
			hasCreate = true
		case *If:
			if !hasCreate && lowered == nil {
				// Compiler default-parameter setup can precede If.create().
				// Preserve it verbatim before the recovered conditional.
				rawBefore = append(rawBefore, s)
				continue
			}
			if lowered != nil {
				return nil, false
			}
			// Compiler-lowered conditions can assign a temporary through one
			// or more preceding ifs after If.create(). Fold those before
			// treating the remaining branch-update if as the component
			// conditional.
			if hasCreate && st.ifStmt(s) {
				continue
			}
			lowered = s
			loweredAt = i
		default:
			return nil, false
		}
	}
	if !hasCreate || lowered == nil {
		return nil, false
	}
	tail := stmts[loweredAt+1:]
	tailHasUpdate := false
	for _, raw := range tail {
		switch s := raw.(type) {
		case *Comment:
		case *Return:
			if s.Value != nil {
				return nil, false
			}
		case *ExprStmt:
			call, ok := s.Value.(*Call)
			if !ok {
				return nil, false
			}
			prop, ok := call.Callee.(*Prop)
			if !ok || prop.Name != "ifElseBranchUpdateFunction" || len(call.Args) != 2 || tailHasUpdate {
				return nil, false
			}
			tailHasUpdate = true
		default:
			return nil, false
		}
	}
	var node *arkuiBuildNode
	var parsed bool
	if !tailHasUpdate {
		node, parsed = ctx.parseArkUILoweredIf(st, lowered, comp, scope)
	} else {
		node, parsed = ctx.parseArkUIEarlyReturnIf(st, lowered, tail, comp, scope)
	}
	if !parsed {
		return nil, false
	}
	if len(rawBefore) > 0 {
		node.RawBefore = append(rawBefore, node.RawBefore...)
	}
	return node, true
}

// parseArkUIEarlyReturnIf reconstructs the compiler's early-return lowering of
// a conditional component:
//
//	if (guard && inner) { branchUpdate(0, then); return; }
//	branchUpdate(1, else); return;
//
// Nested guard ifs and pure condition-temporary assignments are folded into one
// condition expression, preserving short-circuit evaluation order.
func (ctx *arkuiBuildCtx) parseArkUIEarlyReturnIf(st *builderLambdaState, guard *If, tail []Stmt, comp string, locals map[string]*arkuiLocalBinding) (*arkuiBuildNode, bool) {
	cond, thenUpdate, ok := ctx.arkuiEarlyGuard(st, guard, locals)
	if !ok {
		return nil, false
	}
	var elseUpdate arkuiIfUpdate
	hasElse := false
	for _, raw := range tail {
		switch s := raw.(type) {
		case *Comment:
			continue
		case *Return:
			if s.Value != nil {
				return nil, false
			}
		case *ExprStmt:
			if hasElse {
				return nil, false
			}
			upd, ok := ctx.arkuiIfUpdateFromStmt(st, s, locals)
			if !ok {
				return nil, false
			}
			elseUpdate = upd
			hasElse = true
		default:
			return nil, false
		}
	}
	if !hasElse {
		return nil, false
	}
	thenIdx, elseIdx := thenUpdate.idx, elseUpdate.idx
	switch {
	case thenIdx < 0 && elseIdx >= 0:
		if elseIdx > 0 {
			thenIdx = elseIdx - 1
		} else {
			thenIdx = elseIdx + 1
		}
	case thenIdx >= 0 && elseIdx < 0:
		elseIdx = thenIdx + 1
	case thenIdx < 0 && elseIdx < 0:
		thenIdx, elseIdx = 1, 0
	}
	if thenIdx == elseIdx {
		return nil, false
	}
	if thenIdx < elseIdx {
		return &arkuiBuildNode{
			Name:   comp,
			IfCond: cond,
			IfThen: ctx.arkuiIfUpdateNodes(thenUpdate, locals),
			IfElse: ctx.arkuiIfUpdateNodes(elseUpdate, locals),
		}, true
	}
	return &arkuiBuildNode{
		Name:   comp,
		IfCond: arkuiNegateExpr(cond),
		IfThen: ctx.arkuiIfUpdateNodes(elseUpdate, locals),
		IfElse: ctx.arkuiIfUpdateNodes(thenUpdate, locals),
	}, true
}

func (ctx *arkuiBuildCtx) arkuiEarlyGuard(st *builderLambdaState, guard *If, locals map[string]*arkuiLocalBinding) (Expr, arkuiIfUpdate, bool) {
	if guard == nil || !arkuiOnlyComments(guard.Else) {
		return nil, arkuiIfUpdate{}, false
	}
	cond := st.inlineExpr(guard.Cond)
	if st.bad || cond == nil {
		return nil, arkuiIfUpdate{}, false
	}
	local := st.cloneForBranch()
	for i, raw := range guard.Then {
		switch s := raw.(type) {
		case *Comment:
			continue
		case *Let:
			if s.Decl && s.Value == nil && strings.HasPrefix(s.Name, "$capture_") {
				continue
			}
			if s.Name == "" || (s.Value != nil && exprHasSideEffect(s.Value)) {
				return nil, arkuiIfUpdate{}, false
			}
			if !local.letStmt(s) {
				return nil, arkuiIfUpdate{}, false
			}
		case *Assign:
			if _, ok := s.Target.(*Var); !ok || exprHasSideEffect(s.Value) {
				return nil, arkuiIfUpdate{}, false
			}
			if !local.assignStmt(s) {
				return nil, arkuiIfUpdate{}, false
			}
		case *If:
			if arkuiEarlyFoldIfSafe(s) && local.ifStmt(s) {
				continue
			}
			if !arkuiOnlyComments(guard.Then[i+1:]) {
				return nil, arkuiIfUpdate{}, false
			}
			nestedCond, update, ok := ctx.arkuiEarlyGuard(local, s, locals)
			if !ok {
				return nil, arkuiIfUpdate{}, false
			}
			return &Bin{Op: "&&", L: cond, R: nestedCond}, update, true
		case *ExprStmt:
			upd, ok := ctx.arkuiIfUpdateFromStmt(local, s, locals)
			if !ok {
				return nil, arkuiIfUpdate{}, false
			}
			for _, rest := range guard.Then[i+1:] {
				switch rr := rest.(type) {
				case *Comment:
				case *Return:
					if rr.Value != nil {
						return nil, arkuiIfUpdate{}, false
					}
				default:
					return nil, arkuiIfUpdate{}, false
				}
			}
			return cond, upd, true
		default:
			return nil, arkuiIfUpdate{}, false
		}
	}
	return nil, arkuiIfUpdate{}, false
}

func arkuiOnlyComments(stmts []Stmt) bool {
	for _, st := range stmts {
		if _, ok := st.(*Comment); !ok {
			return false
		}
	}
	return true
}

func arkuiEarlyFoldIfSafe(s *If) bool {
	if s == nil || exprHasSideEffect(s.Cond) {
		return false
	}
	var safeStmts func([]Stmt) bool
	safeStmts = func(list []Stmt) bool {
		for _, raw := range list {
			switch x := raw.(type) {
			case *Comment:
				continue
			case *Let:
				if x.Decl && x.Value == nil && strings.HasPrefix(x.Name, "$capture_") {
					continue
				}
				if x.Value != nil && exprHasSideEffect(x.Value) {
					return false
				}
			case *Assign:
				if _, ok := x.Target.(*Var); !ok || exprHasSideEffect(x.Value) {
					return false
				}
			case *If:
				if !arkuiEarlyFoldIfSafe(x) {
					return false
				}
			default:
				return false
			}
		}
		return true
	}
	return safeStmts(s.Then) && safeStmts(s.Else)
}

func (ctx *arkuiBuildCtx) arkuiIfUpdateFromStmt(st *builderLambdaState, s Stmt, locals map[string]*arkuiLocalBinding) (arkuiIfUpdate, bool) {
	es, ok := s.(*ExprStmt)
	if !ok {
		return arkuiIfUpdate{}, false
	}
	call, ok := es.Value.(*Call)
	if !ok {
		return arkuiIfUpdate{}, false
	}
	prop, ok := call.Callee.(*Prop)
	if !ok || prop.Name != "ifElseBranchUpdateFunction" || len(call.Args) != 2 {
		return arkuiIfUpdate{}, false
	}
	idx := -1
	prevBad := st.bad
	idxExpr := st.inlineExpr(call.Args[0])
	if st.bad {
		st.bad = prevBad
	} else if c, ok := idxExpr.(*Const); ok {
		if n, err := strconv.Atoi(strings.TrimSpace(c.Text)); err == nil && n >= 0 {
			idx = n
		}
	}
	lref, ok := ctx.callableFromExpr(call.Args[1], locals)
	return arkuiIfUpdate{idx: idx, stmt: s, ref: lref, hasRef: ok}, true
}

func (ctx *arkuiBuildCtx) arkuiClassifyIfArm(st *builderLambdaState, list []Stmt, locals map[string]*arkuiLocalBinding) (arkuiIfArm, bool) {
	var sub []Stmt
	for _, s := range list {
		switch x := s.(type) {
		case *Comment:
			continue
		case *Return:
			if x.Value == nil {
				continue
			}
			return arkuiIfArm{}, false
		case *Assign:
			// Compiler branch-index temporaries are sometimes reassigned in
			// an arm (for example `v0 = this;`).
			if t, ok := x.Target.(*Var); ok && st.isKnownLocal(t.Name) {
				continue
			}
			sub = append(sub, s)
		default:
			sub = append(sub, s)
		}
	}
	if len(sub) == 0 {
		return arkuiIfArm{kind: arkuiIfArmEmpty}, true
	}
	var update *arkuiIfUpdate
	var nested *If
	for _, s := range sub {
		if x, ok := s.(*If); ok {
			if nested != nil || update != nil {
				return arkuiIfArm{}, false
			}
			nested = x
			continue
		}
		if _, ok := s.(*ExprStmt); ok {
			if upd, ok := ctx.arkuiIfUpdateFromStmt(st, s, locals); ok {
				if update != nil || nested != nil {
					return arkuiIfArm{}, false
				}
				u := upd
				update = &u
				continue
			}
		}
		return arkuiIfArm{}, false
	}
	if update != nil {
		return arkuiIfArm{kind: arkuiIfArmUpdate, update: *update}, true
	}
	if nested != nil {
		return arkuiIfArm{kind: arkuiIfArmNested, nested: nested}, true
	}
	return arkuiIfArm{kind: arkuiIfArmEmpty}, true
}

func (ctx *arkuiBuildCtx) arkuiIfUpdateNodes(upd arkuiIfUpdate, locals map[string]*arkuiLocalBinding) []*arkuiBuildNode {
	if !upd.hasRef {
		return []*arkuiBuildNode{{Raw: []Stmt{upd.stmt}}}
	}
	stmts, _, ok := ctx.lambdaStmts(upd.ref)
	if !ok {
		return []*arkuiBuildNode{{Raw: []Stmt{upd.stmt}}}
	}
	childLocals := map[string]*arkuiLocalBinding(nil)
	if upd.ref.arrow != nil {
		childLocals = locals
	}
	nodes, _ := parseArkUISequence(ctx, stmts, "", childLocals)
	ctx.markRef(upd.ref)
	return nodes
}

func (ctx *arkuiBuildCtx) parseArkUILoweredIf(st *builderLambdaState, s *If, comp string, locals map[string]*arkuiLocalBinding) (*arkuiBuildNode, bool) {
	if s == nil {
		return nil, false
	}
	cond := st.inlineExpr(s.Cond)
	if st.bad || cond == nil {
		return nil, false
	}
	thenArm, ok := ctx.arkuiClassifyIfArm(st, s.Then, locals)
	if !ok {
		return nil, false
	}
	elseArm, ok := ctx.arkuiClassifyIfArm(st, s.Else, locals)
	if !ok {
		return nil, false
	}
	parseNested := func(n *If) ([]*arkuiBuildNode, bool) {
		if n == nil {
			return nil, true
		}
		inner, ok := ctx.parseArkUILoweredIf(st, n, comp, locals)
		if !ok {
			return nil, false
		}
		return []*arkuiBuildNode{inner}, true
	}
	tUpdate := thenArm.kind == arkuiIfArmUpdate
	eUpdate := elseArm.kind == arkuiIfArmUpdate
	tNested := thenArm.kind == arkuiIfArmNested
	eNested := elseArm.kind == arkuiIfArmNested

	build := func(condExpr Expr, thenNodes, elseNodes []*arkuiBuildNode) (*arkuiBuildNode, bool) {
		return &arkuiBuildNode{
			Name:   comp,
			IfCond: condExpr,
			IfThen: thenNodes,
			IfElse: elseNodes,
		}, true
	}
	switch {
	case tUpdate && eUpdate:
		tIdx, eIdx := thenArm.update.idx, elseArm.update.idx
		switch {
		case tIdx < 0 && eIdx >= 0:
			if eIdx > 0 {
				tIdx = eIdx - 1
			} else {
				tIdx = eIdx + 1
			}
		case tIdx >= 0 && eIdx < 0:
			eIdx = tIdx + 1
		case tIdx < 0 && eIdx < 0:
			tIdx, eIdx = 1, 0
		}
		if tIdx == eIdx {
			return nil, false
		}
		if tIdx < eIdx {
			thenNodes := ctx.arkuiIfUpdateNodes(thenArm.update, locals)
			elseNodes := ctx.arkuiIfUpdateNodes(elseArm.update, locals)
			return build(cond, thenNodes, elseNodes)
		}
		thenNodes := ctx.arkuiIfUpdateNodes(elseArm.update, locals)
		elseNodes := ctx.arkuiIfUpdateNodes(thenArm.update, locals)
		return build(arkuiNegateExpr(cond), thenNodes, elseNodes)
	case tUpdate && eNested:
		thenNodes := ctx.arkuiIfUpdateNodes(thenArm.update, locals)
		elseNodes, ok := parseNested(elseArm.nested)
		if !ok {
			return nil, false
		}
		return build(cond, thenNodes, elseNodes)
	case tNested && eUpdate:
		thenNodes := ctx.arkuiIfUpdateNodes(elseArm.update, locals)
		elseNodes, ok := parseNested(thenArm.nested)
		if !ok {
			return nil, false
		}
		return build(arkuiNegateExpr(cond), thenNodes, elseNodes)
	case tUpdate && elseArm.kind == arkuiIfArmEmpty:
		return build(cond, ctx.arkuiIfUpdateNodes(thenArm.update, locals), nil)
	case thenArm.kind == arkuiIfArmEmpty && eUpdate:
		return build(arkuiNegateExpr(cond), ctx.arkuiIfUpdateNodes(elseArm.update, locals), nil)
	}
	return nil, false
}

func arkuiNegateExpr(e Expr) Expr {
	if u, ok := e.(*Un); ok && strings.TrimSpace(u.Op) == "!" {
		return u.X
	}
	if b, ok := e.(*Bin); ok {
		op := ""
		switch strings.TrimSpace(b.Op) {
		case "==":
			op = "!="
		case "!=":
			op = "=="
		case "===":
			op = "!=="
		case "!==":
			op = "==="
		case "<":
			op = ">="
		case ">":
			op = "<="
		case "<=":
			op = ">"
		case ">=":
			op = "<"
		}
		if op != "" {
			return &Bin{Op: op, L: b.L, R: b.R}
		}
	}
	return &Un{Op: "!", X: e}
}

// stripArkUIParameterAliases removes compiler-emitted local copies of the
// item-builder parameter (for example `item = _item;` after debug-name
// rewriting) that precede the component statements. The builder body's free
// references to the alias become the reconstructed arrow parameter, so keeping
// the copy would make the sequence parser reject an otherwise normal ForEach
// item builder.
func stripArkUIParameterAliases(stmts []Stmt, w bodyRewrite) []Stmt {
	if len(stmts) == 0 || len(w.params) == 0 {
		return stmts
	}
	params := make(map[string]bool, len(w.params))
	for _, p := range w.params {
		if p.name != "" {
			params[p.name] = true
		}
	}
	if len(params) == 0 {
		return stmts
	}
	for len(stmts) > 0 {
		a, ok := stmts[0].(*Assign)
		if !ok {
			break
		}
		target, ok := a.Target.(*Var)
		if !ok {
			break
		}
		value, ok := a.Value.(*Var)
		if !ok || target.Name == "" || target.Name == value.Name || !params[value.Name] {
			break
		}
		stmts = stmts[1:]
	}
	return stmts
}

// parseArkUICustomComponentNode reconstructs a custom component call from the
// compiler's metadata-named observe callback. The callback body either creates
// a child instance with `new Child(parent, params, ...)` followed by
// ViewPU/ViewV2.create(instance), or directly calls Child.create(params).
func parseArkUICustomComponentNode(ctx *arkuiBuildCtx, ref arkuiLambdaRef, comp string, locals map[string]*arkuiLocalBinding) (*arkuiBuildNode, bool) {
	stmts, _, ok := ctx.lambdaStmts(ref)
	if !ok {
		return nil, false
	}
	st := newBuilderLambdaStateRef(comp, ctx, ref)
	newTemps := map[string]Expr{}
	var created []Expr

	newParams := func(st *builderLambdaState, nw *New) (Expr, bool) {
		if len(nw.Args) < 2 {
			return nil, true
		}
		val := st.inlineExpr(nw.Args[1])
		if st.bad || val == nil {
			return nil, false
		}
		return val, true
	}
	var scan func(stmts []Stmt, st *builderLambdaState, newTemps map[string]Expr, locals map[string]*arkuiLocalBinding) bool
	scan = func(list []Stmt, st *builderLambdaState, newTemps map[string]Expr, locals map[string]*arkuiLocalBinding) bool {
		for _, raw := range list {
			switch s := raw.(type) {
			case *Comment:
				continue
			case *Return:
				if s.Value != nil {
					return false
				}
				continue
			case *Let:
				if s.Decl && s.Value == nil && strings.HasPrefix(s.Name, "$capture_") {
					if ctx.keepCaptureDecls {
						return false
					}
					continue
				}
				if _, isArrow := s.Value.(*Arrow); isArrow {
					continue
				}
				if nw, isNew := s.Value.(*New); isNew {
					val, ok := newParams(st, nw)
					if !ok {
						return false
					}
					newTemps[s.Name] = val
					continue
				}
				if !s.Decl {
					return false
				}
				if !st.letStmt(s) {
					return false
				}
			case *Assign:
				if p, ok := s.Target.(*Prop); ok && p.Name == "paramsGenerator_" {
					continue
				}
				if v, ok := s.Target.(*Var); ok {
					if nw, isNew := s.Value.(*New); isNew {
						val, ok := newParams(st, nw)
						if !ok {
							return false
						}
						newTemps[v.Name] = val
						continue
					}
				}
				if !st.assignStmt(s) {
					return false
				}
			case *If:
				thenState := st.cloneForBranch()
				thenTemps := maps.Clone(newTemps)
				if !scan(s.Then, thenState, thenTemps, locals) {
					return false
				}
				elseState := st.cloneForBranch()
				elseTemps := maps.Clone(newTemps)
				if !scan(s.Else, elseState, elseTemps, locals) {
					return false
				}
				for name, val := range thenTemps {
					if _, exists := newTemps[name]; !exists {
						newTemps[name] = val
					}
				}
				for name, val := range elseTemps {
					if _, exists := newTemps[name]; !exists {
						newTemps[name] = val
					}
				}
			case *ExprStmt:
				call, ok := s.Value.(*Call)
				if !ok {
					if arkuiBuilderPureRead(s.Value) {
						continue
					}
					return false
				}
				prop, ok := call.Callee.(*Prop)
				if !ok {
					return false
				}
				if prop.Name == "updateStateVarsOfChildByElmtId" {
					continue
				}
				if prop.Name == "create" || prop.Name == "createWithLabel" {
					if len(call.Args) >= 1 {
						if v, ok := call.Args[0].(*Var); ok {
							if val, found := newTemps[v.Name]; found {
								created = append(created, val)
								continue
							}
						}
						if nw, isNew := call.Args[0].(*New); isNew {
							val, ok := newParams(st, nw)
							if !ok {
								return false
							}
							created = append(created, val)
							continue
						}
					}
					if recv, ok := prop.Obj.(*Var); ok && recv.Name == comp {
						if len(call.Args) == 0 {
							created = append(created, nil)
							continue
						}
						val := st.inlineExpr(call.Args[0])
						if st.bad || val == nil {
							return false
						}
						created = append(created, val)
						continue
					}
					return false
				}
				return false
			default:
				return false
			}
		}
		return true
	}
	if !scan(stmts, st, newTemps, locals) || len(created) != 1 {
		return nil, false
	}
	if st.bad {
		return nil, false
	}
	params := created[0]
	if params != nil && exprHasLocalVar(params, st.localNames) {
		return nil, false
	}
	node := &arkuiBuildNode{Name: comp}
	if params != nil {
		node.Args = []Expr{params}
	}
	return node, true
}

// parseArkUIForEachNode reconstructs a ForEach call. The component builder
// lambda carries ForEach.create() plus forEachUpdateFunction(elmtId, array,
// itemGenerator, [keyGenerator, ...]). The item generator is either a regular
// builder lambda sequence or the ListItem deep-render optimization.
func parseArkUIForEachNode(ctx *arkuiBuildCtx, ref arkuiLambdaRef, comp string, locals map[string]*arkuiLocalBinding) (*arkuiBuildNode, bool) {
	stmts, _, ok := ctx.lambdaStmts(ref)
	if !ok {
		return nil, false
	}
	st := newBuilderLambdaStateRef(comp, ctx, ref)
	scope := maps.Clone(locals)
	if scope == nil {
		scope = map[string]*arkuiLocalBinding{}
	}
	hasCreate := false
	sawUpdate := false
	var arr Expr
	var itemExpr, keyExpr Expr
	for _, raw := range stmts {
		switch s := raw.(type) {
		case *Comment:
			continue
		case *Return:
			if s.Value != nil {
				return nil, false
			}
			continue
		case *Let:
			if s.Decl && s.Value == nil && strings.HasPrefix(s.Name, "$capture_") {
				if ctx.keepCaptureDecls {
					return nil, false
				}
				continue
			}
			if declName, _, lref, ok := ctx.localCallableForStmt(s, scope); ok && declName != "" {
				scope[declName] = &arkuiLocalBinding{ref: lref}
				continue
			}
			if !st.letStmt(s) {
				return nil, false
			}
		case *Assign:
			if _, aliasName, lref, ok := ctx.localCallableForStmt(s, scope); ok && aliasName != "" {
				scope[aliasName] = &arkuiLocalBinding{ref: lref}
				continue
			}
			if !st.assignStmt(s) {
				return nil, false
			}
		case *If:
			if !st.ifStmt(s) {
				return nil, false
			}
		case *ExprStmt:
			call, ok := s.Value.(*Call)
			if !ok {
				if arkuiBuilderPureRead(s.Value) {
					continue
				}
				return nil, false
			}
			prop, ok := call.Callee.(*Prop)
			if !ok {
				return nil, false
			}
			if recv, ok := prop.Obj.(*Var); ok && recv.Name == comp && prop.Name == "create" {
				if len(call.Args) != 0 || hasCreate {
					return nil, false
				}
				hasCreate = true
				continue
			}
			if prop.Name != "forEachUpdateFunction" || sawUpdate || len(call.Args) < 3 {
				return nil, false
			}
			for _, flagIdx := range []int{4, 5} {
				if flagIdx >= len(call.Args) {
					continue
				}
				flag, ok := call.Args[flagIdx].(*Const)
				if !ok || (flag.Text != "true" && flag.Text != "false") {
					return nil, false
				}
			}
			arr = st.inlineExpr(call.Args[1])
			if st.bad || arr == nil {
				return nil, false
			}
			itemExpr = call.Args[2]
			if len(call.Args) > 3 {
				if c, isConst := call.Args[3].(*Const); isConst {
					t := strings.TrimSpace(c.Text)
					if t == "undefined" || t == "null" {
						keyExpr = nil
					} else {
						return nil, false
					}
				} else {
					keyExpr = call.Args[3]
				}
			}
			sawUpdate = true
		default:
			return nil, false
		}
	}
	if st.bad || !hasCreate || !sawUpdate || itemExpr == nil {
		return nil, false
	}
	if exprHasLocalVar(arr, st.localNames) {
		return nil, false
	}
	itemRef, ok := ctx.callableFromExpr(itemExpr, scope)
	if !ok || itemRef.method == ctx.result.InitialRender {
		return nil, false
	}
	children, itemHints, ok := ctx.arkuiParseForEachItem(itemRef, scope)
	if !ok {
		return nil, false
	}
	var keyRef arkuiLambdaRef
	var keyParams []string
	var keyNode Expr
	if keyExpr != nil {
		keyRef, ok = ctx.callableFromExpr(keyExpr, scope)
		if !ok || keyRef.method == ctx.result.InitialRender {
			return nil, false
		}
		keyParams, keyNode, ok = ctx.parseArkUIKeyRef(keyRef)
		if !ok || keyNode == nil {
			return nil, false
		}
	}
	ctx.markRef(itemRef)
	if keyRef.valid() {
		ctx.markRef(keyRef)
	}
	itemParams := arkuiItemBuilderParams(children, keyParams, itemHints)
	return &arkuiBuildNode{
		Name:          comp,
		Children:      children,
		ForEachArr:    arr,
		ForEachParams: itemParams,
		ForEachKey:    keyNode,
		ForEachKeyPar: keyParams,
	}, true
}

func (ctx *arkuiBuildCtx) arkuiParseForEachItem(ref arkuiLambdaRef, locals map[string]*arkuiLocalBinding) ([]*arkuiBuildNode, []string, bool) {
	stmts, rewrite, ok := ctx.lambdaStmts(ref)
	if !ok {
		return nil, nil, false
	}
	if ref.method != nil {
		is := stripArkUIParameterAliases(stmts, rewrite)
		is = stripArkUIItemAliases(is, rewrite)
		itemArgNames, itemHints, argRenames := ctx.arkuiForEachItemArgNames(ref.method, rewrite, stmts)
		if len(argRenames) > 0 {
			is = renameStmts(is, argRenames)
		}
		prevItem, prevNames := ctx.itemBuilder, ctx.itemArgNames
		prevBindings, prevBound := ctx.bindings, ctx.boundNames
		ctx.bindings = maps.Clone(prevBindings)
		if ctx.bindings == nil {
			ctx.bindings = map[lexOwnSlotKey]string{}
		}
		maps.Copy(ctx.bindings, arkuiSlotArgBindings(ctx.f, ref.method, itemArgNames))
		ctx.boundNames = maps.Clone(prevBound)
		if ctx.boundNames == nil {
			ctx.boundNames = map[string]bool{}
		}
		for _, name := range itemHints {
			ctx.boundNames[name] = true
		}
		ctx.itemBuilder, ctx.itemArgNames = ref.method, itemArgNames
		children, _ := parseArkUISequence(ctx, is, "", nil)
		ctx.itemBuilder, ctx.itemArgNames = prevItem, prevNames
		ctx.bindings, ctx.boundNames = prevBindings, prevBound
		return children, itemHints, true
	}
	hints := append([]string(nil), ref.arrow.Params...)
	childLocals := map[string]*arkuiLocalBinding(nil)
	if ref.arrow != nil {
		childLocals = locals
	}
	children, _ := parseArkUISequence(ctx, stmts, "", childLocals)
	return children, hints, true
}

// arkuiForEachItemArgNames chooses stable rendered names for the item
// generator's arguments before its subtree is parsed. Recovered closure
// argument names win, then alias assignments from the stripped prologue, then
// conventional item/index fallbacks. Names already bound by an enclosing
// builder scope are suffixed so a nested arrow cannot shadow a captured outer
// binding.
func (ctx *arkuiBuildCtx) arkuiForEachItemArgNames(m *abc.Method, w bodyRewrite, stmts []Stmt) (map[int]string, []string, map[string]string) {
	out := map[int]string{}
	if m == nil || m.Code == nil {
		return out, nil, nil
	}
	n := int(m.Code.NumArgs)
	hidden := hiddenArgCount(m, n)
	fallbackArgs, fallbackOrder := arkuiBuilderArgNames(m)
	rendered := arkuiRenderedArgNames(m, w)
	oldToArg := map[string]int{}
	for idx, name := range rendered {
		oldToArg[name] = idx
	}
	aliasForArg := map[int]string{}
scanAliases:
	for _, st := range stmts {
		switch x := st.(type) {
		case *Let:
			continue
		case *Assign:
			t, tok := x.Target.(*Var)
			v, vok := x.Value.(*Var)
			if tok && vok {
				if idx, ok := oldToArg[v.Name]; ok && t.Name != "" && t.Name != v.Name &&
					validIdent(t.Name) && !isArgVarName(t.Name) && !isSyntheticArgName(t.Name) && !isReservedWord(t.Name) && !strings.HasPrefix(t.Name, "$") {
					if aliasForArg[idx] == "" {
						aliasForArg[idx] = t.Name
					}
				}
			}
		default:
			break scanAliases
		}
	}
	graph := methodClosureGraph(ctx.f, m)
	used := map[string]bool{}
	for name := range ctx.boundNames {
		used[name] = true
	}
	var hints []string
	for argIdx := hidden; argIdx < n; argIdx++ {
		i := argIdx - hidden
		name := ""
		if graph != nil {
			if recovered, ok := graph.argNameFor(m.ID, argIdx); ok &&
				validIdent(recovered) && !isReservedWord(recovered) &&
				!strings.HasPrefix(recovered, "$") && recovered != "this" && !isArgVarName(recovered) && !isSyntheticArgName(recovered) {
				name = recovered
			}
		}
		if name == "" {
			name = aliasForArg[argIdx]
		}
		if name == "" {
			if renderedName := rendered[argIdx]; renderedName != "" && renderedName != "this" && !isArgVarName(renderedName) && !isSyntheticArgName(renderedName) {
				name = renderedName
			}
		}
		if name == "" || !validIdent(name) || isReservedWord(name) || strings.HasPrefix(name, "$") || isArgVarName(name) || isSyntheticArgName(name) || name == "this" {
			if _, ok := fallbackArgs[argIdx]; ok {
				name = fallbackArgs[argIdx]
			} else if i >= 0 && i < len(fallbackOrder) {
				name = fallbackOrder[i]
			} else {
				name = fmt.Sprintf("arg%d", i)
			}
		}
		base := name
		for suffix := 2; used[name] || !validIdent(name) || isReservedWord(name) || strings.HasPrefix(name, "$"); suffix++ {
			name = fmt.Sprintf("%s_%d", base, suffix)
		}
		used[name] = true
		out[argIdx] = name
		hints = append(hints, name)
	}
	argRenames := map[string]string{}
	for old, idx := range oldToArg {
		if newName := out[idx]; newName != "" && old != "" && old != newName {
			argRenames[old] = newName
		}
	}
	for idx, alias := range aliasForArg {
		if newName := out[idx]; newName != "" && alias != "" && alias != newName {
			argRenames[alias] = newName
		}
	}
	if len(argRenames) == 0 {
		argRenames = nil
	}
	return out, hints, argRenames
}

// stripArkUIItemAliases drops top-level compiler aliases of the item
// generator's own parameters (for example `let line = _item`) so the rendered
// ForEach builder tree is parsed uniformly. The captured binding is recreated
// from the key-generator parameters on the reconstructed ForEach arrow.
func stripArkUIItemAliases(stmts []Stmt, w bodyRewrite) []Stmt {
	if len(stmts) == 0 || !w.realParams || len(w.params) == 0 {
		return stmts
	}
	params := make(map[string]bool, len(w.params))
	for _, p := range w.params {
		if p.name != "" {
			params[p.name] = true
		}
	}
	var out []Stmt
	for i, st := range stmts {
		if l, ok := st.(*Let); ok && l.Decl && l.Value != nil {
			if v, ok := l.Value.(*Var); ok && params[v.Name] {
				if out == nil {
					out = append([]Stmt(nil), stmts[:i]...)
				}
				continue
			}
		}
		if out != nil {
			out = append(out, st)
		}
	}
	if out == nil {
		return stmts
	}
	return out
}

func sanitizeArkUIParamNames(raw []string) []string {
	params := make([]string, len(raw))
	used := map[string]bool{}
	for i, p := range raw {
		name := p
		if name == "" || !validIdent(name) || isReservedWord(name) || used[name] {
			switch i {
			case 0:
				name = "item"
			case 1:
				name = "index"
			default:
				name = "arg" + strconv.Itoa(i)
			}
			for used[name] {
				name += "_"
			}
		}
		used[name] = true
		params[i] = name
	}
	return params
}

func (ctx *arkuiBuildCtx) parseArkUIKeyRef(ref arkuiLambdaRef) ([]string, Expr, bool) {
	if ref.arrow != nil {
		stmts, _, ok := ctx.lambdaStmts(ref)
		if !ok {
			return nil, nil, false
		}
		params := sanitizeArkUIParamNames(ref.arrow.Params)
		return arkuiParseKeyBody(ctx, stmts, params, nil)
	}
	if ref.method != nil {
		return parseArkUIKeyGenerator(ctx, ref.method)
	}
	return nil, nil, false
}

func arkuiParseKeyBody(ctx *arkuiBuildCtx, stmts []Stmt, params []string, m *abc.Method) ([]string, Expr, bool) {
	st := newBuilderLambdaState("", ctx, m)
	var ret Expr
	for _, raw := range stmts {
		switch s := raw.(type) {
		case *Comment:
			continue
		case *Let:
			if s.Decl && s.Value == nil && strings.HasPrefix(s.Name, "$capture_") {
				continue
			}
			if !st.letStmt(s) {
				return nil, nil, false
			}
		case *Assign:
			if !st.assignStmt(s) {
				return nil, nil, false
			}
		case *If:
			if !st.ifStmt(s) {
				return nil, nil, false
			}
		case *Return:
			if s.Value == nil || ret != nil {
				return nil, nil, false
			}
			val := st.inlineExpr(s.Value)
			if st.bad || val == nil {
				return nil, nil, false
			}
			ret = val
		default:
			return nil, nil, false
		}
	}
	if st.bad || ret == nil {
		return nil, nil, false
	}
	return params, ret, true
}

// parseArkUIKeyGenerator reconstructs the key-generator arrow from its
// lambda method. Argument aliases a3.. are mapped to debug-info parameter
// names when available, otherwise to conventional item/index names.
func parseArkUIKeyGenerator(ctx *arkuiBuildCtx, m *abc.Method) ([]string, Expr, bool) {
	stmts, w, ok := ctx.builderStmts(m)
	if !ok {
		return nil, nil, false
	}
	n := 0
	if m.Code != nil {
		n = int(m.Code.NumArgs)
	}
	count := max(n-3, 0)
	debugNames := arkuiDebugRegisterNames(m)
	params := make([]string, count)
	renames := map[string]string{}
	used := map[string]bool{}
	for i := range count {
		argIdx := 3 + i
		name := debugNames[argIdx]
		if name == "" || !validIdent(name) || isReservedWord(name) || used[name] {
			switch i {
			case 0:
				name = "item"
			case 1:
				name = "index"
			default:
				name = "arg" + strconv.Itoa(i)
			}
			for used[name] {
				name += "_"
			}
		}
		used[name] = true
		params[i] = name
		renames[argVarName(argIdx)] = name
		if rendered, ok := w.renames[argVarName(argIdx)]; ok && rendered != "" {
			renames[rendered] = name
		}
	}
	if len(renames) > 0 {
		stmts = renameStmts(stmts, renames)
	}
	return arkuiParseKeyBody(ctx, stmts, params, m)
}

func arkuiDebugRegisterNames(m *abc.Method) map[int]string {
	out := map[int]string{}
	if m == nil || m.DebugInfo == nil {
		return out
	}
	byReg := map[int]map[string]bool{}
	for _, lv := range m.DebugInfo.Locals {
		if lv.Register < 0 {
			continue
		}
		name := strings.TrimSpace(lv.Name)
		if !validIdent(name) || isReservedWord(name) || name == "this" || name == "arguments" || strings.HasPrefix(name, "$") {
			continue
		}
		r := int(lv.Register)
		if byReg[r] == nil {
			byReg[r] = map[string]bool{}
		}
		byReg[r][name] = true
	}
	for r, names := range byReg {
		if len(names) != 1 {
			continue
		}
		for name := range names {
			out[r] = name
		}
	}
	return out
}

// arkuiItemBuilderParams derives the item-builder arrow parameters from the
// free variables of the item's component tree, preferring names that also
// appear in the key-generator signature (which carries debug parameter names).
func arkuiItemBuilderParams(children []*arkuiBuildNode, keyParams, itemHints []string) []string {
	free := map[string]bool{}
	order := []string{}
	var walkExpr func(Expr)
	seen := map[Expr]bool{}
	mark := func(name string) {
		if name == "" || name == "this" || name == "undefined" || name == "null" || name == "true" || name == "false" || strings.HasPrefix(name, "$") || isReservedWord(name) {
			return
		}
		if !free[name] {
			free[name] = true
			order = append(order, name)
		}
	}
	walkExpr = func(e Expr) {
		if e == nil || seen[e] {
			return
		}
		seen[e] = true
		switch x := e.(type) {
		case *Var:
			mark(x.Name)
		case *Prop:
			walkExpr(x.Obj)
		case *Index:
			walkExpr(x.Obj)
			walkExpr(x.Idx)
		case *Call:
			walkExpr(x.Callee)
			for _, a := range x.Args {
				walkExpr(a)
			}
		case *New:
			walkExpr(x.Callee)
			for _, a := range x.Args {
				walkExpr(a)
			}
		case *Bin:
			walkExpr(x.L)
			walkExpr(x.R)
		case *Un:
			walkExpr(x.X)
		case *Ternary:
			walkExpr(x.Cond)
			walkExpr(x.Then)
			walkExpr(x.Else)
		case *ObjectLit:
			for _, f := range x.Fields {
				walkExpr(f.Value)
			}
		case *ArrayLit:
			for _, el := range x.Elems {
				walkExpr(el)
			}
		case *Await:
			walkExpr(x.X)
		case *Cast:
			walkExpr(x.X)
		case *ProtocolExpr:
			walkExpr(x.Target)
		}
	}
	var walkStmt func(Stmt)
	var walkStmts func([]Stmt)
	walkStmts = func(list []Stmt) {
		for _, st := range list {
			walkStmt(st)
		}
	}
	walkStmt = func(st Stmt) {
		switch x := st.(type) {
		case *Let:
			walkExpr(x.Value)
		case *Assign:
			if _, ok := x.Target.(*Var); !ok {
				walkExpr(x.Target)
			}
			walkExpr(x.Value)
		case *ExprStmt:
			walkExpr(x.Value)
		case *Return:
			walkExpr(x.Value)
		case *Throw:
			walkExpr(x.Value)
		case *If:
			walkExpr(x.Cond)
			walkStmts(x.Then)
			walkStmts(x.Else)
		case *While:
			walkExpr(x.Cond)
			walkStmts(x.Body)
		case *DoWhile:
			walkExpr(x.Cond)
			walkStmts(x.Body)
		case *For:
			walkStmts(x.Init)
			walkExpr(x.Cond)
			walkStmts(x.Post)
			walkStmts(x.Body)
		case *ForOf:
			walkExpr(x.Iterable)
			walkStmts(x.Body)
		case *Switch:
			walkExpr(x.Discriminant)
			for _, c := range x.Cases {
				walkExpr(c.Value)
				walkStmts(c.Body)
			}
		case *Try:
			walkStmts(x.Body)
			for _, c := range x.Catches {
				walkStmts(c.Body)
			}
			walkStmts(x.Finally)
		}
	}
	var walkNode func(*arkuiBuildNode)
	walkNode = func(n *arkuiBuildNode) {
		if n == nil {
			return
		}
		for _, e := range n.Args {
			walkExpr(e)
		}
		for _, a := range n.Attrs {
			for _, e := range a.Args {
				walkExpr(e)
			}
		}
		walkExpr(n.IfCond)
		walkExpr(n.ForEachArr)
		walkExpr(n.ForEachKey)
		walkStmts(n.Raw)
		walkStmts(n.RawBefore)
		walkStmts(n.RawAfter)
		for _, ch := range n.IfThen {
			walkNode(ch)
		}
		for _, ch := range n.IfElse {
			walkNode(ch)
		}
		for _, ch := range n.Children {
			walkNode(ch)
		}
	}
	for _, ch := range children {
		walkNode(ch)
	}
	var params []string
	used := map[string]bool{}
	for _, p := range keyParams {
		if free[p] && !used[p] {
			params = append(params, p)
			used[p] = true
		}
	}
	for _, p := range itemHints {
		if free[p] && !used[p] {
			params = append(params, p)
			used[p] = true
		}
	}
	if len(params) == 0 {
		for _, name := range order {
			if used[name] {
				continue
			}
			r := rune(name[0])
			if r >= 'A' && r <= 'Z' {
				continue
			}
			params = append(params, name)
			used[name] = true
		}
	}
	return params
}

func arkuiDeepRenderFunction(ctx *arkuiBuildCtx, ref arkuiLambdaRef, comp string, locals map[string]*arkuiLocalBinding) (arkuiLambdaRef, bool) {
	if comp != "ListItem" {
		return arkuiLambdaRef{}, false
	}
	stmts, _, ok := ctx.lambdaStmts(ref)
	if !ok {
		return arkuiLambdaRef{}, false
	}
	var fnExpr Expr
	found := 0
	for _, raw := range stmts {
		switch x := raw.(type) {
		case *Comment:
			continue
		case *Return:
			if x.Value == nil {
				continue
			}
			return arkuiLambdaRef{}, false
		case *ExprStmt:
			call, ok := x.Value.(*Call)
			if !ok {
				continue
			}
			prop, ok := call.Callee.(*Prop)
			if !ok {
				continue
			}
			if prop.Name == "create" && len(call.Args) == 2 {
				recv, ok := prop.Obj.(*Var)
				if !ok || recv.Name != comp {
					return arkuiLambdaRef{}, false
				}
				flag, ok := call.Args[1].(*Const)
				if !ok || flag.Text != "true" {
					return arkuiLambdaRef{}, false
				}
				fnExpr = call.Args[0]
				found++
				continue
			}
			// ViewStackProcessor access-recording scaffolding is ignored.
			if obj, ok := prop.Obj.(*Var); ok && obj.Name == "ViewStackProcessor" {
				continue
			}
			return arkuiLambdaRef{}, false
		case *If:
			// The wrapper sometimes guards a matching ListItem.pop().
			if arkuiIsEmptyDeepPopIf(x, comp) {
				continue
			}
			return arkuiLambdaRef{}, false
		default:
			return arkuiLambdaRef{}, false
		}
	}
	if found != 1 || fnExpr == nil {
		return arkuiLambdaRef{}, false
	}
	deep, ok := ctx.callableFromExpr(fnExpr, locals)
	if !ok || deep.method == ctx.result.InitialRender {
		return arkuiLambdaRef{}, false
	}
	if deep.method != nil && ref.method != nil && deep.method == ref.method {
		return arkuiLambdaRef{}, false
	}
	if deep.arrow != nil && ref.arrow != nil && deep.arrow == ref.arrow {
		return arkuiLambdaRef{}, false
	}
	return deep, true
}

func arkuiIsEmptyDeepPopIf(s *If, comp string) bool {
	if s == nil {
		return false
	}
	subThen := substantiveStmts(s.Then)
	subElse := substantiveStmts(s.Else)
	if len(subElse) != 0 || len(subThen) != 1 {
		return false
	}
	es, ok := subThen[0].(*ExprStmt)
	if !ok {
		return false
	}
	call, ok := es.Value.(*Call)
	if !ok {
		return false
	}
	prop, ok := call.Callee.(*Prop)
	if !ok || prop.Name != "pop" || len(call.Args) != 0 {
		return false
	}
	recv, ok := prop.Obj.(*Var)
	return ok && recv.Name == comp
}

func arkuiStmtsHaveDeepCreate(stmts []Stmt, comp string) bool {
	var contains func([]Stmt) bool
	contains = func(list []Stmt) bool {
		for _, s := range list {
			switch x := s.(type) {
			case *ExprStmt:
				call, ok := x.Value.(*Call)
				if !ok {
					continue
				}
				prop, ok := call.Callee.(*Prop)
				if !ok {
					continue
				}
				if prop.Name == "create" && len(call.Args) >= 2 {
					recv, ok := prop.Obj.(*Var)
					if ok && recv.Name == comp {
						if flag, ok := call.Args[1].(*Const); ok && flag.Text == "true" {
							return true
						}
					}
				}
				if prop.Name == "observeComponentCreation2" {
					return false
				}
			case *If:
				if contains(x.Then) || contains(x.Else) {
					return true
				}
			}
		}
		return false
	}
	return contains(stmts)
}

func arkuiIsDeepWrapper(ctx *arkuiBuildCtx, m *abc.Method, comp string, deep *abc.Method) bool {
	if m == nil || deep == nil {
		return false
	}
	stmts, _, ok := renderedStmtsFor(ctx.f, m, ctx.cache)
	if !ok {
		return false
	}
	var contains func([]Stmt) bool
	contains = func(list []Stmt) bool {
		for _, s := range list {
			switch x := s.(type) {
			case *ExprStmt:
				call, ok := x.Value.(*Call)
				if !ok {
					continue
				}
				prop, ok := call.Callee.(*Prop)
				if !ok || prop.Name != "create" || len(call.Args) < 2 {
					continue
				}
				recv, ok := prop.Obj.(*Var)
				if !ok || recv.Name != comp {
					continue
				}
				fnVar, ok := call.Args[0].(*Var)
				if !ok {
					continue
				}
				if ctx.byName[fnVar.Name] == deep {
					if flag, ok := call.Args[1].(*Const); ok && flag.Text == "true" {
						return true
					}
				}
			case *If:
				if contains(x.Then) || contains(x.Else) {
					return true
				}
			}
		}
		return false
	}
	return contains(stmts)
}

func (ctx *arkuiBuildCtx) arkuiRefIsDeepWrapper(wref, deepRef arkuiLambdaRef, comp string, locals map[string]*arkuiLocalBinding) bool {
	if !wref.valid() || !deepRef.valid() {
		return false
	}
	if wref.method != nil && deepRef.method != nil && wref.method == deepRef.method {
		return false
	}
	if wref.arrow != nil && deepRef.arrow != nil && wref.arrow == deepRef.arrow {
		return false
	}
	if wref.method != nil && deepRef.method != nil {
		if arkuiIsDeepWrapper(ctx, wref.method, comp, deepRef.method) {
			return true
		}
	}
	stmts, _, ok := ctx.lambdaStmts(wref)
	if !ok {
		return false
	}
	return arkuiStmtsHaveDeepCreate(stmts, comp)
}

func parseArkUIDeepRenderNode(ctx *arkuiBuildCtx, ref, deepRef arkuiLambdaRef, comp string, locals map[string]*arkuiLocalBinding) (*arkuiBuildNode, bool) {
	stmts, _, ok := ctx.lambdaStmts(deepRef)
	if !ok {
		return nil, false
	}
	filtered := make([]Stmt, 0, len(stmts))
	for _, raw := range stmts {
		if es, ok := raw.(*ExprStmt); ok {
			if call, ok := es.Value.(*Call); ok {
				skip := false
				if prop, ok := call.Callee.(*Prop); ok {
					if obj, ok := prop.Obj.(*Var); ok && obj.Name == "ViewStackProcessor" {
						skip = true
					}
				}
				if !skip {
					var calleeExpr Expr
					switch callee := call.Callee.(type) {
					case *Var:
						calleeExpr = callee
					case *Prop:
						if recv, ok := callee.Obj.(*Var); ok && recv.Name == "this" {
							calleeExpr = varExpr(callee.Name)
						}
					}
					if calleeExpr != nil {
						if wref, ok := ctx.callableFromExpr(calleeExpr, locals); ok {
							if ctx.arkuiRefIsDeepWrapper(wref, deepRef, comp, locals) {
								ctx.markRef(wref)
								skip = true
							}
						}
					}
				}
				if skip {
					continue
				}
			}
		}
		filtered = append(filtered, raw)
	}
	childLocals := map[string]*arkuiLocalBinding(nil)
	if deepRef.arrow != nil {
		childLocals = locals
	}
	children, _ := parseArkUISequence(ctx, filtered, comp, childLocals)
	ctx.markRef(deepRef)
	ctx.markRef(ref)
	return &arkuiBuildNode{Name: comp, Children: children}, true
}

func inlineTempsExpr(e Expr, st *builderLambdaState) Expr {
	switch x := e.(type) {
	case nil:
		return nil
	case *Var:
		if value, ok := st.temps[x.Name]; ok {
			st.declaredUse[x.Name]++
			return value
		}
		if st.declaredNil[x.Name] {
			st.bad = true
		}
		return x
	case *Const, *Raw:
		return x
	case *Prop:
		obj := inlineTempsExpr(x.Obj, st)
		if obj == x.Obj {
			return x
		}
		return &Prop{Obj: obj, Name: x.Name}
	case *Index:
		obj := inlineTempsExpr(x.Obj, st)
		idx := inlineTempsExpr(x.Idx, st)
		if obj == x.Obj && idx == x.Idx {
			return x
		}
		return &Index{Obj: obj, Idx: idx}
	case *Call:
		callee := inlineTempsExpr(x.Callee, st)
		args := make([]Expr, len(x.Args))
		changed := callee != x.Callee
		for i, a := range x.Args {
			args[i] = inlineTempsExpr(a, st)
			if args[i] != a {
				changed = true
			}
		}
		if !changed {
			return x
		}
		return &Call{Callee: callee, Args: args}
	case *New:
		callee := inlineTempsExpr(x.Callee, st)
		args := make([]Expr, len(x.Args))
		changed := callee != x.Callee
		for i, a := range x.Args {
			args[i] = inlineTempsExpr(a, st)
			if args[i] != a {
				changed = true
			}
		}
		if !changed {
			return x
		}
		return &New{Callee: callee, Args: args}
	case *Bin:
		l := inlineTempsExpr(x.L, st)
		r := inlineTempsExpr(x.R, st)
		if l == x.L && r == x.R {
			return x
		}
		return &Bin{Op: x.Op, L: l, R: r}
	case *Un:
		v := inlineTempsExpr(x.X, st)
		if v == x.X {
			return x
		}
		return &Un{Op: x.Op, X: v}
	case *Ternary:
		c := inlineTempsExpr(x.Cond, st)
		t := inlineTempsExpr(x.Then, st)
		f := inlineTempsExpr(x.Else, st)
		if c == x.Cond && t == x.Then && f == x.Else {
			return x
		}
		return &Ternary{Cond: c, Then: t, Else: f}
	case *ObjectLit:
		fields := make([]ObjectField, len(x.Fields))
		changed := false
		for i, f := range x.Fields {
			fields[i] = ObjectField{Key: f.Key, Value: inlineTempsExpr(f.Value, st)}
			if fields[i].Value != f.Value {
				changed = true
			}
		}
		if !changed {
			return x
		}
		return &ObjectLit{Fields: fields}
	case *ArrayLit:
		elems := make([]Expr, len(x.Elems))
		changed := false
		for i, e := range x.Elems {
			elems[i] = inlineTempsExpr(e, st)
			if elems[i] != e {
				changed = true
			}
		}
		if !changed {
			return x
		}
		return &ArrayLit{Elems: elems, Spread: x.Spread}
	case *Await:
		v := inlineTempsExpr(x.X, st)
		if v == x.X {
			return x
		}
		return &Await{X: v}
	case *Cast:
		v := inlineTempsExpr(x.X, st)
		if v == x.X {
			return x
		}
		return &Cast{X: v, Type: x.Type}
	case *ProtocolExpr:
		target := inlineTempsExpr(x.Target, st)
		if target == x.Target {
			return x
		}
		return &ProtocolExpr{Kind: x.Kind, Target: target, Variant: x.Variant}
	}
	return e
}

func exprHasSideEffect(e Expr) bool {
	switch x := e.(type) {
	case nil, *Const, *Var:
		return false
	case *Prop:
		return exprHasSideEffect(x.Obj)
	case *Index:
		return exprHasSideEffect(x.Obj) || exprHasSideEffect(x.Idx)
	case *Un:
		return exprHasSideEffect(x.X)
	case *Bin:
		return exprHasSideEffect(x.L) || exprHasSideEffect(x.R)
	case *Ternary:
		return exprHasSideEffect(x.Cond) || exprHasSideEffect(x.Then) || exprHasSideEffect(x.Else)
	case *ObjectLit:
		for _, f := range x.Fields {
			if exprHasSideEffect(f.Value) {
				return true
			}
		}
		return false
	case *ArrayLit:
		return slices.ContainsFunc(x.Elems, exprHasSideEffect)
	case *Cast:
		return exprHasSideEffect(x.X)
	case *Call, *New, *Await, *ProtocolExpr, *Raw:
		return true
	}
	return true
}

func exprHasLocalVar(e Expr, names map[string]bool) bool {
	found := false
	var walk func(Expr)
	walk = func(e Expr) {
		if found || e == nil {
			return
		}
		switch x := e.(type) {
		case *Var:
			if names[x.Name] {
				found = true
			}
		case *Prop:
			walk(x.Obj)
		case *Index:
			walk(x.Obj)
			walk(x.Idx)
		case *Call:
			walk(x.Callee)
			for _, a := range x.Args {
				walk(a)
			}
		case *New:
			walk(x.Callee)
			for _, a := range x.Args {
				walk(a)
			}
		case *Bin:
			walk(x.L)
			walk(x.R)
		case *Un:
			walk(x.X)
		case *Ternary:
			walk(x.Cond)
			walk(x.Then)
			walk(x.Else)
		case *ObjectLit:
			for _, f := range x.Fields {
				walk(f.Value)
			}
		case *ArrayLit:
			for _, e := range x.Elems {
				walk(e)
			}
		case *Await:
			walk(x.X)
		case *Cast:
			walk(x.X)
		case *ProtocolExpr:
			walk(x.Target)
		}
	}
	walk(e)
	return found
}

func arkuiRenderStmtsTrimmed(stmts []Stmt, indent int) string {
	var b strings.Builder
	writeStmts(&b, stmts, indent)
	return strings.TrimSuffix(b.String(), "\n")
}

func writeArkUIBuildMethod(b *strings.Builder, roots []*arkuiBuildNode) {
	b.WriteString("  build() {\n")
	for _, n := range roots {
		if n == nil || n.skip {
			continue
		}
		writeArkUIComponentNode(b, n, 2)
		b.WriteByte('\n')
	}
	b.WriteString("  }\n\n")
}

func writeArkUIFnParams(b *strings.Builder, params []string) {
	for i, p := range params {
		if i > 0 {
			b.WriteString(", ")
		}
		b.WriteString(p)
		b.WriteString(": any")
	}
}

func writeArkUIChildren(b *strings.Builder, children []*arkuiBuildNode, indent int) {
	for _, ch := range children {
		if ch == nil || ch.skip {
			continue
		}
		writeArkUIComponentNode(b, ch, indent)
		b.WriteByte('\n')
	}
}

func writeArkUIComponentNode(b *strings.Builder, n *arkuiBuildNode, indent int) {
	if n == nil || n.skip {
		return
	}
	if len(n.Raw) > 0 {
		var tmp strings.Builder
		writeStmts(&tmp, n.Raw, indent)
		for _, ch := range n.Children {
			if ch == nil || ch.skip {
				continue
			}
			writeArkUIComponentNode(&tmp, ch, indent)
			tmp.WriteByte('\n')
		}
		b.WriteString(strings.TrimSuffix(tmp.String(), "\n"))
		return
	}
	if len(n.RawBefore) > 0 {
		var tmp strings.Builder
		writeStmts(&tmp, n.RawBefore, indent)
		b.WriteString(tmp.String())
	}
	writeTail := func() {
		if len(n.RawAfter) > 0 {
			b.WriteByte('\n')
			b.WriteString(arkuiRenderStmtsTrimmed(n.RawAfter, indent))
		}
	}
	if n.Name == "If" && n.IfCond != nil {
		writeIndent(b, indent)
		b.WriteString("if (")
		writeChild(b, n.IfCond, 0)
		b.WriteString(") {\n")
		writeArkUIChildren(b, n.IfThen, indent+1)
		writeIndent(b, indent)
		if len(n.IfElse) > 0 {
			b.WriteString("} else {\n")
			writeArkUIChildren(b, n.IfElse, indent+1)
			writeIndent(b, indent)
		}
		b.WriteByte('}')
		writeTail()
		return
	}
	if n.Name == "ForEach" && (n.ForEachArr != nil || n.ForEachKey != nil) {
		writeIndent(b, indent)
		b.WriteString("ForEach(")
		writeChild(b, n.ForEachArr, 0)
		b.WriteString(", (")
		writeArkUIFnParams(b, n.ForEachParams)
		b.WriteString(") => {\n")
		writeArkUIChildren(b, n.Children, indent+1)
		writeIndent(b, indent)
		b.WriteByte('}')
		if n.ForEachKey != nil {
			b.WriteString(", (")
			writeArkUIFnParams(b, n.ForEachKeyPar)
			b.WriteString(") => ")
			writeChild(b, n.ForEachKey, 0)
		}
		b.WriteByte(')')
		writeTail()
		return
	}
	writeIndent(b, indent)
	b.WriteString(n.Name)
	b.WriteByte('(')
	writeArgs(b, n.Args)
	b.WriteByte(')')
	if len(n.Children) > 0 {
		b.WriteString(" {\n")
		writeArkUIChildren(b, n.Children, indent+1)
		writeIndent(b, indent)
		b.WriteByte('}')
	}
	for _, a := range n.Attrs {
		b.WriteByte('.')
		b.WriteString(a.Name)
		b.WriteByte('(')
		writeArgs(b, a.Args)
		b.WriteByte(')')
	}
	writeTail()
}

func buildArkUIPagePlan(f *abc.File, c *abc.Class, info arkuiClassInfo, names methodNames, cache *methodCache) *arkuiPagePlan {
	info = arkuiAugmentClassInfo(f, c, info, cache)
	if !info.Struct {
		return nil
	}
	build := reconstructArkUIBuild(f, c, names, cache)
	if build == nil {
		return nil
	}
	builderBodies := reconstructArkUIBuilderMethods(f, c, names, cache, build)
	plan := &arkuiPagePlan{
		build:         build,
		skip:          map[*abc.Method]bool{build.InitialRender: true},
		ctorFilter:    map[*abc.Method]bool{},
		builderBodies: builderBodies,
		suppressMain:  arkuiSuppressModuleMain(f, c, cache),
	}
	for m, body := range builderBodies {
		cache.setArkuiBuilderBody(m, body)
	}
	for lm := range build.BuilderLambdas {
		plan.skip[lm] = true
	}
	for _, m := range c.Methods {
		if m == nil || plan.skip[m] {
			continue
		}
		mn, ok := names.byPtr[m]
		if !ok {
			continue
		}
		switch {
		case mn == "rerender":
			if arkuiIsCompilerRerender(f, m, cache) {
				plan.skip[m] = true
			}
		case mn == arkuiEntryMarkerMethod:
			if arkuiIsCompilerGetEntryName(f, m, cache) {
				plan.skip[m] = true
			}
		case mn == arkuiV2ResetMethod:
			plan.skip[m] = true
		case m.IsConstructor() || mn == "constructor":
			if arkuiIsCompilerConstructor(f, m, cache) {
				if arkuiFilteredConstructorEmpty(f, m, cache) {
					plan.skip[m] = true
				} else {
					plan.ctorFilter[m] = true
				}
			}
		}
	}
	// Route/registration lambdas are compiler-only when nothing that remains
	// references them. The empty finalizeConstruction stub and the lambda that
	// constructs the page instance for registerNamedRoute match this shape.
	candidates := map[*abc.Method]bool{}
	for _, m := range c.Methods {
		if m == nil || plan.skip[m] {
			continue
		}
		mn, ok := names.byPtr[m]
		if !ok || !strings.HasPrefix(mn, "$lambda") {
			continue
		}
		if arkuiIsEmptyLambda(f, m, cache) || arkuiIsRouteCtorLambda(f, m, cache) {
			candidates[m] = true
		}
	}
	if len(candidates) > 0 {
		refs := map[string]bool{}
		for _, m := range c.Methods {
			if m == nil || plan.skip[m] || candidates[m] {
				continue
			}
			mn, ok := names.byPtr[m]
			if !ok {
				continue
			}
			if plan.suppressMain && mn == "$moduleMain" {
				continue
			}
			if m.Name == "func_main_0" && plan.suppressMain {
				continue
			}
			stmts, _, ok := renderedStmtsFor(f, m, cache)
			if !ok {
				continue
			}
			for n := range referencedNames(stmts) {
				refs[n] = true
			}
		}
		for m := range candidates {
			if !refs[names.byPtr[m]] {
				plan.skip[m] = true
			}
		}
	}
	return plan
}

func substantiveStmts(stmts []Stmt) []Stmt {
	out := make([]Stmt, 0, len(stmts))
	for _, s := range stmts {
		switch x := s.(type) {
		case *Comment:
			continue
		case *Return:
			if x.Value == nil {
				continue
			}
		}
		out = append(out, s)
	}
	return out
}

func arkuiIsCompilerRerender(f *abc.File, m *abc.Method, cache *methodCache) bool {
	stmts, _, ok := renderedStmtsFor(f, m, cache)
	if !ok {
		return false
	}
	sub := substantiveStmts(stmts)
	if len(sub) != 1 {
		return false
	}
	es, ok := sub[0].(*ExprStmt)
	if !ok {
		return false
	}
	call, ok := es.Value.(*Call)
	if !ok {
		return false
	}
	prop, ok := call.Callee.(*Prop)
	if !ok || prop.Name != "updateDirtyElements" || len(call.Args) != 0 {
		return false
	}
	recv, ok := prop.Obj.(*Var)
	if !ok {
		return false
	}
	return recv.Name == "this" || isArgVarName(recv.Name) || strings.HasPrefix(recv.Name, "$capture_")
}

func arkuiIsCompilerGetEntryName(f *abc.File, m *abc.Method, cache *methodCache) bool {
	stmts, _, ok := renderedStmtsFor(f, m, cache)
	if !ok {
		return false
	}
	sub := substantiveStmts(stmts)
	if len(sub) != 1 {
		return false
	}
	ret, ok := sub[0].(*Return)
	if !ok {
		return false
	}
	c, ok := ret.Value.(*Const)
	if !ok {
		return false
	}
	if _, err := strconv.Unquote(c.Text); err != nil {
		return false
	}
	return true
}

func arkuiIsEmptyLambda(f *abc.File, m *abc.Method, cache *methodCache) bool {
	stmts, _, ok := renderedStmtsFor(f, m, cache)
	if !ok {
		return false
	}
	sub := substantiveStmts(stmts)
	if len(sub) != 0 {
		return false
	}
	// Reject an empty method whose AST failed to decompile or has no return;
	// compiler stubs consist of a bare return.
	e := cache.get(f, m)
	if e == nil || e.res == nil || len(e.res.Stmts) == 0 {
		return false
	}
	return true
}

func arkuiIsRouteCtorLambda(f *abc.File, m *abc.Method, cache *methodCache) bool {
	e := cache.get(f, m)
	if e == nil || e.err != nil || e.res == nil {
		return false
	}
	stmts, _, ok := renderedStmtsFor(f, m, cache)
	if !ok {
		return false
	}
	sub := substantiveStmts(stmts)
	if len(sub) != 1 {
		return false
	}
	ret, ok := sub[0].(*Return)
	if !ok {
		return false
	}
	nw, ok := ret.Value.(*New)
	if !ok || len(nw.Args) != 2 {
		return false
	}
	callee, ok := nw.Callee.(*Var)
	if !ok || callee.Name == "" {
		return false
	}
	if _, ok := nw.Args[0].(*Const); !ok {
		return false
	}
	obj, ok := nw.Args[1].(*ObjectLit)
	if !ok || len(obj.Fields) != 0 {
		return false
	}
	return true
}

func arkuiIsSuperCall(e Expr) bool {
	call, ok := e.(*Call)
	if !ok {
		return false
	}
	switch c := call.Callee.(type) {
	case *Var:
		return c.Name == "super"
	case *Raw:
		return strings.HasPrefix(strings.TrimSpace(c.Text), "super(")
	}
	return false
}

func arkuiIsThisCall(e Expr, name string) bool {
	call, ok := e.(*Call)
	if !ok {
		return false
	}
	prop, ok := call.Callee.(*Prop)
	if !ok || prop.Name != name {
		return false
	}
	v, ok := prop.Obj.(*Var)
	return ok && v.Name == "this"
}

func isScaffoldLocalName(name string) bool {
	return name == "elmtId" || name == "paramsLambda"
}

func arkuiIsCompilerConstructor(f *abc.File, m *abc.Method, cache *methodCache) bool {
	stmts, _, ok := renderedStmtsFor(f, m, cache)
	if !ok {
		return false
	}
	if hasConstructorReceiverCell(stmts) {
		return true
	}
	for _, s := range stmts {
		switch x := s.(type) {
		case *Let:
			if isScaffoldLocalName(x.Name) {
				return true
			}
		case *Assign:
			if v, ok := x.Target.(*Var); ok && isScaffoldLocalName(v.Name) {
				return true
			}
		case *ExprStmt:
			if arkuiIsSuperCall(x.Value) || arkuiIsThisCall(x.Value, "finalizeConstruction") {
				return true
			}
		}
	}
	return false
}

// filterArkUIConstructorStmts removes compiler scaffolding from a template
// constructor while preserving user field initializers and other user code.
func filterArkUIConstructorStmts(stmts []Stmt) []Stmt {
	stmts, _ = normalizeConstructorReceiverCells(stmts)
	out := make([]Stmt, 0, len(stmts))
	for _, s := range stmts {
		switch x := s.(type) {
		case *Comment:
			continue
		case *Let:
			if isScaffoldLocalName(x.Name) {
				continue
			}
			out = append(out, s)
		case *Assign:
			if v, ok := x.Target.(*Var); ok && isScaffoldLocalName(v.Name) {
				continue
			}
			if p, ok := x.Target.(*Prop); ok {
				if v, ok := p.Obj.(*Var); ok && v.Name == "this" && p.Name == "paramsGenerator_" {
					continue
				}
			}
			out = append(out, s)
		case *ExprStmt:
			if arkuiIsSuperCall(x.Value) || arkuiIsThisCall(x.Value, "finalizeConstruction") || arkuiIsThisCall(x.Value, "setInitiallyProvidedValue") {
				continue
			}
			out = append(out, s)
		case *Return:
			if v, ok := x.Value.(*Var); ok && v.Name == "this" {
				continue
			}
			out = append(out, s)
		case *If:
			if arkuiScaffoldIf(x) {
				continue
			}
			out = append(out, s)
		default:
			out = append(out, s)
		}
	}
	return out
}

func arkuiScaffoldIf(s *If) bool {
	if len(s.Else) > 0 {
		// elmtId/paramsLambda default checks have a single assignment branch.
		if !arkuiOnlyScaffoldStmts(s.Then) || !arkuiOnlyScaffoldStmts(s.Else) {
			return false
		}
	}
	if !arkuiOnlyScaffoldStmts(s.Then) {
		return false
	}
	if len(s.Else) > 0 && !arkuiOnlyScaffoldStmts(s.Else) {
		return false
	}
	return arkuiConditionMentionsScaffold(s.Cond)
}

func arkuiConditionMentionsScaffold(e Expr) bool {
	found := false
	var walk func(Expr)
	walk = func(e Expr) {
		if found || e == nil {
			return
		}
		switch x := e.(type) {
		case *Var:
			if isScaffoldLocalName(x.Name) || isArgVarName(x.Name) {
				found = true
			}
		case *Prop:
			if x.Name == "paramsGenerator_" {
				found = true
			}
			walk(x.Obj)
		case *Index:
			walk(x.Obj)
			walk(x.Idx)
		case *Call:
			walk(x.Callee)
			for _, a := range x.Args {
				walk(a)
			}
		case *New:
			walk(x.Callee)
			for _, a := range x.Args {
				walk(a)
			}
		case *Bin:
			walk(x.L)
			walk(x.R)
		case *Un:
			walk(x.X)
		case *Ternary:
			walk(x.Cond)
			walk(x.Then)
			walk(x.Else)
		case *Cast:
			walk(x.X)
		case *Await:
			walk(x.X)
		}
	}
	walk(e)
	return found
}

func arkuiOnlyScaffoldStmts(stmts []Stmt) bool {
	if len(stmts) == 0 {
		return false
	}
	for _, s := range stmts {
		switch x := s.(type) {
		case *Comment:
			continue
		case *Assign:
			switch t := x.Target.(type) {
			case *Var:
				if !isScaffoldLocalName(t.Name) {
					return false
				}
			case *Prop:
				v, ok := t.Obj.(*Var)
				if !ok || v.Name != "this" || t.Name != "paramsGenerator_" {
					return false
				}
			default:
				return false
			}
		case *Let:
			if !isScaffoldLocalName(x.Name) {
				return false
			}
		default:
			return false
		}
	}
	return true
}

func arkuiFilteredConstructorEmpty(f *abc.File, m *abc.Method, cache *methodCache) bool {
	e := cache.get(f, m)
	if e == nil || e.err != nil || e.res == nil {
		return true
	}
	w := planBodyRewrite(m, e.res)
	base := e.res.Stmts
	if len(w.aliases) > 0 {
		base = dropReceiverAliasStmts(base, w.aliases)
	}
	stmts := renameStmts(base, w.renames)
	filtered := filterArkUIConstructorStmts(stmts)
	return len(substantiveStmts(filtered)) == 0
}

// arkuiSuppressModuleMain reports whether the module initializer consists
// solely of compiler route/finalizeConstruction/registration scaffolding for an
// ArkUI page.
func arkuiSuppressModuleMain(f *abc.File, c *abc.Class, cache *methodCache) bool {
	if f == nil || c == nil || cache == nil {
		return false
	}
	info := arkuiAugmentClassInfo(f, c, arkuiClassInfoFor(f, c), cache)
	if !info.Struct {
		return false
	}
	for _, m := range c.Methods {
		if m == nil || m.Name != "func_main_0" || m.Code == nil {
			continue
		}
		stmts, _, ok := renderedStmtsFor(f, m, cache)
		if !ok {
			continue
		}
		if arkuiBoilerplateModuleMain(c.Name, stmts) {
			return true
		}
	}
	return false
}

func arkuiBoilerplateModuleMain(className string, stmts []Stmt) bool {
	saw := false
	for _, s := range stmts {
		if !arkuiBoilerplateModuleMainStmt(s, className, &saw) {
			return false
		}
	}
	return saw
}

func arkuiProtoMethodAssign(t *Prop, value Expr, className string) bool {
	val, ok := value.(*Var)
	if !ok || !arkuiProtoWiringValueNameMatch(t.Name, val.Name) {
		return false
	}
	if root, ok := t.Obj.(*Var); ok {
		// Static registration: Index.getEntryName = getEntryName.
		return className != "" && root.Name == className
	}
	proto, ok := t.Obj.(*Prop)
	if !ok || proto.Name != "prototype" {
		return false
	}
	root, ok := proto.Obj.(*Var)
	return ok && className != "" && root.Name == className
}

func arkuiBoilerplateModuleMainStmt(s Stmt, className string, saw *bool) bool {
	switch x := s.(type) {
	case *Comment:
		return true
	case *Return:
		return x.Value == nil
	case *Let:
		if x.Name == "" {
			return false
		}
		if x.Value == nil {
			return true
		}
		if isArgVarName(x.Name) || strings.HasPrefix(x.Name, "$") {
			return arkuiFinalizeCheckExpr(x.Value)
		}
		if v, ok := x.Value.(*Var); ok && v.Name == "ViewPU" {
			return true
		}
		return false
	case *Assign:
		switch t := x.Target.(type) {
		case *Prop:
			v, ok := t.Obj.(*Var)
			if ok && v.Name == "exports" && t.Name == "default" {
				*saw = true
				return true
			}
			if arkuiProtoMethodAssign(t, x.Value, className) {
				return true
			}
			return false
		case *Var:
			if strings.HasPrefix(t.Name, "$acc") {
				return x.Value != nil
			}
			if v, ok := x.Value.(*Var); ok && (v.Name == "Reflect" || isLikelyClassName(t.Name) || isLikelyClassName(v.Name)) {
				return true
			}
			return false
		default:
			return false
		}
	case *ExprStmt:
		call, ok := x.Value.(*Call)
		if !ok {
			return false
		}
		prop, ok := call.Callee.(*Prop)
		if ok {
			switch prop.Name {
			case "set":
				if v, ok := prop.Obj.(*Var); ok && v.Name == "Reflect" {
					*saw = true
					return true
				}
				return false
			case "call":
				if v, ok := prop.Obj.(*Var); ok && v.Name == "static_initializer" {
					return true
				}
				return false
			}
			return false
		}
		if callee, ok := call.Callee.(*Var); ok {
			switch callee.Name {
			case "registerNamedRoute":
				*saw = true
				return true
			case "Local":
				return true
			}
		}
		return false
	case *If:
		if !arkuiFinalizeCheckExpr(x.Cond) {
			return false
		}
		for _, inner := range x.Then {
			if !arkuiBoilerplateModuleMainStmt(inner, className, saw) {
				return false
			}
		}
		for _, inner := range x.Else {
			if !arkuiBoilerplateModuleMainStmt(inner, className, saw) {
				return false
			}
		}
		return true
	}
	return false
}

func isLikelyClassName(s string) bool {
	if s == "" {
		return false
	}
	r := rune(s[0])
	return r >= 'A' && r <= 'Z'
}

func arkuiFinalizeCheckExpr(e Expr) bool {
	if e == nil {
		return false
	}
	if v, ok := e.(*Var); ok && strings.HasPrefix(v.Name, "$acc") {
		return true
	}
	text := exprString(e)
	return strings.Contains(text, "finalizeConstruction")
}
