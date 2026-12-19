package decomp

import (
	"fmt"
	"path"
	"slices"
	"strconv"
	"strings"

	"github.com/elnx/abdec/internal/abc"
)

// bodyRewrite describes the source-level adjustments applied to one method's
// cached decompilation right before rendering. The cached Result is never
// mutated: renames are applied to a copy-on-write statement tree.
type bodyRewrite struct {
	// renames maps an argument variable (a0, a1, ...) to the name used in the
	// rendered source, e.g. "this" for the receiver or a debug-info parameter.
	renames map[string]string
	// skipArg is the argument index bound to "this", or -1 when the receiver
	// was not inferred.
	skipArg int
	// aliases are lexical/capture cells that hold the receiver argument and are
	// rendered as this. Their declaration and top-level init are dropped.
	aliases map[string]bool
	// realParams reports that the method signature renders recovered source
	// parameters and the body must not emit the synthetic args alias prologue.
	realParams bool
	// params are the recovered source parameters in declaration order.
	params []argLocalParam
}

// paramList renders the method's parameter list. When no full set of source
// parameter names was recovered it keeps the variadic args signature that the
// body prologue binds from.
func (w bodyRewrite) paramList() string {
	if !w.realParams {
		return "...args: any[]"
	}
	parts := make([]string, len(w.params))
	for i, p := range w.params {
		typ := p.typ
		if typ == "" {
			typ = "any"
		}
		parts[i] = p.name + ": " + typ
	}
	return strings.Join(parts, ", ")
}

// planBodyRewrite infers the hidden receiver and resolves source parameter
// names for one method. It returns an empty rewrite when nothing applies.
func planBodyRewrite(m *abc.Method, r *Result) bodyRewrite {
	return planBodyRewriteWithGraph(m, r, nil)
}

// planBodyRewriteWithGraph is planBodyRewrite with the class closure graph
// available for parameter names recovered from captured-slot guards.
func planBodyRewriteWithGraph(m *abc.Method, r *Result, graph *closureGraph) bodyRewrite {
	return planBodyRewriteImpl(m, r, graph, nil)
}

// planBodyRewriteEntry reuses the entry's incrementally maintained identifier
// sets so repeated rewrite planning after lambda inlining does not rescan the
// caller's full statement tree each time.
func planBodyRewriteEntry(m *abc.Method, r *Result, graph *closureGraph, e *methodEntry) bodyRewrite {
	return planBodyRewriteImpl(m, r, graph, e)
}

func planBodyRewriteImpl(m *abc.Method, r *Result, graph *closureGraph, e *methodEntry) bodyRewrite {
	w := bodyRewrite{skipArg: -1}
	if m == nil || m.Code == nil || r == nil {
		return w
	}
	n := int(m.Code.NumArgs)
	if n <= 0 {
		return w
	}
	namesOf := func(stmts []Stmt) map[string]bool {
		if e != nil {
			return e.refNames()
		}
		return referencedNames(stmts)
	}
	bodyIdentsOf := func(stmts []Stmt) map[string]bool {
		if e != nil {
			return e.bodyIdentSet()
		}
		return bodyIdentNames(stmts)
	}
	var raw map[string]bool
	if e != nil {
		raw = e.rawNames()
	} else {
		raw = rawIdentRefs(r.Stmts)
	}
	recv := -1
	if idx, ok := inferReceiver(m, r.Stmts, n, raw); ok {
		recv = idx
	}
	names, hasParams := sourceParamNames(m, n, r.Decls)
	if hasParams {
		for i := range names {
			if i == recv {
				continue
			}
			if rawArgBlocked(r.Stmts, raw, argVarName(i)) {
				// Raw text that cannot be rewritten safely keeps the
				// argument from being renamed.
				hasParams = false
				break
			}
		}
	}
	hidden := hiddenArgCount(m, n)
	var realParams []argLocalParam
	useReal := false
	if !hasParams && n >= 3 && hidden == 3 {
		reserved := paramReservedNamesWith(m, r, bodyIdentsOf(r.Stmts))
		if bindings, ok := readArgLocals(m, hidden, reserved); ok {
			safe := true
			for i := hidden; i < n; i++ {
				if rawArgBlocked(r.Stmts, raw, argVarName(i)) {
					// Raw text that cannot be rewritten safely keeps this
					// argument out of a named signature parameter.
					safe = false
					break
				}
			}
			var refs map[string]bool
			if safe {
				refs = namesOf(r.Stmts)
				if refs["args"] {
					// The body itself refers to the variadic args binding.
					safe = false
				}
			}
			if safe {
				for i := range hidden {
					if i == recv {
						continue
					}
					if refs[argVarName(i)] || rawArgBlocked(r.Stmts, raw, argVarName(i)) {
						safe = false
						break
					}
				}
			}
			if safe {
				useReal = true
				realParams = bindings
			}
		}
	}
	if !hasParams && !useReal && hidden >= 0 && n > hidden {
		if bindings, ok := closureArgParamBindings(m, hidden, r, graph); ok {
			safe := true
			for i := hidden; i < n; i++ {
				if rawArgBlocked(r.Stmts, raw, argVarName(i)) {
					safe = false
					break
				}
			}
			var refs map[string]bool
			if safe {
				refs = namesOf(r.Stmts)
				if refs["args"] {
					safe = false
				}
			}
			if safe {
				for i := range hidden {
					if i == recv {
						continue
					}
					if refs[argVarName(i)] || rawArgBlocked(r.Stmts, raw, argVarName(i)) {
						safe = false
						break
					}
				}
			}
			if safe {
				useReal = true
				realParams = bindings
			}
		}
	}
	// When no parameter names were recovered at all, the arity alone still
	// determines the source parameter list. Synthesize deterministic names
	// only when debug info and the closure graph carried no argument-name
	// evidence: ambiguous, conflicting or shadowed recovered names must keep
	// failing closed to the variadic args signature.
	if !hasParams && !useReal && hidden == 3 && n >= hidden &&
		!debugArgNameEvidence(m, hidden) && !closureSynthesisBlocked(graph, m, hidden, r) &&
		!closureCapturesHiddenArg(graph, m, hidden, recv) {
		if bindings, ok := syntheticArgParamBindings(m, hidden, recv, r,
			namesOf(r.Stmts), raw, bodyIdentsOf(r.Stmts)); ok {
			// The argument layout is proven even when names were
			// synthesized, so metadata types remain usable evidence.
			paramTypes := inferMethodParamTypes(m)
			for i := range bindings {
				idx := hidden + i
				if idx >= 0 && idx < len(paramTypes) && paramTypes[idx] != "" {
					bindings[i].typ = paramTypes[idx]
				}
			}
			useReal = true
			realParams = bindings
		}
	}
	if recv < 0 && !hasParams && !useReal {
		return w
	}
	w.renames = map[string]string{}
	if recv >= 0 {
		w.renames[argVarName(recv)] = "this"
		w.skipArg = recv
		for alias, idx := range receiverAliases(r.Stmts, n) {
			if idx != recv || rawArgBlocked(r.Stmts, raw, alias) || alias == argVarName(recv) {
				continue
			}
			if w.aliases == nil {
				w.aliases = map[string]bool{}
			}
			w.aliases[alias] = true
			w.renames[alias] = "this"
		}
	}
	if useReal {
		w.realParams = true
		w.params = realParams
		for i, p := range realParams {
			w.renames[argVarName(hidden+i)] = p.name
		}
	} else if hasParams {
		for i, name := range names {
			if i == recv {
				// The receiver's binding is dropped and rendered as this.
				continue
			}
			w.renames[argVarName(i)] = name
		}
	}
	return w
}

// paramReservedNames lists identifiers a recovered source parameter must not
// collide with: hoisted locals, names already referenced or declared by the
// rendered body (including module bindings), and explicit debug parameters.
func paramReservedNames(m *abc.Method, r *Result) map[string]bool {
	var idents map[string]bool
	if r != nil {
		idents = bodyIdentNames(r.Stmts)
	}
	return paramReservedNamesWith(m, r, idents)
}

func paramReservedNamesWith(m *abc.Method, r *Result, idents map[string]bool) map[string]bool {
	reserved := map[string]bool{}
	if r != nil {
		for _, d := range r.Decls {
			if d != "" {
				reserved[d] = true
			}
		}
		for name := range idents {
			reserved[name] = true
		}
	}
	if m != nil {
		for _, p := range m.ParamNames() {
			if strings.TrimSpace(p) == "" {
				continue
			}
			reserved[p] = true
			if sanitized := sanitizeMember(p); sanitized != "" {
				reserved[sanitized] = true
			}
		}
	}
	return reserved
}

// bodyIdentNames collects variable reads and declarations appearing in a
// statement tree, including verbatim raw text identifiers.
func bodyIdentNames(stmts []Stmt) map[string]bool {
	names := referencedNames(stmts)
	forEachStmt(stmts, func(s Stmt) {
		switch x := s.(type) {
		case *Let:
			if x.Name != "" {
				names[x.Name] = true
			}
		case *Assign:
			if v, ok := x.Target.(*Var); ok && v.Name != "" {
				names[v.Name] = true
			}
		case *ForOf:
			if x.Decl != "" {
				names[x.Decl] = true
			}
		case *Try:
			for _, c := range x.Catches {
				if c.Param != "" {
					names[c.Param] = true
				}
			}
		}
	})
	return names
}

// closureArgParamBindings merges unambiguous DebugInfo.Locals argument names
// with names propagated from closure-graph guard/scope slots. It fails closed
// on conflicts, missing names, reserved identifiers, and name shadowing.
func closureArgParamBindings(m *abc.Method, hidden int, r *Result, graph *closureGraph) ([]argLocalParam, bool) {
	if m == nil || m.Code == nil || graph == nil || graph.argNames[m.ID] == nil {
		return nil, false
	}
	n := int(m.Code.NumArgs)
	if hidden < 0 || hidden >= n {
		return nil, false
	}
	count := n - hidden
	type debugBind struct {
		names map[string]bool
		types map[string]bool
		bad   bool
	}
	debug := make([]*debugBind, count)
	reservedRefs := paramReservedNames(m, r)
	if m.DebugInfo != nil {
		for _, lv := range m.DebugInfo.Locals {
			reg := int(lv.Register)
			if reg < hidden || reg >= n {
				continue
			}
			raw := strings.TrimSpace(lv.Name)
			if raw == "" {
				continue
			}
			idx := reg - hidden
			b := debug[idx]
			if b == nil {
				b = &debugBind{names: map[string]bool{}, types: map[string]bool{}}
				debug[idx] = b
			}
			if b.bad {
				continue
			}
			if isDebugHiddenArgName(raw) || isSyntheticParamName(m, raw) {
				b.bad = true
				continue
			}
			name := raw
			if !validIdent(name) || strings.HasPrefix(name, "$") || isReservedWord(name) ||
				name == "args" || name == "arguments" || name == "exports" || name == "globalThis" ||
				registerName(m, name) || (reservedRefs != nil && reservedRefs[name]) {
				b.bad = true
				continue
			}
			b.names[name] = true
			if len(b.names) > 1 {
				b.bad = true
				continue
			}
			if typ := sanitizeDebugType(lv.Type); typ != "" {
				b.types[typ] = true
			}
		}
	}
	declared := paramDeclaredReservedNames(m, r)
	used := map[string]bool{}
	out := make([]argLocalParam, count)
	for i := range count {
		arg := hidden + i
		debugName := ""
		typ := ""
		if b := debug[i]; b != nil {
			if b.bad || len(b.names) > 1 {
				return nil, false
			}
			for name := range b.names {
				debugName = name
			}
			if len(b.types) == 1 {
				for t := range b.types {
					typ = t
				}
			}
		}
		closureName, haveClosure := closureArgName(graph, m, arg)
		if !haveClosure {
			closureName = ""
		}
		if debugName != "" && closureName != "" && debugName != closureName {
			return nil, false
		}
		name := debugName
		if name == "" {
			name = closureName
		}
		if name == "" {
			return nil, false
		}
		if !validIdent(name) || isReservedWord(name) || strings.HasPrefix(name, "$") ||
			name == "this" || name == "args" || name == "arguments" ||
			name == "exports" || name == "globalThis" || registerName(m, name) ||
			used[name] || declared[name] {
			return nil, false
		}
		if typ == "" {
			typ = debugTypeForArgName(m, hidden, name)
		}
		used[name] = true
		out[i] = argLocalParam{name: name, typ: typ}
	}
	return out, true
}

// debugTypeForArgName recovers a unique sanitized debug type for a recovered
// argument name even when the name came from the closure graph.
func debugTypeForArgName(m *abc.Method, hidden int, name string) string {
	if m == nil || m.DebugInfo == nil || name == "" {
		return ""
	}
	n := int(m.Code.NumArgs)
	types := map[string]bool{}
	for _, lv := range m.DebugInfo.Locals {
		reg := int(lv.Register)
		if reg < hidden || reg >= n {
			continue
		}
		if strings.TrimSpace(lv.Name) == "" {
			continue
		}
		if sanitizeMember(lv.Name) != name {
			continue
		}
		if typ := sanitizeDebugType(lv.Type); typ != "" {
			types[typ] = true
		}
	}
	if len(types) != 1 {
		return ""
	}
	for typ := range types {
		return typ
	}
	return ""
}

// paramDeclaredReservedNames returns locals declared in the method body. A
// recovered parameter must not shadow a local binding; references to the
// parameter itself are allowed because the body may already use its name.
func paramDeclaredReservedNames(m *abc.Method, r *Result) map[string]bool {
	reserved := map[string]bool{}
	if r != nil {
		for _, d := range r.Decls {
			if d != "" {
				reserved[d] = true
			}
		}
		forEachStmt(r.Stmts, func(s Stmt) {
			switch x := s.(type) {
			case *Let:
				if x.Name != "" {
					reserved[x.Name] = true
				}
			case *ForOf:
				if x.Decl != "" {
					reserved[x.Decl] = true
				}
			case *Try:
				for _, c := range x.Catches {
					if c.Param != "" {
						reserved[c.Param] = true
					}
				}
			}
		})
	}
	if m != nil && m.DebugInfo != nil {
		n := 0
		if m.Code != nil {
			n = int(m.Code.NumArgs)
		}
		for _, lv := range m.DebugInfo.Locals {
			name := sanitizeMember(lv.Name)
			if name == "" {
				continue
			}
			reg := int(lv.Register)
			if reg >= 0 && reg < n {
				// Argument locals describe the parameter itself, not a local.
				continue
			}
			reserved[name] = true
		}
	}
	return reserved
}

func argVarName(i int) string { return fmt.Sprintf("a%d", i) }

// closureArgNameEvidence reports whether the closure graph recorded any
// argument-name binding for m, even one later rejected as ambiguous,
// conflicting or shadowed. Such names must fail closed instead of falling
// back to synthesized parameter names.
func closureArgNameEvidence(graph *closureGraph, m *abc.Method) bool {
	if graph == nil || m == nil {
		return false
	}
	if names, ok := graph.argNames[m.ID]; ok && names != nil {
		return true
	}
	if m.Code == nil {
		return false
	}
	n := int(m.Code.NumArgs)
	hidden := hiddenArgCount(m, n)
	for key := range graph.ownSlots {
		if key.method != m.ID {
			continue
		}
		if graph.slotArgBad[key] {
			// Conflicting capture slots make the argument origin ambiguous.
			return true
		}
		if arg, ok := graph.slotArgs[key]; ok && arg >= hidden && arg < n {
			// A slot name that is not a plain register placeholder is real
			// source-name evidence; ambiguous conflict slots (info.bad) also
			// fail closed. A generic aN cell only captures the raw argument,
			// which is renamed together with the synthesized parameter, so it
			// does not block a fixed signature on its own.
			info, hasInfo := graph.ownSlots[key]
			if !hasInfo || info.bad || info.name != "" && info.flags&lexNameGeneric == 0 {
				return true
			}
		}
	}
	return false
}

// closureSynthesisBlocked reports whether closure-derived argument names
// prevent using synthesized parameter names. Recovered closure names remain
// preferred (closureArgParamBindings runs first); synthesis only proceeds when
// conflicting or shadowed evidence is either unused by the body or already
// bound there through an explicit alias assignment from the argument.
func closureSynthesisBlocked(graph *closureGraph, m *abc.Method, hidden int, r *Result) bool {
	if graph == nil || m == nil || m.Code == nil {
		return false
	}
	n := int(m.Code.NumArgs)
	if names, ok := graph.argNames[m.ID]; ok {
		if len(names) == 0 {
			// deriveArgNames removed conflicting entries and kept an empty
			// map, which is a fail-closed ambiguity marker.
			return true
		}
		for arg, name := range names {
			if arg < hidden || arg >= n {
				continue
			}
			if !synthesisNameSafe(r, arg, name) {
				return true
			}
		}
	}
	for key, info := range graph.ownSlots {
		if key.method != m.ID {
			continue
		}
		if graph.slotArgBad[key] {
			return true
		}
		if info.name == "args" || info.name == "arguments" {
			return true
		}
		arg, ok := graph.slotArgs[key]
		if !ok || arg < hidden || arg >= n {
			continue
		}
		if info.bad {
			return true
		}
		if info.name == "" || info.flags&lexNameGeneric != 0 {
			continue
		}
		if !synthesisNameSafe(r, arg, info.name) {
			return true
		}
	}
	return false
}

// synthesisNameSafe reports whether ignoring a recovered closure argument name
// for synthesized parameters leaves the rendered body valid: the name must not
// be declared as a different local, and when the body refers to it the body
// must already bind it from the corresponding argument register.
func synthesisNameSafe(r *Result, arg int, name string) bool {
	if r == nil || name == "" {
		return true
	}
	if strings.HasPrefix(name, "$") || name == "this" || name == "args" || name == "arguments" {
		return false
	}
	declared, alias := false, false
	argName := argVarName(arg)
	forEachStmt(r.Stmts, func(s Stmt) {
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
		case *Assign:
			if v, ok := x.Target.(*Var); ok && v.Name == name {
				if val, ok := x.Value.(*Var); ok && val.Name == argName {
					alias = true
				}
			}
		}
	})
	if declared {
		return false
	}
	referenced := referencedNames(r.Stmts)[name]
	if !referenced {
		if slices.Contains(r.Decls, name) {
			referenced = true
		}
	}
	if !referenced {
		return true
	}
	return alias
}

// closureCapturesHiddenArg reports whether a closure slot in m carries a
// hidden argument (function object, new target or the arguments/args binding)
// other than the inferred receiver. Such a capture has no rendered binding when
// the signature uses fixed parameters, so the variadic fallback must stay.
func closureCapturesHiddenArg(graph *closureGraph, m *abc.Method, hidden, recv int) bool {
	if graph == nil || m == nil {
		return false
	}
	for key, info := range graph.ownSlots {
		if key.method != m.ID {
			continue
		}
		if info.name == "args" || info.name == "arguments" {
			return true
		}
		if arg, ok := graph.slotArgs[key]; ok && arg >= 0 && arg < hidden && arg != recv {
			// The last hidden slot is the compiler receiver, which renders as
			// this even when the method body no longer touches its register.
			if hidden == 3 && arg == 2 {
				continue
			}
			return true
		}
	}
	return false
}

// syntheticArgParamBindings names the user parameter registers [hidden,
// NumArgs) deterministically when no debug or closure name was recovered.
// The rewrite is only safe when the body does not mention the variadic args
// or arguments bindings, does not reference the hidden non-receiver registers,
// and no verbatim raw text names an argument register. The inferred receiver
// register is skipped because it renders as this.
func syntheticArgParamBindings(m *abc.Method, hidden, recv int, r *Result, refs, raw, bodyIdents map[string]bool) ([]argLocalParam, bool) {
	if m == nil || m.Code == nil {
		return nil, false
	}
	n := int(m.Code.NumArgs)
	if hidden < 0 || hidden > n {
		return nil, false
	}
	if refs["args"] || refs["arguments"] || raw["args"] || raw["arguments"] {
		return nil, false
	}
	for i := hidden; i < n; i++ {
		if rawArgBlocked(r.Stmts, raw, argVarName(i)) {
			return nil, false
		}
	}
	for i := range hidden {
		if i == recv {
			continue
		}
		if refs[argVarName(i)] || rawArgBlocked(r.Stmts, raw, argVarName(i)) {
			return nil, false
		}
	}
	reserved := paramReservedNamesWith(m, r, bodyIdents)
	for _, fixed := range []string{"this", "args", "arguments", "exports", "globalThis"} {
		reserved[fixed] = true
	}
	var params []argLocalParam
	next := 0
	for i := hidden; i < n; i++ {
		if i == recv {
			continue
		}
		name := syntheticParamName(next, m, reserved)
		reserved[name] = true
		params = append(params, argLocalParam{name: name})
		next++
	}
	return params, true
}

// syntheticParamName picks arg<index>, adding a numeric suffix only when that
// identifier already belongs to the method's name space or to another
// synthesized parameter.
func syntheticParamName(index int, m *abc.Method, reserved map[string]bool) string {
	base := fmt.Sprintf("arg%d", index)
	name := base
	for suffix := 1; syntheticParamNameBlocked(m, name, reserved); suffix++ {
		name = fmt.Sprintf("%s_%d", base, suffix)
	}
	return name
}

func syntheticParamNameBlocked(m *abc.Method, name string, reserved map[string]bool) bool {
	if reserved[name] || isReservedWord(name) || registerName(m, name) || !validIdent(name) || strings.HasPrefix(name, "$") {
		return true
	}
	switch name {
	case "this", "args", "arguments", "exports", "globalThis":
		return true
	}
	return false
}

// methodIsLambda reports whether m is a compiler-generated arrow/lambda
// method. Arrow lambdas capture this from their lexical environment, so user
// arguments must never be rewritten to this.
func methodIsLambda(m *abc.Method) bool {
	if m == nil {
		return false
	}
	n := m.Name
	if n == "$lambda" || strings.HasPrefix(n, "$lambda_") {
		return true
	}
	if strings.HasPrefix(n, "#*@") {
		return true
	}
	return strings.Contains(n, ">@") || strings.Contains(n, "<@")
}

// methodHasInstanceReceiver reports whether m is an ordinary instance method
// whose hidden receiver argument is available as this even when its own body
// never mentions this. A nested lambda that captures the receiver still needs
// the enclosing method to supply this.
func methodHasInstanceReceiver(m *abc.Method) bool {
	if m == nil || m.Code == nil || isTopLevelModuleMethod(m) || methodIsLambda(m) {
		return false
	}
	if strings.Contains(m.Name, "<#") || strings.Contains(m.Name, "<@") {
		return false
	}
	switch parseModuleMethod(m).kind {
	case moduleMethodTopNamed, moduleMethodTopAnon, moduleMethodEnum, moduleMethodSkipped:
		return false
	case moduleMethodGroupMethod, moduleMethodGroupCtor:
		return hiddenArgCount(m, int(m.Code.NumArgs)) == 3
	}
	if m.IsStatic() {
		return false
	}
	return hiddenArgCount(m, int(m.Code.NumArgs)) == 3
}

// isTopLevelModuleMethod reports whether m is a top-level module function or
// initializer with no source receiver.
func isTopLevelModuleMethod(m *abc.Method) bool {
	if m == nil || m.Name == "" {
		return false
	}
	if methodNameSkipped(m) {
		return true
	}
	switch parseModuleMethod(m).kind {
	case moduleMethodTopNamed, moduleMethodTopAnon:
		return true
	}
	return false
}

// inferReceiver picks the hidden receiver argument of a class method.
//
// Modern ArkTS methods receive three compiler-generated arguments first
// (function object, new target, then this), so the receiver is the hidden
// argument a2; user parameters start at a3. Debug info names the receiver
// register when available; otherwise the hidden receiver slot wins when it is
// used as an object of a property/index access. User arguments are never
// considered, and top-level module functions and lambdas (which capture this
// lexically) have no source receiver. An argument invoked directly as a
// function is never treated as the receiver.
func inferReceiver(m *abc.Method, stmts []Stmt, n int, raw map[string]bool) (int, bool) {
	if n <= 0 || isTopLevelModuleMethod(m) || methodIsLambda(m) {
		return 0, false
	}
	// Constructors that already use this have the receiver in canonical form.
	if m.IsConstructor() && stmtsUseThis(stmts) {
		return 0, false
	}
	hidden := hiddenArgCount(m, n)
	called := argDirectCallees(stmts, n)
	if idx, ok := debugThisArg(m, n); ok {
		if idx >= n || (hidden == 3 && idx >= hidden) || called[idx] || rawArgBlocked(stmts, raw, argVarName(idx)) {
			return 0, false
		}
		return idx, true
	}
	counts := argPropertyUses(stmts, n)
	best := -1
	if hidden == 3 {
		const recvSlot = 2
		if recvSlot < n && counts[recvSlot] > 0 && !called[recvSlot] {
			best = recvSlot
		}
	} else {
		for i := range n {
			if counts[i] == 0 || called[i] {
				continue
			}
			if best < 0 || counts[i] >= counts[best] {
				best = i
			}
		}
	}
	if best < 0 {
		// A hidden receiver argument can be used only to seed a lexical capture
		// cell for a nested closure (for example `$lex0_0 = a2` in an
		// onWindowStageCreate callback). In a non-lambda class method the
		// three leading arguments are fixed by the compiler ABI, so a cell
		// initialized from a2 proves the receiver even when the method never
		// property-accesses it directly. Top-level module functions and lambdas
		// were rejected above.
		if hidden == 3 && 2 < n && !called[2] && receiverAliasFrom(stmts, n, 2) {
			best = 2
		}
	}
	if best < 0 && hidden == 3 && 2 < n && !called[2] && !rawArgBlocked(stmts, raw, "a2") {
		// Any remaining plain reference to the hidden receiver slot is still
		// this, even when the body passes it as a value instead of using a
		// property or index on it. An assignment to the slot disproves a
		// read-only receiver and keeps the variadic fallback.
		if refs := referencedNames(stmts); refs["a2"] && !argAssigned(stmts, "a2") {
			best = 2
		}
	}
	if best < 0 || rawArgBlocked(stmts, raw, argVarName(best)) {
		return 0, false
	}
	return best, true
}

// argAssigned reports whether the body writes a bare argument register.
func argAssigned(stmts []Stmt, name string) bool {
	found := false
	forEachStmt(stmts, func(s Stmt) {
		if found {
			return
		}
		switch x := s.(type) {
		case *Let:
			if x.Name == name {
				found = true
			}
		case *Assign:
			if v, ok := x.Target.(*Var); ok && v.Name == name {
				found = true
			}
		case *ForOf:
			if x.Decl == name {
				found = true
			}
		case *Try:
			for _, c := range x.Catches {
				if c.Param == name {
					found = true
				}
			}
		}
	})
	return found
}

// receiverAliasFrom reports whether a top-level capture/lex cell is
// initialized once from the argument at index idx.
func receiverAliasFrom(stmts []Stmt, n, idx int) bool {
	for _, got := range receiverAliases(stmts, n) {
		if got == idx {
			return true
		}
	}
	return false
}

// receiverAliases finds top-level capture/lex cells initialized from an
// argument and never reassigned. The IR lex fallback may store the hidden
// receiver into such a cell before using it as an object; treating it as the
// receiver lets the source rewrite render this and drop the silent cell.
func receiverAliases(stmts []Stmt, n int) map[string]int {
	defs := map[string]int{}
	var count func([]Stmt)
	count = func(list []Stmt) {
		for _, s := range list {
			switch x := s.(type) {
			case *Let:
				if x.Name != "" && x.Value != nil {
					defs[x.Name]++
				}
			case *Assign:
				if v, ok := x.Target.(*Var); ok {
					defs[v.Name]++
				}
			case *If:
				count(x.Then)
				count(x.Else)
			case *While:
				count(x.Body)
			case *DoWhile:
				count(x.Body)
			case *For:
				count(x.Init)
				count(x.Post)
				count(x.Body)
			case *ForOf:
				count(x.Body)
			case *Switch:
				for _, c := range x.Cases {
					count(c.Body)
				}
			case *Try:
				count(x.Body)
				for _, c := range x.Catches {
					count(c.Body)
				}
				count(x.Finally)
			}
		}
	}
	count(stmts)
	out := map[string]int{}
	for _, s := range stmts {
		switch x := s.(type) {
		case *Let:
			v, ok := x.Value.(*Var)
			if !ok || defs[x.Name] != 1 {
				continue
			}
			if i, ok := argIndex(v.Name, n); ok && x.Name != argVarName(i) {
				out[x.Name] = i
			}
		case *Assign:
			left, ok := x.Target.(*Var)
			if !ok || defs[left.Name] != 1 {
				continue
			}
			v, ok := x.Value.(*Var)
			if !ok {
				continue
			}
			if i, ok := argIndex(v.Name, n); ok && left.Name != argVarName(i) {
				out[left.Name] = i
			}
		}
	}
	return out
}

// argDirectCallees reports arguments invoked directly as a call or
// construction callee. Such an argument holds a function value, not the
// receiver object.
func argDirectCallees(stmts []Stmt, n int) []bool {
	called := make([]bool, n)
	aliases := receiverAliases(stmts, n)
	walkBody(stmts, func(e Expr) {
		var callee Expr
		switch x := e.(type) {
		case *Call:
			callee = x.Callee
		case *New:
			callee = x.Callee
		default:
			return
		}
		v, ok := callee.(*Var)
		if !ok {
			return
		}
		if i, ok := argIndex(v.Name, n); ok {
			called[i] = true
		} else if i, ok := aliases[v.Name]; ok {
			called[i] = true
		}
	}, nil)
	return called
}

// debugThisArg returns the argument index of the debug-info local named
// "this". Argument registers are numbered from zero in the debug data (the
// function object, new target and this precede declared parameters), so a
// local with register R < NumArgs names argument aR. The result is rejected
// when the local table names different registers for this.
func debugThisArg(m *abc.Method, n int) (int, bool) {
	di := m.DebugInfo
	if di == nil {
		return 0, false
	}
	idx := -1
	for _, lv := range di.Locals {
		if lv.Register < 0 || int(lv.Register) >= n {
			continue
		}
		if strings.TrimSpace(lv.Name) == "" || debugHiddenBase(lv.Name) != "this" {
			continue
		}
		r := int(lv.Register)
		if idx >= 0 && idx != r {
			return 0, false
		}
		idx = r
	}
	return idx, idx >= 0
}

// argPropertyUses counts how often each argument is the direct object of a
// property or index access. Assignments are covered because their target is
// visited too. Plain operand uses do not count.
func argPropertyUses(stmts []Stmt, n int) []int {
	counts := make([]int, n)
	aliases := receiverAliases(stmts, n)
	walkBody(stmts, func(e Expr) {
		var obj Expr
		switch x := e.(type) {
		case *Prop:
			obj = x.Obj
		case *Index:
			obj = x.Obj
		default:
			return
		}
		v, ok := obj.(*Var)
		if !ok {
			return
		}
		if i, ok := argIndex(v.Name, n); ok {
			counts[i]++
		} else if i, ok := aliases[v.Name]; ok {
			counts[i]++
		}
	}, nil)
	return counts
}

func argIndex(name string, n int) (int, bool) {
	if len(name) < 2 || name[0] != 'a' {
		return 0, false
	}
	i, err := strconv.Atoi(name[1:])
	if err != nil || i < 0 || i >= n || argVarName(i) != name {
		return 0, false
	}
	return i, true
}

func stmtsUseThis(stmts []Stmt) bool {
	found := false
	walkBody(stmts, func(e Expr) {
		if v, ok := e.(*Var); ok && v.Name == "this" {
			found = true
		}
	}, nil)
	return found
}

// rawIdentRefs collects identifier tokens that appear in raw expression and
// raw statement text. Raw text is rendered verbatim, so a variable mentioned
// there cannot be renamed safely.
func rawIdentRefs(stmts []Stmt) map[string]bool {
	refs := map[string]bool{}
	collect := func(text string) {
		for _, tok := range identTokens(text) {
			refs[tok] = true
		}
	}
	walkBody(stmts, func(e Expr) {
		switch x := e.(type) {
		case *Raw:
			collect(x.Text)
		case *ProtocolExpr:
			collect(exprString(x))
		}
	}, collect)
	return refs
}

func identTokens(s string) []string {
	var out []string
	start := -1
	for i := 0; i <= len(s); i++ {
		var ident bool
		if i < len(s) {
			c := s[i]
			ident = c == '_' || c == '$' || c >= 'a' && c <= 'z' || c >= 'A' && c <= 'Z' || c >= '0' && c <= '9'
		}
		if ident {
			if start < 0 {
				start = i
			}
			continue
		}
		if start >= 0 {
			out = append(out, s[start:i])
			start = -1
		}
	}
	return out
}

// sourceParamNames returns source parameter names when the debug-info parameter
// list covers exactly the method's argument registers. It returns false when
// names are missing, invalid, reserved or not unique, in which case the aN
// bindings are kept.
func sourceParamNames(m *abc.Method, n int, decls []string) ([]string, bool) {
	params := m.ParamNames()
	if n <= 0 || len(params) != n {
		return nil, false
	}
	reserved := map[string]bool{"this": true, "args": true, "arguments": true}
	for _, d := range decls {
		reserved[d] = true
	}
	used := make(map[string]bool, n)
	names := make([]string, n)
	for i, p := range params {
		raw := strings.TrimSpace(p)
		if raw == "" || isDebugHiddenArgName(raw) {
			return nil, false
		}
		if raw[0] >= '0' && raw[0] <= '9' {
			// Leading digits mark compiler-mangled hidden locals, not source
			// parameter identifiers.
			return nil, false
		}
		name := sanitizeMember(raw)
		if name == "$" || strings.HasPrefix(name, "$") {
			// Unusable name, or a name in the decompiler's internal namespace.
			return nil, false
		}
		if !validIdent(name) || isReservedWord(name) || reserved[name] || used[name] || registerName(m, name) {
			return nil, false
		}
		used[name] = true
		names[i] = name
	}
	return names, true
}

// reservedWords are ECMAScript/ArkTS keywords that cannot name a binding.
var reservedWords = map[string]bool{
	"as": true, "any": true, "async": true, "await": true, "boolean": true,
	"break": true, "case": true, "catch": true, "class": true, "const": true,
	"continue": true, "debugger": true, "declare": true, "default": true,
	"delete": true, "do": true, "else": true, "enum": true, "export": true,
	"extends": true, "false": true, "finally": true, "for": true,
	"function": true, "if": true, "implements": true, "import": true,
	"in": true, "instanceof": true, "interface": true, "let": true,
	"never": true, "new": true, "null": true, "number": true, "package": true,
	"private": true, "protected": true, "public": true, "readonly": true,
	"return": true, "static": true, "string": true, "super": true,
	"switch": true, "symbol": true, "this": true, "throw": true, "true": true,
	"try": true, "typeof": true, "undefined": true, "unknown": true,
	"var": true, "void": true, "while": true, "with": true, "yield": true,
}

func isReservedWord(s string) bool { return reservedWords[s] }

// debugSourceComment renders the method's debug source location as a compact
// comment. It returns "" when the debug info has no usable file or line.
func debugSourceComment(di *abc.DebugInfo) string {
	if di == nil || di.SourceFile == "" {
		return ""
	}
	line := di.LineStart
	if line <= 0 {
		for _, entry := range di.Lines {
			if entry.Line > 0 {
				line = entry.Line
				break
			}
		}
	}
	if line <= 0 {
		return ""
	}
	name := strings.ReplaceAll(di.SourceFile, "\\", "/")
	if i := strings.LastIndexByte(name, '|'); i >= 0 {
		name = name[i+1:]
	}
	name = path.Base(name)
	if name == "" || name == "." || name == "/" {
		return ""
	}
	// Keep the comment on one line even for malformed debug strings.
	name = strings.Map(func(r rune) rune {
		if r < 0x20 || r == 0x7f {
			return ' '
		}
		return r
	}, name)
	return fmt.Sprintf("// source: %s:%d", name, line)
}

// walkBody visits every expression of a statement list, and every raw text
// (raw expressions and RawStmt) when rawFn is non-nil.
func walkBody(stmts []Stmt, exprFn func(Expr), rawFn func(string)) {
	var walkExpr func(Expr)
	var walkStmts func([]Stmt)
	walkExpr = func(e Expr) {
		if e == nil {
			return
		}
		exprFn(e)
		switch x := e.(type) {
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
		case *Arrow:
			if x.Result != nil {
				walkExpr(x.Result)
			}
			walkStmts(x.Body)
		}
	}
	walkStmts = func(list []Stmt) {
		for _, s := range list {
			switch x := s.(type) {
			case *Let:
				walkExpr(x.Value)
			case *Assign:
				walkExpr(x.Target)
				walkExpr(x.Value)
			case *ExprStmt:
				walkExpr(x.Value)
			case *Return:
				walkExpr(x.Value)
			case *If:
				walkExpr(x.Cond)
				walkStmts(x.Then)
				walkStmts(x.Else)
			case *While:
				walkExpr(x.Cond)
				walkStmts(x.Body)
			case *DoWhile:
				walkStmts(x.Body)
				walkExpr(x.Cond)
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
			case *Throw:
				walkExpr(x.Value)
			case *Try:
				walkStmts(x.Body)
				for _, c := range x.Catches {
					walkStmts(c.Body)
				}
				walkStmts(x.Finally)
			case *RawStmt:
				if rawFn != nil {
					rawFn(x.Text)
				}
			}
		}
	}
	walkStmts(stmts)
}

// renameStmts applies the body rewrite to a statement list. It copies only the
// nodes that change, so unmodified methods share their cached tree.
func renameStmts(stmts []Stmt, renames map[string]string) []Stmt {
	if len(renames) == 0 || len(stmts) == 0 {
		return stmts
	}
	return renameStmtList(stmts, renames)
}

func renameStmtList(stmts []Stmt, renames map[string]string) []Stmt {
	var out []Stmt
	for i, s := range stmts {
		ns := renameStmt(s, renames)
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

func sameStmtSlice(a, b []Stmt) bool {
	if len(a) != len(b) {
		return false
	}
	if len(a) == 0 {
		return true
	}
	return &a[0] == &b[0]
}

func renameStmt(s Stmt, renames map[string]string) Stmt {
	switch x := s.(type) {
	case *Let:
		// A receiver is read-only in source, so a binding written by the
		// method keeps its register name instead of becoming `this`.
		name := renameBinding(x.Name, renames)
		val := renameExpr(x.Value, renames)
		if name == x.Name && val == x.Value {
			return x
		}
		return &Let{Name: name, Type: x.Type, Value: val, Decl: x.Decl}
	case *Assign:
		target := renameAssignTarget(x.Target, renames)
		val := renameExpr(x.Value, renames)
		if target == x.Target && val == x.Value {
			return x
		}
		return &Assign{Target: target, Value: val}
	case *ExprStmt:
		val := renameExpr(x.Value, renames)
		if val == x.Value {
			return x
		}
		return &ExprStmt{Value: val}
	case *Return:
		val := renameExpr(x.Value, renames)
		if val == x.Value {
			return x
		}
		return &Return{Value: val}
	case *If:
		cond := renameExpr(x.Cond, renames)
		then := renameStmtList(x.Then, renames)
		els := renameStmtList(x.Else, renames)
		if cond == x.Cond && sameStmtSlice(then, x.Then) && sameStmtSlice(els, x.Else) {
			return x
		}
		return &If{Cond: cond, Then: then, Else: els}
	case *While:
		cond := renameExpr(x.Cond, renames)
		body := renameStmtList(x.Body, renames)
		if cond == x.Cond && sameStmtSlice(body, x.Body) {
			return x
		}
		return &While{Cond: cond, Body: body}
	case *DoWhile:
		cond := renameExpr(x.Cond, renames)
		body := renameStmtList(x.Body, renames)
		if cond == x.Cond && sameStmtSlice(body, x.Body) {
			return x
		}
		return &DoWhile{Cond: cond, Body: body}
	case *For:
		init := renameStmtList(x.Init, renames)
		cond := renameExpr(x.Cond, renames)
		post := renameStmtList(x.Post, renames)
		body := renameStmtList(x.Body, renames)
		if cond == x.Cond && sameStmtSlice(init, x.Init) && sameStmtSlice(post, x.Post) && sameStmtSlice(body, x.Body) {
			return x
		}
		return &For{Init: init, Cond: cond, Post: post, Body: body}
	case *ForOf:
		iter := renameExpr(x.Iterable, renames)
		body := renameStmtList(x.Body, renames)
		if iter == x.Iterable && sameStmtSlice(body, x.Body) {
			return x
		}
		return &ForOf{Decl: x.Decl, Key: x.Key, Iterable: iter, Body: body}
	case *Switch:
		disc := renameExpr(x.Discriminant, renames)
		cases := make([]SwitchCase, len(x.Cases))
		for i, c := range x.Cases {
			cases[i] = SwitchCase{Value: renameExpr(c.Value, renames), Body: renameStmtList(c.Body, renames)}
		}
		return &Switch{Discriminant: disc, Cases: cases}
	case *Throw:
		val := renameExpr(x.Value, renames)
		if val == x.Value {
			return x
		}
		return &Throw{Value: val}
	case *Try:
		body := renameStmtList(x.Body, renames)
		changed := !sameStmtSlice(body, x.Body)
		catches := make([]Catch, len(x.Catches))
		for i, c := range x.Catches {
			nb := renameStmtList(c.Body, renames)
			if !sameStmtSlice(nb, c.Body) {
				changed = true
			}
			catches[i] = Catch{Type: c.Type, Param: c.Param, Body: nb}
		}
		finally := renameStmtList(x.Finally, renames)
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

// renameBinding renames a written binding (assignment or declaration target),
// but never turns it into `this`: a receiver cannot be assigned in source.
func renameBinding(name string, renames map[string]string) string {
	if n, ok := renames[name]; ok && n != "this" {
		return n
	}
	return name
}

// renameAssignTarget applies the rewrite to an assignment target. Property and
// index targets may freely use `this` as their object; only a bare receiver
// target keeps its register name.
func renameAssignTarget(e Expr, renames map[string]string) Expr {
	ne := renameExpr(e, renames)
	if _, ok := e.(*Var); !ok {
		return ne
	}
	if v, ok := ne.(*Var); ok && v.Name == "this" {
		return e
	}
	return ne
}

func renameExpr(e Expr, renames map[string]string) Expr {
	switch x := e.(type) {
	case nil:
		return nil
	case *Var:
		if n, ok := renames[x.Name]; ok {
			return &Var{Name: n}
		}
		return x
	case *Prop:
		obj := renameExpr(x.Obj, renames)
		if obj == x.Obj {
			return x
		}
		return &Prop{Obj: obj, Name: x.Name}
	case *Index:
		obj := renameExpr(x.Obj, renames)
		idx := renameExpr(x.Idx, renames)
		if obj == x.Obj && idx == x.Idx {
			return x
		}
		return &Index{Obj: obj, Idx: idx}
	case *Call:
		callee := renameExpr(x.Callee, renames)
		args := renameExprs(x.Args, renames)
		if callee == x.Callee && sameExprSlice(args, x.Args) {
			return x
		}
		return &Call{Callee: callee, Args: args}
	case *New:
		callee := renameExpr(x.Callee, renames)
		args := renameExprs(x.Args, renames)
		if callee == x.Callee && sameExprSlice(args, x.Args) {
			return x
		}
		return &New{Callee: callee, Args: args}
	case *Bin:
		l := renameExpr(x.L, renames)
		r := renameExpr(x.R, renames)
		if l == x.L && r == x.R {
			return x
		}
		return &Bin{Op: x.Op, L: l, R: r}
	case *Un:
		inner := renameExpr(x.X, renames)
		if inner == x.X {
			return x
		}
		return &Un{Op: x.Op, X: inner}
	case *Ternary:
		cond := renameExpr(x.Cond, renames)
		then := renameExpr(x.Then, renames)
		els := renameExpr(x.Else, renames)
		if cond == x.Cond && then == x.Then && els == x.Else {
			return x
		}
		return &Ternary{Cond: cond, Then: then, Else: els}
	case *ObjectLit:
		fields := renameObjectFields(x.Fields, renames)
		if sameFieldSlice(fields, x.Fields) {
			return x
		}
		return &ObjectLit{Fields: fields}
	case *ArrayLit:
		elems := renameExprs(x.Elems, renames)
		if sameExprSlice(elems, x.Elems) {
			return x
		}
		return &ArrayLit{Elems: elems, Spread: x.Spread}
	case *Await:
		inner := renameExpr(x.X, renames)
		if inner == x.X {
			return x
		}
		return &Await{X: inner}
	case *Cast:
		inner := renameExpr(x.X, renames)
		if inner == x.X {
			return x
		}
		return &Cast{X: inner, Type: x.Type}
	case *Raw:
		text := strings.TrimSpace(x.Text)
		if text == x.Text && validIdent(text) {
			if n, ok := renames[text]; ok {
				return &Raw{Text: n}
			}
		}
		if len(renames) > 0 {
			if renamed, ok := renameRawText(x.Text, renames); ok && renamed != x.Text {
				return &Raw{Text: renamed}
			}
		}
		return x
	case *ProtocolExpr:
		target := renameExpr(x.Target, renames)
		if target == x.Target {
			return x
		}
		cp := *x
		cp.Target = target
		return &cp
	case *Arrow:
		if arrowHasBoundName(x, renames) {
			return x
		}
		if x.Result != nil {
			res := renameExpr(x.Result, renames)
			if res == x.Result {
				return x
			}
			cp := *x
			cp.Result = res
			return &cp
		}
		body := renameStmtList(x.Body, renames)
		if sameStmtSlice(body, x.Body) {
			return x
		}
		cp := *x
		cp.Body = body
		return &cp
	}
	return e
}

func renameExprs(in []Expr, renames map[string]string) []Expr {
	var out []Expr
	for i, e := range in {
		ne := renameExpr(e, renames)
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

func renameObjectFields(in []ObjectField, renames map[string]string) []ObjectField {
	var out []ObjectField
	for i, f := range in {
		nf := ObjectField{Key: f.Key, Value: renameExpr(f.Value, renames)}
		if nf.Value != f.Value && out == nil {
			out = make([]ObjectField, len(in))
			copy(out, in[:i])
		}
		if out != nil {
			out[i] = nf
		}
	}
	if out == nil {
		return in
	}
	return out
}

func sameExprSlice(a, b []Expr) bool {
	if len(a) != len(b) {
		return false
	}
	if len(a) == 0 {
		return true
	}
	return &a[0] == &b[0]
}

func sameFieldSlice(a, b []ObjectField) bool {
	if len(a) != len(b) {
		return false
	}
	if len(a) == 0 {
		return true
	}
	return &a[0] == &b[0]
}
