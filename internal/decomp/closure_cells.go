package decomp

import (
	"sort"
	"strings"

	"github.com/elnx/abdec/internal/abc"
)

// lexFrameOffset returns the newlexenv instruction offset that created the
// legacy environment frame at idx. idx 0 is the captured base frame and has no
// own offset.
func (d *dctx) lexFrameOffset(idx int) (int, bool) {
	if d == nil || d.env == nil || idx <= 0 || idx >= len(d.env.lex) || idx >= len(d.env.lexOff) {
		return 0, false
	}
	return d.env.lexOff[idx], true
}

// seedOwnLexFrame fills unset slots of a newly created own environment frame
// with names recovered by the class closure graph (scope names, nested guard
// names, and argument origins). Existing scope-names entries are kept as-is.
func (d *dctx) seedOwnLexFrame(frameIdx, off int) {
	if d == nil || d.m == nil || d.env == nil || frameIdx < 0 || frameIdx >= len(d.env.lex) {
		return
	}
	graph := d.closureGraph()
	if graph == nil {
		return
	}
	frame := d.env.lex[frameIdx]
	ownEnvIdx := frameIdx - 1
	for slot := range frame {
		if frame[slot] != nil {
			continue
		}
		info, ok := graph.ownSlotInfo(d.m.ID, off, slot)
		if !ok || info.bad || info.name == "" || info.flags&lexNameWeak != 0 {
			continue
		}
		name := info.name
		if info.flags&lexNameGeneric != 0 {
			// A raw argument-register origin can seed its own binding;
			// generic temporaries (vN) are not source names.
			if d.m.Code == nil {
				continue
			}
			if _, ok := argIndex(name, int(d.m.Code.NumArgs)); !ok {
				continue
			}
		}
		if !validIdent(name) || isReservedWord(name) || strings.HasPrefix(name, "$") ||
			name == "this" || name == "args" || name == "arguments" {
			continue
		}
		// A captured own slot whose raw name would collide with the method's
		// fixed namespace is emitted under the same deterministic cell alias
		// nested closures use, so they can bind to this cell directly instead
		// of inventing an undeclared alias of their own.
		if frameIdx > 0 && graph.isCapturedSlot(d.m.ID, off, slot) &&
			(info.flags&lexNameGeneric != 0 || d.lexStaticNameCollides(name)) {
			key := lexAliasKey{env: ownEnvIdx + 1, slot: slot}
			name = lexAliasBase(info.name, key)
			if !validIdent(name) || isReservedWord(name) || d.lexStaticNameCollides(name) {
				continue
			}
		}
		frame[slot] = varExpr(name)
	}
}

// ownSlotArgAlias reports whether the named own-slot cell is exactly the
// source parameter recovered for the argument stored into that slot, so the
// declaration is redundant with the rendered signature.
func (d *dctx) ownSlotArgAlias(idx, slot int, name string) bool {
	if d == nil || d.m == nil {
		return false
	}
	off, ok := d.lexFrameOffset(idx)
	if !ok {
		return false
	}
	graph := d.closureGraph()
	if graph == nil {
		return false
	}
	key := lexOwnSlotKey{method: d.m.ID, off: off, slot: slot}
	arg, ok := graph.slotArgs[key]
	if !ok || graph.slotArgBad[key] {
		return false
	}
	argName, ok := graph.argNameFor(d.m.ID, arg)
	return ok && argName == name
}

// ownSlotCaptured reports whether a nested closure reads this own-env slot, so
// its local binding must survive dead-store cleanup and stay available to
// lambda inlining.
func (d *dctx) ownSlotCaptured(idx, slot int) bool {
	if d == nil || d.m == nil {
		return false
	}
	off, ok := d.lexFrameOffset(idx)
	if !ok {
		return false
	}
	graph := d.closureGraph()
	return graph != nil && graph.isCapturedSlot(d.m.ID, off, slot)
}

// emitCapturedLocal preserves a source-named local for a captured lexical
// slot. The declaration is hoisted through d.need (not d.decls) and the value
// is emitted as an assignment: cleanup drops unread pure `let` bindings and
// dropDeadLocalStores drops stores for names in d.decls, while a captured
// binding is read by another method's lambda rather than this method's AST.
// Renderers declare d.need names at function entry, and lambda inlining treats
// them as the captured local's bindings.
func (d *dctx) emitCapturedLocal(name string, value Expr) bool {
	if d == nil || name == "" {
		return false
	}
	if v, ok := value.(*Var); ok && v.Name == name {
		return true
	}
	if d.capturedDecls == nil {
		d.capturedDecls = map[string]bool{}
	}
	if !d.capturedDecls[name] {
		d.capturedDecls[name] = true
		declared := false
		for _, s := range d.stmts {
			if l, ok := s.(*Let); ok && l.Name == name && l.Decl {
				declared = true
				break
			}
		}
		if !declared && !d.decls[name] {
			d.need[name] = true
		}
	} else if !d.decls[name] {
		// A snapshot/restore of the emit state may have dropped an earlier need
		// entry while the captured binding was still in use.
		declared := false
		for _, st := range d.stmts {
			if l, ok := st.(*Let); ok && l.Name == name && l.Decl {
				declared = true
				break
			}
		}
		if !declared {
			d.need[name] = true
		}
	}
	if value != nil {
		d.emit(&Assign{Target: varExpr(name), Value: value})
	}
	return true
}

// ownSlotGraphName returns the closure-graph name for one own environment
// slot reached through the legacy env stack.
func (d *dctx) ownSlotGraphName(idx, slot int) (lexSlotNameInfo, bool) {
	if d == nil || d.m == nil {
		return lexSlotNameInfo{}, false
	}
	off, ok := d.lexFrameOffset(idx)
	if !ok {
		return lexSlotNameInfo{}, false
	}
	graph := d.closureGraph()
	if graph == nil {
		return lexSlotNameInfo{}, false
	}
	return graph.ownSlotInfo(d.m.ID, off, slot)
}

// closureArgName returns the closure-graph recovered source name for one user
// argument register of m.
func closureArgName(graph *closureGraph, m *abc.Method, arg int) (string, bool) {
	if graph == nil || m == nil {
		return "", false
	}
	return graph.argNameFor(m.ID, arg)
}

// prepareLocalArrowsBeforeInlining reconstructs local arrow methods defined by
// an enclosing method before lambda call-site inlining runs. A local arrow that
// is reconstructed into its parent is carried along when the parent itself is
// later inlined into a caller; otherwise that arrow stays behind as a
// standalone method whose captured parent parameters are unbound.
func prepareLocalArrowsBeforeInlining(f *abc.File, classes []*abc.Class, cache *methodCache) {
	if f == nil || cache == nil || len(classes) == 0 {
		return
	}
	var records []*abc.Class
	methodInfo := map[*abc.Method]lambdaMethodInfo{}
	var allMethods []*abc.Method
	arkuiRec := map[*abc.Class]bool{}
	for _, c := range classes {
		if c == nil {
			continue
		}
		records = append(records, c)
		names := classMethodNamesCached(f, c)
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
	arkuiBuilder := map[*abc.Method]bool{}
	for _, c := range records {
		if !arkuiRec[c] {
			continue
		}
		markArkUIComponentBuilders(f, c, cache, arkuiBuilder)
	}
	// ArkUI component-builder lambdas are consumed by page reconstruction and
	// must keep their standalone shape; leave them entirely to that pass.
	for _, c := range records {
		if arkuiRec[c] {
			return
		}
	}
	// Only pre-reconstruct local arrows whose defining parent is itself a
	// lambda-like method: those parents can be inlined into a caller, which
	// would otherwise leave their children behind with unbound captures.
	// Local arrows defined by ordinary methods are still reconstructed later
	// by the normal post-inline pass.
	var targets []*abc.Method
	for _, m := range allMethods {
		if m == nil || m.Code == nil || cache.inlined[m] {
			continue
		}
		if !lambdaLikeMethod(m) {
			continue
		}
		defs := graph.definers[m.ID]
		if len(defs) != 1 || defs[0] == nil || defs[0] == m {
			continue
		}
		if !lambdaLikeMethod(defs[0]) || !anonymousLambdaMethod(defs[0]) {
			continue
		}
		if !methodHasUninitializedCaptureAlias(f, m, cache) {
			continue
		}
		if lambdaInlinesAtCallSite(f, defs[0], m, methodInfo[m].name, cache) {
			continue
		}
		targets = append(targets, m)
	}
	if len(targets) == 0 {
		return
	}
	// Inline call-site callbacks inside a pre-reconstructed parent before its
	// statements are copied into the parent method; otherwise replacing the
	// parent AST later cannot reach the already-copied arrow body.
	inlineChildLambdasForTargets(f, records, methodInfo, allMethods, targets, cache, globals, graph, arkuiRec, arkuiBuilder)
	reconstructLocalArrowsInGroup(f, records, methodInfo, targets, cache, globals, graph, arkuiRec, arkuiBuilder, false)
	// Drop any target already suppressed by the named pass before the
	// synthetic pass, which skips cache.inlined methods itself.
	reconstructLocalArrowsInGroup(f, records, methodInfo, targets, cache, globals, graph, arkuiRec, arkuiBuilder, true)
}

// methodHasUninitializedCaptureAlias reports whether m reads a compiler
// capture alias that is declared without any assignment. Reconstructing such
// an arrow into its enclosing lambda is what preserves the binding that lambda
// call-site inlining would otherwise drop.
func methodHasUninitializedCaptureAlias(f *abc.File, m *abc.Method, cache *methodCache) bool {
	if f == nil || m == nil || cache == nil {
		return false
	}
	e := cache.get(f, m)
	if e == nil || e.err != nil || e.res == nil {
		return false
	}
	names := map[string]bool{}
	for _, d := range e.res.Decls {
		if strings.HasPrefix(d, "$capture_") || strings.HasPrefix(d, "$lex") {
			names[d] = true
		}
	}
	forEachStmt(e.res.Stmts, func(st Stmt) {
		switch x := st.(type) {
		case *Let:
			if strings.HasPrefix(x.Name, "$capture_") || strings.HasPrefix(x.Name, "$lex") {
				if x.Value != nil {
					delete(names, x.Name)
				} else if x.Decl {
					names[x.Name] = true
				}
			}
		case *Assign:
			if v, ok := x.Target.(*Var); ok {
				delete(names, v.Name)
			}
		}
	})
	if len(names) == 0 {
		return false
	}
	refs := referencedNames(e.res.Stmts)
	for name := range names {
		if refs[name] {
			return true
		}
	}
	return false
}

// lambdaInlinesAtCallSite reports whether the normal call-site inliner will
// consume m directly as a callback argument of parent. Those lambdas must not
// be hoisted into local arrow declarations first, or their call sites keep the
// local name instead of the reconstructed arrow.
func lambdaInlinesAtCallSite(f *abc.File, parent, child *abc.Method, name string, cache *methodCache) bool {
	if f == nil || parent == nil || child == nil || cache == nil || name == "" {
		return false
	}
	if !anonymousLambdaMethod(child) {
		return false
	}
	pe := cache.get(f, parent)
	if pe == nil || pe.err != nil || pe.res == nil {
		return false
	}
	w := cachedBodyRewrite(parent, pe)
	st := &lambdaScanState{target: name, w: w}
	scanCallerStmtsTargets(pe.res.Stmts, map[string]string{}, w, map[string]*lambdaScanState{name: st})
	return len(st.occ) == 1 && !st.occ[0].unsafe && st.occ[0].directArg
}

func inlineChildLambdasForTargets(f *abc.File, records []*abc.Class, methodInfo map[*abc.Method]lambdaMethodInfo,
	allMethods, targets []*abc.Method, cache *methodCache, globals map[string]bool,
	graph *lambdaCodeGraph, arkuiRec map[*abc.Class]bool, arkuiBuilder map[*abc.Method]bool) {
	if len(targets) == 0 || graph == nil {
		return
	}
	targetSet := make(map[uint32]bool, len(targets))
	for _, t := range targets {
		if t != nil {
			targetSet[t.ID] = true
		}
	}
	nameCount := map[string]int{}
	for _, m := range allMethods {
		if info, ok := methodInfo[m]; ok && info.name != "" {
			nameCount[info.name]++
		}
	}
	var cands []lambdaCandidate
	for _, m := range allMethods {
		if m == nil || cache.inlined[m] || !anonymousLambdaMethod(m) {
			continue
		}
		defs := graph.definers[m.ID]
		if len(defs) != 1 || defs[0] == nil || !targetSet[defs[0].ID] {
			continue
		}
		info, ok := methodInfo[m]
		if !ok || info.name == "" {
			continue
		}
		cands = append(cands, lambdaCandidate{m: m, rec: info.rec, name: info.name})
	}
	if len(cands) == 0 {
		return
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
		if cands[i].m.ID != cands[j].m.ID {
			return cands[i].m.ID > cands[j].m.ID
		}
		return cands[i].name < cands[j].name
	})
	refsCache := map[*abc.Method]map[string]bool{}
	for _, cand := range cands {
		if cache.inlined[cand.m] {
			continue
		}
		tryInlineLambda(f, cand, records, methodInfo, allMethods, cache, globals, graph, nameCount, arkuiRec, refsCache, nil)
	}
}
