package decomp

import (
	"fmt"
	"maps"
	"slices"
	"sort"
	"strings"
	"sync"

	"github.com/elnx/abdec/internal/abc"
	"github.com/elnx/abdec/internal/isa"
)

// renderModuleVars renders top-level module bindings recovered from
// func_main_0 before the class/function bodies.
func renderModuleVars(f *abc.File, classes []*abc.Class, cache *methodCache) string {
	decls := collectModuleVars(f, classes)
	decls = appendDecompiledModuleVars(f, classes, cache, decls)
	if len(decls) == 0 {
		return ""
	}
	return renderModuleVarDecls(decls)
}

func renderModuleVarDecls(decls []*modVarDecl) string {
	var b strings.Builder
	for i := 0; i < len(decls); {
		if group, ok := moduleDestructRun(decls, i); ok {
			kw := "const"
			if decls[i].mutable {
				kw = "let"
			}
			b.WriteString(kw)
			b.WriteString(" { ")
			for j, member := range group.members {
				if j > 0 {
					b.WriteString(", ")
				}
				b.WriteString(member.key)
				if member.key != member.name {
					b.WriteString(": ")
					b.WriteString(member.name)
				}
			}
			fmt.Fprintf(&b, " } = %s;\n", exprString(group.obj))
			i = group.end
			continue
		}
		d := decls[i]
		i++
		if d == nil {
			continue
		}
		kw := "const"
		if d.mutable {
			kw = "let"
		}
		typ := d.typ
		if typ == "" {
			typ = "any"
		}
		if d.declOnly {
			fmt.Fprintf(&b, "let %s: %s;\n", d.name, typ)
			continue
		}
		value := exprString(d.value)
		if expr := unwrapPerfResourceRefExpr(d.value); expr != d.value {
			value = exprString(expr)
		}
		fmt.Fprintf(&b, "%s %s: %s = %s;\n", kw, d.name, typ, value)
	}
	b.WriteByte('\n')
	return b.String()
}

// moduleDestructMember is one binding in a reconstructed object destructuring
// declaration: object property key bound to the module variable name.
type moduleDestructMember struct {
	key  string
	name string
}

type moduleDestructGroup struct {
	end     int
	obj     *ObjectLit
	members []moduleDestructMember
}

// moduleDestructRun groups consecutive module bindings initialized as
// property reads from the same pure object literal
// (`const a = {...}.a; const b = {...}.b;`). The original bytecode evaluates
// the literal once and extracts each property; emitting one destructuring
// declaration preserves that order and avoids repeating the literal. Groups
// fail closed on side-effecting literals, differing mutability/types, invalid
// or duplicate keys, and any non-contiguous declaration.
func moduleDestructRun(decls []*modVarDecl, start int) (moduleDestructGroup, bool) {
	var group moduleDestructGroup
	if start < 0 || start >= len(decls) {
		return group, false
	}
	first := decls[start]
	if first == nil || first.declOnly || !moduleDestructAnyType(first.typ) {
		return group, false
	}
	prop, ok := first.value.(*Prop)
	if !ok || prop == nil {
		return group, false
	}
	obj, ok := prop.Obj.(*ObjectLit)
	if !ok || !moduleLiteralSideEffectFree(obj) {
		return group, false
	}
	key := prop.Name
	if !moduleDestructKeySafe(key) || !validIdent(first.name) || isReservedWord(first.name) {
		return group, false
	}
	objText := exprString(obj)
	members := []moduleDestructMember{{key: key, name: first.name}}
	keys := map[string]bool{key: true}
	names := map[string]bool{first.name: true}
	end := start + 1
	for end < len(decls) {
		d := decls[end]
		if d == nil || d.declOnly || d.mutable != first.mutable || !moduleDestructAnyType(d.typ) {
			break
		}
		p, ok := d.value.(*Prop)
		if !ok || p == nil {
			break
		}
		o, ok := p.Obj.(*ObjectLit)
		if !ok || exprString(o) != objText {
			break
		}
		if !moduleDestructKeySafe(p.Name) || keys[p.Name] {
			break
		}
		if !validIdent(d.name) || isReservedWord(d.name) || names[d.name] {
			break
		}
		keys[p.Name] = true
		names[d.name] = true
		members = append(members, moduleDestructMember{key: p.Name, name: d.name})
		end++
	}
	if len(members) < 2 {
		return group, false
	}
	return moduleDestructGroup{end: end, obj: obj, members: members}, true
}

func moduleDestructAnyType(typ string) bool {
	return typ == "" || typ == declAny
}

func moduleDestructKeySafe(key string) bool {
	return validIdent(key) && !isReservedWord(key)
}

// moduleLiteralSideEffectFree accepts only literals whose evaluation performs
// no calls, allocations with observable behavior, property coercions or
// iterator protocols, so evaluating the shared literal once at the group start
// cannot change timing relative to the per-property declarations it replaces.
func moduleLiteralSideEffectFree(e Expr) bool {
	switch x := e.(type) {
	case nil, *Const:
		return true
	case *Var:
		return x.Name != ""
	case *ObjectLit:
		for _, f := range x.Fields {
			if !moduleLiteralSideEffectFree(f.Value) {
				return false
			}
		}
		return true
	case *ArrayLit:
		for i, el := range x.Elems {
			if i < len(x.Spread) && x.Spread[i] {
				return false
			}
			if !moduleLiteralSideEffectFree(el) {
				return false
			}
		}
		return true
	}
	return false
}

// modVarDecl is one recovered top-level module binding.
type modVarDecl struct {
	slot       int
	name       string
	typ        string
	value      Expr
	mutable    bool
	moduleSlot bool
	// declOnly marks a file-scope binding whose initializer stays in
	// func_main_0 (an unnamed module lexical cell captured by closures).
	declOnly bool
}

// modVarValue is the concrete scalar/literal value of a module slot. A nil
// expr means the value is unknown or opaque and must not be emitted.
type modVarValue struct {
	expr Expr
	typ  string
	// funcRef marks a function reference produced by definefunc. It is a
	// valid expression for object literals and call arguments, but a module
	// binding initialized directly from it is not a recovered constant.
	funcRef bool
}

type modVarSlotState struct {
	decl    *modVarDecl
	blocked bool
}

// collectModuleVars extracts module bindings from every func_main_0 in the
// source group and merges duplicate names. Conflicting duplicates are dropped.
func collectModuleVars(f *abc.File, classes []*abc.Class) []*modVarDecl {
	if f == nil || len(classes) == 0 {
		return nil
	}
	var order []string
	byName := map[string]*modVarDecl{}
	conflict := map[string]bool{}
	for _, c := range classes {
		if c == nil {
			continue
		}
		for _, m := range c.Methods {
			if m == nil || m.Name != "func_main_0" || m.Code == nil || len(m.Code.Bytes) == 0 {
				continue
			}
			for _, d := range moduleVarsForFuncMain(f, c, m) {
				if d == nil || d.name == "" || (d.value == nil && !d.declOnly) {
					continue
				}
				if !validIdent(d.name) || isReservedWord(d.name) || conflict[d.name] {
					continue
				}
				if ex, ok := byName[d.name]; ok {
					if ex.typ != d.typ || ex.declOnly != d.declOnly || exprString(ex.value) != exprString(d.value) {
						conflict[d.name] = true
						delete(byName, d.name)
						continue
					}
					ex.mutable = ex.mutable || d.mutable
					continue
				}
				byName[d.name] = d
				order = append(order, d.name)
			}
		}
	}
	out := make([]*modVarDecl, 0, len(byName))
	for _, name := range order {
		if d := byName[name]; d != nil {
			out = append(out, d)
		}
	}
	return out
}

// moduleVarsCache memoizes moduleVarsForFuncMain per func_main_0 method. The
// analysis scans every method of the class to recover lexical slot names and
// mutability, and it is requested by audit, group-globals, rendering and the
// module-main pass, so recomputing it repeats the whole-class bytecode scan.
var moduleVarsCache sync.Map // map[*abc.Method][]modVarDecl

// moduleVarsForFuncMain extracts slot names and concrete initializer values
// from one func_main_0, then marks bindings written by class methods as let.
func moduleVarsForFuncMain(f *abc.File, c *abc.Class, m *abc.Method) []*modVarDecl {
	if m != nil {
		if v, ok := moduleVarsCache.Load(m); ok {
			vals := v.([]modVarDecl)
			out := make([]*modVarDecl, len(vals))
			for i := range vals {
				d := vals[i]
				out[i] = &d
			}
			return out
		}
	}
	res := moduleVarsForFuncMainCompute(f, c, m)
	if m != nil {
		vals := make([]modVarDecl, len(res))
		for i, d := range res {
			vals[i] = *d
		}
		moduleVarsCache.Store(m, vals)
	}
	return res
}

func moduleVarsForFuncMainCompute(f *abc.File, c *abc.Class, m *abc.Method) []*modVarDecl {
	decls, names := moduleInitialDecls(f, c, m)
	extra := moduleLexCellDecls(f, c, m)
	mutable := moduleMutableSlots(f, c, names, m)
	moduleNames := moduleVarSlotNames(f, c)
	mutableModule := moduleMutableModuleSlots(f, c, moduleNames, m)
	for _, d := range decls {
		if d.moduleSlot {
			if mutableModule[d.slot] {
				d.mutable = true
			}
			continue
		}
		if mutable[d.slot] {
			d.mutable = true
		}
	}
	for _, d := range extra {
		if d == nil || d.name == "" {
			continue
		}
		dup := false
		for _, prev := range decls {
			if prev != nil && prev.name == d.name {
				dup = true
				break
			}
		}
		if dup {
			continue
		}
		decls = append(decls, d)
	}
	decls = appendModuleFallbackDecls(f, c, m, decls)
	return decls
}

// appendModuleFallbackDecls adds declaration-only file-scope bindings for
// recovered module lexical variables and module export slots whose concrete
// initializer could not be reproduced. The initializer stays in func_main_0,
// but the binding still exists at file scope so class methods, lambdas and the
// module initializer resolve the same recovered name instead of leaving a free
// identifier.
func appendModuleFallbackDecls(f *abc.File, c *abc.Class, m *abc.Method, decls []*modVarDecl) []*modVarDecl {
	if f == nil || c == nil || m == nil {
		return decls
	}
	existing := make(map[string]bool, len(decls))
	for _, d := range decls {
		if d != nil && d.name != "" {
			existing[d.name] = true
		}
	}
	declared := moduleDeclaredNames(c)
	importNames := map[string]bool{}
	for _, name := range moduleImportSlotNames(f, c) {
		if name != "" {
			importNames[name] = true
		}
	}
	referenced := moduleReferencedGuardNames(f, c)
	add := func(d *modVarDecl) {
		if d == nil || d.name == "" || !referenced[d.name] || existing[d.name] || declared[d.name] || importNames[d.name] {
			return
		}
		existing[d.name] = true
		decls = append(decls, d)
	}
	if off, ok := moduleLexFrameOffset(m); ok {
		if graph := moduleClosureGraph(f, c); graph != nil {
			var keys []lexOwnSlotKey
			for key := range graph.ownSlots {
				if key.method == m.ID && key.off == off {
					keys = append(keys, key)
				}
			}
			sort.Slice(keys, func(i, j int) bool { return keys[i].slot < keys[j].slot })
			for _, key := range keys {
				info := graph.ownSlots[key]
				name := info.name
				if info.bad || !info.seen || name == "" || !lexUsableName(name) ||
					strings.HasPrefix(name, "$") || info.flags&lexNameGeneric != 0 {
					continue
				}
				add(&modVarDecl{slot: key.slot, name: name, typ: "any", mutable: true, declOnly: true})
			}
		}
	}
	if names := moduleVarSlotNames(f, c); len(names) > 0 {
		slots := map[int]bool{}
		for _, in := range decodedInsts(m) {
			if in.Insn == nil || baseMnemonic(in.Insn.Mnemonic) != "stmodulevar" {
				continue
			}
			if imms := immsOf(&in); len(imms) > 0 {
				slots[int(imms[0].U)] = true
			}
		}
		ordered := make([]int, 0, len(slots))
		for slot := range slots {
			ordered = append(ordered, slot)
		}
		sort.Ints(ordered)
		for _, slot := range ordered {
			name := names[slot]
			if name == "" || !lexUsableName(name) || strings.HasPrefix(name, "$") {
				continue
			}
			add(&modVarDecl{slot: slot, name: name, typ: "any", mutable: true, moduleSlot: true, declOnly: true})
		}
	}
	return decls
}

// moduleReferencedGuardNames returns every binding name carried by a
// throw.undefinedifholewithname guard anywhere in the module record. Such a
// guard is emitted by the compiler when another method reads a module binding,
// so it proves the name is observable even when the initializer itself could
// not be symbolically evaluated.
func moduleReferencedGuardNames(f *abc.File, c *abc.Class) map[string]bool {
	out := map[string]bool{}
	if c == nil {
		return out
	}
	for _, m := range c.Methods {
		if m == nil || m.Code == nil || len(m.Code.Bytes) == 0 {
			continue
		}
		for _, in := range decodedInsts(m) {
			if in.Insn == nil || baseMnemonic(in.Insn.Mnemonic) != "throw.undefinedifholewithname" {
				continue
			}
			if name, ok := moduleStringOperand(f, m, &in); ok && name != "" {
				out[name] = true
			}
		}
	}
	return out
}

// moduleInitialDecls simulates the module setup in func_main_0 through its
// normal control flow. Stores on every normal path (for example after the
// standard module globalThis/Object prologue) are accepted; stores behind a
// branch, inside a loop, or protected by a try table stay conditional. Values
// are tracked with a forward dataflow that joins different path values to
// unknown so no initializer is guessed.
func moduleInitialDecls(f *abc.File, c *abc.Class, m *abc.Method) ([]*modVarDecl, map[int]string) {
	if f == nil || c == nil || m == nil || m.Code == nil || len(m.Code.Bytes) == 0 {
		return nil, nil
	}
	insts := decodedInsts(m)
	for i := range insts {
		if insts[i].Unknown || insts[i].Insn == nil {
			return nil, nil
		}
	}
	imports := moduleImportSlotNames(f, c)
	perf := modulePerfScaffolding(insts, imports)
	firstEnv := -1
	for i := range insts {
		switch baseMnemonic(insts[i].Insn.Mnemonic) {
		case "newlexenv", "newlexenvwithname":
			firstEnv = i
		}
		if firstEnv >= 0 {
			break
		}
	}
	startIdx := firstEnv
	firstMnemonic := ""
	trackLexEnv := firstEnv >= 0
	if startIdx < 0 {
		// A module whose bindings all live in module-variable slots has no
		// lexical environment; start the analysis at the method entry.
		startIdx = 0
	} else {
		for i := range firstEnv {
			if perf.ignored[insts[i].Offset] {
				continue
			}
			mn := baseMnemonic(insts[i].Insn.Mnemonic)
			if mn == "stmodulevar" || mn == "stlexvar" {
				// Module bindings were already being initialized before this
				// environment was created, so it is a nested class/closure
				// environment rather than the module lexical environment.
				trackLexEnv = false
				continue
			}
			if insts[i].Insn.Jump || insts[i].Insn.Return || isReturn(mn) || mn == "throw" || mn == "rethrow" {
				return nil, nil
			}
		}
		if trackLexEnv {
			firstMnemonic = baseMnemonic(insts[firstEnv].Insn.Mnemonic)
		} else {
			startIdx = 0
		}
	}
	var names map[int]string
	if trackLexEnv && firstMnemonic == "newlexenvwithname" {
		names = lexEnvNamesFor(f, m, &insts[firstEnv])
	}
	if trackLexEnv {
		guardNames := moduleLexSlotNames(f, c, m)
		if firstMnemonic == "newlexenv" || len(names) == 0 {
			names = guardNames
		} else if len(guardNames) > 0 {
			for slot, name := range guardNames {
				if names[slot] == "" {
					names[slot] = name
				}
			}
		}
	}
	moduleNames := moduleVarSlotNames(f, c)
	if len(names) == 0 && len(moduleNames) == 0 {
		return nil, nil
	}
	declared := moduleDeclaredNames(c)

	type moduleSlotKey struct {
		module bool
		slot   int
	}
	var (
		order  []*modVarDecl
		states = map[moduleSlotKey]*modVarSlotState{}
	)
	numberVal := func(e Expr) modVarValue { return modVarValue{expr: e, typ: "number"} }
	stringVal := func(e Expr) modVarValue { return modVarValue{expr: e, typ: "string"} }
	boolVal := func(e Expr) modVarValue { return modVarValue{expr: e, typ: "boolean"} }
	anyVal := func(e Expr) modVarValue { return modVarValue{expr: e, typ: "any"} }

	recordSlot := func(module bool, slot int, val modVarValue, conditional bool) {
		name := names[slot]
		if module {
			name = moduleNames[slot]
		}
		if name == "" || !validIdent(name) || isReservedWord(name) || declared[name] {
			return
		}
		key := moduleSlotKey{module: module, slot: slot}
		st := states[key]
		if st == nil {
			st = &modVarSlotState{}
			states[key] = st
		}
		if st.decl != nil {
			// A second store to a declared slot makes the module binding
			// mutable; the first concrete initializer stays the declaration.
			st.decl.mutable = true
			return
		}
		if st.blocked {
			return
		}
		if conditional || val.expr == nil || val.funcRef {
			st.blocked = true
			return
		}
		d := &modVarDecl{slot: slot, name: name, typ: val.typ, value: val.expr, moduleSlot: module}
		st.decl = d
		order = append(order, d)
	}

	flowInsts := insts[startIdx:]
	blocks, flowOK := moduleFlowBlocks(flowInsts, m.Code.TryBlocks, perf.skipFallthrough)
	if !flowOK || len(blocks) == 0 {
		return nil, nil
	}
	n := len(blocks)
	reachable := make([]bool, n)
	var visit func(int)
	visit = func(i int) {
		if i < 0 || i >= n || reachable[i] {
			return
		}
		reachable[i] = true
		for _, s := range blocks[i].succ {
			visit(s)
		}
	}
	visit(0)
	var terminals []int
	for i := range blocks {
		if !reachable[i] || len(blocks[i].succ) != 0 {
			continue
		}
		if moduleNormalExit(&flowInsts[blocks[i].end-1]) {
			terminals = append(terminals, i)
		}
	}
	dom := moduleBlockDominators(blocks, reachable)
	inCycle := make([]bool, n)
	for i := range blocks {
		if reachable[i] {
			inCycle[i] = moduleBlockInCycle(i, blocks, reachable)
		}
	}
	unconditional := func(i int) bool {
		if i < 0 || i >= n || !reachable[i] || inCycle[i] || len(terminals) == 0 {
			return false
		}
		for _, t := range terminals {
			if !dom[t].has(i) {
				return false
			}
		}
		return true
	}

	type moduleSlotStore struct {
		module bool
		slot   int
		value  modVarValue
	}
	slotDisplayName := func(module bool, slot int) string {
		if module {
			return moduleNames[slot]
		}
		return names[slot]
	}
	storeSlotBinding := func(st *moduleSimState, module bool, slot int, val modVarValue, allowBind bool) {
		if st == nil {
			return
		}
		var target *map[int]moduleSlotBinding
		if module {
			target = &st.moduleSlots
		} else {
			target = &st.lexSlots
		}
		name := slotDisplayName(module, slot)
		if !allowBind || val.expr == nil || name == "" || !validIdent(name) || isReservedWord(name) {
			if *target != nil {
				delete(*target, slot)
			}
			return
		}
		if *target == nil {
			*target = map[int]moduleSlotBinding{}
		}
		(*target)[slot] = moduleSlotBinding{val: val, name: name}
	}
	loadSlotBinding := func(st *moduleSimState, module bool, slot int) modVarValue {
		if st == nil {
			return modVarValue{}
		}
		var source map[int]moduleSlotBinding
		if module {
			source = st.moduleSlots
		} else {
			source = st.lexSlots
		}
		b, ok := source[slot]
		if !ok || b.name == "" || b.val.expr == nil {
			return modVarValue{}
		}
		return modVarValue{expr: varExpr(b.name), typ: b.val.typ}
	}
	transfer := func(in *isa.Inst, st *moduleSimState, allowBind bool) *moduleSlotStore {
		if in == nil || in.Insn == nil {
			return nil
		}
		mn := baseMnemonic(in.Insn.Mnemonic)
		imms := immsOf(in)
		regs := regsOf(in)
		safeBind := allowBind && !moduleProtectedOffset(m.Code.TryBlocks, in.Offset)
		setReg := func(r uint32, v modVarValue) {
			if v.expr == nil {
				delete(st.regs, r)
				return
			}
			if st.regs == nil {
				st.regs = map[uint32]modVarValue{}
			}
			st.regs[r] = v
		}
		switch mn {
		case "nop":
		case "newlexenv", "newlexenvwithname":
			if trackLexEnv && st.stackKnown {
				st.stack = append(st.stack, in.Offset)
			}
			st.acc = modVarValue{}
		case "poplexenv":
			if st.stackKnown && len(st.stack) > 0 {
				st.stack = st.stack[:len(st.stack)-1]
			}
		case "lda":
			st.acc = modVarValue{}
			if len(regs) > 0 {
				st.acc = st.regs[regs[0]]
			}
		case "sta":
			if len(regs) > 0 {
				setReg(regs[0], st.acc)
			}
		case "mov":
			if len(regs) >= 2 {
				setReg(regs[0], st.regs[regs[1]])
			}
		case "ldai":
			if len(imms) > 0 {
				st.acc = numberVal(intExpr(imms[0].I))
			} else {
				st.acc = modVarValue{}
			}
		case "fldai":
			if len(imms) > 0 {
				st.acc = numberVal(floatExpr(imms[0].F))
			} else {
				st.acc = modVarValue{}
			}
		case "lda.str":
			if s, ok := moduleStringOperand(f, m, in); ok {
				st.acc = stringVal(stringExpr(s))
			} else {
				st.acc = modVarValue{}
			}
		case "ldtrue":
			st.acc = boolVal(boolExpr(true))
		case "ldfalse":
			st.acc = boolVal(boolExpr(false))
		case "ldnull", "lda.null":
			st.acc = anyVal(nullExpr())
		case "ldundefined", "lda.undefined":
			st.acc = anyVal(undefinedExpr())
		case "ldnan":
			st.acc = numberVal(&Raw{Text: "NaN"})
		case "ldinfinity":
			st.acc = numberVal(&Raw{Text: "Infinity"})
		case "ldhole":
			st.acc = modVarValue{}
		case "ldglobal":
			st.acc = anyVal(varExpr("globalThis"))
		case "tryldglobalbyname":
			st.acc = modVarValue{}
			if name, ok := moduleStringOperand(f, m, in); ok && name != "" {
				st.acc = anyVal(globalName(name))
			}
		case "ldexternalmodulevar",
			"callruntime.ldlazymodulevar", "callruntime.wideldlazymodulevar",
			"callruntime.ldlazysendablemodulevar", "callruntime.wideldlazysendablemodulevar",
			"callruntime.ldsendableexternalmodulevar", "callruntime.wideldsendableexternalmodulevar":
			st.acc = modVarValue{}
			if len(imms) > 0 {
				if name := imports[int(imms[0].U)]; name != "" {
					st.acc = anyVal(varExpr(name))
				}
			}
		case "ldlocalmodulevar",
			"callruntime.ldsendablelocalmodulevar", "callruntime.wideldsendablelocalmodulevar":
			st.acc = modVarValue{}
			if len(imms) > 0 {
				st.acc = loadSlotBinding(st, true, int(imms[0].U))
			}
		case "ldlexvar":
			st.acc = modVarValue{}
			if len(imms) >= 2 && st.stackKnown {
				level, slot := int(imms[0].U), int(imms[1].U)
				if idx := len(st.stack) - 1 - level; idx == 0 {
					st.acc = loadSlotBinding(st, false, slot)
				}
			}
		case "definefunc":
			st.acc = modVarValue{}
			if target := moduleInstructionMethod(f, m, in); target != nil {
				if name := methodRefName(f, target); name != "" && validIdent(name) && !isReservedWord(name) {
					st.acc = modVarValue{expr: varExpr(name), typ: "any", funcRef: true}
				}
			}
		case "defineclasswithbuffer":
			st.acc = modVarValue{}
			if target := moduleInstructionMethod(f, m, in); target != nil && target.IsConstructor() {
				if name := methodRefName(f, target); name != "" && validIdent(name) && !isReservedWord(name) {
					st.acc = anyVal(varExpr(name))
				}
			}
		case "newobjrange":
			st.acc = modVarValue{}
			if len(regs) == 0 || len(imms) < 1 {
				moduleInvalidateMutableLits(st)
				break
			}
			start := regs[len(regs)-1]
			count := int(lastImm(in))
			if count < 1 || start+uint32(count) > 256 {
				moduleInvalidateMutableLits(st)
				break
			}
			callee := st.regs[start]
			args := make([]Expr, 0, count-1)
			ok := callee.expr != nil && moduleSimpleNewCallee(callee.expr)
			if ok {
				for i := 1; i < count; i++ {
					v := st.regs[start+uint32(i)]
					if v.expr == nil {
						ok = false
						break
					}
					args = append(args, v.expr)
				}
			}
			if !ok {
				moduleInvalidateMutableLits(st)
				break
			}
			newExpr := &New{Callee: callee.expr, Args: args}
			moduleInvalidateMutableArgs(st, append([]Expr{callee.expr}, args...)...)
			st.acc = modVarValue{expr: newExpr, typ: moduleNewExprType(callee.expr)}
		case "createemptyobject":
			st.acc = anyVal(&ObjectLit{})
		case "createemptyarray":
			st.acc = anyVal(&ArrayLit{})
		case "createobjectwithbuffer":
			st.acc = modVarValue{}
			if off, ok := moduleLiteralOffset(f, m, in); ok {
				if e, ok := moduleLiteralObject(f, off); ok {
					st.acc = anyVal(e)
				}
			}
		case "createarraywithbuffer":
			st.acc = modVarValue{}
			if off, ok := moduleLiteralOffset(f, m, in); ok {
				if e, ok := moduleLiteralArray(f, off); ok {
					st.acc = anyVal(e)
				}
			}
		case "ldobjbyname":
			obj := st.acc
			if len(regs) > 0 {
				obj = st.regs[regs[0]]
			}
			name, ok := moduleStringOperand(f, m, in)
			if !ok || name == "" || obj.expr == nil {
				st.acc = modVarValue{}
			} else {
				st.acc = anyVal(&Prop{Obj: obj.expr, Name: name})
			}
		case "ldobjbyindex":
			obj := st.acc
			if len(regs) > 0 {
				// deprecated.ldobjbyindex carries the receiver in a register.
				obj = st.regs[regs[0]]
			}
			if modulePerfTracerBase(obj.expr) {
				st.acc = anyVal(&Index{Obj: obj.expr, Idx: intExpr(lastImm(in))})
				break
			}
			moduleInvalidateMutableLits(st)
			moduleInvalidateWritten(in, st.regs)
			if in.Insn.Acc == isa.AccOut || in.Insn.Acc == isa.AccInOut {
				st.acc = modVarValue{}
			}
		case "callthis0", "callthis1", "callthis2", "callthis3":
			if len(regs) == 0 {
				st.acc = modVarValue{}
				moduleInvalidateMutableLits(st)
				break
			}
			callee := st.acc
			recv := st.regs[regs[0]]
			args := make([]Expr, 0, len(regs)-1)
			ok := callee.expr != nil && recv.expr != nil
			if ok {
				for _, r := range regs[1:] {
					v := st.regs[r]
					if v.expr == nil {
						ok = false
						break
					}
					args = append(args, v.expr)
				}
			}
			if !ok {
				st.acc = modVarValue{}
				moduleInvalidateMutableLits(st)
				break
			}
			expr, ok := moduleCallWithReceiverExpr(callee.expr, recv.expr, args)
			if !ok {
				st.acc = modVarValue{}
				moduleInvalidateMutableLits(st)
				break
			}
			moduleInvalidateMutableArgs(st, append([]Expr{callee.expr, recv.expr}, args...)...)
			st.acc = modVarValue{expr: expr, typ: moduleCallExprType(callee.expr)}
		case "callarg0", "callarg1", "callarg2", "callarg3", "callargs2", "callargs3":
			callee := st.acc
			if modulePerfTracerIndex(callee.expr) {
				st.acc = modVarValue{}
				break
			}
			if callee.expr == nil {
				st.acc = modVarValue{}
				moduleInvalidateMutableLits(st)
				break
			}
			// A property callee needs its receiver to preserve `this`; only a
			// plain global/import function can be emitted as callee(args).
			if _, ok := callee.expr.(*Var); !ok {
				st.acc = modVarValue{}
				moduleInvalidateMutableLits(st)
				break
			}
			args := make([]Expr, 0, len(regs))
			ok := true
			for _, r := range regs {
				v := st.regs[r]
				if v.expr == nil {
					ok = false
					break
				}
				args = append(args, v.expr)
			}
			if !ok {
				st.acc = modVarValue{}
				moduleInvalidateMutableLits(st)
				break
			}
			moduleInvalidateMutableArgs(st, append([]Expr{callee.expr}, args...)...)
			st.acc = modVarValue{
				expr: &Call{Callee: callee.expr, Args: args},
				typ:  moduleCallExprType(callee.expr),
			}
		case "callrange", "callargsrange":
			if modulePerfTracerIndex(st.acc.expr) {
				st.acc = modVarValue{}
				break
			}
			moduleInvalidateMutableLits(st)
			moduleInvalidateWritten(in, st.regs)
			if in.Insn.Acc == isa.AccOut || in.Insn.Acc == isa.AccInOut {
				st.acc = modVarValue{}
			}
		case "stlexvar":
			if len(imms) < 2 || !st.stackKnown {
				break
			}
			level, slot := int(imms[0].U), int(imms[1].U)
			if idx := len(st.stack) - 1 - level; idx != 0 {
				break
			}
			value := st.acc
			if len(regs) > 0 {
				// deprecated.stlexvar carries the value in a register.
				value = st.regs[regs[0]]
			}
			storeSlotBinding(st, false, slot, value, safeBind)
			return &moduleSlotStore{module: false, slot: slot, value: value}
		case "stmodulevar":
			if len(imms) < 1 {
				break
			}
			slot := int(imms[0].U)
			storeSlotBinding(st, true, slot, st.acc, safeBind)
			return &moduleSlotStore{module: true, slot: slot, value: st.acc}
		case "stobjbyname", "stownbyname", "definepropertybyname", "definefieldbyname":
			if len(regs) == 0 {
				break
			}
			obj := st.regs[regs[0]]
			key, ok := moduleStringOperand(f, m, in)
			if obj.expr == nil {
				break
			}
			if !ok || key == "" || st.acc.expr == nil {
				moduleInvalidateSimExpr(st, obj.expr)
				break
			}
			if updated, ok := moduleObjectLitSet(obj.expr, key, st.acc.expr); ok {
				moduleReplaceSimExpr(st, obj.expr, updated, obj.typ)
			} else {
				moduleInvalidateSimExpr(st, obj.expr)
			}
		case "stobjbyindex", "stownbyindex":
			if len(regs) == 0 {
				break
			}
			obj := st.regs[regs[0]]
			if obj.expr == nil || modulePerfTargetClassBase(obj.expr) {
				break
			}
			idx := int(lastImm(in))
			if st.acc.expr == nil || idx < 0 || idx > maxLiteralItems {
				moduleInvalidateSimExpr(st, obj.expr)
				break
			}
			if updated, ok := moduleArrayLitSet(obj.expr, idx, st.acc.expr); ok {
				moduleReplaceSimExpr(st, obj.expr, updated, obj.typ)
			} else {
				moduleInvalidateSimExpr(st, obj.expr)
			}
		case "stobjbyvalue", "stownbyvalue", "definepropertybyvalue", "definefieldbyvalue":
			if len(regs) == 0 {
				break
			}
			obj := st.regs[regs[0]]
			if obj.expr != nil && !modulePerfTargetClassBase(obj.expr) {
				// The deprecated encoding keeps the value in a register; a
				// dynamic key cannot be folded into a literal safely.
				moduleInvalidateSimExpr(st, obj.expr)
			}
		default:
			if strings.HasPrefix(mn, "throw.") {
				break
			}
			if op, ok := binaryOps[mn]; ok {
				lhs := modVarValue{}
				if len(regs) > 0 {
					lhs = st.regs[regs[0]]
				} else if len(imms) > 0 {
					lhs = numberVal(numericImm(imms[0]))
				}
				rhs := st.acc
				if lhs.expr == nil || rhs.expr == nil {
					st.acc = modVarValue{}
					break
				}
				st.acc = modVarValue{
					expr: &Bin{Op: op, L: lhs.expr, R: rhs.expr},
					typ:  moduleBinaryExprType(op, lhs.typ, rhs.typ),
				}
				break
			}
			switch mn {
			case "neg", "not", "bnot":
				operand := st.acc
				if len(regs) > 0 {
					operand = st.regs[regs[0]]
				}
				if operand.expr == nil {
					st.acc = modVarValue{}
					break
				}
				op := unaryOps[mn]
				st.acc = modVarValue{
					expr: &Un{Op: op, X: operand.expr},
					typ:  moduleUnaryExprType(op, operand.typ),
				}
			case "typeof":
				if st.acc.expr == nil {
					st.acc = modVarValue{}
				} else {
					st.acc = modVarValue{expr: &Un{Op: "typeof", X: st.acc.expr}, typ: "string"}
				}
			case "inc", "dec":
				operand := st.acc
				if len(regs) > 0 {
					operand = st.regs[regs[0]]
				}
				if operand.expr == nil {
					st.acc = modVarValue{}
					break
				}
				op := "+"
				if mn == "dec" {
					op = "-"
				}
				typ := "any"
				if operand.typ == "number" {
					typ = "number"
				}
				st.acc = modVarValue{expr: &Bin{Op: op, L: operand.expr, R: intExpr(1)}, typ: typ}
			case "isin", "instanceof":
				if len(regs) == 0 || st.regs[regs[0]].expr == nil || st.acc.expr == nil {
					st.acc = modVarValue{}
					break
				}
				op := "in"
				if mn == "instanceof" {
					op = "instanceof"
				}
				st.acc = modVarValue{
					expr: &Bin{Op: op, L: st.regs[regs[0]].expr, R: st.acc.expr},
					typ:  "boolean",
				}
			case "tonumber", "tonumeric":
				operand := st.acc
				if len(regs) > 0 {
					operand = st.regs[regs[0]]
				}
				if operand.expr == nil {
					st.acc = modVarValue{}
				} else {
					st.acc = modVarValue{expr: &Call{Callee: varExpr("Number"), Args: []Expr{operand.expr}}, typ: "number"}
				}
			case "tostring":
				if st.acc.expr == nil {
					st.acc = modVarValue{}
				} else {
					st.acc = modVarValue{expr: &Call{Callee: varExpr("String"), Args: []Expr{st.acc.expr}}, typ: "string"}
				}
			case "toboolean":
				if st.acc.expr == nil {
					st.acc = modVarValue{}
				} else {
					st.acc = modVarValue{expr: &Un{Op: "!!", X: st.acc.expr}, typ: "boolean"}
				}
			case "isnull", "isundefined":
				if st.acc.expr == nil {
					st.acc = modVarValue{}
					break
				}
				other := nullExpr()
				if mn == "isundefined" {
					other = undefinedExpr()
				}
				st.acc = modVarValue{expr: &Bin{Op: "===", L: st.acc.expr, R: other}, typ: "boolean"}
			case "callruntime.istrue", "callruntime.isfalse":
				if st.acc.expr == nil {
					st.acc = modVarValue{}
					break
				}
				op := "!!"
				if mn == "callruntime.isfalse" {
					op = "!"
				}
				st.acc = modVarValue{expr: &Un{Op: op, X: st.acc.expr}, typ: "boolean"}
			default:
				moduleInvalidateMutableLits(st)
				moduleInvalidateWritten(in, st.regs)
				if in.Insn.Acc == isa.AccOut || in.Insn.Acc == isa.AccInOut {
					st.acc = modVarValue{}
				}
			}
		}
		return nil
	}

	inStates := make([]*moduleSimState, n)
	queue := make([]int, 0, n)
	inQueue := make([]bool, n)
	push := func(i int) {
		if i >= 0 && i < n && !inQueue[i] {
			inQueue[i] = true
			queue = append(queue, i)
		}
	}
	inStates[0] = &moduleSimState{regs: map[uint32]modVarValue{}, stackKnown: true}
	push(0)
	for len(queue) > 0 {
		bi := queue[0]
		queue = queue[1:]
		inQueue[bi] = false
		st := cloneModuleSimState(inStates[bi])
		b := &blocks[bi]
		uncond := unconditional(bi)
		for idx := b.start; idx < b.end; idx++ {
			in := &flowInsts[idx]
			if perf.ignored[in.Offset] {
				continue
			}
			transfer(in, st, uncond)
		}
		for _, succ := range b.succ {
			if succ < 0 || succ >= n || !reachable[succ] {
				continue
			}
			if inStates[succ] == nil {
				inStates[succ] = cloneModuleSimState(st)
				push(succ)
			} else if joinModuleSimState(inStates[succ], st) {
				push(succ)
			}
		}
	}

	for bi := range blocks {
		b := &blocks[bi]
		var st *moduleSimState
		if reachable[bi] && inStates[bi] != nil {
			st = cloneModuleSimState(inStates[bi])
		} else {
			// Exception handlers and other non-normal blocks still run on
			// some paths; their stores stay conditional and block initializers
			// unless an earlier unconditional store already defined the slot.
			st = &moduleSimState{regs: map[uint32]modVarValue{}}
		}
		uncond := unconditional(bi)
		for idx := b.start; idx < b.end; idx++ {
			in := &flowInsts[idx]
			if perf.ignored[in.Offset] {
				continue
			}
			store := transfer(in, st, uncond)
			if store == nil {
				continue
			}
			conditional := !uncond || moduleProtectedOffset(m.Code.TryBlocks, in.Offset)
			recordSlot(store.module, store.slot, store.value, conditional)
		}
	}
	return order, names
}

// moduleSlotBinding is one module-environment slot whose source binding name
// is known and has been written unconditionally on the current path. Reads of
// such a slot yield the source identifier rather than an inlined literal so a
// later module initializer preserves references to the earlier declaration.
type moduleSlotBinding struct {
	val  modVarValue
	name string
}

type moduleSimState struct {
	regs        map[uint32]modVarValue
	acc         modVarValue
	stack       []int
	stackKnown  bool
	lexSlots    map[int]moduleSlotBinding
	moduleSlots map[int]moduleSlotBinding
}

func cloneModuleSimState(st *moduleSimState) *moduleSimState {
	out := &moduleSimState{
		regs:        make(map[uint32]modVarValue, len(st.regs)),
		acc:         st.acc,
		stackKnown:  st.stackKnown,
		lexSlots:    maps.Clone(st.lexSlots),
		moduleSlots: maps.Clone(st.moduleSlots),
	}
	maps.Copy(out.regs, st.regs)
	if st.stackKnown && len(st.stack) > 0 {
		out.stack = append([]int(nil), st.stack...)
	}
	return out
}

func moduleSlotBoundEqual(a, b moduleSlotBinding) bool {
	return a.name == b.name && moduleValEqual(a.val, b.val)
}

func joinModuleSlotMap(dst *map[int]moduleSlotBinding, src map[int]moduleSlotBinding) bool {
	changed := false
	if *dst == nil {
		*dst = map[int]moduleSlotBinding{}
	}
	for slot, cur := range *dst {
		other, ok := src[slot]
		if !ok || !moduleSlotBoundEqual(cur, other) {
			delete(*dst, slot)
			changed = true
		}
	}
	return changed
}

func moduleObjectLitSet(e Expr, key string, val Expr) (Expr, bool) {
	o, ok := e.(*ObjectLit)
	if !ok {
		return nil, false
	}
	fields := make([]ObjectField, len(o.Fields), len(o.Fields)+1)
	copy(fields, o.Fields)
	for i := range fields {
		if fields[i].Key == key {
			fields[i].Value = val
			return &ObjectLit{Fields: fields}, true
		}
	}
	fields = append(fields, ObjectField{Key: key, Value: val})
	return &ObjectLit{Fields: fields}, true
}

func moduleArrayLitSet(e Expr, idx int, val Expr) (Expr, bool) {
	a, ok := e.(*ArrayLit)
	if !ok || idx < 0 || idx > len(a.Elems) {
		return nil, false
	}
	for _, spread := range a.Spread {
		if spread {
			return nil, false
		}
	}
	elems := make([]Expr, len(a.Elems), max(len(a.Elems), idx+1))
	copy(elems, a.Elems)
	if idx == len(elems) {
		elems = append(elems, val)
	} else {
		elems[idx] = val
	}
	return &ArrayLit{Elems: elems}, true
}

func moduleReplaceSimExpr(st *moduleSimState, oldExpr, newExpr Expr, typ string) {
	if st == nil || oldExpr == nil || newExpr == nil {
		return
	}
	oldText := exprString(oldExpr)
	for r, v := range st.regs {
		if v.expr != nil && exprString(v.expr) == oldText {
			st.regs[r] = modVarValue{expr: newExpr, typ: typ}
		}
	}
	if st.acc.expr != nil && exprString(st.acc.expr) == oldText {
		st.acc = modVarValue{expr: newExpr, typ: typ}
	}
}

func moduleInvalidateSimExpr(st *moduleSimState, oldExpr Expr) {
	if st == nil || oldExpr == nil || !moduleMutableLiteral(oldExpr) {
		return
	}
	oldText := exprString(oldExpr)
	for r, v := range st.regs {
		if v.expr != nil && exprString(v.expr) == oldText {
			delete(st.regs, r)
		}
	}
}

func moduleMutableLiteral(e Expr) bool {
	switch e.(type) {
	case *ObjectLit, *ArrayLit:
		return true
	}
	return false
}

// moduleInvalidateMutableLits drops tracked object/array literals whose
// contents may have been changed by a call or an unmodeled instruction.
func moduleInvalidateMutableLits(st *moduleSimState) {
	if st == nil {
		return
	}
	for r, v := range st.regs {
		if v.expr != nil && moduleMutableLiteral(v.expr) {
			delete(st.regs, r)
		}
	}
	if st.acc.expr != nil && moduleMutableLiteral(st.acc.expr) {
		st.acc = modVarValue{}
	}
}

// moduleInvalidateMutableArgs drops tracked object/array literals that appear
// as operands of a call or construction. Unlike broad invalidation, a fresh
// array being populated in a register is preserved because it did not escape
// into the call.
func moduleInvalidateMutableArgs(st *moduleSimState, exprs ...Expr) {
	if st == nil || len(exprs) == 0 {
		return
	}
	targets := map[string]bool{}
	var collect func(Expr)
	collect = func(e Expr) {
		if e == nil {
			return
		}
		if moduleMutableLiteral(e) {
			targets[exprString(e)] = true
		}
		switch x := e.(type) {
		case *Prop:
			collect(x.Obj)
		case *Index:
			collect(x.Obj)
			collect(x.Idx)
		case *Call:
			collect(x.Callee)
			for _, a := range x.Args {
				collect(a)
			}
		case *New:
			collect(x.Callee)
			for _, a := range x.Args {
				collect(a)
			}
		case *Bin:
			collect(x.L)
			collect(x.R)
		case *Un:
			collect(x.X)
		case *Ternary:
			collect(x.Cond)
			collect(x.Then)
			collect(x.Else)
		case *ObjectLit:
			for _, f := range x.Fields {
				collect(f.Value)
			}
		case *ArrayLit:
			for _, el := range x.Elems {
				collect(el)
			}
		}
	}
	for _, e := range exprs {
		collect(e)
	}
	if len(targets) == 0 {
		return
	}
	for r, v := range st.regs {
		if v.expr != nil && moduleMutableLiteral(v.expr) && targets[exprString(v.expr)] {
			delete(st.regs, r)
		}
	}
	if st.acc.expr != nil && moduleMutableLiteral(st.acc.expr) && targets[exprString(st.acc.expr)] {
		st.acc = modVarValue{}
	}
}

func moduleValEqual(a, b modVarValue) bool {
	if a.expr == nil || b.expr == nil {
		return a.expr == nil && b.expr == nil
	}
	return a.typ == b.typ && a.funcRef == b.funcRef && exprString(a.expr) == exprString(b.expr)
}

func joinModuleSimState(dst, src *moduleSimState) bool {
	changed := false
	if dst.regs == nil {
		dst.regs = map[uint32]modVarValue{}
	}
	for r, v := range dst.regs {
		sv, ok := src.regs[r]
		if !ok || !moduleValEqual(v, sv) {
			delete(dst.regs, r)
			changed = true
		}
	}
	if !moduleValEqual(dst.acc, src.acc) {
		if dst.acc.expr != nil || dst.acc.typ != "" {
			dst.acc = modVarValue{}
			changed = true
		}
	}
	if dst.stackKnown {
		if !src.stackKnown || !slices.Equal(dst.stack, src.stack) {
			dst.stackKnown = false
			dst.stack = nil
			changed = true
		}
	}
	if joinModuleSlotMap(&dst.lexSlots, src.lexSlots) {
		changed = true
	}
	if joinModuleSlotMap(&dst.moduleSlots, src.moduleSlots) {
		changed = true
	}
	return changed
}

type modulePerfScaffoldInfo struct {
	ignored         map[int]bool
	skipFallthrough map[int]bool
}

// modulePerfScaffolding recognizes the compiler's perf instrumentation in
// func_main_0. The early tracer guard only reports perf state and returns
// before module initialization, so its fallthrough edge is not a module
// initialization path. Ignoring the guard and its tracer call keeps stores
// after the guard unconditional while ordinary conditionals keep both edges.
func modulePerfScaffolding(insts []isa.Inst, imports map[int]string) modulePerfScaffoldInfo {
	var out modulePerfScaffoldInfo
	if len(insts) == 0 {
		return out
	}
	idxAt := make(map[int]int, len(insts))
	for i := range insts {
		idxAt[insts[i].Offset] = i
	}
	markIgnored := func(from, to int) {
		if out.ignored == nil {
			out.ignored = map[int]bool{}
		}
		for i := from; i <= to; i++ {
			if i >= 0 && i < len(insts) {
				out.ignored[insts[i].Offset] = true
			}
		}
	}
	for j := 1; j < len(insts); j++ {
		in := &insts[j]
		if in.Insn == nil || !in.Insn.Jump || !in.Insn.Cond {
			continue
		}
		if baseMnemonic(in.Insn.Mnemonic) != "jeqz" {
			continue
		}
		startIdx, tracerRegs, ok := modulePerfGuardCondition(insts, j, imports)
		if !ok {
			continue
		}
		targetIdx, ok := idxAt[in.Target]
		if !ok || targetIdx <= j+1 {
			continue
		}
		if !modulePerfGuardBody(insts, j+1, targetIdx, tracerRegs) {
			continue
		}
		markIgnored(startIdx, j)
		markIgnored(j+1, targetIdx-1)
		if out.skipFallthrough == nil {
			out.skipFallthrough = map[int]bool{}
		}
		out.skipFallthrough[in.Offset] = true
	}
	return out
}

// modulePerfGuardCondition matches `undefined !== $perfTracers[idx]` ending in
// a `strictnoteq` + `jeqz`, allowing register-transport moves between the
// logical operations. The compiler's register allocator inserts `mov`
// shuffles into the condition and guard body in large modules, so matching
// only the dense six-instruction form misses those guards and turns every
// later module store into a conditional one.
func modulePerfGuardCondition(insts []isa.Inst, jumpIdx int, imports map[int]string) (int, map[uint32]bool, bool) {
	strictIdx := jumpIdx - 1
	for strictIdx >= 0 && insts[strictIdx].Insn != nil {
		mn := baseMnemonic(insts[strictIdx].Insn.Mnemonic)
		if mn == "nop" {
			strictIdx--
			continue
		}
		if mn == "strictnoteq" {
			break
		}
		return 0, nil, false
	}
	if strictIdx < 0 || insts[strictIdx].Insn == nil || baseMnemonic(insts[strictIdx].Insn.Mnemonic) != "strictnoteq" {
		return 0, nil, false
	}
	// Walk back over the condition's transport instructions until the
	// `undefined` load that starts it. Each candidate start is simulated
	// forward to prove the comparison operands, so a later `undefined` load in
	// unrelated code cannot satisfy the shape.
	const maxWindow = 32
	lo := max(0, strictIdx-maxWindow)
	for start := strictIdx - 1; start >= lo; start-- {
		if insts[start].Insn == nil {
			continue
		}
		mn := baseMnemonic(insts[start].Insn.Mnemonic)
		if mn != "ldundefined" && mn != "lda.undefined" {
			continue
		}
		tags, acc, ok := modulePerfConditionTags(insts, start, strictIdx, imports)
		if !ok {
			continue
		}
		strictRegs := regsOf(&insts[strictIdx])
		if len(strictRegs) != 1 {
			continue
		}
		regTag := tags[strictRegs[0]]
		if !((acc == "tracer" && regTag == "undef") || (acc == "undef" && regTag == "tracer")) {
			continue
		}
		tracerRegs := map[uint32]bool{}
		for r, tag := range tags {
			if tag == "tracer" {
				tracerRegs[r] = true
			}
		}
		if len(tracerRegs) == 0 {
			continue
		}
		return start, tracerRegs, true
	}
	return 0, nil, false
}

// modulePerfConditionTags simulates the register values of a perf tracer
// condition window. start is the leading undefined load and end is the
// strictnoteq index (exclusive). Only straight-line register transport,
// import/tracer loads, and one property-index load are accepted.
func modulePerfConditionTags(insts []isa.Inst, start, end int, imports map[int]string) (map[uint32]string, string, bool) {
	tags := map[uint32]string{}
	acc := ""
	sawTracerLoad := false
	for i := start; i < end; i++ {
		in := &insts[i]
		if in.Insn == nil {
			return nil, "", false
		}
		mn := baseMnemonic(in.Insn.Mnemonic)
		regs := regsOf(in)
		switch mn {
		case "nop":
		case "ldundefined", "lda.undefined":
			acc = "undef"
		case "ldexternalmodulevar":
			imms := immsOf(in)
			if len(imms) == 0 || imports[int(imms[0].U)] != "$perfTracers" {
				return nil, "", false
			}
			acc = "tracers"
		case "ldobjbyindex":
			if acc != "tracers" {
				return nil, "", false
			}
			acc = "tracer"
			sawTracerLoad = true
		case "sta":
			if len(regs) != 1 {
				return nil, "", false
			}
			if acc == "" {
				delete(tags, regs[0])
			} else {
				tags[regs[0]] = acc
			}
		case "lda":
			if len(regs) != 1 {
				return nil, "", false
			}
			acc = tags[regs[0]]
		case "mov":
			if len(regs) != 2 {
				return nil, "", false
			}
			if tag := tags[regs[1]]; tag == "" {
				delete(tags, regs[0])
			} else {
				tags[regs[0]] = tag
			}
		default:
			return nil, "", false
		}
	}
	return tags, acc, sawTracerLoad
}

// modulePerfGuardBody verifies that the guard arm only loads the tracer
// callee, calls it with the module arguments (and optional $perfTraceStates
// helper), and optionally returns undefined. Register moves may appear around
// the call; the tracer value is tracked through them so unrelated calls are
// rejected.
func modulePerfGuardBody(insts []isa.Inst, start, end int, tracerRegs map[uint32]bool) bool {
	tags := map[uint32]string{}
	for r := range tracerRegs {
		tags[r] = "tracer"
	}
	acc := ""
	sawCall := false
	sawReturn := false
	for i := start; i < end; i++ {
		in := &insts[i]
		if in.Insn == nil {
			return false
		}
		mn := baseMnemonic(in.Insn.Mnemonic)
		regs := regsOf(in)
		if sawReturn {
			if mn == "nop" {
				continue
			}
			return false
		}
		switch mn {
		case "nop":
		case "mov":
			if len(regs) != 2 || sawCall {
				return false
			}
			if tag := tags[regs[1]]; tag == "" {
				delete(tags, regs[0])
			} else {
				tags[regs[0]] = tag
			}
		case "sta":
			if len(regs) != 1 || sawCall {
				return false
			}
			if acc == "" {
				delete(tags, regs[0])
			} else {
				tags[regs[0]] = acc
			}
		case "lda":
			if len(regs) != 1 {
				return false
			}
			acc = tags[regs[0]]
		case "ldundefined", "lda.undefined":
			if !sawCall {
				return false
			}
			acc = "undef"
		case "callrange":
			if sawCall || acc != "tracer" {
				return false
			}
			imms := immsOf(in)
			if len(imms) < 2 {
				return false
			}
			// The trailing immediate is the argument count (3 or 4 for the
			// tracer call with/without $perfTraceStates). The leading immediate
			// is compiler-defined call metadata (older compilers put the total
			// register count there, newer ones a call-site index), so it is not
			// constrained here.
			count := imms[len(imms)-1].U
			if count < 3 || count > 4 {
				return false
			}
			sawCall = true
		case "callargs3":
			if sawCall || acc != "tracer" || len(regs) != 3 {
				return false
			}
			sawCall = true
		case "return", "returnundefined":
			if !sawCall {
				return false
			}
			sawReturn = true
		default:
			return false
		}
	}
	return sawCall
}

type moduleFlowBlock struct {
	start int
	end   int
	succ  []int
}

// moduleFlowBlocks builds an acyclic-or-looping normal CFG over the decoded
// instructions. Exception edges are deliberately absent: stores reachable only
// through a handler are never unconditional, and try-protected stores are
// rejected separately by offset.
func moduleFlowBlocks(insts []isa.Inst, tries []abc.TryBlock, skipFallthrough map[int]bool) ([]moduleFlowBlock, bool) {
	n := len(insts)
	if n == 0 {
		return nil, false
	}
	idxAt := make(map[int]int, n)
	for i := range insts {
		idxAt[insts[i].Offset] = i
	}
	leaders := map[int]bool{0: true}
	for i := range insts {
		in := &insts[i]
		if in.Insn == nil {
			continue
		}
		if in.Insn.Jump {
			if _, ok := idxAt[in.Target]; !ok {
				return nil, false
			}
			leaders[idxAt[in.Target]] = true
			if i+1 < n {
				leaders[i+1] = true
			}
		}
		if isTerminator(*in) && i+1 < n {
			leaders[i+1] = true
		}
	}
	// Exception handlers are not normal successors, but they must be separate
	// blocks so handler instructions never join a normal path.
	for _, tb := range tries {
		for _, cb := range tb.Catches {
			if idx, ok := idxAt[int(cb.HandlerPC)]; ok {
				leaders[idx] = true
			}
		}
	}
	starts := make([]int, 0, len(leaders))
	for idx := range leaders {
		starts = append(starts, idx)
	}
	sort.Ints(starts)
	blocks := make([]moduleFlowBlock, 0, len(starts))
	byStart := make(map[int]int, len(starts))
	for i, si := range starts {
		end := n
		if i+1 < len(starts) {
			end = starts[i+1]
		}
		if si >= end {
			continue
		}
		byStart[si] = len(blocks)
		blocks = append(blocks, moduleFlowBlock{start: si, end: end})
	}
	for bi := range blocks {
		b := &blocks[bi]
		last := &insts[b.end-1]
		if last.Insn == nil {
			continue
		}
		if last.Insn.Jump {
			if tb, ok := byStart[idxAt[last.Target]]; ok {
				b.succ = append(b.succ, tb)
			}
			if last.Insn.Cond && b.end < n && !skipFallthrough[last.Offset] {
				if tb, ok := byStart[b.end]; ok {
					b.succ = append(b.succ, tb)
				}
			}
			continue
		}
		if isTerminator(*last) {
			continue
		}
		if b.end < n {
			if tb, ok := byStart[b.end]; ok {
				b.succ = append(b.succ, tb)
			}
		}
	}
	return blocks, true
}

func moduleNormalExit(in *isa.Inst) bool {
	if in == nil || in.Insn == nil {
		return false
	}
	mn := baseMnemonic(in.Insn.Mnemonic)
	if in.Insn.Return || mn == "return" || mn == "returnundefined" {
		return true
	}
	if in.Insn.Jump || isTerminator(*in) {
		return false
	}
	return true
}

func moduleBlockDominators(blocks []moduleFlowBlock, reachable []bool) []bitset {
	n := len(blocks)
	dom := make([]bitset, n)
	all := newBitset(n)
	for i := range blocks {
		if reachable[i] {
			all.set(i)
		}
	}
	preds := make([][]int, n)
	for i := range blocks {
		if !reachable[i] {
			continue
		}
		for _, s := range blocks[i].succ {
			if s >= 0 && s < n && reachable[s] {
				preds[s] = append(preds[s], i)
			}
		}
	}
	for i := range blocks {
		dom[i] = all.clone()
	}
	if n > 0 {
		dom[0] = newBitset(n)
		dom[0].set(0)
	}
	for changed := true; changed; {
		changed = false
		for i := range blocks {
			if i == 0 || !reachable[i] {
				continue
			}
			var next bitset
			for _, p := range preds[i] {
				if next == nil {
					next = dom[p].clone()
				} else {
					next.and(dom[p])
				}
			}
			if next == nil {
				next = newBitset(n)
			}
			next.set(i)
			if !equalBits(next, dom[i]) {
				dom[i] = next
				changed = true
			}
		}
	}
	return dom
}

func moduleBlockInCycle(start int, blocks []moduleFlowBlock, reachable []bool) bool {
	if start < 0 || start >= len(blocks) || !reachable[start] {
		return false
	}
	seen := make([]bool, len(blocks))
	var visit func(int) bool
	visit = func(v int) bool {
		if v == start {
			return true
		}
		if v < 0 || v >= len(blocks) || !reachable[v] || seen[v] {
			return false
		}
		seen[v] = true
		for _, s := range blocks[v].succ {
			if s >= 0 && s < len(blocks) && reachable[s] && visit(s) {
				return true
			}
		}
		return false
	}
	for _, s := range blocks[start].succ {
		if s >= 0 && s < len(blocks) && reachable[s] && visit(s) {
			return true
		}
	}
	return false
}

func moduleCallWithReceiverExpr(callee, recv Expr, args []Expr) (Expr, bool) {
	if callee == nil || recv == nil {
		return nil, false
	}
	switch c := callee.(type) {
	case *Prop:
		if exprString(c.Obj) == exprString(recv) {
			return &Call{Callee: callee, Args: args}, true
		}
	case *Index:
		if exprString(c.Obj) == exprString(recv) {
			return &Call{Callee: callee, Args: args}, true
		}
	}
	return &Call{
		Callee: &Prop{Obj: callee, Name: "call"},
		Args:   append([]Expr{recv}, args...),
	}, true
}

// moduleInstructionMethod resolves the method entity operand of definefunc,
// definemethod and defineclasswithbuffer instructions.
func moduleInstructionMethod(f *abc.File, m *abc.Method, in *isa.Inst) *abc.Method {
	if f == nil || m == nil || in == nil {
		return nil
	}
	for _, v := range in.Values {
		if v.Kind != isa.ID || v.IDKind != isa.IDKindMethod {
			continue
		}
		off, ok := f.ResolveOffsetByIndex(m.ID, uint32(v.U))
		if !ok {
			return nil
		}
		return f.MethodAt(off)
	}
	return nil
}

// moduleSimpleNewCallee accepts only a plain global/local constructor or a
// dotted namespace/class path. Computed callees or call results fail closed.
func moduleSimpleNewCallee(e Expr) bool {
	switch x := e.(type) {
	case *Var:
		return x.Name != "" && validIdent(x.Name) && !isReservedWord(x.Name)
	case *Prop:
		if x.Name == "" || !validIdent(x.Name) {
			return false
		}
		switch obj := x.Obj.(type) {
		case *Var:
			return obj.Name != "" && validIdent(obj.Name) && !isReservedWord(obj.Name)
		case *Prop:
			return moduleSimpleNewCallee(obj)
		}
	}
	return false
}

func moduleNewExprType(callee Expr) string {
	switch x := callee.(type) {
	case *Var:
		return x.Name
	case *Prop:
		if x.Name != "" && validIdent(x.Name) {
			return x.Name
		}
	}
	return "any"
}

func moduleCallExprType(callee Expr) string {
	p, ok := callee.(*Prop)
	if !ok {
		return "any"
	}
	obj, ok := p.Obj.(*Var)
	if !ok {
		return "any"
	}
	switch obj.Name {
	case "Date":
		switch p.Name {
		case "now", "parse", "UTC":
			return "number"
		}
	case "Math":
		switch p.Name {
		case "floor", "ceil", "round", "trunc", "abs", "max", "min", "pow",
			"sqrt", "random", "sign", "log", "log2", "log10", "exp", "sin",
			"cos", "tan", "asin", "acos", "atan", "atan2", "hypot", "cbrt",
			"clz32", "fround", "imul":
			return "number"
		}
	case "Number":
		return "number"
	case "String":
		return "string"
	case "Boolean":
		return "boolean"
	}
	return "any"
}

func moduleBinaryExprType(op, l, r string) string {
	switch op {
	case "==", "!=", "===", "!==", "<", "<=", ">", ">=", "in", "instanceof":
		return "boolean"
	case "+":
		if l == "string" || r == "string" {
			return "string"
		}
	}
	if l == "number" && r == "number" {
		return "number"
	}
	return "any"
}

func moduleUnaryExprType(op, operand string) string {
	switch op {
	case "!":
		return "boolean"
	case "-", "+", "~":
		if operand == "number" {
			return "number"
		}
	}
	return "any"
}

// moduleImportSlotNames maps ldexternalmodulevar slots to local import names.
func moduleImportSlotNames(f *abc.File, c *abc.Class) map[int]string {
	if f == nil || c == nil {
		return nil
	}
	md := f.ModuleDataForClass(c)
	if md == nil {
		return nil
	}
	out := map[int]string{}
	for i, imp := range md.Imports {
		name := imp.LocalName
		if name == "" {
			name = imp.ImportName
		}
		if name == "" || !validIdent(name) || isReservedWord(name) {
			continue
		}
		out[i] = name
	}
	return out
}

// moduleInvalidateWritten clears registers written by an unmodeled
// instruction so an old concrete value cannot leak into a later store.
func moduleInvalidateWritten(in *isa.Inst, regs map[uint32]modVarValue) {
	if len(in.Insn.Operands) != len(in.Values) {
		clear(regs)
		return
	}
	for i, op := range in.Insn.Operands {
		if op.Kind == isa.Reg && op.Dir.Writes() {
			delete(regs, in.Values[i].Reg)
		}
	}
}

func moduleProtectedOffset(blocks []abc.TryBlock, off int) bool {
	for _, tb := range blocks {
		start := int(tb.StartPC)
		end := start + int(tb.Length)
		if off >= start && off < end {
			return true
		}
	}
	return false
}

// moduleDeclaredNames returns the source-level names of declarations rendered
// by the module layout (top-level functions, enums, and class groups). Module
// variable recovery must not duplicate those bindings from func_main_0 setup.
func moduleDeclaredNames(c *abc.Class) map[string]bool {
	if c == nil {
		return nil
	}
	out := map[string]bool{}
	for _, m := range c.Methods {
		if m == nil {
			continue
		}
		info := parseModuleMethod(m)
		if name := moduleConstructorClassName(m.Name); name != "" {
			out[name] = true
		}
		switch info.kind {
		case moduleMethodEnum:
			if info.ctorName != "" {
				out[info.ctorName] = true
			}
		case moduleMethodTopNamed:
			if name := methodDisplayName(m, map[string]int{}); name != "" {
				out[name] = true
			}
		case moduleMethodGroupCtor:
			if name := moduleConstructorClassName(m.Name); name != "" {
				out[name] = true
			}
		}
	}
	return out
}

// moduleVarSlotNames maps module-variable indices to the local export names in
// the record's module data. stmodulevar/ldlocalmodulevar indexes address this
// table.
func moduleVarSlotNames(f *abc.File, c *abc.Class) map[int]string {
	if f == nil || c == nil {
		return nil
	}
	md := f.ModuleDataForClass(c)
	if md == nil {
		return nil
	}
	out := map[int]string{}
	for i, ex := range md.Exports {
		name := ex.LocalName
		if name == "" {
			name = ex.ExportName
		}
		if name == "" || !validIdent(name) || isReservedWord(name) {
			continue
		}
		out[i] = name
	}
	return out
}

// moduleLexSlotNames recovers source names for slots of the module lexical
// environment from throw.undefinedifholewithname guards in the record's
// methods. The closure graph identifies which captured-chain level is the
// module environment; own lexical frames are excluded so unrelated locals
// cannot rename a module binding.
func moduleLexSlotNames(f *abc.File, c *abc.Class, main *abc.Method) map[int]string {
	if f == nil || c == nil {
		return nil
	}
	graph := moduleClosureGraph(f, c)
	if graph == nil {
		return nil
	}
	out := map[int]string{}
	bad := map[int]bool{}
	set := func(slot int, name string) {
		if name == "" || !validIdent(name) || isReservedWord(name) || bad[slot] {
			return
		}
		if prev := out[slot]; prev != "" && prev != name {
			bad[slot] = true
			delete(out, slot)
			return
		}
		out[slot] = name
	}
	for _, m := range c.Methods {
		if m == nil || m == main || m.Code == nil || len(m.Code.Bytes) == 0 {
			continue
		}
		chain := graph.captures[m.ID]
		if chain == nil {
			continue
		}
		moduleLevel := -1
		for lvl := range chain.levels {
			seen := false
			if lvl < len(chain.seen) && len(chain.seen[lvl]) > 0 {
				seen = true
			}
			if len(chain.levels[lvl]) > 0 || seen {
				moduleLevel = lvl
			}
		}
		if moduleLevel < 0 {
			continue
		}
		insts := decodedInsts(m)
		var depths map[int]int
		for i := range insts {
			in := &insts[i]
			if in.Insn == nil || in.Unknown {
				continue
			}
			if baseMnemonic(in.Insn.Mnemonic) != "ldlexvar" {
				continue
			}
			imm := immsOf(in)
			if len(imm) < 2 {
				continue
			}
			level, slot := int(imm[0].U), int(imm[1].U)
			if depths == nil {
				depths = lexUniqueOwnDepths(m)
			}
			depth, ok := depths[in.Offset]
			if !ok || level < depth {
				continue
			}
			if level-depth != moduleLevel {
				continue
			}
			if name := moduleGuardNameAfter(f, m, insts, i); name != "" {
				set(slot, name)
			}
		}
	}
	return out
}

// moduleGuardNameAfter returns the source binding name carried by a
// throw.undefinedifholewithname that follows a captured-variable read through
// only register transport instructions in the same straight-line block.
func moduleGuardNameAfter(f *abc.File, m *abc.Method, insts []isa.Inst, idx int) string {
	for j, n := idx+1, 0; j < len(insts) && n < 32; j, n = j+1, n+1 {
		next := &insts[j]
		if next.Insn == nil {
			return ""
		}
		mn := baseMnemonic(next.Insn.Mnemonic)
		if mn == "throw.undefinedifholewithname" {
			name, ok := moduleStringOperand(f, m, next)
			if ok {
				return name
			}
			return ""
		}
		switch mn {
		case "mov", "sta", "nop":
			continue
		}
		return ""
	}
	return ""
}

// moduleMutableModuleSlots finds module-variable slots written by methods
// other than the initializer. Such exported bindings must render as let rather
// than const.
func moduleMutableModuleSlots(f *abc.File, c *abc.Class, names map[int]string, skip *abc.Method) map[int]bool {
	if c == nil || len(names) == 0 {
		return nil
	}
	out := map[int]bool{}
	for _, m := range c.Methods {
		if m == nil || m == skip || m.Code == nil || len(m.Code.Bytes) == 0 {
			continue
		}
		for _, in := range decodedInsts(m) {
			if in.Insn == nil || in.Unknown {
				continue
			}
			if baseMnemonic(in.Insn.Mnemonic) != "stmodulevar" {
				continue
			}
			imm := immsOf(&in)
			if len(imm) < 1 {
				continue
			}
			slot := int(imm[0].U)
			if names[slot] != "" {
				out[slot] = true
			}
		}
	}
	return out
}

// moduleMutableSlots finds module slots written by methods of the class after
// initialization. The module environment is the outermost named frame in each
// method's captured lexical chain, located via the shared closure graph.
func moduleMutableSlots(f *abc.File, c *abc.Class, names map[int]string, skip *abc.Method) map[int]bool {
	if f == nil || c == nil || len(names) == 0 {
		return nil
	}
	graph := moduleClosureGraph(f, c)
	if graph == nil {
		return nil
	}
	out := map[int]bool{}
	for _, m := range c.Methods {
		if m == nil || m == skip || m.Code == nil || len(m.Code.Bytes) == 0 {
			continue
		}
		chain := graph.captures[m.ID]
		if chain == nil {
			continue
		}
		moduleLevel := -1
		for level, frame := range chain.levels {
			if len(frame) > 0 {
				moduleLevel = level
			}
		}
		if moduleLevel < 0 {
			continue
		}
		insts := decodedInsts(m)
		var flow *lexEnvStates
		if needsLexEnvFlow(insts, m.Code.TryBlocks) {
			flow = buildLexEnvStates(insts, m.Code.TryBlocks)
		}
		for i := range insts {
			in := &insts[i]
			if in.Insn == nil || in.Unknown {
				continue
			}
			if baseMnemonic(in.Insn.Mnemonic) != "stlexvar" {
				continue
			}
			imm := immsOf(in)
			if len(imm) < 2 {
				continue
			}
			level, slot := int(imm[0].U), int(imm[1].U)
			name := names[slot]
			if name == "" {
				continue
			}
			matchDepth := func(depth int) bool {
				if level < depth || level-depth != moduleLevel {
					return false
				}
				return chain.levels[moduleLevel][slot] == name
			}
			matched := false
			if flow != nil {
				n := flow.stateCount(i)
				for k := range n {
					if matchDepth(len(flow.stateAt(i, k))) {
						matched = true
						break
					}
				}
			} else {
				matched = matchDepth(0)
			}
			if matched {
				out[slot] = true
			}
		}
	}
	return out
}

// moduleClosureGraph returns the shared closure graph for c, building it on
// first use through the same per-class cache the decompiler uses.
func moduleClosureGraph(f *abc.File, c *abc.Class) *closureGraph {
	if f == nil || c == nil {
		return nil
	}
	v, _ := classGraphCache.LoadOrStore(c, &classGraphEntry{})
	e := v.(*classGraphEntry)
	e.once.Do(func() {
		e.graph = buildClosureGraph(f, c)
	})
	return e.graph
}

func moduleStringOperand(f *abc.File, m *abc.Method, in *isa.Inst) (string, bool) {
	for _, v := range in.Values {
		if v.Kind == isa.ID && v.IDKind == isa.IDKindString {
			off, ok := f.ResolveOffsetByIndex(m.ID, uint32(v.U))
			if !ok {
				return "", false
			}
			return f.String(off), true
		}
	}
	return "", false
}

func moduleLiteralOffset(f *abc.File, m *abc.Method, in *isa.Inst) (uint32, bool) {
	for _, v := range in.Values {
		if v.Kind == isa.ID && v.IDKind == isa.IDKindLiteralArray {
			return f.ResolveOffsetByIndex(m.ID, uint32(v.U))
		}
	}
	return 0, false
}

func moduleLiteralObject(f *abc.File, off uint32) (Expr, bool) {
	vals, err := f.ParseLiteralArray(off)
	if err != nil || len(vals)%2 != 0 || len(vals)/2 > maxLiteralItems {
		return nil, false
	}
	obj := &ObjectLit{Fields: make([]ObjectField, 0, len(vals)/2)}
	for i := 0; i+1 < len(vals); i += 2 {
		if vals[i].Tag != abc.LitString {
			return nil, false
		}
		value, ok := moduleLiteralValue(f, vals[i+1], 0)
		if !ok {
			return nil, false
		}
		obj.Fields = append(obj.Fields, ObjectField{Key: vals[i].S, Value: value})
	}
	return obj, true
}

func moduleLiteralArray(f *abc.File, off uint32) (Expr, bool) {
	vals, err := f.ParseLiteralArray(off)
	if err != nil {
		return nil, false
	}
	return moduleLiteralArrayValues(f, vals, 0)
}

// maxModuleLiteralDepth bounds recursive literal-array decoding for module
// initializers.
const maxModuleLiteralDepth = 16

func moduleLiteralArrayValues(f *abc.File, vals []abc.LiteralValue, depth int) (Expr, bool) {
	if depth > maxModuleLiteralDepth || len(vals) > maxLiteralItems {
		return nil, false
	}
	arr := &ArrayLit{Elems: make([]Expr, 0, len(vals))}
	for _, v := range vals {
		e, ok := moduleLiteralValue(f, v, depth+1)
		if !ok {
			return nil, false
		}
		arr.Elems = append(arr.Elems, e)
	}
	return arr, true
}

func moduleLiteralValue(f *abc.File, v abc.LiteralValue, depth int) (Expr, bool) {
	if depth > maxModuleLiteralDepth {
		return nil, false
	}
	switch v.Tag {
	case abc.LitInt:
		return intExpr(int64(int32(v.U))), true
	case abc.LitBool:
		return boolExpr(v.U != 0), true
	case abc.LitFloat:
		return floatExpr(float64(isa.ReadFloat32(uint32(v.U)))), true
	case abc.LitDouble:
		return floatExpr(isa.ReadFloat64(v.U)), true
	case abc.LitString:
		return stringExpr(v.S), true
	case abc.LitNull:
		return nullExpr(), true
	case abc.LitLiteralArray:
		if v.Sub == nil {
			return nil, false
		}
		return moduleLiteralArrayValues(f, v.Sub, depth)
	default:
		return nil, false
	}
}
