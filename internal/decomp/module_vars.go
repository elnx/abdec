package decomp

import (
	"fmt"
	"strings"

	"github.com/elnx/abdec/internal/abc"
	"github.com/elnx/abdec/internal/isa"
)

// renderModuleVars renders top-level module bindings recovered from
// func_main_0 before the class/function bodies.
func renderModuleVars(f *abc.File, classes []*abc.Class, cache *methodCache) string {
	decls := collectModuleVars(f, classes)
	if len(decls) == 0 {
		return ""
	}
	var b strings.Builder
	for _, d := range decls {
		kw := "const"
		if d.mutable {
			kw = "let"
		}
		typ := d.typ
		if typ == "" {
			typ = "any"
		}
		fmt.Fprintf(&b, "%s %s: %s = %s;\n", kw, d.name, typ, exprString(d.value))
	}
	b.WriteByte('\n')
	return b.String()
}

// modVarDecl is one recovered top-level module binding.
type modVarDecl struct {
	slot       int
	name       string
	typ        string
	value      Expr
	mutable    bool
	moduleSlot bool
}

// modVarValue is the concrete scalar/literal value of a module slot. A nil
// expr means the value is unknown or opaque and must not be emitted.
type modVarValue struct {
	expr Expr
	typ  string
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
				if d == nil || d.value == nil || d.name == "" {
					continue
				}
				if !validIdent(d.name) || isReservedWord(d.name) || conflict[d.name] {
					continue
				}
				if ex, ok := byName[d.name]; ok {
					if ex.typ != d.typ || exprString(ex.value) != exprString(d.value) {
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

// moduleVarsForFuncMain extracts slot names and concrete initializer values
// from one func_main_0, then marks bindings written by class methods as let.
func moduleVarsForFuncMain(f *abc.File, c *abc.Class, m *abc.Method) []*modVarDecl {
	decls, names := moduleInitialDecls(f, c, m)
	if len(decls) == 0 {
		return nil
	}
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
	return decls
}

// moduleInitialDecls simulates the straight-line module setup in func_main_0.
// It only accepts the initial newlexenvwithname scope-names array and
// concrete values created by literal instructions; assignments after control
// flow or opaque values are skipped rather than guessed.
func moduleInitialDecls(f *abc.File, c *abc.Class, m *abc.Method) ([]*modVarDecl, map[int]string) {
	if f == nil || c == nil || m == nil || m.Code == nil || len(m.Code.Bytes) == 0 {
		return nil, nil
	}
	insts := isa.Decode(m.Code.Bytes)
	for i := range insts {
		if insts[i].Unknown || insts[i].Insn == nil {
			return nil, nil
		}
	}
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
	if firstEnv < 0 {
		return nil, nil
	}
	firstMnemonic := baseMnemonic(insts[firstEnv].Insn.Mnemonic)
	for i := range firstEnv {
		mn := baseMnemonic(insts[i].Insn.Mnemonic)
		if insts[i].Insn.Jump || insts[i].Insn.Return || isReturn(mn) || mn == "throw" || mn == "rethrow" {
			return nil, nil
		}
	}
	var names map[int]string
	if firstMnemonic == "newlexenvwithname" {
		names = lexEnvNamesFor(f, m, &insts[firstEnv])
	}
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
		order   []*modVarDecl
		states  = map[moduleSlotKey]*modVarSlotState{}
		regs    = map[uint32]modVarValue{}
		acc     modVarValue
		stack   []int
		tainted bool
	)
	setReg := func(r uint32, v modVarValue) {
		if v.expr == nil {
			delete(regs, r)
			return
		}
		regs[r] = v
	}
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
		if conditional || val.expr == nil {
			st.blocked = true
			return
		}
		d := &modVarDecl{slot: slot, name: name, typ: val.typ, value: val.expr, moduleSlot: module}
		st.decl = d
		order = append(order, d)
	}

	for i := firstEnv; i < len(insts); i++ {
		in := &insts[i]
		mn := baseMnemonic(in.Insn.Mnemonic)
		imms := immsOf(in)
		regOperands := regsOf(in)
		switch mn {
		case "nop":
		case "newlexenv", "newlexenvwithname":
			stack = append(stack, in.Offset)
			acc = modVarValue{}
		case "poplexenv":
			if len(stack) > 0 {
				stack = stack[:len(stack)-1]
			}
		case "lda":
			acc = modVarValue{}
			if len(regOperands) > 0 {
				acc = regs[regOperands[0]]
			}
		case "sta":
			if len(regOperands) > 0 {
				setReg(regOperands[0], acc)
			}
		case "mov":
			if len(regOperands) >= 2 {
				setReg(regOperands[0], regs[regOperands[1]])
			}
		case "ldai":
			if len(imms) > 0 {
				acc = numberVal(intExpr(imms[0].I))
			} else {
				acc = modVarValue{}
			}
		case "fldai":
			if len(imms) > 0 {
				acc = numberVal(floatExpr(imms[0].F))
			} else {
				acc = modVarValue{}
			}
		case "lda.str":
			if s, ok := moduleStringOperand(f, m, in); ok {
				acc = stringVal(stringExpr(s))
			} else {
				acc = modVarValue{}
			}
		case "ldtrue":
			acc = boolVal(boolExpr(true))
		case "ldfalse":
			acc = boolVal(boolExpr(false))
		case "ldnull", "lda.null":
			acc = anyVal(nullExpr())
		case "ldundefined", "lda.undefined":
			acc = anyVal(undefinedExpr())
		case "ldnan":
			acc = numberVal(&Raw{Text: "NaN"})
		case "ldinfinity":
			acc = numberVal(&Raw{Text: "Infinity"})
		case "ldhole":
			acc = modVarValue{}
		case "createemptyobject":
			acc = anyVal(&ObjectLit{})
		case "createemptyarray":
			acc = anyVal(&ArrayLit{})
		case "createobjectwithbuffer":
			acc = modVarValue{}
			if off, ok := moduleLiteralOffset(f, m, in); ok {
				if e, ok := moduleLiteralObject(f, off); ok {
					acc = anyVal(e)
				}
			}
		case "createarraywithbuffer":
			acc = modVarValue{}
			if off, ok := moduleLiteralOffset(f, m, in); ok {
				if e, ok := moduleLiteralArray(f, off); ok {
					acc = anyVal(e)
				}
			}
		case "stlexvar":
			if len(imms) < 2 {
				break
			}
			level, slot := int(imms[0].U), int(imms[1].U)
			value := acc
			if len(regOperands) > 0 {
				// deprecated.stlexvar carries the value in a register.
				value = regs[regOperands[0]]
			}
			if idx := len(stack) - 1 - level; idx == 0 {
				conditional := tainted || moduleProtectedOffset(m.Code.TryBlocks, in.Offset)
				recordSlot(false, slot, value, conditional)
			}
		case "stmodulevar":
			if len(imms) < 1 {
				break
			}
			slot := int(imms[0].U)
			conditional := tainted || moduleProtectedOffset(m.Code.TryBlocks, in.Offset)
			recordSlot(true, slot, acc, conditional)
		default:
			moduleInvalidateWritten(in, regs)
			if in.Insn.Acc == isa.AccOut || in.Insn.Acc == isa.AccInOut {
				acc = modVarValue{}
			}
		}
		if in.Insn.Jump || in.Insn.Return || isReturn(mn) || mn == "throw" || mn == "rethrow" {
			// Do not carry straight-line state across control flow; stores
			// after this point are only allowed to make an earlier binding
			// mutable, never to define a new initializer.
			tainted = true
			regs = map[uint32]modVarValue{}
			acc = modVarValue{}
		}
	}
	return order, names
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
		insts := isa.Decode(m.Code.Bytes)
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
			depth, ok := lexUniqueOwnDepth(m, in.Offset)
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
		for _, in := range isa.Decode(m.Code.Bytes) {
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
		insts := isa.Decode(m.Code.Bytes)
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
			depths := []int{0}
			if flow != nil {
				depths = depths[:0]
				for _, state := range flow.byIndex[i] {
					depths = append(depths, len(state))
				}
				if len(depths) == 0 {
					continue
				}
			}
			for _, depth := range depths {
				if level < depth || level-depth != moduleLevel {
					continue
				}
				if chain.levels[moduleLevel][slot] != name {
					continue
				}
				out[slot] = true
				break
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
		if v.Kind == isa.ID && v.IDKind == "string" {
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
		if v.Kind == isa.ID && v.IDKind == "literalarray" {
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
