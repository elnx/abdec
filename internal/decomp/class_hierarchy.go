package decomp

import (
	"maps"
	"strings"

	"github.com/elnx/abdec/internal/abc"
	"github.com/elnx/abdec/internal/isa"
)

// Source classes compiled to current ABC formats keep their superclass in the
// defineclasswithbuffer superclass register instead of Class.SuperID, which is
// zero for module class groups (and for records emitted before the field was
// populated). This file recovers that register's provenance and maps each
// class group (or ordinary class record) to a source-level superclass name.
// Anything ambiguous or unresolved is dropped: a missing extends is safer than
// inventing an inheritance edge.

type classValueKind uint8

const (
	classValueUnknown classValueKind = iota
	classValueNone
	classValuePath
)

// classValue is an abstract value for one register/accumulator slice. Unknown
// is the zero value so absent entries in a flow state stay unresolved.
type classValue struct {
	kind classValueKind
	name string
}

func classPathValue(path string) classValue {
	if !classPathValid(path) {
		return classValue{}
	}
	return classValue{kind: classValuePath, name: path}
}

func classPathValid(path string) bool {
	if path == "" {
		return false
	}
	for part := range strings.SplitSeq(path, ".") {
		if !lexSourceName(part) {
			return false
		}
	}
	return true
}

type classFlowState struct {
	regs map[uint32]classValue
	acc  classValue
}

func cloneClassFlowState(st classFlowState) classFlowState {
	out := classFlowState{acc: st.acc}
	if len(st.regs) > 0 {
		out.regs = make(map[uint32]classValue, len(st.regs))
		maps.Copy(out.regs, st.regs)
	}
	return out
}

func (st classFlowState) reg(r uint32) classValue {
	if v, ok := st.regs[r]; ok {
		return v
	}
	return classValue{}
}

func (st *classFlowState) setReg(r uint32, v classValue) {
	if v.kind == classValueUnknown {
		if st.regs != nil {
			delete(st.regs, r)
		}
		return
	}
	if st.regs == nil {
		st.regs = map[uint32]classValue{}
	}
	st.regs[r] = v
}

func mergeClassFlowStates(a, b classFlowState) classFlowState {
	out := classFlowState{}
	if a.acc == b.acc && a.acc.kind != classValueUnknown {
		out.acc = a.acc
	}
	if len(a.regs) > 0 && len(b.regs) > 0 {
		for r, v := range a.regs {
			if bv, ok := b.regs[r]; ok && bv == v {
				if out.regs == nil {
					out.regs = map[uint32]classValue{}
				}
				out.regs[r] = v
			}
		}
	}
	return out
}

func equalClassFlowStates(a, b classFlowState) bool {
	if a.acc != b.acc || len(a.regs) != len(b.regs) {
		return false
	}
	for r, v := range a.regs {
		if bv, ok := b.regs[r]; !ok || bv != v {
			return false
		}
	}
	return true
}

type classSuperAccumulator struct {
	value   classValue
	set     bool
	invalid bool
}

func (a *classSuperAccumulator) add(v classValue) {
	if a.invalid {
		return
	}
	if v.kind == classValueUnknown {
		a.invalid = true
		return
	}
	if !a.set {
		a.value = v
		a.set = true
		return
	}
	if a.value != v {
		a.invalid = true
	}
}

func (a *classSuperAccumulator) path() string {
	if a.invalid || !a.set || a.value.kind != classValuePath {
		return ""
	}
	return a.value.name
}

type classHierarchy struct {
	groups   map[string]string
	ordinary string
}

// classSuperclassName returns the source-level superclass recovered from the
// record's defineclasswithbuffer operands. It only runs when Class.SuperID is
// absent so packed superclass metadata keeps precedence.
func classSuperclassName(f *abc.File, c *abc.Class, cache *methodCache) string {
	if f == nil || c == nil || c.SuperID != 0 {
		return ""
	}
	record := c
	if c.ID != 0 {
		if canon := f.ClassAt(c.ID); canon != nil {
			record = canon
		}
	}
	h := classHierarchyFor(f, cache, record)
	if h == nil {
		return ""
	}
	if key, ok := moduleClassGroupKey(c); ok {
		return h.groups[key]
	}
	return h.ordinary
}

// moduleClassGroupKey reports whether c is one class-group view synthesized by
// the module layout. Such a view contains only methods of one group and a
// constructor whose suffix names the view.
func moduleClassGroupKey(c *abc.Class) (string, bool) {
	if c == nil || c.Name == "" {
		return "", false
	}
	key := ""
	matched := false
	for _, m := range c.Methods {
		if m == nil {
			continue
		}
		info := parseModuleMethod(m)
		switch info.kind {
		case moduleMethodSkipped:
			continue
		case moduleMethodGroupCtor:
			if key == "" {
				key = info.groupKey
			} else if key != info.groupKey {
				return "", false
			}
			if info.ctorName == c.Name {
				matched = true
			}
		case moduleMethodGroupMethod:
			if key == "" {
				key = info.groupKey
			} else if key != info.groupKey {
				return "", false
			}
		default:
			return "", false
		}
	}
	if key == "" || !matched {
		return "", false
	}
	return key, true
}

func classHierarchyFor(f *abc.File, cache *methodCache, record *abc.Class) *classHierarchy {
	if f == nil || record == nil {
		return nil
	}
	if cache != nil {
		if h, ok := cache.classHier[record]; ok {
			return h
		}
	}
	h := computeClassHierarchy(f, record)
	if cache != nil {
		if cache.classHier == nil {
			cache.classHier = map[*abc.Class]*classHierarchy{}
		}
		cache.classHier[record] = h
	}
	return h
}

type classDefinition struct {
	isGroup  bool
	groupKey string
	value    classValue
}

func computeClassHierarchy(f *abc.File, record *abc.Class) *classHierarchy {
	h := &classHierarchy{}
	groups := map[string]*classSuperAccumulator{}
	var ordinary classSuperAccumulator
	for _, m := range record.Methods {
		if m == nil || m.Code == nil || len(m.Code.Bytes) == 0 {
			continue
		}
		for _, def := range methodClassDefinitions(f, record, m) {
			if def.isGroup {
				acc := groups[def.groupKey]
				if acc == nil {
					acc = &classSuperAccumulator{}
					groups[def.groupKey] = acc
				}
				acc.add(def.value)
				continue
			}
			ordinary.add(def.value)
		}
	}
	if len(groups) > 0 {
		h.groups = map[string]string{}
		for key, acc := range groups {
			if name := acc.path(); name != "" {
				h.groups[key] = name
			}
		}
	}
	h.ordinary = ordinary.path()
	return h
}

func methodHasDefineClass(insts []isa.Inst) bool {
	for i := range insts {
		in := &insts[i]
		if in.Insn != nil && baseMnemonic(in.Insn.Mnemonic) == "defineclasswithbuffer" {
			return true
		}
	}
	return false
}

func methodClassDefinitions(f *abc.File, record *abc.Class, m *abc.Method) []classDefinition {
	insts := decodedInsts(m)
	if len(insts) == 0 || !methodHasDefineClass(insts) {
		return nil
	}
	cfg := buildCFGWithInsts(f, m.Code.Bytes, m.Code.TryBlocks, insts)
	n := len(cfg.blocks)
	if n == 0 {
		return nil
	}
	inStates := make([]classFlowState, n)
	outStates := make([]classFlowState, n)
	pending := make([]bool, n)
	queue := make([]int, 0, n)
	for i := range cfg.blocks {
		if cfg.reachable[i] {
			pending[i] = true
			queue = append(queue, i)
		}
	}
	ctx := classFlowContext{
		f:       f,
		record:  record,
		method:  m,
		symbols: newLexModuleSymbols(f, record),
	}
	push := func(i int) {
		if i < 0 || i >= n || !cfg.reachable[i] || pending[i] {
			return
		}
		pending[i] = true
		queue = append(queue, i)
	}
	for len(queue) > 0 {
		bi := queue[0]
		queue = queue[1:]
		pending[bi] = false
		b := cfg.blocks[bi]
		inState := classFlowState{}
		if bi != 0 && len(b.pred) > 0 {
			first := true
			for _, pi := range b.pred {
				if pi < 0 || pi >= n || !cfg.reachable[pi] {
					continue
				}
				if first {
					inState = cloneClassFlowState(outStates[pi])
					first = false
					continue
				}
				inState = mergeClassFlowStates(inState, outStates[pi])
			}
		}
		inStates[bi] = inState
		st := cloneClassFlowState(inState)
		for pos := range b.insts {
			st = ctx.transfer(b.insts, pos, st)
		}
		if !equalClassFlowStates(outStates[bi], st) {
			outStates[bi] = st
			for _, s := range b.succ {
				push(s)
			}
		}
	}

	var defs []classDefinition
	for bi, b := range cfg.blocks {
		if !cfg.reachable[bi] {
			continue
		}
		st := cloneClassFlowState(inStates[bi])
		for pos := range b.insts {
			in := &b.insts[pos]
			if in.Insn != nil && baseMnemonic(in.Insn.Mnemonic) == "defineclasswithbuffer" {
				super := st.reg(classSuperReg(in))
				defs = append(defs, classDefinitionsForSite(f, m, in, super)...)
			}
			st = ctx.transfer(b.insts, pos, st)
		}
	}
	return defs
}

func classSuperReg(in *isa.Inst) uint32 {
	var reg uint32
	has := false
	for _, v := range in.Values {
		if v.Kind == isa.Reg {
			reg = v.Reg
			has = true
		}
	}
	if !has {
		return ^uint32(0)
	}
	return reg
}

func classDefinitionsForSite(f *abc.File, m *abc.Method, in *isa.Inst, super classValue) []classDefinition {
	target := moduleInstructionMethod(f, m, in)
	keys := map[string]bool{}
	if target != nil {
		info := parseModuleMethod(target)
		if info.kind == moduleMethodGroupCtor || info.kind == moduleMethodGroupMethod {
			if info.groupKey != "" {
				keys[info.groupKey] = true
			}
		}
	}
	for _, lm := range literalMethods(f, m, in) {
		if lm == nil {
			continue
		}
		info := parseModuleMethod(lm)
		if info.kind == moduleMethodGroupCtor || info.kind == moduleMethodGroupMethod {
			if info.groupKey != "" {
				keys[info.groupKey] = true
			}
		}
	}
	if len(keys) == 1 {
		for key := range keys {
			return []classDefinition{{isGroup: true, groupKey: key, value: super}}
		}
	}
	if len(keys) > 1 {
		// The literal and constructor evidence disagree about the group; fail
		// closed for every candidate instead of assigning the edge to one.
		out := make([]classDefinition, 0, len(keys))
		for key := range keys {
			out = append(out, classDefinition{isGroup: true, groupKey: key})
		}
		return out
	}
	if target == nil {
		return []classDefinition{{}}
	}
	return []classDefinition{{value: super}}
}

type classFlowContext struct {
	f       *abc.File
	record  *abc.Class
	method  *abc.Method
	symbols *lexModuleSymbols
}

func (ctx *classFlowContext) transfer(insts []isa.Inst, pos int, st classFlowState) classFlowState {
	in := &insts[pos]
	if in.Insn == nil {
		st.regs = nil
		st.acc = classValue{}
		return st
	}
	mn := baseMnemonic(in.Insn.Mnemonic)
	switch mn {
	case "mov":
		regs := regValues(in)
		if len(regs) >= 2 {
			st.setReg(regs[0], st.reg(regs[1]))
		} else {
			clear(st.regs)
		}
		return st
	case "lda":
		if regs := regValues(in); len(regs) > 0 {
			st.acc = st.reg(regs[0])
		} else {
			st.acc = classValue{}
		}
		return st
	case "sta":
		if regs := regValues(in); len(regs) > 0 {
			st.setReg(regs[0], st.acc)
		}
		return st
	case "ldhole", "ldundefined", "ldnull", "lda.undefined", "lda.null":
		st.acc = classValue{kind: classValueNone}
		return st
	case "ldlexvar":
		st.acc = classValue{}
		if name := classHoleNameAhead(ctx.f, ctx.method, insts, pos); name != "" {
			st.acc = classPathValue(name)
		}
		return st
	case "ldobjbyname":
		recv := st.acc
		if regs := regValues(in); len(regs) > 0 {
			recv = st.reg(regs[0])
		}
		st.acc = classValue{}
		if recv.kind == classValuePath {
			if prop := stringOperand(ctx.f, ctx.method, in); prop != "" {
				st.acc = classPathValue(recv.name + "." + prop)
			}
		}
		return st
	case "tryldglobalbyname", "ldglobalvar":
		st.acc = classValue{}
		if name := stringOperand(ctx.f, ctx.method, in); name != "" {
			st.acc = classPathValue(name)
		}
		return st
	case "defineclasswithbuffer":
		st.acc = classValue{}
		if target := moduleInstructionMethod(ctx.f, ctx.method, in); target != nil {
			if name := classDefinitionValueName(ctx.f, target); name != "" {
				st.acc = classPathValue(name)
			}
		}
		return st
	case "ldexternalmodulevar", "ldlocalmodulevar",
		"callruntime.ldlazymodulevar", "callruntime.wideldlazymodulevar",
		"callruntime.ldlazysendablemodulevar", "callruntime.wideldlazysendablemodulevar",
		"callruntime.ldsendableexternalmodulevar", "callruntime.wideldsendableexternalmodulevar",
		"callruntime.ldsendablelocalmodulevar", "callruntime.wideldsendablelocalmodulevar",
		"getmodulenamespace", "ldmodulenamespace":
		st.acc = classValue{}
		if name := ctx.symbols.opName(mn, ctx.f, ctx.method, in); name != "" {
			st.acc = classPathValue(name)
		}
		return st
	}
	if in.Insn.Acc == isa.AccOut || in.Insn.Acc == isa.AccInOut {
		st.acc = classValue{}
	}
	if len(in.Insn.Operands) != len(in.Values) {
		st.regs = nil
		return st
	}
	for i, op := range in.Insn.Operands {
		if op.Kind != isa.Reg || op.Dir == isa.DirIn {
			continue
		}
		st.setReg(in.Values[i].Reg, classValue{})
	}
	return st
}

func regValues(in *isa.Inst) []uint32 {
	var out []uint32
	for _, v := range in.Values {
		if v.Kind == isa.Reg {
			out = append(out, v.Reg)
		}
	}
	return out
}

func classHoleNameAhead(f *abc.File, m *abc.Method, insts []isa.Inst, pos int) string {
	for j := pos + 1; j < len(insts); j++ {
		p := &insts[j]
		if p.Insn == nil {
			return ""
		}
		mn := baseMnemonic(p.Insn.Mnemonic)
		if mn == "throw.undefinedifholewithname" {
			return stringOperand(f, m, p)
		}
		if mn == "nop" {
			continue
		}
		if p.Insn.Acc == isa.AccOut || p.Insn.Acc == isa.AccInOut {
			return ""
		}
		if p.Insn.Jump || mn == "return" || mn == "returnundefined" || mn == "throw" {
			return ""
		}
	}
	return ""
}

// classDefinitionValueName names the class value produced by a
// defineclasswithbuffer instruction. Group constructors use their group name;
// ordinary classes use the owning record name or a plain constructor name.
func classDefinitionValueName(f *abc.File, target *abc.Method) string {
	if f == nil || target == nil {
		return ""
	}
	info := parseModuleMethod(target)
	if info.kind == moduleMethodGroupCtor || info.kind == moduleMethodGroupMethod {
		if classPathValid(info.ctorName) {
			return info.ctorName
		}
		return ""
	}
	if target.ClassID != 0 {
		if class := f.ClassAt(target.ClassID); class != nil {
			if name := class.Name; name != "" && name != "Anonymous" && classPathValid(name) {
				return name
			}
		}
	}
	if !strings.HasPrefix(target.Name, "#") {
		name := sanitizeMember(target.Name)
		if name != "" && name != "constructor" && classPathValid(name) {
			return name
		}
	}
	return ""
}
