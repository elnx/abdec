package decomp

import (
	"math/bits"
	"sort"
	"strings"

	"github.com/elnx/abdec/internal/abc"
	"github.com/elnx/abdec/internal/isa"
)

// Native import usage analysis
//
// Module records identify imports from native shared libraries, but the
// implementation lives in the .so and the ABC only contains the call sites.
// The analysis below tracks values loaded from native import slots through
// registers, the accumulator, lexical captures and simple aliases, then
// records the export names reached through property reads, direct calls,
// constructors, dynamic constant keys and module exports.
//
// It is deliberately a must-not-invent-names analysis: when a property name is
// not encoded statically (for example a dynamic key from an arbitrary
// expression), no export name is guessed.

type nativeImportKey struct {
	local   string
	request string
}

type nativeImportKind uint8

const (
	nativeImportNamed nativeImportKind = iota
	nativeImportDefault
	nativeImportNamespace
)

type nativeTarget struct {
	slot       int
	key        nativeImportKey
	importName string
	kind       nativeImportKind
	exportName string
}

type nativeModuleContext struct {
	md         *abc.ModuleData
	targets    []nativeTarget
	bySlot     map[int]int
	byLocal    map[string][]int
	nsOrdinals []string
	nsByReq    map[int][]int
	nsByName   map[string][]int
}

func nativeImportKindOf(imp abc.ModuleImport) (nativeImportKind, string) {
	if imp.Namespace {
		return nativeImportNamespace, ""
	}
	name := imp.ImportName
	if name == "" || name == "default" {
		return nativeImportDefault, "default"
	}
	return nativeImportNamed, name
}

func newNativeModuleContext(md *abc.ModuleData) *nativeModuleContext {
	ctx := &nativeModuleContext{
		md:       md,
		bySlot:   map[int]int{},
		byLocal:  map[string][]int{},
		nsByReq:  map[int][]int{},
		nsByName: map[string][]int{},
	}
	if md == nil {
		return ctx
	}
	for i := range md.Imports {
		imp := &md.Imports[i]
		if imp.Namespace {
			ctx.nsOrdinals = append(ctx.nsOrdinals, imp.LocalName)
		}
		if !isNativeRequest(imp.Request) || imp.LocalName == "" {
			continue
		}
		kind, exportName := nativeImportKindOf(*imp)
		id := len(ctx.targets)
		t := nativeTarget{
			slot:       i,
			key:        nativeImportKey{local: imp.LocalName, request: imp.Request},
			importName: imp.ImportName,
			kind:       kind,
			exportName: exportName,
		}
		ctx.targets = append(ctx.targets, t)
		ctx.bySlot[i] = id
		ctx.byLocal[imp.LocalName] = append(ctx.byLocal[imp.LocalName], id)
	}
	for i := range ctx.targets {
		t := &ctx.targets[i]
		if t.kind == nativeImportNamespace {
			ctx.nsByReq[int(ctx.md.Imports[t.slot].RequestIndex)] = append(ctx.nsByReq[int(ctx.md.Imports[t.slot].RequestIndex)], i)
			ctx.nsByName[t.key.request] = append(ctx.nsByName[t.key.request], i)
		}
	}
	return ctx
}

func (ctx *nativeModuleContext) namespaceTargets(f *abc.File, m *abc.Method, in *isa.Inst) []int {
	if ctx == nil || ctx.md == nil {
		return nil
	}
	// Deprecated/string-encoded namespace loads name the module request.
	if s := stringOperand(f, m, in); s != "" {
		return ctx.nsByName[abc.NormalizeModuleRequest(s)]
	}
	idx := int(firstImm(in))
	// Current encoding: index into the namespace-import table in declaration
	// order, matching the decompiler's namespaceName resolution. If that slot
	// is present but not native, fall back only when the table is short/failed.
	if idx < len(ctx.nsOrdinals) {
		name := ctx.nsOrdinals[idx]
		if name != "" {
			var out []int
			for _, id := range ctx.byLocal[name] {
				if ctx.targets[id].kind == nativeImportNamespace {
					out = append(out, id)
				}
			}
			return out
		}
	}
	if ids := ctx.nsByReq[idx]; len(ids) > 0 {
		return ids
	}
	return nil
}

func nativeModuleLoadSlot(in *isa.Inst) (int, bool) {
	if in == nil || in.Insn == nil {
		return 0, false
	}
	m := baseMnemonic(in.Insn.Mnemonic)
	m = strings.TrimPrefix(m, "callruntime.")
	if after, ok := strings.CutPrefix(m, "wide"); ok {
		m = after
	}
	switch m {
	case "ldexternalmodulevar", "ldlazymodulevar",
		"ldsendableexternalmodulevar", "ldlazysendablemodulevar",
		"ldmodulevar":
		return int(firstImm(in)), true
	}
	return 0, false
}

func nativeNamespaceLoad(in *isa.Inst) bool {
	if in == nil || in.Insn == nil {
		return false
	}
	return baseMnemonic(in.Insn.Mnemonic) == "getmodulenamespace"
}

// collectNativeImports gathers native imports for one source group, resolves
// the export names actually referenced by its methods/module exports, and
// merges duplicate imports from shared module records.
func collectNativeImports(f *abc.File, classes []*abc.Class) []NativeImport {
	var out []NativeImport
	index := map[nativeImportKey]int{}
	used := map[nativeImportKey]map[string]bool{}
	contexts := map[*abc.ModuleData]*nativeModuleContext{}
	record := func(t nativeTarget, name string) {
		if name == "" {
			return
		}
		names := used[t.key]
		if names == nil {
			names = map[string]bool{}
			used[t.key] = names
		}
		names[name] = true
	}
	for _, c := range classes {
		md := f.ModuleDataForClass(c)
		if md == nil {
			continue
		}
		ctx := contexts[md]
		if ctx == nil {
			ctx = newNativeModuleContext(md)
			contexts[md] = ctx
		}
		for _, t := range ctx.targets {
			if _, ok := index[t.key]; ok {
				continue
			}
			index[t.key] = len(out)
			out = append(out, NativeImport{
				Local:     t.key.local,
				Import:    t.importName,
				Request:   t.key.request,
				Namespace: t.kind == nativeImportNamespace,
			})
		}
		// A native import that is re-exported locally is observable outside
		// this module even when no method body loads the binding.
		for _, ex := range md.Exports {
			if ex.Kind == "local" && ex.LocalName != "" {
				for _, id := range ctx.byLocal[ex.LocalName] {
					t := ctx.targets[id]
					switch t.kind {
					case nativeImportNamed:
						record(t, t.exportName)
					case nativeImportDefault:
						record(t, "default")
					case nativeImportNamespace:
						// Exporting the namespace binding as a whole does not name
						// individual native exports.
					}
				}
			}
			if ex.Kind == "indirect" && isNativeRequest(ex.Request) {
				name := ex.ImportName
				if name == "" {
					name = ex.ExportName
				}
				if name == "" {
					continue
				}
				for _, t := range ctx.targets {
					if t.key.request != ex.Request {
						continue
					}
					switch t.kind {
					case nativeImportNamed:
						if t.exportName == name || t.key.local == name {
							record(t, t.exportName)
						}
					case nativeImportDefault:
						if name == "default" || t.key.local == name {
							record(t, "default")
						}
					}
				}
			}
		}
		if len(ctx.targets) > 0 {
			analyzeNativeClassMethods(f, c, ctx, record)
		}
	}
	for key, names := range used {
		i, ok := index[key]
		if !ok || len(names) == 0 {
			continue
		}
		list := make([]string, 0, len(names))
		for name := range names {
			list = append(list, name)
		}
		sort.Strings(list)
		out[i].Used = list
	}
	sort.Slice(out, func(i, j int) bool {
		if out[i].Local != out[j].Local {
			return out[i].Local < out[j].Local
		}
		if out[i].Request != out[j].Request {
			return out[i].Request < out[j].Request
		}
		return out[i].Import < out[j].Import
	})
	return out
}

// nativeRootSet is a bitset of nativeImport target indices.
type nativeRootSet [4]uint64

func (r *nativeRootSet) add(id int) {
	if id >= 0 && id < len(r)*64 {
		r[id/64] |= 1 << (uint(id) % 64)
	}
}

func (r nativeRootSet) empty() bool {
	for _, w := range r {
		if w != 0 {
			return false
		}
	}
	return true
}

func (r *nativeRootSet) union(other nativeRootSet) {
	for i := range r {
		r[i] |= other[i]
	}
}

func (r nativeRootSet) each(fn func(id int)) {
	for wi, w := range r {
		for w != 0 {
			bit := bits.TrailingZeros64(w)
			fn(wi*64 + bit)
			w &= w - 1
		}
	}
}

type nativeVal struct {
	roots nativeRootSet
	str   string
	strOK bool
}

func (v nativeVal) empty() bool { return v.roots.empty() && !v.strOK }

func joinNativeVal(a, b nativeVal) nativeVal {
	var out nativeVal
	out.roots = a.roots
	out.roots.union(b.roots)
	if a.strOK && b.strOK && a.str == b.str {
		out.str, out.strOK = a.str, true
	}
	return out
}

type nativeState struct {
	acc  nativeVal
	regs map[uint32]nativeVal
}

func (s *nativeState) clone() *nativeState {
	out := &nativeState{acc: s.acc}
	if len(s.regs) > 0 {
		out.regs = make(map[uint32]nativeVal, len(s.regs))
		for k, v := range s.regs {
			if !v.empty() {
				out.regs[k] = v
			}
		}
	}
	return out
}

func (s *nativeState) reg(r uint32) nativeVal {
	if s.regs == nil {
		return nativeVal{}
	}
	return s.regs[r]
}

func (s *nativeState) setReg(r uint32, v nativeVal) {
	if v.empty() {
		if s.regs != nil {
			delete(s.regs, r)
		}
		return
	}
	if s.regs == nil {
		s.regs = map[uint32]nativeVal{}
	}
	s.regs[r] = v
}

func nativeStatesEqual(a, b *nativeState) bool {
	if a == nil || b == nil {
		return a == b
	}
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

// mergeNativeState joins src into dst (may-analysis: roots union; a constant
// string is kept only when both sides agree). It reports whether dst changed.
func mergeNativeState(dst, src *nativeState) bool {
	if src == nil {
		return false
	}
	changed := false
	if merged := joinNativeVal(dst.acc, src.acc); merged != dst.acc {
		dst.acc = merged
		changed = true
	}
	for r, v := range src.regs {
		if v.empty() {
			continue
		}
		old, ok := dst.regs[r]
		if !ok {
			if dst.regs == nil {
				dst.regs = map[uint32]nativeVal{}
			}
			dst.regs[r] = v
			changed = true
			continue
		}
		if merged := joinNativeVal(old, v); merged != old {
			dst.regs[r] = merged
			changed = true
		}
	}
	return changed
}

type nativeUsageRecorder func(t nativeTarget, name string)

func recordNative(rec nativeUsageRecorder, ctx *nativeModuleContext, t nativeTarget, name string) {
	if rec != nil && name != "" && ctx != nil {
		rec(t, name)
	}
}

func markNativeTargets(roots nativeRootSet, ctx *nativeModuleContext, rec nativeUsageRecorder, namedOnly bool) {
	if rec == nil || ctx == nil {
		return
	}
	roots.each(func(id int) {
		if id < 0 || id >= len(ctx.targets) {
			return
		}
		t := ctx.targets[id]
		switch t.kind {
		case nativeImportNamed:
			recordNative(rec, ctx, t, t.exportName)
		case nativeImportDefault:
			if !namedOnly {
				recordNative(rec, ctx, t, "default")
			}
		}
	})
}

func markNativeProperty(v nativeVal, name string, ctx *nativeModuleContext, rec nativeUsageRecorder) {
	if rec == nil || ctx == nil {
		return
	}
	if name == "" {
		markNativeTargets(v.roots, ctx, rec, false)
		return
	}
	v.roots.each(func(id int) {
		if id < 0 || id >= len(ctx.targets) {
			return
		}
		t := ctx.targets[id]
		switch t.kind {
		case nativeImportNamed:
			recordNative(rec, ctx, t, t.exportName)
		case nativeImportDefault, nativeImportNamespace:
			recordNative(rec, ctx, t, name)
		}
	})
}

func (s *nativeState) rootsForTargets(ids []int) nativeVal {
	var v nativeVal
	for _, id := range ids {
		v.roots.add(id)
	}
	return v
}

type nativeFlowBlock struct {
	start int
	insts []isa.Inst
	succ  []int
}

func buildNativeFlowBlocks(insts []isa.Inst, tries []abc.TryBlock) []nativeFlowBlock {
	if len(insts) == 0 {
		return nil
	}
	indexByOffset := make(map[int]int, len(insts))
	for i := range insts {
		indexByOffset[insts[i].Offset] = i
	}
	leaders := map[int]bool{0: true}
	addLeader := func(off int) {
		if i, ok := indexByOffset[off]; ok {
			leaders[i] = true
		}
	}
	for i := range insts {
		in := &insts[i]
		if in.Insn == nil {
			continue
		}
		if in.Insn.Jump {
			addLeader(in.Target)
			if i+1 < len(insts) {
				leaders[i+1] = true
			}
		}
		if isTerminator(*in) && i+1 < len(insts) {
			leaders[i+1] = true
		}
	}
	for _, tb := range tries {
		for _, cb := range tb.Catches {
			addLeader(int(cb.HandlerPC))
		}
	}
	order := make([]int, 0, len(leaders))
	for i := range leaders {
		order = append(order, i)
	}
	sort.Ints(order)
	blocks := make([]nativeFlowBlock, 0, len(order))
	blockByStart := make(map[int]int, len(order))
	for bi, start := range order {
		end := len(insts)
		if bi+1 < len(order) {
			end = order[bi+1]
		}
		if start >= end {
			continue
		}
		b := nativeFlowBlock{start: start, insts: insts[start:end]}
		blockByStart[start] = len(blocks)
		blocks = append(blocks, b)
	}
	for bi := range blocks {
		b := &blocks[bi]
		last := &b.insts[len(b.insts)-1]
		nextBlock := -1
		if bi+1 < len(blocks) {
			nextBlock = bi + 1
		}
		if last.Insn != nil && last.Insn.Jump {
			if ti, ok := indexByOffset[last.Target]; ok {
				if tb, ok := blockByStart[ti]; ok {
					b.succ = append(b.succ, tb)
				}
			}
			if last.Insn.Cond && nextBlock >= 0 {
				b.succ = append(b.succ, nextBlock)
			}
			continue
		}
		if isTerminator(*last) {
			continue
		}
		if nextBlock >= 0 {
			b.succ = append(b.succ, nextBlock)
		}
	}
	return blocks
}

func lexGuardNamesByOffset(f *abc.File, m *abc.Method, insts []isa.Inst) map[int]string {
	var out map[int]string
	for i := range insts {
		in := &insts[i]
		if in.Insn == nil || baseMnemonic(in.Insn.Mnemonic) != "ldlexvar" {
			continue
		}
		for j := i + 1; j < len(insts) && j <= i+12; j++ {
			jin := &insts[j]
			if jin.Insn == nil {
				break
			}
			mn := baseMnemonic(jin.Insn.Mnemonic)
			if mn == "throw.undefinedifholewithname" || mn == "throw.undefinedifhole" {
				if name := stringOperand(f, m, jin); name != "" {
					if out == nil {
						out = map[int]string{}
					}
					out[in.Offset] = name
				}
				break
			}
			if mn == "ldexternalmodulevar" || mn == "ldlocalmodulevar" || mn == "ldlexvar" ||
				mn == "stlexvar" || mn == "jmp" || isTerminator(*jin) || jin.Insn.Jump ||
				strings.HasPrefix(jin.Insn.Mnemonic, "call") {
				break
			}
		}
	}
	return out
}

func methodHasNativeCandidate(f *abc.File, m *abc.Method, ctx *nativeModuleContext) ([]isa.Inst, map[int]string, bool) {
	insts := decodedInsts(m)
	if len(insts) == 0 {
		return nil, nil, false
	}
	hasLex := false
	guardMatch := false
	for i := range insts {
		in := &insts[i]
		if in.Insn == nil {
			continue
		}
		if slot, ok := nativeModuleLoadSlot(in); ok {
			if _, ok := ctx.bySlot[slot]; ok {
				return insts, lexGuardNamesByOffset(f, m, insts), true
			}
		}
		if nativeNamespaceLoad(in) {
			if len(ctx.namespaceTargets(f, m, in)) > 0 {
				return insts, lexGuardNamesByOffset(f, m, insts), true
			}
		}
		mn := baseMnemonic(in.Insn.Mnemonic)
		if mn == "ldlexvar" {
			hasLex = true
		}
		if mn == "throw.undefinedifholewithname" {
			if name := stringOperand(f, m, in); name != "" && len(ctx.byLocal[name]) > 0 {
				guardMatch = true
			}
		}
	}
	if hasLex && guardMatch {
		return insts, lexGuardNamesByOffset(f, m, insts), true
	}
	return nil, nil, false
}

func analyzeNativeClassMethods(f *abc.File, c *abc.Class, ctx *nativeModuleContext, rec nativeUsageRecorder) {
	if f == nil || c == nil || ctx == nil {
		return
	}
	for _, m := range c.Methods {
		if m == nil || m.Code == nil {
			continue
		}
		insts, guards, ok := methodHasNativeCandidate(f, m, ctx)
		if !ok {
			continue
		}
		analyzeNativeMethod(f, m, ctx, insts, guards, rec)
	}
}

func analyzeNativeMethod(f *abc.File, m *abc.Method, ctx *nativeModuleContext, insts []isa.Inst, guards map[int]string, rec nativeUsageRecorder) {
	blocks := buildNativeFlowBlocks(insts, m.Code.TryBlocks)
	if len(blocks) == 0 {
		return
	}
	inStates := make([]*nativeState, len(blocks))
	outStates := make([]*nativeState, len(blocks))
	queued := make([]bool, len(blocks))
	var queue []int
	enqueue := func(bi int) {
		if bi >= 0 && bi < len(blocks) && !queued[bi] {
			queued[bi] = true
			queue = append(queue, bi)
		}
	}
	seed := func(bi int) {
		if inStates[bi] == nil {
			inStates[bi] = &nativeState{}
		}
		enqueue(bi)
	}
	seed(0)
	// Exception handlers are reachable without a normal predecessor. Seed
	// them with no carried state so direct loads and guards inside them are
	// still analyzed without leaking try-block state.
	for _, tb := range m.Code.TryBlocks {
		for _, cb := range tb.Catches {
			if idx, ok := blockStartIndex(blocks, int(cb.HandlerPC)); ok && inStates[idx] == nil {
				// only seed handler blocks, not arbitrary blocks sharing it
				seed(idx)
			}
		}
	}
	steps := 0
	maxSteps := len(blocks)*64 + 1024
	for len(queue) > 0 && steps < maxSteps {
		steps++
		bi := queue[0]
		queue = queue[1:]
		queued[bi] = false
		st := inStates[bi]
		if st == nil {
			continue
		}
		out := st.clone()
		for i := range blocks[bi].insts {
			execNativeInst(f, m, ctx, &blocks[bi].insts[i], out, guards, nil)
		}
		old := outStates[bi]
		outStates[bi] = out
		if old != nil && nativeStatesEqual(old, out) {
			continue
		}
		for _, succ := range blocks[bi].succ {
			if inStates[succ] == nil {
				inStates[succ] = out.clone()
				enqueue(succ)
				continue
			}
			if mergeNativeState(inStates[succ], out) {
				enqueue(succ)
			}
		}
	}
	if rec == nil {
		return
	}
	for bi := range blocks {
		if inStates[bi] == nil {
			continue
		}
		st := inStates[bi].clone()
		for i := range blocks[bi].insts {
			execNativeInst(f, m, ctx, &blocks[bi].insts[i], st, guards, rec)
		}
	}
}

func blockStartIndex(blocks []nativeFlowBlock, instIndex int) (int, bool) {
	for i := range blocks {
		if blocks[i].start == instIndex {
			return i, true
		}
	}
	return 0, false
}

func execNativeInst(f *abc.File, m *abc.Method, ctx *nativeModuleContext, in *isa.Inst, st *nativeState, guards map[int]string, rec nativeUsageRecorder) {
	if in == nil || in.Insn == nil || in.Unknown {
		st.acc = nativeVal{}
		st.regs = nil
		return
	}
	mn := in.Insn.Mnemonic
	base := baseMnemonic(mn)
	regs := regsOf(in)
	if slot, ok := nativeModuleLoadSlot(in); ok {
		if id, found := ctx.bySlot[slot]; found {
			t := ctx.targets[id]
			st.acc = st.rootsForTargets([]int{id})
			if t.kind == nativeImportNamed {
				recordNative(rec, ctx, t, t.exportName)
			}
		} else {
			st.acc = nativeVal{}
		}
		return
	}
	if nativeNamespaceLoad(in) {
		ids := ctx.namespaceTargets(f, m, in)
		if len(ids) > 0 {
			st.acc = st.rootsForTargets(ids)
			markNativeTargets(st.acc.roots, ctx, rec, true)
		} else {
			st.acc = nativeVal{}
		}
		return
	}

	switch base {
	case "throw.undefinedifholewithname", "throw.undefinedifhole":
		return
	case "ldlexvar":
		if name := guards[in.Offset]; name != "" {
			if ids := ctx.byLocal[name]; len(ids) > 0 {
				st.acc = st.rootsForTargets(ids)
				for _, id := range ids {
					t := ctx.targets[id]
					if t.kind == nativeImportNamed {
						recordNative(rec, ctx, t, t.exportName)
					}
				}
				return
			}
		}
		st.acc = nativeVal{}
		return
	case "stlexvar":
		val := st.acc
		if strings.HasPrefix(mn, "deprecated.") && len(regs) > 0 {
			val = st.reg(regs[0])
		}
		markNativeTargets(val.roots, ctx, rec, false)
		return
	case "lda":
		if len(regs) > 0 {
			st.acc = st.reg(regs[0])
		} else {
			st.acc = nativeVal{}
		}
		return
	case "sta":
		if len(regs) > 0 {
			st.setReg(regs[0], st.acc)
		}
		return
	case "mov":
		if len(regs) >= 2 {
			st.setReg(regs[0], st.reg(regs[1]))
		}
		return
	case "lda.str":
		if s := stringOperand(f, m, in); s != "" || hasStringOperand(in) {
			st.acc = nativeVal{str: s, strOK: true}
		} else {
			st.acc = nativeVal{}
		}
		return
	case "ldobjbyname":
		obj := st.acc
		if len(regs) > 0 {
			obj = st.reg(regs[0])
		}
		name := stringOperand(f, m, in)
		markNativeProperty(obj, name, ctx, rec)
		st.acc = nativeVal{}
		return
	case "ldobjbyvalue":
		var obj, key nativeVal
		switch {
		case len(regs) >= 2:
			obj, key = st.reg(regs[0]), st.reg(regs[1])
		case len(regs) == 1:
			obj, key = st.reg(regs[0]), st.acc
		default:
			obj, key = st.acc, nativeVal{}
		}
		if key.strOK {
			markNativeProperty(obj, key.str, ctx, rec)
		} else {
			markNativeTargets(obj.roots, ctx, rec, false)
		}
		st.acc = nativeVal{}
		return
	case "ldobjbyindex":
		obj := st.acc
		if len(regs) > 0 {
			obj = st.reg(regs[0])
		}
		markNativeTargets(obj.roots, ctx, rec, false)
		st.acc = nativeVal{}
		return
	case "callthis0withname", "callthis1withname", "callthis2withname", "callthis3withname", "callthisrangewithname":
		name := stringOperand(f, m, in)
		recv := st.acc
		argRegs := regs
		if base == "callthisrangewithname" {
			if len(regs) > 0 {
				start := regs[len(regs)-1]
				count := int(lastImm(in))
				recv = st.reg(start)
				argRegs = regRange(start+1, count)
			}
		} else if len(regs) > 0 {
			recv = st.reg(regs[0])
			argRegs = regs[1:]
		}
		markNativeProperty(recv, name, ctx, rec)
		for _, r := range argRegs {
			markNativeTargets(st.reg(r).roots, ctx, rec, false)
		}
		st.acc = nativeVal{}
		return
	case "callarg0", "callarg1", "callarg2", "callarg3", "callargs0", "callargs1", "callargs2", "callargs3":
		markNativeTargets(st.acc.roots, ctx, rec, false)
		for _, r := range regs {
			markNativeTargets(st.reg(r).roots, ctx, rec, false)
		}
		st.acc = nativeVal{}
		return
	case "callthis0", "callthis1", "callthis2", "callthis3":
		markNativeTargets(st.acc.roots, ctx, rec, false)
		for i, r := range regs {
			if i == 0 {
				continue // receiver: its property access was already recorded
			}
			markNativeTargets(st.reg(r).roots, ctx, rec, false)
		}
		st.acc = nativeVal{}
		return
	case "callrange", "callargsrange":
		markNativeTargets(st.acc.roots, ctx, rec, false)
		if len(regs) > 0 {
			start := regs[len(regs)-1]
			count := int(lastImm(in))
			for _, r := range regRange(start, count) {
				markNativeTargets(st.reg(r).roots, ctx, rec, false)
			}
		}
		st.acc = nativeVal{}
		return
	case "callthisrange":
		markNativeTargets(st.acc.roots, ctx, rec, false)
		if len(regs) > 0 {
			start := regs[len(regs)-1]
			count := int(lastImm(in))
			for _, r := range regRange(start+1, count) {
				markNativeTargets(st.reg(r).roots, ctx, rec, false)
			}
		}
		st.acc = nativeVal{}
		return
	case "newobjrange":
		if len(regs) > 0 {
			start := regs[len(regs)-1]
			count := max(int(lastImm(in)), 1)
			for _, r := range regRange(start, count) {
				markNativeTargets(st.reg(r).roots, ctx, rec, false)
			}
		}
		st.acc = nativeVal{}
		return
	case "newobjapply":
		markNativeTargets(st.acc.roots, ctx, rec, false)
		for _, r := range regs {
			markNativeTargets(st.reg(r).roots, ctx, rec, false)
		}
		st.acc = nativeVal{}
		return
	}

	// Generic instruction: consume all read values, then kill writes.
	readRegs, writeRegs := nativeInstReadsWrites(in)
	if in.Insn.Acc == isa.AccIn || in.Insn.Acc == isa.AccInOut {
		markNativeTargets(st.acc.roots, ctx, rec, false)
	}
	for _, r := range readRegs {
		markNativeTargets(st.reg(r).roots, ctx, rec, false)
	}
	if in.Insn.Acc == isa.AccOut || in.Insn.Acc == isa.AccInOut {
		st.acc = nativeVal{}
	}
	for _, r := range writeRegs {
		st.setReg(r, nativeVal{})
	}
}

func hasStringOperand(in *isa.Inst) bool {
	for i := range in.Values {
		if in.Values[i].Kind == isa.ID && in.Values[i].IDKind == isa.IDKindString {
			return true
		}
	}
	return false
}

func regRange(start uint32, count int) []uint32 {
	if count <= 0 {
		return nil
	}
	out := make([]uint32, 0, count)
	for i := range count {
		out = append(out, start+uint32(i))
	}
	return out
}

func nativeInstReadsWrites(in *isa.Inst) (reads, writes []uint32) {
	if in == nil || in.Insn == nil {
		return nil, nil
	}
	for i, v := range in.Values {
		if v.Kind != isa.Reg {
			continue
		}
		dir := isa.DirNone
		if i < len(in.Insn.Operands) {
			dir = in.Insn.Operands[i].Dir
		}
		if dir == isa.DirNone {
			reads = append(reads, v.Reg)
			writes = append(writes, v.Reg)
			continue
		}
		if dir.Reads() {
			reads = append(reads, v.Reg)
		}
		if dir.Writes() {
			writes = append(writes, v.Reg)
		}
	}
	return reads, writes
}
