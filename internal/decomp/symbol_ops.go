package decomp

import (
	"fmt"
	"strings"
	"sync"

	"github.com/elnx/abdec/internal/abc"
	"github.com/elnx/abdec/internal/isa"
)

// lexSlotKey identifies one captured slot of one lexical environment. level is
// the environment level and slot the index inside that environment.
type lexSlotKey struct {
	level int
	slot  int
}

// lexCaptureChain holds the names of the lexical environments a method closes
// over. levels[0] is the environment a read addresses at level 0 when the
// method starts; levels[1] is the next enclosing environment, and so on.
type lexCaptureChain struct {
	levels []map[int]string
}

// classLexInfo is the lexical information recovered for one class.
type classLexInfo struct {
	// slots holds the slot names declared by scope-names arrays. An array names
	// the environment its newlexenvwithname creates, which reads address at
	// level 0.
	slots map[lexSlotKey]string
	// captures maps a method ID to the environments that method closes over.
	captures map[uint32]*lexCaptureChain
}

// classLexEntry makes the class scan single-flight: the eager LoadOrStore
// argument would otherwise rebuild the whole class for every concurrently
// decompiled method of that class.
type classLexEntry struct {
	once sync.Once
	info *classLexInfo
}

var classLexInfoCache sync.Map // map[*abc.Class]*classLexEntry

const (
	// maxLexCaptureDepth bounds the captured environment chain a class scan
	// tracks. Slots beyond it stay unresolved instead of growing the scan.
	maxLexCaptureDepth = 16
	// maxLexCapturePasses bounds how often a class is rescanned. Simulations run
	// in definition order, so this only matters for cyclic definitions.
	maxLexCapturePasses = 4
)

// execSymbolOp resolves module and lexical-environment symbols. The default
// declines so the normal opcode handling runs.
func (d *dctx) execSymbolOp(in *isa.Inst) bool {
	m := baseMnemonic(in.Insn.Mnemonic)
	switch m {
	case "newlexenvwithname":
		d.newLexEnvWithName(in)
		return true
	case "ldlexvar":
		d.loadLexVar(in)
		return true
	case "stlexvar":
		d.storeLexVar(in)
		return true
	case "callruntime.ldlazymodulevar", "callruntime.wideldlazymodulevar",
		"callruntime.ldlazysendablemodulevar", "callruntime.wideldlazysendablemodulevar":
		d.setAcc(varExpr(d.moduleImportName(firstImm(in), true)))
		return true
	case "callruntime.ldsendableexternalmodulevar", "callruntime.wideldsendableexternalmodulevar":
		d.setAcc(varExpr(d.moduleImportName(firstImm(in), false)))
		return true
	case "callruntime.ldsendablelocalmodulevar", "callruntime.wideldsendablelocalmodulevar":
		idx := firstImm(in)
		if name := d.localModuleName(idx); name != "" {
			d.setAcc(varExpr(name))
		} else {
			d.need["$module"] = true
			d.setAcc(&Index{Obj: varExpr("$module"), Idx: intExpr(int64(idx))})
		}
		return true
	}
	return false
}

// moduleImportName maps an import-table slot to the local name bound by the
// module record. Lazy imports share the regular import table, so both lazy and
// external module variables use the same slot numbering. Unresolved slots fall
// back to a stable placeholder instead of a fabricated runtime call.
func (d *dctx) moduleImportName(idx uint64, lazy bool) string {
	if idx <= 255 {
		if name := d.moduleName[uint8(idx)]; name != "" {
			return name
		}
	}
	if md := d.moduleData(); md != nil && idx < uint64(len(md.Imports)) {
		if name := md.Imports[idx].LocalName; name != "" {
			return name
		}
	}
	prefix := "$import"
	if lazy {
		prefix = "$lazyImport"
	}
	name := fmt.Sprintf("%s%d", prefix, idx)
	d.need[name] = true
	return name
}

// localModuleName maps a local export slot to the exported binding name.
func (d *dctx) localModuleName(idx uint64) string {
	if idx <= 255 {
		if name := d.localNames[uint8(idx)]; name != "" {
			return name
		}
		if name := d.moduleName[uint8(idx)]; name != "" {
			return name
		}
	}
	md := d.moduleData()
	if md == nil || idx >= uint64(len(md.Exports)) {
		return ""
	}
	ex := md.Exports[idx]
	if ex.LocalName != "" {
		return ex.LocalName
	}
	return ex.ExportName
}

// newLexEnvWithName creates a lexical environment whose captured slots are
// named by the scope-names literal array. The array layout is
// [count, name, slot, name, slot, ...]. Slots without a usable name stay
// unresolved and are declared on first read through loadLexVar.
func (d *dctx) newLexEnvWithName(in *isa.Inst) {
	size := int(firstImm(in))
	names := d.lexEnvNames(in)
	for slot := range names {
		if slot >= size {
			size = slot + 1
		}
	}
	slots := make([]Expr, size)
	for slot, name := range names {
		slots[slot] = varExpr(name)
	}
	d.env.lex = append(d.env.lex, slots)
	d.setAcc(undefinedExpr())
}

// lexEnvNames decodes the scope-names literal array of newlexenvwithname.
// Entries whose name is not a usable identifier are skipped so the slot falls
// back to its $lexN_M spelling.
func (d *dctx) lexEnvNames(in *isa.Inst) map[int]string {
	if d.f == nil || d.m == nil {
		return nil
	}
	return lexEnvNamesFor(d.f, d.m, in)
}

// lexEnvNamesFor decodes one newlexenvwithname scope-names array.
func lexEnvNamesFor(f *abc.File, m *abc.Method, in *isa.Inst) map[int]string {
	var off uint32
	found := false
	for _, v := range in.Values {
		if v.Kind != isa.ID || v.IDKind != "literalarray" {
			continue
		}
		if o, ok := f.ResolveOffsetByIndex(m.ID, uint32(v.U)); ok {
			off = o
			found = true
			break
		}
	}
	if !found {
		return nil
	}
	vals, err := f.ParseLiteralArray(off)
	if err != nil || len(vals) == 0 || vals[0].Tag != abc.LitInt {
		return nil
	}
	count := int(vals[0].U)
	if count <= 0 || count > maxLiteralItems {
		return nil
	}
	out := make(map[int]string, count)
	rest := vals[1:]
	for i := 0; i+1 < len(rest) && len(out) < count; i += 2 {
		name, slot := "", -1
		switch {
		case rest[i].Tag == abc.LitString && rest[i+1].Tag == abc.LitInt:
			name, slot = rest[i].S, int(int32(rest[i+1].U))
		case rest[i].Tag == abc.LitInt && rest[i+1].Tag == abc.LitString:
			slot, name = int(int32(rest[i].U)), rest[i+1].S
		}
		if slot < 0 || !validIdent(name) || isReservedWord(name) {
			continue
		}
		out[slot] = name
	}
	if len(out) == 0 {
		return nil
	}
	return out
}

// classLexInfo returns the class-wide lexical information of the method being
// decompiled, building it on first use. It is keyed by class record so the
// parallel decompilations of one class share a single scan.
func (d *dctx) classLexInfo() *classLexInfo {
	if d.f == nil || d.m == nil {
		return nil
	}
	c := d.f.ClassAt(d.m.ClassID)
	if c == nil {
		return nil
	}
	v, _ := classLexInfoCache.LoadOrStore(c, &classLexEntry{})
	e := v.(*classLexEntry)
	e.once.Do(func() {
		e.info = buildClassLexInfo(d.f, c)
	})
	return e.info
}

// classLexSlotName returns the unambiguous name a scope-names array declares
// for a slot at an environment level anywhere in the class.
func (d *dctx) classLexSlotName(level, slot int) string {
	info := d.classLexInfo()
	if info == nil {
		return ""
	}
	name := info.slots[lexSlotKey{level: level, slot: slot}]
	if d.lexNameCollides(name) {
		return ""
	}
	return name
}

// captureLexSlotName returns the name bound to a slot of an environment the
// method closes over. idx is the environment index in the decompiler chain:
// indexes at or below zero address the captured chain, positive indexes are
// environments the method created itself and therefore not part of the chain.
func (d *dctx) captureLexSlotName(idx, slot int) string {
	if idx > 0 {
		return ""
	}
	info := d.classLexInfo()
	if info == nil {
		return ""
	}
	chain := info.captures[d.m.ID]
	if chain == nil {
		return ""
	}
	level := -idx
	if level >= len(chain.levels) {
		return ""
	}
	name := chain.levels[level][slot]
	if d.lexNameCollides(name) {
		return ""
	}
	return name
}

// lexNameCollides reports whether a recovered lexical name cannot be emitted in
// the method being decompiled because the method itself already binds that name
// to a register, argument or local. A captured name copied from the defining
// method is only the same variable when the name is free here; otherwise
// emitting it would bind to the wrong value (and an argument name would later
// be rewritten to this).
func (d *dctx) lexNameCollides(name string) bool {
	if name == "" {
		return false
	}
	if d.m == nil || d.m.Code == nil {
		return true
	}
	regs := d.m.Code.NumVRegs + d.m.Code.NumArgs
	for r := range regs {
		if regName(d.m, uint32(r)) == name {
			return true
		}
	}
	for _, e := range d.env.reg {
		if isVar(e, name) {
			return true
		}
	}
	if d.decls[name] {
		return true
	}
	for _, p := range d.m.ParamNames() {
		if strings.TrimSpace(p) != "" && sanitizeMember(p) == name {
			return true
		}
	}
	return false
}

// buildClassLexInfo recovers the class-wide lexical names without trusting
// cross-method slot numbers. Scope-names arrays name the environments they
// create directly. Everything else is recovered by simulating every defining
// method: newlexenv/newlexenvwithname push frames, lda/sta/mov and stlexvar
// carry value names between registers and frames, hole guards name the guarded
// value, and each definefunc/definemethod records the environment its target
// method closes over. A slot whose value has no name stays unnamed.
func buildClassLexInfo(f *abc.File, c *abc.Class) *classLexInfo {
	type decoded struct {
		m       *abc.Method
		insts   []isa.Inst
		targets []uint32
	}
	info := &classLexInfo{
		slots:    map[lexSlotKey]string{},
		captures: map[uint32]*lexCaptureChain{},
	}
	methods := make([]decoded, 0, len(c.Methods))
	members := make(map[uint32]bool, len(c.Methods))
	for _, m := range c.Methods {
		members[m.ID] = true
	}
	byID := make(map[uint32]*decoded, len(c.Methods))
	for _, m := range c.Methods {
		if m.Code == nil {
			continue
		}
		dm := decoded{m: m, insts: isa.Decode(m.Code.Bytes)}
		for i := range dm.insts {
			if target := definedMethod(f, m, &dm.insts[i]); target != nil && members[target.ID] {
				dm.targets = append(dm.targets, target.ID)
			}
		}
		methods = append(methods, dm)
		byID[m.ID] = &methods[len(methods)-1]
	}
	slotConflicts := map[lexSlotKey]bool{}
	for _, dm := range methods {
		for i := range dm.insts {
			in := &dm.insts[i]
			if in.Insn == nil || baseMnemonic(in.Insn.Mnemonic) != "newlexenvwithname" {
				continue
			}
			for slot, name := range lexEnvNamesFor(f, dm.m, in) {
				recordLexSlotName(info.slots, slotConflicts, lexSlotKey{slot: slot}, name)
			}
		}
	}
	for k := range slotConflicts {
		delete(info.slots, k)
	}
	// Simulate defining methods before the methods they define. Only methods
	// without an in-class definer start a traversal; every other method is
	// reached from its definer, so a capture chain is complete in one pass
	// unless the definition graph has multiple definers or a cycle.
	order := make([]*decoded, 0, len(methods))
	state := make(map[uint32]int, len(methods))
	definers := make(map[uint32]int, len(methods))
	multiDefiner := false
	for _, dm := range methods {
		for _, id := range dm.targets {
			definers[id]++
			if definers[id] > 1 {
				multiDefiner = true
			}
		}
	}
	cyclic := false
	var visit func(*decoded)
	visit = func(dm *decoded) {
		if state[dm.m.ID] == 2 {
			return
		}
		if state[dm.m.ID] == 1 {
			cyclic = true
			return
		}
		state[dm.m.ID] = 1
		order = append(order, dm)
		for _, id := range dm.targets {
			if t := byID[id]; t != nil {
				visit(t)
			}
		}
		state[dm.m.ID] = 2
	}
	for i := range methods {
		if definers[methods[i].m.ID] == 0 {
			visit(&methods[i])
		}
	}
	for i := range methods {
		visit(&methods[i])
	}
	passes := 1
	if cyclic || multiDefiner {
		passes = maxLexCapturePasses
	}
	captureConflicts := map[uint32]map[lexSlotKey]bool{}
	for pass := 0; pass < passes; pass++ {
		changed := false
		for _, dm := range order {
			if scanMethodCaptures(f, dm.m, dm.insts, members, info, captureConflicts) {
				changed = true
			}
		}
		if !changed {
			break
		}
	}
	for id, bad := range captureConflicts {
		chain := info.captures[id]
		if chain == nil {
			continue
		}
		for k := range bad {
			if k.level < len(chain.levels) {
				delete(chain.levels[k.level], k.slot)
			}
		}
	}
	return info
}

// recordLexSlotName adds one scope-names observation. Arrays that bind the same
// level and slot to different names leave the slot unresolved.
func recordLexSlotName(names map[lexSlotKey]string, conflict map[lexSlotKey]bool, k lexSlotKey, name string) {
	if prev, ok := names[k]; ok && prev != name {
		conflict[k] = true
		return
	}
	names[k] = name
}

// scanMethodCaptures simulates one method and records the environments of the
// methods it defines. Only value names the bytecode carries are tracked;
// everything else stays unknown so a slot is never named by guessing.
func scanMethodCaptures(f *abc.File, m *abc.Method, insts []isa.Inst, members map[uint32]bool, info *classLexInfo, conflicts map[uint32]map[lexSlotKey]bool) bool {
	stack := captureStack(info.captures[m.ID])
	regNames := map[uint32]string{}
	acc := ""
	var aliases []uint32
	changed := false
	for i := range insts {
		in := &insts[i]
		if in.Insn == nil {
			continue
		}
		switch baseMnemonic(in.Insn.Mnemonic) {
		case "newlexenv":
			stack = append(stack, &lexFrame{})
		case "newlexenvwithname":
			stack = append(stack, lexFrameOf(lexEnvNamesFor(f, m, in)))
		case "poplexenv":
			if len(stack) > 1 {
				stack = stack[:len(stack)-1]
			}
		case "lda":
			acc, aliases = "", nil
			if rs := regsOf(in); len(rs) > 0 {
				acc = regValue(m, regNames, rs[0])
			}
		case "sta":
			// The stored register still aliases the accumulator, so a hole
			// guard that names the accumulator names the register too.
			if rs := regsOf(in); len(rs) > 0 {
				regNames[rs[0]] = acc
				aliases = append(aliases, rs[0])
			}
		case "mov":
			if rs := regsOf(in); len(rs) >= 2 {
				regNames[rs[0]] = regValue(m, regNames, rs[1])
			}
		case "ldlexvar":
			acc, aliases = "", nil
			if imm := immsOf(in); len(imm) >= 2 {
				acc = lexFrameName(stack, int(imm[0].U), int(imm[1].U))
			}
		case "stlexvar":
			imm := immsOf(in)
			if len(imm) < 2 {
				break
			}
			value := acc
			if rs := regsOf(in); len(rs) > 0 {
				value = regValue(m, regNames, rs[0])
			}
			if idx := len(stack) - 1 - int(imm[0].U); idx >= 0 && idx < len(stack) {
				stack[idx].store(int(imm[1].U), value)
			}
		case "throw.undefinedifholewithname":
			name := stringOperand(f, m, in)
			if name == "" || !validIdent(name) || isReservedWord(name) {
				break
			}
			acc = name
			for _, r := range aliases {
				regNames[r] = name
			}
		case "definefunc", "definemethod":
			if target := definedMethod(f, m, in); target != nil && members[target.ID] {
				if recordCaptureChain(info, conflicts, target.ID, captureChain(stack)) {
					changed = true
				}
			}
			acc, aliases = "", nil
		default:
			if in.Insn.Acc == isa.AccOut || in.Insn.Acc == isa.AccInOut {
				acc, aliases = "", nil
			}
		}
	}
	return changed
}

// regValue resolves a register operand to the value name it carries. A
// register always has an identity of its own (a parameter or a local), which is
// used when the traced value has no better name.
func regValue(m *abc.Method, regNames map[uint32]string, r uint32) string {
	if name := regNames[r]; name != "" {
		return name
	}
	return regName(m, r)
}

// lexFrame is one simulated lexical environment. Names declared by a
// scope-names array or inherited from the environment a method closes over are
// binding names, so a store never renames them. A name carried by a store is
// used until a different name is stored into the same slot, which makes the
// slot ambiguous and leaves it unnamed.
type lexFrame struct {
	names    map[int]string
	declared map[int]bool
	bad      map[int]bool
}

func lexFrameOf(names map[int]string) *lexFrame {
	fr := &lexFrame{}
	if len(names) == 0 {
		return fr
	}
	fr.names = make(map[int]string, len(names))
	fr.declared = make(map[int]bool, len(names))
	for slot, name := range names {
		fr.names[slot] = name
		fr.declared[slot] = true
	}
	return fr
}

func (fr *lexFrame) slot(idx int) string {
	if fr.bad[idx] {
		return ""
	}
	return fr.names[idx]
}

func (fr *lexFrame) store(idx int, name string) {
	if fr.declared[idx] || name == "" || fr.bad[idx] {
		return
	}
	if prev, ok := fr.names[idx]; ok {
		if prev == name {
			return
		}
		if fr.bad == nil {
			fr.bad = map[int]bool{}
		}
		fr.bad[idx] = true
		delete(fr.names, idx)
		return
	}
	if fr.names == nil {
		fr.names = map[int]string{}
	}
	fr.names[idx] = name
}

func (fr *lexFrame) snapshot() map[int]string {
	if len(fr.names) == 0 {
		return nil
	}
	return cloneLexFrame(fr.names)
}

// lexFrameName reads a slot through the simulated environment stack. Levels are
// counted from the innermost frame, matching ldlexvar/stlexvar.
func lexFrameName(stack []*lexFrame, level, slot int) string {
	idx := len(stack) - 1 - level
	if idx < 0 || idx >= len(stack) {
		return ""
	}
	return stack[idx].slot(slot)
}

// captureStack rebuilds a method's environment stack from its captured chain.
// The stack is ordered outermost first, so level 0 is the last frame. A method
// with no known captures still starts with one unknown frame.
func captureStack(chain *lexCaptureChain) []*lexFrame {
	if chain == nil || len(chain.levels) == 0 {
		return []*lexFrame{{}}
	}
	depth := min(len(chain.levels), maxLexCaptureDepth)
	stack := make([]*lexFrame, depth)
	for level := range depth {
		stack[depth-1-level] = lexFrameOf(chain.levels[level])
	}
	return stack
}

// captureChain snapshots the environment stack at a function definition. Level
// 0 is the innermost frame, which is the environment the target method sees at
// level 0 when it starts. Chains are cut at maxLexCaptureDepth so repeated or
// cyclic definitions cannot grow them without bound.
func captureChain(stack []*lexFrame) *lexCaptureChain {
	depth := min(len(stack), maxLexCaptureDepth)
	chain := &lexCaptureChain{levels: make([]map[int]string, depth)}
	for level := range depth {
		chain.levels[level] = stack[len(stack)-1-level].snapshot()
	}
	return chain
}

func cloneLexFrame(frame map[int]string) map[int]string {
	out := make(map[int]string, len(frame))
	for slot, name := range frame {
		out[slot] = name
	}
	return out
}

// recordCaptureChain merges one observation of a method's captured
// environments. Observations that disagree about a slot leave it unresolved.
func recordCaptureChain(info *classLexInfo, conflicts map[uint32]map[lexSlotKey]bool, id uint32, chain *lexCaptureChain) bool {
	cur := info.captures[id]
	if cur == nil {
		info.captures[id] = chain
		return true
	}
	changed := false
	// Padding to the longer chain keeps level indexes valid, but it is not a
	// change worth another pass.
	if depth := min(len(chain.levels), maxLexCaptureDepth); depth > len(cur.levels) {
		for len(cur.levels) < depth {
			cur.levels = append(cur.levels, map[int]string{})
		}
	}
	bad := conflicts[id]
	for level, frame := range chain.levels {
		if level >= len(cur.levels) {
			break
		}
		for slot, name := range frame {
			k := lexSlotKey{level: level, slot: slot}
			if bad[k] {
				continue
			}
			if prev, ok := cur.levels[level][slot]; ok && prev != name {
				if bad == nil {
					bad = map[lexSlotKey]bool{}
					conflicts[id] = bad
				}
				bad[k] = true
				delete(cur.levels[level], slot)
				changed = true
				continue
			}
			if _, ok := cur.levels[level][slot]; !ok {
				if cur.levels[level] == nil {
					cur.levels[level] = map[int]string{}
				}
				cur.levels[level][slot] = name
				changed = true
			}
		}
	}
	return changed
}

// definedMethod resolves the method operand of definefunc/definemethod.
func definedMethod(f *abc.File, m *abc.Method, in *isa.Inst) *abc.Method {
	for _, v := range in.Values {
		if v.Kind != isa.ID || v.IDKind != "method" {
			continue
		}
		off, ok := f.ResolveOffsetByIndex(m.ID, uint32(v.U))
		if !ok {
			continue
		}
		return f.MethodAt(off)
	}
	return nil
}

// bindLexSlot records a resolved name in the lexical environment chain. An
// environment level that is not currently materialized is ignored; the name is
// still used for the read.
func (d *dctx) bindLexSlot(idx, slot int, name string) {
	if idx < 0 || idx >= len(d.env.lex) {
		return
	}
	for len(d.env.lex[idx]) <= slot {
		d.env.lex[idx] = append(d.env.lex[idx], nil)
	}
	d.env.lex[idx][slot] = varExpr(name)
}

// loadLexVar reads a slot from the lexical environment chain. Named slots
// resolve to their captured identifier; unresolved slots keep the stable
// $lexN_M name and are declared as locals.
func (d *dctx) loadLexVar(in *isa.Inst) {
	imm := immsOf(in)
	if len(imm) < 2 {
		return
	}
	// imm1 is the environment level (0 = innermost), imm2 the slot.
	level, slot := int(imm[0].U), int(imm[1].U)
	idx := len(d.env.lex) - 1 - level
	if idx >= 0 && idx < len(d.env.lex) && slot < len(d.env.lex[idx]) && d.env.lex[idx][slot] != nil {
		d.setAcc(d.env.lex[idx][slot])
		return
	}
	// A method's own lexical environment is created by its enclosing method.
	// The defining method's simulation records which name every captured slot
	// held when it created the closure, which is the only safe way to name it
	// in a standalone decompilation.
	if name := d.captureLexSlotName(idx, slot); name != "" {
		d.bindLexSlot(idx, slot, name)
		d.setAcc(varExpr(name))
		return
	}
	// The runtime hole guard that follows a captured read names the binding.
	if name := d.lexSlotGuardName(in); name != "" && validIdent(name) && !isReservedWord(name) {
		d.bindLexSlot(idx, slot, name)
		d.setAcc(varExpr(name))
		return
	}
	// Scope-names arrays of the class are the last resort. They are only
	// trusted when every array that names the slot agrees on the name.
	if name := d.classLexSlotName(level, slot); name != "" {
		d.bindLexSlot(idx, slot, name)
		d.setAcc(varExpr(name))
		return
	}
	name := fmt.Sprintf("$lex%d_%d", level, slot)
	d.need[name] = true
	if !d.decls[name] {
		// An unresolved capture is declared explicitly with an initial value
		// instead of a dangling uninitialized declaration.
		d.declare(name)
		d.emit(&Let{Name: name, Value: undefinedExpr(), Decl: true})
	}
	d.setAcc(varExpr(name))
}

// lexSlotGuardName returns the binding name from the
// throw.undefinedifholewithname instruction that follows a captured-variable
// read in the method being decompiled.
func (d *dctx) lexSlotGuardName(in *isa.Inst) string {
	if d.f == nil || d.m == nil || d.m.Code == nil || in.Insn == nil {
		return ""
	}
	return lexGuardNameAfter(d.f, d.m, d.cfg, in.Offset)
}

// lexGuardNameAfter returns the binding name of the
// throw.undefinedifholewithname instruction that follows the environment
// access at off. The compiler may move the read into a register first
// (`ldlexvar; sta; throw.undefinedifholewithname`), so the scan looks a few
// instructions ahead within the same basic block and stops at any
// control-flow boundary, another environment access, or a throw that cannot be
// the hole guard.
func lexGuardNameAfter(f *abc.File, m *abc.Method, c *cfg, off int) string {
	if f == nil || m == nil || c == nil {
		return ""
	}
	// byOffset only indexes block starts, so locate the block that contains
	// this instruction with a binary search over the sorted starts.
	lo, hi := 0, len(c.blocks)
	for lo < hi {
		mid := (lo + hi) / 2
		if c.blocks[mid].start <= off {
			lo = mid + 1
		} else {
			hi = mid
		}
	}
	bi := lo - 1
	if bi < 0 || off >= c.blocks[bi].end {
		return ""
	}
	blk := c.blocks[bi]
	at := -1
	for i := range blk.insts {
		if blk.insts[i].Offset == off {
			at = i
			break
		}
	}
	if at < 0 {
		return ""
	}
	for i, n := at+1, 0; i < len(blk.insts) && n < 8; i, n = i+1, n+1 {
		next := &blk.insts[i]
		if next.Insn == nil {
			return ""
		}
		mn := baseMnemonic(next.Insn.Mnemonic)
		if mn == "throw.undefinedifholewithname" {
			return stringOperand(f, m, next)
		}
		if next.Insn.Jump || isReturn(mn) {
			return ""
		}
		switch mn {
		case "throw", "rethrow", "throw.undefinedifhole",
			"ldlexvar", "stlexvar", "newlexenv", "newlexenvwithname", "poplexenv":
			return ""
		}
	}
	return ""
}

// storeLexVar writes the accumulator (or the deprecated encoding's register)
// into a lexical environment slot.
func (d *dctx) storeLexVar(in *isa.Inst) {
	imm := immsOf(in)
	if len(imm) < 2 {
		return
	}
	level, slot := int(imm[0].U), int(imm[1].U)
	idx := len(d.env.lex) - 1 - level
	if idx < 0 || idx >= len(d.env.lex) {
		return
	}
	value := d.acc()
	if regs := regsOf(in); len(regs) > 0 {
		// deprecated.stlexvar carries the value in a register.
		value = d.reg(regs[0])
	}
	for len(d.env.lex[idx]) <= slot {
		d.env.lex[idx] = append(d.env.lex[idx], nil)
	}
	d.env.lex[idx][slot] = value
}

// execRawFallback handles callruntime instructions that would otherwise be
// rendered as a fabricated Runtime.* call. It is only reached from the default
// arm of exec, after the explicitly handled callruntime cases.
func (d *dctx) execRawFallback(in *isa.Inst) bool {
	name, ok := strings.CutPrefix(baseMnemonic(in.Insn.Mnemonic), "callruntime.")
	if !ok {
		return false
	}
	d.emit(&Comment{Text: fmt.Sprintf("unsupported callruntime.%s at 0x%x", name, in.Offset)})
	if in.Insn.Acc == isa.AccOut || in.Insn.Acc == isa.AccInOut {
		d.setAcc(undefinedExpr())
	}
	return true
}
