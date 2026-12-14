package decomp

import (
	"fmt"
	"strings"
	"sync"

	"github.com/elnx/abdec/internal/abc"
	"github.com/elnx/abdec/internal/isa"
)

// classLexSlots caches the captured-slot names declared by the
// newlexenvwithname instructions of one class. A slot is only recorded when
// every scope-names array that mentions it agrees on the name.
var classLexSlots sync.Map // map[*abc.Class]map[int]string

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

// classLexSlotName returns the unambiguous captured name used for a slot
// anywhere in the method's class. It recovers bindings of an environment
// created by an enclosing method, which a standalone method decompilation
// cannot see directly.
func (d *dctx) classLexSlotName(slot int) string {
	if d.f == nil || d.m == nil {
		return ""
	}
	c := d.f.ClassAt(d.m.ClassID)
	if c == nil {
		return ""
	}
	v, ok := classLexSlots.Load(c)
	if !ok {
		v, _ = classLexSlots.LoadOrStore(c, buildClassLexSlots(d.f, c))
	}
	return v.(map[int]string)[slot]
}

func buildClassLexSlots(f *abc.File, c *abc.Class) map[int]string {
	names := map[int]string{}
	conflict := map[int]bool{}
	for _, m := range c.Methods {
		if m.Code == nil {
			continue
		}
		insts := isa.Decode(m.Code.Bytes)
		for i := range insts {
			in := &insts[i]
			if in.Insn == nil || baseMnemonic(in.Insn.Mnemonic) != "newlexenvwithname" {
				continue
			}
			for slot, name := range lexEnvNamesFor(f, m, in) {
				if prev, ok := names[slot]; ok && prev != name {
					conflict[slot] = true
					continue
				}
				names[slot] = name
			}
		}
	}
	for slot := range conflict {
		delete(names, slot)
	}
	return names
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
	// A method's own lexical environment is created by its enclosing method,
	// so a standalone decompilation has no name array for it. The runtime
	// hole guard that follows a captured read names the binding.
	if name := d.lexSlotGuardName(in); name != "" && validIdent(name) && !isReservedWord(name) {
		d.bindLexSlot(idx, slot, name)
		d.setAcc(varExpr(name))
		return
	}
	if name := d.classLexSlotName(slot); name != "" {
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
// read. The compiler may move the read into a register first (`ldlexvar; sta;
// throw.undefinedifholewithname`), so the scan looks a few instructions ahead
// and stops at any control-flow boundary or another environment access.
func (d *dctx) lexSlotGuardName(in *isa.Inst) string {
	if d.f == nil || d.m == nil || d.m.Code == nil || in.Insn == nil || d.cfg == nil {
		return ""
	}
	// byOffset only indexes block starts, so locate the block that contains
	// this instruction with a binary search over the sorted starts.
	lo, hi := 0, len(d.cfg.blocks)
	for lo < hi {
		mid := (lo + hi) / 2
		if d.cfg.blocks[mid].start <= in.Offset {
			lo = mid + 1
		} else {
			hi = mid
		}
	}
	bi := lo - 1
	if bi < 0 || in.Offset >= d.cfg.blocks[bi].end {
		return ""
	}
	blk := d.cfg.blocks[bi]
	at := -1
	for i := range blk.insts {
		if blk.insts[i].Offset == in.Offset {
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
		m := baseMnemonic(next.Insn.Mnemonic)
		if m == "throw.undefinedifholewithname" {
			return stringOperand(d.f, d.m, next)
		}
		if next.Insn.Jump || isReturn(m) {
			return ""
		}
		switch m {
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
