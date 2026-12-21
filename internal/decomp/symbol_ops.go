package decomp

import (
	"fmt"
	"strings"

	"github.com/elnx/abdec/internal/abc"
	"github.com/elnx/abdec/internal/isa"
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
	for len(d.env.lexOff) < len(d.env.lex) {
		d.env.lexOff = append(d.env.lexOff, 0)
	}
	d.env.lex = append(d.env.lex, slots)
	d.env.lexOff = append(d.env.lexOff, in.Offset)
	d.seedOwnLexFrame(len(d.env.lex)-1, in.Offset)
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
		if v.Kind != isa.ID || v.IDKind != isa.IDKindLiteralArray {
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

// bindLexSlot records a resolved name in the lexical environment chain. An
// environment level that is not currently materialized is ignored; the name is
// still used for the read. A lexical slot holds the variable naming the memory
// cell, never the expression stored into it: closures and async state machines
// keep mutating the cell after the defining store.
func (d *dctx) bindLexSlot(idx, slot int, name string) {
	if idx < 0 || idx >= len(d.env.lex) {
		return
	}
	for len(d.env.lex[idx]) <= slot {
		d.env.lex[idx] = append(d.env.lex[idx], nil)
	}
	d.env.lex[idx][slot] = varExpr(name)
}

// freshLexCellName allocates a stable synthetic cell name for an unresolved
// slot. The absolute frame index keeps nested frames apart; the suffix keeps
// sequential scopes and user names from colliding.
func (d *dctx) freshLexCellName(idx, slot int) string {
	base := fmt.Sprintf("$lex%d_%d", idx, slot)
	name := base
	for n := 2; ; n++ {
		if !d.decls[name] && !d.need[name] {
			return name
		}
		name = fmt.Sprintf("%s_%d", base, n)
	}
}

// ensureLexCellSlot validates idx/slot and grows the frame to include slot.
func (d *dctx) ensureLexCellSlot(idx, slot int) bool {
	if idx < 0 || idx >= len(d.env.lex) || slot < 0 {
		return false
	}
	for len(d.env.lex[idx]) <= slot {
		d.env.lex[idx] = append(d.env.lex[idx], nil)
	}
	return true
}

// storeLexCell updates a lexical slot as a memory cell. A cell bound to a
// source/capture name keeps that name and emits an assignment; an unresolved
// slot creates a declared cell variable. The outer (idx 0) frame represents the
// captured environment owned by the defining method, so stores there update a
// free variable instead of redeclaring it locally.
func (d *dctx) storeLexCell(idx, slot, level int, in *isa.Inst, value Expr) {
	if !d.ensureLexCellSlot(idx, slot) {
		return
	}
	if value == nil {
		value = undefinedExpr()
	}
	cur := d.env.lex[idx][slot]
	if v, ok := cur.(*Var); ok && v != nil && v.Name != "" {
		name := v.Name
		if same, ok := value.(*Var); ok && same != nil && same.Name == name {
			return
		}
		if idx == 0 {
			// Captured binding owned by an enclosing method: update the free
			// variable, or the explicitly declared alias cell.
			if d.decls[name] {
				d.setLet(name, value)
			} else {
				d.emit(&Assign{Target: varExpr(name), Value: value})
			}
			return
		}
		// Module lexical cells live at file scope so lifted functions share
		// the same binding; an own store updates the file-scope variable.
		if isModuleLexCellName(name) {
			d.emit(&Assign{Target: varExpr(name), Value: value})
			return
		}
		// Own environment cell: declare on first bind, update afterwards.
		if d.ownSlotArgAlias(idx, slot, name) {
			return
		}
		if d.ownSlotCaptured(idx, slot) && d.emitCapturedLocal(name, value) {
			return
		}
		d.setLet(name, value)
		return
	}
	if cur != nil {
		// Legacy fixture seeds may hold a literal; never overwrite a cell name
		// with a value expression, but keep the old read behaviour if this
		// slot was not a variable cell.
		d.env.lex[idx][slot] = value
		return
	}
	// An unresolved slot: prefer a recovered capture name for the captured
	// base frame, otherwise allocate a synthetic cell.
	if idx == 0 {
		if binding, ok := d.lexResolver().captureBinding(idx, slot, in); ok {
			if binding.alias {
				d.need[binding.name] = true
				if !d.decls[binding.name] {
					d.declare(binding.name)
					d.emit(&Let{Name: binding.name, Type: "any", Decl: true})
				}
			}
			d.bindLexSlot(idx, slot, binding.name)
			if same, ok := value.(*Var); ok && same != nil && same.Name == binding.name {
				return
			}
			if d.decls[binding.name] {
				d.setLet(binding.name, value)
			} else {
				d.emit(&Assign{Target: varExpr(binding.name), Value: value})
			}
			return
		}
	}
	// An unnamed own slot that the method never reads only exists to keep a
	// value alive for a closure. No inner method can refer to our synthetic
	// cell spelling (closures resolve their own capture names through the
	// closure graph), so the store needs no declaration; only preserve the
	// value's evaluation when it can have an effect or throw. Named slots and
	// captured base-frame slots keep their cell so later reads stay explicit.
	if idx > 0 && d.cfg != nil && !d.lexSlotReadInMethod(slot) {
		if !tempSafe(value) {
			d.emit(&ExprStmt{Value: value})
		}
		return
	}
	name := d.freshLexCellName(idx, slot)
	d.env.lex[idx][slot] = varExpr(name)
	if idx == 0 {
		d.emit(&Let{Name: name, Value: value, Decl: true})
		d.declare(name)
		return
	}
	d.setLet(name, value)
}

// lexSlotReadInMethod reports whether any ldlexvar in the method addresses the
// given slot number. It is conservative across frames: a slot read in another
// frame keeps the store alive rather than risking a dropped value.
func (d *dctx) lexSlotReadInMethod(slot int) bool {
	if d == nil || d.cfg == nil {
		return true
	}
	for _, b := range d.cfg.blocks {
		if b == nil {
			continue
		}
		for j := range b.insts {
			in := &b.insts[j]
			if in.Insn == nil || baseMnemonic(in.Insn.Mnemonic) != "ldlexvar" {
				continue
			}
			imm := immsOf(in)
			if len(imm) >= 2 && int(imm[1].U) == slot {
				return true
			}
		}
	}
	return false
}

// loadLexVar reads a slot from the lexical environment chain. Named slots
// resolve to their cell variable; unresolved slots keep the stable $lexN_M
// name and are declared as locals.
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
	// held when it created the closure. A name that collides with a binding of
	// this method is emitted through a safe alias; a truly unknown slot keeps
	// its explicit $lex placeholder.
	if binding, ok := d.lexResolver().captureBinding(idx, slot, in); ok {
		if binding.alias {
			d.need[binding.name] = true
			if !d.decls[binding.name] {
				d.declare(binding.name)
				d.emit(&Let{Name: binding.name, Type: "any", Decl: true})
			}
		}
		d.bindLexSlot(idx, slot, binding.name)
		d.setAcc(varExpr(binding.name))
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
		// Only register transport may sit between an environment access and
		// its hole guard. Calls, loads, stores and other environment accesses
		// start an unrelated sequence; scanning past them misattributes a
		// later module-var guard (e.g. hilog) to an earlier captured read.
		switch mn {
		case "mov", "sta", "nop":
			continue
		default:
			return ""
		}
	}
	return ""
}

// storeLexVar writes the accumulator (or the deprecated encoding's register)
// into a lexical environment cell. The slot keeps its variable name so later
// loads and closure mutations observe the current value instead of the
// initializer expression.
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
	d.storeLexCell(idx, slot, level, in, value)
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
