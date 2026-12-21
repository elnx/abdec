package decomp

import (
	"fmt"
	"sort"
	"strconv"
	"strings"

	"github.com/elnx/abdec/internal/abc"
	"github.com/elnx/abdec/internal/isa"
)

// Module-level lexical environments. Top-level let/const/var bindings live in
// the first lexical environment created by func_main_0, and every top-level
// function or closure defined by the module captures that environment. The
// renderer lifts those functions to file scope, so captured slots of that
// environment must resolve to the same file-scope binding the module
// initializer writes. Named slots keep their source names (usually recovered
// from hole guards); unnamed slots get a deterministic file-scope cell name.

func moduleLexCellBase(mainID uint32, slot int) string {
	return "$moduleLex_" + strconv.FormatUint(uint64(mainID), 36) + "_" + strconv.FormatInt(int64(slot), 36)
}

// moduleLexCellName allocates the deterministic short cell name for one
// module slot, appending a numeric suffix only when a propagated source name
// already claims the base spelling. The base encodes the defining method id in
// base 36, so two module records in the same output cannot collide.
func moduleLexCellName(mainID uint32, slot int, used map[string]bool) string {
	base := moduleLexCellBase(mainID, slot)
	name := base
	for n := 2; used[name]; n++ {
		name = fmt.Sprintf("%s_%d", base, n)
	}
	return name
}

func isModuleLexCellName(name string) bool {
	return strings.HasPrefix(name, "$moduleLex_")
}

// moduleLexFrameOffset returns the offset of the first top-level newlexenv in
// func_main_0, matching the module lexical environment check used by module
// variable recovery. A module whose setup stores module variables or lexical
// slots before creating its first environment has no top-level lexical frame
// (the environment belongs to a nested wrapper instead).
func moduleLexFrameOffset(m *abc.Method) (int, bool) {
	if m == nil || m.Code == nil || m.Name != "func_main_0" || len(m.Code.Bytes) == 0 {
		return 0, false
	}
	insts := decodedInsts(m)
	first := -1
	for i := range insts {
		if insts[i].Insn == nil || insts[i].Unknown {
			continue
		}
		mn := baseMnemonic(insts[i].Insn.Mnemonic)
		if mn == "newlexenv" || mn == "newlexenvwithname" {
			first = i
			break
		}
	}
	if first < 0 {
		return 0, false
	}
	for i := range first {
		if insts[i].Insn == nil {
			continue
		}
		switch baseMnemonic(insts[i].Insn.Mnemonic) {
		case "stmodulevar", "stlexvar":
			return 0, false
		}
	}
	return insts[first].Offset, true
}

// moduleLexCellDecls returns declaration-only file-scope bindings for unnamed
// module lexical slots that are captured by nested methods. Their initializer
// stays in func_main_0 so initialization order and expressions are preserved.
func moduleLexCellDecls(f *abc.File, c *abc.Class, m *abc.Method) []*modVarDecl {
	if f == nil || c == nil || m == nil || m.Name != "func_main_0" {
		return nil
	}
	off, ok := moduleLexFrameOffset(m)
	if !ok {
		return nil
	}
	graph := moduleClosureGraph(f, c)
	if graph == nil {
		return nil
	}
	var keys []lexOwnSlotKey
	for key, info := range graph.ownSlots {
		if key.method != m.ID || key.off != off {
			continue
		}
		if info.bad || info.name == "" || info.flags&lexNameGeneric != 0 {
			continue
		}
		if !graph.moduleCells[key] && !graph.isCapturedSlot(m.ID, off, key.slot) {
			continue
		}
		keys = append(keys, key)
	}
	if len(keys) == 0 {
		return nil
	}
	sort.Slice(keys, func(i, j int) bool { return keys[i].slot < keys[j].slot })
	declared := moduleDeclaredNames(c)
	out := make([]*modVarDecl, 0, len(keys))
	seen := map[string]bool{}
	for _, key := range keys {
		name := graph.ownSlots[key].name
		if name == "" || !validIdent(name) || isReservedWord(name) || seen[name] || declared[name] {
			continue
		}
		seen[name] = true
		out = append(out, &modVarDecl{slot: key.slot, name: name, typ: "any", mutable: true, declOnly: true})
	}
	return out
}

// resolveModuleLexCells gives captured slots of the module lexical frame a
// stable name shared by func_main_0 and every nested method. Strong recovered
// source names win; unnamed slots are assigned explicit file-scope cell names.
func (g *closureGraph) resolveModuleLexCells(f *abc.File, c *abc.Class) {
	if g == nil || f == nil || c == nil {
		return
	}
	var main *abc.Method
	for _, m := range c.Methods {
		if m != nil && m.Name == "func_main_0" && m.Code != nil {
			main = m
			break
		}
	}
	if main == nil {
		return
	}
	off, ok := moduleLexFrameOffset(main)
	if !ok {
		return
	}
	if g.moduleCells == nil {
		g.moduleCells = map[lexOwnSlotKey]bool{}
	}
	// Only slots actually read by another method need a shared file-scope
	// cell. Capture-chain snapshots list every slot of the module frame, but
	// most of those bindings are never read from a nested function.
	slots := map[int]bool{}
	for key := range g.capturedSlots {
		if key.method == main.ID && key.off == off {
			slots[key.slot] = true
		}
	}
	if len(slots) == 0 {
		return
	}
	ordered := make([]int, 0, len(slots))
	for slot := range slots {
		ordered = append(ordered, slot)
	}
	sort.Ints(ordered)
	used := moduleLexUsedNames(g, c)
	debugNames := moduleLexDebugSlotNames(main, off, slots)
	strongName := func(name string, flags lexNameFlag) bool {
		if name == "" || flags&(lexNameGeneric|lexNameWeak) != 0 || !lexSourceName(name) ||
			name == "this" || name == "args" || name == "arguments" {
			return false
		}
		// Module symbol/import names may start with "$" (for example
		// "$protobuf"); only decompiler-generated cell spellings are weak.
		return !strings.HasPrefix(name, "$capture_") &&
			!strings.HasPrefix(name, "$lex") && !isModuleLexCellName(name)
	}
	for _, slot := range ordered {
		key := lexOwnSlotKey{method: main.ID, off: off, slot: slot}
		info := g.ownSlots[key]
		strong := !info.bad && strongName(info.name, info.flags)
		if !strong {
			for _, chain := range g.captures {
				if chain == nil {
					continue
				}
				for level, origin := range chain.origins {
					if !origin.valid || origin.method != main.ID || origin.off != off || level >= len(chain.levels) {
						continue
					}
					if !chain.seenAt(level, slot) && chain.levels[level][slot] == "" {
						continue
					}
					name := chain.levels[level][slot]
					if strongName(name, chain.flagsAt(level, slot)) {
						info = lexSlotNameInfo{name: name, seen: true}
						strong = true
					}
				}
			}
		}
		if !strong {
			if name := debugNames[slot]; strongName(name, 0) {
				info = lexSlotNameInfo{name: name, seen: true}
				strong = true
			}
		}
		if strong {
			if !info.seen {
				info.seen = true
			}
			g.ownSlots[key] = info
			moduleLexPropagateName(g, main.ID, off, slot, info.name, info.flags)
			used[info.name] = true
			continue
		}
		if !info.seen {
			// A captured slot with no assignment in the module frame is not a
			// proven module cell.
			continue
		}
		name := moduleLexCellName(main.ID, slot, used)
		used[name] = true
		info = lexSlotNameInfo{name: name, seen: true}
		g.ownSlots[key] = info
		g.moduleCells[key] = true
		for _, chain := range g.captures {
			if chain == nil {
				continue
			}
			for level, origin := range chain.origins {
				if !origin.valid || origin.method != main.ID || origin.off != off || level >= len(chain.levels) {
					continue
				}
				raw := chain.levels[level][slot]
				if strongName(raw, chain.flagsAt(level, slot)) {
					continue
				}
				if chain.levels[level] == nil {
					chain.levels[level] = map[int]string{}
				}
				chain.levels[level][slot] = name
				if level < len(chain.flags) && chain.flags[level] != nil {
					delete(chain.flags[level], slot)
				}
				if level < len(chain.seen) {
					if chain.seen[level] == nil {
						chain.seen[level] = map[int]bool{}
					}
					chain.seen[level][slot] = true
				}
			}
		}
	}
}

// moduleLexUsedNames collects every identifier already claimed by the closure
// graph, method signatures or debug tables so generated module cell names
// cannot shadow an existing binding.
func moduleLexUsedNames(g *closureGraph, c *abc.Class) map[string]bool {
	used := map[string]bool{}
	if g != nil {
		for _, info := range g.ownSlots {
			if info.name != "" {
				used[info.name] = true
			}
		}
		for _, chain := range g.captures {
			if chain == nil {
				continue
			}
			for _, level := range chain.levels {
				for _, name := range level {
					if name != "" {
						used[name] = true
					}
				}
			}
		}
	}
	if c != nil {
		for _, m := range c.Methods {
			if m == nil {
				continue
			}
			for _, name := range m.ParamNames() {
				if name = sanitizeMember(name); name != "" {
					used[name] = true
				}
			}
			if m.DebugInfo == nil {
				continue
			}
			for _, lv := range m.DebugInfo.Locals {
				if name := sanitizeMember(lv.Name); name != "" {
					used[name] = true
				}
			}
		}
	}
	return used
}

// moduleLexPropagateName copies a resolved module slot name into every capture
// chain level whose origin is the defining frame and slot. Strong existing
// spellings are preserved; fallback/placeholder names are replaced.
func moduleLexPropagateName(g *closureGraph, methodID uint32, off, slot int, name string, flags lexNameFlag) {
	if g == nil || name == "" {
		return
	}
	for _, chain := range g.captures {
		if chain == nil {
			continue
		}
		for level, origin := range chain.origins {
			if !origin.valid || origin.method != methodID || origin.off != off || level >= len(chain.levels) {
				continue
			}
			cur := chain.levels[level][slot]
			curFlags := chain.flagsAt(level, slot)
			switch {
			case cur == "" || cur == name:
				if chain.levels[level] == nil {
					chain.levels[level] = map[int]string{}
				}
				chain.levels[level][slot] = name
				if flags != 0 {
					if chain.flags[level] == nil {
						chain.flags[level] = map[int]lexNameFlag{}
					}
					chain.flags[level][slot] = flags
				} else if level < len(chain.flags) && chain.flags[level] != nil {
					delete(chain.flags[level], slot)
				}
			case curFlags&(lexNameGeneric|lexNameWeak) != 0:
				chain.levels[level][slot] = name
				if flags != 0 {
					if chain.flags[level] == nil {
						chain.flags[level] = map[int]lexNameFlag{}
					}
					chain.flags[level][slot] = flags
				} else if level < len(chain.flags) && chain.flags[level] != nil {
					delete(chain.flags[level], slot)
				}
			default:
				// A different strong source name already won for this chain;
				// leave it untouched rather than overriding proven evidence.
				continue
			}
			if level < len(chain.seen) {
				if chain.seen[level] == nil {
					chain.seen[level] = map[int]bool{}
				}
				chain.seen[level][slot] = true
			}
		}
	}
}

// moduleLexDebugSlotNames associates captured module slots with source names
// from func_main_0's debug local table. A value stored into a lexical slot from
// the accumulator is named through the still-aliasing register ranges active
// at the stlexvar PC. Only single-lexical-environment module mains are
// analyzed and ambiguous values fail closed.
func moduleLexDebugSlotNames(main *abc.Method, off int, slots map[int]bool) map[int]string {
	if main == nil || main.Code == nil || main.DebugInfo == nil || len(slots) == 0 {
		return nil
	}
	insts := decodedInsts(main)
	pushes := 0
	for i := range insts {
		if insts[i].Insn == nil {
			continue
		}
		switch baseMnemonic(insts[i].Insn.Mnemonic) {
		case "newlexenv", "newlexenvwithname":
			pushes++
		}
	}
	if pushes != 1 {
		return nil
	}
	dl := buildDebugLocals(main, nil)
	if dl == nil {
		return nil
	}
	start := -1
	for i := range insts {
		if insts[i].Offset == off {
			start = i
			break
		}
	}
	if start < 0 {
		return nil
	}
	accRegs := map[uint32]bool{}
	regAliases := map[uint32]map[uint32]bool{}
	out := map[int]string{}
	ambiguous := map[int]bool{}
	copySet := func(src map[uint32]bool) map[uint32]bool {
		dst := make(map[uint32]bool, len(src)+1)
		for r := range src {
			dst[r] = true
		}
		return dst
	}
	dropReg := func(r uint32) {
		delete(accRegs, r)
		delete(regAliases, r)
		for _, set := range regAliases {
			delete(set, r)
		}
	}
	depth := 0
	for i := start; i < len(insts); i++ {
		in := &insts[i]
		if in.Insn == nil || in.Unknown {
			accRegs = map[uint32]bool{}
			continue
		}
		mn := baseMnemonic(in.Insn.Mnemonic)
		if mn == "newlexenv" || mn == "newlexenvwithname" {
			depth++
			accRegs = map[uint32]bool{}
			regAliases = map[uint32]map[uint32]bool{}
			continue
		}
		if mn == "poplexenv" {
			if depth > 0 {
				depth--
			}
			accRegs = map[uint32]bool{}
			continue
		}
		if mn == "stlexvar" && depth == 1 {
			imm := immsOf(in)
			if len(imm) >= 2 && imm[0].U == 0 {
				slot := int(imm[1].U)
				if slots[slot] && !ambiguous[slot] {
					var candidates map[uint32]bool
					if regs := regsOf(in); len(regs) > 0 {
						r := regs[0]
						candidates = map[uint32]bool{r: true}
						for alias := range regAliases[r] {
							candidates[alias] = true
						}
					} else {
						candidates = accRegs
					}
					names := map[string]bool{}
					for r := range candidates {
						name := dl.nameAt(r, uint32(in.Offset))
						if name != "" && lexUsableName(name) && name != "this" &&
							name != "args" && name != "arguments" && !isDebugHiddenArgName(name) {
							names[name] = true
						}
					}
					if len(names) == 1 {
						for name := range names {
							if prev, ok := out[slot]; ok && prev != name {
								ambiguous[slot] = true
								delete(out, slot)
							} else {
								out[slot] = name
							}
						}
					} else if len(names) > 1 {
						ambiguous[slot] = true
						delete(out, slot)
					}
				}
			}
		}
		switch mn {
		case "sta":
			for _, r := range regsOf(in) {
				dropReg(r)
				accRegs[r] = true
				regAliases[r] = copySet(accRegs)
			}
		case "mov":
			if regs := regsOf(in); len(regs) >= 2 {
				dst, src := regs[0], regs[1]
				dropReg(dst)
				set := map[uint32]bool{dst: true, src: true}
				for alias := range regAliases[src] {
					set[alias] = true
				}
				regAliases[dst] = set
			}
		case "lda":
			if regs := regsOf(in); len(regs) > 0 {
				r := regs[0]
				accRegs = map[uint32]bool{r: true}
				for alias := range regAliases[r] {
					accRegs[alias] = true
				}
			} else {
				accRegs = map[uint32]bool{}
			}
		default:
			if in.Insn.Acc == isa.AccOut || in.Insn.Acc == isa.AccInOut {
				accRegs = map[uint32]bool{}
			}
			for idx, op := range in.Insn.Operands {
				if idx >= len(in.Values) {
					break
				}
				if op.Kind == isa.Reg && (op.Dir == isa.DirOut || op.Dir == isa.DirInOut) {
					dropReg(in.Values[idx].Reg)
				}
			}
		}
	}
	return out
}

func (g *closureGraph) isModuleLexCell(methodID uint32, off, slot int) bool {
	if g == nil || len(g.moduleCells) == 0 {
		return false
	}
	return g.moduleCells[lexOwnSlotKey{method: methodID, off: off, slot: slot}]
}
