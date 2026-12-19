package decomp

import (
	"fmt"
	"slices"
	"sort"
	"strings"
)

// This file owns lexical-environment lowering for the value IR. Own
// environments are tracked as an explicit frame stack at every block boundary;
// each newlexenv/newlexenvwithname pushes the static instruction offset of the
// frame creation, and poplexenv pops. Lexical slots are lowered to memory cells
// (plain `$lex...` or recovered capture variables) so stores stay ordered,
// observable effects and loads read the current cell value instead of being
// folded across captures.

// irLexOpcode reports whether m (a base mnemonic) is a lexical-environment
// instruction that participates in frame-stack flow.
func irLexOpcode(m string) bool {
	switch m {
	case "newlexenv", "newlexenvwithname", "poplexenv", "ldlexvar", "stlexvar":
		return true
	}
	return false
}

// irLexCellKey identifies one lexical slot independently of the level used to
// reach it. Own cells are keyed by the creating frame's instruction offset;
// captured cells are keyed by the captured-chain level (0 = nearest enclosing
// environment).
type irLexCellKey struct {
	own  bool
	id   int
	slot int
}

// irLexCellInfo is the codegen binding of one lexical slot.
type irLexCellInfo struct {
	name    string
	declare bool
}

// irLexInfo is the prepared lexical environment map for one lifted method.
type irLexInfo struct {
	// entry holds the own-frame stack at the entry of every CFG block,
	// outermost frame first.
	entry [][]int
	cells map[irLexCellKey]irLexCellInfo
}

// irLexCellForKey resolves the cell key reached by level/slot from a frame
// stack. level 0 is the innermost own frame; levels at or beyond the stack
// depth address the captured environment chain.
func irLexCellKeyAt(stack []int, level, slot int) (irLexCellKey, bool) {
	if level < 0 || slot < 0 {
		return irLexCellKey{}, false
	}
	if level < len(stack) {
		frameOff := stack[len(stack)-1-level]
		return irLexCellKey{own: true, id: frameOff, slot: slot}, true
	}
	return irLexCellKey{own: false, id: level - len(stack), slot: slot}, true
}

// irLexFrameFlow computes the unique own-environment stack at every block
// entry. A block reached with differing stacks (unbalanced branches or loops),
// an unreachable block, or a malformed instruction fails closed.
func irLexFrameFlow(c *cfg) ([][]int, bool) {
	if c == nil || len(c.blocks) == 0 {
		return nil, false
	}
	n := len(c.blocks)
	entries := make([][]int, n)
	ready := make([]bool, n)
	queue := make([]int, 0, n)
	add := func(bi int, state []int) bool {
		if bi < 0 || bi >= n {
			return false
		}
		if ready[bi] {
			return slices.Equal(entries[bi], state)
		}
		ready[bi] = true
		entries[bi] = append([]int(nil), state...)
		queue = append(queue, bi)
		return true
	}
	propagate := func() bool {
		for len(queue) > 0 {
			bi := queue[0]
			queue = queue[1:]
			exit, ok := irLexBlockExit(c.blocks[bi], entries[bi])
			if !ok {
				return false
			}
			for _, succ := range c.blocks[bi].succ {
				if !add(succ, exit) {
					return false
				}
			}
		}
		return true
	}
	if !add(0, nil) || !propagate() {
		return nil, false
	}
	// Exception handlers have no normal predecessor edges. Their entry state
	// is the frame stack of the protected range, which is well-defined only
	// when every protected block keeps one fixed stack at every instruction
	// boundary (an exception thrown between a push and pop could otherwise
	// reach the handler with either stack). Seed handler entries from that
	// stack and propagate their normal successors until no more handlers are
	// discovered.
	seededTry := make([]bool, len(c.tries))
	for {
		progress := false
		for ti := range c.tries {
			if seededTry[ti] {
				continue
			}
			tr := &c.tries[ti]
			if tr.blockStart < 0 || tr.blockEnd <= tr.blockStart || tr.blockEnd > n {
				continue
			}
			base := entries[tr.blockStart]
			constant := ready[tr.blockStart]
			for b := tr.blockStart; b < tr.blockEnd && constant; b++ {
				if !ready[b] || !slices.Equal(entries[b], base) || !irLexBlockKeepsStack(c.blocks[b]) {
					constant = false
				}
			}
			if !constant {
				continue
			}
			seededTry[ti] = true
			seeded := false
			for _, h := range tr.catches {
				if h.start < 0 || h.start >= n {
					return nil, false
				}
				if ready[h.start] {
					if !slices.Equal(entries[h.start], base) {
						return nil, false
					}
					continue
				}
				if !add(h.start, base) {
					return nil, false
				}
				seeded = true
			}
			if seeded {
				progress = true
				if !propagate() {
					return nil, false
				}
			}
		}
		if !progress {
			break
		}
	}
	for i := range n {
		if c.reachable != nil && i < len(c.reachable) && !c.reachable[i] {
			return nil, false
		}
		if !ready[i] {
			return nil, false
		}
	}
	return entries, true
}

// irLexBlockKeepsStack reports whether a block never pushes or pops its own
// lexical frame, so an exception taken at any instruction leaves the same
// frame stack the block entered with.
func irLexBlockKeepsStack(b *block) bool {
	if b == nil {
		return false
	}
	for i := range b.insts {
		in := &b.insts[i]
		if in.Insn == nil || in.Unknown {
			return false
		}
		switch baseMnemonic(in.Insn.Mnemonic) {
		case "newlexenv", "newlexenvwithname", "poplexenv":
			return false
		}
	}
	return true
}

// irLexBlockExit applies the block's frame pushes and pops to its entry stack.
func irLexBlockExit(b *block, entry []int) ([]int, bool) {
	if b == nil {
		return nil, false
	}
	stack := append([]int(nil), entry...)
	for i := range b.insts {
		in := &b.insts[i]
		if in.Insn == nil || in.Unknown {
			return nil, false
		}
		switch baseMnemonic(in.Insn.Mnemonic) {
		case "newlexenv", "newlexenvwithname":
			if len(stack) >= maxLexCaptureDepth {
				return nil, false
			}
			stack = append(stack, in.Offset)
		case "poplexenv":
			if len(stack) > 0 {
				stack = stack[:len(stack)-1]
			}
		}
	}
	return stack, true
}

// irLexPref is one candidate binding for a lexical cell gathered while
// scanning accesses. Higher rank wins; a resolved alias name is kept verbatim.
type irLexPref struct {
	rank    int
	name    string
	declare bool
}

// prepareIRLex validates frame-stack flow and resolves every lexical slot to a
// stable cell name before lifting. Names are deterministic in encounter order;
// a slot keeps one name across stores and loads, including nested frames and
// loop backedges.
func prepareIRLex(d *dctx, c *cfg) (*irLexInfo, bool) {
	if d == nil || d.f == nil || d.m == nil || c == nil {
		return nil, false
	}
	entry, ok := irLexFrameFlow(c)
	if !ok {
		return nil, false
	}
	info := &irLexInfo{entry: entry, cells: map[irLexCellKey]irLexCellInfo{}}
	frameNames := map[int]map[int]string{}
	for _, b := range c.blocks {
		for i := range b.insts {
			in := &b.insts[i]
			if in.Insn == nil {
				continue
			}
			if baseMnemonic(in.Insn.Mnemonic) == "newlexenvwithname" {
				frameNames[in.Offset] = lexEnvNamesFor(d.f, d.m, in)
			}
		}
	}
	ownResults := lexOwnSlotResults(d.f, d.m)
	r := d.lexResolver()
	graph := d.closureGraph()
	prefs := map[irLexCellKey]irLexPref{}
	keyEnvIndex := map[int]int{}
	var keys []irLexCellKey
	seen := map[irLexCellKey]bool{}
	noteKey := func(key irLexCellKey) {
		if !seen[key] {
			seen[key] = true
			keys = append(keys, key)
		}
	}
	record := func(key irLexCellKey, pref irLexPref) {
		noteKey(key)
		if pref.name == "" {
			return
		}
		if old, ok := prefs[key]; !ok || pref.rank > old.rank {
			prefs[key] = pref
		}
	}
	for bi := range c.blocks {
		stack := append([]int(nil), entry[bi]...)
		for i := range c.blocks[bi].insts {
			in := &c.blocks[bi].insts[i]
			if in.Insn == nil || in.Unknown {
				return nil, false
			}
			m := baseMnemonic(in.Insn.Mnemonic)
			switch m {
			case "newlexenv", "newlexenvwithname":
				if len(stack) >= maxLexCaptureDepth {
					return nil, false
				}
				stack = append(stack, in.Offset)
				continue
			case "poplexenv":
				if len(stack) > 0 {
					stack = stack[:len(stack)-1]
				}
				continue
			case "ldlexvar", "stlexvar":
			default:
				continue
			}
			imms := immsOf(in)
			if len(imms) < 2 {
				return nil, false
			}
			level, slot := int(imms[0].U), int(imms[1].U)
			key, ok := irLexCellKeyAt(stack, level, slot)
			if !ok {
				return nil, false
			}
			noteKey(key)
			if key.own {
				frameIdx := len(stack) - 1 - level
				if _, exists := keyEnvIndex[key.id]; !exists {
					keyEnvIndex[key.id] = frameIdx
				}
				if graph != nil && graph.isModuleLexCell(d.m.ID, key.id, slot) {
					if info, ok := graph.ownSlotInfo(d.m.ID, key.id, slot); ok && info.name != "" {
						record(key, irLexPref{rank: 110, name: info.name, declare: false})
						continue
					}
				}
				if names := frameNames[key.id]; names != nil {
					if name := names[slot]; name != "" && lexSourceName(name) {
						record(key, irLexPref{rank: 100, name: name, declare: true})
					}
				}
				if m == "ldlexvar" {
					if result, ok := ownResults[in.Offset]; ok {
						if pref, ok := ownSlotPref(d, r, result, frameIdx, slot); ok {
							record(key, pref)
						}
					}
				}
				continue
			}
			if binding, ok := r.captureBinding(len(stack)-level, slot, in); ok {
				pref := irLexPref{rank: 60, name: binding.name, declare: binding.alias}
				if !binding.alias {
					pref.rank = 90
				}
				record(key, pref)
			}
		}
	}
	// Own cells that are only stored (and never loaded in this method) can
	// still be captured by a nested closure. Use the closure graph's own-slot
	// name so a forwarding cell keeps its source binding instead of an
	// uninitialized synthetic placeholder.
	if graph != nil && d.m != nil {
		for _, key := range keys {
			if !key.own {
				continue
			}
			if pref, ok := prefs[key]; ok && pref.name != "" {
				continue
			}
			info, ok := graph.ownSlotInfo(d.m.ID, key.id, key.slot)
			if !ok || info.bad || info.name == "" || info.flags&lexNameWeak != 0 {
				continue
			}
			if graph.isModuleLexCell(d.m.ID, key.id, key.slot) {
				prefs[key] = irLexPref{rank: 95, name: info.name, declare: false}
				continue
			}
			if info.flags&lexNameGeneric != 0 {
				// A generic argument stored into a captured own frame still
				// needs a preserved cell so nested closures can bind to it.
				if !graph.isCapturedSlot(d.m.ID, key.id, key.slot) || !isArgVarName(info.name) {
					continue
				}
				frameIdx, ok := keyEnvIndex[key.id]
				if !ok {
					continue
				}
				name := r.alias(info.name, lexAliasKey{env: frameIdx, slot: key.slot})
				prefs[key] = irLexPref{rank: 75, name: name, declare: true}
				continue
			}
			if !lexSourceName(info.name) || strings.HasPrefix(info.name, "$") || info.name == "this" {
				continue
			}
			prefs[key] = irLexPref{rank: 75, name: info.name, declare: true}
		}
	}
	type irLexAssign struct {
		key     irLexCellKey
		name    string
		declare bool
	}
	// A captured slot from an ancestor frame can share the defining method's
	// own-cell spelling or generic register name with another cell (for
	// example both a parent's a3 and a grandparent's a3). Distinct cells must
	// keep distinct names: a bare arg-like name binds the nearest frame, so
	// every other colliding cell gets an explicit level/slot alias that the
	// lambda inliner can translate through intermediate callers.
	prefCount := map[string]int{}
	byName := map[string][]irLexCellKey{}
	for _, key := range keys {
		if pref := prefs[key]; pref.name != "" {
			prefCount[pref.name]++
			byName[pref.name] = append(byName[pref.name], key)
		}
	}
	cellPriority := func(k irLexCellKey) (int, int, int) {
		if k.own {
			return 0, -1, k.slot
		}
		return 1, k.id, k.slot
	}
	cellAlias := func(key irLexCellKey, pref irLexPref) string {
		var raw string
		if !key.own {
			if graph != nil {
				if chain := graph.captures[d.m.ID]; chain != nil && key.id >= 0 && key.id < len(chain.levels) {
					raw = chain.levels[key.id][key.slot]
				}
			}
		} else if graph != nil {
			if info, ok := graph.ownSlotInfo(d.m.ID, key.id, key.slot); ok && !info.bad {
				raw = info.name
			}
		}
		if raw == "" && lexSourceName(pref.name) && pref.name != "this" {
			raw = pref.name
		}
		if raw != "" && raw != "this" && !strings.HasPrefix(raw, "$") && lexSourceName(raw) {
			if key.own {
				if envIdx, ok := keyEnvIndex[key.id]; ok {
					return lexAliasBase(raw, lexAliasKey{env: envIdx, slot: key.slot})
				}
			} else {
				return lexAliasBase(raw, lexAliasKey{captured: true, level: key.id, slot: key.slot})
			}
		}
		if !key.own && graph != nil {
			if chain := graph.captures[d.m.ID]; chain != nil && key.id >= 0 && key.id < len(chain.levels) && chain.seenAt(key.id, key.slot) {
				return fmt.Sprintf("$capture_value_l%ds%d", key.id, key.slot)
			}
		}
		return irLexFallbackName(key)
	}
	for _, group := range byName {
		if len(group) < 2 {
			continue
		}
		// Direct source captures (undeclared names) keep their bare spelling;
		// declared own/alias cells with the same spelling are alpha-renamed or
		// aliased by the independent assignment pass below. Distinct direct
		// captures sharing a generic name (for example two a3 cells from
		// different frames) must be separated here: keep the nearest frame's
		// bare name and give the others explicit level/slot aliases.
		var direct []irLexCellKey
		for _, key := range group {
			if !prefs[key].declare {
				direct = append(direct, key)
			}
		}
		if len(direct) < 2 {
			continue
		}
		sort.Slice(direct, func(i, j int) bool {
			ai, bi, ci := cellPriority(direct[i])
			aj, bj, cj := cellPriority(direct[j])
			if ai != aj {
				return ai < aj
			}
			if bi != bj {
				return bi < bj
			}
			return ci < cj
		})
		for _, key := range direct[1:] {
			pref := prefs[key]
			if pref.name == "this" {
				continue
			}
			alias := cellAlias(key, pref)
			if alias == "" || alias == pref.name {
				alias = irLexFallbackName(key)
			}
			pref.name = alias
			pref.declare = true
			if pref.rank < 60 {
				pref.rank = 60
			}
			prefs[key] = pref
		}
	}
	assigns := make([]irLexAssign, len(keys))
	taken := map[string]bool{}
	// Reserve undeclared source captures before choosing declared cell names,
	// so a local/own cell with the same spelling is alpha-renamed instead of
	// turning the captured source binding into an uninitialized placeholder.
	for i, key := range keys {
		pref := prefs[key]
		if !key.own && pref.declare && pref.name != "" && prefCount[pref.name] > 1 {
			if graph != nil && d.m != nil {
				if chain := graph.captures[d.m.ID]; chain != nil && key.id >= 0 && key.id < len(chain.levels) {
					raw := chain.levels[key.id][key.slot]
					if lexSourceName(raw) && !strings.HasPrefix(raw, "$") {
						pref.name = lexAliasBase(raw, lexAliasKey{captured: true, level: key.id, slot: key.slot})
						pref.rank = 60
					}
				}
			}
		}
		name := pref.name
		declare := pref.declare
		if name == "this" && !declare {
			assigns[i] = irLexAssign{key: key, name: name, declare: false}
			continue
		}
		if name == "" {
			name = irLexFallbackName(key)
			declare = true
		}
		if !declare {
			if !lexUsableName(name) || taken[name] || r.d.decls[name] || r.d.need[name] {
				name = irLexFallbackName(key)
				declare = true
			} else {
				taken[name] = true
				assigns[i] = irLexAssign{key: key, name: name, declare: false}
				continue
			}
		}
		assigns[i] = irLexAssign{key: key, name: name, declare: declare}
	}
	for i := range assigns {
		a := &assigns[i]
		if !a.declare {
			info.cells[a.key] = irLexCellInfo{name: a.name, declare: false}
			continue
		}
		name := irUniqueCellName(a.name, taken, r)
		taken[name] = true
		d.need[name] = true
		if a.key.own && graph != nil && !strings.HasPrefix(name, "$") &&
			graph.isCapturedSlot(d.m.ID, a.key.id, a.key.slot) {
			if d.capturedDecls == nil {
				d.capturedDecls = map[string]bool{}
			}
			d.capturedDecls[name] = true
		}
		info.cells[a.key] = irLexCellInfo{name: name, declare: true}
	}
	return info, true
}

// ownSlotPref converts the CFG-aware own-slot provenance for a load into a
// candidate cell binding, matching the legacy resolver's provenance order.
func ownSlotPref(d *dctx, r *lexResolver, result lexOwnSlotResult, frameIdx, slot int) (irLexPref, bool) {
	key := lexAliasKey{env: frameIdx, slot: slot}
	raw := result.name
	rawGeneric := result.flags&lexNameGeneric != 0
	rawWeak := result.flags&lexNameWeak != 0
	rawUsable := raw != "" && lexSourceName(raw)
	if raw != "" && !r.d.lexNameCollides(raw) {
		rank := 70
		switch {
		case !rawGeneric && !rawWeak:
			rank = 90
		case !rawGeneric:
			rank = 80
		}
		return irLexPref{rank: rank, name: raw, declare: true}, true
	}
	if rawUsable {
		return irLexPref{rank: 50, name: r.alias(raw, key), declare: true}, true
	}
	if result.seen {
		return irLexPref{rank: 20, name: r.unknownAlias(key), declare: true}, true
	}
	return irLexPref{}, false
}

// irLexFallbackName returns the stable synthetic cell name of an unresolved
// slot. Own cells encode the frame creation offset; captured cells encode the
// captured-chain level, so different frames and shadowing slots never merge.
func irLexFallbackName(key irLexCellKey) string {
	return fmt.Sprintf("$lex%d_%d", key.id, key.slot)
}

// irUniqueCellName keeps a deterministic unique name for a cell. It only adds
// a suffix when the preferred spelling conflicts with another cell or the
// method namespace.
func irUniqueCellName(base string, used map[string]bool, r *lexResolver) string {
	name := base
	for n := 2; ; n++ {
		conflict := name == "" || used[name] || !lexUsableName(name)
		if !conflict && r != nil {
			conflict = r.d.lexStaticNameCollides(name) || r.d.decls[name] || r.d.need[name]
		}
		if !conflict {
			return name
		}
		name = fmt.Sprintf("%s_%d", base, n)
	}
}

// lexCellForInstruction resolves the memory cell for a ldlexvar/stlexvar at
// the current own-frame stack.
func (info *irLexInfo) lexCellForInstruction(stack []int, level, slot int) (irLexCellInfo, bool) {
	if info == nil {
		return irLexCellInfo{}, false
	}
	key, ok := irLexCellKeyAt(stack, level, slot)
	if !ok {
		return irLexCellInfo{}, false
	}
	cell, ok := info.cells[key]
	if !ok || cell.name == "" {
		return irLexCellInfo{}, false
	}
	return cell, true
}
