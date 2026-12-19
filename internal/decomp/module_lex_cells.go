package decomp

import (
	"fmt"
	"sort"
	"strings"

	"github.com/elnx/abdec/internal/abc"
)

// Module-level lexical environments. Top-level let/const/var bindings live in
// the first lexical environment created by func_main_0, and every top-level
// function or closure defined by the module captures that environment. The
// renderer lifts those functions to file scope, so captured slots of that
// environment must resolve to the same file-scope binding the module
// initializer writes. Named slots keep their source names (usually recovered
// from hole guards); unnamed slots get a deterministic file-scope cell name.

func moduleLexCellBase(mainID uint32, slot int) string {
	return fmt.Sprintf("$moduleLex_%d_%d", mainID, slot)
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
	if graph == nil || len(graph.moduleCells) == 0 {
		return nil
	}
	var keys []lexOwnSlotKey
	for key := range graph.moduleCells {
		if key.method == m.ID && key.off == off {
			keys = append(keys, key)
		}
	}
	if len(keys) == 0 {
		return nil
	}
	sort.Slice(keys, func(i, j int) bool { return keys[i].slot < keys[j].slot })
	out := make([]*modVarDecl, 0, len(keys))
	seen := map[string]bool{}
	for _, key := range keys {
		name := graph.ownSlots[key].name
		if name == "" || !validIdent(name) || isReservedWord(name) || seen[name] {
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
		if strong {
			if !info.seen {
				info.seen = true
			}
			g.ownSlots[key] = info
			continue
		}
		if !info.seen {
			// A captured slot with no assignment in the module frame is not a
			// proven module cell.
			continue
		}
		name := moduleLexCellBase(main.ID, slot)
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

func (g *closureGraph) isModuleLexCell(methodID uint32, off, slot int) bool {
	if g == nil || len(g.moduleCells) == 0 {
		return false
	}
	return g.moduleCells[lexOwnSlotKey{method: methodID, off: off, slot: slot}]
}
