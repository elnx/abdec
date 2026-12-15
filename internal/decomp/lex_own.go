package decomp

import (
	"sync"

	"github.com/elnx/abdec/internal/abc"
	"github.com/elnx/abdec/internal/isa"
)

// lexOwnSlotResult is the recovered provenance of one own-environment slot
// read from the method being decompiled. seen marks a slot assigned a concrete
// value whose source name could not be recovered; that still earns an explicit
// slot-identified capture alias instead of an unresolved placeholder.
type lexOwnSlotResult struct {
	name  string
	flags lexNameFlag
	seen  bool
}

type lexOwnSlotEntry struct {
	once   sync.Once
	result map[int]lexOwnSlotResult
}

var lexOwnSlotCache sync.Map // map[*abc.Method]*lexOwnSlotEntry

// lexOwnSlotResults simulates the target method's own lexical environments and
// records the provenance visible at every ldlexvar that addresses one of them.
// It is only consulted when the decompiler's linear environment stack lost the
// slot, and it follows the same control-flow-aware environment stacks as the
// class closure scan.
func lexOwnSlotResults(f *abc.File, m *abc.Method) map[int]lexOwnSlotResult {
	if f == nil || m == nil || m.Code == nil || len(m.Code.Bytes) == 0 {
		return nil
	}
	v, _ := lexOwnSlotCache.LoadOrStore(m, &lexOwnSlotEntry{})
	e := v.(*lexOwnSlotEntry)
	e.once.Do(func() {
		e.result = simulateLexOwnSlots(f, m)
	})
	return e.result
}

func lexOwnResultSlot(fr *lexFrame, slot int) (lexOwnSlotResult, bool) {
	if fr == nil {
		return lexOwnSlotResult{}, false
	}
	if fr.bad[slot] {
		return lexOwnSlotResult{seen: true}, true
	}
	sym := fr.syms[slot]
	seen := fr.seen[slot] || sym.name != ""
	if sym.name == "" && !seen {
		return lexOwnSlotResult{}, false
	}
	return lexOwnSlotResult{name: sym.name, flags: sym.flags, seen: seen}, true
}

func mergeLexOwnSlot(dst lexOwnSlotResult, ok bool, next lexOwnSlotResult, nextOK bool) (lexOwnSlotResult, bool) {
	if !nextOK {
		return dst, ok
	}
	if !ok {
		return next, true
	}
	if dst.name != next.name || dst.flags != next.flags {
		// Conflicting paths cannot name the slot; they still prove it was
		// assigned and can share one explicit slot alias.
		dst = lexOwnSlotResult{seen: true}
	}
	dst.seen = dst.seen || next.seen
	return dst, true
}

func simulateLexOwnSlots(f *abc.File, m *abc.Method) map[int]lexOwnSlotResult {
	insts := isa.Decode(m.Code.Bytes)
	if len(insts) == 0 {
		return nil
	}
	flow := buildLexEnvStates(insts, m.Code.TryBlocks)
	if !flow.complete {
		return nil
	}
	normalReach := lexReachable(insts)
	regs := buildLexRegNames(m)
	module := newLexModuleSymbols(f, f.ClassAt(m.ClassID))
	frames := map[int]*lexFrame{}
	handlerRoots := map[int]bool{}
	for _, tb := range m.Code.TryBlocks {
		for _, cb := range tb.Catches {
			handlerRoots[int(cb.HandlerPC)] = true
		}
	}
	stacksAt := func(i int) ([][]*lexFrame, bool) {
		states := flow.byIndex[i]
		if len(states) == 0 {
			return nil, false
		}
		out := make([][]*lexFrame, 0, len(states))
		for _, state := range states {
			stack := make([]*lexFrame, 0, len(state))
			ok := true
			for _, off := range state {
				fr := frames[off]
				if fr == nil {
					ok = false
					break
				}
				stack = append(stack, fr)
			}
			if ok {
				out = append(out, stack)
			}
		}
		return out, len(out) > 0
	}
	values := map[uint32]lexRegSym{}
	var acc lexRegSym
	var aliases []uint32
	result := map[int]lexOwnSlotResult{}
	for i := range insts {
		in := &insts[i]
		if in.Insn == nil {
			continue
		}
		stacks, ok := stacksAt(i)
		if !ok {
			continue
		}
		if handlerRoots[in.Offset] && !normalReach[i] {
			values = map[uint32]lexRegSym{}
			acc = lexRegSym{flags: lexNameUnnamed}
			aliases = nil
		}
		mn := baseMnemonic(in.Insn.Mnemonic)
		switch mn {
		case "newlexenv":
			if frames[in.Offset] == nil {
				frames[in.Offset] = &lexFrame{}
			}
			acc, aliases = lexRegSym{}, nil
		case "newlexenvwithname":
			if frames[in.Offset] == nil {
				frames[in.Offset] = lexFrameOf(lexEnvNamesFor(f, m, in))
			}
			acc, aliases = lexRegSym{}, nil
		case "poplexenv":
		case "lda":
			acc, aliases = lexRegSym{}, nil
			if rs := regsOf(in); len(rs) > 0 {
				acc = lexRegValue(m, regs, values, rs[0], in.Offset)
			}
		case "sta":
			if rs := regsOf(in); len(rs) > 0 {
				if acc.name == "" {
					delete(values, rs[0])
				} else {
					values[rs[0]] = acc
				}
				aliases = append(aliases, rs[0])
			}
		case "mov":
			if rs := regsOf(in); len(rs) >= 2 {
				sym := lexRegValue(m, regs, values, rs[1], in.Offset)
				if sym.name == "" {
					delete(values, rs[0])
				} else {
					values[rs[0]] = sym
				}
			}
		case "ldlexvar":
			imm := immsOf(in)
			if len(imm) < 2 {
				acc, aliases = lexRegSym{}, nil
				break
			}
			level, slot := int(imm[0].U), int(imm[1].U)
			var own lexOwnSlotResult
			have := false
			ownStates := 0
			missing := false
			for _, stack := range stacks {
				idx := len(stack) - 1 - level
				if idx < 0 || idx >= len(stack) {
					continue
				}
				ownStates++
				if r, ok := lexOwnResultSlot(stack[idx], slot); ok {
					own, have = mergeLexOwnSlot(own, have, r, true)
				} else {
					missing = true
				}
			}
			if ownStates > 0 {
				if missing {
					// A path reaches the read before assigning the slot; do
					// not name the value, but remember that the slot exists.
					own = lexOwnSlotResult{seen: true}
				}
				if own.name != "" {
					acc = lexRegSym{name: own.name, flags: own.flags}
					aliases = nil
				} else if own.seen {
					acc = lexRegSym{flags: lexNameUnnamed}
					aliases = nil
				} else {
					acc, aliases = lexRegSym{}, nil
				}
				result[in.Offset] = own
			} else {
				acc, aliases = lexRegSym{}, nil
			}
		case "stlexvar":
			imm := immsOf(in)
			if len(imm) < 2 {
				break
			}
			value := acc
			if rs := regsOf(in); len(rs) > 0 {
				value = lexRegValue(m, regs, values, rs[0], in.Offset)
			}
			level, slot := int(imm[0].U), int(imm[1].U)
			for _, stack := range stacks {
				if idx := len(stack) - 1 - level; idx >= 0 && idx < len(stack) {
					stack[idx].store(slot, value)
				}
			}
		case "throw.undefinedifholewithname":
			name := stringOperand(f, m, in)
			if lexSourceName(name) {
				acc = lexRegSym{name: name}
				for _, r := range aliases {
					values[r] = acc
				}
			}
		case "definefunc", "definemethod":
			acc, aliases = lexRegSym{}, nil
			if target := definedMethod(f, m, in); target != nil {
				if name := lexMethodName(target.Name); name != "" {
					acc = lexRegSym{name: name}
				} else {
					acc = lexRegSym{flags: lexNameUnnamed}
				}
			}
		case "supercallthisrange", "supercallrange":
			acc, aliases = lexRegSym{name: "this"}, nil
		case "defineclasswithbuffer":
			acc, aliases = lexRegSym{}, nil
			if target := definedMethod(f, m, in); target != nil {
				if name := lexMethodName(target.Name); name != "" {
					acc = lexRegSym{name: name}
				} else {
					acc = lexRegSym{flags: lexNameUnnamed}
				}
			}
		case "createobjectwithbuffer", "createarraywithbuffer":
			acc, aliases = lexRegSym{flags: lexNameUnnamed}, nil
		case "ldexternalmodulevar", "ldlocalmodulevar", "getmodulenamespace", "ldmodulenamespace":
			acc, aliases = lexRegSym{}, nil
			if name := module.opName(mn, f, m, in); lexSourceName(name) {
				acc = lexRegSym{name: name}
			}
		case "callruntime.ldlazymodulevar", "callruntime.wideldlazymodulevar",
			"callruntime.ldlazysendablemodulevar", "callruntime.wideldlazysendablemodulevar",
			"callruntime.ldsendableexternalmodulevar", "callruntime.wideldsendableexternalmodulevar",
			"callruntime.ldsendablelocalmodulevar", "callruntime.wideldsendablelocalmodulevar":
			acc, aliases = lexRegSym{}, nil
			if name := module.opName(mn, f, m, in); lexSourceName(name) {
				acc = lexRegSym{name: name}
			}
		case "tryldglobalbyname", "ldglobalvar":
			acc, aliases = lexRegSym{}, nil
			if name := stringOperand(f, m, in); lexSourceName(name) {
				acc = lexRegSym{name: name}
			}
		case "ldglobal":
			acc, aliases = lexRegSym{name: "globalThis"}, nil
		case "ldthis":
			acc, aliases = lexRegSym{name: "this"}, nil
		case "ldobjbyname":
			obj := acc
			acc, aliases = lexRegSym{}, nil
			if obj.name != "" && obj.flags&lexNameGeneric == 0 {
				if name := stringOperand(f, m, in); lexSourceName(name) {
					acc = lexRegSym{name: name, flags: lexNameWeak}
				}
			}
			if acc.name == "" {
				acc = lexRegSym{flags: lexNameUnnamed}
			}
		default:
			if in.Insn.Acc == isa.AccOut || in.Insn.Acc == isa.AccInOut {
				acc, aliases = lexRegSym{flags: lexNameUnnamed}, nil
			}
		}
	}
	return result
}
