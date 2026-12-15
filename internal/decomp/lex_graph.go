package decomp

import (
	"maps"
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
	flags  []map[int]lexNameFlag
	seen   []map[int]bool
}

// lexNameFlag records the provenance strength of one recovered name.
type lexNameFlag uint8

const (
	// lexNameGeneric marks a fallback register name such as v3 or a7.
	lexNameGeneric lexNameFlag = 1 << iota
	// lexNameWeak marks a name inferred from a property load rather than a
	// declared binding or named function/class.
	lexNameWeak
	// lexNameUnnamed marks a concrete value with no recoverable name, such as
	// an object literal or call result. It only records that a slot was
	// assigned; the resolver may allocate an explicit slot-identified alias.
	lexNameUnnamed
)

// lexNameRank orders provenance strength: a declared/named source origin beats
// a property-derived guess, which beats a fallback register name.
func lexNameRank(flags lexNameFlag) int {
	switch {
	case flags&lexNameGeneric != 0:
		return 1
	case flags&lexNameWeak != 0:
		return 2
	default:
		return 3
	}
}

func (c *lexCaptureChain) seenAt(level, slot int) bool {
	if c == nil || level < 0 || level >= len(c.seen) || c.seen[level] == nil {
		return false
	}
	return c.seen[level][slot]
}

func (c *lexCaptureChain) flagsAt(level, slot int) lexNameFlag {
	if c == nil || level < 0 || level >= len(c.flags) || c.flags[level] == nil {
		return 0
	}
	return c.flags[level][slot]
}

// isGeneric reports whether a resolved name only stands for a fallback register
// name such as v3 or a7 rather than a source-level binding.
func (c *lexCaptureChain) isGeneric(level, slot int) bool {
	return c.flagsAt(level, slot)&lexNameGeneric != 0
}

// isWeak reports whether a resolved name comes from a property-load heuristic.
func (c *lexCaptureChain) isWeak(level, slot int) bool {
	return c.flagsAt(level, slot)&lexNameWeak != 0
}

// closureGraph is the immutable lexical closure information recovered for one
// class. It maps each method to the environments visible when the method is
// defined; slots whose value could not be named unambiguously are absent.
type closureGraph struct {
	captures map[uint32]*lexCaptureChain
}

// classGraphEntry makes the class scan single-flight: the eager LoadOrStore
// argument would otherwise rebuild the whole class for every concurrently
// decompiled method of that class.
type classGraphEntry struct {
	once  sync.Once
	graph *closureGraph
}

var classGraphCache sync.Map // map[*abc.Class]*classGraphEntry

const (
	// maxLexCaptureDepth bounds the captured environment chain a class scan
	// tracks. Slots beyond it stay unresolved instead of growing the scan.
	maxLexCaptureDepth = 16
	// maxLexCapturePasses bounds how often a class is rescanned. Simulations run
	// in definition order, so this only matters for cyclic definitions.
	maxLexCapturePasses = 4
)

// closureGraph returns the class-wide lexical closure graph of the method being
// decompiled, building it on first use. It is keyed by class record so the
// parallel decompilations of one class share a single scan.
func (d *dctx) closureGraph() *closureGraph {
	if d.f == nil || d.m == nil {
		return nil
	}
	c := d.f.ClassAt(d.m.ClassID)
	if c == nil {
		return nil
	}
	v, _ := classGraphCache.LoadOrStore(c, &classGraphEntry{})
	e := v.(*classGraphEntry)
	e.once.Do(func() {
		e.graph = buildClosureGraph(d.f, c)
	})
	return e.graph
}

// lexMethodCode is the decoded input of one defining method. The pointer is
// stable for the whole class scan so the definition graph can reference it
// directly.
type lexMethodCode struct {
	m         *abc.Method
	insts     []isa.Inst
	targets   []uint32
	regs      *lexRegNames
	reachable []bool
	flow      *lexEnvStates
}

// lexScan carries the immutable inputs and shared result maps of one class
// simulation.
type lexScan struct {
	f         *abc.File
	members   map[uint32]bool
	graph     *closureGraph
	module    *lexModuleSymbols
	conflicts map[uint32]map[lexSlotKey]bool
}

// buildClosureGraph recovers the class-wide lexical names without trusting
// cross-method slot numbers. Scope-names arrays name the environments they
// create directly. Everything else is recovered by simulating every defining
// method: newlexenv/newlexenvwithname push frames, lda/sta/mov and stlexvar
// carry value names between registers and frames, hole guards name the guarded
// value, and each function/class definition records the environment its target
// method closes over. A slot whose value has no unambiguous name stays unnamed,
// while assignment of a concrete unnamed value is remembered for an explicit
// slot-identified capture alias.
func buildClosureGraph(f *abc.File, c *abc.Class) *closureGraph {
	graph := &closureGraph{captures: map[uint32]*lexCaptureChain{}}
	members := make(map[uint32]bool, len(c.Methods))
	for _, m := range c.Methods {
		members[m.ID] = true
	}
	methods := make([]*lexMethodCode, 0, len(c.Methods))
	byID := make(map[uint32]*lexMethodCode, len(c.Methods))
	for _, m := range c.Methods {
		if m.Code == nil {
			continue
		}
		insts := isa.Decode(m.Code.Bytes)
		dm := &lexMethodCode{
			m:         m,
			insts:     insts,
			regs:      buildLexRegNames(m),
			reachable: lexReachable(insts),
		}
		if needsLexEnvFlow(insts, m.Code.TryBlocks) {
			dm.flow = buildLexEnvStates(insts, m.Code.TryBlocks)
		}
		for i := range dm.insts {
			in := &dm.insts[i]
			if target := definedMethod(f, m, in); target != nil && members[target.ID] {
				dm.targets = append(dm.targets, target.ID)
			}
			if in.Insn == nil {
				continue
			}
			switch baseMnemonic(in.Insn.Mnemonic) {
			case "defineclasswithbuffer", "createobjectwithbuffer", "createarraywithbuffer":
				for _, target := range literalMethods(f, m, in) {
					if members[target.ID] {
						dm.targets = append(dm.targets, target.ID)
					}
				}
			}
		}
		methods = append(methods, dm)
		byID[m.ID] = dm
	}
	// Simulate defining methods before the methods they define. Only methods
	// without an in-class definer start a traversal; every other method is
	// reached from its definer, so a capture chain is complete in one pass
	// unless the definition graph has multiple definers or a cycle.
	order := make([]*lexMethodCode, 0, len(methods))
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
	var visit func(*lexMethodCode)
	visit = func(dm *lexMethodCode) {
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
	for _, dm := range methods {
		if definers[dm.m.ID] == 0 {
			visit(dm)
		}
	}
	for _, dm := range methods {
		visit(dm)
	}
	passes := 1
	if cyclic || multiDefiner {
		passes = maxLexCapturePasses
	}
	scan := &lexScan{
		f:         f,
		members:   members,
		graph:     graph,
		module:    newLexModuleSymbols(f, c),
		conflicts: map[uint32]map[lexSlotKey]bool{},
	}
	for pass := 0; pass < passes; pass++ {
		changed := false
		for _, dm := range order {
			if scan.scanMethod(dm) {
				changed = true
			}
		}
		if !changed {
			break
		}
	}
	for id, bad := range scan.conflicts {
		chain := graph.captures[id]
		if chain == nil {
			continue
		}
		for k := range bad {
			if k.level < len(chain.levels) {
				delete(chain.levels[k.level], k.slot)
			}
			if k.level < len(chain.flags) {
				delete(chain.flags[k.level], k.slot)
			}
		}
	}
	return graph
}

// lexRegSym is a value name carried by a register or by the accumulator.
// flags records whether the name is only a fallback register origin or a weak
// property-derived hint; a live debug-info name may replace a generic one.
type lexRegSym struct {
	name  string
	flags lexNameFlag
}

// lexPendingCapture is one method definition observed during a scan. The
// environment frames are kept by reference so stores later in the defining
// method are visible to closures created before those stores.
type lexPendingCapture struct {
	id    uint32
	stack []*lexFrame
}

// capturePending snapshots the deferred definitions of one method.
func (s *lexScan) capturePending(pending []lexPendingCapture) bool {
	changed := false
	for _, p := range pending {
		if recordCaptureChain(s.graph, s.conflicts, p.id, captureChain(p.stack)) {
			changed = true
		}
	}
	return changed
}

// lexReachable marks instructions reachable from entry through normal control
// flow. Cleanup paths guarded by exception-table handlers are not normal-flow
// successors and must not pop lexical environments on the main path.
func lexReachable(insts []isa.Inst) []bool {
	reach := make([]bool, len(insts))
	if len(insts) == 0 {
		return reach
	}
	byOff := make(map[int]int, len(insts))
	for i := range insts {
		byOff[insts[i].Offset] = i
	}
	queue := []int{0}
	mark := func(idx int) {
		if idx >= 0 && idx < len(insts) && !reach[idx] {
			reach[idx] = true
			queue = append(queue, idx)
		}
	}
	mark(0)
	for len(queue) > 0 {
		i := queue[0]
		queue = queue[1:]
		in := &insts[i]
		if in.Insn == nil {
			mark(i + 1)
			continue
		}
		mn := baseMnemonic(in.Insn.Mnemonic)
		if in.Insn.Jump {
			if t, ok := byOff[in.Target]; ok {
				mark(t)
			}
			if in.Insn.Cond {
				mark(i + 1)
			}
			continue
		}
		if isReturn(mn) || in.Insn.Return || mn == "throw" || mn == "rethrow" {
			continue
		}
		mark(i + 1)
	}
	return reach
}

// scanMethod simulates one method and records the environments of the methods
// it defines. Only value names the bytecode or debug info carries are tracked;
// everything else stays unknown so a slot is never named by guessing.
func (s *lexScan) scanMethod(dm *lexMethodCode) bool {
	m := dm.m
	insts := dm.insts
	base := captureStack(s.graph.captures[m.ID])
	baseLen := len(base)
	// frames holds one simulated environment per newlexenv instruction offset.
	// The CFG flow records which of those frames are active at each
	// instruction, so branch-local pushes and pops cannot shift outer frames.
	frames := map[int]*lexFrame{}
	handlerRoots := map[int]bool{}
	for _, tb := range m.Code.TryBlocks {
		for _, cb := range tb.Catches {
			handlerRoots[int(cb.HandlerPC)] = true
		}
	}
	stacksAt := func(i int) ([][]*lexFrame, bool) {
		var states []lexEnvState
		if dm.flow != nil {
			if i < 0 || i >= len(dm.flow.byIndex) || len(dm.flow.byIndex[i]) == 0 {
				return nil, false
			}
			states = dm.flow.byIndex[i]
		} else {
			if dm.reachable != nil && !dm.reachable[i] {
				return nil, false
			}
			states = []lexEnvState{nil}
		}
		out := make([][]*lexFrame, 0, len(states))
		for _, state := range states {
			stack := make([]*lexFrame, 0, baseLen+len(state))
			stack = append(stack, base...)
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
	regs := map[uint32]lexRegSym{}
	var acc lexRegSym
	var aliases []uint32
	changed := false
	var pending []lexPendingCapture
	recordAt := func(target *abc.Method, stacks [][]*lexFrame) {
		if target == nil || !s.members[target.ID] {
			return
		}
		for _, stack := range stacks {
			pending = append(pending, lexPendingCapture{
				id:    target.ID,
				stack: append([]*lexFrame(nil), stack...),
			})
		}
	}
	for i := range insts {
		in := &insts[i]
		if in.Insn == nil {
			continue
		}
		var stacks [][]*lexFrame
		if dm.flow != nil {
			var ok bool
			stacks, ok = stacksAt(i)
			if !ok {
				continue
			}
		} else {
			if dm.reachable != nil && !dm.reachable[i] {
				continue
			}
			stacks = [][]*lexFrame{base}
		}
		// Catch handlers start with the thrown value in the accumulator and
		// fresh temporary registers; resetting here avoids naming handler
		// bindings after values left over from the protected block.
		if dm.flow != nil && handlerRoots[in.Offset] && (dm.reachable == nil || !dm.reachable[i]) {
			regs = map[uint32]lexRegSym{}
			acc = lexRegSym{flags: lexNameUnnamed}
			aliases = nil
		}
		switch baseMnemonic(in.Insn.Mnemonic) {
		case "newlexenv":
			if frames[in.Offset] == nil {
				frames[in.Offset] = &lexFrame{}
			}
			acc, aliases = lexRegSym{}, nil
		case "newlexenvwithname":
			if frames[in.Offset] == nil {
				frames[in.Offset] = lexFrameOf(lexEnvNamesFor(s.f, m, in))
			}
			acc, aliases = lexRegSym{}, nil
		case "poplexenv":
			// Active environments are derived from the CFG flow.
		case "lda":
			acc, aliases = lexRegSym{}, nil
			if rs := regsOf(in); len(rs) > 0 {
				acc = lexRegValue(m, dm.regs, regs, rs[0], in.Offset)
			}
		case "sta":
			// The stored register still aliases the accumulator, so a hole
			// guard that names the accumulator names the register too.
			if rs := regsOf(in); len(rs) > 0 {
				if acc.name == "" {
					delete(regs, rs[0])
				} else {
					regs[rs[0]] = acc
				}
				aliases = append(aliases, rs[0])
			}
		case "mov":
			if rs := regsOf(in); len(rs) >= 2 {
				sym := lexRegValue(m, dm.regs, regs, rs[1], in.Offset)
				if sym.name == "" {
					delete(regs, rs[0])
				} else {
					regs[rs[0]] = sym
				}
			}
		case "ldlexvar":
			acc, aliases = lexRegSym{}, nil
			if imm := immsOf(in); len(imm) >= 2 {
				level, slot := int(imm[0].U), int(imm[1].U)
				name := ""
				agree := true
				for _, stack := range stacks {
					n := lexFrameName(stack, level, slot)
					if n == "" || (name != "" && name != n) {
						agree = false
						break
					}
					name = n
				}
				if agree && name != "" {
					acc = lexRegSym{name: name}
				}
			}
		case "stlexvar":
			imm := immsOf(in)
			if len(imm) < 2 {
				break
			}
			value := acc
			if rs := regsOf(in); len(rs) > 0 {
				value = lexRegValue(m, dm.regs, regs, rs[0], in.Offset)
			}
			level, slot := int(imm[0].U), int(imm[1].U)
			for _, stack := range stacks {
				if idx := len(stack) - 1 - level; idx >= 0 && idx < len(stack) {
					stack[idx].store(slot, value)
				}
			}
		case "throw.undefinedifholewithname":
			name := stringOperand(s.f, m, in)
			if !lexSourceName(name) {
				break
			}
			acc = lexRegSym{name: name}
			for _, r := range aliases {
				regs[r] = acc
			}
		case "definefunc", "definemethod":
			acc, aliases = lexRegSym{}, nil
			if target := definedMethod(s.f, m, in); target != nil {
				recordAt(target, stacks)
				if name := lexMethodName(target.Name); name != "" {
					acc = lexRegSym{name: name}
				} else {
					acc = lexRegSym{flags: lexNameUnnamed}
				}
			}
		case "supercallthisrange", "supercallrange":
			// The super constructor yields the initialized receiver; the
			// decompiler renders the same value as this.
			acc, aliases = lexRegSym{name: "this"}, nil
		case "defineclasswithbuffer":
			// Class methods listed in the class literal array capture the
			// current environment just like definefunc targets, and the class
			// constructor operand may close over it as well.
			acc, aliases = lexRegSym{}, nil
			if target := definedMethod(s.f, m, in); target != nil {
				recordAt(target, stacks)
				if name := lexMethodName(target.Name); name != "" {
					acc = lexRegSym{name: name}
				} else {
					acc = lexRegSym{flags: lexNameUnnamed}
				}
			}
			for _, target := range literalMethods(s.f, m, in) {
				recordAt(target, stacks)
			}
		case "createobjectwithbuffer", "createarraywithbuffer":
			// Literal objects and arrays can embed methods; those methods
			// close over the environment active at creation time.
			for _, target := range literalMethods(s.f, m, in) {
				recordAt(target, stacks)
			}
			acc, aliases = lexRegSym{flags: lexNameUnnamed}, nil
		case "ldexternalmodulevar", "ldlocalmodulevar", "getmodulenamespace", "ldmodulenamespace":
			acc, aliases = lexRegSym{}, nil
			if name := s.module.opName(baseMnemonic(in.Insn.Mnemonic), s.f, m, in); lexSourceName(name) {
				acc = lexRegSym{name: name}
			}
		case "callruntime.ldlazymodulevar", "callruntime.wideldlazymodulevar",
			"callruntime.ldlazysendablemodulevar", "callruntime.wideldlazysendablemodulevar",
			"callruntime.ldsendableexternalmodulevar", "callruntime.wideldsendableexternalmodulevar",
			"callruntime.ldsendablelocalmodulevar", "callruntime.wideldsendablelocalmodulevar":
			acc, aliases = lexRegSym{}, nil
			if name := s.module.opName(baseMnemonic(in.Insn.Mnemonic), s.f, m, in); lexSourceName(name) {
				acc = lexRegSym{name: name}
			}
		case "tryldglobalbyname", "ldglobalvar":
			acc, aliases = lexRegSym{}, nil
			if name := stringOperand(s.f, m, in); lexSourceName(name) {
				acc = lexRegSym{name: name}
			}
		case "ldglobal":
			acc, aliases = lexRegSym{name: "globalThis"}, nil
		case "ldthis":
			acc, aliases = lexRegSym{name: "this"}, nil
		case "ldobjbyname":
			// A property loaded from a known object gives a usable provenance
			// hint for a captured value, but only when it does not replace a
			// stronger live name and only when the property name is a real
			// identifier. The weak flag keeps hole guards and declared names
			// ahead of this guess.
			obj := acc
			acc, aliases = lexRegSym{}, nil
			if obj.name != "" && obj.flags&lexNameGeneric == 0 {
				if name := stringOperand(s.f, m, in); lexSourceName(name) {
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
	if s.capturePending(pending) {
		changed = true
	}
	return changed
}

// lexRegValue resolves a register operand to the value name it carries. A
// register always has an identity of its own (a parameter or a local), which is
// used when neither a traced value nor unambiguous debug info names it.
func lexRegValue(m *abc.Method, rn *lexRegNames, regs map[uint32]lexRegSym, r uint32, pc int) lexRegSym {
	if sym, ok := regs[r]; ok && sym.name != "" {
		if sym.flags&lexNameGeneric == 0 {
			return sym
		}
		if name := rn.nameAt(r, pc); name != "" {
			return lexRegSym{name: name}
		}
		return sym
	}
	if name := rn.nameAt(r, pc); name != "" {
		return lexRegSym{name: name}
	}
	return lexRegSym{name: regName(m, r), flags: lexNameGeneric}
}

// lexLocalRange is one debug-info local binding, live over [start, end).
type lexLocalRange struct {
	name  string
	start uint32
	end   uint32
}

// lexRegNames maps registers to meaningful debug-info names. Debug registers
// are frame register numbers (v0.. and the argument registers after them), as
// verified against the compiled fixtures: the compiler copies arguments with
// mov vK, aK and the local table uses K, not a relative argument index.
type lexRegNames struct {
	params map[uint32]string
	locals map[uint32][]lexLocalRange
}

func buildLexRegNames(m *abc.Method) *lexRegNames {
	if m == nil || m.Code == nil || m.DebugInfo == nil {
		return nil
	}
	di := m.DebugInfo
	rn := &lexRegNames{}
	if params := m.ParamNames(); len(params) > 0 && len(params) == int(m.Code.NumArgs) {
		rn.params = make(map[uint32]string, len(params))
		for i, p := range params {
			if name := lexDebugName(p); name != "" {
				rn.params[m.Code.NumVRegs+uint32(i)] = name
			}
		}
	}
	if len(di.Locals) > 0 {
		rn.locals = make(map[uint32][]lexLocalRange, len(di.Locals))
		for _, lv := range di.Locals {
			if lv.Register < 0 {
				continue
			}
			name := lexDebugName(lv.Name)
			if name == "" {
				continue
			}
			r := uint32(lv.Register)
			rn.locals[r] = append(rn.locals[r], lexLocalRange{
				name:  name,
				start: lv.StartPC,
				end:   lv.EndPC,
			})
		}
	}
	if len(rn.params) == 0 && len(rn.locals) == 0 {
		return nil
	}
	return rn
}

// lexDebugName sanitizes one debug-info name and rejects names that cannot be
// emitted as a free binding.
func lexDebugName(raw string) string {
	if raw == "" {
		return ""
	}
	name := sanitizeMember(raw)
	if !lexUsableName(name) {
		return ""
	}
	return name
}

// nameAt returns the unambiguous debug name for register reg at pc. Entries
// with conflicting live names make the register ambiguous, and a local that
// disagrees with the parameter name makes it ambiguous as well.
func (rn *lexRegNames) nameAt(reg uint32, pc int) string {
	if rn == nil {
		return ""
	}
	param := rn.params[reg]
	local := ""
	ambiguous := false
	if ranges := rn.locals[reg]; len(ranges) > 0 {
		p := uint32(pc)
		for _, rg := range ranges {
			if p < rg.start || (rg.end != 0 && p >= rg.end) {
				continue
			}
			if local != "" && local != rg.name {
				ambiguous = true
				break
			}
			local = rg.name
		}
	}
	if ambiguous {
		return ""
	}
	if local != "" && param != "" && local != param {
		return ""
	}
	if local != "" {
		return local
	}
	return param
}

// lexFrame is one simulated lexical environment. Names declared by a
// scope-names array or inherited from the environment a method closes over are
// binding names, so a store never renames them. A name carried by a store is
// used until a different name is stored into the same slot, which makes the
// slot ambiguous and leaves it unnamed.
type lexFrame struct {
	syms     map[int]lexRegSym
	declared map[int]bool
	bad      map[int]bool
	seen     map[int]bool
}

func lexFrameOf(names map[int]string) *lexFrame {
	return lexFrameFromChain(names, nil, nil)
}

func lexFrameFromChain(names map[int]string, flags map[int]lexNameFlag, seen map[int]bool) *lexFrame {
	fr := &lexFrame{}
	if len(names) == 0 && len(seen) == 0 {
		return fr
	}
	if len(names) > 0 {
		fr.syms = make(map[int]lexRegSym, len(names))
		fr.declared = make(map[int]bool, len(names))
		for slot, name := range names {
			var f lexNameFlag
			if flags != nil {
				f = flags[slot]
			}
			fr.syms[slot] = lexRegSym{name: name, flags: f}
			fr.declared[slot] = true
		}
	}
	if len(seen) > 0 {
		fr.seen = make(map[int]bool, len(seen))
		for slot := range seen {
			fr.seen[slot] = true
		}
	}
	return fr
}

func (fr *lexFrame) slot(idx int) string {
	if fr.bad[idx] {
		return ""
	}
	return fr.syms[idx].name
}

func (fr *lexFrame) markSeen(idx int) {
	if fr.seen == nil {
		fr.seen = map[int]bool{}
	}
	fr.seen[idx] = true
}

func (fr *lexFrame) store(idx int, sym lexRegSym) {
	if fr.declared[idx] {
		return
	}
	if fr.bad[idx] {
		fr.markSeen(idx)
		return
	}
	name := sym.name
	if name == "" {
		if sym.flags&lexNameUnnamed != 0 {
			fr.markSeen(idx)
		}
		return
	}
	fr.markSeen(idx)
	if fr.syms == nil {
		fr.syms = map[int]lexRegSym{}
	}
	prev, ok := fr.syms[idx]
	if !ok {
		fr.syms[idx] = sym
		return
	}
	if prev.name == name {
		if lexNameRank(sym.flags) > lexNameRank(prev.flags) {
			fr.syms[idx] = sym
		}
		return
	}
	// A super call initializes the receiver after the defining method has
	// carried it in an argument register; once this is stored it names
	// the binding, not a conflicting variable.
	if name == "this" {
		fr.syms[idx] = lexRegSym{name: name}
		return
	}
	if prev.name == "this" {
		return
	}
	prevRank, newRank := lexNameRank(prev.flags), lexNameRank(sym.flags)
	// A source-level name (debug local, module binding, function or class
	// name) is better provenance than a property guess or a fallback register
	// name, and a later weaker store does not invalidate it.
	if newRank > prevRank {
		fr.syms[idx] = sym
		return
	}
	if prevRank > newRank {
		return
	}
	if prevRank == 1 {
		// Different temporary registers can feed one lexical slot over its
		// lifetime. Keep the first deterministic fallback origin instead of
		// discarding the slot; the resolver emits it as a safe alias.
		return
	}
	if fr.bad == nil {
		fr.bad = map[int]bool{}
	}
	fr.bad[idx] = true
	delete(fr.syms, idx)
}

func (fr *lexFrame) snapshot() (map[int]string, map[int]lexNameFlag, map[int]bool) {
	if len(fr.syms) == 0 && len(fr.seen) == 0 {
		return nil, nil, nil
	}
	names := make(map[int]string, len(fr.syms))
	var flags map[int]lexNameFlag
	for slot, sym := range fr.syms {
		names[slot] = sym.name
		if sym.flags != 0 {
			if flags == nil {
				flags = map[int]lexNameFlag{}
			}
			flags[slot] = sym.flags
		}
	}
	var seen map[int]bool
	if len(fr.seen) > 0 {
		seen = make(map[int]bool, len(fr.seen))
		for slot := range fr.seen {
			seen[slot] = true
		}
	}
	return names, flags, seen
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
		var flags map[int]lexNameFlag
		if level < len(chain.flags) {
			flags = chain.flags[level]
		}
		var seen map[int]bool
		if level < len(chain.seen) {
			seen = chain.seen[level]
		}
		stack[depth-1-level] = lexFrameFromChain(chain.levels[level], flags, seen)
	}
	return stack
}

// captureChain snapshots the environment stack at a function definition. Level
// 0 is the innermost frame, which is the environment the target method sees at
// level 0 when it starts. Chains are cut at maxLexCaptureDepth so repeated or
// cyclic definitions cannot grow them without bound.
func captureChain(stack []*lexFrame) *lexCaptureChain {
	depth := min(len(stack), maxLexCaptureDepth)
	chain := &lexCaptureChain{
		levels: make([]map[int]string, depth),
		flags:  make([]map[int]lexNameFlag, depth),
		seen:   make([]map[int]bool, depth),
	}
	for level := range depth {
		chain.levels[level], chain.flags[level], chain.seen[level] = stack[len(stack)-1-level].snapshot()
	}
	return chain
}

func cloneLexFrame(frame map[int]string) map[int]string {
	out := make(map[int]string, len(frame))
	maps.Copy(out, frame)
	return out
}

// recordCaptureChain merges one observation of a method's captured
// environments. Observations that disagree about a slot leave it unresolved.
func recordCaptureChain(graph *closureGraph, conflicts map[uint32]map[lexSlotKey]bool, id uint32, chain *lexCaptureChain) bool {
	cur := graph.captures[id]
	if cur == nil {
		graph.captures[id] = chain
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
	for len(cur.flags) < len(cur.levels) {
		cur.flags = append(cur.flags, nil)
	}
	for len(cur.seen) < len(cur.levels) {
		cur.seen = append(cur.seen, nil)
	}
	bad := conflicts[id]
	for level, frame := range chain.levels {
		if level >= len(cur.levels) {
			break
		}
		var newFlags map[int]lexNameFlag
		if level < len(chain.flags) {
			newFlags = chain.flags[level]
		}
		for slot, name := range frame {
			k := lexSlotKey{level: level, slot: slot}
			if bad[k] {
				continue
			}
			var nf lexNameFlag
			if newFlags != nil {
				nf = newFlags[slot]
			}
			prev, ok := cur.levels[level][slot]
			if ok && prev != name {
				cf := cur.flagsAt(level, slot)
				prevRank, newRank := lexNameRank(cf), lexNameRank(nf)
				if newRank > prevRank {
					cur.levels[level][slot] = name
					if nf != 0 {
						if cur.flags[level] == nil {
							cur.flags[level] = map[int]lexNameFlag{}
						}
						cur.flags[level][slot] = nf
					} else if level < len(cur.flags) {
						delete(cur.flags[level], slot)
					}
					changed = true
					continue
				}
				if prevRank > newRank {
					continue
				}
				if prevRank == 1 {
					// Two temporary register origins for the same slot. Keep
					// the recorded fallback name; the resolver aliases it.
					continue
				}
				if bad == nil {
					bad = map[lexSlotKey]bool{}
					conflicts[id] = bad
				}
				bad[k] = true
				delete(cur.levels[level], slot)
				if level < len(cur.flags) {
					delete(cur.flags[level], slot)
				}
				changed = true
				continue
			}
			if !ok {
				if cur.levels[level] == nil {
					cur.levels[level] = map[int]string{}
				}
				cur.levels[level][slot] = name
				if nf != 0 {
					if cur.flags[level] == nil {
						cur.flags[level] = map[int]lexNameFlag{}
					}
					cur.flags[level][slot] = nf
				}
				changed = true
				continue
			}
			cf := cur.flagsAt(level, slot)
			if lexNameRank(nf) > lexNameRank(cf) {
				if cur.flags[level] == nil {
					cur.flags[level] = map[int]lexNameFlag{}
				}
				cur.flags[level][slot] = nf
				changed = true
			}
		}
		var seen map[int]bool
		if level < len(chain.seen) {
			seen = chain.seen[level]
		}
		for slot := range seen {
			if cur.seen[level] == nil {
				cur.seen[level] = map[int]bool{}
			}
			if !cur.seen[level][slot] {
				cur.seen[level][slot] = true
				changed = true
			}
		}
	}
	return changed
}

// literalMethods returns the methods referenced by an instruction's literal
// array (class methods, object literal methods, array elements). The array
// mixes field names and method entries; only method-valued literals resolve to
// methods.
func literalMethods(f *abc.File, m *abc.Method, in *isa.Inst) []*abc.Method {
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
	if err != nil {
		return nil
	}
	var out []*abc.Method
	for _, v := range vals {
		switch v.Tag {
		case abc.LitMethod, abc.LitGenerator, abc.LitAsyncGen, abc.LitGetter, abc.LitSetter:
			if target := f.MethodAt(uint32(v.U)); target != nil {
				out = append(out, target)
			}
		}
	}
	return out
}

// lexMethodName extracts a source-level function or class name from a target
// method name. Anonymous method names carry synthetic suffixes such as an empty
// component or "^1"; those return empty so the caller does not invent a name.
func lexMethodName(raw string) string {
	name := raw
	if i := strings.LastIndexAny(name, "#<>="); i >= 0 {
		name = name[i+1:]
	}
	if name == "" {
		return ""
	}
	switch name[0] {
	case '^', '(', '@':
		return ""
	}
	if name[0] >= '0' && name[0] <= '9' {
		return ""
	}
	name = sanitizeMember(name)
	if !lexSourceName(name) || name == "$" {
		return ""
	}
	// Reject sanitized placeholder names made only of underscores/digits.
	placeholder := true
	for _, r := range name {
		if r != '_' && !(r >= '0' && r <= '9') {
			placeholder = false
			break
		}
	}
	if placeholder {
		return ""
	}
	return name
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

// lexModuleSymbols resolves module operands of one class to stable local names.
// Only names present in the module record are returned; unknown slots stay
// empty so the capture slot stays explicit.
type lexModuleSymbols struct {
	md *abc.ModuleData
}

func newLexModuleSymbols(f *abc.File, c *abc.Class) *lexModuleSymbols {
	if f == nil || c == nil {
		return &lexModuleSymbols{}
	}
	return &lexModuleSymbols{md: f.ModuleDataForClass(c)}
}

// opName resolves a module operand opcode to its local binding name.
func (ms *lexModuleSymbols) opName(mnemonic string, f *abc.File, m *abc.Method, in *isa.Inst) string {
	if ms == nil || ms.md == nil {
		return ""
	}
	switch mnemonic {
	case "ldexternalmodulevar", "callruntime.ldsendableexternalmodulevar",
		"callruntime.wideldsendableexternalmodulevar",
		"callruntime.ldlazymodulevar", "callruntime.wideldlazymodulevar",
		"callruntime.ldlazysendablemodulevar", "callruntime.wideldlazysendablemodulevar":
		return ms.importName(firstImm(in))
	case "ldlocalmodulevar", "callruntime.ldsendablelocalmodulevar",
		"callruntime.wideldsendablelocalmodulevar":
		return ms.localName(firstImm(in))
	case "getmodulenamespace", "ldmodulenamespace":
		return ms.namespaceName(f, m, in)
	}
	return ""
}

func (ms *lexModuleSymbols) importName(idx uint64) string {
	if ms == nil || ms.md == nil || idx >= uint64(len(ms.md.Imports)) {
		return ""
	}
	name := ms.md.Imports[idx].LocalName
	if !lexSourceName(name) {
		return ""
	}
	return name
}

func (ms *lexModuleSymbols) localName(idx uint64) string {
	if ms == nil || ms.md == nil || idx >= uint64(len(ms.md.Exports)) {
		return ""
	}
	ex := ms.md.Exports[idx]
	name := ex.LocalName
	if name == "" {
		name = ex.ExportName
	}
	if !lexSourceName(name) {
		return ""
	}
	return name
}

// namespaceName resolves getmodulenamespace for both the indexed current
// encoding and the string-named deprecated encoding. Conflicting candidates
// leave the slot unresolved.
func (ms *lexModuleSymbols) namespaceName(f *abc.File, m *abc.Method, in *isa.Inst) string {
	if ms == nil || ms.md == nil {
		return ""
	}
	if req := stringOperand(f, m, in); req != "" {
		req = abc.NormalizeModuleRequest(req)
		found := ""
		for _, imp := range ms.md.Imports {
			if !imp.Namespace || imp.Request != req || !lexSourceName(imp.LocalName) {
				continue
			}
			if found != "" && found != imp.LocalName {
				return ""
			}
			found = imp.LocalName
		}
		return found
	}
	idx := firstImm(in)
	byOrder := ""
	n := uint64(0)
	for _, imp := range ms.md.Imports {
		if !imp.Namespace {
			continue
		}
		if n == idx {
			if lexSourceName(imp.LocalName) {
				byOrder = imp.LocalName
			}
			break
		}
		n++
	}
	byRequest := ""
	if idx < uint64(len(ms.md.Requests)) {
		for _, imp := range ms.md.Imports {
			if !imp.Namespace || uint64(imp.RequestIndex) != idx || !lexSourceName(imp.LocalName) {
				continue
			}
			if byRequest != "" && byRequest != imp.LocalName {
				return ""
			}
			byRequest = imp.LocalName
		}
	}
	if byOrder != "" && byRequest != "" && byOrder != byRequest {
		return ""
	}
	if byOrder != "" {
		return byOrder
	}
	return byRequest
}
