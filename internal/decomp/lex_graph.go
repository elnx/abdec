package decomp

import (
	"maps"
	"runtime"
	"slices"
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
	levels  []map[int]string
	flags   []map[int]lexNameFlag
	seen    []map[int]bool
	origins []lexFrameOrigin
}

// lexFrameOrigin identifies the method and newlexenv offset that created one
// simulated lexical environment. It lets guard names observed by a nested
// closure propagate back to the defining method's own slots and arguments.
type lexFrameOrigin struct {
	method uint32
	off    int
	// env is the origin frame's own-environment stack index within its
	// defining method (0 for the outermost own frame). It lets captured reads
	// name the same cell the defining method renders.
	env   int
	valid bool
}

// lexSlotRef identifies a lexical slot by its defining frame rather than by
// the relative level used at a read site.
type lexSlotRef struct {
	method uint32
	off    int
	slot   int
}

// lexOwnSlotKey identifies a slot of one method-owned lexical environment.
type lexOwnSlotKey struct {
	method uint32
	off    int
	slot   int
}

// lexSlotNameInfo is the merged provenance of one method-owned environment
// slot. bad marks conflicting evidence and keeps the slot unresolved.
type lexSlotNameInfo struct {
	name  string
	flags lexNameFlag
	seen  bool
	bad   bool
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
	// lexNameGuard marks a lexical slot name asserted by a compiler hole
	// guard (`throw.undefinedifholewithname` after loading the slot). Guards
	// name the slot variable itself, so they outrank names carried by values
	// stored into the slot later.
	lexNameGuard
)

// lexNameRank orders provenance strength: a declared/named source origin beats
// a property-derived guess, which beats a fallback register name.
func lexNameRank(flags lexNameFlag) int {
	switch {
	case flags&lexNameGuard != 0:
		return 4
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
	captures         map[uint32]*lexCaptureChain
	captureReads     map[uint32]map[lexOwnSlotKey]bool
	ownSlots         map[lexOwnSlotKey]lexSlotNameInfo
	moduleCells      map[lexOwnSlotKey]bool
	capturedSlots    map[lexOwnSlotKey]bool
	writtenSlots     map[lexOwnSlotKey]bool
	slotArgs         map[lexOwnSlotKey]int
	slotArgBad       map[lexOwnSlotKey]bool
	argNames         map[uint32]map[int]string
	hasCapturedLocal map[uint32]bool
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

// methodClosureGraph returns the shared class closure graph for one method.
func methodClosureGraph(f *abc.File, m *abc.Method) *closureGraph {
	if f == nil || m == nil {
		return nil
	}
	c := f.ClassAt(m.ClassID)
	if c == nil {
		return nil
	}
	v, _ := classGraphCache.LoadOrStore(c, &classGraphEntry{})
	e := v.(*classGraphEntry)
	e.once.Do(func() {
		e.graph = buildClosureGraph(f, c)
	})
	return e.graph
}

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
	f          *abc.File
	members    map[uint32]bool
	graph      *closureGraph
	module     *lexModuleSymbols
	conflicts  map[uint32]map[lexSlotKey]bool
	reads      map[uint32]map[lexOwnSlotKey]bool
	slotNames  map[lexOwnSlotKey]lexSlotNameInfo
	slotArgs   map[lexOwnSlotKey]int
	slotArgBad map[lexOwnSlotKey]bool
	captured   map[lexOwnSlotKey]bool
	written    map[lexOwnSlotKey]bool
	byMethod   map[uint32]*abc.Method
	// nsNames maps a namespace installer method to the class/namespace binding
	// its single argument carries. nsSlots records the environment slots that
	// stored that argument so capture chains resolve to the binding name.
	nsNames map[uint32]string
	nsSlots map[lexOwnSlotKey]bool
	// baseCaptures/baseSlotNames expose state committed by earlier definition
	// levels when scanMethod runs in a worker-local fork.
	baseCaptures  map[uint32]*lexCaptureChain
	baseSlotNames map[lexOwnSlotKey]lexSlotNameInfo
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
	graph := &closureGraph{
		captures:      map[uint32]*lexCaptureChain{},
		ownSlots:      map[lexOwnSlotKey]lexSlotNameInfo{},
		capturedSlots: map[lexOwnSlotKey]bool{},
		slotArgs:      map[lexOwnSlotKey]int{},
		slotArgBad:    map[lexOwnSlotKey]bool{},
		argNames:      map[uint32]map[int]string{},
	}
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
		insts := decodedInsts(m)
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
	var levels [][]*lexMethodCode
	var visit func(*lexMethodCode, int)
	visit = func(dm *lexMethodCode, depth int) {
		if state[dm.m.ID] == 2 {
			return
		}
		if state[dm.m.ID] == 1 {
			cyclic = true
			return
		}
		state[dm.m.ID] = 1
		order = append(order, dm)
		if depth >= len(levels) {
			levels = append(levels, make([][]*lexMethodCode, depth-len(levels)+1)...)
		}
		levels[depth] = append(levels[depth], dm)
		for _, id := range dm.targets {
			if t := byID[id]; t != nil {
				visit(t, depth+1)
			}
		}
		state[dm.m.ID] = 2
	}
	for _, dm := range methods {
		if definers[dm.m.ID] == 0 {
			visit(dm, 0)
		}
	}
	for _, dm := range methods {
		visit(dm, 0)
	}
	passes := 1
	if cyclic || multiDefiner {
		passes = maxLexCapturePasses
	}
	parallelLevels := passes == 1 && !cyclic && !multiDefiner
	byMethod := make(map[uint32]*abc.Method, len(c.Methods))
	for _, m := range c.Methods {
		byMethod[m.ID] = m
	}
	scan := &lexScan{
		f:          f,
		members:    members,
		graph:      graph,
		module:     newLexModuleSymbols(f, c),
		conflicts:  map[uint32]map[lexSlotKey]bool{},
		reads:      map[uint32]map[lexOwnSlotKey]bool{},
		slotNames:  map[lexOwnSlotKey]lexSlotNameInfo{},
		slotArgs:   map[lexOwnSlotKey]int{},
		slotArgBad: map[lexOwnSlotKey]bool{},
		captured:   map[lexOwnSlotKey]bool{},
		byMethod:   byMethod,
		written:    map[lexOwnSlotKey]bool{},
		nsNames:    lexNamespaceInstallerNames(c),
		nsSlots:    map[lexOwnSlotKey]bool{},
	}
	if parallelLevels {
		for _, batch := range levels {
			scan.scanLevel(batch)
		}
	} else {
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
	scan.applyNamespaceCaptures()
	graph.ownSlots = scan.slotNames
	graph.captureReads = scan.reads
	graph.capturedSlots = scan.captured
	graph.writtenSlots = scan.written
	graph.slotArgs = scan.slotArgs
	graph.slotArgBad = scan.slotArgBad
	graph.propagateOwnSlots()
	graph.resolveModuleLexCells(f, c)
	graph.deriveArgNames(byMethod)
	graph.hasCapturedLocal = map[uint32]bool{}
	for key := range graph.capturedSlots {
		m := byMethod[key.method]
		if m == nil || m.Code == nil {
			continue
		}
		info, ok := graph.ownSlots[key]
		if !ok || info.bad || info.name == "" {
			continue
		}
		if info.flags&lexNameGeneric != 0 || strings.HasPrefix(info.name, "$") {
			continue
		}
		hidden := hiddenArgCount(m, int(m.Code.NumArgs))
		if arg, ok := graph.slotArgs[key]; ok && !graph.slotArgBad[key] {
			if arg < hidden {
				continue
			}
			if argName, ok := graph.argNameFor(m.ID, arg); ok && argName == info.name {
				continue
			}
		}
		graph.hasCapturedLocal[key.method] = true
	}
	return graph
}

// lexRegSym is a value name carried by a register or by the accumulator.
// flags records whether the name is only a fallback register origin or a weak
// property-derived hint; a live debug-info name may replace a generic one.
type lexRegSym struct {
	name   string
	flags  lexNameFlag
	argIdx int
	hasArg bool
	origin *lexSlotRef
	// anon identifies an unnamed allocated value so a store into a lexical
	// slot can be linked to a later installer call consuming that slot.
	anon uint64
	// nsInstaller names the enum/namespace installer carried by this value.
	nsInstaller string
}

// lexPendingCapture is one method definition observed during a scan. The
// environment frames are kept by reference so stores later in the defining
// method are visible to closures created before those stores.
type lexPendingCapture struct {
	id    uint32
	stack []*lexFrame
}

// observeSlotName merges one recovered slot name observation. Conflicting
// strong names make the slot ambiguous and leave it unnamed.
func (s *lexScan) observeSlotName(key lexOwnSlotKey, name string, flags lexNameFlag, seen bool) {
	if name == "" && !seen {
		return
	}
	info := s.slotNames[key]
	if seen {
		info.seen = true
	}
	if name != "" {
		switch {
		case info.bad:
		case info.name == "":
			info.name, info.flags = name, flags
		case info.name == name:
			if lexNameRank(flags) > lexNameRank(info.flags) {
				info.flags = flags
			}
		case lexNameRank(flags) > lexNameRank(info.flags):
			info.name, info.flags = name, flags
		case lexNameRank(flags) == lexNameRank(info.flags) && lexNameRank(flags) != 1:
			// Declared names, guards and debug locals disagree.
			info.bad = true
			info.name = ""
			info.flags = 0
		}
	}
	s.slotNames[key] = info
}

// observeArg records one argument-register initialization of a frame slot.
func (s *lexScan) observeArg(key lexOwnSlotKey, arg int, bad bool) {
	if bad {
		s.slotArgBad[key] = true
		delete(s.slotArgs, key)
		return
	}
	if s.slotArgBad[key] {
		return
	}
	if prev, ok := s.slotArgs[key]; ok && prev != arg {
		s.slotArgBad[key] = true
		delete(s.slotArgs, key)
		return
	}
	s.slotArgs[key] = arg
}

// observeFrame merges the final simulated state of one own environment frame.
func (s *lexScan) observeFrame(off int, fr *lexFrame) {
	if fr == nil || !fr.originValid {
		return
	}
	for slot, sym := range fr.syms {
		if fr.bad[slot] {
			continue
		}
		key := lexOwnSlotKey{method: fr.owner, off: off, slot: slot}
		s.observeSlotName(key, sym.name, sym.flags, true)
	}
	for slot := range fr.seen {
		key := lexOwnSlotKey{method: fr.owner, off: off, slot: slot}
		s.observeSlotName(key, "", 0, true)
	}
	for slot, arg := range fr.argIdx {
		key := lexOwnSlotKey{method: fr.owner, off: off, slot: slot}
		s.observeArg(key, arg, false)
	}
	for slot := range fr.argBad {
		key := lexOwnSlotKey{method: fr.owner, off: off, slot: slot}
		s.observeArg(key, 0, true)
	}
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
	stack := make([]int, 0, 16)
	mark := func(idx int) {
		if idx >= 0 && idx < len(insts) && !reach[idx] {
			reach[idx] = true
			stack = append(stack, idx)
		}
	}
	mark(0)
	for len(stack) > 0 {
		i := stack[len(stack)-1]
		stack = stack[:len(stack)-1]
		in := &insts[i]
		if in.Insn == nil {
			mark(i + 1)
			continue
		}
		mn := baseMnemonic(in.Insn.Mnemonic)
		if in.Insn.Jump {
			if t := findInstIndex(insts, in.Target); t >= 0 {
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
	var base []*lexFrame
	baseReady := false
	getBase := func() []*lexFrame {
		if !baseReady {
			captures := s.graph.captures
			if s.baseCaptures != nil {
				captures = s.baseCaptures
			}
			base = captureStack(captures[m.ID])
			baseReady = true
		}
		return base
	}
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
		var stateCount int
		if dm.flow != nil {
			stateCount = dm.flow.stateCount(i)
			if stateCount == 0 {
				return nil, false
			}
		} else {
			if dm.reachable != nil && !dm.reachable[i] {
				return nil, false
			}
			stateCount = 1
		}
		baseStack := getBase()
		out := make([][]*lexFrame, 0, stateCount)
		for si := range stateCount {
			var state lexEnvState
			if dm.flow != nil {
				state = dm.flow.stateAt(i, si)
			}
			stack := make([]*lexFrame, 0, len(baseStack)+len(state))
			stack = append(stack, baseStack...)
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
	// Register value names are only valid along straight-line fallthrough.
	// Linear instruction layout interleaves early-return arms and unconditional
	// jumps, so carrying a register name past a transfer terminator would let an
	// unrelated branch's value rename a lexical slot. Reset tracked register
	// names after those transfers (but not at ordinary conditional join targets,
	// where caller values and anonymous cells remain live). Argument and debug
	// fallbacks remain available.
	blockStarts := map[int]bool{0: true}
	for i := range insts {
		in := &insts[i]
		if in.Insn == nil {
			continue
		}
		transfer := (in.Insn.Jump && !in.Insn.Cond) ||
			isReturn(baseMnemonic(in.Insn.Mnemonic)) ||
			baseMnemonic(in.Insn.Mnemonic) == "throw" ||
			baseMnemonic(in.Insn.Mnemonic) == "rethrow"
		if transfer && i+1 < len(insts) {
			blockStarts[insts[i+1].Offset] = true
		}
	}
	regs := map[uint32]lexRegSym{}
	var acc lexRegSym
	var aliases []uint32
	changed := false
	var pending []lexPendingCapture
	anonSeq := uint64(0)
	anonSlots := map[uint64][]lexOwnSlotKey{}
	nextAnon := func() uint64 {
		anonSeq++
		return anonSeq
	}
	addAnonSlot := func(id uint64, key lexOwnSlotKey) {
		if id == 0 {
			return
		}
		if slices.Contains(anonSlots[id], key) {
			return
		}
		anonSlots[id] = append(anonSlots[id], key)
	}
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
	anyStateValid := func(i int) bool {
		if dm.flow == nil {
			return dm.reachable == nil || dm.reachable[i]
		}
		n := dm.flow.stateCount(i)
		for si := range n {
			ok := true
			for _, off := range dm.flow.stateAt(i, si) {
				if frames[off] == nil {
					ok = false
					break
				}
			}
			if ok {
				return true
			}
		}
		return false
	}
	for i := range insts {
		in := &insts[i]
		if in.Insn == nil {
			continue
		}
		if !anyStateValid(i) {
			continue
		}
		mn := baseMnemonic(in.Insn.Mnemonic)
		var stacks [][]*lexFrame
		needStacks := false
		var defTarget *abc.Method
		var litTargets []*abc.Method
		switch mn {
		case "ldlexvar", "stlexvar":
			needStacks = true
		case "newlexenv", "newlexenvwithname":
			needStacks = true
		case "definefunc", "definemethod", "defineclasswithbuffer":
			defTarget = definedMethod(s.f, m, in)
			if defTarget != nil && s.members[defTarget.ID] {
				needStacks = true
			}
			if mn == "defineclasswithbuffer" {
				litTargets = literalMethods(s.f, m, in)
				for _, target := range litTargets {
					if target != nil && s.members[target.ID] {
						needStacks = true
					}
				}
			}
		case "createobjectwithbuffer", "createarraywithbuffer":
			litTargets = literalMethods(s.f, m, in)
			for _, target := range litTargets {
				if target != nil && s.members[target.ID] {
					needStacks = true
				}
			}
		}
		if needStacks {
			var ok bool
			stacks, ok = stacksAt(i)
			if !ok {
				continue
			}
		}
		// Catch handlers start with the thrown value in the accumulator and
		// fresh temporary registers; resetting here avoids naming handler
		// bindings after values left over from the protected block.
		if blockStarts[in.Offset] {
			regs = map[uint32]lexRegSym{}
			acc = lexRegSym{flags: lexNameUnnamed}
			aliases = nil
		}
		if dm.flow != nil && handlerRoots[in.Offset] && (dm.reachable == nil || !dm.reachable[i]) {
			regs = map[uint32]lexRegSym{}
			acc = lexRegSym{flags: lexNameUnnamed}
			aliases = nil
		}
		switch mn {
		case "newlexenv":
			if frames[in.Offset] == nil {
				fr := &lexFrame{owner: m.ID, off: in.Offset, env: -1, originValid: true}
				fr.env = lexFrameEnvIndex(stacks, len(getBase()))
				frames[in.Offset] = fr
			}
			acc, aliases = lexRegSym{}, nil
		case "newlexenvwithname":
			if frames[in.Offset] == nil {
				fr := lexFrameOf(lexEnvNamesFor(s.f, m, in))
				fr.owner, fr.off, fr.originValid = m.ID, in.Offset, true
				fr.env = lexFrameEnvIndex(stacks, len(getBase()))
				frames[in.Offset] = fr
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
				if acc.name == "" && acc.origin == nil && !acc.hasArg && acc.anon == 0 && acc.nsInstaller == "" {
					delete(regs, rs[0])
				} else {
					regs[rs[0]] = acc
				}
				aliases = append(aliases, rs[0])
			}
		case "mov":
			if rs := regsOf(in); len(rs) >= 2 {
				sym := lexRegValue(m, dm.regs, regs, rs[1], in.Offset)
				if sym.name == "" && sym.origin == nil && !sym.hasArg && sym.anon == 0 && sym.nsInstaller == "" {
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
				var nameFlags lexNameFlag
				agree := true
				var ref *lexSlotRef
				refAgree := true
				for _, stack := range stacks {
					idx := len(stack) - 1 - level
					if idx < 0 || idx >= len(stack) {
						agree = false
						refAgree = false
						break
					}
					fr := stack[idx]
					n := fr.slot(slot)
					if n == "" || (name != "" && name != n) {
						agree = false
					} else {
						name = n
						nameFlags |= fr.syms[slot].flags
					}
					if !fr.originValid {
						refAgree = false
					} else {
						cand := lexSlotRef{method: fr.owner, off: fr.off, slot: slot}
						if ref == nil {
							cp := cand
							ref = &cp
						} else if *ref != cand {
							refAgree = false
						}
					}
				}
				if !agree {
					name = ""
					nameFlags = 0
				}
				if !refAgree {
					ref = nil
				}
				if ref != nil && ref.method != m.ID {
					key := lexOwnSlotKey{method: ref.method, off: ref.off, slot: ref.slot}
					s.captured[key] = true
					if s.reads[m.ID] == nil {
						s.reads[m.ID] = map[lexOwnSlotKey]bool{}
					}
					s.reads[m.ID][key] = true
				}
				if name != "" || ref != nil {
					acc = lexRegSym{name: name, flags: nameFlags, origin: ref}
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
					fr := stack[idx]
					if fr.originValid {
						key := lexOwnSlotKey{method: fr.owner, off: fr.off, slot: slot}
						if fr.owner != m.ID {
							s.written[key] = true
						}
						if value.anon != 0 {
							addAnonSlot(value.anon, key)
						}
						if s.isNamespaceInstallerArg(m, value) {
							s.nsSlots[key] = true
						}
						// A store writes a value into an existing variable slot; it
						// does not rename the variable. When the slot's variable name
						// is already known with stronger provenance (for example a
						// hole guard or declared scope name), keep that name instead
						// of treating the stored value's name as a conflicting slot
						// name, while preserving argument provenance on the value.
						info, ok := s.slotNames[key]
						if !ok && s.baseSlotNames != nil {
							info, ok = s.baseSlotNames[key]
						}
						if ok && !info.bad && info.name != "" &&
							lexNameRank(info.flags) > lexNameRank(value.flags) {
							value.name = info.name
							value.flags = info.flags
						}
					}
					fr.store(slot, value)
				}
			}
		case "throw.undefinedifholewithname":
			name := stringOperand(s.f, m, in)
			if !lexSourceName(name) {
				break
			}
			if origin := acc.origin; origin != nil {
				key := lexOwnSlotKey{method: origin.method, off: origin.off, slot: origin.slot}
				s.observeSlotName(key, name, lexNameGuard, true)
				if origin.method != m.ID {
					s.captured[key] = true
				}
			}
			acc = lexRegSym{name: name}
			for _, r := range aliases {
				regs[r] = acc
			}
		case "callarg0", "callarg1", "callarg2", "callarg3",
			"callargs0", "callargs1", "callargs2", "callargs3":
			if acc.nsInstaller != "" {
				if rs := regsOf(in); len(rs) == 1 {
					if sym, ok := regs[rs[0]]; ok && sym.anon != 0 {
						keys := anonSlots[sym.anon]
						if len(keys) == 1 {
							s.observeSlotName(keys[0], acc.nsInstaller, 0, true)
						}
					}
				}
			}
			acc, aliases = lexRegSym{flags: lexNameUnnamed, anon: nextAnon()}, nil
		case "definefunc", "definemethod":
			acc, aliases = lexRegSym{}, nil
			if target := defTarget; target != nil {
				recordAt(target, stacks)
				if name := lexMethodName(target.Name); name != "" {
					acc = lexRegSym{name: name, nsInstaller: s.namespaceInstallerName(target)}
				} else {
					acc = lexRegSym{flags: lexNameUnnamed, anon: nextAnon()}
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
			if target := defTarget; target != nil {
				recordAt(target, stacks)
				if name := lexMethodName(target.Name); name != "" {
					acc = lexRegSym{name: name}
				} else {
					acc = lexRegSym{flags: lexNameUnnamed}
				}
			}
			for _, target := range litTargets {
				recordAt(target, stacks)
			}
		case "createobjectwithbuffer", "createarraywithbuffer":
			// Literal objects and arrays can embed methods; those methods
			// close over the environment active at creation time.
			for _, target := range litTargets {
				recordAt(target, stacks)
			}
			acc, aliases = lexRegSym{flags: lexNameUnnamed, anon: nextAnon()}, nil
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
				acc, aliases = lexRegSym{flags: lexNameUnnamed, anon: nextAnon()}, nil
			}
		}
	}
	for off, fr := range frames {
		s.observeFrame(off, fr)
	}
	if s.capturePending(pending) {
		changed = true
	}
	return changed
}

// fork returns a worker-local scan state for one definition level. Committed
// state from earlier levels is read through baseCaptures/baseSlotNames; every
// own-slot, capture-read and capture-chain result is buffered locally and
// merged after the batch completes.
func (s *lexScan) fork() *lexScan {
	baseCaptures := s.graph.captures
	if s.baseCaptures != nil {
		baseCaptures = s.baseCaptures
	}
	baseSlotNames := s.slotNames
	if s.baseSlotNames != nil {
		baseSlotNames = s.baseSlotNames
	}
	return &lexScan{
		f:             s.f,
		members:       s.members,
		graph:         &closureGraph{captures: map[uint32]*lexCaptureChain{}},
		module:        s.module,
		conflicts:     map[uint32]map[lexSlotKey]bool{},
		reads:         map[uint32]map[lexOwnSlotKey]bool{},
		slotNames:     map[lexOwnSlotKey]lexSlotNameInfo{},
		slotArgs:      map[lexOwnSlotKey]int{},
		slotArgBad:    map[lexOwnSlotKey]bool{},
		captured:      map[lexOwnSlotKey]bool{},
		byMethod:      s.byMethod,
		written:       map[lexOwnSlotKey]bool{},
		nsNames:       s.nsNames,
		nsSlots:       map[lexOwnSlotKey]bool{},
		baseCaptures:  baseCaptures,
		baseSlotNames: baseSlotNames,
	}
}

func (s *lexScan) merge(local *lexScan) {
	if s == nil || local == nil {
		return
	}
	for id, chain := range local.graph.captures {
		if cur := s.graph.captures[id]; cur == nil {
			s.graph.captures[id] = chain
		} else {
			recordCaptureChain(s.graph, s.conflicts, id, chain)
		}
	}
	for id, bad := range local.conflicts {
		dst := s.conflicts[id]
		if dst == nil {
			dst = map[lexSlotKey]bool{}
			s.conflicts[id] = dst
		}
		for k := range bad {
			dst[k] = true
		}
	}
	maps.Copy(s.slotNames, local.slotNames)
	for key := range local.slotArgBad {
		s.slotArgBad[key] = true
		delete(s.slotArgs, key)
	}
	for key, arg := range local.slotArgs {
		if s.slotArgBad[key] {
			continue
		}
		if prev, ok := s.slotArgs[key]; ok && prev != arg {
			s.slotArgBad[key] = true
			delete(s.slotArgs, key)
			continue
		}
		s.slotArgs[key] = arg
	}
	for key := range local.captured {
		s.captured[key] = true
	}
	for key := range local.written {
		s.written[key] = true
	}
	for key := range local.nsSlots {
		s.nsSlots[key] = true
	}
	for id, reads := range local.reads {
		dst := s.reads[id]
		if dst == nil {
			dst = map[lexOwnSlotKey]bool{}
			s.reads[id] = dst
		}
		for key := range reads {
			dst[key] = true
		}
	}
}

// scanLevel scans one definition level. Unique-definer trees (the common
// case for large module records) have no ordering dependencies between
// siblings, so leaf-heavy levels are distributed across workers instead of
// serializing the whole class scan on one goroutine.
func (s *lexScan) scanLevel(batch []*lexMethodCode) {
	if len(batch) == 0 {
		return
	}
	workers := min(runtime.GOMAXPROCS(0), len(batch))
	if workers <= 1 || len(batch) < 8 {
		for _, dm := range batch {
			s.scanMethod(dm)
		}
		return
	}
	locals := make([]*lexScan, workers)
	jobs := make(chan int)
	var wg sync.WaitGroup
	for w := range workers {
		wg.Go(func() {
			local := s.fork()
			for i := range jobs {
				local.scanMethod(batch[i])
			}
			locals[w] = local
		})
	}
	for i := range batch {
		jobs <- i
	}
	close(jobs)
	wg.Wait()
	for _, local := range locals {
		s.merge(local)
	}
}

// lexRegValue resolves a register operand to the value name it carries. A
// register always has an identity of its own (a parameter or a local), which is
// used when neither a traced value nor unambiguous debug info names it.
func lexRegValue(m *abc.Method, rn *lexRegNames, regs map[uint32]lexRegSym, r uint32, pc int) lexRegSym {
	withArg := func(sym lexRegSym) lexRegSym {
		if m != nil && m.Code != nil && r >= m.Code.NumVRegs && r < m.Code.NumVRegs+m.Code.NumArgs {
			sym.hasArg = true
			sym.argIdx = int(r - m.Code.NumVRegs)
		}
		return sym
	}
	if sym, ok := regs[r]; ok && (sym.name != "" || sym.origin != nil || sym.hasArg || sym.anon != 0 || sym.nsInstaller != "") {
		if sym.name == "" && sym.origin == nil && !sym.hasArg {
			return withArg(sym)
		}
		if sym.name != "" && sym.flags&lexNameGeneric == 0 {
			return withArg(sym)
		}
		if name := rn.nameAt(r, pc); name != "" {
			return withArg(lexRegSym{name: name, origin: sym.origin, hasArg: sym.hasArg, argIdx: sym.argIdx, anon: sym.anon, nsInstaller: sym.nsInstaller})
		}
		if sym.name != "" {
			return withArg(sym)
		}
		return withArg(lexRegSym{name: regName(m, r), flags: lexNameGeneric, origin: sym.origin, hasArg: sym.hasArg, argIdx: sym.argIdx, anon: sym.anon, nsInstaller: sym.nsInstaller})
	}
	if name := rn.nameAt(r, pc); name != "" {
		return withArg(lexRegSym{name: name})
	}
	return withArg(lexRegSym{name: regName(m, r), flags: lexNameGeneric})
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
	syms        map[int]lexRegSym
	declared    map[int]bool
	bad         map[int]bool
	seen        map[int]bool
	owner       uint32
	off         int
	env         int
	originValid bool
	argIdx      map[int]int
	argBad      map[int]bool
}

func (fr *lexFrame) noteArg(slot int, sym lexRegSym) {
	if !sym.hasArg || fr.argBad[slot] {
		return
	}
	if fr.argIdx == nil {
		fr.argIdx = map[int]int{}
	}
	if prev, ok := fr.argIdx[slot]; ok && prev != sym.argIdx {
		if fr.argBad == nil {
			fr.argBad = map[int]bool{}
		}
		fr.argBad[slot] = true
		delete(fr.argIdx, slot)
		return
	}
	fr.argIdx[slot] = sym.argIdx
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
	fr.noteArg(idx, sym)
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

// lexFrameEnvIndex returns the common own-environment stack index of a newly
// pushed frame across the reachable stack states, or -1 when the states
// disagree. baseDepth is the number of captured chain frames below the
// method's own frames.
func lexFrameEnvIndex(stacks [][]*lexFrame, baseDepth int) int {
	idx := -1
	for _, stack := range stacks {
		d := len(stack) - baseDepth
		if d < 0 {
			return -1
		}
		if idx < 0 {
			idx = d
		} else if idx != d {
			return -1
		}
	}
	return idx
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
		fr := lexFrameFromChain(chain.levels[level], flags, seen)
		if level < len(chain.origins) && chain.origins[level].valid {
			fr.owner = chain.origins[level].method
			fr.off = chain.origins[level].off
			fr.env = chain.origins[level].env
			fr.originValid = true
		}
		stack[depth-1-level] = fr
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
		levels:  make([]map[int]string, depth),
		flags:   make([]map[int]lexNameFlag, depth),
		seen:    make([]map[int]bool, depth),
		origins: make([]lexFrameOrigin, depth),
	}
	for level := range depth {
		fr := stack[len(stack)-1-level]
		chain.levels[level], chain.flags[level], chain.seen[level] = fr.snapshot()
		chain.origins[level] = lexFrameOrigin{method: fr.owner, off: fr.off, env: fr.env, valid: fr.originValid}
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
	for len(cur.origins) < len(cur.levels) {
		cur.origins = append(cur.origins, lexFrameOrigin{})
	}
	for level := range chain.origins {
		if level >= len(cur.origins) {
			break
		}
		newOrigin := chain.origins[level]
		if !newOrigin.valid {
			continue
		}
		prev := cur.origins[level]
		if !prev.valid {
			cur.origins[level] = newOrigin
		} else if prev.method != newOrigin.method || prev.off != newOrigin.off || prev.env != newOrigin.env {
			// Two defining frames for the same level cannot be attributed.
			cur.origins[level] = lexFrameOrigin{}
		}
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

// propagateOwnSlots copies final own-environment slot names into every capture
// chain whose level originated at that frame. A guard observed in a nested
// closure therefore names the defining method's slot and sibling reads.
func (g *closureGraph) propagateOwnSlots() {
	if g == nil {
		return
	}
	type frameKey struct {
		method uint32
		off    int
	}
	byFrame := map[frameKey][]lexOwnSlotKey{}
	for key := range g.ownSlots {
		byFrame[frameKey{method: key.method, off: key.off}] = append(byFrame[frameKey{method: key.method, off: key.off}], key)
	}
	for _, chain := range g.captures {
		if chain == nil {
			continue
		}
		for level, origin := range chain.origins {
			if !origin.valid || level >= len(chain.levels) {
				continue
			}
			keys := byFrame[frameKey{method: origin.method, off: origin.off}]
			for _, key := range keys {
				info := g.ownSlots[key]
				slot := key.slot
				levelMap := chain.levels[level]
				if info.bad {
					delete(levelMap, slot)
					if level < len(chain.flags) {
						delete(chain.flags[level], slot)
					}
					continue
				}
				if info.name == "" {
					continue
				}
				prev, ok := levelMap[slot]
				prevFlags := chain.flagsAt(level, slot)
				switch {
				case !ok:
					if levelMap == nil {
						levelMap = map[int]string{}
						chain.levels[level] = levelMap
					}
					levelMap[slot] = info.name
					if info.flags != 0 {
						if chain.flags[level] == nil {
							chain.flags[level] = map[int]lexNameFlag{}
						}
						chain.flags[level][slot] = info.flags
					}
				case prev == info.name:
					if lexNameRank(info.flags) > lexNameRank(prevFlags) {
						if chain.flags[level] == nil {
							chain.flags[level] = map[int]lexNameFlag{}
						}
						chain.flags[level][slot] = info.flags
					}
				case lexNameRank(info.flags) > lexNameRank(prevFlags):
					levelMap[slot] = info.name
					if chain.flags[level] == nil {
						chain.flags[level] = map[int]lexNameFlag{}
					}
					chain.flags[level][slot] = info.flags
				case lexNameRank(info.flags) == lexNameRank(prevFlags) && lexNameRank(info.flags) != 1:
					delete(levelMap, slot)
					if level < len(chain.flags) {
						delete(chain.flags[level], slot)
					}
				}
			}
		}
	}
}

// deriveArgNames maps unambiguous own-slot names back to the user argument
// register that initializes them. Conflicting slots or shadowed names leave the
// argument unresolved.
func (g *closureGraph) deriveArgNames(byMethod map[uint32]*abc.Method) {
	if g == nil {
		return
	}
	ambiguous := map[uint32]map[int]bool{}
	for key, info := range g.ownSlots {
		if info.bad || info.name == "" || info.flags&(lexNameGeneric|lexNameWeak) != 0 {
			continue
		}
		if !lexSourceName(info.name) || info.name == "this" || info.name == "args" || info.name == "arguments" || strings.HasPrefix(info.name, "$") {
			continue
		}
		if g.slotArgBad[key] {
			continue
		}
		arg, ok := g.slotArgs[key]
		if !ok {
			continue
		}
		m := byMethod[key.method]
		if m == nil || m.Code == nil {
			continue
		}
		n := int(m.Code.NumArgs)
		hidden := hiddenArgCount(m, n)
		if arg < hidden || arg >= n {
			continue
		}
		if ambiguous[key.method] != nil && ambiguous[key.method][arg] {
			continue
		}
		names := g.argNames[key.method]
		if names == nil {
			names = map[int]string{}
			g.argNames[key.method] = names
		}
		if prev, exists := names[arg]; exists && prev != info.name {
			delete(names, arg)
			if ambiguous[key.method] == nil {
				ambiguous[key.method] = map[int]bool{}
			}
			ambiguous[key.method][arg] = true
			continue
		}
		names[arg] = info.name
	}
}

func (g *closureGraph) ownSlotInfo(methodID uint32, off, slot int) (lexSlotNameInfo, bool) {
	if g == nil {
		return lexSlotNameInfo{}, false
	}
	info, ok := g.ownSlots[lexOwnSlotKey{method: methodID, off: off, slot: slot}]
	return info, ok
}

func (g *closureGraph) isCapturedSlot(methodID uint32, off, slot int) bool {
	if g == nil {
		return false
	}
	return g.capturedSlots[lexOwnSlotKey{method: methodID, off: off, slot: slot}]
}

func (g *closureGraph) argNameFor(methodID uint32, arg int) (string, bool) {
	if g == nil {
		return "", false
	}
	name, ok := g.argNames[methodID][arg]
	return name, ok && name != ""
}

// capturedNames lists source names visible from a method's captured chain.
func (g *closureGraph) capturedNames(methodID uint32) map[string]bool {
	out := map[string]bool{}
	if g == nil {
		return out
	}
	chain := g.captures[methodID]
	if chain == nil {
		return out
	}
	for level := range chain.levels {
		for _, name := range chain.levels[level] {
			if name != "" && lexSourceName(name) {
				out[name] = true
			}
		}
	}
	return out
}

// literalMethods returns the methods referenced by an instruction's literal
// array (class methods, object literal methods, array elements). The array
// mixes field names and method entries; only method-valued literals resolve to
// methods.
func literalMethods(f *abc.File, m *abc.Method, in *isa.Inst) []*abc.Method {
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
		if v.Kind != isa.ID || v.IDKind != isa.IDKindMethod {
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

// lexNamespaceInstallerNames finds top-level namespace installer functions:
// a named function whose single user argument receives the namespace object.
// Protobuf-style nested class groups are defined inside such a function, and
// their methods read the namespace binding from its lexical environment.
// Namespace installers are either named after a class group in the same record
// or structurally attach named functions/classes to their argument.
func lexNamespaceInstallerNames(c *abc.Class) map[uint32]string {
	if c == nil {
		return nil
	}
	classNames := map[string]bool{}
	for _, m := range c.Methods {
		if m == nil {
			continue
		}
		info := parseModuleMethod(m)
		if info.kind == moduleMethodGroupCtor && info.ctorName != "" {
			classNames[info.ctorName] = true
		}
	}
	out := map[uint32]string{}
	for _, m := range c.Methods {
		if m == nil || m.Code == nil || m.Code.NumArgs == 0 {
			continue
		}
		if parseModuleMethod(m).kind != moduleMethodTopNamed {
			continue
		}
		name := lexMethodName(m.Name)
		if name == "" {
			continue
		}
		n := int(m.Code.NumArgs)
		if n != hiddenArgCount(m, n)+1 {
			continue
		}
		if classNames[name] || lexMethodInstallsNamespace(m) {
			out[m.ID] = name
		}
	}
	return out
}

// namespaceInstallerName returns the namespace binding carried by target when
// target is an enum constructor or a namespace installer function.
func (s *lexScan) namespaceInstallerName(target *abc.Method) string {
	if target == nil {
		return ""
	}
	if info := parseModuleMethod(target); info.kind == moduleMethodEnum && info.ctorName != "" {
		return info.ctorName
	}
	if s != nil {
		if name := s.nsNames[target.ID]; name != "" {
			return name
		}
	}
	return ""
}

// lexMethodInstallsNamespace reports whether a single-argument named function
// stores its argument in a lexical environment and attaches defined
// functions/classes to a value read back from that environment. This is the
// shape of exported namespace/class installer functions whose nested closures
// read the namespace object from their captured environment.
func lexMethodInstallsNamespace(m *abc.Method) bool {
	if m == nil || m.Code == nil || len(m.Code.Bytes) == 0 {
		return false
	}
	n := int(m.Code.NumArgs)
	hidden := hiddenArgCount(m, n)
	if hidden < 0 || hidden >= n {
		return false
	}
	argReg := uint32(int(m.Code.NumVRegs) + hidden)
	insts := decodedInsts(m)
	var stack []int
	frameArg := map[int]map[int]bool{}
	regs := map[uint32]bool{argReg: true}
	accArg := false
	attached := false
	nestedDef := false
	for i := range insts {
		in := &insts[i]
		if in.Insn == nil {
			continue
		}
		mn := baseMnemonic(in.Insn.Mnemonic)
		switch mn {
		case "newlexenv", "newlexenvwithname":
			stack = append(stack, in.Offset)
			accArg = false
		case "poplexenv":
			if len(stack) > 0 {
				stack = stack[:len(stack)-1]
			}
		case "lda":
			accArg = false
			if rs := regsOf(in); len(rs) > 0 {
				accArg = regs[rs[0]]
			}
		case "sta":
			if rs := regsOf(in); len(rs) > 0 {
				if accArg {
					regs[rs[0]] = true
				} else {
					delete(regs, rs[0])
				}
			}
		case "mov":
			if rs := regsOf(in); len(rs) >= 2 {
				if regs[rs[1]] {
					regs[rs[0]] = true
				} else {
					delete(regs, rs[0])
				}
			}
		case "ldlexvar":
			accArg = false
			imm := immsOf(in)
			if len(imm) >= 2 {
				level, slot := int(imm[0].U), int(imm[1].U)
				idx := len(stack) - 1 - level
				if idx >= 0 && idx < len(stack) {
					accArg = frameArg[stack[idx]][slot]
				}
			}
		case "stlexvar":
			imm := immsOf(in)
			value := accArg
			if rs := regsOf(in); len(rs) > 0 {
				value = regs[rs[0]]
			}
			if len(imm) >= 2 && value {
				level, slot := int(imm[0].U), int(imm[1].U)
				idx := len(stack) - 1 - level
				if idx >= 0 && idx < len(stack) {
					off := stack[idx]
					if frameArg[off] == nil {
						frameArg[off] = map[int]bool{}
					}
					frameArg[off][slot] = true
				}
			}
		case "definefunc", "definemethod", "defineclasswithbuffer":
			nestedDef = true
			accArg = false
		case "stobjbyname", "stownbyname", "definepropertybyname", "definefieldbyname":
			if rs := regsOf(in); len(rs) > 0 && regs[rs[0]] {
				attached = true
			}
			accArg = false
		case "stobjbyvalue", "stownbyvalue", "definepropertybyvalue", "definefieldbyvalue":
			if rs := regsOf(in); len(rs) >= 2 && regs[rs[0]] {
				attached = true
			}
			accArg = false
		default:
			if in.Insn.Acc == isa.AccOut || in.Insn.Acc == isa.AccInOut {
				accArg = false
			}
		}
		if attached && nestedDef {
			return true
		}
	}
	return false
}

// isNamespaceInstallerArg reports whether sym is the single user argument of a
// namespace installer function, still carrying only its generic register name.
func (s *lexScan) isNamespaceInstallerArg(m *abc.Method, sym lexRegSym) bool {
	if s == nil || m == nil || m.Code == nil || sym.name == "" || sym.flags&lexNameGeneric == 0 {
		return false
	}
	if _, ok := s.nsNames[m.ID]; !ok {
		return false
	}
	n := int(m.Code.NumArgs)
	return sym.hasArg && sym.argIdx == hiddenArgCount(m, n)
}

// applyNamespaceCaptures replaces generic installer-argument names in capture
// chains with the namespace binding name recovered from the installer method.
// The installer's own body keeps its local register name; only closures that
// close over the environment see the source-level binding.
func (s *lexScan) applyNamespaceCaptures() {
	if s == nil || s.graph == nil || len(s.nsSlots) == 0 {
		return
	}
	for _, chain := range s.graph.captures {
		if chain == nil {
			continue
		}
		for level, origin := range chain.origins {
			if !origin.valid || level >= len(chain.levels) {
				continue
			}
			name, ok := s.nsNames[origin.method]
			if !ok {
				continue
			}
			for slot := range chain.levels[level] {
				if !s.nsSlots[lexOwnSlotKey{method: origin.method, off: origin.off, slot: slot}] {
					continue
				}
				cur := chain.levels[level][slot]
				if cur != "" && !chain.isGeneric(level, slot) {
					continue
				}
				chain.levels[level][slot] = name
				if chain.flags[level] == nil {
					chain.flags[level] = map[int]lexNameFlag{}
				}
				delete(chain.flags[level], slot)
			}
		}
	}
}
