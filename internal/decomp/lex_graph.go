package decomp

import (
	"maps"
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
	m       *abc.Method
	insts   []isa.Inst
	targets []uint32
	regs    *lexRegNames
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
// value, and each definefunc/definemethod records the environment its target
// method closes over. A slot whose value has no unambiguous name stays unnamed.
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
		dm := &lexMethodCode{
			m:     m,
			insts: isa.Decode(m.Code.Bytes),
			regs:  buildLexRegNames(m),
		}
		for i := range dm.insts {
			if target := definedMethod(f, m, &dm.insts[i]); target != nil && members[target.ID] {
				dm.targets = append(dm.targets, target.ID)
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
		}
	}
	return graph
}

// lexRegSym is a value name carried by a register or by the accumulator.
// generic marks a fallback register name such as a3 or v0; a live debug-info
// name in the destination register may replace it.
type lexRegSym struct {
	name    string
	generic bool
}

// scanMethod simulates one method and records the environments of the methods
// it defines. Only value names the bytecode or debug info carries are tracked;
// everything else stays unknown so a slot is never named by guessing.
func (s *lexScan) scanMethod(dm *lexMethodCode) bool {
	m := dm.m
	insts := dm.insts
	stack := captureStack(s.graph.captures[m.ID])
	regs := map[uint32]lexRegSym{}
	var acc lexRegSym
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
			acc, aliases = lexRegSym{}, nil
		case "newlexenvwithname":
			stack = append(stack, lexFrameOf(lexEnvNamesFor(s.f, m, in)))
			acc, aliases = lexRegSym{}, nil
		case "poplexenv":
			if len(stack) > 1 {
				stack = stack[:len(stack)-1]
			}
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
				if name := lexFrameName(stack, int(imm[0].U), int(imm[1].U)); name != "" {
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
			if idx := len(stack) - 1 - int(imm[0].U); idx >= 0 && idx < len(stack) {
				stack[idx].store(int(imm[1].U), value.name)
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
			if target := definedMethod(s.f, m, in); target != nil && s.members[target.ID] {
				if recordCaptureChain(s.graph, s.conflicts, target.ID, captureChain(stack)) {
					changed = true
				}
			}
			acc, aliases = lexRegSym{}, nil
		case "supercallthisrange", "supercallrange":
			// The super constructor yields the initialized receiver; the
			// decompiler renders the same value as this.
			acc, aliases = lexRegSym{name: "this"}, nil
		case "defineclasswithbuffer":
			// Class methods listed in the class literal array capture the
			// current environment just like definefunc targets, and the class
			// constructor operand may close over it as well.
			if target := definedMethod(s.f, m, in); target != nil && s.members[target.ID] {
				if recordCaptureChain(s.graph, s.conflicts, target.ID, captureChain(stack)) {
					changed = true
				}
			}
			for _, target := range literalMethods(s.f, m, in) {
				if !s.members[target.ID] {
					continue
				}
				if recordCaptureChain(s.graph, s.conflicts, target.ID, captureChain(stack)) {
					changed = true
				}
			}
			acc, aliases = lexRegSym{}, nil
		case "createobjectwithbuffer", "createarraywithbuffer":
			// Literal objects and arrays can embed methods; those methods
			// close over the environment active at creation time.
			for _, target := range literalMethods(s.f, m, in) {
				if !s.members[target.ID] {
					continue
				}
				if recordCaptureChain(s.graph, s.conflicts, target.ID, captureChain(stack)) {
					changed = true
				}
			}
			acc, aliases = lexRegSym{}, nil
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
		default:
			if in.Insn.Acc == isa.AccOut || in.Insn.Acc == isa.AccInOut {
				acc, aliases = lexRegSym{}, nil
			}
		}
	}
	return changed
}

// lexRegValue resolves a register operand to the value name it carries. A
// register always has an identity of its own (a parameter or a local), which is
// used when neither a traced value nor unambiguous debug info names it.
func lexRegValue(m *abc.Method, rn *lexRegNames, regs map[uint32]lexRegSym, r uint32, pc int) lexRegSym {
	if sym, ok := regs[r]; ok && sym.name != "" {
		if !sym.generic {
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
	return lexRegSym{name: regName(m, r), generic: true}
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
		// A super call initializes the receiver after the defining method has
		// carried it in an argument register; once this is stored it names
		// the binding, not a conflicting variable.
		if name == "this" {
			fr.names[idx] = name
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
