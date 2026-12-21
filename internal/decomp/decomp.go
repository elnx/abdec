package decomp

import (
	"fmt"
	"maps"
	"slices"
	"sort"
	"strings"

	"github.com/elnx/abdec/internal/abc"
	"github.com/elnx/abdec/internal/isa"
)

const maxLiteralItems = 64

// maxEmitDepth bounds emitRange recursion. Go stacks grow dynamically, and
// generated code can contain long nested if/else dispatch chains; 1024 keeps
// those structured while still capping pathological input.
const maxEmitDepth = 1024

// Result is the decompilation of one method.
type Result struct {
	Stmts []Stmt
	Decls []string // locals that must be declared at function entry
	// DeclTypes maps a name in Decls to the declared type recovered from the
	// method's debug info. Names without an entry are rendered as any.
	DeclTypes map[string]string
	Notes     []string
	// IR reports that the value-IR backend produced this method.
	IR bool
	// FallbackReason records why the value-IR backend declined the method.
	// It is empty for IR methods and for methods with no code; legacy-only
	// paths that never attempt IR (captured-local methods) also leave it empty.
	FallbackReason string
}

type env struct {
	reg   map[uint32]Expr
	names map[uint32]string
	acc   Expr
	lex   [][]Expr
	// lexOff holds the newlexenv offset that created each lex frame in
	// parallel with lex; 0 marks the captured base frame.
	lexOff []int
}

func (e *env) clone() *env {
	c := &env{reg: make(map[uint32]Expr, len(e.reg)), acc: e.acc}
	maps.Copy(c.reg, e.reg)
	if len(e.names) > 0 {
		c.names = make(map[uint32]string, len(e.names))
		maps.Copy(c.names, e.names)
	}
	c.lex = make([][]Expr, len(e.lex))
	for i := range e.lex {
		c.lex[i] = append([]Expr(nil), e.lex[i]...)
	}
	if len(e.lexOff) > 0 {
		c.lexOff = append([]int(nil), e.lexOff...)
	}
	return c
}

type dctx struct {
	f     *abc.File
	m     *abc.Method
	cfg   *cfg
	env   *env
	stmts []Stmt
	// inlineCalls renders calls directly as expressions instead of hoisting
	// them into temporaries. Short-circuit operand probing uses it for the
	// second test so the condition keeps its short-circuit evaluation order.
	inlineCalls bool
	decls       map[string]bool
	need        map[string]bool
	// declValued records names that were declared with a non-nil initializer.
	// A closed-scope placeholder declaration without a value is not a real
	// competing binding and may be replaced by a fresh source-local Let.
	declValued map[string]bool
	used       map[uint32]bool
	tempN      int
	loop       *loop
	loopStack  []*loop
	emitted    map[int]bool
	tryEmitted []bool
	handled    map[int]bool
	// labels holds jump targets pre-seeded from a previous emission pass;
	// jumpLabels collects the targets discovered by the current pass.
	// suppressLabels hides a loop-header label inside the loop body, where it
	// would be printed at the wrong position.
	labels         map[int]bool
	jumpLabels     map[int]bool
	suppressLabels map[int]bool
	// definedLabels records the labels already defined in this method. A
	// shared catch handler is emitted once per clause, but its label must be
	// defined only once so every goto has a single target.
	definedLabels map[string]bool
	depth         int
	notes         []string
	// forwardExits stacks the enclosing forward-conditional regions while
	// their bodies are emitted. Branches that leave a region to its outer
	// target become explicit gotos after committing the region's merged
	// registers.
	forwardExits []*forwardExitInfo
	moduleName   map[uint8]string
	localNames   map[uint8]string
	exportNames  map[uint8]string
	// insts is the method's decoded instruction slice, shared with the lexical
	// analysis caches and CFG construction.
	insts []isa.Inst
	// Per-method lexical analysis caches shared by the resolver and IR lift.
	lexFlowLoaded bool
	lexFlow       *lexEnvStates
	lexOwnLoaded  bool
	lexOwnSlots   map[int]lexOwnSlotResult
	// Shared method-level analysis derived from the decoded CFG.
	features methodFeatures
	// regions is the CFG-derived structured view. It drives the structured
	// emission hooks and the explicit fallback.
	regions *region
	// regionByStart maps the first block of a structured region to its node,
	// so the block walk can dispatch to the region emitter without rescanning
	// the tree for every block.
	regionByStart map[int]*region
	// Generator/async lowering state; see generator_ops.go.
	generatorPending string
	generatorAwaitN  int
	generatorVars    map[string]bool
	// capturedDecls records source-named bindings for captured lexical slots
	// emitted as declarations in the body instead of hoisted d.decls locals.
	capturedDecls map[string]bool
	// Bindings saved before storing $resumeMode into a register; restored
	// after the guard branch is emitted. See generator_state.go.
	generatorModeSaved map[uint32]Expr
	// ranges stacks the active emitRange spans. A forward jump out of a
	// nested range to a block still inside an enclosing range is leaving to a
	// join that the enclosing walk or an exception region owns. See
	// ownedByEnclosingRange.
	ranges []emitRangeSpan
	// allowTerminalExit lets a cross-edge region arm structure a conditional
	// jump to a terminal block outside its range as an inline early exit. The
	// region arm owns that edge; the generic fallback keeps terminal targets on
	// the diagnostic path so iterator-close and rethrow recovery can see them.
	allowTerminalExit bool
	// entryEnv records the environment of a forward edge that the linear walk
	// will resume at a later block. The walk restores it when the previous block
	// did not fall through, so a branch body's register writes cannot leak into
	// a sibling arm emitted later in layout order.
	entryEnv map[int]*env

	// switchPlanHi carries the enclosing protected-range end into a split
	// emitTryBody subrange so switch dispatch chains that cross a nested try
	// start can still be planned against the complete range.
	switchPlanHi int
	// debug holds the stable source name and type of local registers recovered
	// from the method's debug info; see debug_names.go.
	debug *debugLocals
	// pc is the byte offset of the instruction currently being lowered, used to
	// resolve PC-scoped debug local ranges when registers are reused.
	pc uint32
	// scopeSeq, scopeStack and scopeDecls track which statement-list scopes a
	// declaration is visible in during legacy emission, so debug-name adoption
	// never assigns through a declaration that lives in a sibling or already
	// closed block; see debug_rename.go.
	scopeSeq   int
	scopeStack []int
	scopeDecls map[string][]int
	// flow is the shared liveness model, built on the first query. It decides
	// which merged registers and accumulator a join still observes.
	flow *dataflow
	// ir reports that the value-IR backend produced this method rather than
	// the legacy emitter. It surfaces migration coverage in BuildStats.
	ir bool
	// classNames caches the rendered method-name map per class while this
	// method is being decompiled. Method references are frequent and a map
	// depends on the whole class, so recomputing it per reference is wasteful;
	// keeping the cache on the dctx avoids a process-global cache retaining
	// every decompiled ABC.
	classNames map[*abc.Class]methodNames
}

// emitRangeSpan records one active emitRange span [lo,hi).
type emitRangeSpan struct {
	lo, hi int
}

// Method decompiles one method body.
func Method(f *abc.File, m *abc.Method) (res *Result, err error) {
	defer func() {
		if r := recover(); r != nil {
			err = fmt.Errorf("decompiler panic: %v", r)
			res = nil
		}
	}()
	if m.Code == nil || len(m.Code.Bytes) == 0 {
		return &Result{}, nil
	}
	d, fallbackReason, ok := tryDecompileIR(f, m)
	if !ok {
		d = decompileMethod(f, m)
	}
	runPostPasses(d)
	res = &Result{Stmts: d.stmts, Notes: d.notes, IR: d.ir, FallbackReason: fallbackReason}
	res.Decls, res.DeclTypes = d.resultDecls()
	d.annotateTypes(res)
	return res, nil
}

// resultDecls lists the locals the renderer must declare at function entry and
// the debug type recovered for each one. A register that already declared
// itself from a Let statement in the body is not listed again.
func (d *dctx) resultDecls() (decls []string, declTypes map[string]string) {
	m := d.m
	var regs []int
	var keys []uint32
	// Argument registers (r >= NumVRegs) are bound by the renderer from the
	// method signature; only locals need declarations here. Synthetic keys
	// record PC-scoped debug local names that were referenced without a
	// register-wide stable binding.
	for r := range d.used {
		if r&debugNameKeyBase != 0 {
			keys = append(keys, r)
			continue
		}
		if r < m.Code.NumVRegs {
			regs = append(regs, int(r))
		}
	}
	slices.Sort(keys)
	for _, key := range keys {
		info, ok := d.debug.infoForKey(key)
		if !ok || d.decls[info.name] {
			continue
		}
		decls = appendUnique(decls, info.name)
		if info.typ != "" {
			if declTypes == nil {
				declTypes = map[string]string{}
			}
			if _, exists := declTypes[info.name]; !exists {
				declTypes[info.name] = info.typ
			}
		}
	}
	sort.Ints(regs)
	for _, r := range regs {
		n := d.regName(uint32(r))
		if d.decls[n] {
			continue
		}
		decls = appendUnique(decls, n)
		if typ := d.debugType(uint32(r)); typ != "" {
			if declTypes == nil {
				declTypes = map[string]string{}
			}
			if _, exists := declTypes[n]; !exists {
				declTypes[n] = typ
			}
		}
	}
	declared := collectDeclStmtNames(d.stmts)
	referenced := referencedNames(d.stmts)
	for n := range d.decls {
		if !isRegisterName(n) || declared[n] || !referenced[n] {
			continue
		}
		// A speculative/cleanup path may have recorded the register as
		// declared while dropping its Let statement. Hoist the declaration so
		// later materialized assignments never name an unbound register, but
		// only when the emitted tree actually reads or writes it.
		decls = appendUnique(decls, n)
	}
	for n := range d.need {
		if !d.decls[n] {
			decls = appendUnique(decls, n)
		}
	}
	sort.Strings(decls)
	return decls, declTypes
}

// newDctx prepares a decompilation context for one emission pass. Each pass
// gets its own maps, so a second pass with pre-seeded labels starts clean.
func newDctx(f *abc.File, m *abc.Method) *dctx {
	insts := decodedInsts(m)
	c := buildCFGWithInsts(f, m.Code.Bytes, m.Code.TryBlocks, insts)
	regions := buildRegionTree(c)
	moduleName := collectModuleNames(f, m)
	localNames := collectLocalModuleNames(f, m)
	return &dctx{
		f:             f,
		m:             m,
		insts:         insts,
		cfg:           c,
		features:      classifyCFG(c),
		regions:       regions,
		regionByStart: indexRegionStarts(regions),
		env:           &env{reg: map[uint32]Expr{}, lex: [][]Expr{{}}},
		decls:         map[string]bool{},
		need:          map[string]bool{},
		used:          map[uint32]bool{},
		emitted:       map[int]bool{},
		tryEmitted:    make([]bool, len(m.Code.TryBlocks)),
		handled:       map[int]bool{},
		definedLabels: map[string]bool{},
		moduleName:    moduleName,
		localNames:    localNames,
		exportNames:   collectExportNames(f, m),
		debug:         buildDebugLocals(m, debugReservedNames(moduleName, localNames)),
		scopeSeq:      1,
		scopeStack:    []int{0},
		scopeDecls:    map[string][]int{},
	}
}

// debugReservedNames lists the identifiers the method refers to from its
// enclosing scope. A debug local must not take one of them: its declaration is
// hoisted to function entry, so it would shadow the outer binding.
func debugReservedNames(moduleName, localName map[uint8]string) map[string]bool {
	if len(moduleName) == 0 && len(localName) == 0 {
		return nil
	}
	out := make(map[string]bool, len(moduleName)+len(localName))
	for _, m := range []map[uint8]string{moduleName, localName} {
		for _, name := range m {
			if name != "" {
				out[name] = true
			}
		}
	}
	return out
}

// decompileMethod emits the method body with block labels. A backward label
// target is emitted before the jump that references it is discovered, so a
// pass that leaves a goto unresolved is re-run with its targets pre-seeded.
// Structured methods collect no targets and are emitted exactly once,
// unchanged.
func decompileMethod(f *abc.File, m *abc.Method) *dctx {
	d := newDctx(f, m)
	d.emitAll()
	if missing := d.missingLabels(); len(missing) > 0 {
		labels := make(map[int]bool, len(d.jumpLabels))
		maps.Copy(labels, d.jumpLabels)
		next := newDctx(f, m)
		next.labels = labels
		next.emitAll()
		if missing := next.missingLabels(); len(missing) > 0 {
			next.fixupLabels(missing)
		}
		d = next
	}
	return d
}

// emitAll runs the structured walk, then the region fallback that emits what
// the structured regions could not express, and finally the coverage pass that
// catches every reachable block still left out.
func (d *dctx) emitAll() {
	d.emitRange(0, len(d.cfg.blocks), nil)
	d.emitRegionFallback()
	d.emitCoverage()
	d.verifyCoverage()
}

func appendUnique(list []string, s string) []string {
	if slices.Contains(list, s) {
		return list
	}
	return append(list, s)
}

func collectModuleNames(f *abc.File, m *abc.Method) map[uint8]string {
	var out map[uint8]string
	if c := f.ClassAt(m.ClassID); c != nil {
		if md := f.ModuleDataForClass(c); md != nil {
			out = md.ExternalModuleNames()
		}
	}
	if out == nil {
		out = map[uint8]string{}
	}
	for idx, name := range collectModuleThrowNames(f, m, "ldexternalmodulevar") {
		if out[idx] == "" {
			out[idx] = name
		}
	}
	if len(out) == 0 {
		return nil
	}
	return out
}

func (d *dctx) emit(s Stmt) { d.stmts = append(d.stmts, s) }

func (d *dctx) temp() string {
	n := fmt.Sprintf("$t%d", d.tempN)
	d.tempN++
	return n
}

func (d *dctx) declare(name string) {
	if !d.decls[name] {
		d.decls[name] = true
	}
}

func (d *dctx) setLet(name string, e Expr) {
	if v, ok := e.(*Var); ok && v.Name == name {
		// A self-reference initializer is compiler wiring for an already
		// bound class/register name; "let x = x" is not valid source. Mark
		// the binding as compiler-owned without emitting a declaration, so
		// ArkUI builder lambdas and module wiring keep their expected shapes.
		d.declare(name)
		return
	}
	if d.decls[name] {
		if e != nil {
			d.emit(&Assign{Target: varExpr(name), Value: e})
		}
		return
	}
	d.declare(name)
	d.recordScopeDecl(name)
	if e != nil {
		if d.declValued == nil {
			d.declValued = map[string]bool{}
		}
		d.declValued[name] = true
	}
	d.emit(&Let{Name: name, Value: e, Decl: true})
}

func collectLocalModuleNames(f *abc.File, m *abc.Method) map[uint8]string {
	var out map[uint8]string
	if c := f.ClassAt(m.ClassID); c != nil {
		if md := f.ModuleDataForClass(c); md != nil {
			out = md.LocalExportNames()
		}
	}
	if out == nil {
		out = map[uint8]string{}
	}
	for idx, name := range collectModuleThrowNames(f, m, "ldlocalmodulevar") {
		if out[idx] == "" {
			out[idx] = name
		}
	}
	if len(out) == 0 {
		return nil
	}
	return out
}

// collectModuleThrowNames recovers module/import slot names from the
// throw.undefinedifholewithname guards that follow a module-variable load.
// External import slots and local module slots are separate namespaces, so
// each load kind scans only its own instruction.
func collectModuleThrowNames(f *abc.File, m *abc.Method, mnemonic string) map[uint8]string {
	var out map[uint8]string
	insts := decodedInsts(m)
	for i := range insts {
		if insts[i].Insn == nil {
			continue
		}
		if baseMnemonic(insts[i].Insn.Mnemonic) != mnemonic {
			continue
		}
		var idx uint8
		for _, v := range insts[i].Values {
			if v.Kind == isa.Imm {
				idx = uint8(v.U)
				break
			}
		}
		for j := i + 1; j < len(insts) && j <= i+8; j++ {
			if insts[j].Insn == nil {
				break
			}
			n := insts[j].Insn.Mnemonic
			if n == "ldexternalmodulevar" || n == "ldlocalmodulevar" {
				break
			}
			if n == "throw.undefinedifholewithname" || n == "throw.undefinedifhole" {
				if s := stringOperand(f, m, &insts[j]); s != "" {
					if out == nil {
						out = map[uint8]string{}
					}
					out[idx] = s
				}
				break
			}
			if n == "jmp" || n == "jnez" || n == "jeqz" || isReturn(n) {
				break
			}
		}
	}
	return out
}

func collectExportNames(f *abc.File, m *abc.Method) map[uint8]string {
	out := map[uint8]string{}
	if c := f.ClassAt(m.ClassID); c != nil {
		if md := f.ModuleDataForClass(c); md != nil {
			for i, ex := range md.Exports {
				if i > 255 {
					break
				}
				name := ex.ExportName
				if name == "" {
					name = ex.LocalName
				}
				if name != "" {
					out[uint8(i)] = name
				}
			}
		}
	}
	return out
}

// regName renders register r. A local register keeps the source name recovered
// from debug info when that name is stable for the whole method; every other
// register keeps its vN/aN placeholder.
func (d *dctx) regName(r uint32) string {
	if name := d.debug.name(r); name != "" {
		return name
	}
	return regName(d.m, r)
}

// debugType returns the stable debug type of local register r, or "".
func (d *dctx) debugType(r uint32) string { return d.debug.typ(r) }

func regName(m *abc.Method, r uint32) string {
	if m.Code != nil && r >= m.Code.NumVRegs {
		return fmt.Sprintf("a%d", r-m.Code.NumVRegs)
	}
	return fmt.Sprintf("v%d", r)
}

func (d *dctx) reg(r uint32) Expr {
	if e, ok := d.env.reg[r]; ok {
		return e
	}
	if name, _ := d.debugNameAt(r); name != "" {
		d.markDebugNameUsed(name)
		e := varExpr(name)
		d.env.reg[r] = e
		if d.env.names == nil {
			d.env.names = map[uint32]string{}
		}
		d.env.names[r] = name
		return e
	}
	d.used[r] = true
	e := varExpr(d.regName(r))
	d.env.reg[r] = e
	return e
}

func (d *dctx) setReg(r uint32, e Expr) {
	d.trackGeneratorRegWrite(r, e)
	if d.adoptDebugName(r, e) {
		return
	}
	if d.bindDebugNameValue(r, e) {
		return
	}
	d.env.reg[r] = e
	if d.env.names != nil {
		delete(d.env.names, r)
	}
}

func (d *dctx) acc() Expr {
	if d.env.acc == nil {
		return undefinedExpr()
	}
	return d.env.acc
}

func (d *dctx) setAcc(e Expr) { d.env.acc = e }

func (d *dctx) callWithReceiver(callee, recv Expr, args []Expr) Expr {
	switch callee.(type) {
	case *Prop, *Index:
		return d.call(callee, args)
	}
	if recv == nil {
		return d.call(callee, args)
	}
	return d.call(&Prop{Obj: callee, Name: "call"}, append([]Expr{recv}, args...))
}

func (d *dctx) call(callee Expr, args []Expr) Expr {
	if d.inlineCalls {
		return &Call{Callee: callee, Args: args}
	}
	name := d.temp()
	d.setLet(name, &Call{Callee: callee, Args: args})
	return varExpr(name)
}

func (d *dctx) materializeValue(e Expr) Expr {
	if v, ok := e.(*Var); ok {
		return v
	}
	name := d.temp()
	d.setLet(name, e)
	return varExpr(name)
}

func needsIdentity(e Expr) bool {
	switch e.(type) {
	case *ObjectLit, *ArrayLit, *New, *Raw, *ProtocolExpr:
		return true
	}
	return false
}

func (d *dctx) newObj(callee Expr, args []Expr) Expr {
	name := d.temp()
	d.setLet(name, &New{Callee: callee, Args: args})
	return varExpr(name)
}

func (d *dctx) assign(target Expr, value Expr) {
	d.emit(&Assign{Target: target, Value: value})
}

// emitBlock executes the non-control instructions of a block.
func (d *dctx) emitBlock(b *block, skipLast bool) {
	d.emitLabel(b.index, "")
	insts := b.insts
	if skipLast && len(insts) > 0 {
		insts = insts[:len(insts)-1]
	}
	for i := range insts {
		d.exec(&insts[i])
	}
}

// firstUnemittedBefore returns the first unemitted reachable block in
// [lo, next), or next when none remains. A structured conditional can finish
// at a join while blocks between the branch and that join are owned by another
// edge (for example a sibling dispatch chain reached through a goto); scanning
// them in layout order keeps their environment connected instead of leaving
// them to the flat fallback.
func (d *dctx) firstUnemittedBefore(lo, next, hi int) int {
	if next > hi {
		next = hi
	}
	for x := lo; x < next && x < len(d.cfg.blocks); x++ {
		if d.cfg.reachable[x] && !d.emitted[x] {
			return x
		}
	}
	return next
}

// saveEntryEnv records the current environment as the entry state of a forward
// target that may be resumed by the linear block walk.
func (d *dctx) saveEntryEnv(target int) {
	if d == nil || target < 0 || target >= len(d.cfg.blocks) {
		return
	}
	if d.entryEnv == nil {
		d.entryEnv = map[int]*env{}
	}
	d.entryEnv[target] = d.env.clone()
}

// restoreEntryEnv installs the saved entry state for target when available.
func (d *dctx) restoreEntryEnv(target int) {
	if d == nil || d.entryEnv == nil {
		return
	}
	if e := d.entryEnv[target]; e != nil {
		d.env = e.clone()
	}
}

func (d *dctx) emitRange(lo, hi int, lp *loop) {
	if d.depth > maxEmitDepth {
		if lo < len(d.cfg.blocks) {
			d.emit(&Comment{Text: "control flow too complex; emitting flat block"})
			d.emitBlock(d.cfg.blocks[lo], false)
			d.emitted[lo] = true
		}
		return
	}
	d.depth++
	d.ranges = append(d.ranges, emitRangeSpan{lo: lo, hi: hi})
	defer func() {
		d.depth--
		d.ranges = d.ranges[:len(d.ranges)-1]
	}()
	linearFlow := true
	for i := lo; i < hi; {
		if i < 0 || i >= len(d.cfg.blocks) {
			break
		}
		if ti, ok := d.cfg.tryAt[i]; ok && !d.tryEmitted[ti] {
			before := len(d.stmts)
			next := d.emitTry(i, ti, hi, lp)
			// A structured try whose body and handlers all terminate does not
			// fall through to the next layout block; later blocks reached only
			// by a separate edge must restore their own entry environment.
			linearFlow = stmtsFallThrough(d.stmts[before:])
			if next > i {
				i = next
			} else {
				i++
			}
			continue
		}
		if hidx, ok := d.cfg.handlerAt[i]; ok && !d.handled[i] {
			d.emitUnstructuredCatch(d.cfg.handlers[hidx])
			i++
			linearFlow = false
			continue
		}
		if d.emitted[i] || !d.cfg.reachable[i] {
			i++
			continue
		}
		if !linearFlow {
			d.restoreEntryEnv(i)
			linearFlow = true
		} else {
			d.materializeLinearJoin(i)
		}
		// Region-driven structured emission. Each hook only claims its own
		// region kind and declines otherwise, so the specialized emitters below
		// remain the fallback for shapes the region tree marked opaque.
		if next, ok := d.emitRegionIfAt(i, hi, lp); ok {
			if next > i {
				i = next
			} else {
				i++
			}
			linearFlow = true
			continue
		}
		if next, ok := d.emitRegionLoopAt(i, hi, lp); ok {
			if next > i {
				i = next
			} else {
				i++
			}
			linearFlow = true
			continue
		}
		if next, ok := d.emitRegionSwitchAt(i, hi, lp); ok {
			if next > i {
				i = next
			} else {
				i++
			}
			linearFlow = true
			continue
		}
		if next, ok := d.emitRegionTryAt(i, hi, lp); ok {
			if next > i {
				i = next
			} else {
				i++
			}
			linearFlow = true
			continue
		}
		if next, ok := d.recoverSwitch(i, hi, lp); ok {
			if next > i {
				i = next
			} else {
				i++
			}
			linearFlow = true
			continue
		}
		if l := d.cfg.loops[i]; l != nil && l != lp && l.end > i && (l.end <= hi || d.loopCrossesSplitTry(l, hi)) {
			d.emitLoop(l)
			i = l.end
			linearFlow = true
			continue
		}
		b := d.cfg.blocks[i]
		last := b.insts[len(b.insts)-1]
		if last.Insn != nil && last.Insn.Jump && last.Insn.Cond {
			next := d.emitConditional(b, i, hi, lp, last)
			if next > i && next <= hi {
				adv := d.firstUnemittedBefore(i+1, next, hi)
				linearFlow = adv == next
				i = adv
			} else {
				if next > hi && d.forwardExitFor(next) != nil {
					for _, st := range d.forwardExitStmts(i, next) {
						d.emit(st)
					}
				}
				linearFlow = next <= i || next == i+1
				i++
			}
			continue
		}
		if last.Insn != nil && last.Insn.Jump && !last.Insn.Cond {
			// Unconditional jump.
			d.emitBlock(b, true)
			d.emitted[i] = true
			t := d.cfg.blockAtOffset(last.Target)
			if t > i && t != i+1 {
				d.saveEntryEnv(t)
			}
			switch {
			case t < 0:
				d.emit(&Comment{Text: fmt.Sprintf("bad jump target %d", last.Target)})
			case lp != nil && t == lp.header:
				d.emit(&Continue{})
			case lp != nil:
				if st, ok := d.ancestorLoopJump(lp, t); ok {
					d.emit(st)
				} else if !lp.body.has(t) {
					// The jump leaves the loop body.
					d.emit(&Break{})
				} else if t == i+1 {
					// Normal fall-through; nothing to emit.
				} else if t > i && t <= hi {
					// Blocks between i+1 and t are unreachable via this edge;
					// emit them later only if another edge reaches them.
				} else if d.forwardExitFor(t) != nil && t > hi {
					for _, st := range d.forwardExitStmts(i, t) {
						d.emit(st)
					}
				} else if t > i && d.normalOuterTarget(t) && d.ownedByEnclosingRange(t) {
					if st, ok := d.terminalExitStmts(i, t); ok {
						for _, x := range st {
							d.emit(x)
						}
					} else {
						d.emit(d.gotoStmt(t))
					}
				} else {
					d.emit(&Comment{Text: fmt.Sprintf("unstructured jump to block %d", t)})
					d.emit(d.gotoStmt(t))
				}
			case t == i+1:
				// Normal fall-through; nothing to emit.
			case t > i && t <= hi:
				// Blocks between i+1 and t are unreachable via this edge;
				// emit them later only if another edge reaches them.
			case d.forwardExitFor(t) != nil && t > hi:
				for _, st := range d.forwardExitStmts(i, t) {
					d.emit(st)
				}
			case t > i && d.normalOuterTarget(t) && d.ownedByEnclosingRange(t):
				if st, ok := d.terminalExitStmts(i, t); ok {
					for _, x := range st {
						d.emit(x)
					}
				} else {
					d.emit(d.gotoStmt(t))
				}
			default:
				d.emit(&Comment{Text: fmt.Sprintf("unstructured jump to block %d", t)})
				d.emit(d.gotoStmt(t))
			}
			linearFlow = t == i+1
			i++
			continue
		}
		d.emitBlock(b, false)
		d.emitted[i] = true
		last = b.insts[len(b.insts)-1]
		linearFlow = last.Insn != nil && !isTerminator(last)
		i++
	}
}

func (d *dctx) emitConditional(b *block, i, hi int, lp *loop, last isa.Inst) int {
	keepGeneratorMode := false
	defer func() {
		if !keepGeneratorMode {
			d.restoreGeneratorRegWrites()
		}
	}()
	if next, ok := d.recoverShortCircuitCond(i, hi, lp, last); ok {
		return next
	}
	d.emitBlock(b, true)
	d.emitted[i] = true
	cond := d.branchCond(&last)
	t := d.cfg.blockAtOffset(last.Target)
	f := i + 1
	if t < 0 {
		d.emit(&Comment{Text: fmt.Sprintf("bad jump target %d", last.Target)})
		return -1
	}
	if t > i {
		d.saveEntryEnv(t)
	}
	if normal, keep, ok := d.tryGeneratorResumeGuard(i, cond, t, f); ok {
		keepGeneratorMode = keep
		return normal
	}
	// A conditional branch that leaves the current emission range to a plain
	// terminal block can be rendered as an inline early return/throw. The
	// terminal block is not consumed: the enclosing walk still emits it at its
	// own position for every other path that reaches it.
	if d.allowTerminalExit && t > hi && t < len(d.cfg.blocks) && f == i+1 && f <= hi &&
		!d.emitted[t] && d.cfg.reachable[t] && d.immediateTerminal(t) {
		_, isTry := d.cfg.tryAt[t]
		_, isHandler := d.cfg.handlerAt[t]
		if !isTry && !isHandler {
			saved := d.env.clone()
			body := d.capture(func() { d.emitBlock(d.cfg.blocks[t], false) })
			d.env = saved
			d.emit(&If{Cond: cond, Then: body})
			d.setAcc(undefinedExpr())
			return f
		}
	}
	// Loop exit / break handling.
	if lp != nil {
		tOut := t < lp.header || t >= lp.end
		fOut := f < lp.header || f >= lp.end
		if i == lp.header {
			switch {
			case tOut && !fOut:
				d.emit(&If{Cond: cond, Then: []Stmt{&Break{}}})
				return f
			case fOut && !tOut:
				d.emit(&If{Cond: negate(cond), Then: []Stmt{&Break{}}})
				return t
			}
		}
		if tOut && !fOut {
			d.emit(&If{Cond: cond, Then: []Stmt{&Break{}}})
			return f
		}
		if fOut && !tOut {
			d.emit(&If{Cond: negate(cond), Then: []Stmt{&Break{}}})
			return t
		}
		if t == lp.header {
			// Conditional back edge.
			if fOut {
				d.emit(&If{Cond: negate(cond), Then: []Stmt{&Break{}}})
				return lp.end
			}
			d.emit(&If{Cond: cond, Then: []Stmt{&Continue{}}})
			return f
		}
	}
	// Early-exit guard: one successor returns/throws and the other falls
	// through. This shape is common for error checks and try/catch entry.
	if t == f+1 && f < hi && !d.emitted[f] && d.immediateTerminal(f) {
		saved := d.env.clone()
		body := d.capture(func() { d.emitBlock(d.cfg.blocks[f], false) })
		d.env = saved
		d.emitted[f] = true
		d.emit(&If{Cond: negate(cond), Then: body})
		d.setAcc(undefinedExpr())
		return t
	}
	if f == t+1 && t < hi && !d.emitted[t] && d.immediateTerminal(t) {
		saved := d.env.clone()
		body := d.capture(func() { d.emitBlock(d.cfg.blocks[t], false) })
		d.env = saved
		d.emitted[t] = true
		d.emit(&If{Cond: cond, Then: body})
		d.setAcc(undefinedExpr())
		return f
	}
	// A guard inside a try whose fallthrough arm is terminal and whose
	// target is the try's normal continuation is the source-level early-exit
	// guard around a return inside try/catch (for example
	// `if (cond) return value;`). The target block is reached by falling off
	// the protected body after the terminal arm, so structuring the if keeps
	// both edges without a jump across the catch handler.
	if t > hi && f == i+1 && f < hi && !d.emitted[f] && d.immediateTerminal(f) &&
		!isIteratorCloseGuard(cond) && !deadCloseFlag(cond) {
		if reg := d.tryContinuationGuardRegion(i, f, t); reg != nil {
			saved := d.env.clone()
			body := d.capture(func() { d.emitBlock(d.cfg.blocks[f], false) })
			d.env = saved
			d.emitted[f] = true
			d.emit(&If{Cond: negate(cond), Then: body})
			d.setAcc(undefinedExpr())
			return hi
		}
	}
	// A guard whose fallthrough arm [f,t) is a closed terminal region (for
	// example a self-contained try/catch whose normal and catch paths both
	// return) is an early-exit branch: if (!cond) { arm }, then control
	// continues at the taken target t. This generalizes the single-block
	// early-exit guard above to arms containing try/catch or several blocks
	// that never fall through to t.
	if lp == nil && t > f && t <= hi && f < len(d.cfg.blocks) && !d.emitted[f] {
		if d.terminalArmRange(i, f, t) {
			saved := d.env.clone()
			body := d.capture(func() { d.emitRange(f, t, lp) })
			d.env = saved
			d.emit(&If{Cond: negate(cond), Then: body})
			d.setAcc(undefinedExpr())
			return t
		}
	}
	// A forward branch that leaves the current emission range to a normal
	// outer target keeps the condition visible as an explicit guard. The
	// linearFlow stays in this range and the target is emitted by the
	// enclosing walk or the coverage pass. An enclosing forward-conditional
	// region also supplies the target's merged register/accumulator state.
	armJoin := -1
	if t > hi && !guardArmCondUnsafe(cond) {
		armJoin = d.guardArmJoin(i, t, f, hi)
	}
	if t > hi && armJoin < 0 && f == i+1 && !isIteratorCloseGuard(cond) && (d.forwardExitFor(t) != nil || d.conditionalExitTarget(t) && d.ownedByEnclosingRange(t)) {
		var then []Stmt
		if d.forwardExitFor(t) != nil {
			then = d.forwardExitStmts(i, t)
		} else if st, ok := d.terminalExitStmts(i, t); ok {
			then = st
		} else {
			d.materializeExitRegs(i)
			then = []Stmt{d.gotoStmt(t)}
		}
		d.emit(&If{Cond: cond, Then: then})
		return f
	}
	join := d.cfg.ipdom[i]
	if join <= i || join > hi || join > len(d.cfg.blocks) {
		if j := d.tryGuardJoin(i, t, f, hi); j > 0 {
			join = j
		}
	}
	if join <= i || join > hi || join > len(d.cfg.blocks) {
		if armJoin < 0 && !guardArmCondUnsafe(cond) {
			armJoin = d.guardArmJoin(i, t, f, hi)
		}
		if armJoin > i && armJoin <= len(d.cfg.blocks) {
			join = armJoin
		}
	}
	if join <= i || join > len(d.cfg.blocks) || (join > hi && join != armJoin) {
		// No usable join: flushPath emits the condition and both successors.
		return d.flushPath(cond, t, f, hi, lp)
	}
	if t < i && t != f {
		// Irreducible backward edge: no structured form exists, but the edge
		// must stay visible.
		d.emit(&Comment{Text: "backward conditional jump"})
		d.emitExplicitConditional(cond, t, f)
		return -1
	}
	if next, ok := d.emitSharedTargetArm(cond, i, t, f, join, hi, lp); ok {
		return next
	}
	// Materialize branch-written registers and the accumulator.
	lo := min4(i+1, t, f, join)
	hii := max4(i+1, t, f, join)
	regs := d.cfg.writtenRegs(lo, hii)
	subst := d.materializeSubst(regs)
	cond = replaceExprMap(cond, subst)
	d.env.acc = replaceExprMap(d.env.acc, subst)
	// The pre-branch materialization above stays complete: an arm may read a
	// register that is dead after the join. Only registers the join still
	// observes need an arm writeback.
	writeback := d.liveRegsAt(join, regs)
	accName := ""
	if d.accLiveAt(join) {
		accName = fmt.Sprintf("$acc%d", d.tempN)
		d.tempN++
		d.setLet(accName, d.acc())
	}
	base := d.env.clone()
	if accName != "" {
		base.acc = varExpr(accName)
	}

	var thenStmts, elseStmts []Stmt
	if t == join {
		thenStmts = d.captureArm(writeback, accName, base, f, join, lp)
		d.emit(&If{Cond: negate(cond), Then: thenStmts})
	} else if f == join {
		thenStmts = d.captureArm(writeback, accName, base, t, join, lp)
		d.emit(&If{Cond: cond, Then: thenStmts})
	} else {
		thenStmts = d.captureArm(writeback, accName, base, t, join, lp)
		elseStmts = d.captureArm(writeback, accName, base, f, join, lp)
		d.emit(&If{Cond: cond, Then: thenStmts, Else: elseStmts})
	}
	// Every written register keeps its canonical name so a later read never
	// picks up a stale arm expression, even when its writeback was skipped.
	for r := range regs {
		name := d.regName(r)
		if base.names != nil && base.names[r] != "" {
			name = base.names[r]
		}
		d.declare(name)
		d.env.reg[r] = varExpr(name)
		if d.env.names == nil {
			d.env.names = map[uint32]string{}
		}
		d.env.names[r] = name
	}
	if accName != "" {
		d.env.acc = varExpr(accName)
	} else {
		// The join never reads the accumulator before overwriting it.
		d.setAcc(undefinedExpr())
	}
	return join
}

func (d *dctx) immediateTerminal(i int) bool {
	if i < 0 || i >= len(d.cfg.blocks) || !d.cfg.reachable[i] {
		return false
	}
	blk := d.cfg.blocks[i]
	if len(blk.insts) == 0 {
		return false
	}
	return isTerminator(blk.insts[len(blk.insts)-1])
}

func isVar(e Expr, name string) bool {
	v, ok := e.(*Var)
	return ok && v.Name == name
}

// stmtsFallThrough reports whether a statement list can complete normally.
// It is conservative for constructs whose fallthrough is not obvious: only a
// trailing terminal statement, or a try/if whose every exit terminates, is
// known not to reach the following statement.
func stmtsFallThrough(stmts []Stmt) bool {
	if len(stmts) == 0 {
		return true
	}
	switch x := stmts[len(stmts)-1].(type) {
	case *Return, *Throw, *Break, *Continue, *labeledBreak, *labeledContinue, *Goto:
		return false
	case *Try:
		if len(x.Finally) > 0 && !stmtsFallThrough(x.Finally) {
			return false
		}
		if stmtsFallThrough(x.Body) {
			return true
		}
		for _, c := range x.Catches {
			if stmtsFallThrough(c.Body) {
				return true
			}
		}
		return false
	case *If:
		if len(x.Else) == 0 {
			return true
		}
		return stmtsFallThrough(x.Then) || stmtsFallThrough(x.Else)
	}
	return true
}

func endsTerminal(stmts []Stmt) bool {
	if len(stmts) == 0 {
		return false
	}
	switch stmts[len(stmts)-1].(type) {
	case *Return, *Throw, *Break, *Continue, *labeledBreak, *labeledContinue, *Goto, *RawStmt:
		return true
	}
	return false
}

func (d *dctx) take() []Stmt {
	s := d.stmts
	d.stmts = nil
	return s
}

// terminalArmRange reports whether [f,t) is a closed early-exit arm for the
// conditional at i: every reachable block stays inside the range, no normal
// edge enters from outside except the guard, every exit is terminal, and every
// contained try lies wholly inside the arm. The arm can then be emitted inside
// if (!cond) without leaving an unstructured jump.
func (d *dctx) terminalArmRange(i, f, t int) bool {
	if d == nil || d.cfg == nil || f <= i || t <= f || t > len(d.cfg.blocks) {
		return false
	}
	blocks := d.cfg.blocks
	for b := f; b < t; b++ {
		if !d.cfg.reachable[b] {
			continue
		}
		if d.emitted[b] {
			return false
		}
		for _, p := range blocks[b].pred {
			if p >= f && p < t {
				continue
			}
			if p == i {
				continue
			}
			if p >= 0 && p < len(d.cfg.reachable) && d.cfg.reachable[p] {
				return false
			}
		}
		for _, s := range blocks[b].succ {
			if s < f || s >= t {
				return false
			}
		}
		if len(blocks[b].succ) == 0 && !d.cfg.blockEndsTerminal(b) {
			return false
		}
	}
	for ti := range d.cfg.tries {
		reg := &d.cfg.tries[ti]
		protectedOverlap := reg.blockStart < t && reg.blockEnd > f
		if protectedOverlap && (reg.blockStart < f || reg.blockEnd > t) {
			// Only an enclosing try that covers the whole arm and keeps its
			// handlers outside can continue to surround it.
			if !(reg.blockStart <= f && reg.blockEnd >= t) {
				return false
			}
		}
		for _, h := range reg.catches {
			end := d.cfg.handlerBodyEnd(h)
			if h.start >= t || end <= f {
				continue
			}
			// A handler entry reachable through normal control flow is shared
			// continuation code rather than an exception-only catch; keep the
			// explicit diagnostic instead of folding it into an if arm.
			if h.start >= f && h.start < t {
				for _, p := range blocks[h.start].pred {
					if p >= 0 && p < len(d.cfg.reachable) && d.cfg.reachable[p] {
						return false
					}
				}
			}
			contained := reg.blockStart >= f && reg.blockEnd <= t &&
				h.start >= reg.blockEnd && h.start >= f && end <= t
			if contained {
				continue
			}
			if protectedOverlap || (reg.blockStart >= f && reg.blockEnd <= t) {
				return false
			}
			if !(reg.blockStart <= f && reg.blockEnd >= t) {
				return false
			}
		}
	}
	return true
}

// armBlockSet returns the blocks in [start, stop) reachable from start via
// normal CFG edges without leaving that range. A conditional arm must not
// linearly emit blocks that belong only to the other arm, so the caller hides
// blocks outside this set while emitting the arm. A start that is already the
// stop boundary, unreachable, or out of range yields a nil set meaning there
// is no arm body to emit.
func (d *dctx) armBlockSet(start, stop int) map[int]bool {
	blocks := d.cfg.blocks
	if start < 0 || start >= len(blocks) || stop > len(blocks) || start >= stop || !d.cfg.reachable[start] {
		return nil
	}
	set := map[int]bool{}
	stack := []int{start}
	for len(stack) > 0 {
		x := stack[len(stack)-1]
		stack = stack[:len(stack)-1]
		if x < start || x >= stop || !d.cfg.reachable[x] || set[x] {
			continue
		}
		set[x] = true
		for _, s := range blocks[x].succ {
			if s >= start && s < stop {
				stack = append(stack, s)
			}
		}
		for _, s := range d.cfg.exceptionSuccessors(x) {
			if s >= start && s < stop && d.armOwnsHandler(s, start, stop) {
				stack = append(stack, s)
			}
		}
	}
	if !set[start] {
		return nil
	}
	return set
}

// armOwnsHandler reports whether a handler entry belongs to a try fully
// contained in the arm [start,stop). Handlers of enclosing protected ranges
// are owned by that range's try emitter; emitting them inside one conditional
// arm would duplicate the catch and leave the outer try without a handler.
func (d *dctx) armOwnsHandler(handlerBlock, start, stop int) bool {
	hidx, ok := d.cfg.handlerAt[handlerBlock]
	if !ok || hidx < 0 || hidx >= len(d.cfg.handlers) {
		return false
	}
	h := d.cfg.handlers[hidx]
	if h.tryIndex < 0 || h.tryIndex >= len(d.cfg.tries) {
		return false
	}
	reg := &d.cfg.tries[h.tryIndex]
	return reg.blockStart >= start && reg.blockEnd <= stop
}

// armCrossesInto reports whether the arm starting at start reaches any block
// in [thenLo, join) before leaving the current range. A true result means the
// target arm is a shared continuation rather than an exclusive then-branch.
func (d *dctx) armCrossesInto(start, thenLo, join int) bool {
	blocks := d.cfg.blocks
	if start < 0 || start >= len(blocks) || thenLo <= start || join > len(blocks) || thenLo >= join {
		return false
	}
	seen := map[int]bool{}
	stack := []int{start}
	for len(stack) > 0 {
		x := stack[len(stack)-1]
		stack = stack[:len(stack)-1]
		if x < start || x >= join || !d.cfg.reachable[x] || seen[x] {
			continue
		}
		seen[x] = true
		for _, s := range blocks[x].succ {
			if s >= thenLo && s < join {
				return true
			}
			if s >= start && s < thenLo {
				stack = append(stack, s)
			}
		}
	}
	return false
}

// emitSharedTargetArm emits the linearFlow arm of a conditional whose target
// t is shared with that arm: the branch taken edge lands on t, and the
// linearFlow arm can also reach t. The guard covers only [f,t); the enclosing
// walk resumes at t so the shared continuation is emitted once with the merged
// environment. It returns false when the shape is not this shared-target form.
func (d *dctx) emitSharedTargetArm(cond Expr, i, t, f, join, hi int, lp *loop) (int, bool) {
	if f != i+1 || t <= f || t >= join || join > hi || t >= len(d.cfg.blocks) {
		return 0, false
	}
	if !d.cfg.reachable[t] || d.emitted[t] {
		return 0, false
	}
	if _, ok := d.cfg.tryAt[t]; ok {
		return 0, false
	}
	if _, ok := d.cfg.handlerAt[t]; ok {
		return 0, false
	}
	if !d.armCrossesInto(f, t, join) {
		return 0, false
	}
	// Include writes in the shared continuation [t, join) so a register that
	// one edge overwrites and the other jump edge preserves is materialized
	// to its canonical name before the branch; otherwise the jump edge skips
	// the assignment and the join loses its value.
	regs := d.cfg.writtenRegs(f, join)
	subst := d.materializeSubst(regs)
	cond = replaceExprMap(cond, subst)
	d.env.acc = replaceExprMap(d.env.acc, subst)
	writeback := d.liveRegsAt(t, regs)
	accName := ""
	if d.accLiveAt(t) {
		accName = fmt.Sprintf("$acc%d", d.tempN)
		d.tempN++
		d.setLet(accName, d.acc())
	}
	base := d.env.clone()
	if accName != "" {
		base.acc = varExpr(accName)
	}
	savedTerm := d.allowTerminalExit
	d.allowTerminalExit = true
	body := d.captureArm(writeback, accName, base, f, t, lp)
	d.allowTerminalExit = savedTerm
	if len(body) > 0 {
		d.emit(&If{Cond: negate(cond), Then: body})
	}
	for rr := range regs {
		name := d.regName(rr)
		if base.names != nil && base.names[rr] != "" {
			name = base.names[rr]
		}
		d.declare(name)
		d.env.reg[rr] = varExpr(name)
		if d.env.names == nil {
			d.env.names = map[uint32]string{}
		}
		d.env.names[rr] = name
	}
	if accName != "" {
		d.env.acc = varExpr(accName)
	} else {
		d.setAcc(undefinedExpr())
	}
	return t, true
}

// captureArm emits one structured conditional arm from start to stop. Blocks
// in the range that are unreachable from start belong to the sibling arm or a
// later construct, so they are hidden for the duration of the capture instead
// of being emitted with this arm's environment.
func (d *dctx) captureArm(regs map[uint32]bool, accName string, base *env, start, stop int, lp *loop) []Stmt {
	set := d.armBlockSet(start, stop)
	return d.captureBranch(regs, accName, base, func() {
		if set == nil {
			return
		}
		var hidden []int
		for x := start; x < stop && x < len(d.cfg.blocks); x++ {
			if set[x] || d.emitted[x] {
				continue
			}
			d.emitted[x] = true
			hidden = append(hidden, x)
		}
		defer func() {
			for _, x := range hidden {
				d.emitted[x] = false
			}
		}()
		d.emitRange(start, stop, lp)
	})
}

// captureBranch emits one arm of a conditional from a cloned base environment
// and returns its statements. A non-terminal arm writes the registers and the
// accumulator it changed back to their canonical names before merging at the
// join; a terminal arm never reaches the join and needs no writeback. regs is
// the writeback set the join still observes, and an empty accName means the
// join never reads the accumulator, so the arm writes none back.
func (d *dctx) captureBranch(regs map[uint32]bool, accName string, base *env, fn func()) []Stmt {
	d.env = base.clone()
	saved := d.stmts
	d.stmts = nil
	d.pushScope()
	defer d.popScope()
	fn()
	if !endsTerminal(d.stmts) {
		for _, rr := range scope(regs) {
			name := d.regName(rr)
			if base != nil && base.names != nil && base.names[rr] != "" {
				name = base.names[rr]
			}
			cur, ok := d.env.reg[rr]
			if ok && !isVar(cur, name) {
				d.stmts = append(d.stmts, &Assign{Target: varExpr(name), Value: cur})
				d.env.reg[rr] = varExpr(name)
				if d.env.names == nil {
					d.env.names = map[uint32]string{}
				}
				d.env.names[rr] = name
			}
		}
		if accName != "" && d.env.acc != nil && !isVar(d.env.acc, accName) {
			d.stmts = append(d.stmts, &Assign{Target: varExpr(accName), Value: d.env.acc})
		}
	}
	out := d.stmts
	d.stmts = saved
	return out
}

func (d *dctx) materialize(regs map[uint32]bool) {
	var list []int
	for r := range regs {
		list = append(list, int(r))
	}
	sort.Ints(list)
	for _, rr := range list {
		r := uint32(rr)
		name := d.activeRegName(r)
		cur, ok := d.env.reg[r]
		if ok {
			if v, isVar := cur.(*Var); isVar && v.Name == name {
				d.declare(name)
				if d.env.names == nil {
					d.env.names = map[uint32]string{}
				}
				d.env.names[r] = name
				continue
			}
			d.setLet(name, cur)
		} else {
			if !d.decls[name] {
				d.setLet(name, nil)
			}
		}
		d.env.reg[r] = varExpr(name)
		if d.env.names == nil {
			d.env.names = map[uint32]string{}
		}
		d.env.names[r] = name
	}
}

// materializeSubst canonicalizes the listed registers into their source names
// and returns a map from the expression that was stored in a register to the
// canonical variable that now holds it. A branch condition built before
// materialization can be rewritten with the map so it reads the new value
// instead of an expression that aliases the overwritten variable name.
func (d *dctx) materializeSubst(regs map[uint32]bool) map[Expr]Expr {
	var list []int
	for r := range regs {
		list = append(list, int(r))
	}
	sort.Ints(list)
	assigned := map[string]bool{}
	for _, rr := range list {
		r := uint32(rr)
		name := d.activeRegName(r)
		if cur, ok := d.env.reg[r]; ok {
			if v, isVar := cur.(*Var); isVar && v.Name == name {
				continue
			}
		}
		assigned[name] = true
	}
	var subst map[Expr]Expr
	for _, rr := range list {
		r := uint32(rr)
		name := d.activeRegName(r)
		cur, ok := d.env.reg[r]
		if ok {
			if v, isVar := cur.(*Var); isVar && v.Name == name {
				d.declare(name)
				if d.env.names == nil {
					d.env.names = map[uint32]string{}
				}
				d.env.names[r] = name
				continue
			}
			d.setLet(name, cur)
			// Only rewrite a condition when leaving this expression in place
			// could observe one of the variables these materializations assign.
			// Self-aliasing expressions such as `v0 = v0.pageParams` need the
			// canonical variable; ordinary reads like `want.parameters` keep the
			// cleaner original expression and let dead copies collapse.
			if cur != nil {
				aliases := false
				for target := range assigned {
					if exprMentionsIdent(cur, target) {
						aliases = true
						break
					}
				}
				if aliases {
					if subst == nil {
						subst = map[Expr]Expr{}
					}
					subst[cur] = varExpr(name)
				}
			}
		} else {
			if !d.decls[name] {
				d.setLet(name, nil)
			}
		}
		d.env.reg[r] = varExpr(name)
		if d.env.names == nil {
			d.env.names = map[uint32]string{}
		}
		d.env.names[r] = name
	}
	return subst
}

// replaceExprMap returns a copy of e with the materialization substitutions
// applied. It never mutates e in place: the same expression nodes may already
// be referenced by emitted statements, so in-place rewriting would change
// earlier output when a register is materialized later.
func replaceExprMap(e Expr, subst map[Expr]Expr) Expr {
	if e == nil || len(subst) == 0 {
		return e
	}
	if repl, ok := subst[e]; ok {
		return repl
	}
	switch x := e.(type) {
	case *Const, *Var, *Raw, *Arrow:
		return e
	case *Prop:
		obj := replaceExprMap(x.Obj, subst)
		if obj == x.Obj {
			return e
		}
		cp := *x
		cp.Obj = obj
		return &cp
	case *Index:
		obj := replaceExprMap(x.Obj, subst)
		idx := replaceExprMap(x.Idx, subst)
		if obj == x.Obj && idx == x.Idx {
			return e
		}
		cp := *x
		cp.Obj, cp.Idx = obj, idx
		return &cp
	case *Call:
		callee := replaceExprMap(x.Callee, subst)
		args, changed := replaceExprSlice(x.Args, subst)
		if callee == x.Callee && !changed {
			return e
		}
		cp := *x
		cp.Callee, cp.Args = callee, args
		return &cp
	case *New:
		callee := replaceExprMap(x.Callee, subst)
		args, changed := replaceExprSlice(x.Args, subst)
		if callee == x.Callee && !changed {
			return e
		}
		cp := *x
		cp.Callee, cp.Args = callee, args
		return &cp
	case *Bin:
		l := replaceExprMap(x.L, subst)
		r := replaceExprMap(x.R, subst)
		if l == x.L && r == x.R {
			return e
		}
		cp := *x
		cp.L, cp.R = l, r
		return &cp
	case *Un:
		inner := replaceExprMap(x.X, subst)
		if inner == x.X {
			return e
		}
		cp := *x
		cp.X = inner
		return &cp
	case *Ternary:
		cond := replaceExprMap(x.Cond, subst)
		then := replaceExprMap(x.Then, subst)
		els := replaceExprMap(x.Else, subst)
		if cond == x.Cond && then == x.Then && els == x.Else {
			return e
		}
		cp := *x
		cp.Cond, cp.Then, cp.Else = cond, then, els
		return &cp
	case *ObjectLit:
		fields := make([]ObjectField, len(x.Fields))
		changed := false
		for i, f := range x.Fields {
			fields[i] = f
			if v := replaceExprMap(f.Value, subst); v != f.Value {
				fields[i].Value = v
				changed = true
			}
		}
		if !changed {
			return e
		}
		cp := *x
		cp.Fields = fields
		return &cp
	case *ArrayLit:
		elems, changed := replaceExprSlice(x.Elems, subst)
		if !changed {
			return e
		}
		cp := *x
		cp.Elems = elems
		return &cp
	case *Await:
		inner := replaceExprMap(x.X, subst)
		if inner == x.X {
			return e
		}
		cp := *x
		cp.X = inner
		return &cp
	case *Cast:
		inner := replaceExprMap(x.X, subst)
		if inner == x.X {
			return e
		}
		cp := *x
		cp.X = inner
		return &cp
	case *ProtocolExpr:
		target := replaceExprMap(x.Target, subst)
		if target == x.Target {
			return e
		}
		cp := *x
		cp.Target = target
		return &cp
	}
	return e
}

func replaceExprSlice(elems []Expr, subst map[Expr]Expr) ([]Expr, bool) {
	var out []Expr
	for i, el := range elems {
		next := replaceExprMap(el, subst)
		if next == el {
			if out != nil {
				out[i] = next
			}
			continue
		}
		if out == nil {
			out = make([]Expr, len(elems))
			copy(out, elems)
		}
		out[i] = next
	}
	if out == nil {
		return elems, false
	}
	return out, true
}

// splitLoopCondition turns the common while(true) shape
//
//	if (exitCond) break;
//	body
//
// into while (!exitCond) { body }. Only a leading unconditional break guard is
// rewritten; more complex loop shapes keep while (true).
func splitLoopCondition(body []Stmt) (Expr, []Stmt) {
	if len(body) == 0 {
		return nil, body
	}
	guard, ok := body[0].(*If)
	if !ok || len(guard.Else) != 0 || len(guard.Then) != 1 {
		return nil, body
	}
	if _, ok := guard.Then[0].(*Break); !ok {
		return nil, body
	}
	return negate(guard.Cond), body[1:]
}

// hasLoopContinue reports whether stmts contain a continue for the loop that
// owns them. Continuations bound to a nested loop are not part of the owning
// loop's level, so nested loop bodies are not descended into, except for
// labeled continues: those target an enclosing loop and can bypass a trailing
// guard of the owning loop even from inside a nested loop.
func hasLoopContinue(stmts []Stmt) bool {
	for _, s := range stmts {
		switch x := s.(type) {
		case *Continue, *labeledContinue:
			return true
		case *If:
			if hasLoopContinue(x.Then) || hasLoopContinue(x.Else) {
				return true
			}
		case *Try:
			if hasLoopContinue(x.Body) {
				return true
			}
			for _, c := range x.Catches {
				if hasLoopContinue(c.Body) {
					return true
				}
			}
			if hasLoopContinue(x.Finally) {
				return true
			}
		case *While:
			if hasLabeledContinue(x.Body) {
				return true
			}
		case *DoWhile:
			if hasLabeledContinue(x.Body) {
				return true
			}
		case *For:
			if hasLabeledContinue(x.Init) || hasLabeledContinue(x.Post) || hasLabeledContinue(x.Body) {
				return true
			}
		case *ForOf:
			if hasLabeledContinue(x.Body) {
				return true
			}
		case *Switch:
			for _, c := range x.Cases {
				if hasLabeledContinue(c.Body) {
					return true
				}
			}
		}
	}
	return false
}

// hasLabeledContinue reports whether stmts contain a labeled continue at any
// nesting depth.
func hasLabeledContinue(stmts []Stmt) bool {
	for _, s := range stmts {
		switch x := s.(type) {
		case *labeledContinue:
			return true
		case *If:
			if hasLabeledContinue(x.Then) || hasLabeledContinue(x.Else) {
				return true
			}
		case *While:
			if hasLabeledContinue(x.Body) {
				return true
			}
		case *DoWhile:
			if hasLabeledContinue(x.Body) {
				return true
			}
		case *For:
			if hasLabeledContinue(x.Init) || hasLabeledContinue(x.Post) || hasLabeledContinue(x.Body) {
				return true
			}
		case *ForOf:
			if hasLabeledContinue(x.Body) {
				return true
			}
		case *Switch:
			for _, c := range x.Cases {
				if hasLabeledContinue(c.Body) {
					return true
				}
			}
		case *Try:
			if hasLabeledContinue(x.Body) {
				return true
			}
			for _, c := range x.Catches {
				if hasLabeledContinue(c.Body) {
					return true
				}
			}
			if hasLabeledContinue(x.Finally) {
				return true
			}
		}
	}
	return false
}

// splitTrailingLoopCondition turns the while(true) shape
//
//	body
//	if (exitCond) break;
//
// into do { body } while (!exitCond). The guard must be the last statement and
// must be the only loop-level exit test: a continue would skip the guard under
// while (true) but evaluate it under do-while, so any loop-level continue keeps
// the original form.
func splitTrailingLoopCondition(body []Stmt) (Expr, []Stmt) {
	if len(body) == 0 {
		return nil, body
	}
	guard, ok := body[len(body)-1].(*If)
	if !ok || len(guard.Else) != 0 || len(guard.Then) != 1 {
		return nil, body
	}
	if _, ok := guard.Then[0].(*Break); !ok {
		return nil, body
	}
	if hasLoopContinue(body[:len(body)-1]) {
		return nil, body
	}
	return negate(guard.Cond), body[:len(body)-1]
}

// loopStatement rebuilds the loop header from the statements emitted for a
// loop body. A leading break guard becomes a while condition; otherwise a
// trailing break guard becomes a do-while condition. Unrecognized shapes stay
// while (true) so the emitted code keeps the original behavior. A for header is
// never recovered: hoisting an update into the header would change whether a
// continue evaluates it.
func loopStatement(body []Stmt) Stmt {
	if cond, rest := splitLoopCondition(body); cond != nil {
		return &While{Cond: cond, Body: rest}
	}
	if cond, rest := splitTrailingLoopCondition(body); cond != nil {
		return &DoWhile{Cond: cond, Body: rest}
	}
	return &While{Body: body}
}

func (d *dctx) emitLoop(l *loop) {
	regs := d.cfg.writtenRegs(l.header, l.end)
	d.materialize(regs)
	// A jump that cannot become a continue lands on the loop header, so the
	// label belongs before the loop statement, not inside the body. An inner
	// loop can also discover a labeled break/continue targeting this loop while
	// the body is being emitted, so decide the label after the capture.
	if d.suppressLabels == nil {
		d.suppressLabels = map[int]bool{}
	}
	d.suppressLabels[l.header] = true
	old := d.loop
	d.loop = l
	d.loopStack = append(d.loopStack, l)
	headNames := map[uint32]string{}
	for rr := range regs {
		if d.env.names != nil && d.env.names[rr] != "" {
			headNames[rr] = d.env.names[rr]
		} else {
			headNames[rr] = d.regName(rr)
		}
	}
	body := d.capture(func() {
		d.emitRange(l.header, l.end, l)
	})
	d.loopStack = d.loopStack[:len(d.loopStack)-1]
	delete(d.suppressLabels, l.header)
	headerLabel := d.needsLabel(l.header)
	// Straight-line local writes stay symbolic while a block is emitted.
	// Materialize them at the loop backedge, before the trailing continue, or
	// the body would appear empty and the loop would lose its computations.
	// Only registers live at the header are observable on the next iteration;
	// a dead one is overwritten before any read back at the header.
	live := d.liveRegsAt(l.header, regs)
	var updates []Stmt
	for _, rr := range scope(live) {
		name := headNames[rr]
		if name == "" {
			name = d.regName(rr)
		}
		cur, ok := d.env.reg[rr]
		if !ok || isVar(cur, name) {
			continue
		}
		updates = append(updates, &Assign{Target: varExpr(name), Value: cur})
		d.env.reg[rr] = varExpr(name)
		if d.env.names == nil {
			d.env.names = map[uint32]string{}
		}
		d.env.names[rr] = name
	}
	if len(updates) > 0 {
		if n := len(body); n > 0 {
			if _, ok := body[n-1].(*Continue); ok {
				body = append(body[:n-1], append(updates, body[n-1])...)
			} else {
				body = append(body, updates...)
			}
		} else {
			body = append(body, updates...)
		}
	}
	d.loop = old
	// Reaching the end of a while(true) body already continues the loop.
	if n := len(body); n > 0 {
		if _, ok := body[n-1].(*Continue); ok {
			body = body[:n-1]
		}
	}
	st := loopStatement(body)
	st = d.recoverFor(st, l)
	st = d.recoverForOf(st)
	_, forLoop := st.(*For)
	_, forOf := st.(*ForOf)
	_, doWhile := st.(*DoWhile)
	keepLatch := func(target int) bool {
		if forLoop || forOf {
			return true
		}
		if doWhile || target <= 0 || target >= len(d.cfg.blocks) {
			return false
		}
		b := d.cfg.blocks[target]
		if len(b.insts) != 1 {
			return false
		}
		last := b.insts[0]
		return last.Insn != nil && last.Insn.Jump && !last.Insn.Cond
	}
	st = d.resolveLatchContinues(st, keepLatch)
	if headerLabel {
		d.emitLabel(l.header, "")
	}
	d.emit(st)
	// After a while(true), the environment is whatever the body left in
	// materialized variables.
	for _, r := range scope(regs) {
		name := headNames[r]
		if name == "" {
			name = d.regName(r)
		}
		d.declare(name)
		d.env.reg[r] = varExpr(name)
		if d.env.names == nil {
			d.env.names = map[uint32]string{}
		}
		d.env.names[r] = name
	}
	d.setAcc(undefinedExpr())
}

// loopLatchTarget reports whether a jump from block from to block target is a
// conditional continue through the loop's update block. The latch must end in
// an unconditional jump back to the header, and from and target must share
// their try/handler context so the continue cannot cross an exception region.
func (d *dctx) loopLatchTarget(lp *loop, from, target int) bool {
	if lp == nil || target != lp.latch || target == lp.header {
		return false
	}
	if target <= 0 || target >= len(d.cfg.blocks) || !d.cfg.reachable[target] {
		return false
	}
	if !lp.body.has(target) || !lp.body.has(from) {
		return false
	}
	if from < 0 || from >= len(d.cfg.blocks) {
		return false
	}
	b := d.cfg.blocks[target]
	if !latchUpdateOnly(b, lp.header, d.cfg.blockAtOffset) {
		return false
	}
	return d.latchJumpContext(from, target)
}

// latchUpdateOnly reports whether block b contains only straight-line loop
// update instructions followed by the unconditional jump back to header. A
// latch that carries real body work (calls, property stores, branches) is a
// branch target for that body, not a continue shortcut; treating it as continue
// would skip the body.
func latchUpdateOnly(b *block, header int, target func(int) int) bool {
	if b == nil || len(b.insts) == 0 {
		return false
	}
	last := b.insts[len(b.insts)-1]
	if last.Insn == nil || last.Unknown || !last.Insn.Jump || last.Insn.Cond {
		return false
	}
	if target(last.Target) != header {
		return false
	}
	for k := range len(b.insts) - 1 {
		in := &b.insts[k]
		if in.Insn == nil || in.Unknown || in.Insn.Jump {
			return false
		}
		switch baseMnemonic(in.Insn.Mnemonic) {
		case "nop", "mov", "lda", "ldai", "fldai", "sta", "ldtrue", "ldfalse",
			"ldundefined", "ldnull", "inc", "dec", "neg", "not",
			"add", "sub", "mul", "div", "mod", "add2", "sub2", "mul2", "div2", "mod2",
			"tonumeric", "tonumber":
		default:
			return false
		}
	}
	return true
}

// latchJumpContext guards a jump-to-latch continue against exception
// boundaries. Leaving a non-finalizer try on a normal continue is allowed
// (catch clauses only run for throws), and a shared continuation block that
// also hosts a catch handler is allowed when normal flow reaches it. Crossing
// a finalizer or jumping into an exception-only handler is rejected.
func (d *dctx) latchJumpContext(from, target int) bool {
	for ti := range d.cfg.tries {
		tr := &d.cfg.tries[ti]
		inFrom := from >= tr.blockStart && from < tr.blockEnd
		inTo := target >= tr.blockStart && target < tr.blockEnd
		if inFrom == inTo {
			continue
		}
		if !inFrom || target < tr.blockEnd {
			return false
		}
		for _, h := range tr.catches {
			if h.finalizer {
				return false
			}
		}
	}
	for _, h := range d.cfg.handlers {
		end := d.cfg.handlerBodyEnd(h)
		inFrom := from >= h.start && from < end
		inTo := target >= h.start && target < end
		if inFrom == inTo {
			continue
		}
		if inTo {
			tr := &d.cfg.tries[h.tryIndex]
			if !d.handlerSharedWithNormal(h, tr) {
				return false
			}
		}
	}
	return true
}

// resolveLatchContinues turns latch continue markers into real continues when
// the loop was reconstructed as a for statement. When the loop keeps its while
// shape, the update block stays at the bottom of the body, so each marker
// becomes an explicit goto to that block instead of skipping the update.
func (d *dctx) resolveLatchContinues(s Stmt, keep func(int) bool) Stmt {
	resolveList := func(list []Stmt) []Stmt {
		for i, s := range list {
			if c, isCont := s.(*Continue); isCont && c.Latch {
				if keep(c.Target) {
					continue
				}
				if c.Target > 0 {
					list[i] = d.gotoStmt(c.Target)
				}
				continue
			}
			list[i] = d.resolveLatchContinues(s, keep)
		}
		return list
	}
	switch x := s.(type) {
	case *If:
		x.Then = resolveList(x.Then)
		x.Else = resolveList(x.Else)
	case *While:
		x.Body = resolveList(x.Body)
	case *DoWhile:
		x.Body = resolveList(x.Body)
	case *For:
		x.Init = resolveList(x.Init)
		x.Post = resolveList(x.Post)
		x.Body = resolveList(x.Body)
	case *ForOf:
		x.Body = resolveList(x.Body)
	case *Switch:
		for i := range x.Cases {
			x.Cases[i].Body = resolveList(x.Cases[i].Body)
		}
	case *Try:
		x.Body = resolveList(x.Body)
		for i := range x.Catches {
			x.Catches[i].Body = resolveList(x.Catches[i].Body)
		}
		x.Finally = resolveList(x.Finally)
	}
	return s
}

// ancestorLoopJump turns a jump that leaves the current loop into a labeled
// break/continue when its target is an enclosing loop's header or exit. The
// enclosing loop is labeled with its block-derived name before it is emitted.
func (d *dctx) ancestorLoopJump(lp *loop, t int) (Stmt, bool) {
	cur := -1
	for i, v := range slices.Backward(d.loopStack) {
		if v == lp {
			cur = i
			break
		}
	}
	if cur < 0 {
		return nil, false
	}
	for i := cur - 1; i >= 0; i-- {
		anc := d.loopStack[i]
		if t == anc.header {
			if label := d.markJumpTarget(anc.header); label != "" {
				return &labeledContinue{Label: label}, true
			}
		}
		if t == anc.end {
			if label := d.markJumpTarget(anc.header); label != "" {
				return &labeledBreak{Label: label}, true
			}
		}
	}
	return nil, false
}

func scope(regs map[uint32]bool) []uint32 {
	out := make([]uint32, 0, len(regs))
	for r := range regs {
		out = append(out, r)
	}
	slices.Sort(out)
	return out
}

func (d *dctx) capture(f func()) []Stmt {
	saved := d.stmts
	d.stmts = nil
	d.pushScope()
	defer d.popScope()
	f()
	out := d.stmts
	d.stmts = saved
	return out
}

func negate(e Expr) Expr {
	if u, ok := e.(*Un); ok && u.Op == "!" {
		return u.X
	}
	if u, ok := e.(*Un); ok && u.Op == "!!" {
		return &Un{Op: "!", X: u.X}
	}
	if b, ok := e.(*Bin); ok {
		switch b.Op {
		case "==":
			return &Bin{Op: "!=", L: b.L, R: b.R}
		case "!=":
			return &Bin{Op: "==", L: b.L, R: b.R}
		case "===":
			return &Bin{Op: "!==", L: b.L, R: b.R}
		case "!==":
			return &Bin{Op: "===", L: b.L, R: b.R}
		}
	}
	return &Un{Op: "!", X: e}
}

// baseMnemonic strips the extended-encoding prefixes so the decompiler can
// handle wide.* and deprecated.* forms through their base instruction. The
// callruntime.* namespace names runtime helpers and is left untouched.
func baseMnemonic(m string) string {
	if after, ok := strings.CutPrefix(m, "wide."); ok {
		return after
	}
	if after, ok := strings.CutPrefix(m, "deprecated."); ok {
		return after
	}
	return m
}

func (d *dctx) branchCond(in *isa.Inst) Expr {
	m := baseMnemonic(in.Insn.Mnemonic)
	a := d.acc()
	switch m {
	case "jnez":
		return a
	case "jeqz", "jstricteqz":
		return negate(a)
	case "jnstricteqz":
		return a
	case "jeqnull":
		return &Bin{Op: "===", L: a, R: nullExpr()}
	case "jnenull":
		return &Bin{Op: "!==", L: a, R: nullExpr()}
	case "jequndefined":
		return &Bin{Op: "===", L: a, R: undefinedExpr()}
	case "jneundefined":
		return &Bin{Op: "!==", L: a, R: undefinedExpr()}
	case "jeq", "jne", "jlt", "jgt", "jle", "jge", "jstricteq", "jnstricteq":
		var op string
		switch m {
		case "jeq":
			op = "=="
		case "jne":
			op = "!="
		case "jlt":
			op = "<"
		case "jgt":
			op = ">"
		case "jle":
			op = "<="
		case "jge":
			op = ">="
		case "jstricteq":
			op = "==="
		case "jnstricteq":
			op = "!=="
		}
		for _, v := range in.Values {
			if v.Kind == isa.Reg {
				return &Bin{Op: op, L: a, R: d.reg(v.Reg)}
			}
		}
		return a
	default:
		d.notes = append(d.notes, "branch "+m)
		return a
	}
}

func min4(a, b, c, d int) int {
	m := a
	for _, x := range []int{b, c, d} {
		if x < m {
			m = x
		}
	}
	return m
}

func max4(a, b, c, d int) int {
	m := a
	for _, x := range []int{b, c, d} {
		if x > m {
			m = x
		}
	}
	return m
}

// exec executes a non-control instruction.
func (d *dctx) exec(in *isa.Inst) {
	d.pc = uint32(in.Offset)
	if in.Unknown {
		d.emit(&Comment{Text: fmt.Sprintf("unknown opcode 0x%x", in.Opcode)})
		return
	}
	if d.execSymbolOp(in) {
		return
	}
	if d.execSendableOp(in) {
		return
	}
	m := baseMnemonic(in.Insn.Mnemonic)
	regs := regsOf(in)
	imms := immsOf(in)

	switch m {
	case "nop":
		return
	case "sta":
		if len(regs) > 0 {
			e := d.acc()
			if needsIdentity(e) {
				e = d.materializeValue(e)
			}
			d.setReg(regs[0], e)
		}
	case "lda":
		if len(regs) > 0 {
			d.setAcc(d.reg(regs[0]))
		}
	case "mov":
		if len(regs) >= 2 {
			d.setReg(regs[0], d.reg(regs[1]))
		}
	case "ldai":
		if len(imms) > 0 {
			d.setAcc(intExpr(imms[0].I))
		}
	case "fldai":
		if len(imms) > 0 {
			d.setAcc(floatExpr(imms[0].F))
		}
	case "lda.str":
		d.setAcc(stringExpr(d.stringID(in)))
	case "lda.null":
		d.setAcc(nullExpr())
	case "lda.undefined":
		d.setAcc(undefinedExpr())
	case "ldtrue":
		d.setAcc(boolExpr(true))
	case "ldfalse":
		d.setAcc(boolExpr(false))
	case "ldnull":
		d.setAcc(nullExpr())
	case "ldundefined":
		d.setAcc(undefinedExpr())
	case "ldhole":
		d.setAcc(undefinedExpr())
	case "ldnan":
		d.setAcc(&Raw{Text: "NaN"})
	case "ldinfinity":
		d.setAcc(&Raw{Text: "Infinity"})
	case "ldglobal":
		d.setAcc(varExpr("globalThis"))
	case "ldthis":
		d.setAcc(varExpr("this"))
	case "ldsymbol":
		d.setAcc(varExpr("Symbol"))
	case "ldfunction":
		d.setAcc(varExpr("$function"))

	case "newlexenv":
		n := 0
		if len(imms) > 0 {
			n = int(imms[0].U)
		}
		for len(d.env.lexOff) < len(d.env.lex) {
			d.env.lexOff = append(d.env.lexOff, 0)
		}
		d.env.lex = append(d.env.lex, make([]Expr, n))
		d.env.lexOff = append(d.env.lexOff, in.Offset)
		d.seedOwnLexFrame(len(d.env.lex)-1, in.Offset)
		d.setAcc(undefinedExpr())
	case "poplexenv":
		if len(d.env.lex) > 1 {
			d.env.lex = d.env.lex[:len(d.env.lex)-1]
		}
		if len(d.env.lexOff) > len(d.env.lex) {
			d.env.lexOff = d.env.lexOff[:len(d.env.lex)]
		}
	case "stmodulevar":
		idx := firstImm(in)
		if name, ok := d.exportNames[uint8(idx)]; ok && name != "" {
			d.assign(&Prop{Obj: varExpr("exports"), Name: name}, d.acc())
		} else {
			d.need["$module"] = true
			d.assign(&Index{Obj: varExpr("$module"), Idx: intExpr(int64(idx))}, d.acc())
		}
	case "ldlocalmodulevar":
		idx := firstImm(in)
		if name, ok := d.localNames[uint8(idx)]; ok && name != "" {
			d.setAcc(varExpr(name))
		} else if name, ok := d.moduleName[uint8(idx)]; ok && name != "" {
			d.setAcc(varExpr(name))
		} else {
			d.need["$module"] = true
			d.setAcc(&Index{Obj: varExpr("$module"), Idx: intExpr(int64(idx))})
		}
	case "ldexternalmodulevar":
		idx := firstImm(in)
		if name, ok := d.moduleName[uint8(idx)]; ok && name != "" {
			d.setAcc(varExpr(name))
		} else {
			name := fmt.Sprintf("$import%d", idx)
			d.need[name] = true
			d.setAcc(varExpr(name))
		}
	case "tryldglobalbyname":
		name := d.stringID(in)
		d.setAcc(globalName(name))
	case "trystglobalbyname":
		name := d.stringID(in)
		d.assign(globalName(name), d.acc())
	case "stglobalvar":
		name := d.stringID(in)
		d.assign(globalName(name), d.acc())

	case "ldobjbyname":
		obj := d.acc()
		if len(regs) > 0 {
			// deprecated.ldobjbyname carries the receiver in a register.
			obj = d.reg(regs[0])
		}
		d.setAcc(&Prop{Obj: obj, Name: d.stringID(in)})
	case "ldsuperbyname":
		d.setAcc(&Prop{Obj: varExpr("super"), Name: d.stringID(in)})
	case "stobjbyname", "stownbyname":
		if len(regs) > 0 {
			d.assign(&Prop{Obj: d.reg(regs[0]), Name: d.stringID(in)}, d.acc())
		}
	case "stsuperbyname":
		// The register operand is only the receiver binding (this); the store
		// goes to the superclass property.
		d.assign(&Prop{Obj: varExpr("super"), Name: d.stringID(in)}, d.acc())
	case "definepropertybyname", "definefieldbyname":
		if len(regs) > 0 {
			d.assign(&Prop{Obj: d.reg(regs[0]), Name: d.stringID(in)}, d.acc())
		}
	case "ldobjbyvalue":
		// The object is the register operand and the key is the accumulator.
		// The deprecated encoding takes both object and key from registers.
		switch {
		case len(regs) >= 2:
			d.setAcc(&Index{Obj: d.reg(regs[0]), Idx: d.reg(regs[1])})
		case len(regs) == 1:
			d.setAcc(&Index{Obj: d.reg(regs[0]), Idx: d.acc()})
		}
	case "stobjbyvalue", "stownbyvalue":
		if len(regs) >= 2 {
			d.assign(&Index{Obj: d.reg(regs[0]), Idx: d.reg(regs[1])}, d.acc())
		}
	case "ldobjbyindex":
		obj := d.acc()
		if len(regs) > 0 {
			// deprecated.ldobjbyindex carries the receiver in a register.
			obj = d.reg(regs[0])
		}
		d.setAcc(&Index{Obj: obj, Idx: intExpr(lastImm(in))})
	case "stobjbyindex":
		if len(regs) > 0 {
			d.assign(&Index{Obj: d.reg(regs[0]), Idx: intExpr(lastImm(in))}, d.acc())
		}
	case "stownbyindex":
		if len(regs) > 0 {
			d.assign(&Index{Obj: d.reg(regs[0]), Idx: intExpr(lastImm(in))}, d.acc())
		}
	case "ldthisbyname":
		d.setAcc(&Prop{Obj: varExpr("this"), Name: d.stringID(in)})
	case "stthisbyname":
		d.assign(&Prop{Obj: varExpr("this"), Name: d.stringID(in)}, d.acc())

	case "createemptyobject":
		d.setAcc(&ObjectLit{})
	case "createemptyarray":
		d.setAcc(&ArrayLit{})
	case "createobjectwithbuffer":
		d.setAcc(d.literalObject(firstID(d, in)))
	case "createarraywithbuffer":
		d.setAcc(d.literalArray(firstID(d, in)))
	case "definepropertybyvalue", "definefieldbyvalue":
		if len(regs) >= 2 {
			d.assign(&Index{Obj: d.reg(regs[0]), Idx: d.reg(regs[1])}, d.acc())
		}

	case "callarg0", "callarg1", "callarg2", "callarg3",
		"callargs0", "callargs1", "callargs2", "callargs3":
		callee := d.acc()
		var args []Expr
		for _, r := range regs {
			args = append(args, d.reg(r))
		}
		d.setAcc(d.call(callee, args))
	case "callthis0", "callthis1", "callthis2", "callthis3":
		callee := d.acc()
		var args []Expr
		for _, r := range regs[1:] {
			args = append(args, d.reg(r))
		}
		var recv Expr
		if len(regs) > 0 {
			recv = d.reg(regs[0])
		}
		d.setAcc(d.callWithReceiver(callee, recv, args))

	case "callrange", "callargsrange":
		callee := d.acc()
		args := d.rangeArgs(regs, imms)
		d.setAcc(d.call(callee, args))
	case "callthisrange":
		if len(regs) == 0 {
			break
		}
		start := regs[len(regs)-1]
		count := int(lastImm(in))
		var args []Expr
		for i := 1; i <= count; i++ {
			args = append(args, d.reg(start+uint32(i)))
		}
		d.setAcc(d.callWithReceiver(d.acc(), d.reg(start), args))

	case "callthis0withname", "callthis1withname", "callthis2withname", "callthis3withname",
		"callthisrangewithname":
		name := d.stringID(in)
		var recv Expr
		var args []Expr
		if strings.Contains(m, "range") {
			if len(regs) == 0 {
				break
			}
			start := regs[len(regs)-1]
			count := int(lastImm(in))
			recv = d.reg(start)
			for i := 1; i <= count; i++ {
				args = append(args, d.reg(start+uint32(i)))
			}
		} else if len(regs) > 0 {
			recv = d.reg(regs[0])
			for _, r := range regs[1:] {
				args = append(args, d.reg(r))
			}
		} else {
			recv = d.acc()
		}
		d.setAcc(d.call(access(recv, name), args))

	case "newobjrange":
		if len(regs) == 0 {
			break
		}
		start := regs[len(regs)-1]
		count := int(lastImm(in))
		var args []Expr
		for i := 1; i < count; i++ {
			args = append(args, d.reg(start+uint32(i)))
		}
		d.setAcc(d.newObj(d.reg(start), args))
	case "newobjapply":
		callee := d.acc()
		var args []Expr
		for _, r := range regs {
			args = append(args, d.reg(r))
		}
		d.setAcc(d.newObj(callee, args))

	case "definefunc", "definemethod":
		d.setAcc(d.methodRef(in))
	case "defineclasswithbuffer":
		d.setAcc(d.methodRef(in))
	case "definegettersetterbyvalue":
		// Accessor definitions are emitted as part of the class model; keep
		// the accumulator value and record a note for transparency.
		d.notes = append(d.notes, "definegettersetterbyvalue")

	case "supercallthisrange", "supercallrange":
		args := d.rangeArgs(regs, imms)
		d.emit(&ExprStmt{Value: &Call{Callee: varExpr("super"), Args: args}})
		d.setAcc(varExpr("this"))
	case "callruntime.supercallforwardallargs":
		d.emit(&ExprStmt{Value: &Call{Callee: varExpr("super"), Args: []Expr{&Un{Op: "...", X: varExpr("arguments")}}}})
		d.setAcc(varExpr("this"))
	case "callruntime.istrue":
		d.setAcc(&Un{Op: "!!", X: d.acc()})
	case "callruntime.isfalse":
		d.setAcc(negate(d.acc()))
	case "callruntime.topropertykey":
		d.setAcc(&Call{Callee: varExpr("String"), Args: []Expr{d.acc()}})
	case "callruntime.notifyconcurrentresult", "callruntime.createprivateproperty",
		"callruntime.definefieldbyvalue", "callruntime.definefieldbyindex":
		d.notes = append(d.notes, m)
	default:
		if d.execSymbolOp(in) || d.execSendableOp(in) {
			return
		}
		if d.execRawFallback(in) {
			return
		}
		if after, ok := strings.CutPrefix(m, "callruntime."); ok {
			name := after
			callee := &Raw{Text: "Runtime." + sanitizeMember(name)}
			var args []Expr
			if in.Insn.Acc == isa.AccIn || in.Insn.Acc == isa.AccInOut {
				args = append(args, d.acc())
			}
			for _, r := range regs {
				args = append(args, d.reg(r))
			}
			d.setAcc(d.call(callee, args))
			return
		}
		d.generic(in, "call")
	}
}

// unaryOperand returns the operand of a unary instruction: the register in
// deprecated encodings, the accumulator otherwise.
func (d *dctx) unaryOperand(in *isa.Inst) Expr {
	if regs := regsOf(in); len(regs) > 0 {
		return d.reg(regs[0])
	}
	return d.acc()
}

func (d *dctx) generic(in *isa.Inst, kind string) {
	m := baseMnemonic(in.Insn.Mnemonic)
	// Arithmetic and comparisons.
	if op, ok := binaryOps[m]; ok {
		var rhs Expr
		if regs := regsOf(in); len(regs) > 0 {
			rhs = d.reg(regs[0])
		} else if imms := immsOf(in); len(imms) > 0 {
			rhs = numericImm(imms[0])
		} else {
			rhs = undefinedExpr()
		}
		// Binary instructions take input0 from a register/immediate as the
		// left operand and the accumulator as the right operand (e.g. add2
		// computes reg + acc). This order is semantic for string + and side
		// effects, not just for arithmetic and comparisons.
		d.setAcc(&Bin{Op: op, L: rhs, R: d.acc()})
		return
	}
	if m == "inc" || m == "dec" {
		op := "+"
		if m == "dec" {
			op = "-"
		}
		d.setAcc(&Bin{Op: op, L: d.unaryOperand(in), R: intExpr(1)})
		return
	}
	if op, ok := unaryOps[m]; ok {
		d.setAcc(&Un{Op: op, X: d.unaryOperand(in)})
		return
	}
	switch m {
	case "isin":
		if regs := regsOf(in); len(regs) > 0 {
			d.setAcc(&Bin{Op: "in", L: d.reg(regs[0]), R: d.acc()})
		}
		return
	case "instanceof":
		if regs := regsOf(in); len(regs) > 0 {
			d.setAcc(&Bin{Op: "instanceof", L: d.reg(regs[0]), R: d.acc()})
		}
		return
	case "typeof":
		d.setAcc(&Un{Op: "typeof", X: d.acc()})
		return
	case "tonumber":
		d.setAcc(&Call{Callee: varExpr("Number"), Args: []Expr{d.unaryOperand(in)}})
		return
	case "tonumeric":
		d.setAcc(&Call{Callee: varExpr("Number"), Args: []Expr{d.unaryOperand(in)}})
		return
	case "tostring":
		d.setAcc(&Call{Callee: varExpr("String"), Args: []Expr{d.acc()}})
		return
	case "toboolean":
		d.setAcc(&Un{Op: "!!", X: d.acc()})
		return
	case "isnull":
		d.setAcc(&Bin{Op: "===", L: d.acc(), R: nullExpr()})
		return
	case "isundefined":
		d.setAcc(&Bin{Op: "===", L: d.acc(), R: undefinedExpr()})
		return
	case "asyncfunctionawaituncaught":
		d.setAcc(&Await{X: d.acc()})
		return
	case "asyncfunctionresolve", "asyncfunctionreject", "asyncfunctionenter":
		d.notes = append(d.notes, m)
		return
	case "throw":
		d.emit(&Throw{Value: d.acc()})
		d.setAcc(undefinedExpr())
		return
	case "rethrow":
		d.need["$exception"] = true
		d.emit(&Throw{Value: varExpr("$exception")})
		d.setAcc(undefinedExpr())
		return
	case "return":
		d.emit(&Return{Value: d.acc()})
		return
	case "returnundefined":
		d.emit(&Return{})
		return
	}
	if strings.HasPrefix(m, "throw.") {
		// Runtime type/hole guards; they do not change source-level values.
		d.notes = append(d.notes, m)
		return
	}
	if strings.HasPrefix(m, "j") || isReturn(m) {
		return
	}
	if d.execSymbolOp(in) {
		return
	}
	if d.execValueOp(in) || d.execGeneratorOp(in) || d.execProtocolOp(in) {
		return
	}
	// Unknown but harmless instruction: keep a comment and approximate acc.
	if in.Insn.Acc == isa.AccOut || in.Insn.Acc == isa.AccInOut {
		var parts []string
		if in.Insn.Acc == isa.AccInOut {
			parts = append(parts, exprString(d.acc()))
		}
		for _, r := range regsOf(in) {
			parts = append(parts, exprString(d.reg(r)))
		}
		for _, im := range immsOf(in) {
			parts = append(parts, exprString(numericImm(im)))
		}
		d.setAcc(&Raw{Text: fmt.Sprintf("%s(%s)", m, strings.Join(parts, ", "))})
	}
	d.emit(&Comment{Text: fmt.Sprintf("unsupported %s at 0x%x", m, in.Offset)})
}

var binaryOps = map[string]string{
	"add2": "+", "sub2": "-", "mul2": "*", "div2": "/", "mod2": "%",
	"eq": "==", "noteq": "!=", "stricteq": "===", "strictnoteq": "!==",
	"less": "<", "lesseq": "<=", "greater": ">", "greatereq": ">=",
	"shl2": "<<", "shr2": ">>", "ashr2": ">>>",
	"and2": "&", "or2": "|", "xor2": "^", "exp": "**",
	"add": "+", "sub": "-", "mul": "*", "div": "/", "mod": "%",
	"shl": "<<", "shr": ">>", "ashr": ">>>", "and": "&", "or": "|", "xor": "^",
}

var unaryOps = map[string]string{
	"neg": "-", "not": "!", "bnot": "~",
}

func access(obj Expr, name string) Expr {
	return &Prop{Obj: obj, Name: name}
}

func (d *dctx) rangeArgs(regs []uint32, imms []*isa.Value) []Expr {
	if len(regs) == 0 {
		return nil
	}
	start := regs[len(regs)-1]
	count := 0
	if len(imms) > 0 {
		count = int(imms[len(imms)-1].U)
	}
	var args []Expr
	for i := 0; i < count; i++ {
		args = append(args, d.reg(start+uint32(i)))
	}
	return args
}

func (d *dctx) stringID(in *isa.Inst) string {
	for _, v := range in.Values {
		if v.Kind == isa.ID && v.IDKind == isa.IDKindString {
			if off, ok := d.f.ResolveOffsetByIndex(d.m.ID, uint32(v.U)); ok {
				return d.f.String(off)
			}
		}
	}
	return ""
}

func stringOperand(f *abc.File, m *abc.Method, in *isa.Inst) string {
	for _, v := range in.Values {
		if v.Kind == isa.ID && v.IDKind == isa.IDKindString {
			if off, ok := f.ResolveOffsetByIndex(m.ID, uint32(v.U)); ok {
				return f.String(off)
			}
		}
	}
	return ""
}

func (d *dctx) methodRef(in *isa.Inst) Expr {
	for _, v := range in.Values {
		if v.Kind == isa.ID && v.IDKind == isa.IDKindMethod {
			if off, ok := d.f.ResolveOffsetByIndex(d.m.ID, uint32(v.U)); ok {
				if fm := d.f.MethodAt(off); fm != nil {
					return varExpr(d.methodRefName(fm))
				}
			}
		}
	}
	return varExpr("$func")
}

// methodRefName returns the name a method reference must use for m. renderClass
// names definitions per class (duplicates numbered), so a reference resolved
// with sanitizeMember alone can point at a name no class defines, e.g. a
// compiler-generated lambda. When the owning class is known, reuse its map;
// methods whose class is unavailable keep the previous sanitized name.
func methodRefName(f *abc.File, m *abc.Method) string {
	if f != nil {
		if c := f.ClassAt(m.ClassID); c != nil {
			return methodRefNameIn(f, c, classMethodNamesCached(f, c), m)
		}
	}
	return sanitizeMember(m.Name)
}

// methodRefNameIn resolves m against one class's rendered method-name map.
func methodRefNameIn(f *abc.File, c *abc.Class, names methodNames, m *abc.Method) string {
	// A constructor definition renders as "constructor", but a reference to
	// it constructs the class: new ProbeRunner(), not new constructor(). The
	// class name is also the source-level declaration a reader searches for.
	// For a module record, the declaration name comes from the constructor's
	// class group rather than the record name.
	if m.IsConstructor() {
		if name := moduleConstructorRefName(f, c, m); name != "" {
			return sanitizeMember(name)
		}
		return sanitizeMember(m.Name)
	}
	if n, ok := names.lookup(m); ok {
		if n != "constructor" {
			return n
		}
		if name := moduleConstructorRefName(f, c, m); name != "" {
			return sanitizeMember(name)
		}
		if c != nil && c.Name != "" {
			return sanitizeMember(c.Name)
		}
		return n
	}
	return sanitizeMember(m.Name)
}

// methodRefName resolves a method reference for one decompilation context,
// caching the class name map across the references of this method.
func (d *dctx) methodRefName(m *abc.Method) string {
	if d == nil || d.f == nil {
		return sanitizeMember(m.Name)
	}
	c := d.f.ClassAt(m.ClassID)
	if c == nil {
		return sanitizeMember(m.Name)
	}
	names, ok := d.classNames[c]
	if !ok {
		names = classMethodNamesCached(d.f, c)
		if d.classNames == nil {
			d.classNames = map[*abc.Class]methodNames{}
		}
		d.classNames[c] = names
	}
	return methodRefNameIn(d.f, c, names, m)
}

func (d *dctx) classNameFromLiteral(off uint32) string {
	vals, err := d.f.ParseLiteralArray(off)
	if err == nil && len(vals) > 0 && vals[0].Tag == abc.LitString {
		return abc.ArkTSClassName("L" + vals[0].S + ";")
	}
	return "$class"
}

func (d *dctx) literalObject(off uint32) Expr {
	vals, err := d.f.ParseLiteralArray(off)
	if err != nil {
		return &Raw{Text: fmt.Sprintf("/* literal@0x%x */", off)}
	}
	obj := &ObjectLit{}
	for i := 0; i+1 < len(vals) && i < maxLiteralItems*2; i += 2 {
		if vals[i].Tag != abc.LitString {
			break
		}
		obj.Fields = append(obj.Fields, ObjectField{Key: vals[i].S, Value: d.literalValue(vals[i+1])})
	}
	if len(vals)/2 > maxLiteralItems {
		obj.Fields = append(obj.Fields, ObjectField{
			Key:   "__truncated",
			Value: &Raw{Text: fmt.Sprintf("%d more entries", len(vals)/2-maxLiteralItems)},
		})
	}
	return obj
}

func (d *dctx) literalArray(off uint32) Expr {
	vals, err := d.f.ParseLiteralArray(off)
	if err != nil {
		return &Raw{Text: fmt.Sprintf("/* literal@0x%x */", off)}
	}
	arr := &ArrayLit{}
	for i, v := range vals {
		if i >= maxLiteralItems {
			break
		}
		arr.Elems = append(arr.Elems, d.literalValue(v))
	}
	return arr
}

func (d *dctx) literalValue(v abc.LiteralValue) Expr {
	switch v.Tag {
	case abc.LitInt:
		return intExpr(int64(int32(v.U)))
	case abc.LitBool:
		return boolExpr(v.U != 0)
	case abc.LitFloat:
		return floatExpr(float64(isa.ReadFloat32(uint32(v.U))))
	case abc.LitDouble:
		return floatExpr(isa.ReadFloat64(v.U))
	case abc.LitString:
		return stringExpr(v.S)
	case abc.LitNull:
		return nullExpr()
	case abc.LitMethod, abc.LitGenerator, abc.LitAsyncGen, abc.LitGetter, abc.LitSetter:
		if m := d.f.MethodAt(uint32(v.U)); m != nil {
			return varExpr(d.methodRefName(m))
		}
		return &Raw{Text: fmt.Sprintf("method@0x%x", v.U)}
	case abc.LitLiteralArray:
		if len(v.Sub) > 0 {
			arr := &ArrayLit{}
			for i, sv := range v.Sub {
				if i >= maxLiteralItems {
					break
				}
				arr.Elems = append(arr.Elems, d.literalValue(sv))
			}
			return arr
		}
		return &Raw{Text: fmt.Sprintf("literal@0x%x", v.U)}
	default:
		return uintExpr(v.U)
	}
}

func regsOf(in *isa.Inst) []uint32 {
	var out []uint32
	for _, v := range in.Values {
		if v.Kind == isa.Reg {
			out = append(out, v.Reg)
		}
	}
	return out
}

func immsOf(in *isa.Inst) []*isa.Value {
	var out []*isa.Value
	for i := range in.Values {
		if in.Values[i].Kind == isa.Imm {
			out = append(out, &in.Values[i])
		}
	}
	return out
}

func firstImm(in *isa.Inst) uint64 {
	if imms := immsOf(in); len(imms) > 0 {
		return imms[0].U
	}
	return 0
}

func lastImm(in *isa.Inst) int64 {
	if imms := immsOf(in); len(imms) > 0 {
		return imms[len(imms)-1].I
	}
	return 0
}

func firstID(d *dctx, in *isa.Inst) uint32 {
	for _, v := range in.Values {
		if v.Kind == isa.ID {
			if off, ok := d.f.ResolveOffsetByIndex(d.m.ID, uint32(v.U)); ok {
				return off
			}
			return 0
		}
	}
	return 0
}

func numericImm(v *isa.Value) Expr {
	switch v.Type {
	case isa.ImmF32, isa.ImmF64:
		return floatExpr(v.F)
	case isa.ImmI8, isa.ImmI16, isa.ImmI32, isa.ImmI64:
		return intExpr(v.I)
	default:
		return uintExpr(v.U)
	}
}

func globalName(name string) Expr {
	if validIdent(name) {
		return varExpr(name)
	}
	return &Index{Obj: varExpr("globalThis"), Idx: stringExpr(name)}
}

func sanitizeMember(s string) string {
	if i := strings.LastIndexAny(s, "#<>="); i >= 0 {
		s = s[i+1:]
	}
	s = strings.TrimPrefix(s, "@")
	var b strings.Builder
	for _, r := range s {
		if r == '_' || r == '$' || r >= 'a' && r <= 'z' || r >= 'A' && r <= 'Z' || r >= '0' && r <= '9' {
			b.WriteRune(r)
		} else {
			b.WriteByte('_')
		}
	}
	out := b.String()
	if out == "" || out[0] >= '0' && out[0] <= '9' {
		out = "$" + out
	}
	return out
}

// collectDeclStmtNames returns every name bound by a Let statement in the
// emitted tree. It is used to distinguish declarations that are present in the
// source from register names whose Let was dropped by a speculative emission
// or finalizer normalization while the declaration bookkeeping stayed set.
func collectDeclStmtNames(stmts []Stmt) map[string]bool {
	out := map[string]bool{}
	var walk func([]Stmt)
	walk = func(list []Stmt) {
		for _, s := range list {
			switch x := s.(type) {
			case *Let:
				if x.Decl {
					out[x.Name] = true
				}
			case *If:
				walk(x.Then)
				walk(x.Else)
			case *While:
				walk(x.Body)
			case *DoWhile:
				walk(x.Body)
			case *For:
				walk(x.Init)
				walk(x.Post)
				walk(x.Body)
			case *ForOf:
				walk(x.Body)
			case *Switch:
				for i := range x.Cases {
					walk(x.Cases[i].Body)
				}
			case *Try:
				walk(x.Body)
				for i := range x.Catches {
					walk(x.Catches[i].Body)
				}
				walk(x.Finally)
			}
		}
	}
	walk(stmts)
	return out
}
