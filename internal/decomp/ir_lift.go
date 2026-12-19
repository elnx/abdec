package decomp

import (
	"strconv"
	"strings"

	"github.com/elnx/abdec/internal/abc"
	"github.com/elnx/abdec/internal/isa"
)

// irBranchOps lists the conditional jump mnemonics the lifter understands.
// The semantics mirror d.branchCond: the value returned by the lifter is true
// when the jump is taken. The strict-null/strict-undefined encodings that
// d.branchCond does not model are deliberately absent, so such a method stays
// on the legacy emitter.
var irBranchOps = map[string]bool{
	"jnez": true, "jeqz": true, "jstricteqz": true, "jnstricteqz": true,
	"jeqnull": true, "jnenull": true, "jequndefined": true, "jneundefined": true,
	"jeq": true, "jne": true, "jlt": true, "jgt": true, "jle": true, "jge": true,
	"jstricteq": true, "jnstricteq": true,
}

// irSupportedOps is the structured-IR whitelist. It names base mnemonics:
// baseMnemonic strips wide./deprecated. prefixes. It covers instructions whose
// lowering is a local expression or a local store, lexical environment frame
// management, plus the branch mnemonics the CFG-driven lifter consumes.
// Anything that needs a try structure, a generator/async state machine, or a
// runtime helper outside irSupportedRuntime is rejected.
var irSupportedOps = func() map[string]bool {
	m := map[string]bool{
		"nop": true,

		"lda": true, "sta": true, "mov": true,
		"ldai": true, "fldai": true, "lda.str": true, "ldbigint": true,
		"ldnull": true, "ldundefined": true, "ldtrue": true, "ldfalse": true,
		"ldhole": true, "ldnan": true, "ldinfinity": true,
		"ldthis": true, "ldglobal": true, "ldglobalvar": true, "ldsymbol": true,
		"ldthisbyname": true, "stthisbyname": true, "ldthisbyvalue": true, "stthisbyvalue": true,

		"createemptyobject": true, "createemptyarray": true,
		"createobjectwithbuffer": true, "createarraywithbuffer": true,

		"ldobjbyname": true, "ldobjbyvalue": true, "ldobjbyindex": true,
		"stobjbyname": true, "stownbyname": true,
		"stobjbyvalue": true, "stownbyvalue": true,
		"stobjbyindex": true, "stownbyindex": true, "stownbyvaluewithnameset": true,
		"definepropertybyname": true, "definefieldbyname": true,
		"definepropertybyvalue": true, "definefieldbyvalue": true,
		"ldsuperbyname": true, "stsuperbyname": true,
		"definegettersetterbyvalue": true,
		"delobjprop":                true, "setobjectwithproto": true, "copydataproperties": true,
		"dynamicimport": true, "apply": true,
		"copyrestargs": true, "supercallspread": true, "getunmappedargs": true,

		"tryldglobalbyname": true, "trystglobalbyname": true, "stglobalvar": true,
		"ldlocalmodulevar": true, "ldexternalmodulevar": true,
		"stmodulevar": true, "getmodulenamespace": true,

		"callarg0": true, "callarg1": true, "callarg2": true, "callarg3": true,
		"callargs0": true, "callargs1": true, "callargs2": true, "callargs3": true,
		"callrange": true, "callargsrange": true,
		"callthis0": true, "callthis1": true, "callthis2": true, "callthis3": true,
		"callthisrange":     true,
		"callthis0withname": true, "callthis1withname": true,
		"callthis2withname": true, "callthis3withname": true,
		"callthisrangewithname": true,
		"newobjrange":           true, "newobjapply": true,

		"definefunc": true, "definemethod": true,
		"defineclasswithbuffer": true,

		"inc": true, "dec": true, "typeof": true, "instanceof": true,
		"isin": true, "testin": true,
		"tonumber": true, "tonumeric": true, "tostring": true, "toboolean": true,
		"isnull": true, "isundefined": true, "istrue": true, "isfalse": true,

		"throw": true, "return": true, "returnundefined": true,
		"supercallthisrange": true, "supercallrange": true,

		"newlexenv": true, "newlexenvwithname": true, "poplexenv": true,
		"ldlexvar": true, "stlexvar": true,
	}
	// Arithmetic, comparison, bitwise, shift and unary operators are shared
	// with the emitter so the two backends cannot drift apart.
	for op := range binaryOps {
		m[op] = true
	}
	for op := range unaryOps {
		m[op] = true
	}
	// Conditional jumps are lifted into a block condition; unconditional jmp
	// is a pure CFG edge.
	m["jmp"] = true
	for op := range irBranchOps {
		m[op] = true
	}
	return m
}()

// irSupportedRuntime is the explicit callruntime.* whitelist. Runtime helpers
// that create environments, define classes, or otherwise need method-level
// state are rejected.
var irSupportedRuntime = map[string]bool{
	"callruntime.istrue":                          true,
	"callruntime.isfalse":                         true,
	"callruntime.topropertykey":                   true,
	"callruntime.supercallforwardallargs":         true,
	"callruntime.ldlazymodulevar":                 true,
	"callruntime.wideldlazymodulevar":             true,
	"callruntime.ldlazysendablemodulevar":         true,
	"callruntime.wideldlazysendablemodulevar":     true,
	"callruntime.ldsendableexternalmodulevar":     true,
	"callruntime.wideldsendableexternalmodulevar": true,
	"callruntime.ldsendablelocalmodulevar":        true,
	"callruntime.wideldsendablelocalmodulevar":    true,
}

// irRejectedDeprecated lists deprecated encodings whose operand layout differs
// from the modern form handled by the lifter. Other deprecated forms reuse the
// modern layout (the receiver may move into a register) and are lifted.
var irRejectedDeprecated = map[string]bool{
	"callarg0": true, "callarg1": true, "callarg2": true, "callarg3": true,
	"callargs0": true, "callargs1": true, "callargs2": true, "callargs3": true,
	"callrange": true, "callargsrange": true,
	"callthis0": true, "callthis1": true, "callthis2": true, "callthis3": true,
	"callthisrange": true,
	"stmodulevar":   true,
}

// irCaptureRiskOps lists the opcodes whose lifting on a method that also
// manipulates lexical environments can expose unresolved capture cells to the
// group-level lambda inliner. Those methods stay on the legacy backend so
// capture names resolve exactly as before.
var irCaptureRiskOps = map[string]bool{
	"ldbigint": true, "definegettersetterbyvalue": true,
	"delobjprop": true, "setobjectwithproto": true, "copydataproperties": true,
	"dynamicimport": true, "apply": true,
	"copyrestargs": true, "supercallspread": true, "getunmappedargs": true,
	"stownbyvaluewithnameset": true,
}

// irSupportedMnemonic reports whether one decoded instruction belongs to the
// structured-IR whitelist. throw.* guards are safe no-ops, matching the old emitter's
// note-only handling.
func irSupportedMnemonic(raw string) bool {
	if strings.HasPrefix(raw, "callruntime.") {
		return irSupportedRuntime[raw]
	}
	m := baseMnemonic(raw)
	if strings.HasPrefix(m, "throw.") {
		return true
	}
	if !irSupportedOps[m] {
		return false
	}
	if strings.HasPrefix(raw, "deprecated.") && irRejectedDeprecated[m] {
		return false
	}
	return true
}

// irPrecheck applies the part of the support contract that the decoded
// bytecode alone can answer: decodable and whitelisted instructions, and every
// jump target must be an instruction offset. Backward jumps are allowed;
// natural loops and exception tables are validated on the built CFG and region
// tree. It lets decompileIR reject most unsupported methods before paying for a
// CFG.
func irPrecheck(m *abc.Method) (string, bool) {
	if m == nil || m.Code == nil || len(m.Code.Bytes) == 0 {
		return "no code", false
	}
	insts := decodedInsts(m)
	if len(insts) == 0 {
		return "no code", false
	}
	offsets := make(map[int]bool, len(insts))
	for i := range insts {
		offsets[insts[i].Offset] = true
	}
	hasLex, captureRisk := false, false
	for i := range insts {
		in := &insts[i]
		if in.Insn == nil || in.Unknown {
			return "unknown opcode", false
		}
		mnemonic := baseMnemonic(in.Insn.Mnemonic)
		if !irSupportedMnemonic(in.Insn.Mnemonic) {
			return "opcode " + in.Insn.Mnemonic, false
		}
		if irLexOpcode(mnemonic) {
			hasLex = true
		}
		if irCaptureRiskOps[mnemonic] {
			captureRisk = true
		}
		if !in.Insn.Jump {
			continue
		}
		if !offsets[in.Target] {
			return "jump target", false
		}
		if in.Insn.Cond {
			if !irBranchOps[mnemonic] {
				return "branch " + in.Insn.Mnemonic, false
			}
		} else if mnemonic != "jmp" {
			return "jump " + in.Insn.Mnemonic, false
		}
	}
	if hasLex && captureRisk {
		return "lex capture opcode", false
	}
	return "", true
}

// irCheckCFG applies the structural support contract to a built CFG. A method
// is accepted when it has no generator/async feature, every reachable block is
// structured by the region tree with no opaque region, every try shape is one
// the IR try emitter can render, every opcode is whitelisted, lexical
// environment frame stacks agree at every block boundary, and any cycle is a
// reducible natural loop with at least one preheader. Natural loops are allowed
// outside try; irreducible cycles, self-loops and loops crossing a try range
// fail closed.
func irCheckCFG(c *cfg, regions *region) (string, bool) {
	if c == nil || len(c.blocks) == 0 {
		return "no code", false
	}
	features := classifyCFG(c)
	if features.Generator || features.Async {
		return "generator/async", false
	}
	hasLex := false
	finSpans, _ := irFinalizerSpans(c)
	for i, b := range c.blocks {
		if !c.reachable[i] {
			if !irIgnorableUnreachable(c, i, finSpans, map[int]bool{}) {
				return "unreachable block", false
			}
			continue
		}
		if len(b.succ) > 2 {
			return "branch", false
		}
		for _, s := range b.succ {
			if s == i {
				return "self loop", false
			}
			// A backward edge in layout order is a backedge only when its
			// target dominates the source; otherwise the cycle is irreducible
			// and has no natural-loop header to materialize Phis on.
			if s < i && !c.dom[i].has(s) {
				return "irreducible loop", false
			}
		}
		for j := range b.insts {
			in := &b.insts[j]
			if in.Insn == nil || in.Unknown {
				return "unknown opcode", false
			}
			if !irSupportedMnemonic(in.Insn.Mnemonic) {
				return "opcode " + in.Insn.Mnemonic, false
			}
			if irLexOpcode(baseMnemonic(in.Insn.Mnemonic)) {
				hasLex = true
			}
			if !in.Insn.Jump {
				continue
			}
			if j != len(b.insts)-1 {
				return "jump inside block", false
			}
			if in.Insn.Cond {
				if !irBranchOps[baseMnemonic(in.Insn.Mnemonic)] {
					return "branch " + in.Insn.Mnemonic, false
				}
				if i+1 >= len(c.blocks) || c.blockAtOffset(in.Target) == i+1 {
					return "branch target", false
				}
			} else if baseMnemonic(in.Insn.Mnemonic) != "jmp" {
				return "jump " + in.Insn.Mnemonic, false
			}
		}
	}
	if hasLex {
		if _, ok := irLexFrameFlow(c); !ok {
			return "lex env flow", false
		}
	}
	if _, ok := buildIRLoopInfo(c); !ok {
		return "loop shape", false
	}
	if regions == nil {
		regions = irChooseRegions(c, nil)
	}
	if reason := regionUnsupportedReason(regions); reason != "" {
		return reason, false
	}
	if reason, ok := irValidateTries(c, regions); !ok {
		return reason, false
	}
	return "", true
}

// regionUnsupportedReason reports the first opaque region in the tree. Loops,
// conditionals and try regions are handled by the emitter; an opaque fallback
// means the IR cannot prove the shape and must fail closed.
func regionUnsupportedReason(r *region) string {
	reason := ""
	r.walk(func(x *region) {
		if reason != "" {
			return
		}
		if x.kind == regionOpaque {
			reason = "opaque region"
		}
	})
	return reason
}

// irSupportReason applies the deterministic support check. It returns a short
// reason when the method cannot use the IR backend.
func irSupportReason(f *abc.File, m *abc.Method) (string, bool) {
	if reason, ok := irPrecheck(m); !ok {
		return reason, false
	}
	c := buildCFGWithInsts(f, m.Code.Bytes, m.Code.TryBlocks, decodedInsts(m))
	regions := irChooseRegionsMode(c, nil, !anonymousLambdaMethod(m))
	return irCheckCFG(c, regions)
}

// irSupports is the boolean form of the support check.
func irSupports(f *abc.File, m *abc.Method) bool {
	_, ok := irSupportReason(f, m)
	return ok
}

// irLifter lowers one method into the value IR. It keeps the current value of
// the accumulator and of every register of the block being lifted, so register
// reuse naturally creates a new value on each write.
type irLifter struct {
	d    *dctx
	meth *irMethod
	regs map[uint32]*irValue
	acc  *irValue
	// pc is the byte offset of the instruction currently being lifted, used to
	// resolve PC-scoped debug local ranges when registers are reused.
	pc uint32

	// initial holds the shared source-level value of a register no lifted
	// write has overwritten. Sharing it across blocks keeps untouched
	// registers out of Phis.
	initial map[uint32]*irValue
	// undef is the shared value of an accumulator that was never written on a
	// predecessor path.
	undef *irValue

	// loopPhis records the header Phis whose backedge incoming values are
	// filled after every block exit state exists.
	loopPhis []irPendingLoopPhi

	// lex holds the prepared lexical frame stacks and cell bindings; frames is
	// the current own-frame stack while lifting one block.
	lex    *irLexInfo
	frames []int

	// try support: handler entries recurse from the try-entry state, and
	// finalizer dispatcher interiors ignore normal-completion bridge preds.
	handlerAt    map[int]irHandlerInfo
	tryEntry     map[int]*irState
	finalizerAt  map[int]int
	triesAtStart map[int][]int
	exception    *irValue
	pinRegs      map[uint32]bool
}

// liftIR lowers the method of d after the support check has passed. It returns
// nil,false on any operand shape the lifter does not understand; callers keep
// the old emitter then.
func liftIR(d *dctx) (*irMethod, bool) {
	if d == nil || d.f == nil || d.m == nil || d.cfg == nil {
		return nil, false
	}
	n := len(d.cfg.blocks)
	if n == 0 {
		return nil, false
	}
	meth := newIRMethod(d.f, d.m)
	meth.Blocks = make([]*irBlock, n)
	for i := range meth.Blocks {
		meth.Blocks[i] = &irBlock{Index: i}
	}
	meth.Entry = meth.Blocks[0]
	meth.block = meth.Entry
	for i, b := range d.cfg.blocks {
		irb := meth.Blocks[i]
		for _, s := range b.succ {
			irb.Succ = append(irb.Succ, meth.Blocks[s])
		}
		for _, p := range b.pred {
			irb.Pred = append(irb.Pred, meth.Blocks[p])
		}
	}
	order := irRPO(d.cfg)
	reachable := 0
	for _, r := range d.cfg.reachable {
		if r {
			reachable++
		}
	}
	if len(order) != reachable {
		return nil, false
	}
	loops, ok := buildIRLoopInfo(d.cfg)
	if !ok {
		return nil, false
	}
	meth.Loops = loops
	var lex *irLexInfo
	if d.features.HasLexEnv {
		lex, ok = prepareIRLex(d, d.cfg)
		if !ok {
			return nil, false
		}
	}
	finAt, ok := irFinalizerSpans(d.cfg)
	if !ok {
		return nil, false
	}
	triesAtStart := map[int][]int{}
	for ti := range d.cfg.tries {
		tr := &d.cfg.tries[ti]
		if tr.blockStart >= 0 && tr.blockStart < n {
			triesAtStart[tr.blockStart] = append(triesAtStart[tr.blockStart], ti)
		}
	}
	l := &irLifter{
		d: d, meth: meth, initial: map[uint32]*irValue{}, lex: lex,
		handlerAt: irHandlerMap(d.cfg), tryEntry: map[int]*irState{},
		finalizerAt: finAt, triesAtStart: triesAtStart,
		pinRegs: irTryPinRegs(d.cfg),
	}
	exits := make([]*irState, n)
	for _, bi := range order {
		if l.lex != nil && bi < len(l.lex.entry) {
			l.frames = append([]int(nil), l.lex.entry[bi]...)
		} else {
			l.frames = nil
		}
		var entry *irState
		if info, isHandler := l.handlerAt[bi]; isHandler {
			entry, ok = l.handlerEntryState(info)
		} else if info := meth.Loops[bi]; info != nil {
			entry, ok = l.loopHeaderState(bi, exits, info)
		} else {
			entry, ok = l.entryState(bi, exits)
		}
		if !ok {
			return nil, false
		}
		for _, ti := range l.triesAtStart[bi] {
			if l.tryEntry[ti] == nil {
				l.tryEntry[ti] = &irState{regs: copyRegState(entry.regs), acc: entry.acc}
			}
		}
		l.regs = entry.regs
		l.acc = entry.acc
		meth.block = meth.Blocks[bi]
		if !l.liftBlock(bi) {
			return nil, false
		}
		exits[bi] = &irState{regs: copyRegState(l.regs), acc: l.acc}
	}
	if !l.fillLoopPhis(exits) {
		return nil, false
	}
	return meth, true
}

// liftBlock lifts one block. A trailing jump becomes the block's condition or a
// pure CFG edge; every other instruction is a normal value or effect.
func (l *irLifter) liftBlock(bi int) bool {
	b := l.d.cfg.blocks[bi]
	if len(b.insts) == 0 {
		return false
	}
	last := &b.insts[len(b.insts)-1]
	if last.Insn != nil && last.Insn.Jump {
		for j := range len(b.insts) - 1 {
			if !l.lift(&b.insts[j]) {
				return false
			}
		}
		return l.liftJump(l.meth.block, last)
	}
	for j := range b.insts {
		if !l.lift(&b.insts[j]) {
			return false
		}
	}
	return true
}

func (l *irLifter) newValue() *irValue { return l.meth.newValue() }

func (l *irLifter) add(op string, src *isa.Inst) *irInsn {
	return l.meth.append(op, src)
}

// bind attaches v as the result of in.
func (l *irLifter) bind(in *irInsn, v *irValue) *irValue {
	in.setResult(v)
	return v
}

// readReg returns the current value of register r. A register that has not been
// written in this method is a source-level argument/local and keeps one shared
// value with its stable vN/aN name, so an untouched register merges without a
// Phi.
func (l *irLifter) readReg(r uint32) *irValue {
	if v, ok := l.regs[r]; ok {
		return v
	}
	v := l.implicitReg(r)
	l.regs[r] = v
	return v
}

// implicitReg returns the shared source-level value of register r. The defining
// instruction belongs to no block: it renders as a plain variable read and
// never produces a statement.
func (l *irLifter) implicitReg(r uint32) *irValue {
	if v, ok := l.initial[r]; ok {
		return v
	}
	name := ""
	if l.d != nil {
		if n, _ := l.d.debugNameAtPC(r, l.pc); n != "" {
			name = n
		}
	}
	if name == "" {
		name = l.d.regName(r)
		if l.d != nil {
			l.d.used[r] = true
		}
	} else if name != l.d.regName(r) {
		l.d.markDebugNameUsed(name)
	} else {
		l.d.used[r] = true
	}
	in := &irInsn{index: l.meth.nextInsn, op: irOpReg, name: name}
	l.meth.nextInsn++
	v := l.meth.newValue()
	in.setResult(v)
	l.initial[r] = v
	return v
}

// undefinedValue is the shared accumulator value of a predecessor path that
// never wrote the accumulator.
func (l *irLifter) undefinedValue() *irValue {
	if l.undef != nil {
		return l.undef
	}
	in := &irInsn{index: l.meth.nextInsn, op: irOpConst, expr: undefinedExpr()}
	l.meth.nextInsn++
	v := l.meth.newValue()
	in.setResult(v)
	l.undef = v
	return v
}

// copyReg records a register write. The copy is a distinct value even when the
// register is reused; code generation looks through it when rendering.
func (l *irLifter) copyReg(r uint32, src *irValue) *irValue {
	in := l.add(irOpCopy, nil)
	in.reg = r
	in.use(src)
	v := l.newValue()
	if l.pinRegs[r] {
		if _, inFinalizer := l.finalizerAt[l.meth.block.Index]; inFinalizer {
			v.ordered = src.ordered
			l.bind(in, v)
			l.regs[r] = v
			return v
		}
		in.pin = true
		in.effect = true
		v.name = l.d.regName(r)
		v.hasName = true
		l.d.used[r] = true
	} else {
		v.ordered = src.ordered
		l.noteDebugRegister(r, src)
	}
	l.bind(in, v)
	l.regs[r] = v
	return v
}

func (l *irLifter) constValue(e Expr) *irValue {
	in := l.add(irOpConst, nil)
	in.expr = e
	v := l.newValue()
	l.bind(in, v)
	return v
}

func (l *irLifter) objectValue(e Expr) *irValue {
	in := l.add(irOpObject, nil)
	in.expr = e
	v := l.newValue()
	v.identity = true
	l.bind(in, v)
	return v
}

func (l *irLifter) arrayValue(e Expr) *irValue {
	in := l.add(irOpArray, nil)
	in.expr = e
	v := l.newValue()
	v.identity = true
	l.bind(in, v)
	return v
}

// methodValue records a function/method reference as a late-bound entity. The
// source name is resolved at code generation through the same method-name cache
// the class definitions use, so a reference always matches its definition.
// When the method operand cannot be resolved, the legacy methodRef value (a
// sanitized name or "$func") is kept as a safe fallback.
func (l *irLifter) methodValue(in *isa.Inst) *irValue {
	irin := l.add(irOpMethod, in)
	if ent := l.d.irMethodEntityFor(in); ent != nil {
		irin.entity = ent
	} else {
		irin.fallbackValue(l.d.methodRef(in))
	}
	v := l.newValue()
	l.bind(irin, v)
	return v
}

// classValue records a class reference that irClassEntityFor proved from the
// defineclasswithbuffer operands. Its entity is resolved like a method
// reference, at code generation.
func (l *irLifter) classValue(ent *irEntity, in *isa.Inst) *irValue {
	irin := l.add(irOpClass, in)
	irin.entity = ent
	v := l.newValue()
	l.bind(irin, v)
	return v
}

func (l *irLifter) propValue(obj *irValue, name string) *irValue {
	in := l.add(irOpProp, nil)
	in.name = name
	in.use(obj)
	v := l.newValue()
	v.ordered = true
	l.bind(in, v)
	return v
}

func (l *irLifter) indexValue(obj, idx *irValue) *irValue {
	in := l.add(irOpIndex, nil)
	in.use(obj)
	in.use(idx)
	v := l.newValue()
	v.ordered = true
	l.bind(in, v)
	return v
}

func (l *irLifter) unary(op string, x *irValue) *irValue {
	in := l.add(irOpUn, nil)
	in.name = op
	in.use(x)
	v := l.newValue()
	v.ordered = x != nil && x.ordered
	l.bind(in, v)
	return v
}

func (l *irLifter) binary(op string, a, b *irValue) *irValue {
	in := l.add(irOpBin, nil)
	in.name = op
	in.use(a)
	in.use(b)
	v := l.newValue()
	v.ordered = (a != nil && a.ordered) || (b != nil && b.ordered)
	l.bind(in, v)
	return v
}

func (l *irLifter) conversion(name string, x *irValue) *irValue {
	callee := l.constValue(varExpr(name))
	in := l.add(irOpCall, nil)
	in.use(callee)
	in.use(x)
	v := l.newValue()
	v.ordered = true
	l.bind(in, v)
	return v
}

// callWithReceiver lowers callthis* when the callee accumulator came from a
// property read on the same receiver value. Keeping the direct method-call
// shape avoids materializing a method reference temporary and emitting
// `tmp.call(recv, ...)`; the receiver/property identity check is exact so
// computed or unrelated method references still use the generic call form.
func (l *irLifter) callWithReceiver(callee *irValue, args []*irValue, recv *irValue) *irValue {
	base := irUnwrapCopy(callee)
	recvBase := irUnwrapCopy(recv)
	if base != nil && recvBase != nil && base.Def != nil && base.Def.op == irOpProp &&
		base.Def.name != "" && len(base.Def.args) == 1 &&
		irUnwrapCopy(base.Def.args[0]) == recvBase {
		return l.call(nil, args, recv, base.Def.name)
	}
	return l.call(callee, args, recv, "")
}

func irUnwrapCopy(v *irValue) *irValue {
	for v != nil && v.Def != nil && v.Def.op == irOpCopy && len(v.Def.args) == 1 {
		v = v.Def.args[0]
	}
	return v
}

// call lowers a call-shaped value. name is set for *withname forms, where the
// receiver and method name identify the callee and args are the arguments.
func (l *irLifter) call(callee *irValue, args []*irValue, recv *irValue, name string) *irValue {
	in := l.add(irOpCall, nil)
	in.effect = true
	in.recv = recv
	in.recordUse(recv)
	if name != "" {
		in.name = name
	} else {
		in.use(callee)
	}
	for _, a := range args {
		in.use(a)
	}
	v := l.newValue()
	l.bind(in, v)
	return v
}

func (l *irLifter) newObject(callee *irValue, args []*irValue) *irValue {
	in := l.add(irOpNew, nil)
	in.effect = true
	in.use(callee)
	for _, a := range args {
		in.use(a)
	}
	v := l.newValue()
	l.bind(in, v)
	return v
}

func (l *irLifter) storeProp(obj *irValue, name string, value *irValue) {
	in := l.add(irOpStoreProp, nil)
	in.effect = true
	in.name = name
	in.use(obj)
	in.use(value)
}

func (l *irLifter) storeIndex(obj, idx, value *irValue) {
	in := l.add(irOpStoreIndex, nil)
	in.effect = true
	in.use(obj)
	in.use(idx)
	in.use(value)
}

func (l *irLifter) storeGlobal(name string, value *irValue) {
	in := l.add(irOpStoreGlobal, nil)
	in.effect = true
	in.name = name
	in.use(value)
}

func (l *irLifter) storeModule(name string, idx uint64, value *irValue) {
	in := l.add(irOpStoreModule, nil)
	in.effect = true
	in.name = name
	in.imm = int64(idx)
	in.use(value)
}

func (l *irLifter) returnValue(v *irValue) {
	in := l.add(irOpReturn, nil)
	in.effect = true
	if v != nil {
		in.use(v)
	}
}

func (l *irLifter) throwValue(v *irValue) {
	in := l.add(irOpThrow, nil)
	in.effect = true
	if v != nil {
		in.use(v)
	}
}

func (l *irLifter) effectExpr(e Expr) {
	in := l.add(irOpEffect, nil)
	in.effect = true
	in.expr = e
}

// unaryOperand mirrors the emitter: deprecated unary encodings carry their
// operand in a register, modern ones in the accumulator.
func (l *irLifter) unaryOperand(in *isa.Inst) *irValue {
	if regs := regsOf(in); len(regs) > 0 {
		return l.readReg(regs[0])
	}
	return l.acc
}

func (l *irLifter) rangeArgs(regs []uint32, imms []*isa.Value) []*irValue {
	if len(regs) == 0 {
		return nil
	}
	start := regs[len(regs)-1]
	count := 0
	if len(imms) > 0 {
		count = int(imms[len(imms)-1].U)
	}
	out := make([]*irValue, 0, count)
	for i := range count {
		out = append(out, l.readReg(start+uint32(i)))
	}
	return out
}

// negateValue mirrors the emitter's negate helper for callruntime.isfalse.
func (l *irLifter) negateValue(v *irValue) *irValue {
	if v != nil && v.Def != nil {
		switch v.Def.op {
		case irOpUn:
			switch v.Def.name {
			case "!":
				return v.Def.args[0]
			case "!!":
				return l.unary("!", v.Def.args[0])
			}
		case irOpBin:
			if len(v.Def.args) == 2 {
				switch v.Def.name {
				case "==":
					return l.binary("!=", v.Def.args[0], v.Def.args[1])
				case "!=":
					return l.binary("==", v.Def.args[0], v.Def.args[1])
				case "===":
					return l.binary("!==", v.Def.args[0], v.Def.args[1])
				case "!==":
					return l.binary("===", v.Def.args[0], v.Def.args[1])
				}
			}
		}
	}
	return l.unary("!", v)
}

func (l *irLifter) lift(in *isa.Inst) bool {
	if in == nil || in.Insn == nil || in.Unknown {
		return false
	}
	l.pc = uint32(in.Offset)
	raw := in.Insn.Mnemonic
	m := baseMnemonic(raw)
	regs := regsOf(in)
	imms := immsOf(in)

	if m == "nop" {
		return true
	}
	if strings.HasPrefix(m, "throw.") {
		// Runtime hole/type guards do not change source-level values; the old
		// emitter records the same note.
		l.d.notes = append(l.d.notes, m)
		return true
	}

	switch m {
	case "callruntime.istrue", "callruntime.isfalse", "callruntime.topropertykey",
		"callruntime.supercallforwardallargs",
		"callruntime.ldlazymodulevar", "callruntime.wideldlazymodulevar",
		"callruntime.ldlazysendablemodulevar", "callruntime.wideldlazysendablemodulevar",
		"callruntime.ldsendableexternalmodulevar", "callruntime.wideldsendableexternalmodulevar",
		"callruntime.ldsendablelocalmodulevar", "callruntime.wideldsendablelocalmodulevar":
		return l.liftRuntime(in, m)
	}

	if m == "lda" {
		if len(regs) == 0 {
			return false
		}
		l.acc = l.readReg(regs[0])
		return true
	}
	if m == "sta" {
		if len(regs) == 0 || l.acc == nil {
			return false
		}
		l.copyReg(regs[0], l.acc)
		return true
	}
	if m == "mov" {
		if len(regs) < 2 {
			return false
		}
		l.copyReg(regs[0], l.readReg(regs[1]))
		return true
	}

	switch m {
	case "newlexenv", "newlexenvwithname":
		if len(l.frames) >= maxLexCaptureDepth {
			return false
		}
		l.frames = append(l.frames, in.Offset)
		// Both forms set acc to undefined, matching the legacy emitter.
		l.acc = l.constValue(undefinedExpr())
		return true
	case "poplexenv":
		if len(l.frames) > 0 {
			l.frames = l.frames[:len(l.frames)-1]
		}
		// poplexenv leaves the accumulator unchanged.
		return true
	case "ldlexvar", "stlexvar":
		if len(imms) < 2 || l.lex == nil {
			return false
		}
		level, slot := int(imms[0].U), int(imms[1].U)
		cell, ok := l.lex.lexCellForInstruction(l.frames, level, slot)
		if !ok {
			return false
		}
		if m == "ldlexvar" {
			irin := l.add(irOpLexLoad, in)
			irin.name = cell.name
			irin.lexDecl = cell.declare
			v := l.newValue()
			v.ordered = true
			l.bind(irin, v)
			l.acc = v
			return true
		}
		value := l.acc
		if len(regs) > 0 {
			// deprecated.stlexvar carries the value in a register.
			value = l.readReg(regs[0])
		}
		if value == nil {
			return false
		}
		irin := l.add(irOpLexStore, in)
		irin.effect = true
		irin.name = cell.name
		irin.lexDecl = cell.declare
		irin.use(value)
		return true
	}

	if op, ok := binaryOps[m]; ok {
		if l.acc == nil {
			return false
		}
		var rhs *irValue
		switch {
		case len(regs) > 0:
			rhs = l.readReg(regs[0])
		case len(imms) > 0:
			rhs = l.constValue(numericImm(imms[0]))
		default:
			rhs = l.constValue(undefinedExpr())
		}
		// Bytecode binary ops take input0 (register/immediate) on the left and
		// the accumulator on the right, for every operator. Keep that order:
		// string + and operand side effects are not commutative.
		l.acc = l.binary(op, rhs, l.acc)
		return true
	}
	if m == "inc" || m == "dec" {
		op := "+"
		if m == "dec" {
			op = "-"
		}
		operand := l.unaryOperand(in)
		if operand == nil {
			return false
		}
		l.acc = l.binary(op, operand, l.constValue(intExpr(1)))
		return true
	}
	if op, ok := unaryOps[m]; ok {
		operand := l.unaryOperand(in)
		if operand == nil {
			return false
		}
		l.acc = l.unary(op, operand)
		return true
	}

	switch m {
	case "ldai":
		if len(imms) == 0 {
			return false
		}
		l.acc = l.constValue(intExpr(imms[0].I))
	case "fldai":
		if len(imms) == 0 {
			return false
		}
		l.acc = l.constValue(floatExpr(imms[0].F))
	case "lda.str":
		l.acc = l.constValue(stringExpr(l.d.stringID(in)))
	case "ldbigint":
		text := l.d.stringID(in)
		if text == "" {
			// Unresolvable operand: keep a named placeholder instead of
			// inventing a numeric value, matching the legacy emitter.
			l.d.need["$bigint"] = true
			l.acc = l.constValue(varExpr("$bigint"))
		} else {
			if !strings.HasSuffix(text, "n") {
				text += "n"
			}
			l.acc = l.constValue(&Const{Text: text})
		}
	case "ldnull":
		l.acc = l.constValue(nullExpr())
	case "ldundefined", "ldhole":
		l.acc = l.constValue(undefinedExpr())
	case "ldtrue":
		l.acc = l.constValue(boolExpr(true))
	case "ldfalse":
		l.acc = l.constValue(boolExpr(false))
	case "ldnan":
		l.acc = l.constValue(&Raw{Text: "NaN"})
	case "ldinfinity":
		l.acc = l.constValue(&Raw{Text: "Infinity"})
	case "ldglobal":
		l.acc = l.constValue(varExpr("globalThis"))
	case "ldthis":
		l.acc = l.constValue(varExpr("this"))
	case "ldsymbol":
		l.acc = l.constValue(varExpr("Symbol"))
	case "ldglobalvar":
		l.acc = l.constValue(globalName(l.d.stringID(in)))
	case "ldthisbyname":
		l.acc = l.propValue(l.constValue(varExpr("this")), l.d.stringID(in))
	case "stthisbyname":
		if l.acc == nil {
			return false
		}
		l.storeProp(l.constValue(varExpr("this")), l.d.stringID(in), l.acc)
	case "ldthisbyvalue":
		if l.acc == nil {
			return false
		}
		l.acc = l.indexValue(l.constValue(varExpr("this")), l.acc)
	case "stthisbyvalue":
		if len(regs) == 0 || l.acc == nil {
			return false
		}
		l.storeIndex(l.constValue(varExpr("this")), l.readReg(regs[0]), l.acc)

	case "createemptyobject":
		l.acc = l.objectValue(&ObjectLit{})
	case "createemptyarray":
		l.acc = l.arrayValue(&ArrayLit{})
	case "createobjectwithbuffer":
		l.acc = l.objectValue(l.d.literalObject(firstID(l.d, in)))
	case "createarraywithbuffer":
		l.acc = l.arrayValue(l.d.literalArray(firstID(l.d, in)))

	case "ldobjbyname":
		// The receiver's static type is unknown and the field operand is a
		// dynamic string, so this stays a property read. No irEntityField is
		// invented; see ir_entity.go.
		obj := l.acc
		if len(regs) > 0 {
			obj = l.readReg(regs[0])
		}
		if obj == nil {
			return false
		}
		l.acc = l.propValue(obj, l.d.stringID(in))
	case "ldsuperbyname":
		l.acc = l.propValue(l.constValue(varExpr("super")), l.d.stringID(in))
	case "stobjbyname", "stownbyname", "definepropertybyname", "definefieldbyname":
		if len(regs) == 0 || l.acc == nil {
			return false
		}
		l.storeProp(l.readReg(regs[0]), l.d.stringID(in), l.acc)
	case "stsuperbyname":
		if l.acc == nil {
			return false
		}
		l.storeProp(l.constValue(varExpr("super")), l.d.stringID(in), l.acc)
	case "ldobjbyvalue":
		switch {
		case len(regs) >= 2:
			l.acc = l.indexValue(l.readReg(regs[0]), l.readReg(regs[1]))
		case len(regs) == 1:
			if l.acc == nil {
				return false
			}
			l.acc = l.indexValue(l.readReg(regs[0]), l.acc)
		default:
			return false
		}
	case "stobjbyvalue", "stownbyvalue", "definepropertybyvalue", "definefieldbyvalue":
		if len(regs) < 2 || l.acc == nil {
			return false
		}
		l.storeIndex(l.readReg(regs[0]), l.readReg(regs[1]), l.acc)
	case "ldobjbyindex":
		obj := l.acc
		if len(regs) > 0 {
			obj = l.readReg(regs[0])
		}
		if obj == nil {
			return false
		}
		l.acc = l.indexValue(obj, l.constValue(intExpr(lastImm(in))))
	case "stobjbyindex", "stownbyindex":
		if len(regs) == 0 || l.acc == nil {
			return false
		}
		l.storeIndex(l.readReg(regs[0]), l.constValue(intExpr(lastImm(in))), l.acc)
	case "stownbyvaluewithnameset":
		if len(regs) < 2 || l.acc == nil {
			return false
		}
		l.storeIndex(l.readReg(regs[0]), l.readReg(regs[1]), l.acc)

	case "tryldglobalbyname":
		l.acc = l.constValue(globalName(l.d.stringID(in)))
	case "trystglobalbyname", "stglobalvar":
		if l.acc == nil {
			return false
		}
		l.storeGlobal(l.d.stringID(in), l.acc)
	case "ldlocalmodulevar":
		idx := firstImm(in)
		if name, ok := l.d.localNames[uint8(idx)]; ok && name != "" {
			l.acc = l.constValue(varExpr(name))
		} else if name, ok := l.d.moduleName[uint8(idx)]; ok && name != "" {
			l.acc = l.constValue(varExpr(name))
		} else {
			l.d.need["$module"] = true
			l.acc = l.constValue(&Index{Obj: varExpr("$module"), Idx: intExpr(int64(idx))})
		}
	case "ldexternalmodulevar":
		idx := firstImm(in)
		if name, ok := l.d.moduleName[uint8(idx)]; ok && name != "" {
			l.acc = l.constValue(varExpr(name))
		} else {
			name := "$import" + strconv.FormatUint(idx, 10)
			l.d.need[name] = true
			l.acc = l.constValue(varExpr(name))
		}
	case "stmodulevar":
		if l.acc == nil {
			return false
		}
		idx := firstImm(in)
		if name, ok := l.d.exportNames[uint8(idx)]; ok && name != "" {
			l.storeModule(name, idx, l.acc)
		} else {
			l.d.need["$module"] = true
			l.storeModule("", idx, l.acc)
		}
	case "getmodulenamespace":
		l.acc = l.constValue(varExpr(l.d.moduleNamespaceVar(in)))

	case "callarg0", "callarg1", "callarg2", "callarg3",
		"callargs0", "callargs1", "callargs2", "callargs3":
		if l.acc == nil {
			return false
		}
		args := make([]*irValue, 0, len(regs))
		for _, r := range regs {
			args = append(args, l.readReg(r))
		}
		l.acc = l.call(l.acc, args, nil, "")
	case "callrange", "callargsrange":
		if l.acc == nil {
			return false
		}
		l.acc = l.call(l.acc, l.rangeArgs(regs, imms), nil, "")
	case "callthis0", "callthis1", "callthis2", "callthis3":
		if l.acc == nil || len(regs) == 0 {
			return false
		}
		args := make([]*irValue, 0, len(regs)-1)
		for _, r := range regs[1:] {
			args = append(args, l.readReg(r))
		}
		l.acc = l.callWithReceiver(l.acc, args, l.readReg(regs[0]))
	case "callthisrange":
		if l.acc == nil || len(regs) == 0 {
			return false
		}
		start := regs[len(regs)-1]
		count := int(lastImm(in))
		args := make([]*irValue, 0, count)
		for i := 1; i <= count; i++ {
			args = append(args, l.readReg(start+uint32(i)))
		}
		l.acc = l.callWithReceiver(l.acc, args, l.readReg(start))
	case "callthis0withname", "callthis1withname", "callthis2withname", "callthis3withname":
		name := l.d.stringID(in)
		if name == "" || len(regs) == 0 {
			return false
		}
		args := make([]*irValue, 0, len(regs)-1)
		for _, r := range regs[1:] {
			args = append(args, l.readReg(r))
		}
		l.acc = l.call(nil, args, l.readReg(regs[0]), name)
	case "callthisrangewithname":
		name := l.d.stringID(in)
		if name == "" || len(regs) == 0 {
			return false
		}
		start := regs[len(regs)-1]
		count := int(lastImm(in))
		args := make([]*irValue, 0, count)
		for i := 1; i <= count; i++ {
			args = append(args, l.readReg(start+uint32(i)))
		}
		l.acc = l.call(nil, args, l.readReg(start), name)
	case "newobjrange":
		if len(regs) == 0 {
			return false
		}
		start := regs[len(regs)-1]
		count := int(lastImm(in))
		args := make([]*irValue, 0, count)
		for i := 1; i < count; i++ {
			args = append(args, l.readReg(start+uint32(i)))
		}
		l.acc = l.newObject(l.readReg(start), args)
	case "newobjapply":
		if l.acc == nil {
			return false
		}
		args := make([]*irValue, 0, len(regs))
		for _, r := range regs {
			args = append(args, l.readReg(r))
		}
		l.acc = l.newObject(l.acc, args)

	case "definefunc", "definemethod":
		l.acc = l.methodValue(in)
	case "definegettersetterbyvalue":
		// Accessor definitions are emitted by the class model; keep the
		// accumulator value and record a note for transparency.
		l.d.notes = append(l.d.notes, "definegettersetterbyvalue")
	case "defineclasswithbuffer":
		// Keep a class entity only when the constructor operand proves the
		// class; otherwise fall back to the constructor/method entity exactly
		// like the legacy emitter.
		if ent := l.d.irClassEntityFor(in); ent != nil {
			l.acc = l.classValue(ent, in)
		} else {
			l.acc = l.methodValue(in)
		}

	case "supercallthisrange", "supercallrange":
		args := l.rangeArgs(regs, imms)
		l.call(l.constValue(varExpr("super")), args, nil, "")
		l.acc = l.constValue(varExpr("this"))

	case "typeof":
		if l.acc == nil {
			return false
		}
		l.acc = l.unary("typeof", l.acc)
	case "instanceof":
		if len(regs) == 0 || l.acc == nil {
			return false
		}
		l.acc = l.binary("instanceof", l.readReg(regs[0]), l.acc)
	case "isin", "testin":
		if len(regs) == 0 || l.acc == nil {
			return false
		}
		l.acc = l.binary("in", l.readReg(regs[0]), l.acc)
	case "delobjprop":
		var obj, key *irValue
		switch {
		case len(regs) >= 2:
			// deprecated.delobjprop: v1 object, v2 key.
			obj, key = l.readReg(regs[0]), l.readReg(regs[1])
		case len(regs) == 1:
			// Current form: acc is the key, v is the object.
			obj, key = l.readReg(regs[0]), l.acc
		default:
			return false
		}
		if obj == nil || key == nil {
			return false
		}
		l.acc = l.unary("delete", l.indexValue(obj, key))
	case "setobjectwithproto":
		dest, proto := l.acc, (*irValue)(nil)
		switch {
		case len(regs) >= 2:
			// deprecated.setobjectwithproto: v1 destination, v2 prototype.
			dest, proto = l.readReg(regs[0]), l.readReg(regs[1])
		case len(regs) == 1:
			proto = l.readReg(regs[0])
		default:
			return false
		}
		if dest == nil || proto == nil {
			return false
		}
		callee := l.propValue(l.constValue(varExpr("Object")), "setPrototypeOf")
		l.call(callee, []*irValue{dest, proto}, nil, "")
		l.acc = dest
	case "copydataproperties":
		dest, src := (*irValue)(nil), l.acc
		switch {
		case len(regs) >= 2:
			// deprecated.copydataproperties: v1 destination, v2 source.
			dest, src = l.readReg(regs[0]), l.readReg(regs[1])
		case len(regs) == 1:
			dest = l.readReg(regs[0])
		default:
			return false
		}
		if dest == nil || src == nil {
			return false
		}
		callee := l.propValue(l.constValue(varExpr("Object")), "assign")
		l.call(callee, []*irValue{dest, src}, nil, "")
		l.acc = dest
	case "dynamicimport":
		arg := l.acc
		if len(regs) > 0 {
			// deprecated.dynamicimport carries the module operand in a
			// register and writes the accumulator.
			arg = l.readReg(regs[0])
		}
		if arg == nil {
			return false
		}
		callee := l.constValue(&Raw{Text: "import"})
		l.acc = l.call(callee, []*irValue{arg}, nil, "")
	case "apply":
		// acc is the function, v1 the this argument and v2 the argument array.
		if len(regs) < 2 || l.acc == nil {
			return false
		}
		callee := l.propValue(l.acc, "apply")
		l.acc = l.call(callee, []*irValue{l.readReg(regs[0]), l.readReg(regs[1])}, nil, "")
	case "copyrestargs":
		// The renderer binds the method's arguments to its variadic args
		// parameter, so the rest slice starts at imm.
		callee := l.propValue(l.constValue(varExpr("args")), "slice")
		l.acc = l.call(callee, []*irValue{l.constValue(uintExpr(firstImm(in)))}, nil, "")
	case "supercallspread":
		if len(regs) == 0 {
			return false
		}
		callee := l.constValue(varExpr("super"))
		l.call(callee, []*irValue{l.unary("...", l.readReg(regs[0]))}, nil, "")
		l.acc = l.constValue(varExpr("this"))
	case "getunmappedargs":
		// The rendered method receives every argument through args.
		l.acc = l.constValue(varExpr("args"))
	case "tonumber", "tonumeric":
		operand := l.unaryOperand(in)
		if operand == nil {
			return false
		}
		l.acc = l.conversion("Number", operand)
	case "tostring":
		if l.acc == nil {
			return false
		}
		l.acc = l.conversion("String", l.acc)
	case "toboolean":
		if l.acc == nil {
			return false
		}
		l.acc = l.unary("!!", l.acc)
	case "isnull":
		if l.acc == nil {
			return false
		}
		l.acc = l.binary("===", l.acc, l.constValue(nullExpr()))
	case "isundefined":
		if l.acc == nil {
			return false
		}
		l.acc = l.binary("===", l.acc, l.constValue(undefinedExpr()))
	case "istrue":
		if l.acc == nil {
			return false
		}
		l.acc = l.unary("!!", l.acc)
	case "isfalse":
		if l.acc == nil {
			return false
		}
		l.acc = l.unary("!", l.acc)

	case "throw":
		l.throwValue(l.acc)
		l.acc = l.constValue(undefinedExpr())
	case "return":
		l.returnValue(l.acc)
	case "returnundefined":
		l.returnValue(nil)
	default:
		return false
	}
	return true
}

// liftRuntime lowers the explicit callruntime.* whitelist.
func (l *irLifter) liftRuntime(in *isa.Inst, m string) bool {
	switch m {
	case "callruntime.istrue":
		if l.acc == nil {
			return false
		}
		l.acc = l.unary("!!", l.acc)
	case "callruntime.isfalse":
		if l.acc == nil {
			return false
		}
		l.acc = l.negateValue(l.acc)
	case "callruntime.topropertykey":
		if l.acc == nil {
			return false
		}
		l.acc = l.conversion("String", l.acc)
	case "callruntime.supercallforwardallargs":
		l.effectExpr(&Call{Callee: varExpr("super"), Args: []Expr{&Un{Op: "...", X: varExpr("arguments")}}})
		l.acc = l.constValue(varExpr("this"))
	case "callruntime.ldlazymodulevar", "callruntime.wideldlazymodulevar":
		l.acc = l.constValue(varExpr(l.d.moduleImportName(firstImm(in), true)))
	case "callruntime.ldlazysendablemodulevar", "callruntime.wideldlazysendablemodulevar":
		l.acc = l.constValue(varExpr(l.d.moduleImportName(firstImm(in), true)))
	case "callruntime.ldsendableexternalmodulevar", "callruntime.wideldsendableexternalmodulevar":
		l.acc = l.constValue(varExpr(l.d.moduleImportName(firstImm(in), false)))
	case "callruntime.ldsendablelocalmodulevar", "callruntime.wideldsendablelocalmodulevar":
		idx := firstImm(in)
		if name := l.d.localModuleName(idx); name != "" {
			l.acc = l.constValue(varExpr(name))
		} else {
			l.d.need["$module"] = true
			l.acc = l.constValue(&Index{Obj: varExpr("$module"), Idx: intExpr(int64(idx))})
		}
	default:
		return false
	}
	return true
}
