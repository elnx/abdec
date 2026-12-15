package decomp

import (
	"strconv"
	"strings"

	"github.com/elnx/abdec/internal/abc"
	"github.com/elnx/abdec/internal/isa"
)

// irSupportedOps is the straight-line whitelist. It names base mnemonics:
// baseMnemonic strips wide./deprecated. prefixes. It intentionally covers only
// instructions whose lowering is a local expression or a local store; anything
// that needs the CFG (branches, loops, try), a lexical/sendable environment,
// or a runtime helper outside irSupportedRuntime is rejected.
var irSupportedOps = func() map[string]bool {
	m := map[string]bool{
		"nop": true,

		"lda": true, "sta": true, "mov": true,
		"ldai": true, "fldai": true, "lda.str": true,
		"ldnull": true, "ldundefined": true, "ldtrue": true, "ldfalse": true,
		"ldhole": true, "ldnan": true, "ldinfinity": true,
		"ldthis": true, "ldglobal": true, "ldglobalvar": true, "ldsymbol": true,
		"ldthisbyname": true, "stthisbyname": true, "ldthisbyvalue": true, "stthisbyvalue": true,

		"createemptyobject": true, "createemptyarray": true,
		"createobjectwithbuffer": true, "createarraywithbuffer": true,

		"ldobjbyname": true, "ldobjbyvalue": true, "ldobjbyindex": true,
		"stobjbyname": true, "stownbyname": true,
		"stobjbyvalue": true, "stownbyvalue": true,
		"stobjbyindex": true, "stownbyindex": true,
		"definepropertybyname": true, "definefieldbyname": true,
		"definepropertybyvalue": true, "definefieldbyvalue": true,
		"ldsuperbyname": true, "stsuperbyname": true,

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

		"inc": true, "dec": true, "typeof": true, "instanceof": true,
		"isin": true, "testin": true,
		"tonumber": true, "tonumeric": true, "tostring": true, "toboolean": true,
		"isnull": true, "isundefined": true, "istrue": true, "isfalse": true,

		"throw": true, "return": true, "returnundefined": true,
		"supercallthisrange": true, "supercallrange": true,
	}
	// Arithmetic, comparison, bitwise, shift and unary operators are shared
	// with the emitter so the two backends cannot drift apart.
	for op := range binaryOps {
		m[op] = true
	}
	for op := range unaryOps {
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

// irSupportedMnemonic reports whether one decoded instruction belongs to the
// straight-line whitelist. throw.* guards are safe no-ops, matching the old
// emitter's note-only handling.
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

// irSupportReason applies the deterministic support check. It returns a short
// reason when the method cannot use the straight-line backend.
func irSupportReason(f *abc.File, m *abc.Method) (string, bool) {
	if m == nil || m.Code == nil || len(m.Code.Bytes) == 0 {
		return "no code", false
	}
	if len(m.Code.TryBlocks) != 0 {
		return "try blocks", false
	}
	c := buildCFG(f, m.Code.Bytes, m.Code.TryBlocks)
	if len(c.handlers) != 0 || len(c.tries) != 0 {
		return "exception handlers", false
	}
	if len(c.loops) != 0 {
		return "loops", false
	}
	features := classifyCFG(c)
	if features.Generator || features.Async || features.HasLexEnv {
		return "generator/async/lex env", false
	}
	for i, b := range c.blocks {
		if !c.reachable[i] {
			return "unreachable block", false
		}
		// Straight-line means every block falls through to the next one.
		if len(b.succ) > 1 {
			return "branch", false
		}
		if len(b.succ) == 1 && b.succ[0] != i+1 {
			return "non-linear edge", false
		}
		for j := range b.insts {
			in := &b.insts[j]
			if in.Insn == nil || in.Unknown {
				return "unknown opcode", false
			}
			if in.Insn.Jump {
				return "control flow", false
			}
			if !irSupportedMnemonic(in.Insn.Mnemonic) {
				return "opcode " + in.Insn.Mnemonic, false
			}
		}
	}
	return "", true
}

// irSupports is the boolean form of the support check.
func irSupports(f *abc.File, m *abc.Method) bool {
	_, ok := irSupportReason(f, m)
	return ok
}

// irLifter lowers one method into the value IR. It keeps the current value of
// the accumulator and of every register, so register reuse naturally creates a
// new value on each write.
type irLifter struct {
	d    *dctx
	meth *irMethod
	regs map[uint32]*irValue
	acc  *irValue
}

// liftIR lowers the method of d after the support check has passed. It returns
// nil,false on any operand shape the lifter does not understand; callers keep
// the old emitter then.
func liftIR(d *dctx) (*irMethod, bool) {
	if d == nil || d.f == nil || d.m == nil || d.cfg == nil {
		return nil, false
	}
	meth := newIRMethod(d.f, d.m)
	l := &irLifter{d: d, meth: meth, regs: map[uint32]*irValue{}}
	for bi, b := range d.cfg.blocks {
		var irb *irBlock
		if bi == 0 {
			irb = meth.Entry
		} else {
			irb = &irBlock{Index: bi}
			meth.Blocks = append(meth.Blocks, irb)
		}
		meth.block = irb
		for j := range b.insts {
			if !l.lift(&b.insts[j]) {
				return nil, false
			}
		}
	}
	// Wire the linear successors so the model is complete for later passes.
	for i, b := range meth.Blocks {
		if i+1 < len(meth.Blocks) {
			b.Succ = append(b.Succ, meth.Blocks[i+1])
			meth.Blocks[i+1].Pred = append(meth.Blocks[i+1].Pred, b)
		}
	}
	return meth, true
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

// readReg returns the current value of register r. A register that has not
// been written in this method is a source-level argument/local and keeps its
// stable vN/aN name.
func (l *irLifter) readReg(r uint32) *irValue {
	if v, ok := l.regs[r]; ok {
		return v
	}
	in := l.add(irOpReg, nil)
	v := l.newValue()
	in.name = l.d.regName(r)
	l.bind(in, v)
	l.regs[r] = v
	l.d.used[r] = true
	return v
}

// copyReg records a register write. The copy is a distinct value even when the
// register is reused; code generation looks through it when rendering.
func (l *irLifter) copyReg(r uint32, src *irValue) *irValue {
	in := l.add(irOpCopy, nil)
	in.reg = r
	in.use(src)
	v := l.newValue()
	v.ordered = src.ordered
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

// methodValue records a function/method reference as an entity value. The name
// comes from the same methodRef helper the old emitter uses, so both backends
// resolve a reference identically until R2-S adds the class-level name map.
func (l *irLifter) methodValue(e Expr, src *isa.Inst) *irValue {
	in := l.add(irOpMethod, src)
	if v, ok := e.(*Var); ok {
		in.name = v.Name
	} else {
		in.expr = e
	}
	v := l.newValue()
	l.bind(in, v)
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
		if nonCommutative[op] {
			l.acc = l.binary(op, rhs, l.acc)
		} else {
			l.acc = l.binary(op, l.acc, rhs)
		}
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
		l.acc = l.call(l.acc, args, l.readReg(regs[0]), "")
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
		l.acc = l.call(l.acc, args, l.readReg(start), "")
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
		l.acc = l.methodValue(l.d.methodRef(in), in)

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
