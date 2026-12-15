package decomp

import (
	"fmt"
	"maps"
	"slices"
	"strconv"

	"github.com/elnx/abdec/internal/isa"
)

// Marker comments emitted where compiler resume guards are reduced. They
// preserve the audit trail for generator.throw()/return() injection without
// keeping synthetic state-machine variables in the source body.
const (
	generatorThrowMarker  = "generator.throw(): throws the resumed value"
	generatorReturnMarker = "generator.return(): returns the resumed value"
)

type generatorGuardKind uint8

const (
	generatorGuardNone generatorGuardKind = iota
	generatorGuardThrow
	generatorGuardReturn
)

func generatorGuardMarker(kind generatorGuardKind, mode int64, hasMode bool) string {
	base := generatorThrowMarker
	if kind == generatorGuardReturn {
		base = generatorReturnMarker
	}
	if hasMode {
		return fmt.Sprintf("%s (resume mode %d)", base, mode)
	}
	return base
}

// trackGeneratorRegWrite remembers the value a register held before the
// resume-mode marker was stored into it. The state-machine guard consumes the
// marker at the end of the block; restoring the previous binding keeps later
// branch paths from leaking $resumeMode into user expressions.
func (d *dctx) trackGeneratorRegWrite(r uint32, e Expr) {
	if !isResumeModeExpr(e) {
		return
	}
	if d.generatorModeSaved == nil {
		d.generatorModeSaved = map[uint32]Expr{}
	}
	if _, ok := d.generatorModeSaved[r]; ok {
		return
	}
	old, had := d.env.reg[r]
	if !had {
		old = nil
	}
	d.generatorModeSaved[r] = old
}

// restoreGeneratorRegWrites restores the bindings captured while lowering a
// resume-mode guard.
func (d *dctx) restoreGeneratorRegWrites() {
	for r, old := range d.generatorModeSaved {
		if old == nil {
			delete(d.env.reg, r)
		} else {
			d.env.reg[r] = old
		}
	}
	clear(d.generatorModeSaved)
}

func isResumeModeExpr(e Expr) bool {
	v, ok := e.(*Var)
	return ok && v.Name == generatorResumeMode
}

// resumeModeConst parses a nonnegative integer constant used in a resume guard.
func resumeModeConst(e Expr) (int64, bool) {
	c, ok := e.(*Const)
	if !ok {
		return 0, false
	}
	v, err := strconv.ParseInt(c.Text, 0, 64)
	if err != nil || v < 0 {
		return 0, false
	}
	return v, true
}

// resumeGuardComparison inspects a positive branch condition. It reports the
// non-mode operand of an equality comparison with $resumeMode. isConst is true
// when that operand parses as a nonnegative resume mode; corrupted register
// tracking can leave an arbitrary expression on the other side.
func resumeGuardComparison(cond Expr) (other Expr, mode int64, isConst, ok bool) {
	b, ok := cond.(*Bin)
	if !ok || (b.Op != "==" && b.Op != "===") {
		return nil, 0, false, false
	}
	switch {
	case isResumeModeExpr(b.L):
		other = b.R
	case isResumeModeExpr(b.R):
		other = b.L
	default:
		return nil, 0, false, false
	}
	if isResumeModeExpr(other) {
		return nil, 0, false, false
	}
	if v, ok := resumeModeConst(other); ok {
		return other, v, true, true
	}
	return other, 0, false, true
}

// resumeGuardBodyKind classifies a single-statement guard body. When mode is
// known, the compiler's even=return / odd=throw pairing is enforced.
func resumeGuardBodyKind(stmt Stmt, mode int64, isConst bool) generatorGuardKind {
	switch s := stmt.(type) {
	case *Throw:
		if !isGeneratorResumeValue(s.Value) {
			return generatorGuardNone
		}
		if isConst && mode%2 == 0 {
			return generatorGuardNone
		}
		return generatorGuardThrow
	case *Return:
		if !isGeneratorResumeValue(s.Value) {
			return generatorGuardNone
		}
		if isConst && mode%2 == 1 {
			return generatorGuardNone
		}
		return generatorGuardReturn
	}
	return generatorGuardNone
}

// classifyGeneratorResumeGuard returns the guard description when s is exactly
// a compiler resume dispatch guard:
//
//	if (<mode> == $resumeMode) { throw <resumed value>; }
//	if (<mode> == $resumeMode) { return <resumed value>; }
//
// The mode may be any nonnegative constant (even pairs with return, odd with
// throw). A non-constant operand is accepted as a corrupted guard only when
// the body unambiguously throws/returns the resumed value; this keeps
// register-tracking slips from leaking synthetic markers into user code.
func classifyGeneratorResumeGuard(s *If) (generatorGuardKind, int64, bool, bool) {
	if len(s.Else) != 0 || len(s.Then) != 1 {
		return generatorGuardNone, 0, false, false
	}
	_, mode, isConst, ok := resumeGuardComparison(s.Cond)
	if !ok {
		return generatorGuardNone, 0, false, false
	}
	kind := resumeGuardBodyKind(s.Then[0], mode, isConst)
	if kind == generatorGuardNone {
		return generatorGuardNone, 0, false, false
	}
	return kind, mode, isConst, true
}

// probeGeneratorGuardBlock checks whether block bi is a terminal guard body
// (throw/return of the resumed value), optionally reached through a chain of
// unconditional-jump trampoline blocks. It returns the resumed value so callers
// can tell await results from true generator yields. It evaluates the terminal
// block against a scratch copy so the real emission state is untouched.
func (d *dctx) probeGeneratorGuardBlock(guardBlock, bi int) (generatorGuardKind, Expr, []int, bool) {
	var chain []int
	prev := guardBlock
	cur := bi
	for range 8 {
		if cur < 0 || cur >= len(d.cfg.blocks) || cur == guardBlock || d.emitted[cur] {
			return generatorGuardNone, nil, nil, false
		}
		b := d.cfg.blocks[cur]
		if len(b.insts) == 0 {
			return generatorGuardNone, nil, nil, false
		}
		for _, p := range b.pred {
			if p != prev {
				return generatorGuardNone, nil, nil, false
			}
		}
		last := b.insts[len(b.insts)-1]
		if last.Insn != nil && last.Insn.Jump && !last.Insn.Cond {
			te := len(b.insts) - 1
			if !onlyNoopInstructions(b.insts[:te]) {
				return generatorGuardNone, nil, nil, false
			}
			next := d.cfg.blockAtOffset(last.Target)
			if next < 0 {
				return generatorGuardNone, nil, nil, false
			}
			chain = append(chain, cur)
			prev = cur
			cur = next
			continue
		}
		break
	}
	if cur < 0 || cur >= len(d.cfg.blocks) || d.emitted[cur] {
		return generatorGuardNone, nil, nil, false
	}
	b := d.cfg.blocks[cur]
	for _, p := range b.pred {
		if p != prev {
			return generatorGuardNone, nil, nil, false
		}
	}
	probe := *d
	probe.stmts = nil
	probe.env = d.env.clone()
	probe.used = maps.Clone(d.used)
	probe.decls = maps.Clone(d.decls)
	probe.need = maps.Clone(d.need)
	probe.labels = maps.Clone(d.labels)
	probe.jumpLabels = maps.Clone(d.jumpLabels)
	probe.suppressLabels = maps.Clone(d.suppressLabels)
	probe.definedLabels = maps.Clone(d.definedLabels)
	probe.emitted = maps.Clone(d.emitted)
	probe.tryEmitted = slices.Clone(d.tryEmitted)
	probe.handled = maps.Clone(d.handled)
	probe.generatorModeSaved = maps.Clone(d.generatorModeSaved)
	probe.notes = slices.Clone(d.notes)
	probe.depth = d.depth + 1
	probe.emitBlock(b, false)
	if len(probe.stmts) != 1 {
		return generatorGuardNone, nil, nil, false
	}
	chain = append(chain, cur)
	switch s := probe.stmts[0].(type) {
	case *Throw:
		if isGeneratorResumeValue(s.Value) {
			return generatorGuardThrow, s.Value, chain, true
		}
	case *Return:
		if isGeneratorResumeValue(s.Value) {
			return generatorGuardReturn, s.Value, chain, true
		}
	}
	return generatorGuardNone, nil, nil, false
}

// onlyNoopInstructions reports whether a trampoline block contains only nop
// instructions before its final jump. Any observable instruction keeps the
// block out of a guard-body chain.
func onlyNoopInstructions(insts []isa.Inst) bool {
	for i := range insts {
		if insts[i].Insn == nil || baseMnemonic(insts[i].Insn.Mnemonic) != "nop" {
			return false
		}
	}
	return true
}

// suppressGeneratorGuardMarker reports whether a reduced resume guard needs no
// audit marker. In async methods the resumed value is an await result
// (`$awaitN`): source `await` already propagates rejections, so the compiler
// throw/return dispatch is state-machine machinery rather than generator
// semantics. True generator yields resume through `$resume` and keep their
// markers, including in async generators.
func (d *dctx) suppressGeneratorGuardMarker(value Expr) bool {
	if !d.isAsyncMethod() {
		return false
	}
	v, ok := value.(*Var)
	return ok && isAwaitResultName(v.Name)
}

// tryGeneratorResumeGuard recognizes a resume guard at the conditional branch
// of block i. It consumes the guard's terminal successor, emits an explicit
// marker for the throw/return path unless it is await machinery, and returns
// the normal successor block.
func (d *dctx) tryGeneratorResumeGuard(i int, cond Expr, t, f int) (normal int, keepMode, ok bool) {
	// Target branch is the guard body: cond itself is the resume comparison.
	if _, mode, isConst, ok := resumeGuardComparison(cond); ok {
		if kind, value, blocks, ok := d.probeGeneratorGuardBlock(i, t); ok {
			for _, bi := range blocks {
				d.emitted[bi] = true
			}
			if !d.suppressGeneratorGuardMarker(value) {
				d.emit(&Comment{Text: generatorGuardMarker(kind, mode, isConst)})
			}
			d.setAcc(undefinedExpr())
			// A generator emits the return guard immediately before the throw
			// guard reusing the same mode register; keep the binding until the
			// pair is consumed.
			return f, kind == generatorGuardReturn, true
		}
	}
	// Fallthrough branch is the guard body: !cond is the resume comparison.
	guardCond := negate(cond)
	if _, mode, isConst, ok := resumeGuardComparison(guardCond); ok {
		if kind, value, blocks, ok := d.probeGeneratorGuardBlock(i, f); ok {
			for _, bi := range blocks {
				d.emitted[bi] = true
			}
			if !d.suppressGeneratorGuardMarker(value) {
				d.emit(&Comment{Text: generatorGuardMarker(kind, mode, isConst)})
			}
			d.setAcc(undefinedExpr())
			return t, kind == generatorGuardReturn, true
		}
	}
	return 0, false, false
}
