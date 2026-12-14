package decomp

import "github.com/elnx/abdec/internal/isa"

// Stable names for values delivered by the generator state machine.
const (
	generatorResumeValue = "$resume"
	generatorResumeMode  = "$resumeMode"
)

// execGeneratorOp handles generator/async state-machine opcodes:
//
//	suspendgenerator <gen>  ; yield acc to the consumer
//	resumegenerator         ; acc receives the value passed to next()/throw()
//	getresumemode           ; acc receives the completion mode (0 next, 1 throw, ...)
//
// Rebuilding the state machine is out of scope. The suspension stays visible
// as the original yield/await expression, while the resumed value and
// completion mode become the stable $resume/$resumeMode markers. The
// surrounding comparisons and throw/return instructions are left untouched, so
// the method still structures. The hook declines opcodes it does not own so
// the normal fallback runs.
func (d *dctx) execGeneratorOp(in *isa.Inst) bool {
	switch baseMnemonic(in.Insn.Mnemonic) {
	case "suspendgenerator":
		d.suspendGenerator(in)
		return true
	case "resumegenerator":
		d.need[generatorResumeValue] = true
		d.setAcc(varExpr(generatorResumeValue))
		return true
	case "getresumemode":
		d.need[generatorResumeMode] = true
		d.setAcc(varExpr(generatorResumeMode))
		return true
	}
	return false
}

// suspendGenerator lowers one suspension point. The yielded value is kept as a
// source-level expression so the generator does not lose it:
//
//   - an await already produced by asyncfunctionawaituncaught is emitted once,
//     as that same await, never as a second await;
//   - a plain value becomes `yield value`;
//   - undefined carries no information and is dropped;
//   - an unresolved intrinsic (Raw) is dropped too: its text can mention
//     temporaries that cleanup cannot traverse, so inlining it would be unsound.
//
// The value delivered on resumption comes from resumegenerator, so acc is reset
// to undefined after the suspension.
func (d *dctx) suspendGenerator(in *isa.Inst) {
	value := d.suspendGeneratorValue(in)
	switch v := value.(type) {
	case *Await:
		d.emit(&ExprStmt{Value: v})
	case *Raw:
		// Compiler intrinsic; not source information. Consume as a no-op.
	default:
		if c, ok := value.(*Const); ok && c.Text == "undefined" {
			break
		}
		d.emit(&ExprStmt{Value: &Un{Op: "yield ", X: value}})
	}
	d.setAcc(undefinedExpr())
}

// suspendGeneratorValue returns the value passed to the consumer. The modern
// encoding carries it in the accumulator; the deprecated two-register encoding
// carries the generator in v1 and the value in v2.
func (d *dctx) suspendGeneratorValue(in *isa.Inst) Expr {
	if in.Insn.Acc != isa.AccInOut {
		if regs := regsOf(in); len(regs) >= 2 {
			return d.reg(regs[1])
		}
	}
	return d.acc()
}

// finishGenerator performs a final generator/async lowering pass over the
// emitted method body. The default leaves it unchanged.
func (d *dctx) finishGenerator(stmts []Stmt) []Stmt { return stmts }
