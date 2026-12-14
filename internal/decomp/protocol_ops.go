package decomp

import (
	"fmt"

	"github.com/elnx/abdec/internal/isa"
)

// execProtocolOp handles the ArkTS iterator, spread, rest-argument and
// call-with-argument-array opcodes. It returns false for anything else so the
// generic fallback keeps the instruction visible.
//
// The iterator opcodes keep the compiler helper spelling that
// forof_recover.go matches (lowercase getiterator/getpropiterator/
// getnextpropname raw calls) because for-of/for-in recovery runs on the
// already emitted statements and consumes those exact shapes. Everything else
// is rendered as ordinary ArkTS constructs.
func (d *dctx) execProtocolOp(in *isa.Inst) bool {
	m := baseMnemonic(in.Insn.Mnemonic)
	regs := regsOf(in)
	switch m {
	case "getiterator":
		// acc is the iterable; imm selects the lowering variant. The variant
		// with imm 0 is the one for-of recovery understands, so keep its
		// two-argument helper text. Other variants keep a readable name.
		iterable := exprString(d.acc())
		if firstImm(in) == 0 {
			d.setAcc(&Raw{Text: fmt.Sprintf("getiterator(%s, 0)", iterable)})
			return true
		}
		d.setAcc(&Raw{Text: fmt.Sprintf("getIterator(%s)", iterable)})
		return true
	case "getpropiterator":
		// acc is the object. for-in recovery consumes this helper spelling.
		d.setAcc(&Raw{Text: fmt.Sprintf("getpropiterator(%s)", exprString(d.acc()))})
		return true
	case "getnextpropname":
		if len(regs) == 0 {
			return false
		}
		// The enumerator register feeds the next-property helper; for-in
		// recovery matches this exact shape.
		d.setAcc(&Raw{Text: fmt.Sprintf("getnextpropname(%s)", exprString(d.reg(regs[0])))})
		return true
	case "starrayspread":
		// acc is the spread source, v1 the destination array and v2 the index
		// the elements are written at. Splicing models the in-place copy and
		// keeps the destination's length and identity intact for later code.
		if len(regs) < 2 {
			return false
		}
		d.emit(&ExprStmt{Value: &Call{
			Callee: &Prop{Obj: d.reg(regs[0]), Name: "splice"},
			Args:   []Expr{d.reg(regs[1]), intExpr(0), &Un{Op: "...", X: d.acc()}},
		}})
		return true
	case "apply":
		// acc is the function, v1 the this argument and v2 the argument array.
		// The result is materialized because the call has side effects and a
		// register may keep it for more than one use.
		if len(regs) < 2 {
			return false
		}
		d.setAcc(d.call(&Prop{Obj: d.acc(), Name: "apply"}, []Expr{d.reg(regs[0]), d.reg(regs[1])}))
		return true
	case "copyrestargs":
		// The renderer binds the method's arguments to its variadic `args`
		// parameter, so the rest slice starts at imm. Materializing keeps the
		// slice taken where the instruction runs.
		d.setAcc(d.call(&Prop{Obj: varExpr("args"), Name: "slice"}, []Expr{uintExpr(firstImm(in))}))
		return true
	case "supercallspread":
		if len(regs) == 0 {
			return false
		}
		d.emit(&ExprStmt{Value: &Call{
			Callee: varExpr("super"),
			Args:   []Expr{&Un{Op: "...", X: d.reg(regs[0])}},
		}})
		// The super constructor call leaves its result (this) in acc.
		d.setAcc(varExpr("this"))
		return true
	case "getunmappedargs":
		// The rendered method receives every argument through `args`, so the
		// unmapped argument list is that array.
		d.setAcc(varExpr("args"))
		return true
	}
	return false
}
