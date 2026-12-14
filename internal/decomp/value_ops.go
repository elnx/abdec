package decomp

import (
	"fmt"
	"strings"

	"github.com/elnx/abdec/internal/abc"
	"github.com/elnx/abdec/internal/isa"
)

// execValueOp handles value/module/object opcodes that do not have a dedicated
// arm in exec/generic. Each case produces a source-level approximation and
// returns true; an unrecognized instruction returns false so the normal
// fallback runs.
func (d *dctx) execValueOp(in *isa.Inst) bool {
	if in == nil || in.Insn == nil {
		return false
	}
	m := baseMnemonic(in.Insn.Mnemonic)
	regs := regsOf(in)
	switch m {
	case "ldbigint":
		text := d.stringID(in)
		if text == "" {
			// Unresolvable operand: keep a named placeholder instead of
			// inventing a numeric value.
			d.need["$bigint"] = true
			d.setAcc(varExpr("$bigint"))
			return true
		}
		if !strings.HasSuffix(text, "n") {
			text += "n"
		}
		d.setAcc(&Const{Text: text})
		return true

	case "istrue":
		d.setAcc(&Un{Op: "!!", X: d.acc()})
		return true
	case "isfalse":
		d.setAcc(&Un{Op: "!", X: d.acc()})
		return true

	case "getmodulenamespace":
		d.setAcc(varExpr(d.moduleNamespaceVar(in)))
		return true

	case "dynamicimport":
		arg := d.acc()
		if len(regs) > 0 {
			// deprecated.dynamicimport carries the module operand in a
			// register and writes the accumulator.
			arg = d.reg(regs[0])
		}
		d.setAcc(&Call{Callee: &Raw{Text: "import"}, Args: []Expr{arg}})
		return true

	case "delobjprop":
		var obj, key Expr
		switch {
		case len(regs) >= 2:
			// deprecated.delobjprop: v1 object, v2 key.
			obj, key = d.reg(regs[0]), d.reg(regs[1])
		case len(regs) == 1:
			// Current form: acc is the key, v is the object.
			obj, key = d.reg(regs[0]), d.acc()
		default:
			return false
		}
		d.setAcc(&Un{Op: "delete", X: &Index{Obj: obj, Idx: key}})
		return true

	case "setobjectwithproto":
		dest, proto := d.acc(), Expr(nil)
		switch {
		case len(regs) >= 2:
			// deprecated.setobjectwithproto: v1 destination, v2 prototype.
			dest, proto = d.reg(regs[0]), d.reg(regs[1])
		case len(regs) == 1:
			proto = d.reg(regs[0])
		default:
			return false
		}
		d.emit(&ExprStmt{Value: &Call{
			Callee: &Prop{Obj: varExpr("Object"), Name: "setPrototypeOf"},
			Args:   []Expr{dest, proto},
		}})
		d.setAcc(dest)
		return true

	case "stownbyvaluewithnameset":
		if len(regs) < 2 {
			return false
		}
		// object[key] = acc; the accumulator keeps the stored value.
		d.assign(&Index{Obj: d.reg(regs[0]), Idx: d.reg(regs[1])}, d.acc())
		return true

	case "copydataproperties":
		dest, src := Expr(nil), d.acc()
		switch {
		case len(regs) >= 2:
			// deprecated.copydataproperties: v1 destination, v2 source.
			dest, src = d.reg(regs[0]), d.reg(regs[1])
		case len(regs) == 1:
			dest = d.reg(regs[0])
		default:
			return false
		}
		d.emit(&ExprStmt{Value: &Call{
			Callee: &Prop{Obj: varExpr("Object"), Name: "assign"},
			Args:   []Expr{dest, src},
		}})
		d.setAcc(dest)
		return true
	}
	return false
}

// moduleData returns the module record of the current method's class, if any.
func (d *dctx) moduleData() *abc.ModuleData {
	if d.f == nil || d.m == nil {
		return nil
	}
	if c := d.f.ClassAt(d.m.ClassID); c != nil {
		return d.f.ModuleDataForClass(c)
	}
	return nil
}

// namespaceName resolves the local name bound to the module namespace slot
// selected by the instruction. The deprecated encoding names the module
// request directly; the current encoding uses an index into the namespace
// imports section of the module record.
func (d *dctx) namespaceName(in *isa.Inst) (string, bool) {
	md := d.moduleData()
	if req := d.stringID(in); req != "" {
		req = abc.NormalizeModuleRequest(req)
		if md != nil {
			for _, imp := range md.Imports {
				if imp.Namespace && imp.Request == req && imp.LocalName != "" {
					return imp.LocalName, true
				}
			}
		}
		return "", false
	}
	idx := int(firstImm(in))
	if md != nil {
		n := 0
		for _, imp := range md.Imports {
			if !imp.Namespace {
				continue
			}
			if n == idx && imp.LocalName != "" {
				return imp.LocalName, true
			}
			n++
		}
		// Some producers index module requests directly instead of the
		// namespace import table.
		if idx < len(md.Requests) {
			for _, imp := range md.Imports {
				if imp.Namespace && int(imp.RequestIndex) == idx && imp.LocalName != "" {
					return imp.LocalName, true
				}
			}
		}
	}
	if idx >= 0 && idx <= 255 {
		if name, ok := d.moduleName[uint8(idx)]; ok && name != "" {
			return name, true
		}
	}
	return "", false
}

// moduleNamespaceVar returns the variable that stands for the module namespace
// and records it as a needed declaration when no import name was resolved.
func (d *dctx) moduleNamespaceVar(in *isa.Inst) string {
	if name, ok := d.namespaceName(in); ok {
		return name
	}
	idx := firstImm(in)
	name := "$moduleNamespace"
	if idx != 0 {
		name = fmt.Sprintf("$moduleNamespace%d", idx)
	}
	d.need[name] = true
	return name
}
