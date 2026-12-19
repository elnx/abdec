package decomp

import (
	"fmt"
	"strings"

	"github.com/elnx/abdec/internal/abc"
)

// renderClassFields renders the field declarations at the top of a class.
// Declarations come from class metadata and from field assignments recovered
// across constructors, static initializers and other methods. Initializers are
// emitted only when their evaluation is provably safe to move to the field.
func renderClassFields(b *strings.Builder, f *abc.File, c *abc.Class, cache *methodCache, names methodNames) {
	renderClassFieldsWithPlan(b, buildClassFieldPlan(f, c, cache, names))
}

func renderClassFieldsWithPlan(b *strings.Builder, plan *classFieldPlan) {
	for _, fl := range plan.fields {
		for _, decor := range fl.decors {
			fmt.Fprintf(b, "  %s\n", decor)
		}
		if fl.hasInit {
			fmt.Fprintf(b, "  %s%s: %s = %s;\n", fieldModifiers(fl.flags), fl.name, fl.typ, fl.init)
		} else {
			fmt.Fprintf(b, "  %s%s: %s;\n", fieldModifiers(fl.flags), fl.name, fl.typ)
		}
	}
	if len(plan.fields) > 0 {
		b.WriteByte('\n')
	}
}

// isPerfTraceStatesHelper recognizes the compiler's `$perfTraceStates`
// top-level function injected alongside perf tracer guards. Only the exact
// helper name, four-argument shape, and body (return undefined, optionally
// after exporting entries read from the fourth argument's first array slot)
// are skipped; unrelated user functions stay rendered.
func isPerfTraceStatesHelper(f *abc.File, c *abc.Class, m *abc.Method, cache *methodCache) bool {
	if m == nil || m.Name == "" || !strings.HasPrefix(m.Name, "#*#") {
		return false
	}
	if methodDisplayName(m, map[string]int{}) != "$perfTraceStates" {
		return false
	}
	if m.Code != nil && m.Code.NumArgs != 0 && m.Code.NumArgs != 4 {
		return false
	}
	if cache == nil {
		return false
	}
	stmts, rewrite, ok := normalizedMethodStmts(f, m, cache)
	if !ok {
		return false
	}
	arg3Names := map[string]bool{"a3": true}
	if name := rewrite.renames["a3"]; name != "" && name != "this" {
		arg3Names[name] = true
	}
	return perfTraceStatesHelperStmts(stmts, arg3Names)
}

func perfTraceStatesHelperStmts(stmts []Stmt, arg3Names map[string]bool) bool {
	sawAssign := false
	sawReturn := false
	for _, s := range stmts {
		switch x := s.(type) {
		case *Comment:
			continue
		case *Let:
			if sawAssign || sawReturn || x == nil || x.Value == nil {
				return false
			}
			if !arg3Names[x.Name] {
				if idx, ok := argIndex(x.Name, 64); !ok || idx != 3 {
					return false
				}
			}
			if !perfTraceStatesArg3Expr(x.Value) {
				return false
			}
		case *Assign:
			if sawReturn || !perfTraceStatesExportAssign(x, arg3Names) {
				return false
			}
			sawAssign = true
		case *Return:
			if sawReturn || !moduleTrivialDefaultReturn(x.Value) {
				return false
			}
			sawReturn = true
		default:
			return false
		}
	}
	return sawReturn
}

func perfTraceStatesArg3Expr(e Expr) bool {
	x, ok := e.(*Index)
	if !ok || x == nil {
		return false
	}
	v, ok := x.Obj.(*Var)
	if !ok || v.Name != "args" {
		return false
	}
	c, ok := x.Idx.(*Const)
	return ok && c != nil && strings.TrimSpace(c.Text) == "3"
}

func perfTraceStatesExportAssign(x *Assign, arg3Names map[string]bool) bool {
	if x == nil || x.Value == nil {
		return false
	}
	prop, ok := x.Target.(*Prop)
	if !ok || prop == nil || prop.Name == "" || !validIdent(prop.Name) {
		return false
	}
	exports, ok := prop.Obj.(*Var)
	if !ok || exports.Name != "exports" {
		return false
	}
	idx, ok := x.Value.(*Index)
	if !ok || idx == nil || !modulePerfIndexConst(idx.Idx) {
		return false
	}
	switch obj := idx.Obj.(type) {
	case *Var:
		if arg3Names[obj.Name] {
			return true
		}
		arg, ok := argIndex(obj.Name, 64)
		return ok && arg == 3
	case *Index:
		return perfTraceStatesArg3Expr(obj)
	}
	return false
}

// suppressModuleMainExtra reports whether func_main_0 rendering can be omitted
// beyond the ArkUI page plan. It is true only when every statement is compiler
// wiring whose effects are represented elsewhere: exports already rendered by
// renderModuleExportLines, re-exported modules, or static initializers whose
// assignments were fully recovered as field initializers.
func suppressModuleMainExtra(f *abc.File, c *abc.Class, cache *methodCache) bool {
	return suppressPureModuleMain(f, c, cache)
}

// skipScaffoldMethod reports whether a compiler-generated method should be
// omitted from rendered output: synthetic default constructors, constructors
// whose field initializers were hoisted to declarations, and lambda methods
// consumed as field initializers.
func skipScaffoldMethod(f *abc.File, c *abc.Class, m *abc.Method, cache *methodCache) bool {
	if m == nil {
		return false
	}
	if isPerfTraceStatesHelper(f, c, m, cache) {
		return true
	}
	if isStaticInitializerMethod(m) {
		return true
	}
	if m.IsConstructor() {
		if hoist, _ := constructorHoistInits(f, m, cache); hoist {
			return true
		}
		return syntheticConstructor(f, m, cache)
	}
	return isConsumedFieldLambda(f, c, m, cache)
}

// skipScaffoldMethodWithPlan is skipScaffoldMethod for the class render loop,
// reusing the constructor and consumed-lambda decisions made while building
// the field plan. Without it each constructor rebuilt the class method-name
// map and each field lambda rescanned every constructor, which made large
// classes quadratic in method count.
func skipScaffoldMethodWithPlan(f *abc.File, c *abc.Class, m *abc.Method, cache *methodCache, plan *classFieldPlan) bool {
	if m == nil {
		return false
	}
	if isPerfTraceStatesHelper(f, c, m, cache) {
		return true
	}
	if isStaticInitializerMethod(m) {
		return true
	}
	if m.IsConstructor() {
		if plan != nil {
			if hoist, ok := plan.hoisted[m]; ok && f != nil && c != nil && f.ClassAt(m.ClassID) == c {
				if hoist {
					return true
				}
			} else if hoist, _ := constructorHoistInits(f, m, cache); hoist {
				return true
			}
		} else if hoist, _ := constructorHoistInits(f, m, cache); hoist {
			return true
		}
		return syntheticConstructor(f, m, cache)
	}
	return plan != nil && plan.consumed[m]
}
