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
