package decomp

import "github.com/elnx/abdec/internal/abc"

// renderModuleVars renders top-level module bindings recovered from
// func_main_0 before the class/function bodies. The default implementation
// emits nothing; module initialization recovery populates it.
func renderModuleVars(f *abc.File, classes []*abc.Class, cache *methodCache) string {
	return ""
}
