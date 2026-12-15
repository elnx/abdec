package decomp

import "github.com/elnx/abdec/internal/abc"

// renderModuleImportLines renders module-record imports for sourcePath. It is
// the single hook for request rewriting and import grouping; the default
// implementation preserves the historical one-import-per-line behavior.
func renderModuleImportLines(sourcePath string, imports []abc.ModuleImport) []string {
	var out []string
	for _, imp := range imports {
		if line := moduleImportLine(imp); line != "" {
			out = append(out, line)
		}
	}
	return out
}

// renderModuleExportLines renders module-record exports for sourcePath.
func renderModuleExportLines(sourcePath string, exports []abc.ModuleExport) []string {
	var out []string
	for _, ex := range exports {
		if line := moduleExportLine(ex); line != "" {
			out = append(out, line)
		}
	}
	return out
}
