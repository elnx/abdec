package decomp

import (
	"fmt"
	"path"
	"path/filepath"
	"sort"
	"strings"

	"github.com/elnx/abdec/internal/abc"
)

// renderModuleImportLines renders module-record imports for sourcePath. It
// rewrites project paths to relative requests, converts internal @ohos module
// requests to their public module or kit name, and groups named kit imports.
func renderModuleImportLines(sourcePath string, imports []abc.ModuleImport) []string {
	type plannedImport struct {
		kit  string
		spec kitNamedImport
		line string
	}
	planned := make([]plannedImport, 0, len(imports))
	kitGroups := map[string][]kitNamedImport{}

	for _, imp := range imports {
		if imp.LocalName == "" {
			continue
		}
		if !imp.Namespace {
			if kit, spec, ok := resolveKitImport(imp); ok {
				planned = append(planned, plannedImport{kit: kit, spec: spec})
				kitGroups[kit] = append(kitGroups[kit], spec)
				continue
			}
		}
		rewritten := imp
		rewritten.Request = rewriteImportRequest(sourcePath, imp)
		line := moduleImportLine(rewritten)
		if line == "" {
			continue
		}
		planned = append(planned, plannedImport{line: line})
	}

	seenLines := map[string]bool{}
	emittedKits := map[string]bool{}
	out := make([]string, 0, len(planned))
	for _, item := range planned {
		if item.kit == "" {
			if seenLines[item.line] {
				continue
			}
			seenLines[item.line] = true
			out = append(out, item.line)
			continue
		}
		if emittedKits[item.kit] {
			continue
		}
		emittedKits[item.kit] = true
		line := kitNamedImportLine(item.kit, kitGroups[item.kit])
		if line == "" || seenLines[line] {
			continue
		}
		seenLines[line] = true
		out = append(out, line)
	}
	return out
}

// renderModuleExportLines renders module-record exports for sourcePath with the
// same request rewrite as imports for re-export (`from`) clauses.
func renderModuleExportLines(sourcePath string, exports []abc.ModuleExport) []string {
	seen := map[string]bool{}
	out := make([]string, 0, len(exports))
	for _, ex := range exports {
		line := rewrittenModuleExportLine(sourcePath, ex)
		if line == "" || seen[line] {
			continue
		}
		seen[line] = true
		out = append(out, line)
	}
	return out
}

type kitNamedImport struct {
	ImportName string
	LocalName  string
}

func (d kitModuleDef) exportName(name string) (string, bool) {
	if name == "" {
		return "", false
	}
	for _, exp := range d.Exports {
		if exp == name {
			return exp, true
		}
	}
	return "", false
}

// publicModuleRequest normalizes an internal @ohos:<rest> request, and also
// accepts an already public @ohos.<rest> request.
func publicModuleRequest(request string) (module, rest string, ok bool) {
	switch {
	case strings.HasPrefix(request, "@ohos:"):
		rest = strings.TrimPrefix(request, "@ohos:")
	case strings.HasPrefix(request, "@ohos."):
		rest = strings.TrimPrefix(request, "@ohos.")
	default:
		return "", "", false
	}
	if rest == "" {
		return "", "", false
	}
	return "@ohos." + rest, rest, true
}

// resolveKitImport maps a named or default-like module-record import to one
// named export of its public kit. It fails closed for ambiguous mappings so
// the caller keeps the direct @ohos request instead of inventing a binding.
func resolveKitImport(imp abc.ModuleImport) (kit string, spec kitNamedImport, ok bool) {
	module, _, ok := publicModuleRequest(imp.Request)
	if !ok {
		return "", kitNamedImport{}, false
	}
	def, ok := kitModuleTable[module]
	if !ok {
		return "", kitNamedImport{}, false
	}
	if imp.ImportName != "" && imp.ImportName != "default" {
		exp, ok := def.exportName(imp.ImportName)
		if !ok {
			return "", kitNamedImport{}, false
		}
		return def.Kit, kitNamedImport{ImportName: exp, LocalName: imp.LocalName}, true
	}
	if exp, ok := def.exportName(imp.LocalName); ok {
		return def.Kit, kitNamedImport{ImportName: exp, LocalName: imp.LocalName}, true
	}
	if def.Default != "" {
		if exp, ok := def.exportName(def.Default); ok {
			return def.Kit, kitNamedImport{ImportName: exp, LocalName: imp.LocalName}, true
		}
	}
	if len(def.Exports) == 1 {
		return def.Kit, kitNamedImport{ImportName: def.Exports[0], LocalName: imp.LocalName}, true
	}
	return "", kitNamedImport{}, false
}

func kitNamedImportLine(kit string, specs []kitNamedImport) string {
	if len(specs) == 0 {
		return ""
	}
	uniq := make([]kitNamedImport, 0, len(specs))
	seen := map[kitNamedImport]bool{}
	for _, spec := range specs {
		if spec.ImportName == "" || spec.LocalName == "" || seen[spec] {
			continue
		}
		seen[spec] = true
		uniq = append(uniq, spec)
	}
	sort.Slice(uniq, func(i, j int) bool {
		if uniq[i].ImportName != uniq[j].ImportName {
			return uniq[i].ImportName < uniq[j].ImportName
		}
		return uniq[i].LocalName < uniq[j].LocalName
	})
	parts := make([]string, 0, len(uniq))
	for _, spec := range uniq {
		if spec.LocalName == spec.ImportName {
			parts = append(parts, spec.ImportName)
		} else {
			parts = append(parts, spec.ImportName+" as "+spec.LocalName)
		}
	}
	if len(parts) == 0 {
		return ""
	}
	return fmt.Sprintf("import { %s } from '%s';", strings.Join(parts, ", "), kit)
}

func rewriteImportRequest(sourcePath string, imp abc.ModuleImport) string {
	request := imp.Request
	if module, _, ok := publicModuleRequest(request); ok {
		if def, ok := kitModuleTable[module]; ok && imp.Namespace {
			return def.Kit
		}
		return module
	}
	if isProjectModuleRequest(request) {
		return relativeModuleRequest(sourcePath, request)
	}
	return request
}

func rewriteExportRequest(sourcePath, request string) string {
	if module, _, ok := publicModuleRequest(request); ok {
		if def, ok := kitModuleTable[module]; ok {
			return def.Kit
		}
		return module
	}
	if isProjectModuleRequest(request) {
		return relativeModuleRequest(sourcePath, request)
	}
	return request
}

func isProjectModuleRequest(request string) bool {
	if request == "" || strings.HasPrefix(request, "@") {
		return false
	}
	if request == "." || strings.HasPrefix(request, "./") || strings.HasPrefix(request, "../") {
		return false
	}
	if strings.HasPrefix(request, "/") || strings.Contains(request, ":") {
		return false
	}
	return !isNativeRequest(request)
}

func relativeModuleRequest(sourcePath, request string) string {
	req := trimModuleExtension(path.Clean(request))
	dir := "."
	if sourcePath != "" {
		dir = path.Dir(sourcePath)
	}
	rel, err := filepath.Rel(dir, req)
	if err != nil {
		return request
	}
	rel = filepath.ToSlash(rel)
	if rel == "." {
		return "."
	}
	if rel != ".." && !strings.HasPrefix(rel, "../") && !strings.HasPrefix(rel, "./") {
		rel = "./" + rel
	}
	return rel
}

func trimModuleExtension(request string) string {
	ext := path.Ext(request)
	switch strings.ToLower(ext) {
	case ".ets", ".ts", ".js", ".mjs", ".cjs":
		return strings.TrimSuffix(request, ext)
	default:
		return request
	}
}

func rewrittenModuleExportLine(sourcePath string, ex abc.ModuleExport) string {
	switch ex.Kind {
	case "star":
		if ex.Request == "" {
			return ""
		}
		return fmt.Sprintf("export * from '%s';", rewriteExportRequest(sourcePath, ex.Request))
	case "indirect":
		name := ex.ImportName
		if name == "" {
			name = ex.ExportName
		}
		if name == "" {
			return ""
		}
		if ex.Request == "" {
			return localExportLine(name, ex.ExportName)
		}
		request := ex.Request
		if module, _, ok := publicModuleRequest(request); ok {
			if def, ok := kitModuleTable[module]; ok {
				if resolved, ok := resolveKitExportName(def, ex.ImportName, ex.ExportName); ok {
					name = resolved
					request = def.Kit
				} else {
					request = module
				}
			} else {
				request = module
			}
		} else if isProjectModuleRequest(request) {
			request = relativeModuleRequest(sourcePath, request)
		}
		if ex.ExportName == "" || ex.ExportName == name {
			return fmt.Sprintf("export { %s } from '%s';", name, request)
		}
		return fmt.Sprintf("export { %s as %s } from '%s';", name, ex.ExportName, request)
	default:
		return moduleExportLine(ex)
	}
}

func resolveKitExportName(def kitModuleDef, importName, exportName string) (string, bool) {
	if importName == "" || importName == "default" {
		if exp, ok := def.exportName(exportName); ok {
			return exp, true
		}
		if def.Default != "" {
			if exp, ok := def.exportName(def.Default); ok {
				return exp, true
			}
		}
		if len(def.Exports) == 1 {
			return def.Exports[0], true
		}
		return "", false
	}
	return def.exportName(importName)
}
