package decomp

import (
	"fmt"
	"path"
	"sort"
	"strings"

	"github.com/elnx/abdec/internal/abc"
)

// SourceFile is one generated source file.
type SourceFile struct {
	Path    string
	Content []byte
}

// BuildStats summarizes one ABC decompilation.
type BuildStats struct {
	Classes int
	Methods int
	Files   int
}

// BuildProject groups records by their SOURCE_FILE tag and renders one ArkTS
// source file per original source path. The ABC file name is only used in the
// header comment.
func BuildProject(f *abc.File, abcName, defaultModule string) ([]SourceFile, BuildStats, []string) {
	var stats BuildStats
	var warnings []string
	type group struct {
		path    string
		classes []*abc.Class
	}
	groups := map[string]*group{}
	for _, c := range f.Classes {
		if strings.HasPrefix(c.Descriptor, "L@") || strings.HasPrefix(c.Descriptor, "[") ||
			strings.HasPrefix(c.Name, "_ES") {
			continue
		}
		p := classSourcePath(c, defaultModule)
		if p == "" {
			continue
		}
		g := groups[p]
		if g == nil {
			g = &group{path: p}
			groups[p] = g
		}
		g.classes = append(g.classes, c)
	}
	var paths []string
	for p := range groups {
		paths = append(paths, p)
	}
	sort.Strings(paths)
	var out []SourceFile
	for _, p := range paths {
		g := groups[p]
		sort.Slice(g.classes, func(i, j int) bool { return g.classes[i].ID < g.classes[j].ID })
		var b strings.Builder
		fmt.Fprintf(&b, "// Decompiled by abdec from %s (abc %s)\n", abcName, f.Header.VersionString())
		fmt.Fprintf(&b, "// Original source: %s\n", g.path)
		b.WriteString("// Best-effort reconstruction; the output is not guaranteed to compile.\n\n")
		seen := map[string]int{}
		for _, c := range g.classes {
			if len(c.Methods) == 0 && len(c.Fields) == 0 {
				continue
			}
			stats.Classes++
			renderClass(&b, f, c, seen, &stats)
		}
		// Module initializers become top-level functions.
		mainCount := 0
		for _, c := range g.classes {
			for _, m := range c.Methods {
				if m.Name != "func_main_0" || m.Code == nil {
					continue
				}
				mainCount++
				name := "$moduleMain"
				if mainCount > 1 {
					name = fmt.Sprintf("$moduleMain%d", mainCount)
				}
				stats.Methods++
				fmt.Fprintf(&b, "function %s(...args: any[]): any {\n", name)
				renderMethodBody(&b, f, m, &stats)
				b.WriteString("}\n\n")
			}
		}
		out = append(out, SourceFile{Path: g.path, Content: []byte(b.String())})
		stats.Files++
	}
	return out, stats, warnings
}

func classSourcePath(c *abc.Class, module string) string {
	raw := c.SourceFile
	if strings.Contains(raw, "|") {
		parts := strings.Split(raw, "|")
		raw = parts[len(parts)-1]
		if module == "" {
			module = parts[0]
		}
	}
	raw = strings.ReplaceAll(raw, "\\", "/")
	raw = strings.TrimPrefix(raw, "/")
	raw = path.Clean(raw)
	if raw == "." || raw == "" || strings.HasPrefix(raw, "../") {
		raw = ""
	}
	if raw == "" {
		return derivePath(c.Descriptor, module)
	}
	if !strings.Contains(raw, "/") {
		if d := derivePath(c.Descriptor, module); d != "" {
			return d
		}
	}
	raw = strings.TrimSuffix(strings.TrimSuffix(strings.TrimSuffix(raw, ".ts"), ".js"), ".mjs")
	if !strings.HasSuffix(raw, ".ets") {
		raw += ".ets"
	}
	if strings.HasPrefix(raw, "src/") {
		if module != "" {
			raw = module + "/" + raw
		}
		return raw
	}
	if strings.HasPrefix(raw, "ets/") {
		raw = "src/main/" + raw
	} else if !strings.Contains(raw, "/src/") && module != "" && !strings.HasPrefix(raw, module+"/") {
		raw = "src/main/ets/" + raw
	}
	if module != "" && !strings.HasPrefix(raw, module+"/") && !strings.Contains(raw, "/src/") {
		raw = module + "/" + raw
	}
	return raw
}

func derivePath(desc string, module string) string {
	d := strings.TrimSuffix(strings.TrimPrefix(desc, "L"), ";")
	if d == "" || strings.HasPrefix(d, "@") {
		return ""
	}
	parts := strings.Split(d, "/")
	if strings.HasPrefix(d, "pkg_modules/") {
		return d + ".ets"
	}
	for i, p := range parts {
		if p == "src" && i+1 < len(parts) {
			return strings.Join(parts[i:], "/") + ".ets"
		}
		if p == "ets" {
			m := module
			if m == "" && i >= 1 {
				m = parts[i-1]
			}
			if m == "" || strings.Contains(m, ".") {
				m = "entry"
			}
			return m + "/src/main/ets/" + strings.Join(parts[i+1:], "/") + ".ets"
		}
	}
	base := abc.ArkTSClassName(desc)
	if base == "" {
		return ""
	}
	if module == "" {
		module = "entry"
	}
	return module + "/src/main/ets/" + base + ".ets"
}

func renderClass(b *strings.Builder, f *abc.File, c *abc.Class, seen map[string]int, stats *BuildStats) {
	name := c.Name
	if name == "" || name == "Anonymous" {
		name = fmt.Sprintf("Anonymous%d", c.ID)
	}
	seen[name]++
	if n := seen[name]; n > 1 {
		name = fmt.Sprintf("%s_%d", name, n)
	}
	fmt.Fprintf(b, "// record: %s (0x%x)\n", c.Descriptor, c.ID)
	b.WriteString("export class ")
	b.WriteString(name)
	if super := f.ClassAt(c.SuperID); super != nil && super.Name != "" && super.Name != "Object" {
		b.WriteString(" extends ")
		b.WriteString(super.Name)
	}
	var ifaces []string
	for _, id := range c.Interfaces {
		if ic := f.ClassAt(id); ic != nil && ic.Name != "" {
			ifaces = append(ifaces, ic.Name)
		}
	}
	if len(ifaces) > 0 {
		b.WriteString(" implements ")
		b.WriteString(strings.Join(ifaces, ", "))
	}
	b.WriteString(" {\n")

	fields := inferFields(f, c, stats)
	for _, fl := range fields {
		fmt.Fprintf(b, "  %s: %s;\n", fl.name, fl.typ)
	}
	if len(fields) > 0 {
		b.WriteByte('\n')
	}

	usedNames := map[string]int{}
	for _, m := range c.Methods {
		if m.Name == "func_main_0" {
			continue
		}
		if strings.Contains(m.Name, "static_initializer") {
			continue
		}
		mn := methodDisplayName(m, usedNames)
		if mn == "" {
			continue
		}
		stats.Methods++
		ctor := m.IsConstructor() || mn == "constructor"
		if ctor {
			b.WriteString("  constructor(...args: any[]) {\n")
		} else {
			fmt.Fprintf(b, "  %s(...args: any[]): any {\n", mn)
		}
		renderMethodBody(b, f, m, stats)
		if ctor {
			b.WriteString("  }\n\n")
		} else {
			b.WriteString("  }\n\n")
		}
	}
	b.WriteString("}\n\n")
}

type fieldInfo struct {
	name string
	typ  string
}

func inferFields(f *abc.File, c *abc.Class, stats *BuildStats) []fieldInfo {
	skip := map[string]bool{
		"pkgName": true, "isCommonjs": true, "hasTopLevelAwait": true,
		"isSharedModule": true, "scopeNames": true, "moduleRecordIdx": true,
		"moduleRequestPhaseIdx": true, "jsonFileContent": true,
	}
	seen := map[string]bool{}
	var out []fieldInfo
	add := func(name, typ string) {
		if seen[name] || name == "" || strings.HasPrefix(name, "$") || strings.HasPrefix(name, "__") || strings.Contains(name, "@") {
			return
		}
		if skip[name] {
			return
		}
		seen[name] = true
		out = append(out, fieldInfo{name: name, typ: typ})
	}
	for _, fl := range c.Fields {
		add(fl.Name, fl.TypeText)
	}
	// Recover source fields from this.x assignments in constructors and other
	// methods. Compiler-generated state fields use a leading __.
	for _, m := range c.Methods {
		if m.Code == nil {
			continue
		}
		r, err := Method(f, m)
		if err != nil {
			continue
		}
		collectThisFields(r.Stmts, add)
	}
	return out
}

func collectThisFields(stmts []Stmt, add func(string, string)) {
	for _, s := range stmts {
		switch x := s.(type) {
		case *Assign:
			if p, ok := x.Target.(*Prop); ok {
				if v, ok := p.Obj.(*Var); ok && v.Name == "this" {
					add(p.Name, inferType(x.Value))
				}
			}
		case *If:
			collectThisFields(x.Then, add)
			collectThisFields(x.Else, add)
		case *While:
			collectThisFields(x.Body, add)
		}
	}
}

func inferType(e Expr) string {
	switch x := e.(type) {
	case *Const:
		if strings.HasPrefix(x.Text, "\"") || strings.HasPrefix(x.Text, "'") {
			return "string"
		}
		if x.Text == "true" || x.Text == "false" {
			return "boolean"
		}
		if x.Text == "null" || x.Text == "undefined" {
			return "any"
		}
		return "number"
	case *ArrayLit:
		return "any[]"
	case *ObjectLit:
		return "Record<string, any>"
	case *New:
		if v, ok := x.Callee.(*Var); ok {
			return v.Name
		}
	}
	return "any"
}

func methodDisplayName(m *abc.Method, used map[string]int) string {
	n := m.Name
	if n == "" {
		return ""
	}
	if strings.Contains(n, "=#") || n == "<ctor>" {
		return "constructor"
	}
	// Strip compiler-generated accessor/lambda prefixes.
	if i := strings.LastIndex(n, ">#"); i >= 0 {
		n = n[i+2:]
	} else if i := strings.LastIndex(n, "<#"); i >= 0 {
		n = n[i+2:]
	} else if strings.Contains(n, "=@") || strings.Contains(n, ">@") || strings.Contains(n, "#*#") {
		n = "$lambda"
	}
	n = strings.ReplaceAll(n, "^", "_")
	n = sanitizeMember(n)
	if n == "" {
		n = "$fn"
	}
	if validIdent(n) {
		used[n]++
		if used[n] > 1 {
			n = fmt.Sprintf("%s_%d", n, used[n])
		}
	}
	return n
}

func renderMethodBody(b *strings.Builder, f *abc.File, m *abc.Method, stats *BuildStats) {
	r, err := Method(f, m)
	if err != nil {
		fmt.Fprintf(b, "    // decompilation failed: %v\n", err)
		return
	}
	if len(r.Decls) > 0 {
		b.WriteString("    let ")
		for i, d := range r.Decls {
			if i > 0 {
				b.WriteString(", ")
			}
			b.WriteString(d)
			b.WriteString(": any")
		}
		b.WriteString(";\n")
	}
	for _, s := range r.Stmts {
		s.writeStmt(b, 2)
	}
}
