package decomp

import (
	"fmt"
	"strings"

	"github.com/elnx/abdec/internal/abc"
	"github.com/elnx/abdec/internal/isa"
)

// This file partitions one ABC record into the source-level declarations it
// actually represents. ArkTS compiles a whole source file into a single module
// record whose method names encode lexical members:
//
//	#*#<name>              top-level function
//	#*@<n>*#...            top-level lambda/closure (only when reachable)
//	#~@<idx>=#<ClassName>  constructor of class group <idx>
//	#~@<idx>...#name       method/lambda of class group <idx>
//
// A record that looks like an ordinary class (plain method names, or a group
// whose constructor cannot be named) fails safe to the historical one-class
// rendering so no method is dropped.

type moduleMethodKind uint8

const (
	moduleMethodOrdinary moduleMethodKind = iota
	moduleMethodSkipped
	moduleMethodTopNamed
	moduleMethodTopAnon
	moduleMethodGroupMethod
	moduleMethodGroupCtor
)

type moduleMethodInfo struct {
	kind     moduleMethodKind
	groupKey string
	ctorName string
}

type moduleClassGroup struct {
	key     string
	name    string
	primary bool
	ctor    *abc.Method
	methods []*abc.Method
}

type moduleTopEntry struct {
	method    *abc.Method
	named     bool
	reachable bool
}

type moduleLayout struct {
	record   *abc.Class
	failSafe bool
	tops     []moduleTopEntry
	groups   []moduleClassGroup
}

// moduleConstructorClassName recovers the class name encoded in a constructor
// method such as "#~@0=#LoadSACallbackStub". It returns "" when the raw name
// has no usable class-name suffix.
func moduleConstructorClassName(raw string) string {
	i := strings.LastIndex(raw, "=#")
	if i < 0 {
		return ""
	}
	name := sanitizeMember(raw[i+2:])
	if name == "" || name == "$" || name == "constructor" || !validIdent(name) {
		return ""
	}
	return name
}

func parseModuleMethod(m *abc.Method) moduleMethodInfo {
	if m == nil {
		return moduleMethodInfo{kind: moduleMethodOrdinary}
	}
	n := m.Name
	if methodNameSkipped(m) {
		return moduleMethodInfo{kind: moduleMethodSkipped}
	}
	if i := strings.Index(n, "~@"); i >= 0 {
		// The class-group marker is emitted after a leading '#' (direct class
		// group) or '*' (class group nested in a top-level lambda).
		if i == 0 || (n[i-1] != '#' && n[i-1] != '*') {
			return moduleMethodInfo{kind: moduleMethodOrdinary}
		}
		rest := n[i+2:]
		j := 0
		for j < len(rest) && !strings.ContainsRune("=><#*", rune(rest[j])) {
			j++
		}
		key := rest[:j]
		if key == "" {
			return moduleMethodInfo{kind: moduleMethodOrdinary}
		}
		tail := rest[j:]
		if strings.HasPrefix(tail, "=#") || strings.HasPrefix(tail, "=") {
			info := moduleMethodInfo{kind: moduleMethodGroupCtor, groupKey: key}
			if strings.HasPrefix(tail, "=#") {
				info.ctorName = moduleConstructorClassName(n)
			}
			return info
		}
		return moduleMethodInfo{kind: moduleMethodGroupMethod, groupKey: key}
	}
	switch {
	case strings.HasPrefix(n, "#*@"):
		return moduleMethodInfo{kind: moduleMethodTopAnon}
	case strings.HasPrefix(n, "#*#"):
		if i := strings.LastIndexByte(n, '#'); i >= 0 {
			suffix := strings.TrimLeft(n[i+1:], "^")
			if !hasIdentRune(suffix) {
				return moduleMethodInfo{kind: moduleMethodTopAnon}
			}
		}
		return moduleMethodInfo{kind: moduleMethodTopNamed}
	default:
		return moduleMethodInfo{kind: moduleMethodOrdinary}
	}
}

// recordHasUserFields reports whether a record carries any non-compiler field.
// Module records only contain compiler metadata fields; a record with real
// fields must not lose them when it has no class group.
func recordHasUserFields(c *abc.Class) bool {
	if c == nil {
		return false
	}
	skip := map[string]bool{
		"pkgName": true, "isCommonjs": true, "hasTopLevelAwait": true,
		"isSharedModule": true, "scopeNames": true, "moduleRecordIdx": true,
		"moduleRequestPhaseIdx": true, "jsonFileContent": true,
	}
	for _, fl := range c.Fields {
		if fl == nil {
			continue
		}
		name := fl.Name
		if name == "" || strings.HasPrefix(name, "$") || strings.HasPrefix(name, "__") || strings.Contains(name, "@") {
			continue
		}
		if skip[name] {
			continue
		}
		return true
	}
	return false
}

// buildModuleLayout partitions c's methods. refs is an optional method-id
// reference graph (source id -> target ids) used to keep only reachable
// top-level lambdas; when nil, named top-level functions are still emitted and
// lambdas stay unreachable. The returned layout is deterministic: methods are
// grouped and ordered by their first appearance in c.Methods.
func buildModuleLayout(c *abc.Class, refs map[uint32]map[uint32]bool) moduleLayout {
	if c == nil {
		return moduleLayout{failSafe: true}
	}
	layout := moduleLayout{record: c}
	var tops []moduleTopEntry
	groupsByKey := map[string]*moduleClassGroup{}
	var groupOrder []string
	failSafe := false

	for _, m := range c.Methods {
		if m == nil {
			continue
		}
		info := parseModuleMethod(m)
		switch info.kind {
		case moduleMethodSkipped:
			continue
		case moduleMethodOrdinary:
			failSafe = true
		case moduleMethodTopNamed:
			tops = append(tops, moduleTopEntry{method: m, named: true, reachable: true})
		case moduleMethodTopAnon:
			tops = append(tops, moduleTopEntry{method: m})
		case moduleMethodGroupCtor, moduleMethodGroupMethod:
			g := groupsByKey[info.groupKey]
			if g == nil {
				g = &moduleClassGroup{key: info.groupKey}
				groupsByKey[info.groupKey] = g
				groupOrder = append(groupOrder, info.groupKey)
			}
			if info.kind == moduleMethodGroupCtor {
				if info.ctorName == "" || (g.ctor != nil) || (g.name != "" && g.name != info.ctorName) {
					failSafe = true
				}
				if g.ctor == nil {
					g.ctor = m
				}
				if g.name == "" {
					g.name = info.ctorName
				}
			}
			g.methods = append(g.methods, m)
		}
	}

	groups := make([]moduleClassGroup, 0, len(groupOrder))
	for _, key := range groupOrder {
		g := groupsByKey[key]
		if g.ctor == nil || g.name == "" || !validIdent(g.name) {
			failSafe = true
		}
		groups = append(groups, *g)
	}
	if failSafe {
		return moduleLayout{record: c, failSafe: true}
	}
	if len(groups) == 0 && len(tops) == 0 && recordHasUserFields(c) {
		return moduleLayout{record: c, failSafe: true}
	}
	for i := range groups {
		if c.Name != "" && groups[i].name == c.Name {
			groups[i].primary = true
			break
		}
	}
	markReachableTopLambdas(c, tops, groups, refs, false)
	layout.tops = tops
	layout.groups = groups
	return layout
}

// markReachableTopLambdas keeps top-level lambdas that are reachable from a
// named top-level function, a class-group method, or the module initializer.
// Unreferenced compiler-only lambdas stay out of the rendered output.
func markReachableTopLambdas(c *abc.Class, tops []moduleTopEntry, groups []moduleClassGroup, refs map[uint32]map[uint32]bool, suppressMain bool) {
	if len(tops) == 0 || len(refs) == 0 {
		return
	}
	hasAnon := false
	for i := range tops {
		if !tops[i].named {
			hasAnon = true
			break
		}
	}
	if !hasAnon {
		return
	}
	seed := map[uint32]bool{}
	for _, t := range tops {
		if t.named && t.method != nil && t.method.ID != 0 {
			seed[t.method.ID] = true
		}
	}
	for i := range groups {
		for _, m := range groups[i].methods {
			if m != nil && m.ID != 0 {
				seed[m.ID] = true
			}
		}
	}
	if !suppressMain {
		for _, m := range c.Methods {
			if m != nil && m.ID != 0 && m.Name == "func_main_0" {
				seed[m.ID] = true
			}
		}
	}
	reachable := map[uint32]bool{}
	queue := make([]uint32, 0, len(seed))
	for id := range seed {
		reachable[id] = true
		queue = append(queue, id)
	}
	for len(queue) > 0 {
		id := queue[0]
		queue = queue[1:]
		for next := range refs[id] {
			if reachable[next] {
				continue
			}
			reachable[next] = true
			queue = append(queue, next)
		}
	}
	for i := range tops {
		if !tops[i].named && tops[i].method != nil && tops[i].method.ID != 0 && reachable[tops[i].method.ID] {
			tops[i].reachable = true
		}
	}
}

// moduleMethodRefs decodes the method operands of a record's methods into a
// source-method-id -> target-method-id graph. Only entities belonging to the
// same record matter for top-level lambda reachability.
func moduleMethodRefs(f *abc.File, c *abc.Class) map[uint32]map[uint32]bool {
	if f == nil || c == nil {
		return nil
	}
	known := map[uint32]bool{}
	for _, m := range c.Methods {
		if m != nil && m.ID != 0 {
			known[m.ID] = true
		}
	}
	if len(known) == 0 {
		return nil
	}
	var refs map[uint32]map[uint32]bool
	for _, m := range c.Methods {
		if m == nil || m.ID == 0 || m.Code == nil || len(m.Code.Bytes) == 0 {
			continue
		}
		for _, in := range isa.Decode(m.Code.Bytes) {
			for _, v := range in.Values {
				if v.Kind != isa.ID || v.IDKind != "method" {
					continue
				}
				off, ok := f.ResolveOffsetByIndex(m.ID, uint32(v.U))
				if !ok || !known[off] {
					continue
				}
				if refs == nil {
					refs = map[uint32]map[uint32]bool{}
				}
				if refs[m.ID] == nil {
					refs[m.ID] = map[uint32]bool{}
				}
				refs[m.ID][off] = true
			}
		}
	}
	return refs
}

func moduleLayoutForFile(f *abc.File, c *abc.Class, suppressMain bool) moduleLayout {
	layout := buildModuleLayout(c, moduleMethodRefs(f, c))
	if suppressMain {
		for i := range layout.tops {
			if !layout.tops[i].named {
				layout.tops[i].reachable = false
			}
		}
		markReachableTopLambdas(c, layout.tops, layout.groups, moduleMethodRefs(f, c), true)
	}
	return layout
}

// moduleClassMethodNames maps every rendered method of one record to the name
// its declaration emits. Valid layouts use one duplicate-numbering namespace
// per top-level module scope and per class group; fail-safe records preserve
// the historical single-class namespace.
func moduleClassMethodNames(c *abc.Class, layout moduleLayout) methodNames {
	names := methodNames{
		byPtr: make(map[*abc.Method]string, len(c.Methods)),
		byID:  make(map[uint32]string, len(c.Methods)),
	}
	add := func(m *abc.Method, used map[string]int) {
		if m == nil || methodNameSkipped(m) {
			return
		}
		n := methodDisplayName(m, used)
		if n == "" {
			return
		}
		names.byPtr[m] = n
		if m.ID != 0 {
			names.byID[m.ID] = n
		}
	}
	if layout.failSafe || layout.record == nil {
		used := map[string]int{}
		for _, m := range c.Methods {
			add(m, used)
		}
		return names
	}
	usedTop := map[string]int{}
	for _, t := range layout.tops {
		add(t.method, usedTop)
	}
	for i := range layout.groups {
		used := map[string]int{}
		for _, m := range layout.groups[i].methods {
			add(m, used)
		}
	}
	return names
}

// moduleConstructorRefName resolves the class name a constructor reference
// must use. A named class group uses the name from its constructor suffix; a
// fail-safe record keeps the historical record class name.
func moduleConstructorRefName(c *abc.Class, m *abc.Method) string {
	if c != nil {
		layout := buildModuleLayout(c, nil)
		if !layout.failSafe && m != nil {
			if name := moduleConstructorClassName(m.Name); name != "" {
				for i := range layout.groups {
					if layout.groups[i].name == name {
						return name
					}
				}
			}
		}
		if c.Name != "" {
			return c.Name
		}
	}
	if m != nil {
		if name := moduleConstructorClassName(m.Name); name != "" {
			return name
		}
	}
	return ""
}

func moduleLocalExportNames(exports []abc.ModuleExport) map[string]bool {
	out := map[string]bool{}
	for _, ex := range exports {
		if ex.Kind == "local" && ex.LocalName != "" && (ex.ExportName == "" || ex.ExportName == ex.LocalName) {
			out[ex.LocalName] = true
		}
	}
	return out
}

// stripInlineModuleExports removes same-name local export statements for
// functions/classes rendered with an inline "export" keyword.
func stripInlineModuleExports(exports []abc.ModuleExport, inline map[string]bool) []abc.ModuleExport {
	if len(inline) == 0 {
		return exports
	}
	out := make([]abc.ModuleExport, 0, len(exports))
	for _, ex := range exports {
		if ex.Kind == "local" && inline[ex.LocalName] && (ex.ExportName == "" || ex.ExportName == ex.LocalName) {
			continue
		}
		out = append(out, ex)
	}
	return out
}

// renderModuleRecord renders one ABC record using its module layout.
func renderModuleRecord(b *strings.Builder, f *abc.File, c *abc.Class, seen map[string]int, cache *methodCache, stats *groupBuild, exportedLocals map[string]bool, inlineExports map[string]bool) {
	layout := moduleLayoutForFile(f, c, arkuiSuppressModuleMain(f, c, cache))
	renderModuleLayout(b, f, c, layout, seen, cache, stats, exportedLocals, inlineExports)
}

func renderModuleLayout(b *strings.Builder, f *abc.File, c *abc.Class, layout moduleLayout, seen map[string]int, cache *methodCache, stats *groupBuild, exportedLocals map[string]bool, inlineExports map[string]bool) {
	if layout.failSafe || layout.record == nil {
		if stats != nil {
			stats.classes++
		}
		renderClass(b, f, c, seen, cache, stats)
		return
	}
	names := moduleClassMethodNames(c, layout)
	for _, t := range layout.tops {
		if !t.named && !t.reachable {
			continue
		}
		if skipScaffoldMethod(f, c, t.method, cache) || skipInlinedMethod(t.method, cache) {
			continue
		}
		name, ok := names.byPtr[t.method]
		if !ok {
			continue
		}
		exported := exportedLocals != nil && exportedLocals[name]
		renderModuleFunction(b, f, t.method, name, exported, cache, stats)
		if exported && inlineExports != nil {
			inlineExports[name] = true
		}
	}
	for i := range layout.groups {
		g := &layout.groups[i]
		view := *c
		view.Name = g.name
		view.Methods = g.methods
		if len(layout.groups) > 1 && !g.primary {
			view.Fields = nil
		}
		view.Methods = moduleGroupMethods(f, &view, cache)
		if stats != nil {
			stats.classes++
		}
		renderClass(b, f, &view, seen, cache, stats)
	}
}

// moduleGroupMethods returns the methods to render for one class group. A
// compiler-emitted default constructor is dropped only when it has no fields
// and no meaningful body; explicit constructors and constructors with fields
// are preserved.
func moduleGroupMethods(f *abc.File, view *abc.Class, cache *methodCache) []*abc.Method {
	if view == nil || cache == nil {
		return nil
	}
	if len(inferFields(f, view, cache)) > 0 {
		return view.Methods
	}
	out := make([]*abc.Method, 0, len(view.Methods))
	for _, m := range view.Methods {
		if m != nil && moduleSyntheticDefaultConstructor(f, m, cache) {
			continue
		}
		out = append(out, m)
	}
	return out
}

// moduleSyntheticDefaultConstructor reports whether m is clearly a
// compiler-generated class-group constructor with an empty/default body.
func moduleSyntheticDefaultConstructor(f *abc.File, m *abc.Method, cache *methodCache) bool {
	if m == nil || !strings.Contains(m.Name, "~@") || moduleConstructorClassName(m.Name) == "" {
		return false
	}
	e := cache.get(f, m)
	if e == nil || e.err != nil || e.res == nil {
		return false
	}
	if len(e.res.Decls) > 0 {
		return false
	}
	for _, s := range e.res.Stmts {
		switch x := s.(type) {
		case *Comment:
			continue
		case *Return:
			if moduleTrivialDefaultReturn(x.Value) {
				continue
			}
			return false
		default:
			return false
		}
	}
	return true
}

func moduleTrivialDefaultReturn(e Expr) bool {
	if e == nil {
		return true
	}
	switch x := e.(type) {
	case *Var:
		return x.Name == "this" || x.Name == "undefined"
	case *Const:
		return x.Text == "undefined"
	case *Raw:
		t := strings.TrimSpace(x.Text)
		return t == "this" || t == "undefined"
	}
	return false
}

// renderModuleFunction renders one top-level module function. Its body uses the
// same statement renderer as class methods and the module initializer.
func renderModuleFunction(b *strings.Builder, f *abc.File, m *abc.Method, name string, exported bool, cache *methodCache, stats *groupBuild) {
	if stats != nil {
		stats.methods++
		if e := cache.get(f, m); e.res != nil && e.res.IR {
			stats.irMethods++
		}
	}
	async := ""
	if methodHasAwait(f, m, cache) {
		async = "async "
	}
	mt := methodTypesForEntry(f, m, cache.get(f, m))
	ret := methodReturnAnnotation(f, m, cache, mt)
	prefix := ""
	if exported {
		prefix = "export "
	}
	rewrite := cachedBodyRewrite(m, cache.get(f, m))
	fmt.Fprintf(b, "%s%sfunction %s(%s): %s {\n", prefix, async, name, rewrite.paramList(), ret)
	renderMethodBodyWithRewrite(b, f, m, cache, nil, rewrite)
	b.WriteString("}\n\n")
}
