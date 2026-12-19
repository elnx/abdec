package decomp

import (
	"fmt"
	"slices"
	"strings"
	"sync"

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
// Newer compiler versions wrap declarations in nested scope segments:
//
//	#&@0&@3f~@43=#Name     class group nested in scope segments
//	#&@0&@264&@265~Icon=#Icon  named class group
//	#&@0&@12c%#Enum        enum nested in a scope
//	#&@0&#Name, #&#Name    named function/namespace in a scope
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
	moduleMethodEnum
)

type moduleMethodInfo struct {
	kind     moduleMethodKind
	groupKey string
	ctorName string
}

type moduleEnumEntry struct {
	method *abc.Method
	name   string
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
	enums    []moduleEnumEntry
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

// validModuleGroupPrefix reports whether the text before a class-group or
// other declaration marker is a compiler-generated scope prefix: the module
// root ("#"), the older "#*"/"#&" forms, a direct "@<hex>" scope, or a chain
// of nested "&@<hex>" / "*@<hex>" scope segments with optional compiler
// "^<hex>" counters. Non-hex or empty segments are rejected so malformed
// names fail back to the ordinary class renderer.
func validModuleGroupPrefix(prefix string) bool {
	if prefix == "#" || prefix == "#*" || prefix == "#&" {
		return true
	}
	if len(prefix) < 4 || prefix[0] != '#' {
		return false
	}
	i := 1
	if prefix[i] != '*' && prefix[i] != '&' {
		return false
	}
	i++
	if i >= len(prefix) || prefix[i] != '@' {
		return false
	}
	i++
	if !consumeModuleHex(prefix, &i) {
		return false
	}
	for i < len(prefix) {
		c := prefix[i]
		if (c == '&' || c == '*') && i+1 < len(prefix) && prefix[i+1] == '@' {
			i += 2
			if !consumeModuleHex(prefix, &i) {
				return false
			}
			continue
		}
		switch c {
		case '*':
			i++
		case '^':
			i++
			if !consumeModuleHex(prefix, &i) {
				return false
			}
		default:
			return false
		}
	}
	return true
}

func isModuleHex(c byte) bool {
	return c >= '0' && c <= '9' || c >= 'a' && c <= 'f' || c >= 'A' && c <= 'F'
}

func consumeModuleHex(s string, i *int) bool {
	start := *i
	for *i < len(s) && isModuleHex(s[*i]) {
		*i++
	}
	return *i > start
}

// moduleGroupMarker parses a class-group marker out of a method name. Numeric
// groups use "~@<hex>"; named groups use "~<Ident>". key is a stable group
// identity including its full enclosing scope prefix and marker form, so
// nested groups with the same index or name in different scopes never merge;
// tail is the text after the group key.
func moduleGroupMarker(n string) (key, tail string, ok bool) {
	i := strings.IndexByte(n, '~')
	if i <= 0 {
		return "", "", false
	}
	prefix := n[:i]
	if !validModuleGroupPrefix(prefix) {
		return "", "", false
	}
	rest := n[i+1:]
	if strings.HasPrefix(rest, "@") {
		rest = rest[1:]
		j := 0
		for j < len(rest) && isModuleHex(rest[j]) {
			j++
		}
		if j == 0 || (j < len(rest) && !strings.ContainsRune("=><#*", rune(rest[j]))) {
			return "", "", false
		}
		key = prefix + "~@" + rest[:j]
		tail = rest[j:]
		// A class declared inside a method is encoded as nested group
		// segments after the outer group, for example
		// "#~@6>@b~@c=#Inner" and "#~@6>@b~@c>#method". Keep those as
		// their own group so nested class methods do not merge into the
		// enclosing class and lose its captured bindings.
		for len(tail) >= 2 && (tail[0] == '>' || tail[0] == '<') && tail[1] == '@' {
			k := 2
			for k < len(tail) && isModuleHex(tail[k]) {
				k++
			}
			if k == 2 || k >= len(tail) || tail[k] != '~' {
				break
			}
			k++
			if k < len(tail) && tail[k] == '@' {
				k++
				start := k
				for k < len(tail) && isModuleHex(tail[k]) {
					k++
				}
				if k == start {
					break
				}
			} else {
				start := k
				for k < len(tail) && isModuleIdentByte(tail[k]) {
					k++
				}
				if k == start {
					break
				}
			}
			if k < len(tail) && !strings.ContainsRune("=><#*", rune(tail[k])) {
				break
			}
			key += tail[:k]
			tail = tail[k:]
		}
		return key, tail, true
	}
	j := 0
	for j < len(rest) && isModuleIdentByte(rest[j]) {
		j++
	}
	if j == 0 || !validIdent(rest[:j]) {
		return "", "", false
	}
	if j < len(rest) && !strings.ContainsRune("=><#*", rune(rest[j])) {
		return "", "", false
	}
	return prefix + "~" + rest[:j], rest[j:], true
}

func isModuleIdentByte(c byte) bool {
	return c == '_' || c == '$' || c >= 'a' && c <= 'z' || c >= 'A' && c <= 'Z' || c >= '0' && c <= '9'
}

func moduleEnumName(n string) (string, bool) {
	i := strings.Index(n, "%#")
	if i <= 0 || !validModuleGroupPrefix(n[:i]) {
		return "", false
	}
	raw := n[i+2:]
	if raw == "" || !validIdent(raw) || isReservedWord(raw) {
		return "", false
	}
	return raw, true
}

func validModuleFunctionName(tail string) bool {
	if tail == "" || !hasIdentRune(tail) {
		return false
	}
	return validIdent(strings.ReplaceAll(tail, "^", ""))
}

// moduleNamedFunction classifies named function forms including scope-prefixed
// ones: "#*#name", "#&#name", and nested "#&@<hex>&#name" or "#&@<hex>*#name".
// Anonymous "#*@..." lambdas are handled by the caller before this check.
func moduleNamedFunction(n string) moduleMethodInfo {
	i := strings.LastIndexByte(n, '#')
	if i <= 0 {
		return moduleMethodInfo{kind: moduleMethodOrdinary}
	}
	marker := n[i-1]
	if marker != '&' && marker != '*' {
		return moduleMethodInfo{kind: moduleMethodOrdinary}
	}
	if !validModuleGroupPrefix(n[:i-1]) {
		return moduleMethodInfo{kind: moduleMethodOrdinary}
	}
	tail := n[i+1:]
	if validModuleFunctionName(tail) {
		return moduleMethodInfo{kind: moduleMethodTopNamed}
	}
	if marker == '*' && !hasIdentRune(strings.TrimLeft(tail, "^")) {
		return moduleMethodInfo{kind: moduleMethodTopAnon}
	}
	return moduleMethodInfo{kind: moduleMethodOrdinary}
}

func parseModuleMethod(m *abc.Method) moduleMethodInfo {
	if m == nil {
		return moduleMethodInfo{kind: moduleMethodOrdinary}
	}
	n := m.Name
	if methodNameSkipped(m) {
		return moduleMethodInfo{kind: moduleMethodSkipped}
	}
	if key, tail, ok := moduleGroupMarker(n); ok {
		if strings.HasPrefix(tail, "=#") {
			return moduleMethodInfo{kind: moduleMethodGroupCtor, groupKey: key, ctorName: moduleConstructorClassName(n)}
		}
		if strings.HasPrefix(tail, "=@") {
			// An anonymous "=@..." entry alongside a named constructor is a
			// group lambda/field initializer, not the class constructor. A
			// group with only anonymous entries still fails validation below.
			return moduleMethodInfo{kind: moduleMethodGroupMethod, groupKey: key}
		}
		if strings.HasPrefix(tail, "=") {
			return moduleMethodInfo{kind: moduleMethodGroupCtor, groupKey: key}
		}
		return moduleMethodInfo{kind: moduleMethodGroupMethod, groupKey: key}
	}
	if name, ok := moduleEnumName(n); ok {
		return moduleMethodInfo{kind: moduleMethodEnum, ctorName: name}
	}
	if strings.HasPrefix(n, "#*@") {
		return moduleMethodInfo{kind: moduleMethodTopAnon}
	}
	return moduleNamedFunction(n)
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
	var enums []moduleEnumEntry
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
		case moduleMethodEnum:
			enums = append(enums, moduleEnumEntry{method: m, name: info.ctorName})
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
	if len(groups) == 0 && len(tops) == 0 && len(enums) == 0 && recordHasUserFields(c) {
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
	layout.enums = enums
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
		for _, in := range decodedInsts(m) {
			for _, v := range in.Values {
				if v.Kind != isa.ID || v.IDKind != isa.IDKindMethod {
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
	refs := moduleMethodRefs(f, c)
	layout := buildModuleLayout(c, refs)
	if suppressMain {
		for i := range layout.tops {
			if !layout.tops[i].named {
				layout.tops[i].reachable = false
			}
		}
		markReachableTopLambdas(c, layout.tops, layout.groups, refs, true)
	}
	return layout
}

type layoutCacheKey struct {
	class        *abc.Class
	suppressMain bool
}

// moduleLayoutCached is moduleLayoutForFile with per-group memoization for
// canonical class records. The layout scans and decodes every method of the
// class, and group preparation, field planning and rendering all request it.
func moduleLayoutCached(f *abc.File, cache *methodCache, c *abc.Class, suppressMain bool) moduleLayout {
	if cache == nil || c == nil || f == nil || f.ClassByID[c.ID] != c {
		return moduleLayoutForFile(f, c, suppressMain)
	}
	key := layoutCacheKey{class: c, suppressMain: suppressMain}
	if layout, ok := cache.layouts[key]; ok {
		return layout
	}
	refs, ok := cache.layoutRefs[c]
	if !ok {
		refs = moduleMethodRefs(f, c)
		if cache.layoutRefs == nil {
			cache.layoutRefs = map[*abc.Class]map[uint32]map[uint32]bool{}
		}
		cache.layoutRefs[c] = refs
	}
	layout := buildModuleLayout(c, refs)
	if suppressMain {
		for i := range layout.tops {
			if !layout.tops[i].named {
				layout.tops[i].reachable = false
			}
		}
		markReachableTopLambdas(c, layout.tops, layout.groups, refs, true)
	}
	if cache.layouts == nil {
		cache.layouts = map[layoutCacheKey]moduleLayout{}
	}
	cache.layouts[key] = layout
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
	for _, e := range layout.enums {
		add(e.method, usedTop)
	}
	for i := range layout.groups {
		used := map[string]int{}
		for _, m := range layout.groups[i].methods {
			add(m, used)
		}
	}
	return names
}

// classLayoutCache holds the reference-free module layout of canonical class
// records. It is used by method-name resolution and constructor references,
// which would otherwise rebuild the layout (O(methods)) for every reference.
var classLayoutCache sync.Map // map[*abc.Class]moduleLayout

func classLayoutBase(f *abc.File, c *abc.Class) moduleLayout {
	if c == nil {
		return moduleLayout{failSafe: true}
	}
	if f == nil || f.ClassByID[c.ID] != c {
		return buildModuleLayout(c, nil)
	}
	if v, ok := classLayoutCache.Load(c); ok {
		return v.(moduleLayout)
	}
	layout := buildModuleLayout(c, nil)
	v, _ := classLayoutCache.LoadOrStore(c, layout)
	return v.(moduleLayout)
}

// moduleConstructorRefName resolves the class name a constructor reference
// must use. A named class group uses the name from its constructor suffix; a
// fail-safe record keeps the historical record class name.
func moduleConstructorRefName(f *abc.File, c *abc.Class, m *abc.Method) string {
	if c != nil {
		layout := classLayoutBase(f, c)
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

// moduleEnumMember is one source-level enum member recovered from a compiler
// "#%#Name" initializer method. value is the rendered constant expression.
type moduleEnumMember struct {
	name  string
	value string
}

type moduleEnumDecl struct {
	name    string
	members []moduleEnumMember
}

type moduleEnumSymKind uint8

const (
	moduleEnumSymNone moduleEnumSymKind = iota
	moduleEnumSymConst
	moduleEnumSymArg
)

type moduleEnumValKind uint8

const (
	moduleEnumValOther moduleEnumValKind = iota
	moduleEnumValNumber
	moduleEnumValString
	moduleEnumValBool
)

type moduleEnumSym struct {
	kind    moduleEnumSymKind
	valKind moduleEnumValKind
	expr    Expr
	str     string
	arg     int
}

func moduleEnumConst(vk moduleEnumValKind, e Expr, str string) moduleEnumSym {
	return moduleEnumSym{kind: moduleEnumSymConst, valKind: vk, expr: e, str: str}
}

type moduleEnumResult struct {
	decl moduleEnumDecl
	ok   bool
}

// extractModuleEnumCached memoizes enum recovery for m within one source
// group. Enum bytecode is immutable, so the cached result stays valid across
// class-group views and AST rewrites.
func extractModuleEnumCached(f *abc.File, cache *methodCache, m *abc.Method) (moduleEnumDecl, bool) {
	if cache == nil || m == nil {
		return extractModuleEnum(f, m)
	}
	cache.enumMu.Lock()
	if r, ok := cache.enumDecls[m]; ok {
		cache.enumMu.Unlock()
		return r.decl, r.ok
	}
	cache.enumMu.Unlock()
	decl, ok := extractModuleEnum(f, m)
	cache.enumMu.Lock()
	if cache.enumDecls == nil {
		cache.enumDecls = map[*abc.Method]moduleEnumResult{}
	}
	if r, exists := cache.enumDecls[m]; exists {
		cache.enumMu.Unlock()
		return r.decl, r.ok
	}
	cache.enumDecls[m] = moduleEnumResult{decl: decl, ok: ok}
	cache.enumMu.Unlock()
	return decl, ok
}

// extractModuleEnum recovers a top-level enum declaration from a "#%#Name"
// module method. The compiler lowers "enum Name { A = 1, ... }" to a static
// initializer taking the enum object as its argument and assigning constant
// properties (plus numeric reverse mappings). Only that exact side-effect-free
// shape is accepted; ambiguous methods fail closed and are rendered as ordinary
// functions instead.
func extractModuleEnum(f *abc.File, m *abc.Method) (moduleEnumDecl, bool) {
	var out moduleEnumDecl
	if f == nil || m == nil || m.Code == nil || len(m.Code.Bytes) == 0 {
		return out, false
	}
	info := parseModuleMethod(m)
	if info.kind != moduleMethodEnum || info.ctorName == "" {
		return out, false
	}
	insts := decodedInsts(m)
	if len(insts) == 0 {
		return out, false
	}
	for i := range insts {
		if insts[i].Insn == nil || insts[i].Unknown {
			return out, false
		}
	}
	regs := map[uint32]moduleEnumSym{}
	nv, na := uint32(0), uint32(0)
	if m.Code != nil {
		nv, na = m.Code.NumVRegs, m.Code.NumArgs
	}
	for i := uint32(0); i < na; i++ {
		regs[nv+i] = moduleEnumSym{kind: moduleEnumSymArg, arg: int(i)}
	}
	var acc moduleEnumSym
	members := []moduleEnumMember{}
	seen := map[string]bool{}
	objArg := -1
	finished := false

	recordStore := func(key, value moduleEnumSym) bool {
		if key.kind != moduleEnumSymConst {
			return false
		}
		if key.valKind != moduleEnumValString {
			// Numeric enums receive a reverse mapping obj[value] = "NAME".
			// It carries no new declaration and must name an existing member.
			if value.kind == moduleEnumSymConst && value.valKind == moduleEnumValString && seen[value.str] {
				return true
			}
			return false
		}
		name := key.str
		if !validIdent(name) || isReservedWord(name) || seen[name] {
			return false
		}
		if value.kind != moduleEnumSymConst {
			return false
		}
		switch value.valKind {
		case moduleEnumValNumber, moduleEnumValString, moduleEnumValBool:
		default:
			return false
		}
		seen[name] = true
		members = append(members, moduleEnumMember{name: name, value: exprString(value.expr)})
		return true
	}

	for i := range insts {
		in := &insts[i]
		mn := baseMnemonic(in.Insn.Mnemonic)
		if finished {
			if mn == "nop" {
				continue
			}
			return moduleEnumDecl{}, false
		}
		if in.Insn.Jump || in.Insn.Return || isReturn(mn) {
			if mn == "return" || mn == "returnundefined" {
				finished = true
				continue
			}
			return moduleEnumDecl{}, false
		}
		regList := regsOf(in)
		imms := immsOf(in)
		switch mn {
		case "nop":
		case "lda":
			if len(regList) < 1 {
				return moduleEnumDecl{}, false
			}
			acc = regs[regList[0]]
		case "sta":
			if len(regList) < 1 {
				return moduleEnumDecl{}, false
			}
			if acc.kind == moduleEnumSymNone {
				delete(regs, regList[0])
			} else {
				regs[regList[0]] = acc
			}
		case "mov":
			if len(regList) < 2 {
				return moduleEnumDecl{}, false
			}
			sym, ok := regs[regList[1]]
			if !ok {
				delete(regs, regList[0])
			} else {
				regs[regList[0]] = sym
			}
		case "ldai":
			if len(imms) < 1 {
				return moduleEnumDecl{}, false
			}
			acc = moduleEnumConst(moduleEnumValNumber, intExpr(imms[0].I), "")
		case "fldai":
			if len(imms) < 1 {
				return moduleEnumDecl{}, false
			}
			acc = moduleEnumConst(moduleEnumValNumber, floatExpr(imms[0].F), "")
		case "lda.str":
			str, ok := moduleStringOperand(f, m, in)
			if !ok {
				return moduleEnumDecl{}, false
			}
			acc = moduleEnumConst(moduleEnumValString, stringExpr(str), str)
		case "ldtrue":
			acc = moduleEnumConst(moduleEnumValBool, boolExpr(true), "")
		case "ldfalse":
			acc = moduleEnumConst(moduleEnumValBool, boolExpr(false), "")
		case "ldnull", "lda.null":
			acc = moduleEnumConst(moduleEnumValOther, nullExpr(), "")
		case "ldundefined", "lda.undefined":
			acc = moduleEnumConst(moduleEnumValOther, undefinedExpr(), "")
		case "ldnan":
			acc = moduleEnumConst(moduleEnumValNumber, &Raw{Text: "NaN"}, "")
		case "ldinfinity":
			acc = moduleEnumConst(moduleEnumValNumber, &Raw{Text: "Infinity"}, "")
		case "neg":
			if acc.kind != moduleEnumSymConst || acc.valKind != moduleEnumValNumber {
				return moduleEnumDecl{}, false
			}
			acc = moduleEnumConst(moduleEnumValNumber, &Un{Op: "-", X: acc.expr}, "")
		case "stobjbyvalue", "definepropertybyvalue":
			if len(regList) < 2 {
				return moduleEnumDecl{}, false
			}
			obj := regs[regList[0]]
			if obj.kind != moduleEnumSymArg {
				return moduleEnumDecl{}, false
			}
			if objArg < 0 {
				objArg = obj.arg
			} else if objArg != obj.arg {
				return moduleEnumDecl{}, false
			}
			if !recordStore(regs[regList[1]], acc) {
				return moduleEnumDecl{}, false
			}
		case "stobjbyname", "definepropertybyname", "definefieldbyname":
			if len(regList) < 1 {
				return moduleEnumDecl{}, false
			}
			obj := regs[regList[0]]
			if obj.kind != moduleEnumSymArg {
				return moduleEnumDecl{}, false
			}
			if objArg < 0 {
				objArg = obj.arg
			} else if objArg != obj.arg {
				return moduleEnumDecl{}, false
			}
			keyStr, ok := moduleStringOperand(f, m, in)
			if !ok {
				return moduleEnumDecl{}, false
			}
			key := moduleEnumConst(moduleEnumValString, stringExpr(keyStr), keyStr)
			if !recordStore(key, acc) {
				return moduleEnumDecl{}, false
			}
		case "returnundefined", "return":
			finished = true
		default:
			return moduleEnumDecl{}, false
		}
	}
	if !finished || objArg < 0 || len(members) == 0 {
		return moduleEnumDecl{}, false
	}
	out.name = info.ctorName
	out.members = members
	return out, true
}

func renderModuleEnum(b *strings.Builder, name string, exported bool, decl moduleEnumDecl) {
	if exported {
		b.WriteString("export ")
	}
	fmt.Fprintf(b, "enum %s {\n", name)
	for _, mem := range decl.members {
		fmt.Fprintf(b, "  %s = %s,\n", mem.name, mem.value)
	}
	b.WriteString("}\n\n")
}

// moduleRecordClass returns the module record that owns a class-group view.
func moduleRecordClass(f *abc.File, c *abc.Class) *abc.Class {
	if c == nil {
		return nil
	}
	if f != nil && c.ID != 0 {
		if rec := f.ClassAt(c.ID); rec != nil {
			return rec
		}
	}
	return c
}

// moduleEnumMembersForClass recovers the member sets of all top-level enums
// declared by the module record that owns c. Unrecognized "#%#" methods are
// skipped so callers never treat an ambiguous initializer as an enum. Results
// are memoized per canonical record because every class-group view of a module
// record shares the same enums.
func moduleEnumMembersForClass(f *abc.File, cache *methodCache, c *abc.Class) map[string]map[string]bool {
	rec := moduleRecordClass(f, c)
	if rec == nil {
		return nil
	}
	if cache != nil {
		cache.enumMu.Lock()
		if out, ok := cache.enumMembers[rec]; ok {
			cache.enumMu.Unlock()
			return out
		}
		cache.enumMu.Unlock()
	}
	var out map[string]map[string]bool
	for _, m := range rec.Methods {
		if m == nil || parseModuleMethod(m).kind != moduleMethodEnum {
			continue
		}
		decl, ok := extractModuleEnumCached(f, cache, m)
		if !ok {
			continue
		}
		members := make(map[string]bool, len(decl.members))
		for _, mem := range decl.members {
			members[mem.name] = true
		}
		if out == nil {
			out = map[string]map[string]bool{}
		}
		out[decl.name] = members
	}
	if cache != nil {
		cache.enumMu.Lock()
		if cache.enumMembers == nil {
			cache.enumMembers = map[*abc.Class]map[string]map[string]bool{}
		}
		if existing, ok := cache.enumMembers[rec]; ok {
			cache.enumMu.Unlock()
			return existing
		}
		cache.enumMembers[rec] = out
		cache.enumMu.Unlock()
	}
	return out
}

func moduleEnumMembersForMethod(f *abc.File, cache *methodCache, m *abc.Method) map[string]map[string]bool {
	if f == nil || m == nil {
		return nil
	}
	if rec := f.ClassAt(m.ClassID); rec != nil {
		return moduleEnumMembersForClass(f, cache, rec)
	}
	for _, c := range f.Classes {
		if c == nil {
			continue
		}
		if slices.Contains(c.Methods, m) {
			return moduleEnumMembersForClass(f, cache, c)
		}
	}
	return nil
}

// moduleEnumMemberType reports whether e references a member of a recovered
// top-level enum and returns the enum name as the expression's source type.
func moduleEnumMemberType(enums map[string]map[string]bool, e Expr) (string, bool) {
	prop, ok := e.(*Prop)
	if !ok || prop == nil {
		return "", false
	}
	obj, ok := prop.Obj.(*Var)
	if !ok || obj.Name == "" {
		return "", false
	}
	members, ok := enums[obj.Name]
	if !ok || !members[prop.Name] {
		return "", false
	}
	return obj.Name, true
}

// renderModuleRecord renders one ABC record using its module layout.
func renderModuleRecord(b *strings.Builder, f *abc.File, c *abc.Class, seen map[string]int, cache *methodCache, stats *groupBuild, exportedLocals map[string]bool, inlineExports map[string]bool) {
	suppressMain := arkuiSuppressModuleMain(f, c, cache) || suppressModuleMainExtra(f, c, cache)
	layout := moduleLayoutCached(f, cache, c, suppressMain)
	renderModuleLayout(b, f, c, layout, seen, cache, stats, exportedLocals, inlineExports)
}

func renderModuleLayout(b *strings.Builder, f *abc.File, c *abc.Class, layout moduleLayout, seen map[string]int, cache *methodCache, stats *groupBuild, exportedLocals map[string]bool, inlineExports map[string]bool) {
	prepareNestedClassCaptures(f, []*abc.Class{c}, cache)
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
	for _, e := range layout.enums {
		name, ok := names.byPtr[e.method]
		if !ok {
			continue
		}
		exported := exportedLocals != nil && exportedLocals[name]
		decl, isEnum := extractModuleEnumCached(f, cache, e.method)
		if !isEnum {
			if skipScaffoldMethod(f, c, e.method, cache) || skipInlinedMethod(e.method, cache) {
				continue
			}
			renderModuleFunction(b, f, e.method, name, exported, cache, stats)
			if exported && inlineExports != nil {
				inlineExports[name] = true
			}
			continue
		}
		renderModuleEnum(b, name, exported, decl)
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
		// static_initializer methods are never emitted as methods, but field
		// recovery needs them alongside the group's constructors and methods.
		for _, m := range c.Methods {
			if m != nil && isStaticInitializerMethod(m) && methodGroupKey(m.Name) == g.key {
				view.Methods = append(view.Methods, m)
			}
		}
		if stats != nil {
			stats.classes++
		}
		renderClass(b, f, &view, seen, cache, stats)
		if g.name != "" && exportedLocals != nil && exportedLocals[g.name] && inlineExports != nil {
			inlineExports[g.name] = true
		}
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
	// Scaffolding suppression runs in renderClass after field recovery, so the
	// full method list (including constructors and static_initializer methods)
	// stays available to the field planner.
	return view.Methods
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
