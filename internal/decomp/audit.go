package decomp

import (
	"fmt"
	"sort"
	"strings"

	"github.com/elnx/abdec/internal/abc"
)

// Audit warning kinds. They are intentionally narrow and actionable: each
// warning points at a construct in the generated source that an auditor should
// review because the decompiler could not prove the original binding or
// control flow.
const (
	AuditUnboundCapture          = "unbound_capture"
	AuditUninitializedCapture    = "uninitialized_capture"
	AuditUnresolvedLabel         = "unresolved_label"
	AuditUnstructuredControlFlow = "unstructured_control_flow"
	AuditFreeIdentifier          = "free_identifier"
	AuditSuspiciousCondition     = "suspicious_condition"
	AuditEmptyIfBranch           = "empty_if_branch"
	AuditIdenticalTernaryArms    = "identical_ternary_arms"
	AuditUndefinedPropertyAccess = "undefined_property_access"
	AuditUndeclaredBackingMember = "undeclared_backing_member"
	AuditUnsupportedOpcode       = "unsupported_opcode"
	AuditUnknownOpcode           = "unknown_opcode"
)

// auditWarningKinds lists every kind in the stable order used by Summary and
// by per-kind detail quotas.
var auditWarningKinds = [...]string{
	AuditUnboundCapture,
	AuditUninitializedCapture,
	AuditUnresolvedLabel,
	AuditUnstructuredControlFlow,
	AuditFreeIdentifier,
	AuditSuspiciousCondition,
	AuditEmptyIfBranch,
	AuditIdenticalTernaryArms,
	AuditUndefinedPropertyAccess,
	AuditUndeclaredBackingMember,
	AuditUnsupportedOpcode,
	AuditUnknownOpcode,
}

const (
	auditKindCount = len(auditWarningKinds)
	// maxAuditWarningsPerFileKind bounds retained details for one kind in one
	// generated source file so a noisy kind cannot crowd out the others.
	maxAuditWarningsPerFileKind = 8
	// maxAuditWarningsPerFile bounds the detailed warning list kept for one
	// generated source file. Counts are always complete.
	maxAuditWarningsPerFile = auditKindCount * maxAuditWarningsPerFileKind
	// maxAuditWarningsPerABCKind is the per-kind detail quota across one ABC or
	// HAP report, guaranteeing that every present kind keeps a sample.
	maxAuditWarningsPerABCKind = 32
	// maxAuditWarningsPerABC bounds the detailed warning list returned in
	// BuildStats/AuditWarnings for one ABC or HAP report. Counts stay complete.
	maxAuditWarningsPerABC = auditKindCount * maxAuditWarningsPerABCKind
)

// AuditWarning is one validation diagnostic for generated source. File is the
// generated project-relative path, Method is the rendered method name when one
// is available, and Detail describes the concrete hazard. Line is optional and
// left zero when the warning is attributed only to its method.
type AuditWarning struct {
	File   string `json:"file"`
	Method string `json:"method,omitempty"`
	Kind   string `json:"kind"`
	Detail string `json:"detail"`
	Line   int    `json:"line,omitempty"`
}

// AuditWarningCounts is the complete per-kind warning tally for one ABC or
// report entry. Detailed warnings may be capped; these counts are not.
type AuditWarningCounts struct {
	UnboundCapture          int `json:"unbound_capture,omitempty"`
	UninitializedCapture    int `json:"uninitialized_capture,omitempty"`
	UnresolvedLabel         int `json:"unresolved_label,omitempty"`
	UnstructuredControlFlow int `json:"unstructured_control_flow,omitempty"`
	FreeIdentifier          int `json:"free_identifier,omitempty"`
	SuspiciousCondition     int `json:"suspicious_condition,omitempty"`
	EmptyIfBranch           int `json:"empty_if_branch,omitempty"`
	IdenticalTernaryArms    int `json:"identical_ternary_arms,omitempty"`
	UndefinedPropertyAccess int `json:"undefined_property_access,omitempty"`
	UndeclaredBackingMember int `json:"undeclared_backing_member,omitempty"`
	UnsupportedOpcode       int `json:"unsupported_opcode,omitempty"`
	UnknownOpcode           int `json:"unknown_opcode,omitempty"`
}

func (c *AuditWarningCounts) add(kind string, n int) {
	switch kind {
	case AuditUnboundCapture:
		c.UnboundCapture += n
	case AuditUninitializedCapture:
		c.UninitializedCapture += n
	case AuditUnresolvedLabel:
		c.UnresolvedLabel += n
	case AuditUnstructuredControlFlow:
		c.UnstructuredControlFlow += n
	case AuditFreeIdentifier:
		c.FreeIdentifier += n
	case AuditSuspiciousCondition:
		c.SuspiciousCondition += n
	case AuditEmptyIfBranch:
		c.EmptyIfBranch += n
	case AuditIdenticalTernaryArms:
		c.IdenticalTernaryArms += n
	case AuditUndefinedPropertyAccess:
		c.UndefinedPropertyAccess += n
	case AuditUndeclaredBackingMember:
		c.UndeclaredBackingMember += n
	case AuditUnsupportedOpcode:
		c.UnsupportedOpcode += n
	case AuditUnknownOpcode:
		c.UnknownOpcode += n
	}
}

func (c *AuditWarningCounts) merge(other AuditWarningCounts) {
	c.UnboundCapture += other.UnboundCapture
	c.UninitializedCapture += other.UninitializedCapture
	c.UnresolvedLabel += other.UnresolvedLabel
	c.UnstructuredControlFlow += other.UnstructuredControlFlow
	c.FreeIdentifier += other.FreeIdentifier
	c.SuspiciousCondition += other.SuspiciousCondition
	c.EmptyIfBranch += other.EmptyIfBranch
	c.IdenticalTernaryArms += other.IdenticalTernaryArms
	c.UndefinedPropertyAccess += other.UndefinedPropertyAccess
	c.UndeclaredBackingMember += other.UndeclaredBackingMember
	c.UnsupportedOpcode += other.UnsupportedOpcode
	c.UnknownOpcode += other.UnknownOpcode
}

// Total returns the total number of audit warnings counted.
func (c AuditWarningCounts) Total() int {
	return c.UnboundCapture + c.UninitializedCapture + c.UnresolvedLabel +
		c.UnstructuredControlFlow + c.FreeIdentifier + c.SuspiciousCondition +
		c.EmptyIfBranch + c.IdenticalTernaryArms + c.UndefinedPropertyAccess +
		c.UndeclaredBackingMember + c.UnsupportedOpcode + c.UnknownOpcode
}

// Summary renders nonzero counts in a stable, human-readable order.
func (c AuditWarningCounts) Summary() string {
	type entry struct {
		name  string
		count int
	}
	entries := []entry{
		{AuditUnboundCapture, c.UnboundCapture},
		{AuditUninitializedCapture, c.UninitializedCapture},
		{AuditUnresolvedLabel, c.UnresolvedLabel},
		{AuditUnstructuredControlFlow, c.UnstructuredControlFlow},
		{AuditFreeIdentifier, c.FreeIdentifier},
		{AuditSuspiciousCondition, c.SuspiciousCondition},
		{AuditEmptyIfBranch, c.EmptyIfBranch},
		{AuditIdenticalTernaryArms, c.IdenticalTernaryArms},
		{AuditUndefinedPropertyAccess, c.UndefinedPropertyAccess},
		{AuditUndeclaredBackingMember, c.UndeclaredBackingMember},
		{AuditUnsupportedOpcode, c.UnsupportedOpcode},
		{AuditUnknownOpcode, c.UnknownOpcode},
	}
	parts := make([]string, 0, len(entries))
	for _, e := range entries {
		if e.count != 0 {
			parts = append(parts, fmt.Sprintf("%s=%d", e.name, e.count))
		}
	}
	return strings.Join(parts, ", ")
}

// auditScope holds file-level bindings that are visible to every method body:
// imports, module variables, exports, top-level functions and class names.
type auditScope struct {
	names map[string]bool

	// classContext is set when the file has at least one class record, so
	// backing-member checks only run where class context is available.
	classContext bool
	classFields  map[string]bool
	classMethods map[*abc.Method]bool

	// Audit indicator metadata derived from the file's module imports and
	// native imports. moduleSinks maps an imported local binding to one of
	// the conservative sink categories (file, network, clipboard, crypto,
	// webview). nativeDirect maps a direct native import local to its stable
	// module:export display name; nativeNamespace records namespace imports
	// whose member calls are native call sites.
	moduleSinks     map[string]string
	nativeDirect    map[string]string
	nativeNamespace map[string]string
	nativeImports   []NativeImport
}

func newAuditScope(f *abc.File, classes []*abc.Class, imports []abc.ModuleImport, native []NativeImport) *auditScope {
	s := &auditScope{
		names:           map[string]bool{},
		classFields:     map[string]bool{},
		classMethods:    map[*abc.Method]bool{},
		moduleSinks:     map[string]string{},
		nativeDirect:    map[string]string{},
		nativeNamespace: map[string]string{},
	}
	for _, imp := range imports {
		if imp.LocalName != "" {
			s.names[imp.LocalName] = true
			if category := auditImportSinkCategory(imp); category != "" {
				s.moduleSinks[imp.LocalName] = category
			}
		}
	}
	for _, imp := range native {
		if imp.Local != "" {
			s.names[imp.Local] = true
			s.nativeImports = append(s.nativeImports, imp)
			if imp.Namespace {
				s.nativeNamespace[imp.Local] = imp.Request
			} else {
				s.nativeDirect[imp.Local] = auditNativeDisplayName(imp)
			}
		}
	}
	for _, d := range collectModuleVars(f, classes) {
		if d != nil && d.name != "" {
			s.names[d.name] = true
		}
	}
	for _, c := range classes {
		if c == nil {
			continue
		}
		s.classContext = true
		for _, field := range c.Fields {
			if field != nil && field.Name != "" {
				s.classFields[field.Name] = true
			}
		}
		for _, method := range c.Methods {
			if method != nil {
				s.classMethods[method] = true
			}
		}
		if c.Name != "" && validIdent(c.Name) {
			s.names[c.Name] = true
		}
		layout := classLayoutBase(f, c)
		if !layout.failSafe {
			for _, g := range layout.groups {
				if g.name != "" {
					s.names[g.name] = true
				}
			}
			for _, e := range layout.enums {
				if e.name != "" {
					s.names[e.name] = true
				}
			}
		}
		names := moduleClassMethodNames(c, layout)
		for _, name := range names.byPtr {
			if name != "" {
				s.names[name] = true
			}
		}
	}
	return s
}

func auditPublicRequest(req string) string {
	if after, ok := strings.CutPrefix(req, "@ohos:"); ok {
		return "@ohos." + after
	}
	return req
}

// auditImportSinkCategory classifies a module import into one conservative
// audit sink category. Unknown/project-local imports return "" and are ignored.
func auditImportSinkCategory(imp abc.ModuleImport) string {
	req := auditPublicRequest(imp.Request)
	name := imp.ImportName
	if name == "" || name == "default" {
		name = imp.LocalName
	}
	switch {
	case req == "@ohos.pasteboard" || req == "@kit.BasicServicesKit" && name == "pasteboard":
		return auditSinkClipboard
	case req == "@ohos.security.cryptoFramework" || strings.HasPrefix(req, "@ohos.security.crypto") ||
		req == "@kit.CryptoArchitectureKit":
		return auditSinkCrypto
	case strings.HasPrefix(req, "@ohos.file.") ||
		req == "@kit.CoreFileKit" && (name == "fs" || name == "fileIo" || name == "fileUri" || name == "picker"):
		return auditSinkFile
	case strings.HasPrefix(req, "@ohos.web.") || req == "@kit.ArkWeb":
		return auditSinkWebView
	case strings.HasPrefix(req, "@ohos.net.") || req == "@ohos.request" || req == "@kit.NetworkKit":
		return auditSinkNetwork
	}
	return ""
}

func auditNativeDisplayName(imp NativeImport) string {
	export := imp.Import
	if export == "" || export == "default" {
		export = imp.Local
		if len(imp.Used) > 0 && imp.Used[0] != "" {
			export = imp.Used[0]
		}
	}
	if imp.Request != "" {
		return imp.Request + ":" + export
	}
	return export
}

func (s *auditScope) has(name string) bool {
	return s != nil && s.names[name]
}

func (s *auditScope) hasClassField(name string) bool {
	return s != nil && s.classFields[name]
}

func (s *auditScope) methodInClass(m *abc.Method) bool {
	return s != nil && s.classContext && m != nil && s.classMethods[m]
}

// auditWarningOrigin identifies which validator path emitted a warning. It is
// used only for per-file confidence summaries, never to hide warnings.
type auditWarningOrigin uint8

const (
	auditOriginAST auditWarningOrigin = iota
	auditOriginRaw
	auditOriginRendered
)

// auditSession collects validation warnings for one generated source file.
type auditSession struct {
	file          string
	scope         *auditScope
	methodNames   map[*abc.Method]string
	classFields   map[string]bool
	classBackings map[string]bool
	warnings      []AuditWarning
	kindRetained  map[string]int
	counts        AuditWarningCounts
	summary       auditSummaryState
}

func newAuditSession(file string, scope *auditScope) *auditSession {
	s := &auditSession{
		file:         file,
		scope:        scope,
		methodNames:  map[*abc.Method]string{},
		kindRetained: map[string]int{},
	}
	if scope != nil {
		for _, imp := range scope.nativeImports {
			for _, used := range imp.Used {
				if used == "" {
					continue
				}
				name := used
				if imp.Request != "" {
					name = imp.Request + ":" + used
				}
				s.summary.recordIndicator("", AuditIndicatorNativeExport, name)
			}
		}
	}
	return s
}

// setClassFieldPlan records the fields renderClass actually emitted for the
// class whose methods are audited next. ArkUI classes recover source-level
// fields (for example @State `x`) while their methods use compiler backing
// cells (`this.__x`); knowing the rendered field names prevents false
// undeclared_backing_member warnings without hiding genuinely unknown cells.
func (s *auditSession) setClassFieldPlan(plan *classFieldPlan) {
	if s == nil {
		return
	}
	if plan == nil {
		s.classFields = nil
		return
	}
	fields := make(map[string]bool, len(plan.fields))
	for _, f := range plan.fields {
		if f != nil && f.name != "" {
			fields[f.name] = true
		}
	}
	s.classFields = fields
}

// setClassContext records the rendered class fields and compiler state
// backing cells for the class whose methods are audited next.
func (s *auditSession) setClassContext(f *abc.File, c *abc.Class, cache *methodCache, plan *classFieldPlan) {
	if s == nil {
		return
	}
	s.setClassFieldPlan(plan)
	s.classBackings = nil
	if c == nil || cache == nil {
		return
	}
	backings := map[string]bool{}
	for _, m := range c.Methods {
		if m == nil || m.Code == nil {
			continue
		}
		if !(m.IsConstructor() || m.Name == "constructor" || isStaticInitializerMethod(m)) {
			continue
		}
		e := cache.get(f, m)
		if e == nil || e.res == nil {
			continue
		}
		stmts := normalizeMethodStmtsBase(f, m, cache, e, cachedBodyRewrite(m, e))
		collectCompilerBackingAssignments(stmts, backings)
	}
	if len(backings) > 0 {
		s.classBackings = backings
	}
}

func collectCompilerBackingAssignments(stmts []Stmt, out map[string]bool) {
	if len(stmts) == 0 || out == nil {
		return
	}
	forEachStmt(stmts, func(stmt Stmt) {
		assign, ok := stmt.(*Assign)
		if !ok || assign == nil {
			return
		}
		target, ok := assign.Target.(*Prop)
		if !ok || target == nil || !strings.HasPrefix(target.Name, "__") || len(target.Name) <= 2 {
			return
		}
		recv, ok := target.Obj.(*Var)
		if !ok || recv == nil || recv.Name != "this" {
			return
		}
		if strings.HasPrefix(target.Name, "__class_brand_") {
			if _, ok := assign.Value.(*Const); ok {
				out[target.Name] = true
			}
			return
		}
		switch value := assign.Value.(type) {
		case *New:
			callee, ok := value.Callee.(*Var)
			if ok && callee != nil &&
				(strings.HasPrefix(callee.Name, "ObservedProperty") || strings.HasPrefix(callee.Name, "SynchedProperty")) {
				out[target.Name] = true
			}
		case *Call:
			callee, ok := value.Callee.(*Prop)
			if !ok || callee == nil {
				return
			}
			helperRecv, ok := callee.Obj.(*Var)
			if ok && helperRecv != nil && helperRecv.Name == "this" && isArkuiBackingInitializerMethod(callee.Name) {
				out[target.Name] = true
			}
		}
	})
}

func isArkuiBackingInitializerMethod(name string) bool {
	switch name {
	case "initializeConsume", "initializeState",
		"initializeStorageProp", "initializeStorageLink",
		"initializeLocalStorageProp", "initializeLocalStorageLink",
		"createStorageProp", "createStorageLink",
		"createLocalStorageProp", "createLocalStorageLink":
		return true
	}
	return false
}

func (s *auditSession) hasClassField(name string) bool {
	if s != nil && s.classFields != nil {
		if s.classFields[name] {
			return true
		}
		if base, ok := strings.CutPrefix(name, "__"); ok && s.classFields[base] {
			return true
		}
	}
	if s != nil && s.classBackings[name] {
		return true
	}
	if s == nil {
		return false
	}
	if s.scope.hasClassField(name) {
		return true
	}
	if base, ok := strings.CutPrefix(name, "__"); ok && s.scope.hasClassField(base) {
		return true
	}
	return false
}

func (s *auditSession) setMethodName(m *abc.Method, name string) {
	if s == nil || m == nil || name == "" {
		return
	}
	s.methodNames[m] = name
}

func (s *auditSession) methodName(m *abc.Method) string {
	if m == nil {
		return ""
	}
	if s != nil {
		if name, ok := s.methodNames[m]; ok && name != "" {
			return name
		}
	}
	if m.Name != "" {
		if name := methodDisplayName(m, map[string]int{}); name != "" {
			return name
		}
		return m.Name
	}
	return ""
}

func (s *auditSession) add(method, kind, detail string) {
	s.addAt(method, 0, kind, detail)
}

func (s *auditSession) addAt(method string, line int, kind, detail string) {
	s.addAtOrigin(method, line, kind, detail, auditOriginAST)
}

func (s *auditSession) addAtOrigin(method string, line int, kind, detail string, origin auditWarningOrigin) {
	if s == nil || kind == "" {
		return
	}
	if strings.TrimSpace(detail) == "" {
		detail = kind
	}
	s.counts.add(kind, 1)
	s.summary.record(method, kind, detail, origin)
	if len(s.warnings) >= maxAuditWarningsPerFile {
		return
	}
	if s.kindRetained == nil {
		s.kindRetained = map[string]int{}
	}
	if s.kindRetained[kind] >= maxAuditWarningsPerFileKind {
		return
	}
	s.kindRetained[kind]++
	s.warnings = append(s.warnings, AuditWarning{
		File:   s.file,
		Method: method,
		Kind:   kind,
		Detail: detail,
		Line:   line,
	})
}

// addAmbientProbe records one unresolved identifier that was proven to be an
// ambient runtime global by its try/catch probe assignment. It is informational
// and deliberately excluded from AuditWarningCounts, AuditWarning samples and
// AuditSummary.Total.
func (s *auditSession) addAmbientProbe(method, name string) {
	if s == nil || name == "" {
		return
	}
	s.summary.recordAmbientProbe(method, name)
}

func (s *auditSession) result() ([]AuditWarning, AuditWarningCounts) {
	if s == nil {
		return nil, AuditWarningCounts{}
	}
	return s.warnings, s.counts
}

// offsetAuditWarningLines shifts body-relative warning lines by the number of
// newlines already present in the final file builder. Zero lines remain zero,
// meaning the warning is attributed only to its method.
func offsetAuditWarningLines(warnings []AuditWarning, offset int) {
	if offset <= 0 {
		return
	}
	for i := range warnings {
		if warnings[i].Line > 0 {
			warnings[i].Line += offset
		}
	}
}

// selectAuditWarnings builds the bounded, deterministic per-ABC detail sample
// from the per-file samples. All candidates are ordered by file, method and
// line before per-kind quotas are applied, so no noisy kind can starve the
// other kinds and the result does not depend on worker completion order.
func selectAuditWarnings(files [][]AuditWarning) []AuditWarning {
	total := 0
	for _, file := range files {
		total += len(file)
	}
	if total == 0 {
		return nil
	}
	all := make([]AuditWarning, 0, total)
	for _, file := range files {
		all = append(all, file...)
	}
	sort.SliceStable(all, func(i, j int) bool {
		a, b := all[i], all[j]
		if a.File != b.File {
			return a.File < b.File
		}
		if a.Method != b.Method {
			return a.Method < b.Method
		}
		if a.Line != b.Line {
			return a.Line < b.Line
		}
		return false
	})
	kindRetained := map[string]int{}
	out := make([]AuditWarning, 0, min(total, maxAuditWarningsPerABC))
	for _, w := range all {
		if len(out) >= maxAuditWarningsPerABC {
			break
		}
		if kindRetained[w.Kind] >= maxAuditWarningsPerABCKind {
			continue
		}
		kindRetained[w.Kind]++
		out = append(out, w)
	}
	return out
}

type auditMethodInput struct {
	stmts          []Stmt
	locals         []string
	argBinds       []string
	params         []string
	variadicArgs   bool
	provenCaptures map[string]bool
	line           int
}

func isCaptureName(name string) bool {
	return strings.HasPrefix(name, "$capture_") || strings.HasPrefix(name, "$lex")
}

// knownGlobalNames is the conservative whitelist for ECMAScript, ArkTS and
// ArkUI ambient identifiers. A missing entry causes a warning, so this list
// favours false negatives over noise.
var knownGlobalNames = map[string]bool{
	// ECMAScript/TypeScript globals, builtins and type helpers.
	"undefined": true, "NaN": true, "Infinity": true, "globalThis": true, "global": true,
	"Object": true, "Function": true, "Boolean": true, "Symbol": true,
	"Error": true, "EvalError": true, "RangeError": true, "ReferenceError": true,
	"SyntaxError": true, "TypeError": true, "URIError": true, "AggregateError": true,
	"Number": true, "BigInt": true, "Math": true, "Date": true, "String": true, "RegExp": true,
	"Array": true, "Int8Array": true, "Uint8Array": true, "Uint8ClampedArray": true,
	"Int16Array": true, "Uint16Array": true, "Int32Array": true, "Uint32Array": true,
	"Float32Array": true, "Float64Array": true, "BigInt64Array": true, "BigUint64Array": true,
	"Map": true, "Set": true, "WeakMap": true, "WeakSet": true, "WeakRef": true,
	"FinalizationRegistry": true, "ArrayBuffer": true, "SharedArrayBuffer": true,
	"DataView": true, "Atomics": true, "JSON": true, "Promise": true, "Proxy": true,
	"Reflect": true, "Intl": true, "WebAssembly": true, "console": true,
	"Generator": true, "AsyncGenerator": true, "GeneratorFunction": true, "AsyncFunction": true,
	"parseInt": true, "parseFloat": true, "isNaN": true, "isFinite": true,
	"decodeURI": true, "decodeURIComponent": true, "encodeURI": true, "encodeURIComponent": true,
	"escape": true, "unescape": true, "eval": true,
	"setTimeout": true, "clearTimeout": true, "setInterval": true, "clearInterval": true,
	"queueMicrotask": true, "structuredClone": true, "atob": true, "btoa": true,
	"TextEncoder": true, "TextDecoder": true, "URL": true, "URLSearchParams": true,
	"Response": true, "Request": true, "Headers": true, "fetch": true,
	"AbortController": true, "AbortSignal": true, "FormData": true, "Blob": true, "File": true,
	"FileReader": true, "crypto": true, "performance": true, "process": true,
	"Buffer": true, "require": true, "module": true, "exports": true,
	"__dirname": true, "__filename": true,
	"this": true, "super": true, "arguments": true, "args": true,
	"PropertyKey": true, "ThisType": true, "Partial": true, "Required": true,
	"Readonly": true, "Pick": true, "Omit": true, "Record": true, "Exclude": true,
	"Extract": true, "NonNullable": true, "Parameters": true, "ReturnType": true,
	"InstanceType": true, "Awaited": true, "Uppercase": true, "Lowercase": true,
	"Capitalize": true, "Uncapitalize": true,

	// ArkTS runtime helpers and common ambient SDK globals.
	"Runtime": true, "ErrorCallback": true, "AsyncCallback": true, "Callback": true,
	"BusinessError": true, "Want": true, "AbilityConstant": true, "UIAbility": true,
	"AbilityStage": true, "ServiceExtensionAbility": true, "ExtensionAbility": true,
	"DataAbilityHelper": true, "featureAbility": true, "ohos": true,
	"getContext": true, "window": true, "windowManager": true, "display": true,
	"hilog": true, "router": true, "prompt": true, "common": true,
	"commonEventManager": true, "abilityAccessCtrl": true, "AppStorage": true,
	"AppStorageV2": true, "PersistenceV2": true, "PersistentStorage": true,
	"Environment": true, "EnvironmentVars": true, "LocalStorage": true,
	"UIUtils": true, "UIContext": true, "ComponentContent": true, "FrameNode": true,
	"NodeController": true, "BuilderNode": true, "OffscreenCanvas": true,
	"OffscreenCanvasRenderingContext2D": true, "CanvasRenderingContext2D": true,
	"CanvasGradient": true, "CanvasPattern": true, "Path2D": true, "ImageData": true,
	"PixelMap": true, "PixelMapFormat": true, "ImagePacker": true, "ImageSource": true,
	"createImageSource": true, "createPixelMap": true, "WantAgent": true,
	"resourceManager": true, "i18n": true, "intl": true, "accessibility": true,
	"account": true, "appAccount": true, "bundleManager": true, "camera": true,
	"cameraPicker": true, "certificateManager": true, "cryptoFramework": true,
	"dataShare": true, "dataSharePredicates": true, "deviceInfo": true,
	"deviceAttest": true, "distributedDeviceManager": true, "distributedKVStore": true,
	"distributedObject": true, "distributedRelationalStore": true, "dragController": true,
	"enterpriseDeviceManagement": true, "fileApi": true, "fileIo": true, "fs": true,
	"fileShare": true, "fileUri": true, "geoLocationManager": true, "hichecker": true,
	"hidebug": true, "hiTraceMeter": true, "hiAppEvent": true, "input": true,
	"inputDevice": true, "inputEventClient": true, "inputMethod": true, "keyCode": true,
	"light": true, "location": true, "media": true, "mediaLibrary": true,
	"multimedia": true, "nfcController": true, "notificationManager": true,
	"pasteboard": true, "permission": true, "privacyManager": true, "radios": true,
	"relationalStore": true, "request": true, "screen": true, "screenLock": true,
	"sensor": true, "sms": true, "telephony": true, "thermal": true, "time": true,
	"unifiedDataChannel": true, "uniformTypeDescriptor": true, "usbManager": true,
	"userAuth": true, "vibrator": true, "wantAgent": true, "weather": true,
	"wifiManager": true, "workScheduler": true, "zlib": true, "util": true, "url": true,
	"uri": true, "xml": true, "convertxml": true, "taskpool": true, "worker": true,
	"measure": true, "expect": true,
	"getAbilityContext": true, "getUIContext": true, "businessError": true,

	// ArkUI component, decorator and enum globals.
	"Text": true, "Column": true, "Row": true, "Button": true, "Image": true,
	"Stack": true, "List": true, "ListItem": true, "ListItemGroup": true,
	"ForEach": true, "LazyForEach": true, "Scroll": true, "Swiper": true, "Grid": true,
	"GridItem": true, "Flex": true, "Blank": true, "Divider": true, "Progress": true,
	"Slider": true, "TextInput": true, "TextArea": true, "Toggle": true, "Checkbox": true,
	"Radio": true, "Select": true, "Navigator": true, "Web": true, "Canvas": true,
	"Shape": true, "Path": true, "Circle": true, "Rect": true, "Line": true,
	"Polyline": true, "Polygon": true, "LoadingProgress": true, "Refresh": true,
	"Badge": true, "Marquee": true, "Counter": true, "DatePicker": true, "TimePicker": true,
	"TextPicker": true, "Span": true, "ImageSpan": true, "SymbolGlyph": true,
	"SymbolSpan": true, "Search": true, "Rating": true, "Stepper": true,
	"StepperItem": true, "NavDestination": true, "Navigation": true, "NavRouter": true,
	"SideBarContainer": true, "TabContent": true, "Tabs": true, "RelativeContainer": true,
	"WaterFlow": true, "FlowItem": true, "AlphabetIndexer": true, "PatternLock": true,
	"RichText": true, "RichEditor": true, "XComponent": true, "PluginComponent": true,
	"RemoteWindow": true, "FormComponent": true, "FormLink": true, "ContentSlot": true,
	"EffectComponent": true, "EmbeddedComponent": true, "UIExtensionComponent": true,
	"AbilityComponent": true, "Menu": true, "MenuItem": true, "MenuItemGroup": true,
	"Popup": true, "Dialog": true, "CustomDialogController": true, "AlertDialog": true,
	"ActionSheet": true, "TextOverflow": true, "FontWeight": true, "FontStyle": true,
	"Color": true, "Alignment": true, "AlignmentRule": true, "HorizontalAlign": true,
	"VerticalAlign": true, "FlexAlign": true, "FlexDirection": true, "FlexWrap": true,
	"ItemAlign": true, "JustifyContent": true, "TextAlign": true,
	"TextAlignVertical": true, "TextDecorationType": true, "TextCase": true,
	"TextHeightAdaptivePolicy": true, "ImageFit": true, "ImageInterpolation": true,
	"ImageRepeat": true, "ImageRenderMode": true, "ObjectFit": true, "BorderStyle": true,
	"BorderWidth": true, "Visibility": true, "Edge": true, "EdgeWidths": true,
	"EdgeColors": true, "EdgeStyles": true, "Padding": true, "Margin": true,
	"BorderRadiuses": true, "BorderOptions": true, "ColorStop": true, "GradientColor": true,
	"LinearGradient": true, "SweepGradient": true, "RadialGradient": true,
	"ShadowOptions": true, "ShadowStyle": true, "BlurStyle": true, "BlurOptions": true,
	"Curve": true, "PlayMode": true, "ScrollBar": true, "BarState": true,
	"ScrollState": true, "ScrollDirection": true, "ScrollAlign": true, "ScrollEdge": true,
	"EdgeEffect": true, "NestedScrollMode": true, "ListDirection": true,
	"ListItemStyle": true, "Axis": true, "SwiperIndicator": true,
	"SwiperDisplayMode": true, "GridDirection": true, "GridItemAlignment": true,
	"GridItemStyle": true, "GridRow": true, "GridCol": true, "BreakpointsReference": true,
	"GridRowDirection": true, "FlexOptions": true, "FlexSpaceOptions": true,
	"LayoutWeight": true, "ConstraintSizeOptions": true, "SizeOptions": true,
	"Position": true, "TranslateOptions": true, "ScaleOptions": true, "RotateOptions": true,
	"RotateAngleOptions": true, "Matrix4Transit": true, "Point": true, "TouchObject": true,
	"TouchEvent": true, "MouseEvent": true, "ClickEvent": true, "KeyEvent": true,
	"GestureEvent": true, "DragEvent": true, "PanGestureEvent": true,
	"TapGestureEvent": true, "Gesture": true, "TapGesture": true, "LongPressGesture": true,
	"PanGesture": true, "PinchGesture": true, "RotationGesture": true, "SwipeGesture": true,
	"GestureGroup": true, "GestureMode": true, "GestureMask": true,
	"GesturePriorityMask": true, "HitTestMode": true, "ResponseRegion": true,
	"TouchType": true, "SourceType": true, "ToolbarItem": true, "TitleOptions": true,
	"SheetOptions": true, "BindOptions": true, "CustomBuilder": true, "BuilderParam": true,
	"Component": true, "ComponentV2": true, "Entry": true, "Preview": true,
	"Builder": true, "Styles": true, "Extend": true, "AnimatableExtend": true,
	"State": true, "Prop": true, "Link": true, "Provide": true, "Consume": true,
	"Observed": true, "ObservedV2": true, "Trace": true, "Watch": true, "Track": true,
	"ObjectLink": true, "StorageLink": true, "StorageProp": true,
	"LocalStorageLink": true, "LocalStorageProp": true, "Require": true,
	"Reusable": true, "CustomDialog": true, "Concurrent": true, "Sendable": true,
	"Type": true, "Observe": true, "Once": true, "Event": true, "Param": true,
	"Monitor": true, "Computed": true, "Local": true, "Provider": true, "Consumer": true,
	"Model": true, "ReusableV2": true, "New": true,
	"$r": true, "$rawfile": true, "$ohos": true, "$preview": true, "$context": true,
	"$app": true, "$global": true, "$favorite": true, "$dynamic": true,

	// ArkUI compiler/runtime globals injected around generated components.
	"ObservedPropertySimplePU": true, "ObservedPropertyObjectPU": true,
	"ObservedPropertyAbstractPU": true, "ObservedPropertyPU": true,
	"ObservedPropertyObjectV2": true, "SynchedPropertySimpleOneWayPU": true,
	"SynchedPropertySimpleTwoWayPU": true, "SynchedPropertyObjectOneWayPU": true,
	"SynchedPropertyObjectTwoWayPU": true, "SynchedPropertyNesedObjectPU": true,
	"SynchedPropertyNesedObjectV2": true, "SubscriberManager": true,
	"ViewPU": true, "ViewV2": true, "View": true, "ViewBase": true, "PUV2ViewBase": true,
	"ViewStackProcessor": true, "registerNamedRoute": true, "requireNapi": true,
	"Scroller": true, "makeObserved": true, "makeV1Observed": true, "wrapBuilder": true,
	"getUINodeInstance": true, "updateStateVars": true, "resetStateVarsOnReuse": true,
	"initialRender": true, "rerender": true, "getEntryName": true, "sendEventByElmtId": true,
	"NativeViewPartialUpdate": true, "stateMgmt": true,

	// ArkUI ambient components, helpers and controllers available without an
	// import in generated page/component modules.
	"If": true, "QRCode": true, "Video": true, "SaveButton": true,
	"ContainerSpan": true, "WrappedBuilder": true, "WithTheme": true,
	"WebResourceResponse": true, "NavPathStack": true,
	"XComponentController": true, "TextInputController": true, "TextController": true,
	"ListScroller": true, "SwiperController": true, "RichEditorController": true,
	"VideoController": true, "TextAreaController": true, "SearchController": true,
	"TabsController": true, "RenderingContextSettings": true,
	// ArkUI global helper functions and runtime-only names.
	"vp2px": true, "px2vp": true, "fp2px": true, "lpx2px": true, "px2lpx": true,
	"focusControl": true, "canIUse": true, "makeBuilderParameterProxy": true,
	"__Common__": true, "ObservedObject": true, "__getResourceId__": true,
	"Context": true, "NavigationBuilderRegister": true, "__Recycle__": true,
	"msCrypto": true,

	// ArkUI event, layout, transition, gesture and web enums.
	"EllipsisMode": true, "WordBreak": true, "TransitionEffect": true,
	"ButtonType": true, "LaunchMode": true, "DialogAlignment": true,
	"InputType": true, "EnterKeyType": true, "SafeAreaType": true, "SafeAreaEdge": true,
	"NodeContainer": true, "TransitionEdge": true, "Placement": true,
	"GradientDirection": true, "CopyOptions": true, "XComponentType": true,
	"NavigationOperation": true, "NavigationMode": true, "NavDestinationMode": true,
	"StickyStyle": true, "ThemeColorMode": true, "AccessibilityRoleType": true,
	"ToggleType": true, "ListItemAlign": true, "ImageSpanAlignment": true,
	"LayoutPolicy": true, "ButtonStyleMode": true, "CancelButtonStyle": true,
	"GesturePriority": true, "GestureControl": true, "GestureJudgeResult": true,
	"PanDirection": true, "PanGestureOptions": true, "SwipeEdgeEffect": true,
	"SwipeActionState": true, "ShadowType": true, "BlendApplyType": true, "BlendMode": true,
	"ImageSize": true, "ProgressType": true, "TextMenuItemId": true,
	"AdaptiveColor": true, "SliderChangeMode": true, "SliderStyle": true,
	"ScrollSnapAlign": true, "SaveButtonOnClickResult": true, "MixedMode": true,
	"WebDarkMode": true, "WebKeyboardAvoidMode": true, "KeyboardAvoidMode": true,
	"PageTransition": true, "PageTransitionEnter": true, "PageTransitionExit": true,
	"ModalTransition": true, "RenderFit": true, "ControlSize": true, "LineCapStyle": true,
	"TextDecorationStyle": true, "TextAreaType": true, "TextResponseType": true,
	"DataOperationType": true, "TagType": true, "DismissReason": true, "BarPosition": true,
	// Additional ArkUI ambient enums and classes observed without imports.
	"RouteType": true, "CacheMode": true, "ResponseType": true, "PlaybackSpeed": true,
	"LineJoinStyle": true, "ImageAnimator": true, "TextStyle": true, "PanGestureHandler": true,
	"SourceTool": true, "MutableStyledString": true, "PixelRoundCalcPolicy": true,
	"ImageRotateOrientation": true, "CheckBoxShape": true, "SaveIconStyle": true,
	"StyledStringKey": true, "DotIndicator": true, "LineBreakStrategy": true,
	"SheetType": true, "AccessibilityActionInterceptResult": true, "Repeat": true,
	"SaveDescription": true, "FileSelectorMode": true, "SeekMode": true,
	"TextSpanType": true, "KeyType": true, "BarMode": true, "HoverEffect": true,
	"AccessibilityAction": true, "AnimationStatus": true, "NavigationTitleMode": true,
	"DialogButtonStyle": true, "BackgroundColorStyle": true,
	"ScrollSnapAnimationSpeed": true, "SheetMode": true, "LocalizedAlignment": true,
	"ClickEffectLevel": true, "PasteButton": true, "MenuAlignType": true,
	"TransitionType": true, "RepeatMode": true, "ProgressStatus": true,
	"DialogButtonDirection": true, "ImageBitmap": true, "LongPressGestureHandler": true,
	"NativeEmbedStatus": true, "BadgePosition": true, "TextSelectableMode": true,
	"ScrollSource": true, "StyledString": true, "PasteDescription": true,
	"MessageLevel": true,
}

type auditAnalyzer struct {
	session *auditSession
	method  string
	scope   *auditScope
	line    int
	proven  map[string]bool

	bound    map[string]bool
	declared map[string]bool
	assigned map[string]bool

	inClass      bool
	warned       map[string]bool
	checkedConds map[Expr]bool
	labels       map[string]bool
	gotos        []string
	rawDepth     int
	comments     []*Comment
	notes        []*Label
}

// auditMethod validates one rendered method body. Stmts are the final renamed,
// cast-applied and filtered statements; locals/argBinds/params describe the
// bindings the renderer emitted before them.
func (s *auditSession) auditMethod(m *abc.Method, in auditMethodInput) {
	if s == nil {
		return
	}
	a := &auditAnalyzer{
		session:      s,
		method:       s.methodName(m),
		scope:        s.scope,
		line:         in.line,
		proven:       in.provenCaptures,
		bound:        map[string]bool{"this": true, "arguments": true, "$exception": true, "$item": true},
		inClass:      s.scope.methodInClass(m),
		declared:     map[string]bool{},
		assigned:     map[string]bool{},
		warned:       map[string]bool{},
		checkedConds: map[Expr]bool{},
		labels:       map[string]bool{},
	}
	if in.variadicArgs {
		a.bound["args"] = true
	}
	initState := map[string]bool{}
	for _, name := range in.locals {
		if name == "" {
			continue
		}
		a.bound[name] = true
		if isCaptureName(name) {
			a.declared[name] = true
			if in.provenCaptures[name] {
				initState[name] = true
			}
		}
	}
	for _, name := range in.argBinds {
		if name == "" {
			continue
		}
		a.bound[name] = true
		if isCaptureName(name) {
			a.declared[name] = true
			initState[name] = true
		}
	}
	for _, name := range in.params {
		if name == "" {
			continue
		}
		a.bound[name] = true
		if isCaptureName(name) {
			a.declared[name] = true
			initState[name] = true
		}
	}
	a.collectBindings(in.stmts)
	a.collectMarkers(in.stmts)
	a.reportMarkers()
	a.walkStmts(in.stmts, initState)
	s.scanMethodResiduals(a.method, in, debugSourceComment(m.DebugInfo))
}

// collectBindings records every name declared by the method body and every
// simple assignment to a capture/lex cell (used for deferred arrow bodies).
func (a *auditAnalyzer) collectBindings(stmts []Stmt) {
	for _, s := range stmts {
		a.collectStmtBindings(s)
	}
}

func (a *auditAnalyzer) declare(name string) {
	if name == "" {
		return
	}
	a.bound[name] = true
	if isCaptureName(name) {
		a.declared[name] = true
	}
}

func (a *auditAnalyzer) noteAssign(name string) {
	if name != "" && isCaptureName(name) {
		a.assigned[name] = true
	}
}

func (a *auditAnalyzer) collectStmtBindings(s Stmt) {
	switch x := s.(type) {
	case *Let:
		if x.Decl {
			a.declare(x.Name)
		}
		if x.Value != nil {
			a.collectExprBindings(x.Value)
			if x.Decl {
				a.noteAssign(x.Name)
			}
		}
		if !x.Decl {
			a.noteAssign(x.Name)
		}
	case *Assign:
		a.collectExprBindings(x.Target)
		a.collectExprBindings(x.Value)
		if v, ok := x.Target.(*Var); ok {
			a.noteAssign(v.Name)
		}
	case *ExprStmt:
		a.collectExprBindings(x.Value)
	case *Return:
		a.collectExprBindings(x.Value)
	case *Throw:
		a.collectExprBindings(x.Value)
	case *If:
		a.collectExprBindings(x.Cond)
		a.collectBindings(x.Then)
		a.collectBindings(x.Else)
	case *While:
		a.collectExprBindings(x.Cond)
		a.collectBindings(x.Body)
	case *DoWhile:
		a.collectBindings(x.Body)
		a.collectExprBindings(x.Cond)
	case *For:
		a.collectBindings(x.Init)
		a.collectExprBindings(x.Cond)
		a.collectBindings(x.Post)
		a.collectBindings(x.Body)
	case *ForOf:
		a.collectExprBindings(x.Iterable)
		if x.Decl != "" {
			a.declare(x.Decl)
		}
		a.collectBindings(x.Body)
	case *Switch:
		a.collectExprBindings(x.Discriminant)
		for _, c := range x.Cases {
			a.collectExprBindings(c.Value)
			a.collectBindings(c.Body)
		}
	case *Try:
		a.collectBindings(x.Body)
		for _, c := range x.Catches {
			if c.Param != "" {
				a.declare(c.Param)
			}
			a.collectBindings(c.Body)
		}
		a.collectBindings(x.Finally)
	}
}

func (a *auditAnalyzer) collectExprBindings(e Expr) {
	if e == nil {
		return
	}
	switch x := e.(type) {
	case *Prop:
		a.collectExprBindings(x.Obj)
	case *Index:
		a.collectExprBindings(x.Obj)
		a.collectExprBindings(x.Idx)
	case *Call:
		a.collectExprBindings(x.Callee)
		for _, arg := range x.Args {
			a.collectExprBindings(arg)
		}
	case *New:
		a.collectExprBindings(x.Callee)
		for _, arg := range x.Args {
			a.collectExprBindings(arg)
		}
	case *Bin:
		a.collectExprBindings(x.L)
		a.collectExprBindings(x.R)
	case *Un:
		a.collectExprBindings(x.X)
	case *Ternary:
		a.collectExprBindings(x.Cond)
		a.collectExprBindings(x.Then)
		a.collectExprBindings(x.Else)
	case *ObjectLit:
		for _, f := range x.Fields {
			a.collectExprBindings(f.Value)
		}
	case *ArrayLit:
		for _, el := range x.Elems {
			a.collectExprBindings(el)
		}
	case *Await:
		a.collectExprBindings(x.X)
	case *Cast:
		a.collectExprBindings(x.X)
	case *ProtocolExpr:
		a.collectExprBindings(x.Target)
	case *Arrow:
		for _, p := range x.Params {
			a.declare(p)
		}
		a.collectBindings(x.Body)
		a.collectExprBindings(x.Result)
	}
}

func (a *auditAnalyzer) collectMarkers(stmts []Stmt) {
	add := func(s Stmt) {
		switch x := s.(type) {
		case *Label:
			if x.Name != "" {
				a.labels[x.Name] = true
			}
			if x.Note != "" && strings.HasPrefix(strings.ToLower(x.Note), "unstructured") {
				a.notes = append(a.notes, x)
			}
		case *Goto:
			if x.Name != "" {
				a.gotos = append(a.gotos, x.Name)
			}
		case *Comment:
			a.comments = append(a.comments, x)
		}
	}
	forEachStmt(stmts, add)
	walkBody(stmts, func(e Expr) {
		if arrow, ok := e.(*Arrow); ok {
			forEachStmt(arrow.Body, add)
		}
	}, nil)
}

func (a *auditAnalyzer) reportMarkers() {
	missing := map[string]bool{}
	for _, target := range a.gotos {
		if a.labels[target] || missing[target] {
			continue
		}
		missing[target] = true
		a.add(AuditUnresolvedLabel, fmt.Sprintf("goto %s has no matching label", target))
	}
	for _, note := range a.notes {
		detail := fmt.Sprintf("label %s: // %s", note.Name, note.Note)
		if note.Name == "" {
			detail = "// " + note.Note
		}
		a.add(AuditUnstructuredControlFlow, detail)
	}
	for _, c := range a.comments {
		text := strings.TrimSpace(c.Text)
		switch {
		case strings.HasPrefix(text, "unsupported "):
			a.add(AuditUnsupportedOpcode, "// "+text)
		case strings.HasPrefix(text, "unknown opcode "):
			a.add(AuditUnknownOpcode, "// "+text)
		case strings.HasPrefix(strings.ToLower(text), "unstructured"):
			a.add(AuditUnstructuredControlFlow, "// "+text)
		}
	}
}

func (a *auditAnalyzer) add(kind, detail string) {
	if a == nil {
		return
	}
	origin := auditOriginAST
	if a.rawDepth > 0 {
		origin = auditOriginRaw
	}
	a.session.addAtOrigin(a.method, a.line, kind, detail, origin)
}

func cloneInit(state map[string]bool) map[string]bool {
	out := make(map[string]bool, len(state))
	for name, ok := range state {
		if ok {
			out[name] = true
		}
	}
	return out
}

func intersectInit(a, b map[string]bool) map[string]bool {
	out := map[string]bool{}
	for name := range a {
		if b[name] {
			out[name] = true
		}
	}
	return out
}

func unionInit(a, b map[string]bool) map[string]bool {
	out := cloneInit(a)
	for name, ok := range b {
		if ok {
			out[name] = true
		}
	}
	return out
}

func (a *auditAnalyzer) walkStmts(stmts []Stmt, state map[string]bool) map[string]bool {
	for _, s := range stmts {
		state = a.walkStmt(s, state)
	}
	return state
}

func (a *auditAnalyzer) walkStmt(s Stmt, state map[string]bool) map[string]bool {
	switch x := s.(type) {
	case *Let:
		a.visitExpr(x.Value, state)
		if isCaptureName(x.Name) && x.Name != "" {
			if x.Value != nil || !x.Decl || a.proven[x.Name] {
				state[x.Name] = true
			} else {
				delete(state, x.Name)
			}
		}
	case *Assign:
		if v, ok := x.Target.(*Var); ok {
			a.visitExpr(x.Value, state)
			if isCaptureName(v.Name) {
				state[v.Name] = true
			}
			return state
		}
		a.visitExpr(x.Target, state)
		a.visitExpr(x.Value, state)
	case *ExprStmt:
		a.visitExpr(x.Value, state)
	case *Return:
		a.visitExpr(x.Value, state)
	case *Throw:
		a.visitExpr(x.Value, state)
	case *If:
		a.reportEmptyIfBranch(x)
		a.checkCondition(x.Cond, "if")
		a.visitExpr(x.Cond, state)
		thenState := a.walkStmts(x.Then, cloneInit(state))
		elseState := state
		if len(x.Else) > 0 {
			elseState = a.walkStmts(x.Else, cloneInit(state))
		}
		return intersectInit(thenState, elseState)
	case *While:
		if x.Cond != nil {
			a.checkCondition(x.Cond, "while")
			a.visitExpr(x.Cond, state)
		}
		_ = a.walkStmts(x.Body, cloneInit(state))
		return state
	case *DoWhile:
		bodyState := a.walkStmts(x.Body, cloneInit(state))
		if x.Cond != nil {
			a.checkCondition(x.Cond, "do")
			a.visitExpr(x.Cond, bodyState)
		}
		return bodyState
	case *For:
		initState := cloneInit(state)
		initState = a.walkStmts(x.Init, initState)
		if x.Cond != nil {
			a.checkCondition(x.Cond, "for")
			a.visitExpr(x.Cond, initState)
		}
		bodyState := a.walkStmts(x.Body, cloneInit(initState))
		_ = a.walkStmts(x.Post, bodyState)
		return initState
	case *ForOf:
		a.visitExpr(x.Iterable, state)
		bodyState := cloneInit(state)
		if x.Decl != "" && isCaptureName(x.Decl) {
			bodyState[x.Decl] = true
		}
		_ = a.walkStmts(x.Body, bodyState)
		return state
	case *Switch:
		a.visitExpr(x.Discriminant, state)
		pre := cloneInit(state)
		var outs []map[string]bool
		hasDefault := false
		for _, c := range x.Cases {
			if c.Value == nil {
				hasDefault = true
			} else {
				a.visitExpr(c.Value, pre)
			}
			outs = append(outs, a.walkStmts(c.Body, cloneInit(pre)))
		}
		if !hasDefault {
			outs = append(outs, pre)
		}
		if len(outs) == 0 {
			return pre
		}
		out := cloneInit(outs[0])
		for _, o := range outs[1:] {
			out = intersectInit(out, o)
		}
		return out
	case *Try:
		if isAmbientProbeTry(x) {
			return a.walkAmbientProbeTry(x, state)
		}
		pre := cloneInit(state)
		tryOut := a.walkStmts(x.Body, cloneInit(pre))
		may := unionInit(pre, tryOut)
		for _, c := range x.Catches {
			cs := cloneInit(may)
			if c.Param != "" && isCaptureName(c.Param) {
				cs[c.Param] = true
			}
			co := a.walkStmts(c.Body, cs)
			may = unionInit(may, co)
		}
		if len(x.Finally) > 0 {
			return a.walkStmts(x.Finally, may)
		}
		return may
	case *RawStmt:
		a.scanRaw(x.Text, state)
	}
	return state
}

// isAmbientProbeTry reports whether a try statement is a generated global
// probe: one or more assignments of the form `obj.prop = prop` inside a try
// whose catch handlers are all empty, with no finally block. Runtime wrappers
// use this shape to probe optional host/ArkUI globals (for example
// `try { $t0.setTimeout = setTimeout; } catch {}`). Requiring the same name on
// both sides and empty handlers keeps the classification conservative: any
// other try/catch body still runs the normal validator.
func isAmbientProbeTry(t *Try) bool {
	if t == nil || len(t.Body) == 0 || len(t.Finally) != 0 || len(t.Catches) == 0 {
		return false
	}
	for _, c := range t.Catches {
		for _, s := range c.Body {
			if _, ok := s.(*Comment); !ok {
				return false
			}
		}
	}
	for _, s := range t.Body {
		if _, _, ok := ambientProbeAssign(s); ok {
			continue
		}
		if _, ok := s.(*Comment); ok {
			continue
		}
		return false
	}
	return true
}

// ambientProbeAssign matches `obj.prop = prop` where obj is any expression and
// prop is a non-capture plain identifier. The probe wrapper uses the same name
// on both sides, which distinguishes optional global lookups from ordinary
// unresolved assignments.
func ambientProbeAssign(s Stmt) (*Prop, string, bool) {
	assign, ok := s.(*Assign)
	if !ok || assign == nil {
		return nil, "", false
	}
	prop, ok := assign.Target.(*Prop)
	if !ok || prop == nil || prop.Obj == nil || prop.Name == "" || !validIdent(prop.Name) {
		return nil, "", false
	}
	v, ok := assign.Value.(*Var)
	if !ok || v == nil || v.Name != prop.Name {
		return nil, "", false
	}
	if isCaptureName(v.Name) || isReservedWord(v.Name) {
		return nil, "", false
	}
	return prop, v.Name, true
}

func (a *auditAnalyzer) walkAmbientProbeTry(x *Try, state map[string]bool) map[string]bool {
	pre := cloneInit(state)
	tryOut := a.walkAmbientProbeBody(x.Body, cloneInit(pre))
	// isAmbientProbeTry guarantees every catch handler is empty, so only the
	// ordinary path contributes state.
	return unionInit(pre, tryOut)
}

func (a *auditAnalyzer) walkAmbientProbeBody(stmts []Stmt, state map[string]bool) map[string]bool {
	for _, s := range stmts {
		if prop, name, ok := ambientProbeAssign(s); ok {
			if isUndefinedReceiver(prop.Obj) {
				a.add(AuditUndefinedPropertyAccess, "property access on undefined: "+exprString(prop))
			}
			a.visitExpr(prop.Obj, state)
			a.readAmbientProbeIdentifier(name)
			continue
		}
		state = a.walkStmt(s, state)
	}
	return state
}

func (a *auditAnalyzer) readAmbientProbeIdentifier(name string) {
	if name == "" || !validIdent(name) || isCaptureName(name) {
		return
	}
	if a.bound[name] || a.scope.has(name) || knownGlobalNames[name] || isReservedWord(name) {
		return
	}
	key := "ambient:" + name
	if a.warned[key] {
		return
	}
	a.warned[key] = true
	a.session.addAmbientProbe(a.method, name)
}

func (a *auditAnalyzer) reportEmptyIfBranch(x *If) {
	if x == nil {
		return
	}
	// Only an empty then branch renders as a visibly empty block. A nil or
	// empty Else slice is how ordinary if-without-else statements are stored
	// (the renderer omits an absent else), so it is not suspicious.
	if len(x.Then) == 0 {
		a.add(AuditEmptyIfBranch, "if has empty then branch: "+exprString(x.Cond))
	}
}

func isUndefinedReceiver(e Expr) bool {
	switch x := e.(type) {
	case *Var:
		return x.Name == "undefined"
	case *Const:
		return x.Text == "undefined"
	}
	return false
}

func (a *auditAnalyzer) checkCondition(cond Expr, context string) {
	if cond == nil || a.checkedConds[cond] {
		return
	}
	a.checkedConds[cond] = true
	if isLiteralExpr(cond) {
		text := exprString(cond)
		// while (true) / do ... while (true) are idiomatic loops, not a
		// decompiler conditional collapse.
		if !(context == "while" || context == "do") || text != "true" {
			a.add(AuditSuspiciousCondition, "literal condition: "+text)
		}
	}
	a.scanConditionExpr(cond)
}

func (a *auditAnalyzer) scanConditionExpr(e Expr) {
	switch x := e.(type) {
	case *Bin:
		switch x.Op {
		case "<", "<=", ">", ">=", "==", "!=", "===", "!==":
			if isLiteralExpr(x.L) && isLiteralExpr(x.R) {
				a.add(AuditSuspiciousCondition, "constant comparison: "+exprString(x))
			}
		case "&&", "||":
			a.scanConditionExpr(x.L)
			a.scanConditionExpr(x.R)
		}
	case *Un:
		if x.Op == "!" || x.Op == "!!" {
			a.scanConditionExpr(x.X)
		}
	case *Ternary:
		a.checkCondition(x.Cond, "ternary")
	}
}

func isLiteralExpr(e Expr) bool {
	switch x := e.(type) {
	case *Const:
		return true
	case *Un:
		switch x.Op {
		case "!", "!!", "-", "+", "~", "typeof", "void":
			return isLiteralExpr(x.X)
		}
	}
	return false
}

func (a *auditAnalyzer) visitExpr(e Expr, state map[string]bool) {
	if e == nil {
		return
	}
	switch x := e.(type) {
	case *Var:
		a.readIdentifier(x.Name, state)
	case *Raw:
		a.scanRaw(x.Text, state)
	case *ProtocolExpr:
		a.visitExpr(x.Target, state)
	case *Prop:
		if isUndefinedReceiver(x.Obj) {
			a.add(AuditUndefinedPropertyAccess, "property access on undefined: "+exprString(x))
		}
		if v, ok := x.Obj.(*Var); ok && v.Name == "this" {
			a.checkBackingMember(x.Name)
		}
		a.visitExpr(x.Obj, state)
	case *Index:
		a.visitExpr(x.Obj, state)
		a.visitExpr(x.Idx, state)
	case *Call:
		a.visitExpr(x.Callee, state)
		for _, arg := range x.Args {
			a.visitExpr(arg, state)
		}
	case *New:
		a.visitExpr(x.Callee, state)
		for _, arg := range x.Args {
			a.visitExpr(arg, state)
		}
	case *Bin:
		a.visitExpr(x.L, state)
		a.visitExpr(x.R, state)
	case *Un:
		a.visitExpr(x.X, state)
	case *Ternary:
		a.checkCondition(x.Cond, "ternary")
		if x.Then != nil && x.Else != nil && exprEqual(x.Then, x.Else) {
			a.add(AuditIdenticalTernaryArms, "ternary has identical arms: "+exprString(x.Then))
		}
		a.visitExpr(x.Cond, state)
		a.visitExpr(x.Then, state)
		a.visitExpr(x.Else, state)
	case *ObjectLit:
		for _, f := range x.Fields {
			a.visitExpr(f.Value, state)
		}
	case *ArrayLit:
		for _, el := range x.Elems {
			a.visitExpr(el, state)
		}
	case *Await:
		a.visitExpr(x.X, state)
	case *Cast:
		a.visitExpr(x.X, state)
	case *Arrow:
		a.analyzeArrow(x, state)
	}
}

func (a *auditAnalyzer) analyzeArrow(arrow *Arrow, state map[string]bool) {
	if arrow == nil {
		return
	}
	// An arrow may run later, after outer assignments. Treat values assigned
	// anywhere in the method as may-initialized inside the arrow so deferred
	// callbacks do not create false positives; genuinely never-assigned
	// captures still warn.
	arrowState := unionInit(state, a.assigned)
	for _, p := range arrow.Params {
		if isCaptureName(p) {
			arrowState[p] = true
		}
	}
	if arrow.Result != nil {
		a.visitExpr(arrow.Result, arrowState)
	}
	_ = a.walkStmts(arrow.Body, arrowState)
}

// knownObjectDunderMembers are JavaScript object intrinsics that use a double
// underscore prefix but are not ArkTS backing fields.
var knownObjectDunderMembers = map[string]bool{
	"__proto__":        true,
	"__defineGetter__": true,
	"__defineSetter__": true,
	"__lookupGetter__": true,
	"__lookupSetter__": true,
	"__esModule":       true,
}

// checkBackingMember reports an undeclared this.__* backing-member read or
// write when the method belongs to a class and the file-level class context is
// available. The check is intentionally narrow: ordinary member checking is
// noisy because field inference varies across classes, while double-underscore
// names are compiler backing fields that the class field renderer never
// declares.
func (a *auditAnalyzer) checkBackingMember(name string) {
	if a == nil || !a.inClass || a.scope == nil || !a.scope.classContext {
		return
	}
	if len(name) <= 2 || !strings.HasPrefix(name, "__") || knownObjectDunderMembers[name] {
		return
	}
	if a.session.hasClassField(name) {
		return
	}
	key := "backing:" + name
	if a.warned[key] {
		return
	}
	a.warned[key] = true
	a.add(AuditUndeclaredBackingMember, "undeclared backing member this."+name)
}

func (a *auditAnalyzer) readIdentifier(name string, state map[string]bool) {
	if name == "" {
		return
	}
	if isCaptureName(name) {
		if state[name] {
			return
		}
		kind := AuditUnboundCapture
		detail := fmt.Sprintf("%s is read without a declaration or assignment", name)
		if a.declared[name] {
			kind = AuditUninitializedCapture
			detail = fmt.Sprintf("%s is read without an initializer", name)
		}
		key := kind + ":" + name
		if a.warned[key] {
			return
		}
		a.warned[key] = true
		a.add(kind, detail)
		return
	}
	if a.bound[name] || a.scope.has(name) || knownGlobalNames[name] || isReservedWord(name) {
		return
	}
	if !validIdent(name) {
		return
	}
	key := "free:" + name
	if a.warned[key] {
		return
	}
	a.warned[key] = true
	a.add(AuditFreeIdentifier, fmt.Sprintf("unresolved identifier %q", name))
}

// scanRaw inspects opaque raw expression/statement text. It skips strings and
// comments, ignores property names after a dot, and is deliberately
// conservative for plain identifiers (only internal/register-like names are
// reported as free). Capture/lex cells are checked for initialization using
// simple `name =` assignment detection.
func (a *auditAnalyzer) scanRaw(text string, state map[string]bool) {
	a.rawDepth++
	defer func() { a.rawDepth-- }()
	scanRawTokens(text, func(tok string, prev, next byte, assignment bool) {
		if prev == '.' {
			return
		}
		if isCaptureName(tok) {
			if assignment {
				state[tok] = true
				return
			}
			a.readIdentifier(tok, state)
			return
		}
		if !isRawFreeCandidate(tok) {
			return
		}
		if assignment {
			return
		}
		a.readIdentifier(tok, state)
	})
}

func isRawFreeCandidate(tok string) bool {
	if tok == "" {
		return false
	}
	if tok[0] == '$' {
		return true
	}
	if len(tok) >= 2 && (tok[0] == 'v' || tok[0] == 'a') {
		allDigits := true
		for i := 1; i < len(tok); i++ {
			if tok[i] < '0' || tok[i] > '9' {
				allDigits = false
				break
			}
		}
		return allDigits
	}
	return false
}

// scanRawTokens tokenizes opaque source text while skipping comments and
// quoted strings. prev is the previous non-space byte (or 0), next is the next
// non-space byte after the token, and assignment reports a simple single '='
// immediately following the token.
func scanRawTokens(text string, visit func(tok string, prev, next byte, assignment bool)) {
	i := 0
	for i < len(text) {
		c := text[i]
		switch {
		case c == ' ' || c == '\t' || c == '\r' || c == '\n':
			i++
			continue
		case c == '/' && i+1 < len(text) && text[i+1] == '/':
			i += 2
			for i < len(text) && text[i] != '\n' {
				i++
			}
			continue
		case c == '/' && i+1 < len(text) && text[i+1] == '*':
			i += 2
			for i+1 < len(text) && !(text[i] == '*' && text[i+1] == '/') {
				i++
			}
			i += 2
			continue
		case c == '\'' || c == '"' || c == '`':
			q := c
			i++
			for i < len(text) {
				if text[i] == '\\' {
					i += 2
					continue
				}
				if text[i] == q {
					i++
					break
				}
				i++
			}
			continue
		}
		if !isIdentByte(c) {
			i++
			continue
		}
		start := i
		for i < len(text) && isIdentByte(text[i]) {
			i++
		}
		tok := text[start:i]
		if tok[0] >= '0' && tok[0] <= '9' {
			continue
		}
		prev := byte(0)
		for j := start - 1; j >= 0; j-- {
			if text[j] != ' ' && text[j] != '\t' && text[j] != '\r' && text[j] != '\n' {
				prev = text[j]
				break
			}
		}
		j := i
		for j < len(text) && (text[j] == ' ' || text[j] == '\t' || text[j] == '\r' || text[j] == '\n') {
			j++
		}
		next := byte(0)
		if j < len(text) {
			next = text[j]
		}
		assignment := false
		if next == '=' {
			after := byte(0)
			if j+1 < len(text) {
				after = text[j+1]
			}
			assignment = after != '=' && after != '>'
		}
		visit(tok, prev, next, assignment)
	}
}

func isIdentByte(c byte) bool {
	return c == '_' || c == '$' || c >= 'a' && c <= 'z' || c >= 'A' && c <= 'Z' || c >= '0' && c <= '9'
}

// auditRenderedText validates a rendered method whose AST is unavailable (the
// ArkUI build method is emitted directly from the page plan). It only checks
// explicit decompiler markers and capture/lex initialization in line order.
func (s *auditSession) auditRenderedText(method, text string) {
	s.auditRenderedTextAt(method, text, 1)
}

// auditRenderedTextAt is auditRenderedText with the 1-based output line where
// text starts, so rendered-only diagnostics carry real file line numbers.
func (s *auditSession) auditRenderedTextAt(method, text string, baseLine int) {
	if s == nil || text == "" {
		return
	}
	if baseLine <= 0 {
		baseLine = 1
	}
	s.scanRenderedTextAt(method, text, baseLine)
	labels := map[string]bool{}
	type gotoRef struct {
		name string
		line int
	}
	var gotos []gotoRef
	type marker struct {
		line         int
		text         string
		unsupported  bool
		unknown      bool
		unstructured bool
	}
	var markers []marker
	declared := map[string]bool{}
	initialized := map[string]bool{}
	warned := map[string]bool{}
	lines := strings.Split(text, "\n")
	for i, line := range lines {
		lineNo := baseLine + i
		trim := strings.TrimSpace(line)
		if strings.HasPrefix(trim, "// unsupported ") {
			markers = append(markers, marker{line: lineNo, text: trim, unsupported: true})
			continue
		}
		if strings.HasPrefix(trim, "// unknown opcode ") {
			markers = append(markers, marker{line: lineNo, text: trim, unknown: true})
			continue
		}
		if strings.HasPrefix(strings.ToLower(trim), "// unstructured") {
			markers = append(markers, marker{line: lineNo, text: trim, unstructured: true})
			continue
		}
		if after, ok := strings.CutPrefix(trim, "goto "); ok {
			name := strings.TrimSuffix(strings.TrimSpace(after), ";")
			if name != "" {
				gotos = append(gotos, gotoRef{name: name, line: lineNo})
			}
		}
		if idx := strings.Index(trim, ":"); idx > 0 {
			name := strings.TrimSpace(trim[:idx])
			if isIdentByte(name[0]) && validIdent(name) && !strings.ContainsAny(name, "()=.") {
				labels[name] = true
			}
		}
		isLet := strings.HasPrefix(trim, "let ")
		scanRawTokens(line, func(tok string, prev, next byte, assignment bool) {
			if prev == '.' || !isCaptureName(tok) {
				return
			}
			if isLet {
				declared[tok] = true
				if assignment {
					initialized[tok] = true
				}
				return
			}
			if assignment {
				initialized[tok] = true
				return
			}
			if initialized[tok] || warned[tok] {
				return
			}
			warned[tok] = true
			if declared[tok] {
				s.addAtOrigin(method, lineNo, AuditUninitializedCapture, fmt.Sprintf("%s is read without an initializer (rendered text)", tok), auditOriginRendered)
			} else {
				s.addAtOrigin(method, lineNo, AuditUnboundCapture, fmt.Sprintf("%s is read without a declaration or assignment (rendered text)", tok), auditOriginRendered)
			}
		})
	}
	for _, m := range markers {
		switch {
		case m.unsupported:
			s.addAtOrigin(method, m.line, AuditUnsupportedOpcode, m.text, auditOriginRendered)
		case m.unknown:
			s.addAtOrigin(method, m.line, AuditUnknownOpcode, m.text, auditOriginRendered)
		case m.unstructured:
			s.addAtOrigin(method, m.line, AuditUnstructuredControlFlow, m.text, auditOriginRendered)
		}
	}
	missing := map[string]bool{}
	for _, target := range gotos {
		if labels[target.name] || missing[target.name] {
			continue
		}
		missing[target.name] = true
		s.addAtOrigin(method, target.line, AuditUnresolvedLabel, fmt.Sprintf("goto %s has no matching label", target.name), auditOriginRendered)
	}
}
