package decomp

import (
	"fmt"
	"maps"
	"path"
	"runtime"
	"sort"
	"strings"
	"sync"

	"github.com/elnx/abdec/internal/abc"
)

// SourceFile is one generated source file.
type SourceFile struct {
	Path    string
	Content []byte
}

// NativeImport describes an import whose request is a native shared library.
type NativeImport struct {
	Local     string   `json:"local"`
	Import    string   `json:"import,omitempty"`
	Request   string   `json:"request"`
	Namespace bool     `json:"namespace,omitempty"`
	Used      []string `json:"used,omitempty"`
}

// BuildStats summarizes one ABC decompilation.
type BuildStats struct {
	Classes       int
	Methods       int
	Files         int
	NativeImports []NativeImport
	// UnsupportedComments and UnknownOpcodeComments count decompiler
	// diagnostics in the generated source. They are distinct from ordinary
	// source strings that happen to contain the word "unsupported".
	UnsupportedComments   int
	UnknownOpcodeComments int
	// IRMethods counts methods produced by the value-IR backend. It is the
	// migration coverage signal; unsupported methods still use the legacy
	// emitter. FallbackReasons breaks the remaining rendered methods down by
	// the deterministic reason their IR support check declined them.
	IRMethods       int
	FallbackReasons map[string]int
	// AuditWarningCounts is the complete validation tally for the generated
	// source. AuditWarnings holds a bounded, deterministic sample of details.
	AuditWarningCounts AuditWarningCounts
	AuditWarnings      []AuditWarning
	// AuditSummary holds complete top-offender and per-file confidence
	// summaries derived from every warning before detail quotas apply.
	AuditSummary *AuditSummary
}

type sourceGroup struct {
	path    string
	classes []*abc.Class
}

type methodEntry struct {
	res     *Result
	err     error
	types   *methodTypes
	rewrite *bodyRewrite
	closure *closureGraph

	normMu       sync.Mutex
	normReady    bool
	normStmts    []Stmt
	boundSet     map[string]bool
	boundRewrite *bodyRewrite
	refSet       map[string]bool
	refReady     bool
	rawSet       map[string]bool
	rawReady     bool
	declSet      map[string]bool
	declReady    bool

	capturedReady bool
	capturedOwn   map[string]bool
	capturedGraph map[string]bool
}

// normalizedStmts returns the source-level statement view of the cached result,
// caching it until a post pass replaces the entry's statements, rewrite or
// inferred types. The tree is treated as read-only by callers and reused across
// field recovery, constructor analysis and rendering.
func (e *methodEntry) normalizedStmts(f *abc.File, m *abc.Method, cache *methodCache) []Stmt {
	if e == nil || e.res == nil {
		return nil
	}
	w := cachedBodyRewrite(m, e)
	e.normMu.Lock()
	defer e.normMu.Unlock()
	if !e.normReady {
		e.normStmts = normalizeMethodStmts(f, m, cache, e, w)
		e.normReady = true
	}
	return e.normStmts
}

func (e *methodEntry) invalidateNormalized() {
	if e == nil {
		return
	}
	e.normMu.Lock()
	e.normReady = false
	e.normStmts = nil
	e.boundSet = nil
	e.boundRewrite = nil
	e.refSet = nil
	e.refReady = false
	e.rawSet = nil
	e.rawReady = false
	e.declSet = nil
	e.declReady = false
	e.normMu.Unlock()
}

// invalidateDerived drops normalized and bound-name caches while preserving
// the incrementally updated reference/raw/declaration sets. It is used after
// a lambda argument replacement, where those sets already reflect the new tree.
func (e *methodEntry) invalidateDerived() {
	if e == nil {
		return
	}
	e.normMu.Lock()
	e.normReady = false
	e.normStmts = nil
	e.boundSet = nil
	e.boundRewrite = nil
	e.normMu.Unlock()
}

// boundNames returns the cached set of names bound in the entry's current
// statement tree. Callers must treat the returned map as read-only.
func (e *methodEntry) boundNames(f *abc.File, m *abc.Method) map[string]bool {
	if e == nil || e.res == nil {
		return map[string]bool{}
	}
	cachedBodyRewrite(m, e)
	e.normMu.Lock()
	defer e.normMu.Unlock()
	if e.boundSet == nil || e.boundRewrite != e.rewrite {
		e.boundSet = methodBoundNames(f, m, e, e.res.Stmts)
		e.boundRewrite = e.rewrite
	}
	return e.boundSet
}

// refNames returns the cached referenced-name set for the current tree.
// The set is updated incrementally when a lambda argument is replaced.
func (e *methodEntry) refNames() map[string]bool {
	if e == nil || e.res == nil {
		return map[string]bool{}
	}
	e.normMu.Lock()
	defer e.normMu.Unlock()
	if !e.refReady {
		e.refSet = referencedNames(e.res.Stmts)
		e.refReady = true
	}
	return e.refSet
}

// rawNames returns the cached raw-text identifier set for the current tree.
func (e *methodEntry) rawNames() map[string]bool {
	if e == nil || e.res == nil {
		return map[string]bool{}
	}
	e.normMu.Lock()
	defer e.normMu.Unlock()
	if !e.rawReady {
		e.rawSet = rawIdentRefs(e.res.Stmts)
		e.rawReady = true
	}
	return e.rawSet
}

// bodyIdentSet returns the identifier read/declaration set used by parameter
// recovery. The declaration portion is stable across expression rewrites.
func (e *methodEntry) bodyIdentSet() map[string]bool {
	if e == nil || e.res == nil {
		return map[string]bool{}
	}
	e.normMu.Lock()
	defer e.normMu.Unlock()
	if !e.refReady {
		e.refSet = referencedNames(e.res.Stmts)
		e.refReady = true
	}
	if !e.declReady {
		e.declSet = map[string]bool{}
		forEachStmt(e.res.Stmts, func(s Stmt) {
			switch x := s.(type) {
			case *Let:
				if x.Name != "" {
					e.declSet[x.Name] = true
				}
			case *ForOf:
				if x.Decl != "" {
					e.declSet[x.Decl] = true
				}
			case *Try:
				for _, c := range x.Catches {
					if c.Param != "" {
						e.declSet[c.Param] = true
					}
				}
			}
		})
		e.declReady = true
	}
	out := make(map[string]bool, len(e.refSet)+len(e.declSet))
	maps.Copy(out, e.refSet)
	for n := range e.declSet {
		out[n] = true
	}
	return out
}

// applyInlineUpdates updates the incremental name sets after replacing one
// lambda argument variable with arrow. It must be called before e.res.Stmts is
// swapped so the cached sets only reflect changes that occurred in the tree.
func (e *methodEntry) applyInlineUpdates(removed string, arrow Expr) {
	if e == nil || e.res == nil {
		return
	}
	e.normMu.Lock()
	defer e.normMu.Unlock()
	if e.refReady {
		delete(e.refSet, removed)
		for n := range referencedNames([]Stmt{&ExprStmt{Value: arrow}}) {
			e.refSet[n] = true
		}
	}
	if e.rawReady {
		for n := range rawIdentRefs([]Stmt{&ExprStmt{Value: arrow}}) {
			e.rawSet[n] = true
		}
	}
}

func (e *methodEntry) capturedSets(f *abc.File, m *abc.Method) (map[string]bool, map[string]bool) {
	if e == nil || m == nil {
		return nil, nil
	}
	e.normMu.Lock()
	defer e.normMu.Unlock()
	if !e.capturedReady {
		if e.closure != nil {
			e.capturedOwn = e.closure.capturedNames(m.ID)
		}
		if g := methodClosureGraph(f, m); g != nil {
			e.capturedGraph = g.capturedNames(m.ID)
		}
		e.capturedReady = true
	}
	return e.capturedOwn, e.capturedGraph
}

type methodCache struct {
	mu           sync.Mutex
	m            map[*abc.Method]*methodEntry
	inlined      map[*abc.Method]bool
	inlineParent map[*abc.Method]*abc.Method
	// Module-layout caches are only touched by a group's single prep/render
	// goroutine after prewarming, so they need no lock.
	layoutRefs   map[*abc.Class]map[uint32]map[uint32]bool
	layouts      map[layoutCacheKey]moduleLayout
	groupGlobals map[*abc.Class]map[string]bool
	classHier    map[*abc.Class]*classHierarchy
	// Line tracking for the group's output builder: rendering appends to one
	// builder, so counting only the new suffix keeps line-number lookup linear
	// instead of rescanning the whole accumulated file for every method.
	trackBuilder *strings.Builder
	trackLen     int
	trackLines   int
	// nestedPlan holds closure-conversion plans for nested class groups,
	// keyed by every method of the class group. nestedDone marks module
	// records already scanned by the nested-class pass.
	nestedPlan map[*abc.Method]*nestedClassCapturePlan
	nestedDone map[*abc.Class]bool
	// audit is attached to one group build after prewarming. Rendering for a
	// group is single-threaded, so the session needs no lock.
	audit *auditSession
	// Enum recovery scans bytecode and is shared by every class-group view of
	// a module record. The locks cover concurrent post-pass use during
	// prewarming and rendering.
	enumMu      sync.Mutex
	enumDecls   map[*abc.Method]moduleEnumResult
	enumMembers map[*abc.Class]map[string]map[string]bool
	// fieldPlans holds the recovered class field plan for classes rendered in
	// this group, used to widen return inference during rendering.
	fieldPlans       map[*abc.Class]*classFieldPlan
	methodFieldPlans map[*abc.Method]*classFieldPlan
	fieldTypeCache   map[*classFieldPlan]map[string]string
	arkuiBodies      map[*abc.Method]*arkuiBuilderBody
}

func newMethodCache() *methodCache {
	return &methodCache{m: map[*abc.Method]*methodEntry{}}
}

func (c *methodCache) startLineTracking(b *strings.Builder) {
	if c == nil {
		return
	}
	c.trackBuilder = b
	c.trackLen = 0
	c.trackLines = 0
}

// lineNumber returns the 1-based line at the end of b. When b is the tracked
// append-only group builder only the newly appended suffix is scanned.
func (c *methodCache) lineNumber(b *strings.Builder) int {
	if c != nil && c.trackBuilder == b {
		s := b.String()
		if len(s) >= c.trackLen {
			c.trackLines += strings.Count(s[c.trackLen:], "\n")
			c.trackLen = len(s)
			return c.trackLines + 1
		}
	}
	return strings.Count(b.String(), "\n") + 1
}

func methodEntryFor(f *abc.File, m *abc.Method) *methodEntry {
	r, err := methodForCache(f, m)
	e := &methodEntry{res: r, err: err, closure: methodClosureGraph(f, m)}
	if r != nil {
		mt := inferMethodTypes(f, m, r.Stmts, r.Decls)
		e.types = &mt
		w := planBodyRewriteEntry(m, r, e.closure, e)
		e.rewrite = &w
	}
	return e
}

func (c *methodCache) get(f *abc.File, m *abc.Method) *methodEntry {
	c.mu.Lock()
	if e, ok := c.m[m]; ok {
		c.mu.Unlock()
		return e
	}
	c.mu.Unlock()
	e := methodEntryFor(f, m)
	c.mu.Lock()
	if old, ok := c.m[m]; ok {
		c.mu.Unlock()
		return old
	}
	c.m[m] = e
	c.mu.Unlock()
	return e
}

// methodTypesForEntry returns the cached signature/types for m, computing them
// on demand for unit tests that insert a manual Result into the cache.
func methodTypesForEntry(f *abc.File, m *abc.Method, e *methodEntry) methodTypes {
	if e == nil || e.res == nil {
		return methodTypes{}
	}
	if e.types != nil {
		return *e.types
	}
	return inferMethodTypes(f, m, e.res.Stmts, e.res.Decls)
}

// cachedBodyRewrite returns the source-level rewrite for m, computing it on
// demand for tests that insert a manual Result into the cache.
func cachedBodyRewrite(m *abc.Method, e *methodEntry) bodyRewrite {
	if e == nil || e.res == nil {
		return bodyRewrite{skipArg: -1}
	}
	if e.rewrite != nil {
		return *e.rewrite
	}
	w := planBodyRewriteEntry(m, e.res, e.closure, e)
	e.rewrite = &w
	return w
}

// prewarmMethods decompiles a group's methods with a bounded per-group worker
// pool. Rendering then reads the cache, so each method is decompiled once.
// Each group gets its own workers instead of a process-wide semaphore: a large
// group can then use every core without blocking or starving other groups, and
// waiting on a class-wide single-flight graph never occupies a shared slot.
func prewarmMethods(f *abc.File, classes []*abc.Class, cache *methodCache, workers int) {
	var methods []*abc.Method
	for _, c := range classes {
		for _, m := range c.Methods {
			if m.Code != nil {
				methods = append(methods, m)
			}
		}
	}
	if len(methods) <= 4 || workers <= 1 {
		for _, m := range methods {
			cache.get(f, m)
		}
		return
	}
	if workers > len(methods) {
		workers = len(methods)
	}
	// No other goroutine touches this group's cache during prewarming, so
	// workers build entries independently and the caller publishes them in one
	// batch instead of serializing every method on cache.mu.
	entries := make([]*methodEntry, len(methods))
	jobs := make(chan int)
	var wg sync.WaitGroup
	for range workers {
		wg.Go(func() {
			for i := range jobs {
				entries[i] = methodEntryFor(f, methods[i])
			}
		})
	}
	for i := range methods {
		jobs <- i
	}
	close(jobs)
	wg.Wait()
	cache.mu.Lock()
	for i, m := range methods {
		if _, ok := cache.m[m]; !ok {
			cache.m[m] = entries[i]
		}
	}
	cache.mu.Unlock()
}

type groupBuild struct {
	file                  SourceFile
	classes               int
	methods               int
	irMethods             int
	native                []NativeImport
	imports               []abc.ModuleImport
	exports               []abc.ModuleExport
	warnings              []string
	unsupportedComments   int
	unknownOpcodeComments int
	auditWarnings         []AuditWarning
	auditCounts           AuditWarningCounts
	auditSummary          *auditSummaryState
	fallbackReasons       map[string]int
}

// addMethodResult counts one rendered method as IR or records its fallback
// reason. An empty reason on a legacy result is reported as "legacy" so the
// breakdown always sums to methods - irMethods.
func (st *groupBuild) addMethodResult(e *methodEntry) {
	if e != nil && e.res != nil && e.res.IR {
		st.irMethods++
		return
	}
	reason := "legacy"
	if e != nil {
		switch {
		case e.err != nil:
			reason = "decompile error"
		case e.res != nil && e.res.FallbackReason != "":
			reason = e.res.FallbackReason
		}
	}
	st.addFallbackReason(reason)
}

func (st *groupBuild) addFallbackReason(reason string) {
	if st == nil {
		return
	}
	if reason == "" {
		reason = "legacy"
	}
	if st.fallbackReasons == nil {
		st.fallbackReasons = map[string]int{}
	}
	st.fallbackReasons[reason]++
}

// BuildProject groups records by their SOURCE_FILE tag and renders one ArkTS
// source file per original source path. Work is parallelized across source
// files; each method is decompiled at most once per group.
func BuildProject(f *abc.File, abcName, defaultModule string) ([]SourceFile, BuildStats, []string) {
	return BuildProjectWithWorkers(f, abcName, defaultModule, runtime.GOMAXPROCS(0))
}

// BuildProjectWithWorkers is BuildProject with an explicit worker count.
func BuildProjectWithWorkers(f *abc.File, abcName, defaultModule string, workers int) ([]SourceFile, BuildStats, []string) {
	if f != nil {
		defer cleanupDecompCaches(f)
	}
	groups := map[string]*sourceGroup{}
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
			g = &sourceGroup{path: p}
			groups[p] = g
		}
		g.classes = append(g.classes, c)
	}
	paths := make([]string, 0, len(groups))
	for p := range groups {
		paths = append(paths, p)
	}
	sort.Strings(paths)
	results := make([]groupBuild, len(paths))
	if workers < 1 {
		workers = 1
	}
	if workers > len(paths) {
		workers = len(paths)
	}
	if workers > 0 {
		// Dispatch the largest source groups first so giant module records
		// overlap with the many small files instead of becoming a tail. Results
		// stay indexed by sorted path, so output order is unchanged.
		work := make([]int64, len(paths))
		for i, p := range paths {
			for _, c := range groups[p].classes {
				for _, m := range c.Methods {
					if m != nil && m.Code != nil {
						work[i] += int64(len(m.Code.Bytes)) + 64
					}
				}
			}
		}
		order := make([]int, len(paths))
		for i := range order {
			order[i] = i
		}
		sort.SliceStable(order, func(i, j int) bool {
			a, b := order[i], order[j]
			if work[a] != work[b] {
				return work[a] > work[b]
			}
			return a < b
		})
		jobs := make(chan int)
		var wg sync.WaitGroup
		for range workers {
			wg.Go(func() {
				for i := range jobs {
					results[i] = safeBuildGroup(f, groups[paths[i]], abcName, workers)
				}
			})
		}
		for _, i := range order {
			jobs <- i
		}
		close(jobs)
		wg.Wait()
	}
	var stats BuildStats
	var warnings []string
	auditSamples := make([][]AuditWarning, 0, len(results))
	auditSummary := newAuditSummaryBuilder()
	out := make([]SourceFile, 0, len(paths))
	for i := range results {
		r := &results[i]
		stats.Classes += r.classes
		stats.Methods += r.methods
		stats.IRMethods += r.irMethods
		for reason, n := range r.fallbackReasons {
			if stats.FallbackReasons == nil {
				stats.FallbackReasons = map[string]int{}
			}
			stats.FallbackReasons[reason] += n
		}
		stats.Files++
		stats.UnsupportedComments += r.unsupportedComments
		stats.UnknownOpcodeComments += r.unknownOpcodeComments
		stats.AuditWarningCounts.merge(r.auditCounts)
		if len(r.auditWarnings) > 0 {
			auditSamples = append(auditSamples, r.auditWarnings)
		}
		auditSummary.addFile(paths[i], r.methods, r.irMethods, r.auditCounts, r.auditSummary)
		stats.NativeImports = appendUniqueImports(stats.NativeImports, r.native)
		warnings = append(warnings, r.warnings...)
		out = append(out, r.file)
	}
	stats.AuditWarnings = selectAuditWarnings(auditSamples)
	stats.AuditSummary = auditSummary.build()
	return out, stats, warnings
}

func safeBuildGroup(f *abc.File, g *sourceGroup, abcName string, workers int) (out groupBuild) {
	defer func() {
		if r := recover(); r != nil {
			out.warnings = append(out.warnings, fmt.Sprintf("%s: build panic: %v", g.path, r))
			out.file = SourceFile{Path: g.path}
		}
	}()
	return buildGroup(f, g, abcName, workers)
}

func buildGroup(f *abc.File, g *sourceGroup, abcName string, workers int) groupBuild {
	sort.Slice(g.classes, func(i, j int) bool { return g.classes[i].ID < g.classes[j].ID })
	cache := newMethodCache()
	defer cleanupGroupCaches(g.classes)
	// Build each class closure graph once before prewarming so workers do not
	// serialize behind a shared single-flight scan.
	for _, c := range g.classes {
		groupClosureGraph(f, c)
	}
	prewarmMethods(f, g.classes, cache, workers)
	// Closure-convert nested class captures while the defining method still
	// carries its own lexical bindings. Lambda inlining may drop an otherwise
	// unreferenced parameter that only a nested class reads, so binding the
	// captured value at the constructor call site first keeps it live.
	prepareNestedClassCaptures(f, g.classes, cache)
	prepareGroupRendering(f, g.classes, cache)
	// Run again after inlining for class groups whose instantiation sites only
	// became visible in the caller once a lambda body was copied into it.
	clear(cache.nestedDone)
	prepareNestedClassCaptures(f, g.classes, cache)
	nativeImports := collectNativeImports(f, g.classes)
	imports, exports := collectModuleData(f, g.classes)
	cache.audit = newAuditSession(g.path, newAuditScope(f, g.classes, imports, nativeImports))
	for _, c := range g.classes {
		for m, name := range classMethodNamesCached(f, c).byPtr {
			cache.audit.setMethodName(m, name)
		}
	}
	var body strings.Builder
	cache.startLineTracking(&body)
	seen := map[string]int{}
	exportedLocals := moduleLocalExportNames(exports)
	inlineExports := map[string]bool{}
	st := groupBuild{native: nativeImports, imports: imports, exports: exports}
	for _, c := range g.classes {
		if len(c.Methods) == 0 && len(c.Fields) == 0 {
			continue
		}
		renderModuleRecord(&body, f, c, seen, cache, &st, exportedLocals, inlineExports)
	}
	// Module initializers become top-level functions.
	mainCount := 0
	for _, c := range g.classes {
		for _, m := range c.Methods {
			if m.Name != "func_main_0" || m.Code == nil {
				continue
			}
			if arkuiSuppressModuleMain(f, c, cache) || suppressModuleMainExtra(f, c, cache) {
				continue
			}
			mainCount++
			name := "$moduleMain"
			if mainCount > 1 {
				name = fmt.Sprintf("$moduleMain%d", mainCount)
			}
			st.methods++
			st.addMethodResult(cache.get(f, m))
			async := ""
			if methodHasAwait(f, m, cache) {
				async = "async "
			}
			mt := methodTypesForEntry(f, m, cache.get(f, m))
			ret := methodReturnAnnotation(f, m, cache, mt)
			rewrite := cachedBodyRewrite(m, cache.get(f, m))
			cache.audit.setMethodName(m, name)
			fmt.Fprintf(&body, "%sfunction %s(%s): %s {\n", async, name, rewrite.paramList(), ret)
			renderMethodBodyWithRewrite(&body, f, m, cache, nil, rewrite)
			body.WriteString("}\n\n")
		}
	}
	var b strings.Builder
	fmt.Fprintf(&b, "// Decompiled by abdec from %s (abc %s)\n", abcName, f.Header.VersionString())
	fmt.Fprintf(&b, "// Original source: %s\n", g.path)
	b.WriteString("// Best-effort reconstruction; the output is not guaranteed to compile.\n")
	if len(nativeImports) > 0 {
		b.WriteString("//\n// Native modules imported by this file are kept as real imports below.\n")
		b.WriteString("// Their implementations live in the linked .so files and are not part of the ABC.\n")
	}
	b.WriteByte('\n')
	importLines := renderModuleImportLines(g.path, imports)
	for _, line := range importLines {
		b.WriteString(line)
		b.WriteByte('\n')
	}
	if len(importLines) > 0 {
		b.WriteByte('\n')
	}
	for _, imp := range nativeImports {
		if len(imp.Used) > 0 {
			fmt.Fprintf(&b, "// NAPI native module: %s (used: %s)\n", imp.Request, strings.Join(imp.Used, ", "))
		} else {
			fmt.Fprintf(&b, "// NAPI native module: %s\n", imp.Request)
		}
		switch {
		case imp.Namespace:
			fmt.Fprintf(&b, "import * as %s from '%s';\n", imp.Local, imp.Request)
		case imp.Import == "" || imp.Import == "default":
			fmt.Fprintf(&b, "import %s from '%s';\n", imp.Local, imp.Request)
		case imp.Import == imp.Local:
			fmt.Fprintf(&b, "import { %s } from '%s';\n", imp.Local, imp.Request)
		default:
			fmt.Fprintf(&b, "import { %s as %s } from '%s';\n", imp.Import, imp.Local, imp.Request)
		}
	}
	if len(nativeImports) > 0 {
		b.WriteByte('\n')
	}
	b.WriteString(renderModuleVars(f, g.classes, cache))
	bodyLineOffset := strings.Count(b.String(), "\n")
	b.WriteString(body.String())
	for _, line := range renderModuleExportLines(g.path, stripInlineModuleExports(exports, inlineExports)) {
		b.WriteString(line)
		b.WriteByte('\n')
	}
	st.unsupportedComments, st.unknownOpcodeComments = countGeneratedDiagnostics(body.String())
	if cache.audit != nil {
		st.auditWarnings, st.auditCounts = cache.audit.result()
		st.auditSummary = cache.audit.summarySnapshot()
		offsetAuditWarningLines(st.auditWarnings, bodyLineOffset)
		offsetAuditSummaryIndicatorLines(st.auditSummary, bodyLineOffset)
		if st.unsupportedComments > st.auditCounts.UnsupportedOpcode {
			st.auditCounts.UnsupportedOpcode = st.unsupportedComments
		}
		if st.unknownOpcodeComments > st.auditCounts.UnknownOpcode {
			st.auditCounts.UnknownOpcode = st.unknownOpcodeComments
		}
	}
	st.file = SourceFile{Path: g.path, Content: []byte(strings.TrimRight(b.String(), "\n") + "\n")}
	return st
}

// countGeneratedDiagnostics counts decompiler fallback comments in generated
// source. Matching the comment prefix avoids classifying ordinary application
// strings or identifiers that contain the word "unsupported".
func countGeneratedDiagnostics(text string) (unsupported, unknownOpcode int) {
	return strings.Count(text, "// unsupported "), strings.Count(text, "// unknown opcode ")
}

// collectModuleData gathers the regular (non-native) imports and module
// exports of a source group's records. Classes in one source file usually
// share a module record, so the result is deduplicated across classes.
func collectModuleData(f *abc.File, classes []*abc.Class) ([]abc.ModuleImport, []abc.ModuleExport) {
	var imports []abc.ModuleImport
	var exports []abc.ModuleExport
	for _, c := range classes {
		md := f.ModuleDataForClass(c)
		if md == nil {
			continue
		}
		imports = appendUniqueModuleImports(imports, regularModuleImports(md))
		exports = appendUniqueModuleExports(exports, md.Exports)
	}
	return imports, exports
}

// regularModuleImports filters out imports of native shared libraries, which
// are rendered with the NAPI comments emitted by collectNativeImports.
func regularModuleImports(md *abc.ModuleData) []abc.ModuleImport {
	if md == nil {
		return nil
	}
	out := make([]abc.ModuleImport, 0, len(md.Imports))
	for _, imp := range md.Imports {
		if isNativeRequest(imp.Request) {
			continue
		}
		out = append(out, imp)
	}
	return out
}

func isNativeRequest(request string) bool {
	low := strings.ToLower(request)
	return strings.HasSuffix(low, ".so") || strings.HasSuffix(low, ".dylib") || strings.HasSuffix(low, ".dll")
}

func appendUniqueModuleImports(dst, src []abc.ModuleImport) []abc.ModuleImport {
	seen := make(map[string]bool, len(dst)+len(src))
	for _, imp := range dst {
		seen[moduleImportLine(imp)] = true
	}
	for _, imp := range src {
		line := moduleImportLine(imp)
		if line == "" || seen[line] {
			continue
		}
		seen[line] = true
		dst = append(dst, imp)
	}
	return dst
}

func appendUniqueModuleExports(dst, src []abc.ModuleExport) []abc.ModuleExport {
	seen := make(map[string]bool, len(dst)+len(src))
	for _, ex := range dst {
		seen[moduleExportLine(ex)] = true
	}
	for _, ex := range src {
		line := moduleExportLine(ex)
		if line == "" || seen[line] {
			continue
		}
		seen[line] = true
		dst = append(dst, ex)
	}
	return dst
}

// moduleImportLine renders one module-record import. It returns "" when the
// record has no usable local name.
func moduleImportLine(imp abc.ModuleImport) string {
	if imp.LocalName == "" {
		return ""
	}
	switch {
	case imp.Namespace:
		return fmt.Sprintf("import * as %s from '%s';", imp.LocalName, imp.Request)
	case imp.ImportName == "" || imp.ImportName == "default":
		return fmt.Sprintf("import %s from '%s';", imp.LocalName, imp.Request)
	case imp.ImportName == imp.LocalName:
		return fmt.Sprintf("import { %s } from '%s';", imp.LocalName, imp.Request)
	default:
		return fmt.Sprintf("import { %s as %s } from '%s';", imp.ImportName, imp.LocalName, imp.Request)
	}
}

// moduleExportLine renders one module-record export (local, indirect or star).
// It returns "" when the record lacks the names needed for a statement.
func moduleExportLine(ex abc.ModuleExport) string {
	switch ex.Kind {
	case "star":
		if ex.Request == "" {
			return ""
		}
		return fmt.Sprintf("export * from '%s';", ex.Request)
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
		if ex.ExportName == "" || ex.ExportName == name {
			return fmt.Sprintf("export { %s } from '%s';", name, ex.Request)
		}
		return fmt.Sprintf("export { %s as %s } from '%s';", name, ex.ExportName, ex.Request)
	default:
		return localExportLine(ex.LocalName, ex.ExportName)
	}
}

func localExportLine(local, exported string) string {
	if local == "" {
		return ""
	}
	if exported == "" || exported == local {
		return fmt.Sprintf("export { %s };", local)
	}
	return fmt.Sprintf("export { %s as %s };", local, exported)
}

func uniqueStrings(in []string) []string {
	if len(in) == 0 {
		return nil
	}
	sort.Strings(in)
	out := in[:0]
	for _, s := range in {
		if len(out) == 0 || out[len(out)-1] != s {
			out = append(out, s)
		}
	}
	return out
}

func appendUniqueImports(dst, src []NativeImport) []NativeImport {
	seen := map[string]int{}
	for i, x := range dst {
		seen[x.Local+"\x00"+x.Request] = i
	}
	for _, x := range src {
		k := x.Local + "\x00" + x.Request
		if i, ok := seen[k]; ok {
			if len(x.Used) > 0 {
				dst[i].Used = uniqueStrings(append(dst[i].Used, x.Used...))
			}
			continue
		}
		seen[k] = len(dst)
		dst = append(dst, x)
	}
	return dst
}

// SourcePath returns the normalized project-relative path for a class's
// SOURCE_FILE tag, using defaultModule when the tag has no module prefix.
// It is the same mapping BuildProject uses for output files.
func SourcePath(c *abc.Class, defaultModule string) string {
	return classSourcePath(c, defaultModule)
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
	raw = strings.Trim(raw, "&")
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
	d := strings.Trim(strings.TrimSuffix(strings.TrimPrefix(desc, "L"), ";"), "&")
	if d == "" || strings.HasPrefix(d, "@") {
		return ""
	}
	parts := strings.Split(d, "/")
	if strings.HasPrefix(d, "pkg_modules/") {
		return d + ".ets"
	}
	for i, p := range parts {
		if p == "src" && i+1 < len(parts) {
			module := ""
			if i >= 1 {
				module = parts[i-1]
			}
			if module == "" || strings.Contains(module, ".") || module == "src" {
				module = "entry"
			}
			return module + "/" + strings.Join(parts[i:], "/") + ".ets"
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

func renderClass(b *strings.Builder, f *abc.File, c *abc.Class, seen map[string]int, cache *methodCache, stats *groupBuild) {
	name := c.Name
	if name == "" || name == "Anonymous" {
		name = fmt.Sprintf("Anonymous%d", c.ID)
	}
	seen[name]++
	if n := seen[name]; n > 1 {
		name = fmt.Sprintf("%s_%d", name, n)
	}
	fmt.Fprintf(b, "// record: %s (0x%x)\n", c.Descriptor, c.ID)
	arkui := arkuiClassInfoFor(f, c)
	arkui = arkuiAugmentClassInfo(f, c, arkui, cache)
	writeModuleClassDecorators(b, f, c)
	writeArkUIDecorators(b, arkui)
	names := classMethodNamesCached(f, c)
	plan := buildArkUIPagePlan(f, c, arkui, names, cache)
	if !(arkui.Struct && arkui.Entry) {
		b.WriteString("export ")
	}
	if c.AccessFlags&accessAbstract != 0 {
		b.WriteString("abstract ")
	}
	b.WriteString(arkuiClassKeyword(arkui))
	b.WriteString(" ")
	b.WriteString(name)
	if !arkui.Struct {
		superName := ""
		if c.SuperID != 0 {
			if super := f.ClassAt(c.SuperID); super != nil && super.Name != "" && super.Name != "Object" {
				superName = super.Name
			}
		} else {
			superName = classSuperclassName(f, c, cache)
		}
		if superName != "" {
			b.WriteString(" extends ")
			b.WriteString(superName)
		}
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

	fieldPlan := buildClassFieldPlan(f, c, cache, names)
	applyModuleFieldDecorators(f, c, fieldPlan)
	if fieldPlan.statePlan != nil && plan != nil && plan.build != nil {
		fieldPlan.statePlan.rewriteArkuiBuildResult(plan.build)
	}
	if plan != nil {
		arkuiRewriteBuilderBodies(plan.builderBodies, fieldPlan.statePlan)
	}
	cache.setClassFieldPlan(c, fieldPlan)
	if cache.audit != nil {
		cache.audit.setClassContext(f, c, cache, fieldPlan)
	}
	renderClassFieldsWithPlan(b, fieldPlan)

	for _, m := range c.Methods {
		mn, ok := names.byPtr[m]
		if !ok {
			continue
		}
		if plan != nil && plan.skip[m] {
			if m == plan.build.InitialRender && plan.build != nil {
				stats.methods++
				stats.addFallbackReason("arkui build")
				var buildBody strings.Builder
				writeArkUIBuildMethod(&buildBody, plan.build.Roots)
				baseLine := cache.lineNumber(b)
				b.WriteString(buildBody.String())
				if cache.audit != nil {
					cache.audit.auditRenderedTextAt("build", buildBody.String(), baseLine)
				}
			}
			continue
		}
		if fieldPlan != nil && fieldPlan.consumed[m] {
			continue
		}
		if skipScaffoldMethodWithPlan(f, c, m, cache, fieldPlan) || skipInlinedMethod(m, cache) {
			continue
		}
		stats.methods++
		e := cache.get(f, m)
		stats.addMethodResult(e)
		rewrite := cachedBodyRewrite(m, e)
		cache.audit.setMethodName(m, mn)
		params := rewrite.paramList()
		ctor := m.IsConstructor() || mn == "constructor"
		if ctor {
			fmt.Fprintf(b, "  %sconstructor(%s) {\n", accessModifier(m.AccessFlags), params)
			if plan != nil && plan.ctorFilter[m] {
				renderMethodBodyWithRewrite(b, f, m, cache, filterArkUIConstructorStmts, rewrite)
			} else {
				renderMethodBodyWithRewrite(b, f, m, cache, nil, rewrite)
			}
			b.WriteString("  }\n\n")
			continue
		}
		mods := methodModifiers(m, methodHasAwait(f, m, cache))
		mt := methodTypesForEntry(f, m, e)
		ret := methodReturnAnnotation(f, m, cache, mt)
		if m.Code == nil && m.AccessFlags&accessAbstract != 0 {
			fmt.Fprintf(b, "  %s%s(%s): %s;\n\n", mods, mn, params, ret)
			continue
		}
		for _, decor := range arkuiMethodDecorators(f, c, mn, plan, m) {
			fmt.Fprintf(b, "  %s\n", decor)
		}
		fmt.Fprintf(b, "  %s%s(%s): %s {\n", mods, mn, params, ret)
		renderMethodBodyWithRewrite(b, f, m, cache, nil, rewrite)
		b.WriteString("  }\n\n")
	}
	b.WriteString("}\n\n")
}

// Access flag bits from the ABC/ArkTS file format. The abc package does not
// export them; only the bits used for rendering modifiers are repeated here.
const (
	accessPrivate   = 0x0002
	accessProtected = 0x0004
	accessStatic    = 0x0008
	accessFinal     = 0x0010 // field cannot be reassigned, i.e. readonly
	accessAbstract  = 0x0400
)

// accessModifier renders explicit non-public accessibility. Public is the
// ArkTS default and is therefore omitted.
func accessModifier(flags uint32) string {
	switch {
	case flags&accessPrivate != 0:
		return "private "
	case flags&accessProtected != 0:
		return "protected "
	}
	return ""
}

func methodModifiers(m *abc.Method, async bool) string {
	var b strings.Builder
	b.WriteString(accessModifier(m.AccessFlags))
	if async {
		b.WriteString("async ")
	}
	// ArkTS compilers emit class methods as static bytecode functions even for
	// source instance methods, so the static flag is not a reliable source
	// modifier here. Do not render it for methods.
	if m.Code == nil && m.AccessFlags&accessAbstract != 0 {
		b.WriteString("abstract ")
	}
	return b.String()
}

// methodHasAwait reports whether the decompiled body of m contains an await.
func methodHasAwait(f *abc.File, m *abc.Method, cache *methodCache) bool {
	if m.Code == nil {
		return false
	}
	e := cache.get(f, m)
	if e.err != nil || e.res == nil {
		return false
	}
	return stmtsHaveAwait(e.res.Stmts)
}

func fieldModifiers(flags uint32) string {
	var b strings.Builder
	b.WriteString(accessModifier(flags))
	if flags&accessStatic != 0 {
		b.WriteString("static ")
	}
	if flags&accessFinal != 0 {
		b.WriteString("readonly ")
	}
	return b.String()
}

type fieldInfo struct {
	name  string
	typ   string
	flags uint32
}

func inferFields(f *abc.File, c *abc.Class, cache *methodCache) []fieldInfo {
	skip := map[string]bool{
		"pkgName": true, "isCommonjs": true, "hasTopLevelAwait": true,
		"isSharedModule": true, "scopeNames": true, "moduleRecordIdx": true,
		"moduleRequestPhaseIdx": true, "jsonFileContent": true,
	}
	seen := map[string]bool{}
	var out []fieldInfo
	add := func(name, typ string, flags uint32) {
		if seen[name] || name == "" || strings.HasPrefix(name, "$") || strings.HasPrefix(name, "__") || strings.Contains(name, "@") {
			return
		}
		if skip[name] {
			return
		}
		seen[name] = true
		out = append(out, fieldInfo{name: name, typ: typ, flags: flags})
	}
	for _, fl := range c.Fields {
		add(fl.Name, fl.TypeText, fl.AccessFlags)
	}
	// Recover source fields from this.x assignments in constructors and other
	// methods. Compiler-generated state fields use a leading __. Fields that
	// only appear in code have no access flags to render.
	addInferred := func(name, typ string) { add(name, typ, 0) }
	for _, m := range c.Methods {
		if m.Code == nil {
			continue
		}
		e := cache.get(f, m)
		if e.err != nil || e.res == nil {
			continue
		}
		collectThisFields(e.res.Stmts, addInferred)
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
		case *DoWhile:
			collectThisFields(x.Body, add)
		case *For:
			collectThisFields(x.Init, add)
			collectThisFields(x.Post, add)
			collectThisFields(x.Body, add)
		case *ForOf:
			collectThisFields(x.Body, add)
		case *Switch:
			for _, c := range x.Cases {
				collectThisFields(c.Body, add)
			}
		case *Try:
			collectThisFields(x.Body, add)
			for _, c := range x.Catches {
				collectThisFields(c.Body, add)
			}
			collectThisFields(x.Finally, add)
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

// methodNames maps the methods of one class to the names renderClass emits.
// MethodAt parses a fresh *abc.Method for an entity id, so references cannot
// rely on pointer identity alone: the same definition is also reachable by ID.
type methodNames struct {
	byPtr map[*abc.Method]string
	byID  map[uint32]string
}

// classMethodNames assigns the name renderClass emits for every method
// definition of c. It shares the module layout and duplicate numbering with
// the renderer, so method references resolved through methodRef always match a
// definition of the same class or top-level module scope.
func classMethodNames(c *abc.Class) methodNames {
	return moduleClassMethodNames(c, buildModuleLayout(c, nil))
}

// classMethodNamesCache holds rendered method-name maps for canonical class
// records. Decompilation and rendering resolve the same class's method names
// many times (every method reference, every constructor check, every render),
// and rebuilding the map is O(methods); caching keeps it O(1) per class.
// Synthetic class views are never cached because their pointers can be reused.
var classMethodNamesCache sync.Map // map[*abc.Class]methodNames

func classMethodNamesCached(f *abc.File, c *abc.Class) methodNames {
	if c == nil {
		return classMethodNames(c)
	}
	if f == nil || f.ClassByID[c.ID] != c {
		return classMethodNames(c)
	}
	if v, ok := classMethodNamesCache.Load(c); ok {
		return v.(methodNames)
	}
	names := moduleClassMethodNames(c, classLayoutBase(f, c))
	v, _ := classMethodNamesCache.LoadOrStore(c, names)
	return v.(methodNames)
}

// lookup returns the rendered name of m, whether m is the parsed definition or
// a separate parse of the same method entity.
func (n methodNames) lookup(m *abc.Method) (string, bool) {
	if s, ok := n.byPtr[m]; ok {
		return s, true
	}
	if m.ID != 0 {
		if s, ok := n.byID[m.ID]; ok {
			return s, true
		}
	}
	return "", false
}

// methodNameSkipped reports whether renderClass omits a method definition.
func methodNameSkipped(m *abc.Method) bool {
	return m.Name == "func_main_0" || strings.Contains(m.Name, "static_initializer")
}

// hasIdentRune reports whether s contains a character that can start a
// source-level identifier. Purely numeric or empty compiler suffixes (for
// example "^1" on an anonymous lambda) do not qualify.
// methodSuffixAnonymous reports whether a compiler method-name suffix encodes
// an anonymous lambda counter. The compiler emits hexadecimal counters after
// '^', so letters a-f there are still anonymous names.
func methodSuffixAnonymous(suffix string) bool {
	if strings.HasPrefix(suffix, "^") {
		rest := strings.TrimLeft(suffix, "^")
		if rest == "" {
			return true
		}
		for _, c := range rest {
			if !(c >= '0' && c <= '9' || c >= 'a' && c <= 'f' || c >= 'A' && c <= 'F') {
				return false
			}
		}
		return true
	}
	return !hasIdentRune(suffix)
}

func hasIdentRune(s string) bool {
	for _, c := range s {
		if c == '_' || c == '$' || c >= 'a' && c <= 'z' || c >= 'A' && c <= 'Z' {
			return true
		}
	}
	return false
}

func methodDisplayName(m *abc.Method, used map[string]int) string {
	n := m.Name
	if n == "" {
		return ""
	}
	if strings.Contains(n, "=#") || n == "<ctor>" {
		return "constructor"
	}
	// Strip compiler-generated accessor/lambda prefixes. Compiler names encode
	// the source name after the last '#': "#*#repeatA", "#~@0>#log" and
	// "#~@0>@1*#restart" all end with a usable source identifier. Keep that
	// suffix so definitions and references match the original declaration.
	// Anonymous lambdas end with an empty or purely numeric/^ suffix and get
	// the synthetic $lambda name instead.
	if i := strings.LastIndexByte(n, '#'); i >= 0 {
		rawSuffix := n[i+1:]
		suffix := strings.TrimLeft(rawSuffix, "^")
		switch {
		case !methodSuffixAnonymous(rawSuffix):
			n = rawSuffix
		case strings.Contains(n, "=@") || strings.Contains(n, ">@") || strings.Contains(n, "#*#"):
			n = "$lambda"
		case strings.HasPrefix(rawSuffix, "^") && suffix != "":
			// Anonymous compiler counters are hexadecimal; keep them in the
			// internal namespace so hex letters never collide with locals.
			n = "$" + suffix
		default:
			n = suffix
		}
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

// referencedNames collects the variable names the rendered statements read.
// Raw text is rendered verbatim, so identifiers mentioned there count as reads
// as well.
func referencedNames(stmts []Stmt) map[string]bool {
	names := map[string]bool{}
	collectRaw := func(text string) {
		for _, tok := range identTokens(text) {
			names[tok] = true
		}
	}
	walkBody(stmts, func(e Expr) {
		switch x := e.(type) {
		case *Var:
			names[x.Name] = true
		case *Raw:
			collectRaw(x.Text)
		case *ProtocolExpr:
			collectRaw(exprString(x))
		}
	}, collectRaw)
	return names
}

// dropReceiverAliasStmts removes top-level receiver alias initializers that
// are rendered as this. Nested aliases are not inferred by receiverAliases,
// so only the top-level list is filtered.
func dropReceiverAliasStmts(stmts []Stmt, aliases map[string]bool) []Stmt {
	out := make([]Stmt, 0, len(stmts))
	for _, s := range stmts {
		switch x := s.(type) {
		case *Let:
			if aliases[x.Name] {
				continue
			}
		case *Assign:
			if v, ok := x.Target.(*Var); ok && aliases[v.Name] {
				continue
			}
		}
		out = append(out, s)
	}
	return out
}

func renderMethodBody(b *strings.Builder, f *abc.File, m *abc.Method, cache *methodCache) {
	renderMethodBodyWithFilter(b, f, m, cache, nil)
}

// renderMethodBodyWithFilter is renderMethodBody with an optional statement
// filter applied after source rewrites and casts, used to strip compiler
// constructor scaffolding while keeping user statements.
func renderMethodBodyWithFilter(b *strings.Builder, f *abc.File, m *abc.Method, cache *methodCache, filter func([]Stmt) []Stmt) {
	e := cache.get(f, m)
	renderMethodBodyWithRewrite(b, f, m, cache, filter, cachedBodyRewrite(m, e))
}

// renderMethodBodyWithRewrite renders the method body using a precomputed
// rewrite, so the signature writer and the body renderer agree on whether
// source parameters replaced the synthetic args prologue.
func renderMethodBodyWithRewrite(b *strings.Builder, f *abc.File, m *abc.Method, cache *methodCache, filter func([]Stmt) []Stmt, rewrite bodyRewrite) {
	e := cache.get(f, m)
	if e.err != nil {
		fmt.Fprintf(b, "    // decompilation failed: %v\n", e.err)
		return
	}
	r := e.res
	if r == nil {
		return
	}
	methodLine := cache.lineNumber(b)
	mt := methodTypesForEntry(f, m, e)
	// Source-level adjustments (hidden receiver, debug parameter names) are
	// cached per method as a copy-on-write tree so the cached Result stays
	// pristine and repeated rendering produces identical output.
	stmts := e.normalizedStmts(f, m, cache)
	if filter != nil {
		stmts = filter(stmts)
	}
	if comment := debugSourceComment(m.DebugInfo); comment != "" {
		b.WriteString("    ")
		b.WriteString(comment)
		b.WriteByte('\n')
	}
	// ArkTS passes arguments in the argument registers a0..a(N-1). When the
	// signature renders recovered source parameters, those bindings already
	// exist and no prologue is emitted. Otherwise bind the arguments the
	// rendered body reads to the variadic parameter list. An alias no
	// statement references is dropped: it only documents the arity. The
	// inferred receiver is rendered as this instead of being bound. Decls may
	// already contain some aN names; those are skipped to avoid duplicate
	// lets.
	argNames := map[string]bool{}
	var argBindNames []string
	if m.Code != nil && m.Code.NumArgs > 0 {
		n := int(m.Code.NumArgs)
		for i := range n {
			argNames[argVarName(i)] = true
		}
		if !rewrite.realParams {
			read := referencedNames(stmts)
			var binds []string
			for i := range n {
				orig := argVarName(i)
				if i == rewrite.skipArg {
					continue
				}
				name := orig
				if renamed, ok := rewrite.renames[orig]; ok {
					name = renamed
				}
				if !read[name] {
					continue
				}
				argBindNames = append(argBindNames, name)
				if i < len(mt.Params) && mt.Params[i] != "" {
					binds = append(binds, fmt.Sprintf("%s: %s = args[%d]", name, mt.Params[i], i))
				} else {
					binds = append(binds, fmt.Sprintf("%s = args[%d]", name, i))
				}
			}
			if len(binds) > 0 {
				b.WriteString("    let ")
				b.WriteString(strings.Join(binds, ", "))
				b.WriteString(";\n")
			}
		}
	}
	var locals []string
	for _, d := range r.Decls {
		if !argNames[d] && !rewrite.aliases[d] {
			locals = append(locals, d)
		}
	}
	if len(locals) > 0 {
		b.WriteString("    let ")
		for i, d := range locals {
			if i > 0 {
				b.WriteString(", ")
			}
			b.WriteString(d)
			b.WriteString(": ")
			typ := r.DeclTypes[d]
			if typ == "" {
				typ = "any"
			}
			b.WriteString(typ)
		}
		b.WriteString(";\n")
	}
	if filter == nil && cache != nil {
		if body := arkuiBuilderBodyForRender(f, m, cache); body != nil {
			baseLine := cache.lineNumber(b)
			text := arkuiRenderBuilderBodyText(body.Roots, 2)
			b.WriteString(text)
			if cache.audit != nil {
				cache.audit.auditRenderedTextAt(cache.audit.methodName(m), text, baseLine)
			}
			return
		}
	}
	for _, s := range stmts {
		s.writeStmt(b, 2)
	}
	if cache != nil && cache.audit != nil {
		var params []string
		if rewrite.realParams {
			for _, p := range rewrite.params {
				params = append(params, p.name)
			}
		}
		cache.audit.auditMethod(m, auditMethodInput{
			stmts:          stmts,
			locals:         locals,
			argBinds:       argBindNames,
			params:         params,
			variadicArgs:   !rewrite.realParams,
			provenCaptures: provenCaptureBindings(f, m, r),
			line:           methodLine,
		})
	}
}

// methodReturnAnnotation renders the inferred return type, keeping any for
// unknown/conflicting returns and for async or generator methods whose source
// type is a Promise/Generator rather than the yielded value type.
func methodReturnAnnotation(f *abc.File, m *abc.Method, cache *methodCache, mt methodTypes) string {
	ret := mt.Return
	if ret == "" {
		ret = inferReturnWithFieldTypes(f, m, cache, mt)
	}
	if ret == "" {
		return "any"
	}
	if e := cache.get(f, m); e.res != nil && stmtsHaveYield(e.res.Stmts) {
		return "any"
	}
	if methodHasAwait(f, m, cache) {
		if strings.HasPrefix(ret, "Promise") {
			return "Promise"
		}
		return "Promise<" + ret + ">"
	}
	return ret
}

func stmtsHaveYield(stmts []Stmt) bool {
	found := false
	walkBody(stmts, func(e Expr) {
		if u, ok := e.(*Un); ok && strings.TrimSpace(u.Op) == "yield" {
			found = true
		}
	}, nil)
	return found
}

// applyRewrittenCasts maps inferred types onto the renamed argument bindings
// (aN -> source receiver/parameter name) before inserting metadata-proven
// downcasts in the rendered statement tree.
func applyRewrittenCasts(f *abc.File, m *abc.Method, stmts []Stmt, mt methodTypes, renames map[string]string) []Stmt {
	types := make(map[string]string, len(mt.Types)+len(mt.Params)+len(renames))
	maps.Copy(types, mt.Types)
	for i, typ := range mt.Params {
		old := argVarName(i)
		if typed := mt.Types[old]; typed != "" {
			typ = typed
		}
		if typ == "" {
			continue
		}
		types[old] = typ
		if name := renames[old]; name != "" && name != "this" {
			types[name] = typ
		}
	}
	for old, name := range renames {
		if typ := mt.Types[old]; typ != "" && name != "this" {
			types[name] = typ
		}
	}
	return applyMethodCasts(f, m, stmts, types, mt.Decls)
}

// cleanupDecompCaches drops process-global entries owned by one ABC after its
// project build finishes. Without this, pointer-keyed caches retain decoded
// bytecode and analysis graphs for the lifetime of the process, inflating
// memory and GC cost across large archives.
func cleanupDecompCaches(f *abc.File) {
	if f == nil {
		return
	}
	for _, c := range f.Classes {
		if c == nil {
			continue
		}
		classMethodNamesCache.Delete(c)
		classLayoutCache.Delete(c)
		classGraphCache.Delete(c)
		sendableClassNames.Delete(c)
		typeClassMethodIndexCache.Delete(c)
		typeClassFieldIndexCache.Delete(c)
		for _, m := range c.Methods {
			if m == nil {
				continue
			}
			decodedMethodCache.Delete(m)
			moduleVarsCache.Delete(m)
		}
	}
	declClassIndex.Delete(f)
	typeFileProtoCache.Delete(f)
}

// cleanupGroupCaches drops the per-method and per-class derived caches owned
// by a finished source group. Classes belong to exactly one group, so keeping
// their decoded bytecode and closure graphs until the whole ABC completes only
// inflates the live heap and GC mark cost.
func cleanupGroupCaches(classes []*abc.Class) {
	for _, c := range classes {
		if c == nil {
			continue
		}
		classGraphCache.Delete(c)
		sendableClassNames.Delete(c)
		for _, m := range c.Methods {
			if m == nil {
				continue
			}
			decodedMethodCache.Delete(m)
			moduleVarsCache.Delete(m)
		}
	}
}
