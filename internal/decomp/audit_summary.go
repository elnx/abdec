package decomp

import (
	"sort"
	"strconv"
	"strings"
)

// Audit summaries complement AuditWarningCounts and the bounded
// AuditWarnings sample. Counts and samples stay unchanged; summaries expose
// complete per-ABC top offenders (names, files, methods) plus per-file
// confidence/fallback diagnostics so an auditor can choose targets without
// re-aggregating the capped sample.

const (
	maxAuditSummaryNames       = 12
	maxAuditSummaryKindFiles   = 10
	maxAuditSummaryKindMethods = 10
	maxAuditSummaryTopFiles    = 25
	maxAuditSummaryTopMethods  = 25
	maxAuditSummarySites       = 64
	maxAuditSummaryNameLen     = 160
)

// Audit indicator kinds. They are conservative, rendered-output signals that
// help an auditor prioritise native, dynamic-code, WebView and platform sink
// call sites. Counts are informational and never contribute to
// AuditWarningCounts.Total or AuditSummary.Total.
const (
	AuditIndicatorNativeExport  = "napi_used_export"
	AuditIndicatorNativeCall    = "napi_call"
	AuditIndicatorDynamicImport = "dynamic_import"
	AuditIndicatorDynamicCode   = "dynamic_code"
	AuditIndicatorWebViewLoad   = "webview_load"
	AuditIndicatorWebViewScript = "webview_script"
	AuditIndicatorWebViewAPI    = "webview_api"
	AuditIndicatorFileSink      = "file_sink"
	AuditIndicatorNetworkSink   = "network_sink"
	AuditIndicatorClipboardSink = "clipboard_sink"
	AuditIndicatorCryptoSink    = "crypto_sink"
)

// auditIndicatorKinds lists every indicator kind in the stable order used by
// the summary builder.
var auditIndicatorKinds = [...]string{
	AuditIndicatorNativeExport,
	AuditIndicatorNativeCall,
	AuditIndicatorDynamicImport,
	AuditIndicatorDynamicCode,
	AuditIndicatorWebViewLoad,
	AuditIndicatorWebViewScript,
	AuditIndicatorWebViewAPI,
	AuditIndicatorFileSink,
	AuditIndicatorNetworkSink,
	AuditIndicatorClipboardSink,
	AuditIndicatorCryptoSink,
}

const (
	auditSinkFile      = "file"
	auditSinkNetwork   = "network"
	auditSinkClipboard = "clipboard"
	auditSinkCrypto    = "crypto"
	auditSinkWebView   = "webview"
)

// AuditIndicatorSummary summarizes one rendered-output indicator with bounded
// top offenders.
type AuditIndicatorSummary struct {
	Kind       string               `json:"kind"`
	Count      int                  `json:"count"`
	TopNames   []AuditNameCount     `json:"top_names,omitempty"`
	TopFiles   []AuditNameCount     `json:"top_files,omitempty"`
	TopMethods []AuditMethodCount   `json:"top_methods,omitempty"`
	Sites      []AuditIndicatorSite `json:"sites,omitempty"`
}

// AuditIndicatorSite is one bounded rendered-output site for an indicator.
// File is the generated project-relative path, Method is the rendered method
// name, Line is the 1-based output line (zero for file-level indicators such
// as native exports), and Name is the matched token or target.
type AuditIndicatorSite struct {
	File   string `json:"file"`
	Method string `json:"method,omitempty"`
	Line   int    `json:"line,omitempty"`
	Name   string `json:"name,omitempty"`
}

// AuditFileIndexEntry is one compact per-file audit triage entry. The index
// covers every file with warnings, fallback methods or residuals; it is sorted
// by file path so auditors can locate files beyond the bounded top_files list.
type AuditFileIndexEntry struct {
	File            string              `json:"file"`
	Warnings        int                 `json:"warnings,omitempty"`
	FallbackMethods int                 `json:"fallback_methods,omitempty"`
	Residuals       int                 `json:"residuals,omitempty"`
	Counts          *AuditWarningCounts `json:"counts,omitempty"`
}

// AuditNameCount is one named count in an audit summary.
type AuditNameCount struct {
	Name  string `json:"name"`
	Count int    `json:"count"`
}

// AuditMethodCount is one file/method count in an audit summary.
type AuditMethodCount struct {
	File   string `json:"file"`
	Method string `json:"method,omitempty"`
	Count  int    `json:"count"`
}

// AuditKindSummary summarizes one warning kind with top offenders.
type AuditKindSummary struct {
	Kind       string             `json:"kind"`
	Count      int                `json:"count"`
	TopNames   []AuditNameCount   `json:"top_names,omitempty"`
	TopFiles   []AuditNameCount   `json:"top_files,omitempty"`
	TopMethods []AuditMethodCount `json:"top_methods,omitempty"`
}

// AuditFileSummary summarizes one generated source file for the top-file list.
type AuditFileSummary struct {
	File             string              `json:"file"`
	Warnings         int                 `json:"warnings"`
	Methods          int                 `json:"methods,omitempty"`
	IRMethods        int                 `json:"ir_methods,omitempty"`
	FallbackMethods  int                 `json:"fallback_methods,omitempty"`
	RawWarnings      int                 `json:"raw_warnings,omitempty"`
	RenderedWarnings int                 `json:"rendered_warnings,omitempty"`
	Counts           *AuditWarningCounts `json:"counts,omitempty"`
}

// AuditAmbientSummary accounts for unresolved identifiers proven to be ambient
// runtime probes (`try { obj.prop = prop; } catch {}`) instead of decompiler
// defects. It is informational: its counts are never included in
// AuditWarningCounts.Total or AuditSummary.Total.
type AuditAmbientSummary struct {
	Total       int                `json:"total"`
	GlobalProbe int                `json:"global_probe,omitempty"`
	TopNames    []AuditNameCount   `json:"top_names,omitempty"`
	TopFiles    []AuditNameCount   `json:"top_files,omitempty"`
	TopMethods  []AuditMethodCount `json:"top_methods,omitempty"`
}

// AuditResidualKindSummary summarizes one class of compiler/synthetic residual
// found in generated source with bounded top offenders.
type AuditResidualKindSummary struct {
	Kind       string             `json:"kind"`
	Count      int                `json:"count"`
	TopNames   []AuditNameCount   `json:"top_names,omitempty"`
	TopFiles   []AuditNameCount   `json:"top_files,omitempty"`
	TopMethods []AuditMethodCount `json:"top_methods,omitempty"`
}

// AuditResidualSummary accounts for compiler scaffold and synthetic bytes in
// generated source (`catch (any) elided`, raw ArkUI compiler names, capture and
// module-lex cells, explicit gotos, and temporary registers). It is
// informational: its counts are never included in AuditWarningCounts.Total or
// AuditSummary.Total.
type AuditResidualSummary struct {
	Total      int                        `json:"total"`
	Kinds      []AuditResidualKindSummary `json:"kinds,omitempty"`
	TopFiles   []AuditNameCount           `json:"top_files,omitempty"`
	TopMethods []AuditMethodCount         `json:"top_methods,omitempty"`
}

// AuditSummary is the complete, bounded top-offender summary for one ABC or
// HAP report entry.
type AuditSummary struct {
	Total            int                     `json:"total"`
	Methods          int                     `json:"methods,omitempty"`
	IRMethods        int                     `json:"ir_methods,omitempty"`
	FallbackMethods  int                     `json:"fallback_methods,omitempty"`
	RawWarnings      int                     `json:"raw_warnings,omitempty"`
	RenderedWarnings int                     `json:"rendered_warnings,omitempty"`
	Kinds            []AuditKindSummary      `json:"kinds,omitempty"`
	TopFiles         []AuditFileSummary      `json:"top_files,omitempty"`
	TopMethods       []AuditMethodCount      `json:"top_methods,omitempty"`
	FileIndex        []AuditFileIndexEntry   `json:"file_index,omitempty"`
	Indicators       []AuditIndicatorSummary `json:"indicators,omitempty"`
	IgnoredAmbient   *AuditAmbientSummary    `json:"ignored_ambient,omitempty"`
	Residuals        *AuditResidualSummary   `json:"residuals,omitempty"`
}

type auditMethodKey struct {
	file   string
	method string
}

// auditSummaryState is the per-session accumulator. It records every warning
// before the retained-detail quota is applied, so summaries are complete even
// when samples are capped.
type auditSummaryState struct {
	kindNames        map[string]map[string]int
	kindMethods      map[string]map[string]int
	methodTotals     map[string]int
	rawWarnings      int
	renderedWarnings int

	ambientGlobalProbe int
	ambientNames       map[string]int
	ambientMethods     map[string]int

	residualCounts  map[string]int
	residualNames   map[string]map[string]int
	residualMethods map[string]map[string]int

	indicatorCounts  map[string]int
	indicatorNames   map[string]map[string]int
	indicatorMethods map[string]map[string]int
	indicatorSites   map[string][]auditIndicatorSiteRecord
}

// auditIndicatorSiteRecord is the file-independent part of an indicator site
// captured by one audit session. The builder attaches the file path when it
// merges per-file states.
type auditIndicatorSiteRecord struct {
	method string
	line   int
	name   string
}

func (s *auditSummaryState) record(method, kind, detail string, origin auditWarningOrigin) {
	switch origin {
	case auditOriginRaw:
		s.rawWarnings++
	case auditOriginRendered:
		s.renderedWarnings++
	}
	if name := auditSummaryName(kind, detail); name != "" {
		if s.kindNames == nil {
			s.kindNames = map[string]map[string]int{}
		}
		names := s.kindNames[kind]
		if names == nil {
			names = map[string]int{}
			s.kindNames[kind] = names
		}
		names[name]++
	}
	if s.kindMethods == nil {
		s.kindMethods = map[string]map[string]int{}
	}
	methods := s.kindMethods[kind]
	if methods == nil {
		methods = map[string]int{}
		s.kindMethods[kind] = methods
	}
	methods[method]++
	if s.methodTotals == nil {
		s.methodTotals = map[string]int{}
	}
	s.methodTotals[method]++
}

func (s *auditSummaryState) recordAmbientProbe(method, name string) {
	s.ambientGlobalProbe++
	if name != "" {
		if s.ambientNames == nil {
			s.ambientNames = map[string]int{}
		}
		s.ambientNames[truncateAuditSummaryName(name)]++
	}
	if s.ambientMethods == nil {
		s.ambientMethods = map[string]int{}
	}
	s.ambientMethods[method]++
}

func (s *auditSummaryState) recordResidual(method, kind, name string) {
	if s == nil || kind == "" {
		return
	}
	if s.residualCounts == nil {
		s.residualCounts = map[string]int{}
	}
	s.residualCounts[kind]++
	if name != "" {
		if s.residualNames == nil {
			s.residualNames = map[string]map[string]int{}
		}
		names := s.residualNames[kind]
		if names == nil {
			names = map[string]int{}
			s.residualNames[kind] = names
		}
		names[truncateAuditSummaryName(name)]++
	}
	if s.residualMethods == nil {
		s.residualMethods = map[string]map[string]int{}
	}
	methods := s.residualMethods[kind]
	if methods == nil {
		methods = map[string]int{}
		s.residualMethods[kind] = methods
	}
	methods[method]++
}

func (s *auditSummaryState) recordIndicator(method, kind, name string) {
	s.recordIndicatorAt(method, 0, kind, name)
}

func (s *auditSummaryState) recordIndicatorAt(method string, line int, kind, name string) {
	if s == nil || kind == "" {
		return
	}
	if s.indicatorCounts == nil {
		s.indicatorCounts = map[string]int{}
	}
	s.indicatorCounts[kind]++
	name = strings.TrimSpace(name)
	siteName := ""
	if name != "" {
		siteName = truncateAuditSummaryName(name)
		if s.indicatorNames == nil {
			s.indicatorNames = map[string]map[string]int{}
		}
		names := s.indicatorNames[kind]
		if names == nil {
			names = map[string]int{}
			s.indicatorNames[kind] = names
		}
		names[siteName]++
	}
	if method != "" {
		if s.indicatorMethods == nil {
			s.indicatorMethods = map[string]map[string]int{}
		}
		methods := s.indicatorMethods[kind]
		if methods == nil {
			methods = map[string]int{}
			s.indicatorMethods[kind] = methods
		}
		methods[method]++
	}
	if line < 0 {
		line = 0
	}
	if s.indicatorSites == nil {
		s.indicatorSites = map[string][]auditIndicatorSiteRecord{}
	}
	s.indicatorSites[kind] = append(s.indicatorSites[kind], auditIndicatorSiteRecord{
		method: method,
		line:   line,
		name:   siteName,
	})
}

func auditSummaryName(kind, detail string) string {
	detail = strings.TrimSpace(detail)
	var name string
	switch kind {
	case AuditUnboundCapture, AuditUninitializedCapture:
		if i := strings.IndexByte(detail, ' '); i > 0 {
			name = detail[:i]
		}
	case AuditUnresolvedLabel:
		if rest, ok := strings.CutPrefix(detail, "goto "); ok {
			if i := strings.Index(rest, " has no matching label"); i > 0 {
				name = rest[:i]
			}
		}
	case AuditUnstructuredControlFlow:
		if i := strings.Index(detail, "// "); i >= 0 {
			name = detail[i+3:]
		} else {
			name = detail
		}
	case AuditFreeIdentifier:
		if rest, ok := strings.CutPrefix(detail, "unresolved identifier "); ok {
			if unquoted, err := strconv.Unquote(strings.TrimSpace(rest)); err == nil {
				name = unquoted
			} else {
				name = strings.Trim(rest, "\"")
			}
		}
	case AuditSuspiciousCondition:
		if rest, ok := strings.CutPrefix(detail, "literal condition: "); ok {
			name = rest
		} else if rest, ok := strings.CutPrefix(detail, "constant comparison: "); ok {
			name = rest
		}
	case AuditEmptyIfBranch:
		if rest, ok := strings.CutPrefix(detail, "if has empty then branch: "); ok {
			name = rest
		}
	case AuditIdenticalTernaryArms:
		if rest, ok := strings.CutPrefix(detail, "ternary has identical arms: "); ok {
			name = rest
		}
	case AuditUndefinedPropertyAccess:
		if rest, ok := strings.CutPrefix(detail, "property access on undefined: "); ok {
			name = rest
		}
	case AuditUndeclaredBackingMember:
		if rest, ok := strings.CutPrefix(detail, "undeclared backing member "); ok {
			name = rest
		}
	case AuditUnsupportedOpcode, AuditUnknownOpcode:
		name = strings.TrimPrefix(detail, "// ")
	default:
		name = detail
	}
	if name == "" {
		name = detail
	}
	return truncateAuditSummaryName(name)
}

func truncateAuditSummaryName(name string) string {
	if len(name) <= maxAuditSummaryNameLen {
		return name
	}
	cut := maxAuditSummaryNameLen - 3
	for cut > 0 && name[cut]&0xc0 == 0x80 {
		cut--
	}
	return name[:cut] + "..."
}

func auditWarningKindCount(c AuditWarningCounts, kind string) int {
	switch kind {
	case AuditUnboundCapture:
		return c.UnboundCapture
	case AuditUninitializedCapture:
		return c.UninitializedCapture
	case AuditUnresolvedLabel:
		return c.UnresolvedLabel
	case AuditUnstructuredControlFlow:
		return c.UnstructuredControlFlow
	case AuditFreeIdentifier:
		return c.FreeIdentifier
	case AuditSuspiciousCondition:
		return c.SuspiciousCondition
	case AuditEmptyIfBranch:
		return c.EmptyIfBranch
	case AuditIdenticalTernaryArms:
		return c.IdenticalTernaryArms
	case AuditUndefinedPropertyAccess:
		return c.UndefinedPropertyAccess
	case AuditUndeclaredBackingMember:
		return c.UndeclaredBackingMember
	case AuditUnsupportedOpcode:
		return c.UnsupportedOpcode
	case AuditUnknownOpcode:
		return c.UnknownOpcode
	}
	return 0
}

type auditSummaryBuilder struct {
	total            int
	methods          int
	irMethods        int
	fallbackMethods  int
	rawWarnings      int
	renderedWarnings int
	kindCounts       map[string]int
	kindNames        map[string]map[string]int
	kindFiles        map[string]map[string]int
	kindMethods      map[string]map[auditMethodKey]int
	methodTotals     map[auditMethodKey]int
	files            []AuditFileSummary

	ambientTotal       int
	ambientGlobalProbe int
	ambientNames       map[string]int
	ambientFiles       map[string]int
	ambientMethods     map[auditMethodKey]int

	residualTotal      int
	residualCounts     map[string]int
	residualNames      map[string]map[string]int
	residualFiles      map[string]map[string]int
	residualMethods    map[string]map[auditMethodKey]int
	residualTopFiles   map[string]int
	residualTopMethods map[auditMethodKey]int

	fileIndex        []AuditFileIndexEntry
	indicatorTotal   int
	indicatorCounts  map[string]int
	indicatorNames   map[string]map[string]int
	indicatorFiles   map[string]map[string]int
	indicatorMethods map[string]map[auditMethodKey]int
	indicatorSites   map[string][]AuditIndicatorSite
}

func newAuditSummaryBuilder() *auditSummaryBuilder {
	return &auditSummaryBuilder{
		kindCounts:         map[string]int{},
		kindNames:          map[string]map[string]int{},
		kindFiles:          map[string]map[string]int{},
		kindMethods:        map[string]map[auditMethodKey]int{},
		methodTotals:       map[auditMethodKey]int{},
		residualCounts:     map[string]int{},
		residualNames:      map[string]map[string]int{},
		residualFiles:      map[string]map[string]int{},
		residualMethods:    map[string]map[auditMethodKey]int{},
		residualTopFiles:   map[string]int{},
		residualTopMethods: map[auditMethodKey]int{},
		indicatorCounts:    map[string]int{},
		indicatorNames:     map[string]map[string]int{},
		indicatorFiles:     map[string]map[string]int{},
		indicatorMethods:   map[string]map[auditMethodKey]int{},
		indicatorSites:     map[string][]AuditIndicatorSite{},
	}
}

func (b *auditSummaryBuilder) addFile(file string, methods, irMethods int, counts AuditWarningCounts, state *auditSummaryState) {
	total := counts.Total()
	fallback := max(methods-irMethods, 0)
	fileResidual := 0
	if state != nil {
		for _, n := range state.residualCounts {
			if n > 0 {
				fileResidual += n
			}
		}
	}
	b.total += total
	b.methods += methods
	b.irMethods += irMethods
	b.fallbackMethods += fallback
	if state != nil {
		b.rawWarnings += state.rawWarnings
		b.renderedWarnings += state.renderedWarnings
	}
	fileSummary := AuditFileSummary{
		File:            file,
		Warnings:        total,
		Methods:         methods,
		IRMethods:       irMethods,
		FallbackMethods: fallback,
	}
	if state != nil {
		fileSummary.RawWarnings = state.rawWarnings
		fileSummary.RenderedWarnings = state.renderedWarnings
	}
	if total > 0 {
		c := counts
		fileSummary.Counts = &c
		b.files = append(b.files, fileSummary)
	}
	if total > 0 || fallback > 0 || fileResidual > 0 {
		entry := AuditFileIndexEntry{
			File:            file,
			Warnings:        total,
			FallbackMethods: fallback,
			Residuals:       fileResidual,
		}
		if total > 0 {
			c := counts
			entry.Counts = &c
		}
		b.fileIndex = append(b.fileIndex, entry)
	}
	for _, kind := range auditWarningKinds {
		count := auditWarningKindCount(counts, kind)
		if count == 0 {
			continue
		}
		b.kindCounts[kind] += count
		if b.kindFiles[kind] == nil {
			b.kindFiles[kind] = map[string]int{}
		}
		b.kindFiles[kind][file] += count
		names := b.kindNames[kind]
		if names == nil {
			names = map[string]int{}
			b.kindNames[kind] = names
		}
		if state != nil {
			for name, n := range state.kindNames[kind] {
				names[name] += n
			}
		}
		methodsByFile := b.kindMethods[kind]
		if methodsByFile == nil {
			methodsByFile = map[auditMethodKey]int{}
			b.kindMethods[kind] = methodsByFile
		}
		if state != nil {
			for method, n := range state.kindMethods[kind] {
				methodsByFile[auditMethodKey{file: file, method: method}] += n
			}
		}
	}
	if state != nil {
		for method, n := range state.methodTotals {
			if n > 0 {
				b.methodTotals[auditMethodKey{file: file, method: method}] += n
			}
		}
		if state.ambientGlobalProbe > 0 {
			b.ambientTotal += state.ambientGlobalProbe
			b.ambientGlobalProbe += state.ambientGlobalProbe
			if b.ambientFiles == nil {
				b.ambientFiles = map[string]int{}
			}
			b.ambientFiles[file] += state.ambientGlobalProbe
			if b.ambientNames == nil {
				b.ambientNames = map[string]int{}
			}
			for name, n := range state.ambientNames {
				b.ambientNames[name] += n
			}
			if b.ambientMethods == nil {
				b.ambientMethods = map[auditMethodKey]int{}
			}
			for method, n := range state.ambientMethods {
				b.ambientMethods[auditMethodKey{file: file, method: method}] += n
			}
		}
		for kind, n := range state.residualCounts {
			if n <= 0 {
				continue
			}
			b.residualTotal += n
			b.residualCounts[kind] += n
			b.residualTopFiles[file] += n
			files := b.residualFiles[kind]
			if files == nil {
				files = map[string]int{}
				b.residualFiles[kind] = files
			}
			files[file] += n
			if names := state.residualNames[kind]; len(names) > 0 {
				dst := b.residualNames[kind]
				if dst == nil {
					dst = map[string]int{}
					b.residualNames[kind] = dst
				}
				for name, count := range names {
					dst[name] += count
				}
			}
			methods := b.residualMethods[kind]
			if methods == nil {
				methods = map[auditMethodKey]int{}
				b.residualMethods[kind] = methods
			}
			for method, count := range state.residualMethods[kind] {
				key := auditMethodKey{file: file, method: method}
				methods[key] += count
				b.residualTopMethods[key] += count
			}
		}
		for kind, n := range state.indicatorCounts {
			if n <= 0 {
				continue
			}
			b.indicatorTotal += n
			b.indicatorCounts[kind] += n
			files := b.indicatorFiles[kind]
			if files == nil {
				files = map[string]int{}
				b.indicatorFiles[kind] = files
			}
			files[file] += n
			if names := state.indicatorNames[kind]; len(names) > 0 {
				dst := b.indicatorNames[kind]
				if dst == nil {
					dst = map[string]int{}
					b.indicatorNames[kind] = dst
				}
				for name, count := range names {
					dst[name] += count
				}
			}
			methods := b.indicatorMethods[kind]
			if methods == nil {
				methods = map[auditMethodKey]int{}
				b.indicatorMethods[kind] = methods
			}
			for method, count := range state.indicatorMethods[kind] {
				if method == "" {
					continue
				}
				methods[auditMethodKey{file: file, method: method}] += count
			}
			for _, site := range state.indicatorSites[kind] {
				b.indicatorSites[kind] = append(b.indicatorSites[kind], AuditIndicatorSite{
					File:   file,
					Method: site.method,
					Line:   site.line,
					Name:   site.name,
				})
			}
		}
	}
}

func (b *auditSummaryBuilder) build() *AuditSummary {
	if b == nil || (b.total == 0 && b.ambientTotal == 0 && b.residualTotal == 0 &&
		b.indicatorTotal == 0 && len(b.fileIndex) == 0) {
		return nil
	}
	out := &AuditSummary{
		Total:            b.total,
		Methods:          b.methods,
		IRMethods:        b.irMethods,
		FallbackMethods:  b.fallbackMethods,
		RawWarnings:      b.rawWarnings,
		RenderedWarnings: b.renderedWarnings,
		TopFiles:         topAuditFiles(b.files, maxAuditSummaryTopFiles),
		TopMethods:       topAuditMethods(b.methodTotals, maxAuditSummaryTopMethods),
		FileIndex:        sortedAuditFileIndex(b.fileIndex),
	}
	for _, kind := range auditWarningKinds {
		count := b.kindCounts[kind]
		if count == 0 {
			continue
		}
		ks := AuditKindSummary{
			Kind:       kind,
			Count:      count,
			TopNames:   topAuditNames(b.kindNames[kind], maxAuditSummaryNames),
			TopFiles:   topAuditNames(b.kindFiles[kind], maxAuditSummaryKindFiles),
			TopMethods: topAuditMethods(b.kindMethods[kind], maxAuditSummaryKindMethods),
		}
		out.Kinds = append(out.Kinds, ks)
	}
	if b.ambientTotal > 0 {
		out.IgnoredAmbient = &AuditAmbientSummary{
			Total:       b.ambientTotal,
			GlobalProbe: b.ambientGlobalProbe,
			TopNames:    topAuditNames(b.ambientNames, maxAuditSummaryNames),
			TopFiles:    topAuditNames(b.ambientFiles, maxAuditSummaryKindFiles),
			TopMethods:  topAuditMethods(b.ambientMethods, maxAuditSummaryKindMethods),
		}
	}
	if b.residualTotal > 0 {
		rs := &AuditResidualSummary{
			Total:      b.residualTotal,
			TopFiles:   topAuditNames(b.residualTopFiles, maxAuditSummaryKindFiles),
			TopMethods: topAuditMethods(b.residualTopMethods, maxAuditSummaryKindMethods),
		}
		for _, kind := range auditResidualKinds {
			count := b.residualCounts[kind]
			if count == 0 {
				continue
			}
			rs.Kinds = append(rs.Kinds, AuditResidualKindSummary{
				Kind:       kind,
				Count:      count,
				TopNames:   topAuditNames(b.residualNames[kind], maxAuditSummaryNames),
				TopFiles:   topAuditNames(b.residualFiles[kind], maxAuditSummaryKindFiles),
				TopMethods: topAuditMethods(b.residualMethods[kind], maxAuditSummaryKindMethods),
			})
		}
		out.Residuals = rs
	}
	for _, kind := range auditIndicatorKinds {
		count := b.indicatorCounts[kind]
		if count == 0 {
			continue
		}
		out.Indicators = append(out.Indicators, AuditIndicatorSummary{
			Kind:       kind,
			Count:      count,
			TopNames:   topAuditNames(b.indicatorNames[kind], maxAuditSummaryNames),
			TopFiles:   topAuditNames(b.indicatorFiles[kind], maxAuditSummaryKindFiles),
			TopMethods: topAuditMethods(b.indicatorMethods[kind], maxAuditSummaryKindMethods),
			Sites:      boundedAuditIndicatorSites(b.indicatorSites[kind], maxAuditSummarySites),
		})
	}
	return out
}

func sortedAuditFileIndex(entries []AuditFileIndexEntry) []AuditFileIndexEntry {
	if len(entries) == 0 {
		return nil
	}
	out := append([]AuditFileIndexEntry(nil), entries...)
	sort.Slice(out, func(i, j int) bool {
		return out[i].File < out[j].File
	})
	return out
}

func topAuditNames(m map[string]int, limit int) []AuditNameCount {
	if len(m) == 0 {
		return nil
	}
	out := make([]AuditNameCount, 0, len(m))
	for name, count := range m {
		out = append(out, AuditNameCount{Name: name, Count: count})
	}
	sort.Slice(out, func(i, j int) bool {
		if out[i].Count != out[j].Count {
			return out[i].Count > out[j].Count
		}
		return out[i].Name < out[j].Name
	})
	if len(out) > limit {
		out = out[:limit]
	}
	return out
}

func topAuditMethods(m map[auditMethodKey]int, limit int) []AuditMethodCount {
	if len(m) == 0 {
		return nil
	}
	out := make([]AuditMethodCount, 0, len(m))
	for key, count := range m {
		out = append(out, AuditMethodCount{File: key.file, Method: key.method, Count: count})
	}
	sort.Slice(out, func(i, j int) bool {
		if out[i].Count != out[j].Count {
			return out[i].Count > out[j].Count
		}
		if out[i].File != out[j].File {
			return out[i].File < out[j].File
		}
		return out[i].Method < out[j].Method
	})
	if len(out) > limit {
		out = out[:limit]
	}
	return out
}

func topAuditFiles(files []AuditFileSummary, limit int) []AuditFileSummary {
	if len(files) == 0 {
		return nil
	}
	out := append([]AuditFileSummary(nil), files...)
	sort.Slice(out, func(i, j int) bool {
		if out[i].Warnings != out[j].Warnings {
			return out[i].Warnings > out[j].Warnings
		}
		return out[i].File < out[j].File
	})
	if len(out) > limit {
		out = out[:limit]
	}
	return out
}

type auditIndicatorToken struct {
	text string
	end  int
	line int
}

// boundedAuditIndicatorSites sorts sites by file, line, method and name and
// keeps at most limit entries.
func boundedAuditIndicatorSites(sites []AuditIndicatorSite, limit int) []AuditIndicatorSite {
	if len(sites) == 0 {
		return nil
	}
	out := append([]AuditIndicatorSite(nil), sites...)
	sort.Slice(out, func(i, j int) bool {
		if out[i].File != out[j].File {
			return out[i].File < out[j].File
		}
		if out[i].Line != out[j].Line {
			return out[i].Line < out[j].Line
		}
		if out[i].Method != out[j].Method {
			return out[i].Method < out[j].Method
		}
		return out[i].Name < out[j].Name
	})
	if limit > 0 && len(out) > limit {
		out = out[:limit]
	}
	return out
}

// boundedAuditIndicatorSiteRecords bounds one file's captured sites in the
// same per-file order used by the global sort so the global top-N is exact.
func boundedAuditIndicatorSiteRecords(sites []auditIndicatorSiteRecord, limit int) []auditIndicatorSiteRecord {
	if len(sites) == 0 {
		return nil
	}
	out := append([]auditIndicatorSiteRecord(nil), sites...)
	sort.Slice(out, func(i, j int) bool {
		if out[i].line != out[j].line {
			return out[i].line < out[j].line
		}
		if out[i].method != out[j].method {
			return out[i].method < out[j].method
		}
		return out[i].name < out[j].name
	})
	if limit > 0 && len(out) > limit {
		out = out[:limit]
	}
	return out
}

// scanIndicatorText detects conservative high-value audit indicators in final
// rendered method text. It is purely lexical and skips comments and strings so
// literals cannot create false call sites. The only string read intentionally
// is the target of dynamic `import("...")`, which becomes a stable top_name.
func (s *auditSession) scanIndicatorText(method, text string) {
	s.scanIndicatorTextAt(method, text, 1)
}

func (s *auditSession) scanIndicatorTextAt(method, text string, baseLine int) {
	if s == nil || text == "" {
		return
	}
	if baseLine <= 0 {
		baseLine = 1
	}
	tokens := scanAuditIndicatorTokens(text)
	var scope *auditScope
	if s.scope != nil {
		scope = s.scope
	}
	for i, tok := range tokens {
		if !isAuditIdent(tok.text) {
			continue
		}
		line := baseLine + tok.line - 1
		record := func(kind, name string) {
			s.summary.recordIndicatorAt(method, line, kind, name)
		}
		next := ""
		if i+1 < len(tokens) {
			next = tokens[i+1].text
		}
		prev := ""
		if i > 0 {
			prev = tokens[i-1].text
		}
		isCall := next == "("
		if tok.text == "import" && isCall && prev != "." {
			pos := tok.end
			if i+1 < len(tokens) {
				pos = tokens[i+1].end
			}
			record(AuditIndicatorDynamicImport, auditImportTargetFromText(text, pos))
			continue
		}
		if tok.text == "eval" && isCall && prev != "." {
			record(AuditIndicatorDynamicCode, "eval")
		}
		if tok.text == "Function" && isCall && prev != "." {
			record(AuditIndicatorDynamicCode, "Function")
		}
		if !isCall {
			continue
		}
		if prev != "." && scope != nil {
			if name, ok := scope.nativeDirect[tok.text]; ok {
				record(AuditIndicatorNativeCall, name)
				continue
			}
		}
		// alias.member(...): resolve imported module sinks and native
		// namespace calls. Requiring the alias not to follow a dot avoids
		// treating this.fs.openSync as the imported fs module.
		if i >= 2 && tokens[i-1].text == "." && isAuditIdent(tokens[i-2].text) &&
			(i < 3 || tokens[i-3].text != ".") {
			alias := tokens[i-2].text
			if scope != nil {
				if req, ok := scope.nativeNamespace[alias]; ok {
					name := tok.text
					if req != "" {
						name = req + ":" + tok.text
					}
					record(AuditIndicatorNativeCall, name)
					continue
				}
				if category := scope.moduleSinks[alias]; category != "" {
					recordAuditIndicatorCategory(category, tok.text, record)
					continue
				}
				if isAuditGlobalObject(alias) && (tok.text == "eval" || tok.text == "Function") {
					record(AuditIndicatorDynamicCode, tok.text)
					continue
				}
			}
		}
		// Method-name allowlists keep detection conservative when the
		// receiver is a temporary or alias rather than an imported module.
		switch {
		case isAuditWebViewScriptMethod(tok.text):
			record(AuditIndicatorWebViewScript, tok.text)
		case isAuditWebViewLoadMethod(tok.text):
			record(AuditIndicatorWebViewLoad, tok.text)
		case isAuditNetworkMethodName(tok.text):
			record(AuditIndicatorNetworkSink, tok.text)
		case isAuditClipboardMethodName(tok.text):
			record(AuditIndicatorClipboardSink, tok.text)
		case isAuditCryptoMethodName(tok.text):
			record(AuditIndicatorCryptoSink, tok.text)
		}
	}
}

func scanAuditIndicatorTokens(text string) []auditIndicatorToken {
	out := make([]auditIndicatorToken, 0, len(text)/8)
	i := 0
	line := 1
	for i < len(text) {
		c := text[i]
		switch {
		case c == ' ' || c == '\t' || c == '\r' || c == '\n':
			if c == '\n' {
				line++
			}
			i++
		case c == '/' && i+1 < len(text) && text[i+1] == '/':
			i += 2
			for i < len(text) && text[i] != '\n' {
				i++
			}
		case c == '/' && i+1 < len(text) && text[i+1] == '*':
			i += 2
			for i+1 < len(text) && !(text[i] == '*' && text[i+1] == '/') {
				if text[i] == '\n' {
					line++
				}
				i++
			}
			if i+1 < len(text) {
				i += 2
			} else {
				i = len(text)
			}
		case c == '\'' || c == '"' || c == '`':
			start := i
			i = skipAuditQuoted(text, i)
			line += strings.Count(text[start:i], "\n")
		case isIdentByte(c):
			start := i
			for i < len(text) && isIdentByte(text[i]) {
				i++
			}
			tok := text[start:i]
			if tok[0] >= '0' && tok[0] <= '9' {
				continue
			}
			out = append(out, auditIndicatorToken{text: tok, end: i, line: line})
		default:
			if c == '.' || c == '(' {
				out = append(out, auditIndicatorToken{text: string(c), end: i + 1, line: line})
			}
			i++
		}
	}
	return out
}

func isAuditIdent(s string) bool {
	if s == "" || !isIdentByte(s[0]) || s[0] >= '0' && s[0] <= '9' {
		return false
	}
	for i := 1; i < len(s); i++ {
		if !isIdentByte(s[i]) {
			return false
		}
	}
	return true
}

func isAuditGlobalObject(name string) bool {
	switch name {
	case "globalThis", "window", "global", "self":
		return true
	}
	return false
}

func auditImportTargetFromText(text string, pos int) string {
	for pos < len(text) && (text[pos] == ' ' || text[pos] == '\t' || text[pos] == '\r' || text[pos] == '\n') {
		pos++
	}
	if pos >= len(text) {
		return "dynamic"
	}
	q := text[pos]
	if q != '\'' && q != '"' && q != '`' {
		return "dynamic"
	}
	end := skipAuditQuoted(text, pos)
	if end <= pos+1 || end > len(text) || text[end-1] != q {
		return "dynamic"
	}
	lit := text[pos:end]
	if unquoted, err := strconv.Unquote(lit); err == nil {
		return unquoted
	}
	if len(lit) >= 2 {
		return lit[1 : len(lit)-1]
	}
	return "dynamic"
}

func recordAuditIndicatorCategory(category, member string, record func(kind, name string)) {
	switch category {
	case auditSinkFile:
		record(AuditIndicatorFileSink, member)
	case auditSinkNetwork:
		record(AuditIndicatorNetworkSink, member)
	case auditSinkClipboard:
		record(AuditIndicatorClipboardSink, member)
	case auditSinkCrypto:
		record(AuditIndicatorCryptoSink, member)
	case auditSinkWebView:
		switch {
		case isAuditWebViewScriptMethod(member):
			record(AuditIndicatorWebViewScript, member)
		case isAuditWebViewLoadMethod(member):
			record(AuditIndicatorWebViewLoad, member)
		default:
			record(AuditIndicatorWebViewAPI, member)
		}
	}
}

func isAuditWebViewScriptMethod(name string) bool {
	switch name {
	case "runJavaScript", "runJavaScriptExt", "runJavaScriptForAgentModeAsync",
		"javaScriptProxy", "registerJavaScriptProxy",
		"javaScriptOnDocumentStart", "javaScriptOnDocumentEnd":
		return true
	}
	return false
}

func isAuditWebViewLoadMethod(name string) bool {
	switch name {
	case "loadUrl", "loadData", "loadDataWithBaseUrl", "onLoadIntercept", "preloadUrl":
		return true
	}
	return false
}

func isAuditNetworkMethodName(name string) bool {
	switch name {
	case "createHttp", "createWebSocket", "downloadFile", "uploadFile", "requestInStream":
		return true
	}
	return false
}

func isAuditClipboardMethodName(name string) bool {
	switch name {
	case "getSystemPasteboard":
		return true
	}
	return false
}

func isAuditCryptoMethodName(name string) bool {
	switch name {
	case "createCipher", "createDecipher", "createSign", "createVerify",
		"createMac", "createMd", "createRandom", "generateKeyPair", "generateKey",
		"createSymKeyGenerator", "createAsyKeyGenerator", "createKeyAgreement":
		return true
	}
	return false
}

// offsetAuditSummaryIndicatorLines shifts positive indicator site lines by
// offset to match the final generated file, leaving file-level sites (line 0)
// unchanged.
func offsetAuditSummaryIndicatorLines(summary *auditSummaryState, offset int) {
	if summary == nil || offset <= 0 {
		return
	}
	for _, sites := range summary.indicatorSites {
		for i := range sites {
			if sites[i].line > 0 {
				sites[i].line += offset
			}
		}
	}
}

// summarySnapshot returns the session accumulator for aggregation. The
// session is finalized before this is called and is never mutated afterwards.
func (s *auditSession) summarySnapshot() *auditSummaryState {
	if s == nil {
		return nil
	}
	for kind, sites := range s.summary.indicatorSites {
		s.summary.indicatorSites[kind] = boundedAuditIndicatorSiteRecords(sites, maxAuditSummarySites)
	}
	return &s.summary
}
