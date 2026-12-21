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
	maxAuditSummaryNameLen     = 160
)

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
	Total            int                   `json:"total"`
	Methods          int                   `json:"methods,omitempty"`
	IRMethods        int                   `json:"ir_methods,omitempty"`
	FallbackMethods  int                   `json:"fallback_methods,omitempty"`
	RawWarnings      int                   `json:"raw_warnings,omitempty"`
	RenderedWarnings int                   `json:"rendered_warnings,omitempty"`
	Kinds            []AuditKindSummary    `json:"kinds,omitempty"`
	TopFiles         []AuditFileSummary    `json:"top_files,omitempty"`
	TopMethods       []AuditMethodCount    `json:"top_methods,omitempty"`
	IgnoredAmbient   *AuditAmbientSummary  `json:"ignored_ambient,omitempty"`
	Residuals        *AuditResidualSummary `json:"residuals,omitempty"`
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
	}
}

func (b *auditSummaryBuilder) addFile(file string, methods, irMethods int, counts AuditWarningCounts, state *auditSummaryState) {
	total := counts.Total()
	fallback := max(methods-irMethods, 0)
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
	}
}

func (b *auditSummaryBuilder) build() *AuditSummary {
	if b == nil || (b.total == 0 && b.ambientTotal == 0 && b.residualTotal == 0) {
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

// summarySnapshot returns the session accumulator for aggregation. The
// session is finalized before this is called and is never mutated afterwards.
func (s *auditSession) summarySnapshot() *auditSummaryState {
	if s == nil {
		return nil
	}
	return &s.summary
}
