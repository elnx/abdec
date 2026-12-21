package bench

import "strings"

// AuditMetrics summarizes audit-relevant scaffolding and synthetic constructs
// visible in one decompiled output file. These metrics are informational and
// do not participate in FileMetrics.Score or any existing benchmark weight.
type AuditMetrics struct {
	OutputBytes              int     `json:"output_bytes,omitempty"`
	Residuals                int     `json:"residuals,omitempty"`
	ElidedCatch              int     `json:"elided_catch,omitempty"`
	RawInitialRender         int     `json:"raw_initial_render,omitempty"`
	ObserveComponentCreation int     `json:"observe_component_creation,omitempty"`
	CaptureCells             int     `json:"capture_cells,omitempty"`
	ModuleLexCells           int     `json:"module_lex_cells,omitempty"`
	GotoLabels               int     `json:"goto_labels,omitempty"`
	TempNames                int     `json:"temp_names,omitempty"`
	AnyAnnotations           int     `json:"any_annotations,omitempty"`
	SyntheticTokens          int     `json:"synthetic_tokens,omitempty"`
	RealTokens               int     `json:"real_tokens,omitempty"`
	SyntheticTokenRatio      float64 `json:"synthetic_token_ratio,omitempty"`
}

// Merge accumulates another audit metric record and recomputes the synthetic
// identifier ratio from the summed token counts.
func (a *AuditMetrics) Merge(other AuditMetrics) {
	if a == nil {
		return
	}
	a.OutputBytes += other.OutputBytes
	a.Residuals += other.Residuals
	a.ElidedCatch += other.ElidedCatch
	a.RawInitialRender += other.RawInitialRender
	a.ObserveComponentCreation += other.ObserveComponentCreation
	a.CaptureCells += other.CaptureCells
	a.ModuleLexCells += other.ModuleLexCells
	a.GotoLabels += other.GotoLabels
	a.TempNames += other.TempNames
	a.AnyAnnotations += other.AnyAnnotations
	a.SyntheticTokens += other.SyntheticTokens
	a.RealTokens += other.RealTokens
	a.SyntheticTokenRatio = a.syntheticRatio()
}

func (a AuditMetrics) syntheticRatio() float64 {
	total := a.SyntheticTokens + a.RealTokens
	if total == 0 {
		return 0
	}
	return float64(a.SyntheticTokens) / float64(total)
}

// measureAuditMetrics inspects raw output text for residual markers and uses
// the already-lexed output tokens for token-level counts. Line comments are
// scanned separately because the similarity lexer intentionally drops them.
func measureAuditMetrics(output string, tokens []token) AuditMetrics {
	m := AuditMetrics{OutputBytes: len(output)}
	for line := range strings.SplitSeq(output, "\n") {
		trim := strings.TrimSpace(line)
		if !strings.HasPrefix(trim, "//") {
			continue
		}
		if isElidedCatchComment(strings.TrimSpace(strings.TrimPrefix(trim, "//"))) {
			m.ElidedCatch++
		}
	}
	for i, t := range tokens {
		if t.kind == tokPunct && t.text == ":" && i+1 < len(tokens) &&
			tokens[i+1].kind == tokIdent && tokens[i+1].text == "any" {
			m.AnyAnnotations++
		}
		if t.kind != tokIdent {
			continue
		}
		if isSyntheticBenchIdent(t.text) {
			m.SyntheticTokens++
		} else {
			m.RealTokens++
		}
		switch {
		case t.text == "goto":
			if i+1 < len(tokens) && tokens[i+1].kind == tokIdent && strings.HasPrefix(tokens[i+1].text, "$L") {
				m.GotoLabels++
			}
		case t.text == "initialRender":
			m.RawInitialRender++
		case t.text == "observeComponentCreation2":
			m.ObserveComponentCreation++
		case strings.HasPrefix(t.text, "$capture_"):
			m.CaptureCells++
		case strings.HasPrefix(t.text, "$moduleLex_"):
			m.ModuleLexCells++
		case isTempBenchName(t.text):
			m.TempNames++
		}
	}
	m.Residuals = m.ElidedCatch + m.RawInitialRender + m.ObserveComponentCreation +
		m.CaptureCells + m.ModuleLexCells + m.GotoLabels + m.TempNames
	m.SyntheticTokenRatio = m.syntheticRatio()
	return m
}

func isElidedCatchComment(comment string) bool {
	if !strings.HasPrefix(comment, "catch (") {
		return false
	}
	return strings.Contains(comment, ") elided")
}

func isTempBenchName(tok string) bool {
	switch {
	case strings.HasPrefix(tok, "$t"):
		return allBenchDigits(tok[2:])
	case strings.HasPrefix(tok, "$acc"):
		return allBenchDigits(tok[4:])
	}
	return false
}

func isSyntheticBenchIdent(name string) bool {
	if name == "" {
		return false
	}
	if name[0] == '$' {
		return true
	}
	if rest, ok := strings.CutPrefix(name, "arg"); ok {
		return allBenchDigits(rest)
	}
	if len(name) > 1 && name[0] >= 'a' && name[0] <= 'z' {
		return allBenchDigits(name[1:])
	}
	return false
}

func allBenchDigits(s string) bool {
	if s == "" {
		return false
	}
	for i := range len(s) {
		if !isDigit(s[i]) {
			return false
		}
	}
	return true
}
