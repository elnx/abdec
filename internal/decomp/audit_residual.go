package decomp

import (
	"fmt"
	"strings"
)

// Informational residual kinds. These classify compiler scaffolding and
// decompiler-synthesized constructs that are expected in reconstructed source
// but are not validation warnings. Their counts are reported separately from
// AuditWarningCounts and never contribute to AuditWarningCounts.Total or
// AuditSummary.Total.
const (
	AuditResidualElidedCatch      = "elided_catch"
	AuditResidualInitialRender    = "initial_render"
	AuditResidualObserveComponent = "observe_component_creation"
	AuditResidualCaptureCell      = "capture_cell"
	AuditResidualModuleLexCell    = "module_lex_cell"
	AuditResidualGotoLabel        = "goto_label"
	AuditResidualTempName         = "temp_name"
)

// auditResidualKinds lists every residual kind in the stable order used by the
// summary builder.
var auditResidualKinds = [...]string{
	AuditResidualElidedCatch,
	AuditResidualInitialRender,
	AuditResidualObserveComponent,
	AuditResidualCaptureCell,
	AuditResidualModuleLexCell,
	AuditResidualGotoLabel,
	AuditResidualTempName,
}

// Summary renders nonzero residual counts in a stable, human-readable order.
func (r *AuditResidualSummary) Summary() string {
	if r == nil {
		return ""
	}
	parts := make([]string, 0, len(r.Kinds))
	for _, kind := range r.Kinds {
		if kind.Count != 0 {
			parts = append(parts, fmt.Sprintf("%s=%d", kind.Kind, kind.Count))
		}
	}
	return strings.Join(parts, ", ")
}

func (s *auditSession) addResidual(method, kind, name string) {
	if s == nil || kind == "" {
		return
	}
	s.summary.recordResidual(method, kind, name)
}

// scanRenderedText scans one rendered method body for residuals and
// high-value audit indicators using the same final text.
func (s *auditSession) scanRenderedText(method, text string) {
	s.scanRenderedTextAt(method, text, 1)
}

// scanRenderedTextAt is scanRenderedText with the 1-based output line where
// text starts so indicator sites carry real output line numbers.
func (s *auditSession) scanRenderedTextAt(method, text string, baseLine int) {
	if s == nil || text == "" {
		return
	}
	if baseLine <= 0 {
		baseLine = 1
	}
	s.scanRenderedResiduals(method, text)
	s.scanIndicatorTextAt(method, text, baseLine)
}

// scanRenderedResiduals classifies synthetic/scaffold tokens in rendered
// source text. It is intentionally byte-oriented and skips string literals and
// block comments so user strings do not inflate residual counts; line comments
// are inspected only for the generated elided-catch marker.
func (s *auditSession) scanRenderedResiduals(method, text string) {
	if s == nil || text == "" {
		return
	}
	scanAuditResiduals(text, func(kind, name string) {
		s.addResidual(method, kind, name)
	})
}

func (s *auditSession) scanMethodResiduals(method string, in auditMethodInput, debugComment string) {
	if s == nil {
		return
	}
	baseLine := in.line
	if baseLine <= 0 {
		baseLine = 1
	}
	// Mirror the rendered body prologue line-for-line: debug source comment,
	// argument binds, then local declarations, then statements. Params are
	// rendered on the signature line, so scan them separately without
	// shifting body line numbers.
	if len(in.params) > 0 {
		var p strings.Builder
		for _, param := range in.params {
			p.WriteString(param)
			p.WriteString(";\n")
		}
		s.scanRenderedResiduals(method, p.String())
	}
	var b strings.Builder
	if debugComment != "" {
		b.WriteString("    ")
		b.WriteString(debugComment)
		b.WriteByte('\n')
	}
	if len(in.argBinds) > 0 {
		b.WriteString("    let ")
		b.WriteString(strings.Join(in.argBinds, ", "))
		b.WriteString(";\n")
	}
	if len(in.locals) > 0 {
		b.WriteString("    let ")
		b.WriteString(strings.Join(in.locals, ", "))
		b.WriteString(";\n")
	}
	if len(in.stmts) > 0 {
		b.WriteString(stmtsString(in.stmts, 2))
	}
	s.scanRenderedTextAt(method, b.String(), baseLine)
}

func scanAuditResiduals(text string, visit func(kind, name string)) {
	i := 0
	for i < len(text) {
		c := text[i]
		switch {
		case c == ' ' || c == '\t' || c == '\r' || c == '\n':
			i++
		case c == '/' && i+1 < len(text) && text[i+1] == '/':
			i += 2
			start := i
			for i < len(text) && text[i] != '\n' {
				i++
			}
			if typ, ok := elidedCatchType(text[start:i]); ok {
				visit(AuditResidualElidedCatch, typ)
			}
		case c == '/' && i+1 < len(text) && text[i+1] == '*':
			i += 2
			for i+1 < len(text) && !(text[i] == '*' && text[i+1] == '/') {
				i++
			}
			if i+1 < len(text) {
				i += 2
			} else {
				i = len(text)
			}
		case c == '\'' || c == '"' || c == '`':
			i = skipAuditQuoted(text, i)
		default:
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
			switch {
			case tok == "goto":
				j := i
				for j < len(text) && (text[j] == ' ' || text[j] == '\t' || text[j] == '\r' || text[j] == '\n') {
					j++
				}
				if j < len(text) && isIdentByte(text[j]) {
					k := j
					for k < len(text) && isIdentByte(text[k]) {
						k++
					}
					target := text[j:k]
					if strings.HasPrefix(target, "$L") {
						visit(AuditResidualGotoLabel, target)
					}
				}
			case tok == "initialRender":
				visit(AuditResidualInitialRender, tok)
			case tok == "observeComponentCreation2":
				visit(AuditResidualObserveComponent, tok)
			case strings.HasPrefix(tok, "$capture_"):
				visit(AuditResidualCaptureCell, tok)
			case strings.HasPrefix(tok, "$moduleLex_"):
				visit(AuditResidualModuleLexCell, tok)
			case isAuditTempName(tok):
				visit(AuditResidualTempName, tok)
			}
		}
	}
}

func skipAuditQuoted(text string, i int) int {
	q := text[i]
	i++
	for i < len(text) {
		if text[i] == '\\' {
			i += 2
			continue
		}
		if text[i] == q {
			return i + 1
		}
		i++
	}
	return i
}

func elidedCatchType(comment string) (string, bool) {
	c := strings.TrimSpace(comment)
	const prefix = "catch ("
	if !strings.HasPrefix(c, prefix) {
		return "", false
	}
	rest := c[len(prefix):]
	before, _, ok := strings.Cut(rest, ") elided")
	if !ok {
		return "", false
	}
	typ := strings.TrimSpace(before)
	if typ == "" {
		typ = "any"
	}
	return typ, true
}

func isAuditTempName(tok string) bool {
	switch {
	case strings.HasPrefix(tok, "$t"):
		return allAuditDigits(tok[2:])
	case strings.HasPrefix(tok, "$acc"):
		return allAuditDigits(tok[4:])
	}
	return false
}

func allAuditDigits(s string) bool {
	if s == "" {
		return false
	}
	for i := range len(s) {
		if s[i] < '0' || s[i] > '9' {
			return false
		}
	}
	return true
}
