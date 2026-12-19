package decomp

import "strings"

// renameRawText rewrites identifier tokens inside an opaque raw expression
// fragment while preserving string literals, comments and property names.
// It reports false when an unsupported construct (an unterminated literal or a
// template interpolation mentioning a renamed identifier) prevents a safe
// rewrite; callers must then keep the original raw text and fail closed.
func renameRawText(text string, renames map[string]string) (string, bool) {
	if text == "" || len(renames) == 0 {
		return text, true
	}
	var b strings.Builder
	b.Grow(len(text))
	changed := false
	var prev byte
	for i := 0; i < len(text); {
		c := text[i]
		switch {
		case c == '/' && i+1 < len(text) && text[i+1] == '/':
			j := i + 2
			for j < len(text) && text[j] != '\n' {
				j++
			}
			b.WriteString(text[i:j])
			i = j
		case c == '/' && i+1 < len(text) && text[i+1] == '*':
			j := i + 2
			for j+1 < len(text) && !(text[j] == '*' && text[j+1] == '/') {
				j++
			}
			if j+1 >= len(text) {
				return "", false
			}
			j += 2
			b.WriteString(text[i:j])
			i = j
		case c == '\'' || c == '"':
			j, ok := skipRawQuoted(text, i, c)
			if !ok {
				return "", false
			}
			b.WriteString(text[i:j])
			i = j
			prev = c
		case c == '`':
			j, ok := skipRawTemplate(text, i)
			if !ok {
				return "", false
			}
			seg := text[i:j]
			if strings.Contains(seg, "${") {
				for name := range renames {
					if mentionsIdent(seg, name) {
						return "", false
					}
				}
			}
			b.WriteString(seg)
			i = j
			prev = '`'
		case rawIdentStart(c):
			j := i + 1
			for j < len(text) && rawIdentByte(text[j]) {
				j++
			}
			tok := text[i:j]
			if repl, ok := renames[tok]; ok {
				key := false
				if prev != '.' {
					k := j
					for k < len(text) && (text[k] == ' ' || text[k] == '\t') {
						k++
					}
					key = k < len(text) && text[k] == ':' && (prev == '{' || prev == ',')
				}
				if prev == '.' || key {
					b.WriteString(tok)
				} else {
					b.WriteString(repl)
					changed = true
				}
			} else {
				b.WriteString(tok)
			}
			i = j
			prev = tok[len(tok)-1]
		default:
			b.WriteByte(c)
			if c != ' ' && c != '\t' && c != '\n' && c != '\r' {
				prev = c
			}
			i++
		}
	}
	if !changed {
		return text, true
	}
	return b.String(), true
}

func rawIdentStart(c byte) bool {
	return c == '_' || c == '$' || c >= 'a' && c <= 'z' || c >= 'A' && c <= 'Z'
}

func rawIdentByte(c byte) bool {
	return rawIdentStart(c) || c >= '0' && c <= '9'
}

func skipRawQuoted(text string, start int, quote byte) (int, bool) {
	for i := start + 1; i < len(text); i++ {
		if text[i] == '\\' {
			i++
			continue
		}
		if text[i] == quote {
			return i + 1, true
		}
	}
	return 0, false
}

func skipRawTemplate(text string, start int) (int, bool) {
	for i := start + 1; i < len(text); i++ {
		if text[i] == '\\' {
			i++
			continue
		}
		if text[i] == '`' {
			return i + 1, true
		}
	}
	return 0, false
}

// rawArgBlocked reports whether raw text mentions name in a form that the
// statement rewriter cannot update. A mentioning raw expression or protocol
// marker is safe because renameExpr rewrites it; verbatim RawStmt text and
// opaque constructs where renameRawText declines are not.
func rawArgBlocked(stmts []Stmt, raw map[string]bool, name string) bool {
	if name == "" || !raw[name] {
		return false
	}
	blocked := false
	probe := map[string]string{name: "_"}
	walkBody(stmts, func(e Expr) {
		if blocked {
			return
		}
		switch x := e.(type) {
		case *Raw:
			if _, ok := renameRawText(x.Text, probe); !ok {
				blocked = true
			}
		case *ProtocolExpr:
			if _, ok := renameRawText(exprString(x), probe); !ok {
				blocked = true
			}
		}
	}, func(text string) {
		if mentionsIdent(text, name) {
			blocked = true
		}
	})
	return blocked
}
