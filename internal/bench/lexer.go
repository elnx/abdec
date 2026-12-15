package bench

import (
	"bytes"
	"regexp"
	"strings"
)

// tokenKind separates identifiers from literals and punctuation so that a
// string "foo" never matches an identifier foo.
type tokenKind uint8

const (
	tokIdent tokenKind = iota
	tokNumber
	tokString
	tokPunct
)

type token struct {
	kind tokenKind
	text string
}

type tokenKey struct {
	kind tokenKind
	text string
}

// lexArkTS is a lossy lexer: comments and whitespace are dropped, strings are
// decoded, and template expressions are lexed as normal tokens. It is not a
// parser; it only produces stable tokens for similarity metrics.
func lexArkTS(src []byte) []token {
	l := &lexer{src: src}
	l.lexAll()
	return l.toks
}

type lexer struct {
	src  []byte
	i    int
	toks []token
}

func (l *lexer) lexAll() {
	for l.i < len(l.src) {
		c := l.src[l.i]
		switch {
		case isSpace(c):
			l.i++
		case c == '/' && l.peek(1) == '/':
			l.lineComment()
		case c == '/' && l.peek(1) == '*':
			l.blockComment()
		case c == '\'' || c == '"':
			l.lexString(c)
		case c == '`':
			l.lexTemplate()
		case isIdentStart(c):
			l.lexIdent()
		case isDigit(c) || (c == '.' && isDigit(l.peek(1))):
			l.lexNumber()
		default:
			l.lexPunct()
		}
	}
}

func (l *lexer) peek(off int) byte {
	if l.i+off >= len(l.src) {
		return 0
	}
	return l.src[l.i+off]
}

func (l *lexer) lineComment() {
	l.i += 2
	for l.i < len(l.src) && l.src[l.i] != '\n' {
		l.i++
	}
}

func (l *lexer) blockComment() {
	l.i += 2
	for l.i+1 < len(l.src) {
		if l.src[l.i] == '*' && l.src[l.i+1] == '/' {
			l.i += 2
			return
		}
		l.i++
	}
	l.i = len(l.src)
}

func (l *lexer) lexIdent() {
	start := l.i
	for l.i < len(l.src) && isIdentPart(l.src[l.i]) {
		l.i++
	}
	l.toks = append(l.toks, token{tokIdent, string(l.src[start:l.i])})
}

func (l *lexer) lexNumber() {
	start := l.i
	if l.src[l.i] == '0' && l.i+1 < len(l.src) {
		switch l.src[l.i+1] {
		case 'x', 'X':
			l.i += 2
			for l.i < len(l.src) && (isHex(l.src[l.i]) || l.src[l.i] == '_') {
				l.i++
			}
			l.emitNumber(start)
			return
		case 'b', 'B':
			l.i += 2
			for l.i < len(l.src) && (l.src[l.i] == '0' || l.src[l.i] == '1' || l.src[l.i] == '_') {
				l.i++
			}
			l.emitNumber(start)
			return
		case 'o', 'O':
			l.i += 2
			for l.i < len(l.src) && (l.src[l.i] >= '0' && l.src[l.i] <= '7' || l.src[l.i] == '_') {
				l.i++
			}
			l.emitNumber(start)
			return
		}
	}
	for l.i < len(l.src) && (isDigit(l.src[l.i]) || l.src[l.i] == '_') {
		l.i++
	}
	if l.i < len(l.src) && l.src[l.i] == '.' && isDigit(l.peek(1)) {
		l.i++
		for l.i < len(l.src) && (isDigit(l.src[l.i]) || l.src[l.i] == '_') {
			l.i++
		}
	}
	if l.i < len(l.src) && (l.src[l.i] == 'e' || l.src[l.i] == 'E') {
		j := l.i + 1
		if j < len(l.src) && (l.src[j] == '+' || l.src[j] == '-') {
			j++
		}
		if j < len(l.src) && isDigit(l.src[j]) {
			l.i = j + 1
			for l.i < len(l.src) && (isDigit(l.src[l.i]) || l.src[l.i] == '_') {
				l.i++
			}
		}
	}
	l.emitNumber(start)
}

func (l *lexer) emitNumber(start int) {
	if l.i < len(l.src) && l.src[l.i] == 'n' {
		l.i++
	}
	l.toks = append(l.toks, token{tokNumber, string(l.src[start:l.i])})
}

func (l *lexer) lexString(q byte) {
	l.i++
	var b strings.Builder
	for l.i < len(l.src) {
		c := l.src[l.i]
		if c == q {
			l.i++
			break
		}
		if c == '\\' {
			l.escape(&b)
			continue
		}
		b.WriteByte(c)
		l.i++
	}
	l.toks = append(l.toks, token{tokString, b.String()})
}

func (l *lexer) lexTemplate() {
	l.i++
	var b strings.Builder
	for l.i < len(l.src) {
		c := l.src[l.i]
		if c == '\\' {
			l.escape(&b)
			continue
		}
		if c == '`' {
			l.i++
			break
		}
		if c == '$' && l.peek(1) == '{' {
			l.flushString(&b)
			l.i += 2
			l.lexTemplateExpr(1)
			continue
		}
		b.WriteByte(c)
		l.i++
	}
	l.flushString(&b)
}

func (l *lexer) flushString(b *strings.Builder) {
	if b.Len() == 0 {
		return
	}
	l.toks = append(l.toks, token{tokString, b.String()})
	b.Reset()
}

// lexTemplateExpr lexes the inside of ${...} until the matching closing brace.
// It consumes the closing brace but not the opening one.
func (l *lexer) lexTemplateExpr(depth int) {
	for l.i < len(l.src) {
		c := l.src[l.i]
		switch {
		case c == '{':
			depth++
			l.toks = append(l.toks, token{tokPunct, "{"})
			l.i++
		case c == '}':
			depth--
			l.i++
			if depth == 0 {
				return
			}
			l.toks = append(l.toks, token{tokPunct, "}"})
		case c == '\'' || c == '"':
			l.lexString(c)
		case c == '`':
			l.lexTemplate()
		case c == '/' && l.peek(1) == '/':
			l.lineComment()
		case c == '/' && l.peek(1) == '*':
			l.blockComment()
		case isSpace(c):
			l.i++
		case isIdentStart(c):
			l.lexIdent()
		case isDigit(c) || (c == '.' && isDigit(l.peek(1))):
			l.lexNumber()
		default:
			l.lexPunct()
		}
	}
}

func (l *lexer) escape(b *strings.Builder) {
	l.i++ // backslash
	if l.i >= len(l.src) {
		return
	}
	c := l.src[l.i]
	switch c {
	case 'n':
		b.WriteByte('\n')
		l.i++
	case 'r':
		b.WriteByte('\r')
		l.i++
	case 't':
		b.WriteByte('\t')
		l.i++
	case 'b':
		b.WriteByte('\b')
		l.i++
	case 'f':
		b.WriteByte('\f')
		l.i++
	case 'v':
		b.WriteByte('\v')
		l.i++
	case '0':
		b.WriteByte(0)
		l.i++
	case '\n':
		l.i++
	case '\r':
		l.i++
		if l.i < len(l.src) && l.src[l.i] == '\n' {
			l.i++
		}
	case 'x':
		if l.i+2 < len(l.src) && isHex(l.src[l.i+1]) && isHex(l.src[l.i+2]) {
			b.WriteByte(hexVal(l.src[l.i+1])<<4 | hexVal(l.src[l.i+2]))
			l.i += 3
		} else {
			b.WriteByte(c)
			l.i++
		}
	case 'u':
		if l.i+1 < len(l.src) && l.src[l.i+1] == '{' {
			j := l.i + 2
			v := 0
			for j < len(l.src) && isHex(l.src[j]) {
				v = v<<4 | int(hexVal(l.src[j]))
				j++
			}
			if j < len(l.src) && l.src[j] == '}' {
				b.WriteRune(rune(v))
				l.i = j + 1
				return
			}
		}
		if l.i+4 < len(l.src) && isHex(l.src[l.i+1]) && isHex(l.src[l.i+2]) &&
			isHex(l.src[l.i+3]) && isHex(l.src[l.i+4]) {
			v := int(hexVal(l.src[l.i+1]))<<12 | int(hexVal(l.src[l.i+2]))<<8 |
				int(hexVal(l.src[l.i+3]))<<4 | int(hexVal(l.src[l.i+4]))
			b.WriteRune(rune(v))
			l.i += 5
			return
		}
		b.WriteByte(c)
		l.i++
	default:
		b.WriteByte(c)
		l.i++
	}
}

var punctTokens = [][]byte{
	[]byte(">>>="),
	[]byte("..."), []byte("==="), []byte("!=="), []byte("**="), []byte("<<="), []byte(">>="),
	[]byte(">>>"), []byte("&&="), []byte("||="), []byte("??="),
	[]byte("=>"), []byte("=="), []byte("!="), []byte("<="), []byte(">="), []byte("&&"),
	[]byte("||"), []byte("??"), []byte("?."), []byte("++"), []byte("--"), []byte("+="),
	[]byte("-="), []byte("*="), []byte("/="), []byte("%="), []byte("&="), []byte("|="),
	[]byte("^="), []byte("<<"), []byte(">>"), []byte("**"),
}

func (l *lexer) lexPunct() {
	for _, p := range punctTokens {
		if bytes.HasPrefix(l.src[l.i:], p) {
			l.toks = append(l.toks, token{tokPunct, string(p)})
			l.i += len(p)
			return
		}
	}
	l.toks = append(l.toks, token{tokPunct, string(l.src[l.i])})
	l.i++
}

func isSpace(c byte) bool {
	switch c {
	case ' ', '\t', '\n', '\r', '\v', '\f':
		return true
	}
	return false
}

func isDigit(c byte) bool { return c >= '0' && c <= '9' }

func isHex(c byte) bool {
	return isDigit(c) || c >= 'a' && c <= 'f' || c >= 'A' && c <= 'F'
}

func hexVal(c byte) byte {
	switch {
	case c >= '0' && c <= '9':
		return c - '0'
	case c >= 'a' && c <= 'f':
		return c - 'a' + 10
	case c >= 'A' && c <= 'F':
		return c - 'A' + 10
	}
	return 0
}

func isIdentStart(c byte) bool {
	return c == '_' || c == '$' || c >= 0x80 || c >= 'a' && c <= 'z' || c >= 'A' && c <= 'Z'
}

func isIdentPart(c byte) bool {
	return isIdentStart(c) || isDigit(c)
}

// argsPrologueRE removes the synthetic "let a0 = args[0], ...;" lines that the
// decompiler inserts at the start of every method. They do not correspond to
// source statements and would distort both precision and n-gram overlap.
var argsPrologueRE = regexp.MustCompile(
	`(?m)^[ \t]*let a[0-9]+ = args\[[0-9]+\](?:, a[0-9]+ = args\[[0-9]+\])*;[ \t]*\r?\n?`,
)

func stripDecompilerArtifacts(s string) string {
	return argsPrologueRE.ReplaceAllString(s, "")
}

// significantTokens drops compiler-generated identifiers that carry no source
// meaning. Punctuation and literals are always retained.
func significantTokens(toks []token) []token {
	out := toks[:0:0]
	for _, t := range toks {
		if t.kind == tokIdent && !significantIdent(t.text) {
			continue
		}
		out = append(out, t)
	}
	return out
}

func significantIdent(s string) bool {
	if s == "" || s == "args" {
		return false
	}
	if s[0] == '$' {
		return false
	}
	if len(s) > 1 && s[0] == 'a' {
		allDigits := true
		for i := 1; i < len(s); i++ {
			if !isDigit(s[i]) {
				allDigits = false
				break
			}
		}
		if allDigits {
			return false
		}
	}
	return true
}
