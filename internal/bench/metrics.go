package bench

import (
	"regexp"
	"sort"
)

// FileMetrics scores one (original source, decompiled output) pair. All
// component values are in [0,1]; Score is the weighted value in [0,100].
type FileMetrics struct {
	SourceTokens   int     `json:"source_tokens"`
	OutputTokens   int     `json:"output_tokens"`
	TokenRecall    float64 `json:"token_recall"`
	TokenPrecision float64 `json:"token_precision"`
	TokenF1        float64 `json:"token_f1"`
	NgramDice      float64 `json:"ngram_dice"`
	Declarations   int     `json:"declarations"`
	DeclRecall     float64 `json:"decl_recall"`
	Strings        int     `json:"strings"`
	StringRecall   float64 `json:"string_recall"`
	Score          float64 `json:"score"`
	// Audit holds informational residual/scaffolding metrics. It is excluded
	// from compositeScore and does not alter any existing similarity field.
	Audit AuditMetrics `json:"audit"`
}

const (
	weightTokenF1 = 0.30
	weightNgram   = 0.20
	weightDecl    = 0.30
	weightString  = 0.20
)

// CompareText compares one source file with its decompiled counterpart.
func CompareText(source, output string) FileMetrics {
	var m FileMetrics
	srcTokens := lexArkTS([]byte(source))
	outTokens := lexArkTS([]byte(stripDecompilerArtifacts(output)))

	m.Audit = measureAuditMetrics(output, outTokens)

	src := significantTokens(srcTokens)
	out := significantTokens(outTokens)
	m.SourceTokens = len(src)
	m.OutputTokens = len(out)

	srcCounts := multiset(src)
	outCounts := multiset(out)
	inter := intersectionCount(srcCounts, outCounts)
	if len(src) > 0 {
		m.TokenRecall = float64(inter) / float64(len(src))
	}
	if len(out) > 0 {
		m.TokenPrecision = float64(inter) / float64(len(out))
	}
	if m.TokenRecall+m.TokenPrecision > 0 {
		m.TokenF1 = 2 * m.TokenRecall * m.TokenPrecision / (m.TokenRecall + m.TokenPrecision)
	}

	m.NgramDice = ngramDice(src, out, 4)

	decls := extractDeclarations(source)
	m.Declarations = len(decls)
	if len(decls) > 0 {
		outIdents := identifierSet(outTokens)
		hit := 0
		for _, d := range decls {
			if outIdents[d] {
				hit++
			}
		}
		m.DeclRecall = float64(hit) / float64(len(decls))
	}

	srcStrings := stringMultiset(srcTokens)
	outStrings := stringMultiset(outTokens)
	m.Strings = totalCount(srcStrings)
	if m.Strings > 0 {
		m.StringRecall = float64(intersectionCount(srcStrings, outStrings)) / float64(m.Strings)
	}

	m.Score = compositeScore(m)
	return m
}

func compositeScore(m FileMetrics) float64 {
	if m.SourceTokens == 0 {
		return 0
	}
	sum, weight := 0.0, 0.0
	add := func(v, w float64) {
		sum += v * w
		weight += w
	}
	add(m.TokenF1, weightTokenF1)
	add(m.NgramDice, weightNgram)
	if m.Declarations > 0 {
		add(m.DeclRecall, weightDecl)
	}
	if m.Strings > 0 {
		add(m.StringRecall, weightString)
	}
	if weight == 0 {
		return 0
	}
	return 100 * sum / weight
}

func multiset(toks []token) map[tokenKey]int {
	m := make(map[tokenKey]int, len(toks))
	for _, t := range toks {
		m[tokenKey{t.kind, t.text}]++
	}
	return m
}

func intersectionCount(a, b map[tokenKey]int) int {
	n := 0
	for k, av := range a {
		if bv, ok := b[k]; ok {
			n += min(av, bv)
		}
	}
	return n
}

func totalCount(m map[tokenKey]int) int {
	n := 0
	for _, v := range m {
		n += v
	}
	return n
}

func stringMultiset(toks []token) map[tokenKey]int {
	m := map[tokenKey]int{}
	for _, t := range toks {
		if t.kind == tokString && t.text != "" {
			m[tokenKey{tokString, t.text}]++
		}
	}
	return m
}

func identifierSet(toks []token) map[string]bool {
	// Use every identifier, including decompiler-generated ones. A source
	// declaration is only "recovered" if its real name survives somewhere.
	m := make(map[string]bool, len(toks))
	for _, t := range toks {
		if t.kind == tokIdent {
			m[t.text] = true
		}
	}
	return m
}

const (
	fnvOffset64 = 14695981039346656037
	fnvPrime64  = 1099511628211
)

func ngramDice(a, b []token, k int) float64 {
	if len(a) == 0 && len(b) == 0 {
		return 1
	}
	if k > len(a) {
		k = len(a)
	}
	if k > len(b) {
		k = len(b)
	}
	if k == 0 {
		return 0
	}
	ac := ngramCounts(a, k)
	bc := ngramCounts(b, k)
	inter := 0
	for h, av := range ac {
		if bv, ok := bc[h]; ok {
			inter += min(av, bv)
		}
	}
	total := totalIntMap(ac) + totalIntMap(bc)
	if total == 0 {
		return 0
	}
	return 2 * float64(inter) / float64(total)
}

func ngramCounts(toks []token, k int) map[uint64]int {
	if k <= 0 || len(toks) < k {
		return nil
	}
	m := make(map[uint64]int, len(toks)-k+1)
	for i := 0; i+k <= len(toks); i++ {
		h := uint64(fnvOffset64)
		for j := i; j < i+k; j++ {
			h = tokenHash(h, toks[j])
		}
		m[h]++
	}
	return m
}

func tokenHash(h uint64, t token) uint64 {
	h ^= uint64(t.kind) + 1
	h *= fnvPrime64
	for i := range len(t.text) {
		h ^= uint64(t.text[i])
		h *= fnvPrime64
	}
	h ^= 0xff
	h *= fnvPrime64
	return h
}

func totalIntMap(m map[uint64]int) int {
	n := 0
	for _, v := range m {
		n += v
	}
	return n
}

var declPatterns = []*regexp.Regexp{
	// class / interface / enum / struct / function / namespace
	regexp.MustCompile(`(?m)^[ \t]*(?:export[ \t]+)?(?:default[ \t]+)?(?:declare[ \t]+)?(?:abstract[ \t]+)?(?:async[ \t]+)?(?:class|interface|enum|struct|function|namespace)[ \t]+([A-Za-z_$][A-Za-z0-9_$]*)`),
	// const / let / var
	regexp.MustCompile(`(?m)^[ \t]*(?:export[ \t]+)?(?:const|let|var)[ \t]+([A-Za-z_$][A-Za-z0-9_$]*)`),
	// decorated field
	regexp.MustCompile(`(?m)^[ \t]*@[A-Za-z_$][A-Za-z0-9_$]*(?:\([^)\n]*\))?[ \t]+(?:private[ \t]+|public[ \t]+|protected[ \t]+|readonly[ \t]+|static[ \t]+)*([A-Za-z_$][A-Za-z0-9_$]*)[ \t]*[:=]`),
	// field with an access modifier
	regexp.MustCompile(`(?m)^[ \t]*(?:private[ \t]+|public[ \t]+|protected[ \t]+|readonly[ \t]+|static[ \t]+)+([A-Za-z_$][A-Za-z0-9_$]*)[ \t]*[:=]`),
	// method: name(...) { or name(...): Type {
	regexp.MustCompile(`(?m)^[ \t]*(?:@[A-Za-z_$][A-Za-z0-9_$]*(?:\([^)\n]*\))?[ \t]+)*(?:(?:private|public|protected|static|async|readonly|override|get|set)[ \t]+)*([A-Za-z_$][A-Za-z0-9_$]*)[ \t]*\([^;\n]*\)[ \t]*(?::[^{\n]+)?\{`),
}

var nonDeclNames = map[string]bool{
	"if": true, "for": true, "while": true, "switch": true, "catch": true,
	"return": true, "else": true, "do": true, "try": true, "finally": true,
	"with": true, "super": true, "new": true, "typeof": true, "await": true,
	"yield": true, "import": true, "export": true, "default": true,
	"extends": true, "implements": true, "interface": true, "enum": true,
	"namespace": true, "struct": true, "let": true, "const": true, "var": true,
	"function": true, "class": true, "throw": true, "delete": true, "void": true,
	"in": true, "of": true, "instanceof": true, "case": true,
}

// extractDeclarations returns unique source-level names that a reader expects
// to see in the decompiled output: classes, functions, methods, fields, and
// top-level bindings.
func extractDeclarations(source string) []string {
	seen := map[string]bool{}
	for _, re := range declPatterns {
		for _, m := range re.FindAllStringSubmatch(source, -1) {
			if len(m) < 2 {
				continue
			}
			name := m[1]
			if name == "" || nonDeclNames[name] {
				continue
			}
			seen[name] = true
		}
	}
	out := make([]string, 0, len(seen))
	for name := range seen {
		out = append(out, name)
	}
	sort.Strings(out)
	return out
}
