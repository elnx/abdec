package bench

import (
	"reflect"
	"testing"
)

func TestLexArkTS(t *testing.T) {
	src := []byte(`
// comment class Fake
/* block let nope = 1 */
@Entry
@Component
struct Index {
  @State text: string = 'a\nb';
  run(): void {
    const t = ` + "`" + `x${this.text}y` + "`" + `;
    if (this.text === "ok") { this.n = 0x1f; }
  }
}
`)
	var texts []string
	for _, tok := range lexArkTS(src) {
		texts = append(texts, tok.text)
	}
	want := []string{
		"@", "Entry", "@", "Component", "struct", "Index", "{",
		"@", "State", "text", ":", "string", "=", "a\nb", ";",
		"run", "(", ")", ":", "void", "{",
		"const", "t", "=", "x", "this", ".", "text", "y", ";",
		"if", "(", "this", ".", "text", "===", "ok", ")", "{",
		"this", ".", "n", "=", "0x1f", ";", "}", "}", "}",
	}
	if !reflect.DeepEqual(texts, want) {
		t.Fatalf("tokens:\n got %q\nwant %q", texts, want)
	}
}

func TestStripArtifactsAndSignificance(t *testing.T) {
	out := stripDecompilerArtifacts("let a0 = args[0], a1 = args[1];\nlet $t0 = x;\n")
	toks := significantTokens(lexArkTS([]byte(out)))
	var names []string
	for _, tok := range toks {
		if tok.kind == tokIdent {
			names = append(names, tok.text)
		}
	}
	if !reflect.DeepEqual(names, []string{"let", "x"}) {
		t.Fatalf("identifiers = %q", names)
	}
}
