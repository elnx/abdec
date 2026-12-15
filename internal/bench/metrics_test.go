package bench

import (
	"math"
	"testing"
)

func TestCompareIdentical(t *testing.T) {
	src := `import fs from '@ohos.file.fs';
const NAME: string = 'probe';
export class Index {
  timer: number = -1;
  run(): void {
    if (this.timer >= 0) {
      fs.closeSync(this.timer);
    }
  }
}
`
	m := CompareText(src, src)
	if m.Score < 99.999 {
		t.Fatalf("identical score = %f, metrics=%+v", m.Score, m)
	}
	if math.Abs(m.TokenF1-1) > 1e-9 || math.Abs(m.NgramDice-1) > 1e-9 ||
		math.Abs(m.DeclRecall-1) > 1e-9 || math.Abs(m.StringRecall-1) > 1e-9 {
		t.Fatalf("identical components = %+v", m)
	}
}

func TestCompareIgnoresGeneratedNames(t *testing.T) {
	src := `function run(x) { return x + 1; }`
	out := `let a0 = args[0], a1 = args[1];
function run(x) {
  let $t0 = x + 1;
  return $t0;
}`
	m := CompareText(src, out)
	if m.TokenF1 < 0.79 {
		t.Fatalf("token F1 = %f, metrics=%+v", m.TokenF1, m)
	}
	if m.DeclRecall != 1 {
		t.Fatalf("decl recall = %f", m.DeclRecall)
	}
}

func TestCompareDisjoint(t *testing.T) {
	m := CompareText(`const a = 1;`, `class Other { b(): void {} }`)
	if m.Score >= 20 {
		t.Fatalf("disjoint score = %f, metrics=%+v", m.Score, m)
	}
	if m.DeclRecall != 0 {
		t.Fatalf("decl recall = %f", m.DeclRecall)
	}
}

func TestCompareEmptySource(t *testing.T) {
	m := CompareText("// only a comment\n", "class X {}")
	if m.SourceTokens != 0 || m.Score != 0 {
		t.Fatalf("metrics = %+v", m)
	}
}

func TestExtractDeclarations(t *testing.T) {
	src := `const TOP: number = 1;
interface FdInfo { link: string; }
@Entry
@Component
struct Index {
  @State stateText: string = 'x';
  private timer: number = -1;
  aboutToAppear(): void {
    if (this.timer >= 0) { this.refresh(); }
  }
  refresh(): void {}
}
async function getSA(id: number): Promise<void> {}
class Helper {
  static run(): void {}
}
`
	got := extractDeclarations(src)
	want := []string{
		"FdInfo", "Helper", "Index", "TOP", "aboutToAppear", "getSA",
		"refresh", "run", "stateText", "timer",
	}
	if len(got) != len(want) {
		t.Fatalf("declarations = %q, want %q", got, want)
	}
	for i := range want {
		if got[i] != want[i] {
			t.Fatalf("declarations = %q, want %q", got, want)
		}
	}
}
