package decomp

import (
	"os"
	"strings"
	"testing"

	"github.com/elnx/abdec/internal/abc"
	"github.com/elnx/abdec/internal/isa"
)

const generatorStateFixturePath = "../../testdata/generator_state.abc"

func buildGeneratorStateFixture(t *testing.T) string {
	t.Helper()
	data, err := os.ReadFile(generatorStateFixturePath)
	if err != nil {
		t.Fatal(err)
	}
	f, err := abc.Open(data)
	if err != nil {
		t.Fatal(err)
	}
	files, _, _ := BuildProjectWithWorkers(f, "generator_state.abc", "entry", 1)
	if len(files) != 1 {
		t.Fatalf("files = %d, want 1", len(files))
	}
	return string(files[0].Content)
}

func TestGeneratorStateRichFixture(t *testing.T) {
	got := buildGeneratorStateFixture(t)
	if strings.Contains(got, "$resumeMode") {
		t.Fatalf("resume mode marker leaked:\n%s", got)
	}
	for _, op := range []string{"suspendgenerator", "resumegenerator", "getresumemode", "unsupported "} {
		if strings.Contains(got, op) {
			t.Fatalf("fixture still emits %q:\n%s", op, got)
		}
	}
	// Multi-yield generator: both return() and throw() paths stay auditable.
	if strings.Count(got, "generator.return()") < 4 {
		t.Fatalf("missing return-path markers:\n%s", got)
	}
	if strings.Count(got, "generator.throw()") < 4 {
		t.Fatalf("missing throw-path markers:\n%s", got)
	}
	for _, want := range []string{"yield a3;", "try {", "catch ($exception: any)"} {
		if !strings.Contains(got, want) {
			t.Fatalf("missing %q:\n%s", want, got)
		}
	}
	// Multi-await async method with a nested try/catch.
	for _, want := range []string{
		"let $await0 = await a3;",
		"let $await1 = await (1 + $await0);",
		"let $await2 = await foo();",
	} {
		if !strings.Contains(got, want) {
			t.Fatalf("missing %q:\n%s", want, got)
		}
	}
	if strings.Count(got, "generator.throw(): throws the resumed value (resume mode 1)") < 3 {
		t.Fatalf("async awaits lost throw-path markers:\n%s", got)
	}
}

func TestGeneratorFlatGuardReducesAndRestoresRegister(t *testing.T) {
	d := newTestDctx()
	d.cfg = &cfg{
		blocks: []*block{
			{index: 0, insts: []isa.Inst{
				{Insn: isa.Table[0x00c0]},                                                    // getresumemode
				{Insn: isa.Table[0x0061], Values: []isa.Value{regOperand(1)}},                // sta v1
				{Insn: isa.Table[0x0062], Values: []isa.Value{immOperand(1)}},                // ldai 1
				{Insn: isa.Table[0x000f], Values: []isa.Value{immOperand(0), regOperand(1)}}, // eq v1
				{Insn: isa.Table[0x004f], Target: 40, Offset: 30},                            // jeqz normal
			}},
			{index: 1, pred: []int{0}, insts: []isa.Inst{
				{Insn: isa.Table[0x0060], Values: []isa.Value{regOperand(2)}}, // lda v2
				{Insn: isa.Table[0xfe00]},                                     // throw
			}},
			{index: 2, pred: []int{0}, insts: []isa.Inst{
				{Insn: isa.Table[0x0000]}, // ldundefined
			}},
		},
		byOffset:  map[int]int{0: 0, 20: 1, 40: 2},
		reachable: []bool{true, true, true},
		tryAt:     map[int]int{},
		handlerAt: map[int]int{},
		loops:     map[int]*loop{},
	}
	d.env.reg[2] = varExpr("$await0")
	d.need[generatorResumeMode] = true
	d.emitFlatBlock(0)
	d.stmts = d.finishGenerator(d.stmts)
	text := StmtsToString(d.stmts)
	if !strings.Contains(text, "// generator.throw()") {
		t.Fatalf("flat guard marker missing: %q", text)
	}
	if strings.Contains(text, "$resumeMode") {
		t.Fatalf("flat guard leaked $resumeMode: %q", text)
	}
	if !d.emitted[1] {
		t.Fatal("flat guard body block was not consumed")
	}
	if _, still := d.env.reg[1]; still {
		t.Fatalf("resume mode register binding was not restored: %v", d.env.reg[1])
	}
	if d.need[generatorResumeMode] {
		t.Fatal("dangling $resumeMode declaration")
	}
}
