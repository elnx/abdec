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
	_, asyncPart, found := strings.Cut(got, "async function af2(...args: any[]): any {\n")
	if !found {
		t.Fatalf("generator method missing:\n%s", got)
	}
	if i := strings.Index(asyncPart, "\nfunction gen2("); i >= 0 {
		asyncPart = asyncPart[:i]
	}
	if strings.Contains(asyncPart, "generator.throw()") || strings.Contains(asyncPart, "generator.return()") {
		t.Fatalf("async awaits kept resume guard markers:\n%s", asyncPart)
	}
	if strings.Contains(asyncPart, "$resumeMode") {
		t.Fatalf("async awaits leaked $resumeMode:\n%s", asyncPart)
	}
	for _, want := range []string{
		"let $await0 = await a3;",
		"let $await2 = await foo();",
		"catch ($exception: any)",
		"console.log($exception)",
	} {
		if !strings.Contains(asyncPart, want) {
			t.Fatalf("async part missing %q:\n%s", want, asyncPart)
		}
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

func TestFinishGeneratorSuppressesAsyncAwaitMarkers(t *testing.T) {
	keep := &ExprStmt{Value: varExpr("keep")}
	awaitThrow := &If{
		Cond: resumeModeCondition("==", 1, true),
		Then: []Stmt{&Throw{Value: varExpr("$await0")}},
	}
	corruptedAwait := &If{
		Cond: &Bin{Op: "==", L: varExpr("$lex0_2"), R: varExpr("$resumeMode")},
		Then: []Stmt{&Throw{Value: varExpr("$await1")}},
	}
	awaitReturn := &If{
		Cond: resumeModeCondition("==", 0, true),
		Then: []Stmt{&Return{Value: varExpr("$await2")}},
	}
	for name, guard := range map[string]*If{
		"throw": awaitThrow, "corrupted throw": corruptedAwait, "return": awaitReturn,
	} {
		t.Run(name, func(t *testing.T) {
			d := newTestDctx()
			d.features.Async = true
			d.need[generatorResumeMode] = true
			got := d.finishGenerator([]Stmt{guard, keep})
			text := StmtsToString(got)
			if strings.Contains(text, "generator.") || strings.Contains(text, "$resume") {
				t.Fatalf("async await guard marker leaked: %q", text)
			}
			if !strings.Contains(text, "keep;") {
				t.Fatalf("real statements were lost: %q", text)
			}
			if len(d.need) != 0 {
				t.Fatalf("dangling declarations: %v", d.need)
			}
		})
	}
}

func TestFinishGeneratorSuppressesNestedAsyncAwaitGuards(t *testing.T) {
	guard := func() Stmt {
		return &If{
			Cond: resumeModeCondition("==", 1, false),
			Then: []Stmt{&Throw{Value: varExpr("$await0")}},
		}
	}
	d := newTestDctx()
	d.features.Async = true
	d.need[generatorResumeMode] = true
	got := d.finishGenerator([]Stmt{&Try{
		Body:    []Stmt{&ExprStmt{Value: varExpr("keep")}, guard()},
		Catches: []Catch{{Param: "$e", Body: []Stmt{guard()}}},
	}})
	text := StmtsToString(got)
	if strings.Contains(text, "generator.") || strings.Contains(text, "$resume") {
		t.Fatalf("nested async await guard marker leaked: %q", text)
	}
	if !strings.Contains(text, "keep;") {
		t.Fatalf("real statements were lost: %q", text)
	}
	if len(d.need) != 0 {
		t.Fatalf("dangling declarations: %v", d.need)
	}
}

func TestFinishGeneratorKeepsAsyncGeneratorYieldMarkers(t *testing.T) {
	d := newTestDctx()
	d.features.Async = true
	d.need[generatorResumeValue] = true
	d.need[generatorResumeMode] = true
	got := d.finishGenerator([]Stmt{&If{
		Cond: resumeModeCondition("==", 1, true),
		Then: []Stmt{&Throw{Value: varExpr("$resume")}},
	}})
	text := StmtsToString(got)
	if !strings.Contains(text, "// generator.throw()") {
		t.Fatalf("async generator yield marker was dropped: %q", text)
	}
	if len(d.need) != 0 {
		t.Fatalf("dangling declarations: %v", d.need)
	}
}

// TestGeneratorAsyncCatchKeepsNormalContinuation pins two async-path fixes:
// the compiler's implicit rejection wrapper is not a source try, and the inner
// catch handler's recorded span must not swallow the function's completion
// return on the normal path.
func TestGeneratorAsyncCatchKeepsNormalContinuation(t *testing.T) {
	f, m := openAbcMethod(t, generatorStateFixturePath, "#*#af2")
	res, err := Method(f, m)
	if err != nil {
		t.Fatal(err)
	}
	src := StmtsToString(res.Stmts)
	if got := strings.Count(src, "try {"); got != 1 {
		t.Fatalf("try statements = %d, want 1 (implicit async reject wrapper elided):\n%s", got, src)
	}
	want := "} catch ($exception: any) {\n  console.log($exception);\n}\nreturn $await1;"
	if !strings.Contains(src, want) {
		t.Fatalf("catch body swallowed the normal continuation:\n%s", src)
	}
	if strings.Contains(src, "return $exception;") {
		t.Fatalf("implicit async rejection was emitted as a catch:\n%s", src)
	}
}

func TestGeneratorYieldResumeLocals(t *testing.T) {
	f, m := openAbcMethod(t, generatorStateFixturePath, "#*#gen2")
	res, err := Method(f, m)
	if err != nil {
		t.Fatal(err)
	}
	src := StmtsToString(res.Stmts)
	for _, want := range []string{
		"let $resume0 = yield a3;",
		"let $resume1 = yield (1 + $resume0);",
		"return $resume1;",
		"yield $exception;",
	} {
		if !strings.Contains(src, want) {
			t.Fatalf("missing %q:\n%s", want, src)
		}
	}
	if mentionsIdent(src, "$resume") {
		t.Fatalf("unassigned $resume fallback marker leaked:\n%s", src)
	}
	for _, bad := range []string{"let $resume: any;", "return $resume;"} {
		if strings.Contains(src, bad) {
			t.Fatalf("distinct resume values were conflated (%q):\n%s", bad, src)
		}
	}
}

func TestAsyncRejectHandlerClassifier(t *testing.T) {
	f, m := openAbcMethod(t, generatorStateFixturePath, "#*#af2")
	c := buildCFG(f, m.Code.Bytes, m.Code.TryBlocks)
	d := newTestDctx()
	d.cfg = c
	var outer, inner tryCatch
	for _, reg := range c.tries {
		for _, h := range reg.catches {
			switch h.start {
			case 10:
				outer = h
			case 8:
				inner = h
			}
		}
	}
	if !d.asyncRejectOnly(outer) {
		t.Fatal("implicit async rejection handler was not classified")
	}
	if d.rethrowOnly(outer) {
		t.Fatal("reject handler must not be a plain rethrow")
	}
	if d.asyncRejectOnly(inner) {
		t.Fatal("user catch handler was misclassified as async rejection")
	}
}

func TestAsyncRejectClassifierRejectsUserCatch(t *testing.T) {
	m := probeTryMethod("user_return_catch", []byte{
		0x00,       // ldundefined (protected start 0)
		0x61, 0x00, // sta v0
		0x65,       // returnundefined (protected end 4)
		0x61, 0x00, // sta v0 (handler)
		0x60, 0x00, // lda v0
		0x64, // return
	}, []abc.TryBlock{{
		StartPC: 0,
		Length:  4,
		Catches: []abc.CatchBlock{{HandlerPC: 4, CodeSize: 5}},
	}})
	c := buildCFG(&abc.File{}, m.Code.Bytes, m.Code.TryBlocks)
	if len(c.tries) == 0 || len(c.tries[0].catches) == 0 {
		t.Fatal("handler metadata missing")
	}
	if pureAsyncRejectHandler(c, c.tries[0].catches[0]) {
		t.Fatal("plain catch returning the exception was classified as async rejection")
	}
}
