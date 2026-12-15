package decomp

import (
	"os"
	"strings"
	"testing"

	"github.com/elnx/abdec/internal/abc"
)

const generatorFixturePath = "../../testdata/opcodes_generator.abc"

// decompileGeneratorFixture decompiles one method of the generator fixture.
func decompileGeneratorFixture(t *testing.T, name string) string {
	t.Helper()
	f := openGeneratorFixture(t)
	for _, c := range f.Classes {
		for _, m := range c.Methods {
			if m.Name != name {
				continue
			}
			res, err := Method(f, m)
			if err != nil {
				t.Fatalf("decompile %s: %v", name, err)
			}
			return StmtsToString(res.Stmts)
		}
	}
	t.Fatalf("method %s not found", name)
	return ""
}

func openGeneratorFixture(t *testing.T) *abc.File {
	t.Helper()
	data, err := os.ReadFile(generatorFixturePath)
	if err != nil {
		t.Fatal(err)
	}
	f, err := abc.Open(data)
	if err != nil {
		t.Fatal(err)
	}
	return f
}

// buildGeneratorFixture renders the fixture through the project pipeline so
// signature modifiers and declarations are included.
func buildGeneratorFixture(t *testing.T) string {
	t.Helper()
	files, _, _ := BuildProjectWithWorkers(openGeneratorFixture(t), "opcodes_generator.abc", "entry", 1)
	if len(files) != 1 {
		t.Fatalf("files = %d, want 1", len(files))
	}
	return string(files[0].Content)
}

func TestGeneratorOpsNoUnsupportedComments(t *testing.T) {
	f := openGeneratorFixture(t)
	methods := 0
	for _, c := range f.Classes {
		for _, m := range c.Methods {
			res, err := Method(f, m)
			if err != nil {
				t.Fatalf("decompile %s: %v", m.Name, err)
			}
			methods++
			got := StmtsToString(res.Stmts)
			if strings.Contains(got, "unsupported ") {
				t.Fatalf("%s left an unsupported comment:\n%s", m.Name, got)
			}
			for _, op := range []string{"suspendgenerator", "resumegenerator", "getresumemode"} {
				if strings.Contains(got, "unsupported "+op) {
					t.Fatalf("%s left an unsupported %s comment:\n%s", m.Name, op, got)
				}
				if strings.Contains(got, op) {
					t.Fatalf("%s still emits the raw opcode %q:\n%s", m.Name, op, got)
				}
			}
		}
	}
	if methods == 0 {
		t.Fatal("fixture has no methods")
	}
}

func TestGeneratorAsyncMethodKeepsAwait(t *testing.T) {
	got := decompileGeneratorFixture(t, "#*#af")
	if !strings.Contains(got, "await foo();") {
		t.Fatalf("await result was not lowered:\n%s", got)
	}
	if strings.Contains(got, "let $await0 = await foo();") {
		t.Fatalf("unused await result kept a named temporary:\n%s", got)
	}
	if !strings.Contains(got, "return 1;") {
		t.Fatalf("return was lost:\n%s", got)
	}
	if strings.Count(got, "await foo()") != 1 {
		t.Fatalf("await duplicated:\n%s", got)
	}
	if strings.Contains(got, "$resume") || strings.Contains(got, "$resumeMode") {
		t.Fatalf("resume marker leaked into async method:\n%s", got)
	}
	if strings.Contains(got, "generator.throw()") || strings.Contains(got, "generator.return()") {
		t.Fatalf("async await kept a resume guard marker:\n%s", got)
	}
}

func TestGeneratorAsyncSignature(t *testing.T) {
	got := buildGeneratorFixture(t)
	if !strings.Contains(got, "\nasync function af(...args: any[]): any {\n") {
		t.Fatalf("async modifier missing from awaited method:\n%s", got)
	}
	if !strings.Contains(got, "\nfunction f(...args: any[]): any {\n") {
		t.Fatalf("ordinary module function gained a modifier:\n%s", got)
	}
	if strings.Contains(got, "async gen") {
		t.Fatalf("generator without await was marked async:\n%s", got)
	}
	// Do not guess generator `*` syntax: yields are lowered in the body, but
	// the signature stays a plain method signature to avoid invalid output.
	if strings.Contains(got, "function*") || strings.Contains(got, " *gen") {
		t.Fatalf("unexpected generator signature guess:\n%s", got)
	}
}

func TestGeneratorMethodLowersYields(t *testing.T) {
	got := decompileGeneratorFixture(t, "#*#gen")
	if !strings.Contains(got, "yield 1;") || !strings.Contains(got, "yield 2;") {
		t.Fatalf("yields were lost:\n%s", got)
	}
	if strings.Contains(got, "$resume") || strings.Contains(got, "$resumeMode") {
		t.Fatalf("resume marker leaked into generator:\n%s", got)
	}
	if strings.Contains(got, "throw $resume") {
		t.Fatalf("state-machine throw guard was kept:\n%s", got)
	}
	if !strings.Contains(got, "return") {
		t.Fatalf("return was lost:\n%s", got)
	}
	if gotCount := strings.Count(got, "generator.throw()"); gotCount != 3 {
		t.Fatalf("throw-path markers = %d, want 3:\n%s", gotCount, got)
	}
	if gotCount := strings.Count(got, "generator.return()"); gotCount != 3 {
		t.Fatalf("return-path markers = %d, want 3:\n%s", gotCount, got)
	}
}

func TestGeneratorOrdinaryMethodUnchanged(t *testing.T) {
	got := decompileGeneratorFixture(t, "#*#f")
	if want := "let x = gen();\nreturn x.next();\n"; got != want {
		t.Fatalf("statements = %q, want %q", got, want)
	}
	for _, marker := range []string{"$resume", "$resumeMode", "yield", "await"} {
		if strings.Contains(got, marker) {
			t.Fatalf("ordinary method contains %q:\n%s", marker, got)
		}
	}
}

func TestSuspendGeneratorEmitsYield(t *testing.T) {
	d := newTestDctx()
	d.env.acc = varExpr("v1")
	if !d.execGeneratorOp(testInst(0x00c3, regOperand(1))) {
		t.Fatal("suspendgenerator not handled")
	}
	if got, want := StmtsToString(d.stmts), "let $resume0 = yield v1;\n"; got != want {
		t.Fatalf("statements = %q, want %q", got, want)
	}
	if got, want := exprString(d.acc()), "undefined"; got != want {
		t.Fatalf("acc = %s, want %s", got, want)
	}
	// The fresh local is the value the consumer passes back to next().
	if d.generatorPending != "$resume0" {
		t.Fatalf("pending = %q, want $resume0", d.generatorPending)
	}
	if !d.decls["$resume0"] {
		t.Fatal("$resume0 was not recorded as declared")
	}
}

func TestSuspendGeneratorEmitsAwaitOnce(t *testing.T) {
	d := newTestDctx()
	d.env.acc = &Await{X: &Call{Callee: varExpr("foo")}}
	if !d.execGeneratorOp(testInst(0x00c3, regOperand(1))) {
		t.Fatal("suspendgenerator not handled")
	}
	got := StmtsToString(d.stmts)
	if want := "let $await0 = await foo();\n"; got != want {
		t.Fatalf("statements = %q, want %q", got, want)
	}
	if strings.Count(got, "await ") != 1 {
		t.Fatalf("await emitted more than once: %q", got)
	}
	if d.generatorPending != "$await0" {
		t.Fatalf("pending = %q, want $await0", d.generatorPending)
	}
	if !d.decls["$await0"] {
		t.Fatal("$await0 was not recorded as declared")
	}
}

func TestSuspendGeneratorAwaitNamesUnique(t *testing.T) {
	d := newTestDctx()
	d.decls["$await0"] = true // a pre-existing declaration forces skipping.

	d.env.acc = &Await{X: &Call{Callee: varExpr("a")}}
	d.execGeneratorOp(testInst(0x00c3, regOperand(1)))
	d.execGeneratorOp(testInst(0x00bf))
	if got, want := exprString(d.acc()), "$await1"; got != want {
		t.Fatalf("resumed acc = %s, want %s", got, want)
	}

	d.env.acc = &Await{X: &Call{Callee: varExpr("b")}}
	d.execGeneratorOp(testInst(0x00c3, regOperand(1)))
	d.execGeneratorOp(testInst(0x00bf))
	if got, want := exprString(d.acc()), "$await2"; got != want {
		t.Fatalf("second resumed acc = %s, want %s", got, want)
	}

	want := "let $await1 = await a();\nlet $await2 = await b();\n"
	if got := StmtsToString(d.stmts); got != want {
		t.Fatalf("statements = %q, want %q", got, want)
	}
}

func TestSuspendGeneratorDropsUndefinedAndIntrinsicValues(t *testing.T) {
	for _, value := range []Expr{undefinedExpr(), &Raw{Text: "createiterresultobj(v1, v2)"}} {
		d := newTestDctx()
		d.env.acc = value
		if !d.execGeneratorOp(testInst(0x00c3, regOperand(1))) {
			t.Fatal("suspendgenerator not handled")
		}
		if len(d.stmts) != 0 {
			t.Fatalf("suspension of %s emitted %q, want nothing", exprString(value), StmtsToString(d.stmts))
		}
		if got, want := exprString(d.acc()), "undefined"; got != want {
			t.Fatalf("acc = %s, want %s", got, want)
		}
		if d.generatorPending != "" {
			t.Fatalf("pending = %q, want empty", d.generatorPending)
		}
	}
}

func TestSuspendGeneratorDeprecatedUsesValueRegister(t *testing.T) {
	d := newTestDctx()
	d.env.acc = varExpr("stale")
	if !d.execGeneratorOp(testInst(0xfc17, regOperand(1), regOperand(2))) {
		t.Fatal("deprecated.suspendgenerator not handled")
	}
	if got, want := StmtsToString(d.stmts), "let $resume0 = yield v2;\n"; got != want {
		t.Fatalf("statements = %q, want %q", got, want)
	}
}

func TestResumeGeneratorUsesDeclaredMarker(t *testing.T) {
	d := newTestDctx()
	if !d.execGeneratorOp(testInst(0x00bf)) {
		t.Fatal("resumegenerator not handled")
	}
	if got, want := exprString(d.acc()), "$resume"; got != want {
		t.Fatalf("acc = %s, want %s", got, want)
	}
	if !d.need["$resume"] {
		t.Fatal("$resume was not declared")
	}
	if len(d.stmts) != 0 {
		t.Fatalf("resumegenerator emitted statements: %s", StmtsToString(d.stmts))
	}
}

func TestResumeGeneratorUsesPendingAwaitResult(t *testing.T) {
	d := newTestDctx()
	d.env.acc = &Await{X: &Call{Callee: varExpr("foo")}}
	d.execGeneratorOp(testInst(0x00c3, regOperand(1)))
	if !d.execGeneratorOp(testInst(0x00bf)) {
		t.Fatal("resumegenerator not handled")
	}
	if got, want := exprString(d.acc()), "$await0"; got != want {
		t.Fatalf("acc = %s, want %s", got, want)
	}
	if d.need["$resume"] {
		t.Fatal("$resume was declared even though a pending await result exists")
	}
	if d.generatorPending != "" {
		t.Fatalf("pending was not cleared: %q", d.generatorPending)
	}
	// A second resume with no pending suspension falls back to the marker.
	d.execGeneratorOp(testInst(0x00bf))
	if got, want := exprString(d.acc()), "$resume"; got != want {
		t.Fatalf("fallback acc = %s, want %s", got, want)
	}
	if !d.need["$resume"] {
		t.Fatal("fallback $resume was not declared")
	}
}

func TestGetResumeModeUsesDeclaredMarker(t *testing.T) {
	d := newTestDctx()
	if !d.execGeneratorOp(testInst(0x00c0)) {
		t.Fatal("getresumemode not handled")
	}
	if got, want := exprString(d.acc()), "$resumeMode"; got != want {
		t.Fatalf("acc = %s, want %s", got, want)
	}
	if !d.need["$resumeMode"] {
		t.Fatal("$resumeMode was not declared")
	}
	if len(d.stmts) != 0 {
		t.Fatalf("getresumemode emitted statements: %s", StmtsToString(d.stmts))
	}
}

func TestGeneratorOpsHandleDeprecatedPrefix(t *testing.T) {
	d := newTestDctx()
	if !d.execGeneratorOp(testInst(0xfc13, regOperand(1))) {
		t.Fatal("deprecated.resumegenerator not handled")
	}
	if got, want := exprString(d.acc()), "$resume"; got != want {
		t.Fatalf("acc = %s, want %s", got, want)
	}
	d = newTestDctx()
	if !d.execGeneratorOp(testInst(0xfc14, regOperand(1))) {
		t.Fatal("deprecated.getresumemode not handled")
	}
	if got, want := exprString(d.acc()), "$resumeMode"; got != want {
		t.Fatalf("acc = %s, want %s", got, want)
	}
}

func TestGeneratorOpReachesHookThroughExec(t *testing.T) {
	d := newTestDctx()
	d.env.acc = varExpr("v1")
	d.exec(testInst(0x00c3, regOperand(1)))
	if got, want := StmtsToString(d.stmts), "let $resume0 = yield v1;\n"; got != want {
		t.Fatalf("statements = %q, want %q", got, want)
	}
}

func TestGeneratorOpDeclinesOtherOpcodes(t *testing.T) {
	d := newTestDctx()
	if d.execGeneratorOp(testInst(0x0000)) {
		t.Fatal("execGeneratorOp claimed ldundefined")
	}
}

func resumeModeCondition(op string, mode int64, reverse bool) Expr {
	modeExpr := varExpr("$resumeMode")
	constExpr := intExpr(mode)
	if reverse {
		return &Bin{Op: op, L: constExpr, R: modeExpr}
	}
	return &Bin{Op: op, L: modeExpr, R: constExpr}
}

func TestFinishGeneratorRemovesExactResumeGuards(t *testing.T) {
	cases := []struct {
		name   string
		stmt   Stmt
		marker string
	}{
		{"mode 1 throw resume", &If{Cond: resumeModeCondition("==", 1, true), Then: []Stmt{&Throw{Value: varExpr("$resume")}}}, "generator.throw()"},
		{"mode 1 strict throw resume", &If{Cond: resumeModeCondition("===", 1, true), Then: []Stmt{&Throw{Value: varExpr("$resume")}}}, "generator.throw()"},
		{"mode 1 reversed throw resume", &If{Cond: resumeModeCondition("==", 1, false), Then: []Stmt{&Throw{Value: varExpr("$resume")}}}, "generator.throw()"},
		{"mode 1 reversed strict await", &If{Cond: resumeModeCondition("===", 1, false), Then: []Stmt{&Throw{Value: varExpr("$await0")}}}, "generator.throw()"},
		{"mode 1 empty else", &If{Cond: resumeModeCondition("==", 1, true), Then: []Stmt{&Throw{Value: varExpr("$resume")}}, Else: []Stmt{}}, "generator.throw()"},
		{"mode 0 return resume", &If{Cond: resumeModeCondition("==", 0, true), Then: []Stmt{&Return{Value: varExpr("$resume")}}}, "generator.return()"},
		{"mode 0 strict reversed await", &If{Cond: resumeModeCondition("===", 0, false), Then: []Stmt{&Return{Value: varExpr("$await2")}}}, "generator.return()"},
		{"mode 2 return await", &If{Cond: resumeModeCondition("==", 2, true), Then: []Stmt{&Return{Value: varExpr("$await2")}}}, "generator.return()"},
		{"mode 3 throw await", &If{Cond: resumeModeCondition("===", 3, false), Then: []Stmt{&Throw{Value: varExpr("$await3")}}}, "generator.throw()"},
		{"mode 4 return resume", &If{Cond: resumeModeCondition("==", 4, true), Then: []Stmt{&Return{Value: varExpr("$resume")}}}, "generator.return()"},
		{"mode 5 throw resume", &If{Cond: resumeModeCondition("==", 5, true), Then: []Stmt{&Throw{Value: varExpr("$resume")}}}, "generator.throw()"},
		{"corrupted constant throw", &If{Cond: &Bin{Op: "==", L: varExpr("$lex0_2"), R: varExpr("$resumeMode")}, Then: []Stmt{&Throw{Value: varExpr("$await1")}}}, "generator.throw()"},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			d := newTestDctx()
			d.need["$resume"] = true
			d.need["$resumeMode"] = true
			got := d.finishGenerator([]Stmt{tc.stmt, &ExprStmt{Value: varExpr("keep")}})
			text := StmtsToString(got)
			if !strings.Contains(text, "// "+tc.marker) {
				t.Fatalf("missing %s marker: %q", tc.marker, text)
			}
			if !strings.Contains(text, "keep;\n") {
				t.Fatalf("real statements were lost: %q", text)
			}
			if strings.Contains(text, "$resume") {
				t.Fatalf("marker variable leaked: %q", text)
			}
			if len(d.need) != 0 {
				t.Fatalf("dangling declarations: %v", d.need)
			}
		})
	}
}

func TestFinishGeneratorKeepsNonExactGuards(t *testing.T) {
	goo := &ExprStmt{Value: &Call{Callee: varExpr("foo")}}
	cases := []struct {
		name string
		stmt *If
	}{
		{
			"user statement",
			&If{Cond: resumeModeCondition("==", 1, true), Then: []Stmt{goo, &Throw{Value: varExpr("$resume")}}},
		},
		{
			"other mode",
			&If{Cond: resumeModeCondition("==", 2, true), Then: []Stmt{&Throw{Value: varExpr("$resume")}}},
		},
		{
			"inequality",
			&If{Cond: &Bin{Op: "!=", L: varExpr("$resumeMode"), R: intExpr(1)}, Then: []Stmt{&Throw{Value: varExpr("$resume")}}},
		},
		{
			"non-empty else",
			&If{Cond: resumeModeCondition("==", 1, true), Then: []Stmt{&Throw{Value: varExpr("$resume")}}, Else: []Stmt{goo}},
		},
		{
			"different throw value",
			&If{Cond: resumeModeCondition("==", 1, true), Then: []Stmt{&Throw{Value: varExpr("other")}}},
		},
		{
			"different condition variable",
			&If{Cond: &Bin{Op: "==", L: intExpr(1), R: varExpr("mode")}, Then: []Stmt{&Throw{Value: varExpr("$resume")}}},
		},
		{
			"mode 1 return not a guard",
			&If{Cond: resumeModeCondition("==", 1, true), Then: []Stmt{&Return{Value: varExpr("$resume")}}},
		},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			d := newTestDctx()
			got := d.finishGenerator([]Stmt{tc.stmt})
			if len(got) != 1 {
				t.Fatalf("guard was removed:\n%s", StmtsToString(got))
			}
		})
	}
}

func TestFinishGeneratorRemovesNestedGuards(t *testing.T) {
	guard := &If{Cond: resumeModeCondition("==", 1, true), Then: []Stmt{&Throw{Value: varExpr("$resume")}}}
	keep := &ExprStmt{Value: varExpr("keep")}
	stmts := []Stmt{
		&Try{Body: []Stmt{guard, keep}, Catches: []Catch{{Param: "$e", Body: []Stmt{guard}}}},
		&While{Cond: boolExpr(true), Body: []Stmt{guard, keep}},
	}
	// Clone the guard for each nesting site so removal in one list does not
	// hide a missed site in another.
	cloneGuard := func() Stmt {
		return &If{Cond: resumeModeCondition("==", 1, true), Then: []Stmt{&Throw{Value: varExpr("$resume")}}}
	}
	stmts[0].(*Try).Body[0] = cloneGuard()
	stmts[0].(*Try).Catches[0].Body[0] = cloneGuard()
	stmts[1].(*While).Body[0] = cloneGuard()

	d := newTestDctx()
	d.need["$resume"] = true
	d.need["$resumeMode"] = true
	got := d.finishGenerator(stmts)
	text := StmtsToString(got)
	if strings.Contains(text, "$resume") {
		t.Fatalf("nested guard was kept:\n%s", text)
	}
	if strings.Count(text, "keep;") != 2 {
		t.Fatalf("real statements were lost:\n%s", text)
	}
	if len(d.need) != 0 {
		t.Fatalf("dangling declarations: %v", d.need)
	}
}

func TestFinishGeneratorPrunesOnlyUnusedMarkers(t *testing.T) {
	d := newTestDctx()
	d.need["$resume"] = true
	d.need["$resumeMode"] = true
	// Only $resumeMode remains referenced: $resume must not match it as a
	// substring.
	got := d.finishGenerator([]Stmt{&ExprStmt{Value: varExpr("$resumeMode")}})
	if len(got) != 1 {
		t.Fatalf("statements changed: %s", StmtsToString(got))
	}
	if d.need["$resume"] {
		t.Fatal("unused $resume declaration was kept")
	}
	if !d.need["$resumeMode"] {
		t.Fatal("referenced $resumeMode declaration was dropped")
	}
}

func TestGeneratorYieldBindsDistinctResumeValues(t *testing.T) {
	d := newTestDctx()
	d.env.acc = varExpr("v1")
	d.execGeneratorOp(testInst(0x00c3, regOperand(1)))
	if got, want := d.generatorPending, "$resume0"; got != want {
		t.Fatalf("first pending = %q, want %q", got, want)
	}
	d.execGeneratorOp(testInst(0x00bf))
	if got, want := exprString(d.acc()), "$resume0"; got != want {
		t.Fatalf("first resumed acc = %s, want %s", got, want)
	}
	d.env.acc = varExpr("v2")
	d.execGeneratorOp(testInst(0x00c3, regOperand(1)))
	if got, want := d.generatorPending, "$resume1"; got != want {
		t.Fatalf("second pending = %q, want %q", got, want)
	}
	d.execGeneratorOp(testInst(0x00bf))
	if got, want := exprString(d.acc()), "$resume1"; got != want {
		t.Fatalf("second resumed acc = %s, want %s", got, want)
	}
	if got, want := StmtsToString(d.stmts), "let $resume0 = yield v1;\nlet $resume1 = yield v2;\n"; got != want {
		t.Fatalf("statements = %q, want %q", got, want)
	}
}

func TestPruneUnusedResumeLets(t *testing.T) {
	stmts := []Stmt{
		&Let{Name: "$resume0", Decl: true, Value: &Un{Op: "yield ", X: varExpr("a")}},
		&Let{Name: "$resume1", Decl: true, Value: &Un{Op: "yield ", X: varExpr("b")}},
		&Return{Value: varExpr("$resume1")},
	}
	got := StmtsToString(pruneUnusedResumeLets(stmts))
	want := "yield a;\nlet $resume1 = yield b;\nreturn $resume1;\n"
	if got != want {
		t.Fatalf("pruned statements = %q, want %q", got, want)
	}
}

func TestPruneUnusedResumeLetsKeepsNestedReads(t *testing.T) {
	stmts := []Stmt{
		&Let{Name: "$resume0", Decl: true, Value: &Un{Op: "yield ", X: varExpr("a")}},
		&If{Cond: varExpr("c"), Then: []Stmt{&Return{Value: varExpr("$resume0")}}},
	}
	got := StmtsToString(pruneUnusedResumeLets(stmts))
	if !strings.Contains(got, "let $resume0 = yield a;") {
		t.Fatalf("read resume value was pruned:\n%s", got)
	}
	// Opaque text can mention the value, so it must be kept too.
	raw := []Stmt{
		&Let{Name: "$resume1", Decl: true, Value: &Un{Op: "yield ", X: varExpr("b")}},
		&RawStmt{Text: "$resume1"},
	}
	if got := StmtsToString(pruneUnusedResumeLets(raw)); !strings.Contains(got, "let $resume1 = yield b;") {
		t.Fatalf("raw-referenced resume value was pruned:\n%s", got)
	}
}

func TestAsyncRejectWrapperElided(t *testing.T) {
	got := decompileGeneratorFixture(t, "#*#af")
	if strings.Contains(got, "try {") || strings.Contains(got, "catch") {
		t.Fatalf("compiler async rejection wrapper was emitted as a source try:\n%s", got)
	}
	if !strings.Contains(got, "await foo();") || !strings.Contains(got, "return 1;") {
		t.Fatalf("await/return path was lost:\n%s", got)
	}
}

func TestIterResultPreservesUndefinedYield(t *testing.T) {
	d := newTestDctx()
	d.env.reg[1] = undefinedExpr()
	d.env.reg[2] = boolExpr(false)
	if !d.execGeneratorOp(testInst(0x00b2, regOperand(1), regOperand(2))) {
		t.Fatal("createiterresultobj not handled")
	}
	if !d.execGeneratorOp(testInst(0x00c3, regOperand(3))) {
		t.Fatal("suspendgenerator not handled")
	}
	got := StmtsToString(d.stmts)
	if want := "let $resume0 = yield undefined;\n"; got != want {
		t.Fatalf("statements = %q, want %q", got, want)
	}
	if d.generatorPending != "$resume0" {
		t.Fatalf("pending = %q, want $resume0", d.generatorPending)
	}
	if got, want := StmtsToString(pruneUnusedResumeLets(d.stmts)), "yield undefined;\n"; got != want {
		t.Fatalf("pruned statements = %q, want %q", got, want)
	}
	d.execGeneratorOp(testInst(0x00bf))
	if got, want := exprString(d.acc()), "$resume0"; got != want {
		t.Fatalf("resumed acc = %s, want %s", got, want)
	}
}

func TestIterResultMarkerDoesNotLeakIntoResume(t *testing.T) {
	d := newTestDctx()
	d.execGeneratorOp(testInst(0x00b2, regOperand(1), regOperand(2)))
	d.execGeneratorOp(testInst(0x00bf))
	if got, want := exprString(d.acc()), "$resume"; got != want {
		t.Fatalf("acc = %s, want %s", got, want)
	}
	if !d.need[generatorResumeValue] {
		t.Fatal("fallback $resume marker was not declared")
	}
	if d.generatorPending != "" {
		t.Fatalf("pending = %q, want empty", d.generatorPending)
	}
}

func TestPruneUnusedResumeLetsKeepsCastAndRawExprReads(t *testing.T) {
	t.Run("cast", func(t *testing.T) {
		stmts := []Stmt{
			&Let{Name: "$resume0", Decl: true, Value: &Un{Op: "yield ", X: varExpr("a")}},
			&Return{Value: &Cast{X: varExpr("$resume0"), Type: "T"}},
		}
		got := StmtsToString(pruneUnusedResumeLets(stmts))
		if !strings.Contains(got, "let $resume0 = yield a;") {
			t.Fatalf("cast-read resume value was pruned:\n%s", got)
		}
	})
	t.Run("raw expression", func(t *testing.T) {
		stmts := []Stmt{
			&Let{Name: "$resume0", Decl: true, Value: &Un{Op: "yield ", X: varExpr("a")}},
			&ExprStmt{Value: &Raw{Text: "use($resume0)"}},
		}
		got := StmtsToString(pruneUnusedResumeLets(stmts))
		if !strings.Contains(got, "let $resume0 = yield a;") {
			t.Fatalf("raw-expression-read resume value was pruned:\n%s", got)
		}
	})
}

func TestExprHasAwaitWalksCastAndProtocol(t *testing.T) {
	await := &Await{X: &Call{Callee: varExpr("foo")}}
	if !exprHasAwait(&Cast{X: await, Type: "T"}) {
		t.Fatal("await inside Cast was not detected")
	}
	if !exprHasAwait(&ProtocolExpr{Target: await}) {
		t.Fatal("await inside ProtocolExpr was not detected")
	}
	stmts := []Stmt{&Let{Name: "x", Value: &Cast{X: await, Type: "T"}}}
	if !stmtsHaveAwait(stmts) {
		t.Fatal("statement with cast-wrapped await was not detected")
	}
}

func TestFinishGeneratorRemovesGuardsInFinallyAndSwitch(t *testing.T) {
	guard := func() Stmt {
		return &If{Cond: resumeModeCondition("==", 1, true), Then: []Stmt{&Throw{Value: varExpr("$resume")}}}
	}
	keep := &ExprStmt{Value: varExpr("keep")}
	stmts := []Stmt{
		&Try{Body: []Stmt{keep}, Finally: []Stmt{guard(), keep}},
		&Switch{Discriminant: varExpr("x"), Cases: []SwitchCase{
			{Value: intExpr(1), Body: []Stmt{guard(), keep}},
			{Body: []Stmt{guard()}},
		}},
	}
	d := newTestDctx()
	d.need[generatorResumeValue] = true
	d.need[generatorResumeMode] = true
	got := d.finishGenerator(stmts)
	text := StmtsToString(got)
	if mentionsIdent(text, generatorResumeValue) || mentionsIdent(text, generatorResumeMode) {
		t.Fatalf("nested finally/switch guard leaked:\n%s", text)
	}
	if strings.Count(text, "keep;") != 3 {
		t.Fatalf("real statements were lost:\n%s", text)
	}
	if len(d.need) != 0 {
		t.Fatalf("dangling declarations: %v", d.need)
	}
}

func TestPruneUnusedAwaitBecomesBareAwaitAndKeepsUsed(t *testing.T) {
	await := func(name string) *Await {
		return &Await{X: &Call{Callee: varExpr(name)}}
	}
	stmts := []Stmt{
		&Let{Name: "$await0", Decl: true, Value: await("discarded")},
		&Let{Name: "$await1", Decl: true, Value: await("used")},
		&ExprStmt{Value: &Call{Callee: varExpr("log"), Args: []Expr{varExpr("$await1")}}},
		&Let{Name: "$await2", Decl: true, Value: await("alsoDiscarded")},
		&Return{Value: varExpr("$await1")},
	}
	got := StmtsToString(pruneUnusedResumeLets(stmts))
	for _, want := range []string{
		"await discarded();",
		"let $await1 = await used();",
		"log($await1);",
		"await alsoDiscarded();",
	} {
		if !strings.Contains(got, want) {
			t.Fatalf("missing %q:\n%s", want, got)
		}
	}
	if strings.Contains(got, "let $await0") || strings.Contains(got, "let $await2") {
		t.Fatalf("unused await temp kept a binding:\n%s", got)
	}
}

func TestFinishGeneratorRemovesRenamedAsyncAwaitGuard(t *testing.T) {
	option := varExpr("option")
	stmts := []Stmt{
		&Assign{Target: option, Value: &Await{X: &Call{Callee: varExpr("wait")}}},
		&If{
			Cond: resumeModeCondition("==", 1, true),
			Then: []Stmt{&Throw{Value: option}},
		},
		&ExprStmt{Value: varExpr("keep")},
	}
	d := newTestDctx()
	d.features.Async = true
	d.need[generatorResumeMode] = true
	got := d.finishGenerator(stmts)
	text := StmtsToString(got)
	if strings.Contains(text, "$resumeMode") || strings.Contains(text, "throw option") ||
		strings.Contains(text, "generator.") {
		t.Fatalf("renamed async await guard was not removed:\n%s", text)
	}
	if !strings.Contains(text, "option = await wait();") || !strings.Contains(text, "keep;") {
		t.Fatalf("await or real statement was lost:\n%s", text)
	}
	if len(d.need) != 0 {
		t.Fatalf("dangling declarations: %v", d.need)
	}
}

func TestFinishGeneratorKeepsYieldGuardWhenAwaitNameIsRenamed(t *testing.T) {
	// A guard on the value of a yielded `$resume` must keep its generator
	// marker even when an unrelated await local is renamed.
	option := varExpr("option")
	stmts := []Stmt{
		&Assign{Target: option, Value: &Await{X: &Call{Callee: varExpr("wait")}}},
		&If{
			Cond: resumeModeCondition("==", 1, true),
			Then: []Stmt{&Throw{Value: varExpr("$resume")}},
		},
	}
	d := newTestDctx()
	d.features.Async = true
	d.need[generatorResumeValue] = true
	d.need[generatorResumeMode] = true
	got := d.finishGenerator(stmts)
	text := StmtsToString(got)
	if !strings.Contains(text, "// generator.throw()") {
		t.Fatalf("yield marker was dropped:\n%s", text)
	}
}
