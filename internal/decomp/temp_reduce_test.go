package decomp

import (
	"os"
	"regexp"
	"strings"
	"testing"

	"github.com/elnx/abdec/internal/abc"
)

var tempRefPattern = regexp.MustCompile(`\$(?:acc|t)\d+`)

func reduceStmts(stmts []Stmt) string {
	d := &dctx{}
	return StmtsToString(d.reduceTemps(stmts))
}

func countTempRefs(s string) int { return len(tempRefPattern.FindAllString(s, -1)) }

// decompileBeforeTemps mirrors Method up to the temporary-reduction hook so a
// test can compare the statement list before and after the pass. The fixture
// inputs are stable, so the setup matches Method exactly.
func decompileBeforeTemps(t *testing.T, path, name string) []Stmt {
	t.Helper()
	data, err := os.ReadFile(path)
	if err != nil {
		t.Fatal(err)
	}
	f, err := abc.Open(data)
	if err != nil {
		t.Fatal(err)
	}
	for _, c := range f.Classes {
		for _, m := range c.Methods {
			if m.Name != name {
				continue
			}
			if m.Code == nil || len(m.Code.Bytes) == 0 {
				return nil
			}
			d := &dctx{
				f:           f,
				m:           m,
				cfg:         buildCFG(f, m.Code.Bytes, m.Code.TryBlocks),
				env:         &env{reg: map[uint32]Expr{}, lex: [][]Expr{{}}},
				decls:       map[string]bool{},
				need:        map[string]bool{},
				used:        map[uint32]bool{},
				emitted:     map[int]bool{},
				tryEmitted:  make([]bool, len(m.Code.TryBlocks)),
				handled:     map[int]bool{},
				moduleName:  collectModuleNames(f, m),
				localNames:  collectLocalModuleNames(f, m),
				exportNames: collectExportNames(f, m),
			}
			d.emitRange(0, len(d.cfg.blocks), nil)
			stmts := cleanup(d.stmts)
			return d.recoverShortCircuit(stmts)
		}
	}
	t.Fatalf("method %s not found in %s", name, path)
	return nil
}

// methodOutput decompiles one fixture method through the full pipeline.
func methodOutput(t *testing.T, path, name string) string {
	t.Helper()
	data, err := os.ReadFile(path)
	if err != nil {
		t.Fatal(err)
	}
	f, err := abc.Open(data)
	if err != nil {
		t.Fatal(err)
	}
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
	t.Fatalf("method %s not found in %s", name, path)
	return ""
}

func TestReduceTempsInlinesSingleUsePure(t *testing.T) {
	stmts := []Stmt{
		&Let{Name: "$t0", Value: &Bin{Op: "+", L: varExpr("a"), R: intExpr(1)}, Decl: true},
		&Return{Value: &Bin{Op: "*", L: varExpr("$t0"), R: intExpr(2)}},
	}
	if got, want := reduceStmts(stmts), "return (a + 1) * 2;\n"; got != want {
		t.Fatalf("got:\n%s\nwant:\n%s", got, want)
	}
}

func TestReduceTempsKeepsMultipleUses(t *testing.T) {
	stmts := []Stmt{
		&Let{Name: "$t0", Value: &Bin{Op: "+", L: varExpr("a"), R: intExpr(1)}, Decl: true},
		&Return{Value: &Bin{Op: "+", L: varExpr("$t0"), R: varExpr("$t0")}},
	}
	got := reduceStmts(stmts)
	if !strings.Contains(got, "let $t0 = a + 1;\n") || !strings.Contains(got, "return $t0 + $t0;\n") {
		t.Fatalf("multi-use temporary was rewritten:\n%s", got)
	}
}

func TestReduceTempsInlinesOrderedCallTemporary(t *testing.T) {
	stmts := []Stmt{
		&Let{Name: "$t0", Value: &Call{Callee: varExpr("f")}, Decl: true},
		&Return{Value: &Bin{Op: "+", L: varExpr("$t0"), R: intExpr(1)}},
	}
	if got, want := reduceStmts(stmts), "return f() + 1;\n"; got != want {
		t.Fatalf("got:\n%s\nwant:\n%s", got, want)
	}
}

func TestReduceTempsKeepsCallTemporaryAcrossEarlierEffect(t *testing.T) {
	stmts := []Stmt{
		&Let{Name: "$t0", Value: &Call{Callee: varExpr("f")}, Decl: true},
		&Return{Value: &Bin{Op: "+", L: &Call{Callee: varExpr("g")}, R: varExpr("$t0")}},
	}
	got := reduceStmts(stmts)
	if !strings.Contains(got, "let $t0 = f();\n") || !strings.Contains(got, "return g() + $t0;\n") {
		t.Fatalf("call temporary was reordered past g():\n%s", got)
	}
}

func TestReduceTempsPropertyAndIndexReads(t *testing.T) {
	t.Run("direct-use inlines", func(t *testing.T) {
		stmts := []Stmt{
			&Let{Name: "$t0", Value: &Prop{Obj: varExpr("obj"), Name: "p"}, Decl: true},
			&Return{Value: varExpr("$t0")},
		}
		if got, want := reduceStmts(stmts), "return obj.p;\n"; got != want {
			t.Fatalf("got:\n%s\nwant:\n%s", got, want)
		}
	})
	t.Run("callee-before-use keeps order", func(t *testing.T) {
		stmts := []Stmt{
			&Let{Name: "$t0", Value: &Prop{Obj: varExpr("obj"), Name: "p"}, Decl: true},
			&Return{Value: &Bin{Op: "+", L: &Call{Callee: varExpr("f")}, R: varExpr("$t0")}},
		}
		got := reduceStmts(stmts)
		if !strings.Contains(got, "let $t0 = obj.p;\n") || !strings.Contains(got, "return f() + $t0;\n") {
			t.Fatalf("property read was reordered past f():\n%s", got)
		}
	})
	t.Run("detached property callee keeps receiver", func(t *testing.T) {
		stmts := []Stmt{
			&Let{Name: "$t0", Value: &Prop{Obj: varExpr("obj"), Name: "fn"}, Decl: true},
			&ExprStmt{Value: &Call{Callee: varExpr("$t0")}},
		}
		got := reduceStmts(stmts)
		if !strings.Contains(got, "let $t0 = obj.fn;\n") || !strings.Contains(got, "$t0();") {
			t.Fatalf("property callee changed receiver binding:\n%s", got)
		}
	})
}

func TestReduceTempsInlinesAcrossInertStatements(t *testing.T) {
	stmts := []Stmt{
		&Let{Name: "$acc0", Value: &Un{Op: "!", X: varExpr("ok")}, Decl: true},
		&Let{Name: "v0", Value: varExpr("mod"), Decl: true},
		&If{Cond: varExpr("$acc0"), Then: []Stmt{&Return{Value: intExpr(1)}}},
	}
	if got, want := reduceStmts(stmts), "let v0 = mod;\nif (!ok) {\n  return 1;\n}\n"; got != want {
		t.Fatalf("got:\n%s\nwant:\n%s", got, want)
	}
}

func TestReduceTempsInlinesPropertyTargetAssignment(t *testing.T) {
	stmts := []Stmt{
		&Let{Name: "$acc0", Value: &Ternary{Cond: boolExpr(true), Then: intExpr(1), Else: intExpr(2)}, Decl: true},
		&Assign{Target: propExpr("this", "value"), Value: varExpr("$acc0")},
	}
	if got, want := reduceStmts(stmts), "this.value = true ? 1 : 2;\n"; got != want {
		t.Fatalf("got:\n%s\nwant:\n%s", got, want)
	}
}

func TestReduceTempsKeepsIndexReadCondition(t *testing.T) {
	stmts := []Stmt{
		&Let{Name: "$acc0", Value: &Index{Obj: varExpr("a"), Idx: varExpr("b")}, Decl: true},
		&If{Cond: varExpr("$acc0"), Then: []Stmt{&Return{Value: intExpr(1)}}},
		&Return{Value: varExpr("$acc0")},
	}
	got := reduceStmts(stmts)
	if !strings.Contains(got, "if ($acc0) {") {
		t.Fatalf("index read was duplicated into the condition:\n%s", got)
	}
}

func TestReduceTempsRemovesDeadPureTemporary(t *testing.T) {
	stmts := []Stmt{
		&Let{Name: "$t0", Value: &Bin{Op: "+", L: varExpr("a"), R: intExpr(1)}, Decl: true},
		&Return{Value: intExpr(0)},
	}
	if got, want := reduceStmts(stmts), "return 0;\n"; got != want {
		t.Fatalf("got:\n%s\nwant:\n%s", got, want)
	}
}

func TestReduceTempsConvertsDeadCallTemporary(t *testing.T) {
	stmts := []Stmt{
		&Let{Name: "$t0", Value: &Call{Callee: varExpr("f")}, Decl: true},
		&Return{Value: intExpr(0)},
	}
	if got, want := reduceStmts(stmts), "f();\nreturn 0;\n"; got != want {
		t.Fatalf("got:\n%s\nwant:\n%s", got, want)
	}
}

func TestReduceTempsKeepsConditionalUse(t *testing.T) {
	stmts := []Stmt{
		&Let{Name: "$t0", Value: varExpr("a"), Decl: true},
		&Return{Value: &Bin{Op: "&&", L: varExpr("b"), R: varExpr("$t0")}},
	}
	got := reduceStmts(stmts)
	if !strings.Contains(got, "return b && $t0;\n") {
		t.Fatalf("short-circuit operand was inlined:\n%s", got)
	}
}

func TestReduceTempsKeepsBranchAndLoopUses(t *testing.T) {
	cases := []struct {
		name string
		stmt Stmt
	}{
		{
			name: "branch",
			stmt: &If{Cond: varExpr("c"), Then: []Stmt{&Assign{Target: varExpr("v0"), Value: varExpr("$t0")}}},
		},
		{
			name: "loop",
			stmt: &While{Cond: varExpr("$t0"), Body: []Stmt{&Break{}}},
		},
		{
			name: "try",
			stmt: &Try{Body: []Stmt{&Return{Value: varExpr("$t0")}}},
		},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			stmts := []Stmt{
				&Let{Name: "$t0", Value: varExpr("a"), Decl: true},
				tc.stmt,
			}
			got := reduceStmts(stmts)
			if !strings.Contains(got, "let $t0 = a;\n") {
				t.Fatalf("conditional or repeated use was inlined:\n%s", got)
			}
		})
	}
}

func TestReduceTempsKeepsDeleteAndPropertyEvaluationInTry(t *testing.T) {
	cases := []struct {
		name  string
		value Expr
		want  string
	}{
		{"delete", &Un{Op: "delete", X: &Index{Obj: varExpr("a"), Idx: varExpr("b")}}, "delete a[b];"},
		{"property", &Prop{Obj: varExpr("a"), Name: "b"}, "a.b;"},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			stmts := []Stmt{
				&Try{Body: []Stmt{&Let{Name: "$t0", Value: tc.value, Decl: true}}},
			}
			got := reduceStmts(stmts)
			if !strings.Contains(got, tc.want) {
				t.Fatalf("dead initializer with an observable failure was dropped:\n%s", got)
			}
			if strings.Contains(got, "$t0") {
				t.Fatalf("dead initializer kept its binding:\n%s", got)
			}
		})
	}
}

func TestReduceTempsRemovesSelfAssignmentAndDuplicate(t *testing.T) {
	stmts := []Stmt{
		&Assign{Target: varExpr("v0"), Value: varExpr("v0")},
		&ExprStmt{Value: &Call{Callee: varExpr("g")}},
		&Let{Name: "$t0", Value: varExpr("a"), Decl: true},
		&Assign{Target: varExpr("$t0"), Value: varExpr("a")},
		&Return{Value: varExpr("$t0")},
	}
	if got, want := reduceStmts(stmts), "g();\nreturn a;\n"; got != want {
		t.Fatalf("got:\n%s\nwant:\n%s", got, want)
	}
}

func TestReduceTempsKeepsStoreThatReadsItsTarget(t *testing.T) {
	value := &Bin{Op: "+", L: varExpr("$t0"), R: intExpr(1)}
	stores := []Stmt{
		&Assign{Target: varExpr("$t0"), Value: value},
		&Assign{Target: varExpr("$t0"), Value: &Bin{Op: "+", L: varExpr("$t0"), R: intExpr(1)}},
		&Return{Value: varExpr("$t0")},
	}
	got := reduceStmts(stores)
	if strings.Count(got, "$t0 = $t0 + 1;") != 2 {
		t.Fatalf("duplicate that reads the store target was dropped:\n%s", got)
	}
}

func TestReduceTempsFoldsAccumulatorDiamond(t *testing.T) {
	cond := &Un{Op: "!", X: varExpr("a")}
	stmts := []Stmt{
		&Let{Name: "$acc0", Value: cond, Decl: true},
		&If{
			Cond: cond,
			Then: []Stmt{&Assign{Target: varExpr("$acc0"), Value: intExpr(1)}},
			Else: []Stmt{&Assign{Target: varExpr("$acc0"), Value: varExpr("b")}},
		},
		&Return{Value: varExpr("$acc0")},
	}
	if got, want := reduceStmts(stmts), "return !a ? 1 : b;\n"; got != want {
		t.Fatalf("got:\n%s\nwant:\n%s", got, want)
	}
}

func TestReduceTempsDiamondKeepsConditionalCall(t *testing.T) {
	cond := &Un{Op: "!", X: varExpr("a")}
	stmts := []Stmt{
		&Let{Name: "$acc0", Value: cond, Decl: true},
		&If{
			Cond: cond,
			Then: []Stmt{&Assign{Target: varExpr("$acc0"), Value: &Call{Callee: varExpr("f")}}},
			Else: []Stmt{&Assign{Target: varExpr("$acc0"), Value: varExpr("b")}},
		},
		&Return{Value: varExpr("$acc0")},
	}
	got := reduceStmts(stmts)
	if strings.Count(got, "f()") != 1 {
		t.Fatalf("conditional call was duplicated or lost:\n%s", got)
	}
	if got != "return !a ? f() : b;\n" {
		t.Fatalf("conditional call was not preserved in the ternary:\n%s", got)
	}
}

func TestReduceTempsFoldsHoistedBoolAccumulator(t *testing.T) {
	stmts := []Stmt{
		&Let{Name: "$acc0", Decl: true},
		&If{
			Cond: varExpr("cond"),
			Then: []Stmt{&Assign{Target: varExpr("$acc0"), Value: boolExpr(true)}},
			Else: []Stmt{&Assign{Target: varExpr("$acc0"), Value: boolExpr(false)}},
		},
		&If{Cond: varExpr("$acc0"), Then: []Stmt{&Return{Value: intExpr(1)}}},
	}
	got := StmtsToString(foldAccBoolBranches(stmts))
	if want := "if (cond) {\n  return 1;\n}\n"; got != want {
		t.Fatalf("got:\n%s\nwant:\n%s", got, want)
	}
}

func TestReduceTempsFoldsImplicitBoolAccumulator(t *testing.T) {
	stmts := []Stmt{
		&If{
			Cond: varExpr("cond"),
			Then: []Stmt{&Assign{Target: varExpr("$acc1"), Value: boolExpr(false)}},
			Else: []Stmt{&Assign{Target: varExpr("$acc1"), Value: boolExpr(true)}},
		},
		&If{Cond: &Un{Op: "!", X: varExpr("$acc1")}, Then: []Stmt{&Return{Value: intExpr(1)}}},
	}
	got := StmtsToString(foldAccBoolBranches(stmts))
	if want := "if (cond) {\n  return 1;\n}\n"; got != want {
		t.Fatalf("got:\n%s\nwant:\n%s", got, want)
	}
}

func TestReduceTempsDiamondLeavesExtraStores(t *testing.T) {
	cond := &Un{Op: "!", X: varExpr("a")}
	stmts := []Stmt{
		&Let{Name: "$acc0", Value: cond, Decl: true},
		&If{
			Cond: cond,
			Then: []Stmt{&Assign{Target: varExpr("$acc0"), Value: intExpr(1)}},
			Else: []Stmt{&Assign{Target: varExpr("$acc0"), Value: varExpr("b")}},
		},
		&ExprStmt{Value: &Call{Callee: varExpr("use"), Args: []Expr{varExpr("$acc0")}}},
		&Assign{Target: varExpr("$acc0"), Value: varExpr("c")},
		&Return{Value: varExpr("$acc0")},
	}
	got := reduceStmts(stmts)
	want := "let $acc0;\n" +
		"if (!a) {\n" +
		"  $acc0 = 1;\n" +
		"} else {\n" +
		"  $acc0 = b;\n" +
		"}\n" +
		"use($acc0);\n" +
		"$acc0 = c;\n" +
		"return $acc0;\n"
	if got != want {
		t.Fatalf("diamond with another store changed:\ngot:\n%s\nwant:\n%s", got, want)
	}
	if strings.Contains(got, "?") || strings.Count(got, "$acc0 =") != 3 {
		t.Fatalf("unexpected store count:\n%s", got)
	}
}

func TestReduceTempsNormalizesAccCondition(t *testing.T) {
	stmts := []Stmt{
		&Let{Name: "$acc0", Value: &Un{Op: "!", X: varExpr("a")}, Decl: true},
		&If{Cond: varExpr("$acc0"), Then: []Stmt{&Assign{Target: varExpr("v0"), Value: intExpr(1)}}},
		&Return{Value: varExpr("$acc0")},
	}
	got := reduceStmts(stmts)
	if !strings.Contains(got, "if (!a) {\n") {
		t.Fatalf("accumulator condition was not normalized:\n%s", got)
	}
	if !strings.Contains(got, "return $acc0;\n") {
		t.Fatalf("remaining accumulator read was lost:\n%s", got)
	}
}

func TestReduceTempsDropsDeadAccumulatorDiamond(t *testing.T) {
	x := varExpr("x")
	cond := &Un{Op: "!", X: &Un{Op: "!", X: x}}
	stmts := []Stmt{
		&Let{Name: "$acc0", Value: cond, Decl: true},
		&If{
			Cond: cond,
			Then: []Stmt{
				&Assign{Target: varExpr("v0"), Value: boolExpr(false)},
				&Assign{Target: varExpr("$acc0"), Value: boolExpr(false)},
			},
			Else: []Stmt{
				&Assign{Target: varExpr("v0"), Value: boolExpr(true)},
				&Assign{Target: varExpr("$acc0"), Value: boolExpr(true)},
			},
		},
		&Return{Value: varExpr("v0")},
	}
	got := reduceStmts(stmts)
	if strings.Contains(got, "$acc0") {
		t.Fatalf("dead accumulator was kept:\n%s", got)
	}
	for _, want := range []string{"if (!!x) {", "v0 = false;", "v0 = true;", "return v0;"} {
		if !strings.Contains(got, want) {
			t.Fatalf("output missing %q:\n%s", want, got)
		}
	}
}

func TestReduceTempsKeepsForOfBinding(t *testing.T) {
	stmts := []Stmt{
		&ForOf{
			Decl:     "$t1",
			Key:      true,
			Iterable: varExpr("o"),
			Body:     []Stmt{&Assign{Target: varExpr("s"), Value: &Bin{Op: "+", L: &Index{Obj: varExpr("o"), Idx: varExpr("$t1")}, R: varExpr("s")}}},
		},
	}
	got := reduceStmts(stmts)
	if !strings.Contains(got, "for (const $t1 in o) {") {
		t.Fatalf("for-in binding was rewritten:\n%s", got)
	}
}

func TestReduceTempsIsIdempotent(t *testing.T) {
	build := func() []Stmt {
		cond := &Un{Op: "!", X: varExpr("a")}
		return []Stmt{
			&Let{Name: "$acc0", Value: cond, Decl: true},
			&If{
				Cond: cond,
				Then: []Stmt{&Assign{Target: varExpr("$acc0"), Value: intExpr(1)}},
				Else: []Stmt{&Assign{Target: varExpr("$acc0"), Value: varExpr("b")}},
			},
			&Return{Value: varExpr("$acc0")},
		}
	}
	first := reduceStmts(build())
	second := reduceStmts(build())
	if first != second {
		t.Fatalf("non-deterministic output:\n%s\n---\n%s", first, second)
	}
	d := &dctx{}
	stmts := build()
	stmts = d.reduceTemps(stmts)
	once := StmtsToString(stmts)
	stmts = d.reduceTemps(stmts)
	twice := StmtsToString(stmts)
	if once != twice {
		t.Fatalf("pass is not idempotent:\n%s\n---\n%s", once, twice)
	}
}

// TestReduceTempsFixture measures the pass on a bytecode fixture that the
// lowerer compiles into a dead accumulator diamond, an accumulator condition,
// a conditional call and an await. The pre-pass statement list is rendered
// first so the reduction is measured, not just asserted as an absence.
//
// Liveness now drops the dead accumulator join temps of accCond and diamond
// before this pass runs, so those methods arrive already reduced. The boolean
// diamond of the value fixture still carries temporaries that only reduceTemps
// can eliminate, which keeps the measurement meaningful.
func TestReduceTempsFixture(t *testing.T) {
	const path = "../../testdata/temp_reduce.abc"
	cases := []struct{ path, name string }{
		{path, "#*#accCond"}, {path, "#*#callUse"}, {path, "#*#diamond"},
		{path, "#*#awaitUse"}, {path, "#*#deadCall"}, {path, "#*#deadPure"},
		{path, "#*#pureChain"},
		{"../../testdata/opcodes_value.abc", "#*#bool"},
	}
	var before, after strings.Builder
	for _, tc := range cases {
		stmts := decompileBeforeTemps(t, tc.path, tc.name)
		before.WriteString(StmtsToString(stmts))
		d := &dctx{}
		after.WriteString(StmtsToString(d.reduceTemps(stmts)))
	}
	beforeText, afterText := before.String(), after.String()
	beforeRefs, afterRefs := countTempRefs(beforeText), countTempRefs(afterText)
	if afterRefs >= beforeRefs {
		t.Fatalf("no reduction: before=%d after=%d\nbefore:\n%s\nafter:\n%s",
			beforeRefs, afterRefs, beforeText, afterText)
	}
	t.Logf("temporary refs: before=%d after=%d", beforeRefs, afterRefs)
	if got, want := strings.Count(afterText, "await "), strings.Count(beforeText, "await "); got != want {
		t.Fatalf("await count changed: before=%d after=%d\n%s", want, got, afterText)
	}
	if got, want := strings.Count(afterText, "a3()"), strings.Count(beforeText, "a3()"); got != want {
		t.Fatalf("call count changed: before=%d after=%d\n%s", want, got, afterText)
	}
	for _, want := range []string{"await a3();", "return a3();", "a3();\nreturn 0;", "return (a3 + 1) * 2;"} {
		if !strings.Contains(afterText, want) {
			t.Fatalf("output missing %q:\n%s", want, afterText)
		}
	}

	got := methodOutput(t, path, "#*#accCond")
	if !strings.Contains(got, "v0 = !a3;") || !strings.Contains(got, "if (v0) {") {
		t.Fatalf("dead accumulator removal changed the branch:\n%s", got)
	}
	got = methodOutput(t, path, "func_main_0")
	if strings.Contains(got, "= accCond;") {
		t.Fatalf("module self-assignments were kept:\n%s", got)
	}
}

// TestReduceTempsOpcodeValueFixture measures the pass on the committed
// opcodes_value fixture, whose boolean function lowers to an accumulator
// diamond.
func TestReduceTempsOpcodeValueFixture(t *testing.T) {
	stmts := decompileBeforeTemps(t, "../../testdata/opcodes_value.abc", "#*#bool")
	before := StmtsToString(stmts)
	d := &dctx{}
	after := StmtsToString(d.reduceTemps(stmts))
	if countTempRefs(after) >= countTempRefs(before) {
		t.Fatalf("no reduction:\nbefore:\n%s\nafter:\n%s", before, after)
	}
	if want := "return !a3 ? 1 : a4;\n"; after != want {
		t.Fatalf("got:\n%s\nwant:\n%s", after, want)
	}
	// Identity-bearing temporaries must survive: dropping an empty object
	// initializer would change which object is returned.
	for _, name := range []string{"#*#copy", "#*#proto"} {
		got := methodOutput(t, "../../testdata/opcodes_value.abc", name)
		if !strings.Contains(got, "let $t0 = {};") {
			t.Fatalf("%s lost its object temporary:\n%s", name, got)
		}
	}
}

// TestReduceTempsNamedFixtures checks that the control-flow and short-circuit
// fixtures, which cleanup and short-circuit recovery already reduce to empty
// of roll-back temporaries, keep their recovered shape.
func TestReduceTempsNamedFixtures(t *testing.T) {
	got := methodOutput(t, "../../testdata/control_flow.abc", "#*#keys")
	if !strings.Contains(got, "for (const $t1 in a3) {") || !strings.Contains(got, "s = s + a3[$t1];") {
		t.Fatalf("for-in recovery changed:\n%s", got)
	}
	got = methodOutput(t, "../../testdata/control_flow.abc", "#*#sum")
	if !strings.Contains(got, "for (i = 0; i < a4; i = Number(i) + 1) {") {
		t.Fatalf("for recovery changed:\n%s", got)
	}
	for _, name := range []string{"#*#andCall", "#*#orCall"} {
		got = methodOutput(t, "../../testdata/short_circuit.abc", name)
		if strings.Count(got, "a4()") != 1 {
			t.Fatalf("%s call was duplicated or lost:\n%s", name, got)
		}
		if strings.Contains(got, "$acc") || strings.Contains(got, "$t") {
			t.Fatalf("%s kept a temporary:\n%s", name, got)
		}
	}
	got = methodOutput(t, "../../testdata/temp_reduce.abc", "#*#deadCall")
	if !strings.Contains(got, "a3();") || strings.Contains(got, "$t0") {
		t.Fatalf("dead call temporary was not converted:\n%s", got)
	}
}

func TestReduceTempsFoldsOneArmAccumulator(t *testing.T) {
	stmts := []Stmt{
		&Let{Name: "$acc0", Decl: true},
		&If{Cond: varExpr("cond"), Then: []Stmt{&Assign{Target: varExpr("$acc0"), Value: intExpr(1)}}},
		&Return{Value: varExpr("$acc0")},
	}
	got := reduceStmts(stmts)
	if strings.Contains(got, "$acc0") || !strings.Contains(got, "return cond ? 1 : undefined;") {
		t.Fatalf("one-arm accumulator was not folded:\n%s", got)
	}
}
