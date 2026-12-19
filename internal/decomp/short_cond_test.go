package decomp

import (
	"os"
	"strings"
	"testing"

	"github.com/elnx/abdec/internal/abc"
	"github.com/elnx/abdec/internal/isa"
)

// decompileShortCircuitMethod decompiles one method from the short-circuit
// fixture.
func decompileShortCircuitMethod(t *testing.T, name string) string {
	t.Helper()
	data, err := os.ReadFile("../../testdata/short_circuit.abc")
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
	t.Fatalf("method %s not found", name)
	return ""
}

func TestShortCondAndIf(t *testing.T) {
	got := decompileShortCircuitMethod(t, "#*#andIf")
	want := "if (a3 && a4) {\n  return 1;\n} else {\n  return 0;\n}\n"
	if got != want {
		t.Fatalf("unexpected condition output:\n%s\nwant:\n%s", got, want)
	}
	if strings.Contains(got, "unstructured conditional jump") {
		t.Fatalf("condition was not recovered:\n%s", got)
	}
}

func TestShortCondOrIf(t *testing.T) {
	got := decompileShortCircuitMethod(t, "#*#orIf")
	want := "if (a3 || a4) {\n  return 1;\n} else {\n  return 0;\n}\n"
	if got != want {
		t.Fatalf("unexpected condition output:\n%s\nwant:\n%s", got, want)
	}
	if strings.Contains(got, "unstructured conditional jump") {
		t.Fatalf("condition was not recovered:\n%s", got)
	}
}

func TestShortCondSingleConditionStaysNormal(t *testing.T) {
	// if (v3) return 1; return 0;
	insts := [][]isa.Inst{
		{shortCondLda(3), shortCondTruth("callruntime.isfalse"), shortCondJump("jnez", 2)},
		{shortCondLdai(1), shortCondReturn()},
		{shortCondLdai(0), shortCondReturn()},
	}
	d := shortCondTestContext(t, insts, [][]int{{2, 1}, {}, {}})
	d.emitRange(0, len(insts), nil)

	got := StmtsToString(d.stmts)
	if want := "if (v3) {\n  return 1;\n}\nreturn 0;\n"; got != want {
		t.Fatalf("single condition changed:\n%s\nwant:\n%s", got, want)
	}
}

func TestShortCondThreeTestChainStaysNormal(t *testing.T) {
	// A third test after the pair must not be folded into the condition.
	blocks := [][]isa.Inst{
		{shortCondLda(0), shortCondTruth("callruntime.isfalse"), shortCondJump("jnez", 4)},
		{shortCondLda(1), shortCondTruth("callruntime.isfalse"), shortCondJump("jnez", 4)},
		{shortCondLda(2), shortCondTruth("callruntime.isfalse"), shortCondJump("jnez", 4)},
		{shortCondLdai(1), shortCondReturn()},
		{shortCondLdai(0), shortCondReturn()},
	}
	d := shortCondTestContext(t, blocks, [][]int{{4, 1}, {4, 2}, {4, 3}, {}, {}})
	d.emitRange(0, len(blocks), nil)

	got := StmtsToString(d.stmts)
	if strings.Contains(got, "&&") || strings.Contains(got, "||") {
		t.Fatalf("three-test chain was folded into a condition:\n%s", got)
	}
	if !strings.Contains(got, "return 1;") || !strings.Contains(got, "return 0;") {
		t.Fatalf("return values were lost:\n%s", got)
	}
}

func TestShortCondSecondTestWritesDoNotLeak(t *testing.T) {
	// if (v0 && f()) { v3 = 1; } else { v3 = 2; } return v3;
	// The second test writes v4 from a side-effecting call. Its register write
	// belongs to the condition only and must not be materialized before the
	// branch (which would duplicate f()).
	blocks := [][]isa.Inst{
		{shortCondLda(0), shortCondTruth("callruntime.isfalse"), shortCondJump("jnez", 3)},
		{shortCondLda(2), shortCondSta(4), shortCondLda(4), shortCondTruth("callruntime.isfalse"), shortCondJump("jnez", 3)},
		{shortCondLdai(1), shortCondSta(3), shortCondJmp(4)},
		{shortCondLdai(2), shortCondSta(3), shortCondJmp(4)},
		{shortCondLda(3), shortCondReturn()},
	}
	d := shortCondTestContext(t, blocks, [][]int{{3, 1}, {3, 2}, {4}, {4}, {}})
	d.env.reg[2] = &Call{Callee: varExpr("f")}
	d.emitRange(0, len(blocks), nil)

	got := StmtsToString(d.stmts)
	if !strings.Contains(got, "if (v0 && f())") {
		t.Fatalf("missing short-circuit condition:\n%s", got)
	}
	if n := strings.Count(got, "f()"); n != 1 {
		t.Fatalf("second-test side effect was duplicated (%d):\n%s", n, got)
	}
	if strings.Contains(got, "v4") {
		t.Fatalf("second-test temporary leaked:\n%s", got)
	}
}

func TestShortCondJoinIfElse(t *testing.T) {
	// if (v0 && v1) { v3 = 1; } else { v3 = 2; } return v3;
	insts := [][]isa.Inst{
		{shortCondLda(0), shortCondTruth("callruntime.isfalse"), shortCondJump("jnez", 3)},
		{shortCondLda(1), shortCondTruth("callruntime.isfalse"), shortCondJump("jnez", 3)},
		{shortCondLdai(1), shortCondSta(3), shortCondJmp(4)},
		{shortCondLdai(2), shortCondSta(3), shortCondJmp(4)},
		{shortCondLda(3), shortCondReturn()},
	}
	d := shortCondTestContext(t, insts, [][]int{{3, 1}, {3, 2}, {4}, {4}, {}})
	d.emitRange(0, len(insts), nil)

	got := StmtsToString(d.stmts)
	want := "let v3;\nlet $acc0 = undefined;\n" +
		"if (v0 && v1) {\n  v3 = 1;\n  $acc0 = 1;\n} else {\n  v3 = 2;\n  $acc0 = 2;\n}\n" +
		"return v3;\n"
	if got != want {
		t.Fatalf("joined condition output:\n%s\nwant:\n%s", got, want)
	}
}

func TestShortCondEarlyExit(t *testing.T) {
	cases := []struct {
		name  string
		insts [][]isa.Inst
		succ  [][]int
		want  string
	}{
		{
			name: "true side returns",
			insts: [][]isa.Inst{
				{shortCondLda(0), shortCondTruth("callruntime.isfalse"), shortCondJump("jnez", 3)},
				{shortCondLda(1), shortCondTruth("callruntime.isfalse"), shortCondJump("jnez", 3)},
				{shortCondLdai(1), shortCondReturn()},
				{shortCondLdai(0), shortCondSta(2), shortCondJmp(4)},
				{shortCondLda(2), shortCondReturn()},
			},
			succ: [][]int{{3, 1}, {3, 2}, {}, {4}, {}},
			want: "if (v0 && v1) {\n  return 1;\n}\nreturn 0;\n",
		},
		{
			name: "false side returns",
			insts: [][]isa.Inst{
				{shortCondLda(0), shortCondTruth("callruntime.isfalse"), shortCondJump("jnez", 4)},
				{shortCondLda(1), shortCondTruth("callruntime.isfalse"), shortCondJump("jnez", 4)},
				{shortCondLdai(0), shortCondSta(2), shortCondJmp(3)},
				{shortCondLda(2), shortCondReturn()},
				{shortCondLdai(0), shortCondReturn()},
			},
			succ: [][]int{{4, 1}, {4, 2}, {3}, {}, {}},
			want: "if (!(v0 && v1)) {\n  return 0;\n}\nreturn 0;\n",
		},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			d := shortCondTestContext(t, tc.insts, tc.succ)
			d.emitRange(0, len(tc.insts), nil)
			if got := StmtsToString(d.stmts); got != tc.want {
				t.Fatalf("early-exit output:\n%s\nwant:\n%s", got, tc.want)
			}
		})
	}
}

// shortCondTestContext builds a synthetic CFG whose targets are block indexes.
func shortCondTestContext(t *testing.T, insts [][]isa.Inst, succ [][]int) *dctx {
	t.Helper()
	blocks := make([]*block, len(insts))
	for i := range insts {
		blocks[i] = shortCondBlock(i, insts[i]...)
	}
	c := &cfg{
		blocks:    blocks,
		byOffset:  map[int]int{},
		reachable: make([]bool, len(blocks)),
		loops:     map[int]*loop{},
	}
	for i, b := range blocks {
		b.index = i
		b.start = i
		if i < len(succ) {
			b.succ = succ[i]
		}
		c.byOffset[b.start] = i
		c.reachable[i] = true
	}
	for i := range blocks {
		for _, s := range blocks[i].succ {
			blocks[s].pred = append(blocks[s].pred, i)
		}
	}
	c.computePostDominators()
	d := newTestDctx()
	d.cfg = c
	return d
}

func shortCondBlock(index int, insts ...isa.Inst) *block {
	return &block{index: index, start: index, insts: insts}
}

func shortCondLda(r uint32) isa.Inst {
	return isa.Inst{Insn: shortCondTable["lda"], Values: []isa.Value{{Kind: isa.Reg, Reg: r}}}
}

func shortCondSta(r uint32) isa.Inst {
	return isa.Inst{Insn: shortCondTable["sta"], Values: []isa.Value{{Kind: isa.Reg, Reg: r}}}
}

func shortCondTruth(mnemonic string) isa.Inst {
	return isa.Inst{Insn: shortCondTable[mnemonic]}
}

func shortCondJump(mnemonic string, target int) isa.Inst {
	return isa.Inst{Insn: shortCondTable[mnemonic], Target: target}
}

func shortCondJmp(target int) isa.Inst {
	return isa.Inst{Insn: shortCondTable["jmp"], Target: target}
}

func shortCondLdai(v int64) isa.Inst {
	return isa.Inst{Insn: shortCondTable["ldai"], Values: []isa.Value{{Kind: isa.Imm, Type: isa.ImmI32, I: v}}}
}

func shortCondReturn() isa.Inst {
	return isa.Inst{Insn: shortCondTable["return"]}
}

var shortCondTable = func() map[string]*isa.Insn {
	out := map[string]*isa.Insn{}
	for _, in := range isa.Table {
		if in == nil {
			continue
		}
		if _, ok := out[in.Mnemonic]; !ok {
			out[in.Mnemonic] = in
		}
	}
	return out
}()

func TestSimplifyBoolConditions(t *testing.T) {
	x := varExpr("x")
	cond := func(s Stmt) string { return StmtsToString(simplifyBoolConditions([]Stmt{s})) }
	cases := []struct {
		name string
		in   Stmt
		want string
	}{
		{
			name: "double negation in if",
			in:   &If{Cond: &Un{Op: "!!", X: x}},
			want: "if (x) {\n}\n",
		},
		{
			name: "negated ternary in if",
			in: &If{Cond: &Ternary{
				Cond: &Un{Op: "!!", X: x},
				Then: boolExpr(false),
				Else: boolExpr(true),
			}},
			want: "if (!x) {\n}\n",
		},
		{
			name: "positive ternary in if",
			in: &If{Cond: &Ternary{
				Cond: &Un{Op: "!!", X: &Bin{Op: "===", L: varExpr("a"), R: intExpr(1)}},
				Then: boolExpr(true),
				Else: boolExpr(false),
			}},
			want: "if (a === 1) {\n}\n",
		},
		{
			name: "ternary value folds to negation",
			in:   &Let{Name: "b", Decl: true, Value: &Ternary{Cond: &Un{Op: "!!", X: x}, Then: boolExpr(false), Else: boolExpr(true)}},
			want: "let b = !x;\n",
		},
		{
			name: "plain double negation value kept",
			in:   &Let{Name: "b", Decl: true, Value: &Un{Op: "!!", X: x}},
			want: "let b = !!x;\n",
		},
		{
			name: "double negation of bool-valued expression dropped",
			in: &Let{Name: "b", Decl: true, Value: &Un{Op: "!!", X: &Bin{
				Op: "||", L: &Bin{Op: "===", L: x, R: intExpr(0)}, R: &Bin{Op: "===", L: x, R: intExpr(1)},
			}}},
			want: "let b = x === 0 || x === 1;\n",
		},
		{
			name: "negated equality flips",
			in:   &If{Cond: &Un{Op: "!", X: &Bin{Op: "!==", L: x, R: intExpr(0)}}},
			want: "if (x === 0) {\n}\n",
		},
		{
			name: "nested loop and try conditions",
			in: &Try{
				Body:    []Stmt{&While{Cond: &Un{Op: "!!", X: x}, Body: []Stmt{&Break{}}}},
				Finally: []Stmt{&If{Cond: &Ternary{Cond: &Un{Op: "!!", X: x}, Then: boolExpr(false), Else: boolExpr(true)}}},
			},
			want: "try {\n  while (x) {\n    break;\n  }\n} finally {\n  if (!x) {\n  }\n}\n",
		},
		{
			name: "double negation condition evaluates call once",
			in:   &If{Cond: &Un{Op: "!!", X: optCall("f")}},
			want: "if (f()) {\n}\n",
		},
		{
			name: "double negation value call stays boolean",
			in:   &Let{Name: "b", Type: "boolean", Value: &Un{Op: "!!", X: optCall("f")}, Decl: true},
			want: "let b: boolean = !!f();\n",
		},
		{
			name: "boolean ternary call negates exactly once",
			in:   &Let{Name: "b", Value: &Ternary{Cond: &Un{Op: "!!", X: optCall("f")}, Then: boolExpr(false), Else: boolExpr(true)}, Decl: true},
			want: "let b = !f();\n",
		},
		{
			name: "boolean ternary call coerces once",
			in:   &Let{Name: "b", Value: &Ternary{Cond: &Un{Op: "!!", X: optCall("f")}, Then: boolExpr(true), Else: boolExpr(false)}, Decl: true},
			want: "let b = !!f();\n",
		},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			if got := cond(tc.in); got != tc.want {
				t.Fatalf("output = %q, want %q", got, tc.want)
			}
		})
	}
}

// TestShortCondTrailingNonAccInstruction keeps a test operand intact when the
// compiler inserts bookkeeping instructions that leave the accumulator
// unchanged before the conditional jump (for example generator resume moves).
func TestShortCondTrailingNonAccInstruction(t *testing.T) {
	mov := isa.Inst{
		Insn: shortCondTable["mov"],
		Values: []isa.Value{
			{Kind: isa.Reg, Reg: 4},
			{Kind: isa.Reg, Reg: 0},
		},
	}
	insts := [][]isa.Inst{
		{shortCondLda(0), shortCondJump("jeqz", 3)},
		{shortCondLda(1), mov, shortCondJump("jeqz", 3)},
		{shortCondLdai(1), shortCondSta(3), shortCondJmp(4)},
		{shortCondLdai(2), shortCondSta(3), shortCondJmp(4)},
		{shortCondLda(3), shortCondReturn()},
	}
	d := shortCondTestContext(t, insts, [][]int{{3, 1}, {3, 2}, {4}, {4}, {}})
	d.emitRange(0, len(insts), nil)
	got := StmtsToString(d.stmts)
	if !strings.Contains(got, "if (v0 && v1)") {
		t.Fatalf("trailing non-accumulator move blocked short-circuit recovery:\n%s", got)
	}
}
