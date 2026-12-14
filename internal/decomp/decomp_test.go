package decomp

import (
	"strings"
	"testing"

	"github.com/elnx/abdec/internal/abc"
	"github.com/elnx/abdec/internal/isa"
)

// newTestDctx returns a context that can execute single instructions. The ABC
// file is empty, so name operands resolve to "" without touching testdata.
func newTestDctx() *dctx {
	m := &abc.Method{Code: &abc.Code{NumVRegs: 4, NumArgs: 2}}
	return &dctx{
		f:       &abc.File{},
		m:       m,
		env:     &env{reg: map[uint32]Expr{}, lex: [][]Expr{{}}},
		decls:   map[string]bool{},
		need:    map[string]bool{},
		used:    map[uint32]bool{},
		emitted: map[int]bool{},
	}
}

func testInst(key uint16, vals ...isa.Value) *isa.Inst {
	insn := isa.Table[key]
	if insn == nil {
		panic("unknown test opcode")
	}
	return &isa.Inst{Insn: insn, Values: vals}
}

func regOperand(r uint32) isa.Value { return isa.Value{Kind: isa.Reg, Reg: r} }
func immOperand(v uint64) isa.Value { return isa.Value{Kind: isa.Imm, U: v} }
func idOperand() isa.Value {
	return isa.Value{Kind: isa.ID, IDKind: "string"}
}

func TestLdObjByValueUsesRegisterAsObject(t *testing.T) {
	d := newTestDctx()
	d.env.reg[1] = varExpr("obj")
	d.env.acc = stringExpr("key")
	d.exec(testInst(0x0085, immOperand(0), regOperand(1)))
	if got, want := exprString(d.acc()), `obj["key"]`; got != want {
		t.Fatalf("acc = %s, want %s", got, want)
	}
}

func TestLdObjByValueDeprecatedUsesTwoRegisters(t *testing.T) {
	d := newTestDctx()
	d.exec(testInst(0xfc1b, regOperand(1), regOperand(2)))
	if got, want := exprString(d.acc()), "v1[v2]"; got != want {
		t.Fatalf("acc = %s, want %s", got, want)
	}
}

func TestDeprecatedLdObjByNameUsesRegisterReceiver(t *testing.T) {
	d := newTestDctx()
	d.exec(testInst(0xfc25, idOperand(), regOperand(2)))
	if got, want := exprString(d.acc()), `v2[""]`; got != want {
		t.Fatalf("acc = %s, want %s", got, want)
	}
}

func TestDefineFieldByNameStoresAccumulator(t *testing.T) {
	d := newTestDctx()
	d.env.acc = stringExpr("value")
	d.exec(testInst(0x00db, immOperand(0), idOperand(), regOperand(2)))
	if len(d.stmts) != 1 {
		t.Fatalf("expected one store, got: %s", StmtsToString(d.stmts))
	}
	a, ok := d.stmts[0].(*Assign)
	if !ok {
		t.Fatalf("expected assignment, got %T", d.stmts[0])
	}
	p, ok := a.Target.(*Prop)
	if !ok {
		t.Fatalf("expected property target, got %T", a.Target)
	}
	if got, want := exprString(p.Obj), "v2"; got != want {
		t.Fatalf("target object = %s, want %s", got, want)
	}
	if got, want := exprString(a.Value), `"value"`; got != want {
		t.Fatalf("stored value = %s, want %s", got, want)
	}
	if got, want := exprString(d.acc()), `"value"`; got != want {
		t.Fatalf("definefieldbyname changed the accumulator: %s", got)
	}
}

func TestDefinePropertyByNameStoresAccumulator(t *testing.T) {
	d := newTestDctx()
	d.env.acc = stringExpr("value")
	d.exec(testInst(0x00dc, immOperand(0), idOperand(), regOperand(3)))
	a, ok := d.stmts[0].(*Assign)
	if !ok {
		t.Fatalf("expected assignment, got %T", d.stmts[0])
	}
	p, ok := a.Target.(*Prop)
	if !ok {
		t.Fatalf("expected property target, got %T", a.Target)
	}
	if got, want := exprString(p.Obj), "v3"; got != want {
		t.Fatalf("target object = %s, want %s", got, want)
	}
}

func TestStSuperByNameTargetsSuper(t *testing.T) {
	d := newTestDctx()
	d.env.acc = intExpr(1)
	d.exec(testInst(0x00d0, immOperand(0), idOperand(), regOperand(1)))
	if len(d.stmts) != 1 {
		t.Fatalf("expected one store, got: %s", StmtsToString(d.stmts))
	}
	a, ok := d.stmts[0].(*Assign)
	if !ok {
		t.Fatalf("expected assignment, got %T", d.stmts[0])
	}
	p, ok := a.Target.(*Prop)
	if !ok {
		t.Fatalf("expected property target, got %T", a.Target)
	}
	if got, want := exprString(p.Obj), "super"; got != want {
		t.Fatalf("target object = %s, want %s", got, want)
	}
}

func TestLdLexVarLevelThenSlot(t *testing.T) {
	d := newTestDctx()
	d.env.lex = [][]Expr{{varExpr("outer0"), varExpr("outer1")}}
	d.exec(testInst(0x008a, immOperand(0), immOperand(1)))
	if got, want := exprString(d.acc()), "outer1"; got != want {
		t.Fatalf("acc = %s, want %s", got, want)
	}

	// Unresolved slots are named level_slot and declared as needed.
	u := newTestDctx()
	u.env.lex = [][]Expr{{}, {}, {}}
	u.exec(testInst(0x008a, immOperand(2), immOperand(3)))
	if !u.need["$lex2_3"] {
		t.Fatalf("missing declaration for $lex2_3: %v", u.need)
	}
	if got, want := exprString(u.acc()), "$lex2_3"; got != want {
		t.Fatalf("acc = %s, want %s", got, want)
	}
}

func TestWideLdLexVarUsesSameImmediateOrder(t *testing.T) {
	d := newTestDctx()
	d.env.lex = [][]Expr{{varExpr("deep")}, {}}
	d.exec(testInst(0xfd0c, immOperand(1), immOperand(0)))
	if got, want := exprString(d.acc()), "deep"; got != want {
		t.Fatalf("acc = %s, want %s", got, want)
	}
}

func TestStLexVarLevelThenSlot(t *testing.T) {
	d := newTestDctx()
	d.env.lex = [][]Expr{{}, {}, {}}
	d.env.acc = varExpr("value")
	d.exec(testInst(0x008b, immOperand(1), immOperand(2)))
	if len(d.env.lex[1]) <= 2 {
		t.Fatalf("slot not stored: %v", d.env.lex)
	}
	if got, want := exprString(d.env.lex[1][2]), "value"; got != want {
		t.Fatalf("stored = %s, want %s", got, want)
	}
	if len(d.env.lex[2]) != 0 {
		t.Fatalf("store used the wrong environment level: %v", d.env.lex)
	}
}

func TestPrefixedMnemonicsMatchBase(t *testing.T) {
	cases := map[string]string{
		"wide.ldlexvar":         "ldlexvar",
		"deprecated.neg":        "neg",
		"callruntime.istrue":    "callruntime.istrue",
		"throw.undefinedifhole": "throw.undefinedifhole",
		"ldobjbyname":           "ldobjbyname",
	}
	for in, want := range cases {
		if got := baseMnemonic(in); got != want {
			t.Fatalf("baseMnemonic(%q) = %q, want %q", in, got, want)
		}
	}
}

func TestDeprecatedUnaryUsesRegisterOperand(t *testing.T) {
	d := newTestDctx()
	d.env.reg[2] = varExpr("x")
	d.exec(testInst(0xfc07, regOperand(2))) // deprecated.neg v2
	if got, want := exprString(d.acc()), "-x"; got != want {
		t.Fatalf("acc = %s, want %s", got, want)
	}
}

func TestMethodDoesNotDeclareArguments(t *testing.T) {
	f := openFixture(t)
	var target *abc.Method
	for _, c := range f.Classes {
		for _, m := range c.Methods {
			if c.Name == "_GLOBAL" && m.Name == "format" {
				target = m
			}
		}
	}
	if target == nil {
		t.Fatal("format method not found in fixture")
	}
	res, err := Method(f, target)
	if err != nil {
		t.Fatal(err)
	}
	if len(res.Decls) != 0 {
		t.Fatalf("argument registers were declared as locals: %v", res.Decls)
	}
	if got := StmtsToString(res.Stmts); !strings.Contains(got, "return a2.title;") {
		t.Fatalf("unexpected body:\n%s", got)
	}
}

func TestBadJumpTargetsEmitComments(t *testing.T) {
	cases := []struct {
		name string
		code []byte
		want string
	}{
		{"unconditional", []byte{0x4d, 0x9c}, "bad jump target -100"},
		{"conditional", []byte{0x4f, 0xe0}, "bad jump target -32"},
	}
	for _, c := range cases {
		t.Run(c.name, func(t *testing.T) {
			m := &abc.Method{Code: &abc.Code{NumVRegs: 1, Bytes: c.code, CodeSize: uint32(len(c.code))}}
			res, err := Method(&abc.File{}, m)
			if err != nil {
				t.Fatal(err)
			}
			got := StmtsToString(res.Stmts)
			if !strings.Contains(got, c.want) {
				t.Fatalf("missing %q in:\n%s", c.want, got)
			}
		})
	}
}

func jumpBlock(idx, target int) *block {
	insn := isa.Table[0x4d]
	return &block{
		index: idx,
		start: idx,
		insts: []isa.Inst{{Offset: idx, Insn: insn, Target: target}},
	}
}

func loopTestCtx(blocks []*block) *dctx {
	d := newTestDctx()
	c := &cfg{
		blocks:    blocks,
		byOffset:  map[int]int{},
		reachable: make([]bool, len(blocks)),
		loops:     map[int]*loop{},
	}
	for i, b := range blocks {
		c.byOffset[b.start] = i
		c.reachable[i] = true
	}
	d.cfg = c
	return d
}

func newLoopTestCtx(blocks []*block) (*dctx, *loop) {
	d := loopTestCtx(blocks)
	body := newBitset(len(blocks))
	body.set(0)
	body.set(1)
	l := &loop{header: 0, latch: 1, end: 2, body: body}
	d.cfg.loops[0] = l
	return d, l
}

func TestLoopJumpEmitsBreakAndContinue(t *testing.T) {
	// A jump back to the header is a continue; a jump past the body is a
	// break.
	blocks := []*block{jumpBlock(0, 0), jumpBlock(1, 2), jumpBlock(2, 2)}
	d, l := newLoopTestCtx(blocks)
	d.emitLoop(l)
	got := StmtsToString(d.stmts)
	if want := "while (true) {\n  continue;\n  break;\n}\n"; got != want {
		t.Fatalf("got:\n%s\nwant:\n%s", got, want)
	}
}

func TestLoopFallthroughAndTrailingContinue(t *testing.T) {
	// A jump to the next body block is plain fallthrough, and a trailing
	// continue at the end of the body is redundant.
	blocks := []*block{jumpBlock(0, 1), jumpBlock(1, 0), jumpBlock(2, 2)}
	d, l := newLoopTestCtx(blocks)
	d.emitLoop(l)
	got := StmtsToString(d.stmts)
	if strings.Contains(got, "break;") {
		t.Fatalf("fallthrough was turned into break:\n%s", got)
	}
	if want := "while (true) {\n}\n"; got != want {
		t.Fatalf("got:\n%s\nwant:\n%s", got, want)
	}
}

func TestSplitLoopCondition(t *testing.T) {
	body := []Stmt{
		&If{Cond: varExpr("done"), Then: []Stmt{&Break{}}},
		&ExprStmt{Value: varExpr("step")},
	}
	cond, rest := splitLoopCondition(body)
	if got, want := StmtsToString([]Stmt{&While{Cond: cond, Body: rest}}), "while (!done) {\n  step;\n}\n"; got != want {
		t.Fatalf("got:\n%s\nwant:\n%s", got, want)
	}
	if _, rest := splitLoopCondition([]Stmt{&If{Cond: varExpr("x"), Then: []Stmt{&Continue{}}}}); rest == nil {
		t.Fatal("non-break guard must not be removed")
	}
}

func TestDoWhileRendersTrailingCondition(t *testing.T) {
	got := StmtsToString([]Stmt{
		&DoWhile{Cond: varExpr("keep"), Body: []Stmt{&ExprStmt{Value: varExpr("step")}}},
	})
	if want := "do {\n  step;\n} while (keep);\n"; got != want {
		t.Fatalf("got:\n%s\nwant:\n%s", got, want)
	}
}

func TestNestedDoWhileRenders(t *testing.T) {
	inner := &DoWhile{Cond: varExpr("inner"), Body: []Stmt{&ExprStmt{Value: varExpr("step")}}}
	got := StmtsToString([]Stmt{&While{Cond: varExpr("outer"), Body: []Stmt{inner}}})
	want := "while (outer) {\n  do {\n    step;\n  } while (inner);\n}\n"
	if got != want {
		t.Fatalf("got:\n%s\nwant:\n%s", got, want)
	}
}

func TestLoopStatementTrailingGuardBecomesDoWhile(t *testing.T) {
	body := []Stmt{
		&ExprStmt{Value: varExpr("step")},
		&If{Cond: varExpr("done"), Then: []Stmt{&Break{}}},
	}
	got := StmtsToString([]Stmt{loopStatement(body)})
	if want := "do {\n  step;\n} while (!done);\n"; got != want {
		t.Fatalf("got:\n%s\nwant:\n%s", got, want)
	}
}

func TestLoopStatementPrefersLeadingGuard(t *testing.T) {
	body := []Stmt{
		&If{Cond: varExpr("first"), Then: []Stmt{&Break{}}},
		&ExprStmt{Value: varExpr("step")},
		&If{Cond: varExpr("done"), Then: []Stmt{&Break{}}},
	}
	got := StmtsToString([]Stmt{loopStatement(body)})
	want := "while (!first) {\n  step;\n  if (done) {\n    break;\n  }\n}\n"
	if got != want {
		t.Fatalf("got:\n%s\nwant:\n%s", got, want)
	}
}

func TestLoopStatementSingleGuardUsesWhile(t *testing.T) {
	// The only statement is both the leading and the trailing guard; the
	// leading form is preferred.
	body := []Stmt{&If{Cond: varExpr("done"), Then: []Stmt{&Break{}}}}
	stmt := loopStatement(body)
	w, ok := stmt.(*While)
	if !ok {
		t.Fatalf("got %T, want *While", stmt)
	}
	if w.Cond == nil {
		t.Fatal("leading guard was not recovered")
	}
	if got, want := StmtsToString([]Stmt{stmt}), "while (!done) {\n}\n"; got != want {
		t.Fatalf("got:\n%s\nwant:\n%s", got, want)
	}
}

func TestLoopStatementRequiresExactTrailingBreakGuard(t *testing.T) {
	cases := []struct {
		name  string
		guard *If
	}{
		{"non-break then", &If{Cond: varExpr("done"), Then: []Stmt{&ExprStmt{Value: varExpr("other")}}}},
		{"else branch", &If{Cond: varExpr("done"), Then: []Stmt{&Break{}}, Else: []Stmt{&ExprStmt{Value: varExpr("other")}}}},
		{"extra then statement", &If{Cond: varExpr("done"), Then: []Stmt{&Break{}, &ExprStmt{Value: varExpr("other")}}}},
	}
	for _, c := range cases {
		t.Run(c.name, func(t *testing.T) {
			body := []Stmt{&ExprStmt{Value: varExpr("step")}, c.guard}
			stmt := loopStatement(body)
			if _, ok := stmt.(*DoWhile); ok {
				t.Fatalf("non-break trailing if was converted:\n%s", StmtsToString([]Stmt{stmt}))
			}
			w, ok := stmt.(*While)
			if !ok || w.Cond != nil {
				t.Fatalf("loop shape changed:\n%s", StmtsToString([]Stmt{stmt}))
			}
		})
	}
}

func TestLoopStatementTrailingGuardRejectsLoopLevelContinue(t *testing.T) {
	conts := map[string]Stmt{
		"plain": &Continue{},
		"if":    &If{Cond: varExpr("c"), Then: []Stmt{&Continue{}}},
		"else":  &If{Cond: varExpr("c"), Then: []Stmt{&ExprStmt{Value: varExpr("s")}}, Else: []Stmt{&Continue{}}},
		"try":   &Try{Body: []Stmt{&Continue{}}},
		"catch": &Try{Body: []Stmt{&ExprStmt{Value: varExpr("s")}}, Catches: []Catch{{Body: []Stmt{&Continue{}}}}},
	}
	for name, cont := range conts {
		t.Run(name, func(t *testing.T) {
			body := []Stmt{cont, &If{Cond: varExpr("done"), Then: []Stmt{&Break{}}}}
			stmt := loopStatement(body)
			if _, ok := stmt.(*DoWhile); ok {
				t.Fatalf("continue bypassing the latch was converted:\n%s", StmtsToString([]Stmt{stmt}))
			}
		})
	}
}

func TestLoopStatementTrailingGuardIgnoresNestedLoopContinue(t *testing.T) {
	body := []Stmt{
		&While{Cond: varExpr("x"), Body: []Stmt{
			&If{Cond: varExpr("c"), Then: []Stmt{&Continue{}}},
		}},
		&DoWhile{Cond: varExpr("y"), Body: []Stmt{&Continue{}}},
		&ExprStmt{Value: varExpr("step")},
		&If{Cond: varExpr("done"), Then: []Stmt{&Break{}}},
	}
	stmt := loopStatement(body)
	dw, ok := stmt.(*DoWhile)
	if !ok {
		t.Fatalf("nested-loop continues blocked the rewrite: %T", stmt)
	}
	if got, want := StmtsToString([]Stmt{dw}), "do {\n  while (x) {\n    if (c) {\n      continue;\n    }\n  }\n  do {\n    continue;\n  } while (y);\n  step;\n} while (!done);\n"; got != want {
		t.Fatalf("got:\n%s\nwant:\n%s", got, want)
	}
}

func TestLoopStatementEmptyBodyStaysWhileTrue(t *testing.T) {
	got := StmtsToString([]Stmt{loopStatement(nil)})
	if want := "while (true) {\n}\n"; got != want {
		t.Fatalf("got:\n%s\nwant:\n%s", got, want)
	}
}

func TestEmitLoopRecoversTrailingGuard(t *testing.T) {
	// while (true) { body; if (done) break; } built from CFG blocks: the
	// header falls through to the body, and the latch jumps back to the
	// header so its fallthrough is the loop exit.
	jnez := testInst(0x0051).Insn
	blocks := []*block{
		jumpBlock(0, 1),
		{index: 1, start: 1, insts: []isa.Inst{{Offset: 1, Unknown: true, Opcode: 0xff}}},
		{index: 2, start: 2, insts: []isa.Inst{{Offset: 2, Insn: jnez, Target: 0}}},
	}
	d := loopTestCtx(blocks)
	body := newBitset(len(blocks))
	body.set(0)
	body.set(1)
	body.set(2)
	l := &loop{header: 0, latch: 2, end: 3, body: body}
	d.cfg.loops[0] = l
	d.env.acc = varExpr("done")
	d.emitLoop(l)
	got := StmtsToString(d.stmts)
	if want := "do {\n  // unknown opcode 0xff\n} while (done);\n"; got != want {
		t.Fatalf("got:\n%s\nwant:\n%s", got, want)
	}
}

func TestLoopStatementLeadingGuardKeepsContinue(t *testing.T) {
	body := []Stmt{
		&If{Cond: varExpr("done"), Then: []Stmt{&Break{}}},
		&If{Cond: varExpr("skip"), Then: []Stmt{&Continue{}}},
		&ExprStmt{Value: varExpr("step")},
	}
	got := StmtsToString([]Stmt{loopStatement(body)})
	want := "while (!done) {\n  if (skip) {\n    continue;\n  }\n  step;\n}\n"
	if got != want {
		t.Fatalf("got:\n%s\nwant:\n%s", got, want)
	}
}

func TestBinaryNonCommutativeOrder(t *testing.T) {
	cases := []struct {
		mnemonic string
		want     string
	}{
		{"less", "v0 < n"},
		{"sub2", "v0 - n"},
		{"div2", "v0 / n"},
	}
	for _, tc := range cases {
		d := newTestDctx()
		d.env.acc = varExpr("n")
		d.generic(&isa.Inst{Insn: &isa.Insn{Mnemonic: tc.mnemonic}, Values: []isa.Value{regOperand(0)}}, "op")
		if got := exprString(d.acc()); got != tc.want {
			t.Fatalf("%s: got %q, want %q", tc.mnemonic, got, tc.want)
		}
	}
}
