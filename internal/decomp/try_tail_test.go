package decomp

import (
	"strings"
	"testing"

	"github.com/elnx/abdec/internal/isa"
)

func guardArmTestCFG(t *testing.T) (*cfg, *dctx) {
	t.Helper()
	blocks := []*block{
		regionTestBlock(0, regionTestJnez, 3, 3, 1),
		regionTestBlock(1, regionTestNop, 0, 3),
		regionTestBlock(2, regionTestJmp, 3, 3),
		regionTestBlock(3, regionTestRet, 0),
	}
	c := regionTestCFG(blocks)
	attachTryTestMetadata(c, tryRegion{
		blockStart: 1, blockEnd: 2,
		catches: []tryCatch{{start: 2, end: 3, typeName: "any"}},
	})
	d := newTryLoopTestDctx(t, c, nil)
	return c, d
}

func TestGuardArmJoinStructuresClosedTryArm(t *testing.T) {
	_, d := guardArmTestCFG(t)
	if got := d.guardArmJoin(0, 3, 1, 3); got != 3 {
		t.Fatalf("guardArmJoin = %d, want 3", got)
	}

	// A handler that escapes the arm is not a closed guard body.
	eblocks := []*block{
		regionTestBlock(0, regionTestJnez, 3, 3, 1),
		regionTestBlock(1, regionTestNop, 0, 3),
		regionTestBlock(2, regionTestJmp, 4, 4),
		regionTestBlock(3, regionTestRet, 0),
		regionTestBlock(4, regionTestRet, 0),
	}
	ec := regionTestCFG(eblocks)
	attachTryTestMetadata(ec, tryRegion{
		blockStart: 1, blockEnd: 2,
		catches: []tryCatch{{start: 2, end: 3, typeName: "any"}},
	})
	esc := newTryLoopTestDctx(t, ec, nil)
	if got := esc.guardArmJoin(0, 3, 1, 3); got != -1 {
		t.Fatalf("guardArmJoin accepted an escaping handler: %d", got)
	}

	// A try whose handler lies outside the arm must not be swallowed.
	blocks := []*block{
		regionTestBlock(0, regionTestJnez, 3, 3, 1),
		regionTestBlock(1, regionTestNop, 0, 3),
		regionTestBlock(2, regionTestJmp, 3, 3),
		regionTestBlock(3, regionTestRet, 0),
		regionTestBlock(4, regionTestRet, 0),
	}
	c := regionTestCFG(blocks)
	attachTryTestMetadata(c, tryRegion{
		blockStart: 1, blockEnd: 2,
		catches: []tryCatch{{start: 4, end: 5, typeName: "any"}},
	})
	handlers := newTryLoopTestDctx(t, c, nil)
	if got := handlers.guardArmJoin(0, 3, 1, 3); got != -1 {
		t.Fatalf("guardArmJoin accepted a handler outside the arm: %d", got)
	}

	// Without a contained try the specialized try-guard recovery declines.
	plain := regionTestCFG([]*block{
		regionTestBlock(0, regionTestJnez, 3, 3, 1),
		regionTestBlock(1, regionTestNop, 0, 3),
		regionTestBlock(2, regionTestJmp, 3, 3),
		regionTestBlock(3, regionTestRet, 0),
	})
	dplain := newTryLoopTestDctx(t, plain, nil)
	if got := dplain.guardArmJoin(0, 3, 1, 3); got != -1 {
		t.Fatalf("guardArmJoin accepted an arm without a try: %d", got)
	}
}

func TestGuardArmCondUnsafe(t *testing.T) {
	for _, cond := range []Expr{
		&Un{Op: "!!", X: varExpr("v8")},
		&Un{Op: "!", X: varExpr("$t1")},
		&Bin{Op: "==", L: varExpr("$t0"), R: &Prop{Obj: varExpr("$t0"), Name: "return"}},
	} {
		if !guardArmCondUnsafe(cond) {
			t.Fatalf("guardArmCondUnsafe(%s) = false", exprString(cond))
		}
	}
	if guardArmCondUnsafe(&Bin{Op: "===", L: varExpr("sa"), R: nullExpr()}) {
		t.Fatal("user null guard was marked unsafe")
	}
}

func TestLoopCrossesSplitTry(t *testing.T) {
	blocks := []*block{
		tryLoopFlowBlock(0, []int{3, 1},
			isaLoadReg(1),
			tryLoopTargetInst(0x0051, 3)),
		tryLoopFlowBlock(1, []int{2},
			tryLoopTargetInst(0x004d, 2)),
		tryLoopFlowBlock(2, []int{0},
			tryLoopTargetInst(0x004d, 0)),
		tryLoopFlowBlock(3, nil, returnUndefInst()),
	}
	c := regionTestCFG(blocks)
	attachTryTestMetadata(c, tryRegion{
		blockStart: 1, blockEnd: 2,
		catches: []tryCatch{{start: 2, end: 3, typeName: "any"}},
	})
	d := newTryLoopTestDctx(t, c, map[uint32]Expr{1: varExpr("i")})
	l := c.loops[0]
	if l == nil {
		t.Fatal("handcrafted try loop was not detected")
	}
	d.ranges = []emitRangeSpan{{0, 4}, {0, 1}}
	if !d.loopCrossesSplitTry(l, 1) {
		t.Fatalf("split try loop was not recognized (loop=%+v)", l)
	}
	// The expansion must stay within the enclosing emission range.
	d.ranges = []emitRangeSpan{{0, 2}, {0, 1}}
	if d.loopCrossesSplitTry(l, 1) {
		t.Fatal("loopCrossesSplitTry crossed the enclosing range")
	}
	// A boundary that is not a nested try start is not a split boundary.
	d.ranges = []emitRangeSpan{{0, 4}, {0, 2}}
	if d.loopCrossesSplitTry(l, 2) {
		t.Fatal("loopCrossesSplitTry accepted a non-try boundary")
	}
}

func TestRecoverForAllowsNamedTrailingCopy(t *testing.T) {
	d := &dctx{stmts: []Stmt{
		&Let{Name: "v8", Value: intExpr(0), Decl: true},
		&Let{Name: "e", Decl: true},
	}}
	body := []Stmt{
		&Assign{Target: varExpr("v8"), Value: &Bin{Op: "+", L: varExpr("v8"), R: intExpr(1)}},
		&Assign{Target: varExpr("e"), Value: &Call{Callee: varExpr("Number"), Args: []Expr{varExpr("v8")}}},
	}
	st := d.recoverFor(&While{Cond: &Bin{Op: "<", L: varExpr("v8"), R: intExpr(5)}, Body: body}, nil)
	f, ok := st.(*For)
	if !ok {
		t.Fatalf("named trailing materialization copy blocked for recovery: %T", st)
	}
	got := StmtsToString([]Stmt{f})
	if !strings.Contains(got, "e = Number(v8)") || !strings.Contains(got, "v8 = v8 + 1") {
		t.Fatalf("post clause lost materialization copy:\n%s", got)
	}

	// A side-effecting trailing statement is not a materialization copy.
	side := []Stmt{
		&Assign{Target: varExpr("v8"), Value: &Bin{Op: "+", L: varExpr("v8"), R: intExpr(1)}},
		&Assign{Target: varExpr("e"), Value: &Prop{Obj: varExpr("obj"), Name: "value"}},
	}
	if st := d.recoverFor(&While{Cond: &Bin{Op: "<", L: varExpr("v8"), R: intExpr(5)}, Body: side}, nil); st != nil {
		if _, ok := st.(*While); !ok {
			t.Fatalf("side-effecting tail was folded into a for loop: %T", st)
		}
	}
}

// isaLoadReg builds the lda register instruction used by try-loop fixtures.
func isaLoadReg(r uint32) isa.Inst {
	return isa.Inst{Insn: isa.Table[0x0060], Values: []isa.Value{regOperand(r)}}
}

func returnUndefInst() isa.Inst {
	return isa.Inst{Insn: isa.Table[0x0065]}
}
