package decomp

import (
	"strings"
	"testing"

	"github.com/elnx/abdec/internal/isa"
)

// TestGuardArmSkipsEnclosingTryHandler covers a guard inside a try whose
// target is the try's post-handler continuation. The handler belongs to the
// enclosing try, not to either conditional arm, so the arm block sets must
// exclude it while guardArmJoin still proves the continuation.
func TestGuardArmSkipsEnclosingTryHandler(t *testing.T) {
	blocks := []*block{
		regionTestBlock(0, regionTestJnez, 4, 4, 1),
		regionTestBlock(1, regionTestNop, 0, 2),
		regionTestBlock(2, regionTestJmp, 4, 4),
		regionTestBlock(3, regionTestNop, 0, 4),
		regionTestBlock(4, regionTestRet, 0),
	}
	c := regionTestCFG(blocks)
	attachTryTestMetadata(c, tryRegion{
		blockStart: 0, blockEnd: 2,
		catches: []tryCatch{{start: 3, end: 5, typeName: "any"}},
	})
	c.buildExceptionEdges()
	d := newTryLoopTestDctx(t, c, nil)
	d.ranges = []emitRangeSpan{{lo: 0, hi: len(blocks)}, {lo: 0, hi: 2}}
	if got := d.guardArmJoin(0, 4, 1, 2); got != 4 {
		t.Fatalf("guardArmJoin = %d, want 4", got)
	}
	arms := d.armBlockSet(1, 4)
	if arms[3] {
		t.Fatalf("arm block set included enclosing try handler: %v", arms)
	}
	if !arms[1] || !arms[2] {
		t.Fatalf("arm block set lost its own blocks: %v", arms)
	}
	short, ok := d.shortCondBranchSet(1, 0, 4)
	if !ok {
		t.Fatal("shortCondBranchSet rejected the closed arm")
	}
	if short[3] {
		t.Fatalf("short-circuit branch set included enclosing try handler: %v", short)
	}
}

// TestTryContinuationTerminalGuard covers a try body whose fallthrough block
// returns while the guard target is the post-handler continuation. The guard
// becomes if (!cond) { return; } inside the try without a jump across catch.
func TestTryContinuationTerminalGuard(t *testing.T) {
	blocks := []*block{
		regionTestBlock(0, regionTestJnez, 3, 3, 1),
		regionTestBlock(1, regionTestRet, 0),
		regionTestBlock(2, regionTestNop, 0, 3),
		regionTestBlock(3, regionTestRet, 0),
	}
	c := regionTestCFG(blocks)
	attachTryTestMetadata(c, tryRegion{
		blockStart: 0, blockEnd: 2,
		catches: []tryCatch{{start: 2, end: 4, typeName: "any"}},
	})
	d := newTryLoopTestDctx(t, c, nil)
	d.env.acc = varExpr("c")
	d.emitAll()
	got := StmtsToString(d.stmts)
	if strings.Contains(got, "unstructured") || strings.Contains(got, "goto $L") {
		t.Fatalf("terminal try-continuation guard kept fallback:\n%s", got)
	}
	for _, want := range []string{"try {", "if (!c) {", "return;", "} catch ($exception: any) {"} {
		if !strings.Contains(got, want) {
			t.Fatalf("missing %q in:\n%s", want, got)
		}
	}
}

// TestTerminalArmStructuresTryArm covers a guard whose fallthrough arm is a
// closed terminal region containing a try/catch. The arm moves into
// if (!cond) while the taken target remains the continuation.
func TestTerminalArmStructuresTryArm(t *testing.T) {
	blocks := []*block{
		regionTestBlock(0, regionTestJnez, 5, 5, 1),
		regionTestBlock(1, regionTestNop, 0, 2),
		regionTestBlock(2, regionTestJmp, 4, 4),
		regionTestBlock(3, regionTestNop, 0, 4),
		regionTestBlock(4, regionTestRet, 0),
		regionTestBlock(5, regionTestRet, 0),
	}
	c := regionTestCFG(blocks)
	attachTryTestMetadata(c, tryRegion{
		blockStart: 1, blockEnd: 2,
		catches: []tryCatch{{start: 3, end: 5, typeName: "any"}},
	})
	d := newTryLoopTestDctx(t, c, nil)
	d.env.acc = varExpr("c")
	d.emitAll()
	got := StmtsToString(d.stmts)
	if strings.Contains(got, "unstructured") || strings.Contains(got, "goto $L") {
		t.Fatalf("terminal try arm kept fallback:\n%s", got)
	}
	for _, want := range []string{"if (!c) {", "try {", "} catch ($exception: any) {"} {
		if !strings.Contains(got, want) {
			t.Fatalf("missing %q in:\n%s", want, got)
		}
	}
}

// TestForwardTryBodyAllowsNestedTry covers a guard before a try that contains
// another try in its protected body: nested exception regions are owned by the
// outer try emitter, so the guard still structures as one self-contained arm.
func TestForwardTryBodyAllowsNestedTry(t *testing.T) {
	blocks := []*block{
		regionTestBlock(0, regionTestJnez, 7, 7, 1),
		regionTestBlock(1, regionTestNop, 0, 2),
		regionTestBlock(2, regionTestNop, 0, 3),
		regionTestBlock(3, regionTestNop, 0, 4),
		regionTestBlock(4, regionTestNop, 0, 6),
		regionTestBlock(5, regionTestJmp, 7, 7),
		regionTestBlock(6, regionTestNop, 0, 7),
		regionTestBlock(7, regionTestRet, 0),
	}
	c := regionTestCFG(blocks)
	attachTryTestMetadata(c,
		tryRegion{
			blockStart: 2, blockEnd: 6,
			catches: []tryCatch{{start: 6, end: 8, typeName: "any"}},
		},
		tryRegion{
			blockStart: 3, blockEnd: 4,
			catches: []tryCatch{{start: 4, end: 5, typeName: "any"}},
		},
	)
	d := newTryLoopTestDctx(t, c, nil)
	if !d.forwardTryBodyOnly(1, 7) {
		t.Fatal("forwardTryBodyOnly rejected a guard before a try with a nested try")
	}
}

// TestForOfCleanBodyDropsCloseStagingAfterMarker keeps the iterator-close
// marker cleanup from leaving a dangling unstructured catch when the handler
// only staged the exception and a boolean close flag before later cleanup
// removes those dead stores.
func TestForOfCleanBodyDropsCloseStagingAfterMarker(t *testing.T) {
	proto := newForOfProtocol(nil)
	body := []Stmt{
		&Comment{Text: "unstructured catch"},
		&Let{Name: "v10", Value: varExpr("$exception"), Decl: true},
		&Let{Name: "$acc8", Value: &Un{Op: "!!", X: boolExpr(false)}, Decl: true},
	}
	got := forOfCleanBody(body, proto)
	if strings.Contains(StmtsToString(got), "unstructured catch") {
		t.Fatalf("close staging marker survived:\n%s", StmtsToString(got))
	}
	// A real user statement after the marker must preserve the diagnostic.
	user := []Stmt{
		&Comment{Text: "unstructured catch"},
		&ExprStmt{Value: &Call{Callee: varExpr("userCall")}},
	}
	kept := forOfCleanBody(user, proto)
	if !strings.Contains(StmtsToString(kept), "unstructured catch") {
		t.Fatalf("user code after marker lost its diagnostic:\n%s", StmtsToString(kept))
	}
}

// TestPureUndefinedReturnBlockAsyncForm recognizes the async lowering form of
// returning undefined as a side-effect-free early return target.
func TestPureUndefinedReturnBlockAsyncForm(t *testing.T) {
	asyncReturn := &block{insts: []isa.Inst{
		{Insn: flowInsn("ldundefined")},
		{Insn: flowInsn("asyncfunctionresolve")},
		{Insn: flowInsn("return")},
	}}
	if !pureUndefinedReturnBlock(asyncReturn) {
		t.Fatal("async undefined return block was not recognized")
	}
	valueReturn := &block{insts: []isa.Inst{
		{Insn: flowInsn("ldtrue")},
		{Insn: flowInsn("asyncfunctionresolve")},
		{Insn: flowInsn("return")},
	}}
	if pureUndefinedReturnBlock(valueReturn) {
		t.Fatal("value-returning block was treated as undefined return")
	}
}
