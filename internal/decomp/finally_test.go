package decomp

import (
	"strings"
	"testing"

	"github.com/elnx/abdec/internal/isa"
)

func TestFinallySafetyFiltersRejectUnsafeBodies(t *testing.T) {
	cases := []struct {
		name  string
		stmts []Stmt
		want  bool
		check func([]Stmt) bool
	}{
		{
			name:  "label",
			stmts: []Stmt{&Label{Name: "$L1"}, &ExprStmt{Value: varExpr("cleanup")}},
			want:  true,
			check: finallyBodyHasControlMarkers,
		},
		{
			name:  "goto",
			stmts: []Stmt{&Goto{Name: "$L1"}},
			want:  true,
			check: finallyBodyHasControlMarkers,
		},
		{
			name:  "unstructured comment",
			stmts: []Stmt{&Comment{Text: "unstructured catch"}},
			want:  true,
			check: finallyBodyHasUnstructured,
		},
		{
			name:  "exception binding",
			stmts: []Stmt{&ExprStmt{Value: varExpr("$exception")}},
			want:  true,
			check: finallyBodyHasException,
		},
		{
			name:  "value return",
			stmts: []Stmt{&Return{Value: varExpr("cleanupResult")}},
			want:  true,
			check: finallyBodyHasValueReturn,
		},
		{
			name:  "plain cleanup",
			stmts: []Stmt{&ExprStmt{Value: varExpr("cleanup")}},
			want:  false,
			check: func(stmts []Stmt) bool {
				return finallyBodyHasControlMarkers(stmts) || finallyBodyHasUnstructured(stmts) ||
					finallyBodyHasException(stmts) || finallyBodyHasValueReturn(stmts)
			},
		},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			if got := tc.check(tc.stmts); got != tc.want {
				t.Fatalf("check = %v, want %v", got, tc.want)
			}
		})
	}
}

// TestFinalizerClassifiedAsCFGMetadata checks that the finally dispatcher is
// recognized from the CFG alone, before any emission, and that the flag is
// mirrored into both handler views.
func TestFinalizerClassifiedAsCFGMetadata(t *testing.T) {
	f, m := openAbcMethod(t, "../../testdata/finally_probe.abc", "#*#cleanupProbe")
	c := buildCFG(f, m.Code.Bytes, m.Code.TryBlocks)
	if !c.finalizersKnown {
		t.Fatal("handler classification did not run")
	}
	var finalizers, regular int
	for _, tr := range c.tries {
		for _, h := range tr.catches {
			if !h.finalizer {
				regular++
				continue
			}
			finalizers++
			if h.finalizerEnd <= h.start || h.finalizerEnd > len(c.blocks) {
				t.Fatalf("finalizer span [%d,%d) is out of range", h.start, h.finalizerEnd)
			}
			if !c.hasFinallySentinel(h.start, h.finalizerEnd) {
				t.Fatalf("finalizer [%d,%d) lacks dispatcher sentinels", h.start, h.finalizerEnd)
			}
			if end, ok := c.finalizerSpan(h); !ok || end != h.finalizerEnd {
				t.Fatalf("pure classifier = (%d,%v), want (%d,true)", end, ok, h.finalizerEnd)
			}
		}
	}
	if finalizers != 1 || regular != 1 {
		t.Fatalf("finalizers=%d regular=%d, want 1/1", finalizers, regular)
	}
	mirrored := 0
	for _, h := range c.handlers {
		if h.finalizer {
			mirrored++
		}
	}
	if mirrored != finalizers {
		t.Fatalf("%d handlers carry the finalizer flag, want %d", mirrored, finalizers)
	}
}

// TestFinallyRegionFlattensSharedCatchWrapper covers a compiler shape where
// the finally region starts at the outer try and covers the whole catch
// region: the protected body is emitted as one nested try with the user catch,
// and the finally wraps it. Flattening restores the source's single
// try/catch/finally instead of "try { try { } catch { } } finally { }".
func TestFinallyRegionFlattensSharedCatchWrapper(t *testing.T) {
	for _, name := range []string{"#*#cleanupProbe", "#*#finallyReturnProbe"} {
		f, m := openAbcMethod(t, "../../testdata/finally_probe.abc", name)
		res, err := Method(f, m)
		if err != nil {
			t.Fatalf("%s: %v", name, err)
		}
		src := StmtsToString(res.Stmts)
		if got := strings.Count(src, "try {"); got != 1 {
			t.Fatalf("%s: try statements = %d, want 1:\n%s", name, got, src)
		}
		if got := strings.Count(src, "} catch ($exception: any) {"); got != 1 {
			t.Fatalf("%s: catch clauses = %d, want 1:\n%s", name, got, src)
		}
		if got := strings.Count(src, "} finally {"); got != 1 {
			t.Fatalf("%s: finally clauses = %d, want 1:\n%s", name, got, src)
		}
		ci := strings.Index(src, "} catch ($exception: any) {")
		fi := strings.Index(src, "} finally {")
		if ci < 0 || fi < ci {
			t.Fatalf("%s: catch/finally are not siblings:\n%s", name, src)
		}
		if strings.Contains(src, "try {\n  try {") {
			t.Fatalf("%s: finally still wraps a nested try:\n%s", name, src)
		}
	}
	f, m := openAbcMethod(t, "../../testdata/finally_probe.abc", "#*#cleanupProbe")
	res, err := Method(f, m)
	if err != nil {
		t.Fatal(err)
	}
	want := "} catch ($exception: any) {\n  log(\"caught\");\n} finally {\n  log(\"cleanup\");\n}\n"
	if src := StmtsToString(res.Stmts); !strings.Contains(src, want) {
		t.Fatalf("catch and finally are not one statement:\n%s", src)
	}
}

// TestDropDuplicateFinallyNestedSingleTry covers the async/state-machine shape
// where an outer finally region wraps one nested try with catches. The outer
// body list has length one, but the inlined cleanup copies live inside the
// nested try body and its catches.
func TestDropDuplicateFinallyNestedSingleTry(t *testing.T) {
	cleanup := func() Stmt {
		return &ExprStmt{Value: &Call{
			Callee: &Prop{Obj: varExpr("data"), Name: "reclaim"},
		}}
	}
	finally := []Stmt{cleanup()}
	inner := &Try{
		Body: []Stmt{
			&ExprStmt{Value: varExpr("work")},
			cleanup(),
			&Return{Value: varExpr("v")},
		},
		Catches: []Catch{{
			Param: "$exception",
			Type:  "any",
			Body: []Stmt{
				cleanup(),
				&Return{},
			},
		}},
	}
	outer := []Stmt{inner}
	got := StmtsToString(dropDuplicateFinally(outer, finally))
	if strings.Contains(got, "data.reclaim") {
		t.Fatalf("inlined cleanup was not removed from nested try:\n%s", got)
	}
	if !strings.Contains(got, "work;") || !strings.Contains(got, "return v;") {
		t.Fatalf("nested try body was damaged:\n%s", got)
	}
	if want := "} catch ($exception: any) {\n  return;\n}"; !strings.Contains(got, want) {
		t.Fatalf("nested catch body was damaged:\n%s", got)
	}
}

// TestDropDuplicateFinallyPreservesSideEffects pins that only an exact cleanup
// copy is removed. A body call that differs from the finalizer stays, and a
// multi-statement finalizer is not matched partially.
func TestDropDuplicateFinallyPreservesSideEffects(t *testing.T) {
	call := func(name string) Stmt {
		return &ExprStmt{Value: &Call{Callee: varExpr(name)}}
	}
	finally := []Stmt{call("closeA"), call("closeB")}
	body := []Stmt{
		call("closeA"),
		call("otherWork"),
		&Return{},
	}
	got := StmtsToString(dropDuplicateFinally(body, finally))
	if !strings.Contains(got, "closeA();") || !strings.Contains(got, "otherWork();") {
		t.Fatalf("non-matching body calls were removed:\n%s", got)
	}
	// A complete tail copy before a return is removed, while the finalizer
	// statements themselves remain owned by the caller's finally clause.
	copied := []Stmt{call("closeA"), call("closeB"), &Return{}}
	got = StmtsToString(dropDuplicateFinally(copied, finally))
	if strings.Contains(got, "closeA") || strings.Contains(got, "closeB") {
		t.Fatalf("exact duplicate finally copy was kept:\n%s", got)
	}
	if got != "return;\n" {
		t.Fatalf("body after removal = %q, want return", got)
	}
	// Staging statements around the finalizer must not hide the real cleanup
	// copy, but the finalizer's side-effecting statements are preserved.
	withStaging := []Stmt{
		&Let{Name: "saved", Decl: true, Value: undefinedExpr()},
		call("closeA"),
		&Assign{Target: varExpr("saved"), Value: &Prop{Obj: varExpr("reply"), Name: "reclaim"}},
	}
	got = StmtsToString(dropDuplicateFinally([]Stmt{call("closeA"), &Return{}}, withStaging))
	if got != "return;\n" {
		t.Fatalf("staged finalizer copy was not removed: %q", got)
	}
}

func TestFinalizerSpanTrimsContinuationJump(t *testing.T) {
	// Handler entry block 1 carries the dispatcher sentinels, block 2 is the
	// completion outcome, block 3 is a pure jump to the continuation block 4,
	// and block 4 is a second handler root that terminates the span. The
	// trailing jump must be trimmed so extraction does not reject a valid
	// finalizer with a synthetic control marker.
	blocks := []*block{
		tryLoopFlowBlock(0, nil, isa.Inst{Insn: isa.Table[0x0000]}),
		tryLoopFlowBlock(1, []int{2},
			isa.Inst{Insn: isa.Table[0x0070]},
			isa.Inst{Insn: isa.Table[0x0010]}),
		tryLoopFlowBlock(2, []int{3}, isa.Inst{Insn: isa.Table[0x0065]}),
		tryLoopFlowBlock(3, []int{4}, tryLoopTargetInst(0x004d, 4)),
		tryLoopFlowBlock(4, nil, isa.Inst{Insn: isa.Table[0x0000]}),
	}
	c := regionTestCFG(blocks)
	c.handlerAt = map[int]int{4: 0}
	h := tryCatch{start: 1, end: 2, typeName: "any"}
	end, ok := c.finalizerSpan(h)
	if !ok {
		t.Fatal("finalizer dispatcher was not recognized")
	}
	if end != 3 {
		t.Fatalf("finalizer span end = %d, want 3 (trailing continuation jump trimmed)", end)
	}
	if !c.hasFinallySentinel(h.start, end) {
		t.Fatal("trimmed span lost the dispatcher sentinels")
	}
	// The emission-side normalization must not re-expand the trimmed span back
	// to handlerEnd via the continuation block.
	d := newTestDctx()
	d.cfg = c
	if got, ok := d.finalizerSpan(h); !ok || got != end {
		t.Fatalf("dctx finalizerSpan = (%d,%v), want (%d,true)", got, ok, end)
	}
}

func TestExceptionRethrowGuardAcceptsEitherOperandOrder(t *testing.T) {
	th := &Throw{Value: varExpr("$exception")}
	for _, cond := range []Expr{
		&Bin{Op: "!=", L: varExpr("$exception"), R: undefinedExpr()},
		&Bin{Op: "!=", L: undefinedExpr(), R: varExpr("$exception")},
		&Bin{Op: "!==", L: varExpr("$exception"), R: undefinedExpr()},
		&Bin{Op: "!==", L: undefinedExpr(), R: varExpr("$exception")},
	} {
		if !exceptionRethrowGuard(&If{Cond: cond, Then: []Stmt{th}}) {
			t.Fatalf("reversed/forward rethrow guard not recognized: %s", exprString(cond))
		}
	}
	if exceptionRethrowGuard(&If{Cond: &Bin{Op: "!=", L: varExpr("x"), R: undefinedExpr()}, Then: []Stmt{th}}) {
		t.Fatal("guard with non-exception operand was accepted")
	}

	cleanup := &ExprStmt{Value: &Call{Callee: varExpr("log"), Args: []Expr{stringExpr("cleanup")}}}
	guard := &If{Cond: &Bin{Op: "!=", L: undefinedExpr(), R: varExpr("$exception")}, Then: []Stmt{th}}
	stmts := []Stmt{
		&If{
			Cond: &Bin{Op: "==", L: undefinedExpr(), R: undefinedExpr()},
			Then: []Stmt{cleanup, guard, &Return{}},
		},
	}
	if got, want := StmtsToString(stripFinallyList(stmts)), "log(\"cleanup\");\n"; got != want {
		t.Fatalf("stripFinallyList with reversed guard:\n%s\nwant:\n%s", got, want)
	}
}

func TestFinalizerRejectsCatchHandlerFallingThroughToDispatcher(t *testing.T) {
	// A real catch handler can fall into a shared continuation block that
	// carries the finally sentinels for a later try. The handler must not be
	// classified as a finalizer just because the expanded span contains them.
	blocks := []*block{
		tryLoopFlowBlock(0, []int{1},
			isa.Inst{Insn: isa.Table[0x0061]},
			isa.Inst{Insn: isa.Table[0x0060]},
			isa.Inst{Insn: isa.Table[0x0042]}),
		tryLoopFlowBlock(1, []int{3, 2},
			isa.Inst{Insn: isa.Table[0x0070]},
			isa.Inst{Insn: isa.Table[0x0061]},
			isa.Inst{Insn: isa.Table[0x0060]},
			isa.Inst{Insn: isa.Table[0x0010]},
			isa.Inst{Insn: isa.Table[0x004f]}),
		tryLoopFlowBlock(2, nil,
			isa.Inst{Insn: isa.Table[0x0060]},
			isa.Inst{Insn: isa.Table[0xfe00]}),
		tryLoopFlowBlock(3, nil, isa.Inst{Insn: isa.Table[0x0065]}),
		tryLoopFlowBlock(4, []int{1}, tryLoopTargetInst(0x004d, 1)),
	}
	c := regionTestCFG(blocks)
	h := tryCatch{start: 0, end: 4, typeName: "any"}
	if end, ok := c.finalizerSpan(h); ok {
		t.Fatalf("real catch handler was classified as finalizer with span %d", end)
	}
}

func TestFinalizerMinimalEntryAcceptsDirectHoleCheck(t *testing.T) {
	blocks := []*block{
		tryLoopFlowBlock(0, []int{1, 2},
			isa.Inst{Insn: isa.Table[0x0061]},
			isa.Inst{Insn: isa.Table[0x006d]},
			isa.Inst{Insn: isa.Table[0x0029]},
			isa.Inst{Insn: isa.Table[0x0070]},
			isa.Inst{Insn: isa.Table[0x0061]},
			isa.Inst{Insn: isa.Table[0x0060]},
			isa.Inst{Insn: isa.Table[0x0010]},
			isa.Inst{Insn: isa.Table[0x004f]}),
		tryLoopFlowBlock(1, nil,
			isa.Inst{Insn: isa.Table[0x0060]},
			isa.Inst{Insn: isa.Table[0xfe00]}),
		tryLoopFlowBlock(2, nil, isa.Inst{Insn: isa.Table[0x0065]}),
	}
	c := regionTestCFG(blocks)
	h := tryCatch{start: 0, end: 3, typeName: "any"}
	end, ok := c.finalizerSpan(h)
	if !ok || end != 3 {
		t.Fatalf("minimal finalizer = (%d,%v), want (3,true)", end, ok)
	}
}

func TestFinalizerSpanTrimsTrailingValueReturnContinuation(t *testing.T) {
	// Async lowering resolves the returned promise in a shared epilogue block
	// after the pending-exception check. That value return is the normal
	// continuation after the try/finally, not part of the finally body.
	blocks := []*block{
		tryLoopFlowBlock(0, []int{2, 1},
			isa.Inst{Insn: isa.Table[0x0061]},
			isa.Inst{Insn: isa.Table[0x0000]},
			isa.Inst{Insn: isa.Table[0x000f]},
			isa.Inst{Insn: isa.Table[0x004f]}),
		tryLoopFlowBlock(1, []int{2}, isa.Inst{Insn: isa.Table[0x00d5]}),
		tryLoopFlowBlock(2, []int{4, 3},
			isa.Inst{Insn: isa.Table[0x0070]},
			isa.Inst{Insn: isa.Table[0x0061]},
			isa.Inst{Insn: isa.Table[0x0060]},
			isa.Inst{Insn: isa.Table[0x0010]},
			isa.Inst{Insn: isa.Table[0x004f]}),
		tryLoopFlowBlock(3, nil,
			isa.Inst{Insn: isa.Table[0x0060]},
			isa.Inst{Insn: isa.Table[0xfe00]}),
		tryLoopFlowBlock(4, nil,
			isa.Inst{Insn: isa.Table[0x0060]},
			isa.Inst{Insn: isa.Table[0x0064]}),
	}
	c := regionTestCFG(blocks)
	h := tryCatch{start: 0, end: 5, typeName: "any"}
	end, ok := c.finalizerSpan(h)
	if !ok || end != 4 {
		t.Fatalf("finalizer span = (%d,%v), want (4,true) without trailing return value", end, ok)
	}
}

func TestStripFinallyDeadLocalsDropsAccumulatorStaging(t *testing.T) {
	stmts := []Stmt{
		&Assign{Target: varExpr("f"), Value: undefinedExpr()},
		&Let{Name: "e", Decl: true, Value: undefinedExpr()},
		&Let{Name: "$acc5", Decl: true, Value: &Bin{Op: "==", L: undefinedExpr(), R: undefinedExpr()}},
		&If{
			Cond: &Bin{Op: "==", L: undefinedExpr(), R: undefinedExpr()},
			Then: []Stmt{
				&Assign{Target: varExpr("gRunning"), Value: boolExpr(false)},
				&Assign{Target: varExpr("f"), Value: varExpr("$acc5")},
				&Assign{Target: varExpr("e"), Value: boolExpr(false)},
				&Assign{Target: varExpr("$acc5"), Value: boolExpr(false)},
			},
		},
	}
	got := StmtsToString(stripFinallyDeadLocals(stripFinallyList(stmts), map[string]bool{"f": true, "e": true}))
	if want := "gRunning = false;\n"; got != want {
		t.Fatalf("staged finalizer = %q, want %q", got, want)
	}
	// A live source local keeps its assignment.
	live := []Stmt{&Assign{Target: varExpr("active"), Value: boolExpr(false)}}
	if out := StmtsToString(stripFinallyDeadLocals(live, map[string]bool{"f": true})); out != "active = false;\n" {
		t.Fatalf("live assignment dropped: %q", out)
	}
	// A side effect staged through a dead name must stay as a bare call.
	effect := []Stmt{&Assign{Target: varExpr("f"), Value: &Call{Callee: varExpr("close")}}}
	if out := StmtsToString(stripFinallyDeadLocals(effect, map[string]bool{"f": true})); out != "close();\n" {
		t.Fatalf("side effect dropped: %q", out)
	}
}

func TestFinalizerStaleDebugNamesOnlyClosedLocals(t *testing.T) {
	c := &cfg{blocks: []*block{
		{start: 0, end: 10},
		{start: 50, end: 70},
	}}
	d := &dctx{
		cfg: c,
		debug: &debugLocals{
			byReg: map[uint32]debugLocal{
				7: {name: "f"},
				8: {name: "e"},
				9: {name: "g"},
			},
			ranges: map[uint32][]debugRange{
				7: {{name: "f", start: 0, end: 20}},
				8: {{name: "e", start: 80, end: 90}},
				9: {{name: "g", start: 40, end: 100}},
			},
		},
	}
	stale := d.finalizerStaleDebugNames(tryCatch{start: 1, end: 2, typeName: "any"}, 2)
	if !stale["f"] || !stale["e"] {
		t.Fatalf("closed debug locals not stale: %v", stale)
	}
	if stale["g"] {
		t.Fatalf("live debug local marked stale: %v", stale)
	}
}

func TestFinalizerSpanIncludesNestedCleanupHandler(t *testing.T) {
	// A try/catch inside finally is represented by a nested handler root whose
	// block has no normal predecessor. The outer finalizer span must include
	// that handler and continue into the cleanup tail and pending check.
	blocks := []*block{
		tryLoopFlowBlock(0, []int{1}, isa.Inst{Insn: isa.Table[0x0000]}),
		tryLoopFlowBlock(1, []int{2}, isa.Inst{Insn: isa.Table[0x0061]}),
		tryLoopFlowBlock(2, []int{4, 3},
			isa.Inst{Insn: isa.Table[0x0060]},
			isa.Inst{Insn: isa.Table[0x0000]},
			isa.Inst{Insn: isa.Table[0x000f]},
			tryLoopTargetInst(0x004f, 4)),
		tryLoopFlowBlock(3, []int{5}, isa.Inst{Insn: isa.Table[0x0002]}),
		tryLoopFlowBlock(4, []int{5}, isa.Inst{Insn: isa.Table[0x0061]}),
		tryLoopFlowBlock(5, []int{6}, isa.Inst{Insn: isa.Table[0x0001]}),
		tryLoopFlowBlock(6, []int{8, 7},
			isa.Inst{Insn: isa.Table[0x0060]},
			isa.Inst{Insn: isa.Table[0x0070]},
			isa.Inst{Insn: isa.Table[0x0061]},
			isa.Inst{Insn: isa.Table[0x0010]},
			tryLoopTargetInst(0x004f, 8)),
		tryLoopFlowBlock(7, nil,
			isa.Inst{Insn: isa.Table[0x0060]},
			isa.Inst{Insn: isa.Table[0xfe00]}),
		tryLoopFlowBlock(8, nil,
			isa.Inst{Insn: isa.Table[0x0000]},
			isa.Inst{Insn: isa.Table[0x0064]}),
	}
	c := regionTestCFG(blocks)
	attachTryTestMetadata(c,
		tryRegion{blockStart: 0, blockEnd: 1, catches: []tryCatch{{start: 1, end: 2, typeName: "any"}}},
		tryRegion{blockStart: 3, blockEnd: 4, catches: []tryCatch{{start: 4, end: 5, typeName: "any"}}},
	)
	h := c.tries[0].catches[0]
	end, ok := c.finalizerSpan(h)
	if !ok {
		t.Fatal("finalizer with nested cleanup handler was not recognized")
	}
	if end != 8 {
		t.Fatalf("finalizer span end = %d, want 8", end)
	}
	if !c.hasFinallySentinel(h.start, end) {
		t.Fatal("finalizer span lost its pending-exception sentinel")
	}
}

func TestFinalizerSpanCrossesTerminalSideExit(t *testing.T) {
	// A conditional in the finalizer can branch to a throw side-exit block
	// before the continuation blocks. The span must skip past that terminal
	// block instead of treating it as the end of the dispatcher.
	blocks := []*block{
		tryLoopFlowBlock(0, []int{1}, isa.Inst{Insn: isa.Table[0x0000]}),
		tryLoopFlowBlock(1, []int{2}, isa.Inst{Insn: isa.Table[0x0061]}),
		tryLoopFlowBlock(2, []int{4, 3},
			isa.Inst{Insn: isa.Table[0x0060]},
			isa.Inst{Insn: isa.Table[0x0000]},
			isa.Inst{Insn: isa.Table[0x000f]},
			tryLoopTargetInst(0x004f, 4)),
		tryLoopFlowBlock(3, nil,
			isa.Inst{Insn: isa.Table[0x0060]},
			isa.Inst{Insn: isa.Table[0xfe00]}),
		tryLoopFlowBlock(4, []int{5}, isa.Inst{Insn: isa.Table[0x0002]}),
		tryLoopFlowBlock(5, []int{6}, isa.Inst{Insn: isa.Table[0x0001]}),
		tryLoopFlowBlock(6, []int{8, 7},
			isa.Inst{Insn: isa.Table[0x0060]},
			isa.Inst{Insn: isa.Table[0x0070]},
			isa.Inst{Insn: isa.Table[0x0061]},
			isa.Inst{Insn: isa.Table[0x0010]},
			tryLoopTargetInst(0x004f, 8)),
		tryLoopFlowBlock(7, nil,
			isa.Inst{Insn: isa.Table[0x0060]},
			isa.Inst{Insn: isa.Table[0xfe00]}),
		tryLoopFlowBlock(8, nil,
			isa.Inst{Insn: isa.Table[0x0000]},
			isa.Inst{Insn: isa.Table[0x0064]}),
	}
	c := regionTestCFG(blocks)
	attachTryTestMetadata(c,
		tryRegion{blockStart: 0, blockEnd: 1, catches: []tryCatch{{start: 1, end: 2, typeName: "any"}}},
	)
	h := c.tries[0].catches[0]
	end, ok := c.finalizerSpan(h)
	if !ok {
		t.Fatal("finalizer with terminal side-exit was not recognized")
	}
	if end != 8 {
		t.Fatalf("finalizer span end = %d, want 8", end)
	}
	if !c.hasFinallySentinel(h.start, end) {
		t.Fatal("finalizer span stopped before the pending-exception sentinel")
	}
}

func TestFinallyBodyHasExceptionScopesNestedCatchBinding(t *testing.T) {
	nested := []Stmt{&Try{
		Body: []Stmt{&ExprStmt{Value: varExpr("work")}},
		Catches: []Catch{{
			Type:  "any",
			Param: "$exception",
			Body:  []Stmt{&ExprStmt{Value: &Prop{Obj: varExpr("$exception"), Name: "message"}}},
		}},
	}}
	if finallyBodyHasException(nested) {
		t.Fatal("nested catch parameter was treated as a free exception reference")
	}
	free := []Stmt{
		nested[0],
		&ExprStmt{Value: varExpr("$exception")},
	}
	if !finallyBodyHasException(free) {
		t.Fatal("free exception reference outside the nested catch was accepted")
	}
}

func TestStripFinallyFoldsLiteralAndSentinelConditions(t *testing.T) {
	cleanup := &ExprStmt{Value: &Call{Callee: varExpr("cleanup")}}
	stmts := []Stmt{
		&If{
			Cond: &Un{Op: "!", X: boolExpr(false)},
			Then: []Stmt{
				cleanup,
				&If{
					Cond: &Bin{Op: "!=", L: undefinedExpr(), R: undefinedExpr()},
					Then: []Stmt{&Throw{Value: undefinedExpr()}},
				},
				&If{
					Cond: &Bin{Op: "!=", L: varExpr("$exception"), R: undefinedExpr()},
					Then: []Stmt{&Throw{Value: varExpr("$exception")}},
				},
			},
		},
	}
	got := StmtsToString(stripFinallyList(stmts))
	if want := "cleanup();\n"; got != want {
		t.Fatalf("stripped finally = %q, want %q", got, want)
	}
	// A runtime condition must keep its branch intact.
	runtime := []Stmt{&If{
		Cond: varExpr("ready"),
		Then: []Stmt{cleanup},
		Else: []Stmt{&ExprStmt{Value: varExpr("fallback")}},
	}}
	branches, ok := stripFinallyWrappers(runtime, map[string]bool{})[0].(*If)
	if !ok || !isVar(branches.Cond, "ready") || len(branches.Then) != 1 || len(branches.Else) != 1 {
		t.Fatalf("runtime branch was altered: %s", StmtsToString(stripFinallyWrappers(runtime, map[string]bool{})))
	}
}

func TestStripFinallyDeadLocalsPreservesLiveTemporary(t *testing.T) {
	call := &Call{Callee: &Prop{Obj: varExpr("obj"), Name: "work"}}
	stmts := []Stmt{
		&Let{Name: "$t2", Decl: true, Value: call},
		&Let{Name: "$await0", Decl: true, Value: &Await{X: varExpr("$t2")}},
		&Assign{Target: varExpr("f"), Value: undefinedExpr()},
	}
	got := StmtsToString(stripFinallyDeadLocals(stmts, map[string]bool{"f": true}))
	want := "let $t2 = obj.work();\nlet $await0 = await $t2;\n"
	if got != want {
		t.Fatalf("live temporary was dropped:\n%s\nwant:\n%s", got, want)
	}
}

func TestFinallyEssentialDoesNotMutateNestedStatements(t *testing.T) {
	stmts := []Stmt{&Try{
		Body: []Stmt{
			&Let{Name: "$acc3", Decl: true, Value: boolExpr(true)},
			&Assign{Target: varExpr("$acc3"), Value: boolExpr(false)},
		},
	}}
	_ = finallyEssential(stmts)
	got := StmtsToString(stmts)
	if !strings.Contains(got, "let $acc3 = true;") || !strings.Contains(got, "$acc3 = false;") {
		t.Fatalf("projection mutated the source finalizer:\n%s", got)
	}
}

// TestStripFinallyCompletionStagingKeepsCleanup covers the raw finalizer shape
// that R13 leaked into source: register/accumulator completion staging reads
// the tautology accumulator, hiding it from the simple use count. The staging
// must disappear while both cleanup calls survive as bare expressions.
func TestStripFinallyCompletionStagingKeepsCleanup(t *testing.T) {
	stmts := []Stmt{
		&Let{Name: "v10", Decl: true, Value: undefinedExpr()},
		&Let{Name: "result", Decl: true, Value: undefinedExpr()},
		&Let{Name: "ret", Decl: true},
		&Let{Name: "$acc2", Decl: true, Value: &Bin{Op: "==", L: undefinedExpr(), R: undefinedExpr()}},
		&If{
			Cond: &Bin{Op: "==", L: undefinedExpr(), R: undefinedExpr()},
			Then: []Stmt{
				&Let{Name: "$t3", Decl: true, Value: &Call{Callee: &Prop{Obj: varExpr("data"), Name: "reclaim"}}},
				&Let{Name: "$t4", Decl: true, Value: &Call{Callee: &Prop{Obj: varExpr("reply"), Name: "reclaim"}}},
				&Assign{Target: varExpr("v10"), Value: varExpr("$acc2")},
				&Assign{Target: varExpr("result"), Value: &Prop{Obj: varExpr("reply"), Name: "reclaim"}},
				&Assign{Target: varExpr("ret"), Value: varExpr("reply")},
				&Assign{Target: varExpr("$acc2"), Value: varExpr("$t4")},
			},
		},
	}
	got := StmtsToString(stripFinallyDeadLocals(stripFinallyList(stmts), map[string]bool{"result": true, "ret": true}))
	want := "data.reclaim();\nreply.reclaim();\n"
	if got != want {
		t.Fatalf("stripped finalizer:\n%s\nwant:\n%s", got, want)
	}

	// Compiler staging must also be stripped when debug info marks nothing
	// stale; the names are still compiler registers/accumulators.
	noStale := []Stmt{
		&Let{Name: "v10", Decl: true, Value: undefinedExpr()},
		&Let{Name: "$acc2", Decl: true, Value: &Bin{Op: "!=", L: undefinedExpr(), R: undefinedExpr()}},
		&If{
			Cond: &Bin{Op: "==", L: undefinedExpr(), R: undefinedExpr()},
			Then: []Stmt{
				&Let{Name: "$t3", Decl: true, Value: &Call{Callee: &Prop{Obj: varExpr("data"), Name: "reclaim"}}},
				&Assign{Target: varExpr("v10"), Value: varExpr("$acc2")},
				&Assign{Target: varExpr("$acc2"), Value: &Call{Callee: &Prop{Obj: varExpr("reply"), Name: "reclaim"}}},
			},
		},
	}
	got = StmtsToString(stripFinallyDeadLocals(stripFinallyList(noStale), nil))
	if got != want {
		t.Fatalf("stripped finalizer without stale names:\n%s\nwant:\n%s", got, want)
	}
}

// TestStripFinallyPreservesAwaitTemporary pins that live lowering temporaries
// in a finalizer (the promise operand of await) stay declared while unused
// completion staging is removed.
func TestStripFinallyPreservesAwaitTemporary(t *testing.T) {
	stmts := []Stmt{
		&Let{Name: "$t2", Decl: true, Value: &Call{Callee: varExpr("load")}},
		&Let{Name: "$await0", Decl: true, Value: &Await{X: varExpr("$t2")}},
		&Let{Name: "$acc1", Decl: true, Value: &Bin{Op: "==", L: undefinedExpr(), R: undefinedExpr()}},
		&Assign{Target: varExpr("$acc1"), Value: &Call{Callee: varExpr("cleanup")}},
	}
	got := StmtsToString(stripFinallyDeadLocals(stripFinallyList(stmts), nil))
	want := "let $t2 = load();\nlet $await0 = await $t2;\ncleanup();\n"
	if got != want {
		t.Fatalf("finalizer with await temporary:\n%s\nwant:\n%s", got, want)
	}
}

// TestStripFinallyPreservesLiveAccumulator pins that an accumulator read by a
// surviving statement is not dropped even when initialized from a completion
// tautology.
func TestStripFinallyPreservesLiveAccumulator(t *testing.T) {
	stmts := []Stmt{
		&Let{Name: "$acc3", Decl: true, Value: &Bin{Op: "==", L: undefinedExpr(), R: undefinedExpr()}},
		&Assign{Target: varExpr("$acc3"), Value: &Call{Callee: varExpr("load")}},
		&ExprStmt{Value: &Call{Callee: varExpr("sink"), Args: []Expr{varExpr("$acc3")}}},
	}
	got := StmtsToString(stripFinallyDeadLocals(stripFinallyList(stmts), nil))
	want := "let $acc3 = undefined == undefined;\n$acc3 = load();\nsink($acc3);\n"
	if got != want {
		t.Fatalf("live accumulator was altered:\n%s\nwant:\n%s", got, want)
	}
}

// TestStripFinallyDropsDeadCompletionCopy covers the shape where the
// completion accumulator is copied into a source-named local that is dead in
// the finalizer; both the copy and the accumulator staging disappear while
// side-effecting cleanup calls remain.
func TestStripFinallyDropsDeadCompletionCopy(t *testing.T) {
	stmts := []Stmt{
		&Assign{Target: varExpr("option"), Value: undefinedExpr()},
		&Let{Name: "$acc6", Decl: true, Value: &Bin{Op: "==", L: undefinedExpr(), R: undefinedExpr()}},
		&ExprStmt{Value: &Call{Callee: &Prop{Obj: varExpr("data"), Name: "reclaim"}}},
		&Let{Name: "$t8", Decl: true, Value: &Call{Callee: &Prop{Obj: varExpr("reply"), Name: "reclaim"}}},
		&Assign{Target: varExpr("option"), Value: varExpr("$acc6")},
		&Assign{Target: varExpr("$acc6"), Value: varExpr("$t8")},
	}
	got := StmtsToString(stripFinallyDeadLocals(stripFinallyList(stmts), nil))
	want := "option = undefined;\ndata.reclaim();\nreply.reclaim();\n"
	if got != want {
		t.Fatalf("finalizer with dead completion copy:\n%s\nwant:\n%s", got, want)
	}
}
