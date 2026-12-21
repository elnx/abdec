package decomp

import (
	"os"
	"strings"
	"testing"

	"github.com/elnx/abdec/internal/abc"
	"github.com/elnx/abdec/internal/isa"
)

func openTryFixtureMethod(t *testing.T, name string) (*abc.File, *abc.Method) {
	t.Helper()
	data, err := os.ReadFile("../../testdata/structure_default_api.abc")
	if err != nil {
		t.Fatal(err)
	}
	f, err := abc.Open(data)
	if err != nil {
		t.Fatal(err)
	}
	for _, c := range f.Classes {
		for _, m := range c.Methods {
			if m.Name == name {
				return f, m
			}
		}
	}
	t.Fatalf("method %s not found", name)
	return nil, nil
}

func TestCFGHandlerReachability(t *testing.T) {
	f, m := openTryFixtureMethod(t, "func_main_0")
	c := buildCFG(f, m.Code.Bytes, m.Code.TryBlocks)
	if len(c.tries) != 1 || len(c.handlers) != 1 {
		t.Fatalf("tries=%d handlers=%d, want 1/1", len(c.tries), len(c.handlers))
	}
	reg := c.tries[0]
	if got := c.blocks[reg.blockStart].start; got != 17 {
		t.Fatalf("try start block offset = %d, want 17", got)
	}
	if got := c.blocks[reg.blockEnd].start; got != 133 {
		t.Fatalf("try end block offset = %d, want 133", got)
	}
	h := c.handlers[0]
	if got := c.blocks[h.start].start; got != 135 {
		t.Fatalf("handler block offset = %d, want 135", got)
	}
	if got := c.blocks[h.end].start; got != 142 {
		t.Fatalf("handler end block offset = %d, want 142", got)
	}
	if !c.reachable[h.start] {
		t.Fatal("handler entry block is not reachable")
	}
	if len(c.blocks[h.start].pred) != 0 {
		t.Fatalf("handler has %d normal predecessors, want 0", len(c.blocks[h.start].pred))
	}
	if h.typeName != "any" {
		t.Fatalf("catch-all type = %q, want any", h.typeName)
	}
	if idx, ok := c.handlerAt[h.start]; !ok || c.handlers[idx].start != h.start {
		t.Fatal("handler metadata is not indexed by entry block")
	}
}

func TestTryCatchRendering(t *testing.T) {
	try := &Try{
		Body: []Stmt{
			&Let{Name: "x", Value: intExpr(1), Decl: true},
			&ExprStmt{Value: &Call{Callee: varExpr("f")}},
		},
		Catches: []Catch{
			{
				Type:  "Error",
				Param: "e",
				Body:  []Stmt{&Throw{Value: varExpr("e")}},
			},
			{
				// Catch-all: empty type/param fall back to any/$exception.
				Body: []Stmt{&Throw{Value: varExpr("$exception")}},
			},
		},
	}
	want := strings.Join([]string{
		"try {",
		"  let x = 1;",
		"  f();",
		"} catch (e: Error) {",
		"  throw e;",
		"} catch ($exception: any) {",
		"  throw $exception;",
		"}",
		"",
	}, "\n")
	if got := StmtsToString([]Stmt{try}); got != want {
		t.Fatalf("rendered try:\n%s\nwant:\n%s", got, want)
	}
}

func TestThrowRenderingAndTerminal(t *testing.T) {
	got := StmtsToString([]Stmt{&Throw{Value: stringExpr("boom")}})
	if got != "throw \"boom\";\n" {
		t.Fatalf("rendered throw = %q", got)
	}
	if !endsTerminal([]Stmt{&Throw{Value: nil}}) {
		t.Fatal("throw is not considered terminal")
	}
}

func syntheticTryMethod() *abc.Method {
	code := []byte{
		0x00,       // ldundefined
		0xfe, 0x00, // throw
		0x61, 0x00, // sta v0
		0x60, 0x00, // lda v0
		0xfe, 0x00, // throw
		0x65, // returnundefined
	}
	return &abc.Method{
		Name: "try_probe",
		Code: &abc.Code{
			NumVRegs: 1,
			CodeSize: uint32(len(code)),
			Bytes:    code,
			TryBlocks: []abc.TryBlock{{
				StartPC: 0,
				Length:  3,
				Catches: []abc.CatchBlock{{HandlerPC: 3, CodeSize: 6}},
			}},
		},
	}
}

func probeTryMethod(name string, code []byte, tries []abc.TryBlock) *abc.Method {
	return &abc.Method{
		Name: name,
		Code: &abc.Code{
			NumVRegs:  2,
			CodeSize:  uint32(len(code)),
			Bytes:     code,
			TryBlocks: tries,
		},
	}
}

func decompileProbeTry(t *testing.T, m *abc.Method) (string, *Result) {
	t.Helper()
	res, err := Method(&abc.File{}, m)
	if err != nil {
		t.Fatal(err)
	}
	return StmtsToString(res.Stmts), res
}

func TestSyntheticTryCatchStructuring(t *testing.T) {
	m := syntheticTryMethod()
	res, err := Method(&abc.File{}, m)
	if err != nil {
		t.Fatal(err)
	}
	want := "throw undefined;\n"
	got := StmtsToString(res.Stmts)
	if got != want {
		t.Fatalf("synthetic try output:\n%s\nwant:\n%s", got, want)
	}
	if strings.Contains(strings.Join(res.Decls, ","), "$exception") {
		t.Fatalf("elided rethrow handler still declared $exception: %v", res.Decls)
	}
}

func TestPureRethrowDegenerateHandlerElided(t *testing.T) {
	m := probeTryMethod("degenerate_rethrow", []byte{
		0x4d, 0x02, // jmp to offset 2
		0x65,       // returnundefined (offset 2)
		0x61, 0x00, // sta v0 (handler, offset 3)
		0x60, 0x00, // lda v0
		0xfe, 0x00, // throw
	}, []abc.TryBlock{{
		StartPC: 0,
		Length:  0,
		Catches: []abc.CatchBlock{{HandlerPC: 3, CodeSize: 6}},
	}})
	got, res := decompileProbeTry(t, m)
	if got != "return;\n" {
		t.Fatalf("degenerate rethrow output:\n%s", got)
	}
	if strings.Contains(strings.Join(res.Decls, ","), "$exception") {
		t.Fatalf("elided degenerate handler still declared $exception: %v", res.Decls)
	}
}

func TestRealCatchPreserved(t *testing.T) {
	m := probeTryMethod("real_catch", []byte{
		0x00,       // ldundefined
		0xfe, 0x00, // throw
		0x61, 0x00, // sta v0
		0x60, 0x00, // lda v0
		0x64, // return
	}, []abc.TryBlock{{
		StartPC: 0,
		Length:  3,
		Catches: []abc.CatchBlock{{HandlerPC: 3, CodeSize: 5}},
	}})
	got, _ := decompileProbeTry(t, m)
	for _, want := range []string{
		"try {",
		"  throw undefined;",
		"} catch ($exception: any) {",
		"  return $exception;",
		"}",
	} {
		if !strings.Contains(got, want) {
			t.Fatalf("real catch lost %q in:\n%s", want, got)
		}
	}
}

func TestHandlerWithExtraInstructionPreserved(t *testing.T) {
	m := probeTryMethod("extra_handler", []byte{
		0x00,       // ldundefined
		0xfe, 0x00, // throw
		0x61, 0x00, // sta v0
		0x62, 0x07, 0x00, 0x00, 0x00, // ldai 7
		0x60, 0x00, // lda v0
		0xfe, 0x00, // throw
	}, []abc.TryBlock{{
		StartPC: 0,
		Length:  3,
		Catches: []abc.CatchBlock{{HandlerPC: 3, CodeSize: 11}},
	}})
	got, _ := decompileProbeTry(t, m)
	if !strings.Contains(got, "try {") || !strings.Contains(got, "} catch ($exception: any) {") {
		t.Fatalf("handler with extra instruction was unwrapped:\n%s", got)
	}
	if !strings.Contains(got, "throw $exception;") {
		t.Fatalf("handler rethrow was dropped:\n%s", got)
	}
}

func TestPureRethrowSharedContinuationPreserved(t *testing.T) {
	m := probeTryMethod("shared_rethrow", []byte{
		0x02,       // ldtrue
		0x51, 0x05, // jnez to handler entry at offset 6
		0x00,       // ldundefined (protected start 3)
		0xfe, 0x00, // throw
		0x61, 0x00, // sta v0 (handler at 6)
		0x60, 0x00, // lda v0
		0xfe, 0x00, // throw
	}, []abc.TryBlock{{
		StartPC: 3,
		Length:  3,
		Catches: []abc.CatchBlock{{HandlerPC: 6, CodeSize: 6}},
	}})
	got, _ := decompileProbeTry(t, m)
	if strings.Contains(got, "try {") {
		t.Fatalf("pure rethrow wrapper was not unwrapped:\n%s", got)
	}
	if !strings.Contains(got, "throw undefined;") {
		t.Fatalf("protected body was dropped:\n%s", got)
	}
	if !strings.Contains(got, "throw $exception;") {
		t.Fatalf("shared handler continuation was dropped:\n%s", got)
	}
}

func TestNestedPureRethrowInsideRealCatch(t *testing.T) {
	m := probeTryMethod("nested_rethrow", []byte{
		0x00,       // ldundefined (outer/inner protected start 0)
		0xfe, 0x00, // throw
		0x61, 0x00, // sta v0 (inner handler at 3)
		0x60, 0x00, // lda v0
		0xfe, 0x00, // throw
		0x65,       // returnundefined (outer protected end 9)
		0x61, 0x01, // sta v1 (outer handler at 10)
		0x60, 0x01, // lda v1
		0x64, // return
	}, []abc.TryBlock{
		{
			StartPC: 0,
			Length:  3,
			Catches: []abc.CatchBlock{{HandlerPC: 3, CodeSize: 6}},
		},
		{
			StartPC: 0,
			Length:  9,
			Catches: []abc.CatchBlock{{HandlerPC: 10, CodeSize: 5}},
		},
	})
	got, _ := decompileProbeTry(t, m)
	if strings.Contains(got, "unstructured catch") {
		t.Fatalf("nested rethrow leaked an unstructured catch:\n%s", got)
	}
	if count := strings.Count(got, "} catch ($exception: any) {"); count != 1 {
		t.Fatalf("nested catch clauses = %d, want 1:\n%s", count, got)
	}
	if !strings.Contains(got, "return $exception;") {
		t.Fatalf("outer real catch was lost:\n%s", got)
	}
	if strings.Contains(got, "throw $exception;") {
		t.Fatalf("inner pure rethrow was kept:\n%s", got)
	}
}

func TestUnstructuredCatchElidesEmittedRethrow(t *testing.T) {
	code := []byte{
		0x61, 0x00, // sta v0 (handler)
		0x60, 0x00, // lda v0
		0xfe, 0x00, // throw
	}
	insts := isa.Decode(code)
	h := tryCatch{start: 1, end: 2, typeName: "any"}
	c := &cfg{
		blocks: []*block{
			{index: 0, start: 0, end: 1, insts: isa.Decode([]byte{0x00})},
			{index: 1, start: 0, end: len(code), insts: insts},
		},
		reachable: []bool{true, true},
		tries: []tryRegion{{
			blockStart: 0,
			blockEnd:   1,
			catches:    []tryCatch{h},
		}},
		handlers:  []tryCatch{h},
		handlerAt: map[int]int{1: 0},
		tryAt:     map[int]int{0: 0},
	}
	d := &dctx{
		f:       &abc.File{},
		m:       &abc.Method{Name: "probe", Code: &abc.Code{NumVRegs: 1}},
		cfg:     c,
		env:     &env{reg: map[uint32]Expr{}, lex: [][]Expr{{}}},
		decls:   map[string]bool{},
		need:    map[string]bool{},
		emitted: map[int]bool{0: true},
		handled: map[int]bool{},
	}
	d.emitUnstructuredCatch(h)
	if got := StmtsToString(d.stmts); got != "" {
		t.Fatalf("emitted rethrow handler was not elided:\n%s", got)
	}
	if !d.handled[1] || !d.emitted[1] {
		t.Fatalf("handler block was not consumed: handled=%v emitted=%v", d.handled[1], d.emitted[1])
	}
	if d.need["$exception"] {
		t.Fatal("elided handler requested $exception")
	}
}

func TestUnstructuredCatchKeepsHandler(t *testing.T) {
	code := []byte{
		0x61, 0x00, // sta v0
		0x60, 0x00, // lda v0
		0xfe, 0x00, // throw
	}
	insts := isa.Decode(code)
	c := &cfg{
		blocks:    []*block{{index: 0, start: 0, end: len(code), insts: insts}},
		reachable: []bool{true},
	}
	d := &dctx{
		f:       &abc.File{},
		m:       &abc.Method{Name: "probe", Code: &abc.Code{NumVRegs: 1}},
		cfg:     c,
		env:     &env{reg: map[uint32]Expr{}, lex: [][]Expr{{}}},
		decls:   map[string]bool{},
		need:    map[string]bool{},
		emitted: map[int]bool{},
		handled: map[int]bool{},
	}
	d.emitUnstructuredCatch(tryCatch{start: 0, end: 1, typeName: "any"})
	want := "// unstructured catch\nthrow $exception;\n"
	if got := StmtsToString(d.stmts); got != want {
		t.Fatalf("unstructured catch output:\n%s\nwant:\n%s", got, want)
	}
	if !d.need["$exception"] {
		t.Fatal("$exception was not requested as a local")
	}
}

// TestUnstructuredCatchNormalFlowEmittedAsCode covers a handler entry block
// that is also the target of a normal branch (for example a tail-merged
// return). Emitting it as ordinary code avoids a spurious "unstructured catch"
// marker; a structured try will still re-emit it as the catch body.
func TestUnstructuredCatchNormalFlowEmittedAsCode(t *testing.T) {
	insts := isa.Decode([]byte{0x65}) // returnundefined
	c := &cfg{
		blocks: []*block{
			{index: 0, start: 0, end: 1, insts: isa.Decode([]byte{0x00})},
			{index: 1, start: 1, end: 2, insts: insts, pred: []int{0}},
		},
		reachable: []bool{true, true},
		handlerAt: map[int]int{1: 0},
	}
	d := &dctx{
		f:       &abc.File{},
		m:       &abc.Method{Name: "probe", Code: &abc.Code{NumVRegs: 1}},
		cfg:     c,
		env:     &env{reg: map[uint32]Expr{}, lex: [][]Expr{{}}},
		decls:   map[string]bool{},
		need:    map[string]bool{},
		emitted: map[int]bool{},
		handled: map[int]bool{},
	}
	h := tryCatch{start: 1, end: 2, typeName: "any"}
	d.emitUnstructuredCatch(h)
	got := StmtsToString(d.stmts)
	if strings.Contains(got, "unstructured catch") {
		t.Fatalf("shared handler emitted a catch marker:\n%s", got)
	}
	if got != "return;\n" {
		t.Fatalf("shared handler output:\n%s\nwant:\nreturn;", got)
	}
	if !d.emitted[1] {
		t.Fatal("shared handler block was not emitted")
	}
	if d.need["$exception"] {
		t.Fatal("shared handler requested $exception")
	}
	// A second encounter sees the emitted block and consumes it once.
	d.emitUnstructuredCatch(h)
	if got := StmtsToString(d.stmts); got != "return;\n" {
		t.Fatalf("shared handler was emitted twice:\n%s", got)
	}
	if !d.handled[1] {
		t.Fatal("second encounter did not mark the handler handled")
	}
}

func openAbcMethod(t *testing.T, path, name string) (*abc.File, *abc.Method) {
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
			if m.Name == name {
				return f, m
			}
		}
	}
	t.Fatalf("method %s not found in %s", name, path)
	return nil, nil
}

// walkTry walks every statement, descending into structured control flow.
func walkTry(stmts []Stmt, fn func(*Try)) {
	for _, s := range stmts {
		switch x := s.(type) {
		case *Try:
			fn(x)
			walkTry(x.Body, fn)
			for _, c := range x.Catches {
				walkTry(c.Body, fn)
			}
		case *If:
			walkTry(x.Then, fn)
			walkTry(x.Else, fn)
		case *While:
			walkTry(x.Body, fn)
		case *DoWhile:
			walkTry(x.Body, fn)
		case *For:
			walkTry(x.Body, fn)
		case *ForOf:
			walkTry(x.Body, fn)
		case *Switch:
			for _, c := range x.Cases {
				walkTry(c.Body, fn)
			}
		}
	}
}

func decompileTryMethod(t *testing.T, path, name string) string {
	t.Helper()
	f, m := openAbcMethod(t, path, name)
	res, err := Method(f, m)
	if err != nil {
		t.Fatalf("%s: %v", name, err)
	}
	walkTry(res.Stmts, func(tr *Try) {
		if len(tr.Body) == 0 {
			t.Fatalf("%s emitted an empty try:\n%s", name, StmtsToString(res.Stmts))
		}
		if len(tr.Catches) == 0 {
			t.Fatalf("%s emitted a try without catch clauses", name)
		}
	})
	return StmtsToString(res.Stmts)
}

func TestEmptyTryProtectedRangeIsElided(t *testing.T) {
	src := decompileTryMethod(t, "../../testdata/structure_default_api.abc", "func_main_0")
	if strings.Contains(src, "try {") {
		t.Fatalf("empty protected range still emitted a try:\n%s", src)
	}
	if strings.Contains(src, "catch (any) elided") {
		t.Fatalf("compiler class prologue guard kept an elided-catch comment:\n%s", src)
	}
	if !strings.Contains(src, "$module[1] = betaHelper;") ||
		!strings.Contains(src, "$module[0] = BetaModel;") {
		t.Fatalf("module initialization was lost:\n%s", src)
	}
}

func TestNestedTryKeepsInnerHandler(t *testing.T) {
	src := decompileTryMethod(t, "../../testdata/try_nested.abc", "#*#nested")
	if strings.Contains(src, "unstructured catch") {
		t.Fatalf("handler leaked into the protected body:\n%s", src)
	}
	for _, want := range []string{
		"return a3.a();", // protected
		"return a3.b();", // inner catch
		"return a3.c();", // outer catch
	} {
		if !strings.Contains(src, want) {
			t.Fatalf("missing %q in:\n%s", want, src)
		}
	}
	if got := strings.Count(src, "} catch ($exception: any) {"); got != 2 {
		t.Fatalf("catch clauses = %d, want 2:\n%s", got, src)
	}
	if strings.Count(src, "try {") != 2 {
		t.Fatalf("expected exactly two nested try blocks:\n%s", src)
	}
}

func TestCatchAllFinallyDispatcherIsNotACatch(t *testing.T) {
	src := decompileTryMethod(t, "../../testdata/try_nested.abc", "#*#risky")
	if strings.Contains(src, "unstructured catch") {
		t.Fatalf("catchall handler leaked into the protected body:\n%s", src)
	}
	for _, want := range []string{
		`throw "neg";`, // protected branch
		"return -1;",   // catch handler
		"return a3 + 1;",
	} {
		if !strings.Contains(src, want) {
			t.Fatalf("missing %q in:\n%s", want, src)
		}
	}
	for _, unwanted := range []string{"throw $exception;", "if ($exception != undefined)"} {
		if strings.Contains(src, unwanted) {
			t.Fatalf("finally dispatcher emitted as a catch (%q):\n%s", unwanted, src)
		}
	}
	if got := strings.Count(src, "} catch ($exception: any) {"); got != 1 {
		t.Fatalf("catch clauses = %d, want 1:\n%s", got, src)
	}
}

func TestFinallyProbeEmitsCleanupOnce(t *testing.T) {
	f, m := openAbcMethod(t, "../../testdata/finally_probe.abc", "#*#cleanupProbe")
	res, err := Method(f, m)
	if err != nil {
		t.Fatal(err)
	}
	src := StmtsToString(res.Stmts)
	if strings.Contains(src, "unstructured catch") {
		t.Fatalf("finally handler leaked into the protected body:\n%s", src)
	}
	if !strings.Contains(src, "} finally {") {
		t.Fatalf("finally block was not recovered:\n%s", src)
	}
	if got := strings.Count(src, `log("cleanup")`); got != 1 {
		t.Fatalf("cleanup calls = %d, want 1:\n%s", got, src)
	}
	if strings.Contains(src, "if ($exception != undefined)") {
		t.Fatalf("rethrow guard leaked into the finally body:\n%s", src)
	}
	for _, want := range []string{`log("work")`, `log("caught")`, "return result;"} {
		if !strings.Contains(src, want) {
			t.Fatalf("missing %q in:\n%s", want, src)
		}
	}
}

func TestFinallyProbeDeduplicatesInlinedCleanup(t *testing.T) {
	f, m := openAbcMethod(t, "../../testdata/finally_probe.abc", "#*#finallyReturnProbe")
	res, err := Method(f, m)
	if err != nil {
		t.Fatal(err)
	}
	src := StmtsToString(res.Stmts)
	if got := strings.Count(src, `log("cleanup")`); got != 1 {
		t.Fatalf("cleanup calls = %d, want 1 (inlined copies must be removed):\n%s", got, src)
	}
	fin := strings.Index(src, "} finally {")
	cleanup := strings.Index(src, `log("cleanup")`)
	if fin < 0 || cleanup < 0 || cleanup < fin {
		t.Fatalf("cleanup is not in the finally block:\n%s", src)
	}
	for _, want := range []string{`return log("work");`, `return log("caught");`} {
		if !strings.Contains(src, want) {
			t.Fatalf("missing %q in:\n%s", want, src)
		}
	}
}

func TestStripFinallySentinelStatements(t *testing.T) {
	cleanup := &Call{Callee: varExpr("log"), Args: []Expr{stringExpr("cleanup")}}
	stmts := []Stmt{
		&Let{Name: "$acc1", Decl: true, Value: &Bin{Op: "==", L: undefinedExpr(), R: undefinedExpr()}},
		&If{
			Cond: &Bin{Op: "==", L: undefinedExpr(), R: undefinedExpr()},
			Then: []Stmt{
				&Assign{Target: varExpr("$acc1"), Value: cleanup},
				&If{
					Cond: &Bin{Op: "!=", L: varExpr("$exception"), R: undefinedExpr()},
					Then: []Stmt{&Throw{Value: varExpr("$exception")}},
				},
				&Return{},
			},
		},
	}
	got := StmtsToString(stripFinallyList(stmts))
	want := "log(\"cleanup\");\n"
	if got != want {
		t.Fatalf("stripped finally = %q, want %q", got, want)
	}
}

func TestDropDuplicateFinallyNormalizesTempWrappers(t *testing.T) {
	cleanup := &Call{Callee: varExpr("log"), Args: []Expr{stringExpr("cleanup")}}
	finally := []Stmt{&ExprStmt{Value: cleanup}}
	body := []Stmt{
		&Let{Name: "v4", Decl: true, Value: intExpr(1)},
		&Let{Name: "$t7", Decl: true, Value: cleanup},
	}
	got := StmtsToString(dropDuplicateFinally(body, finally))
	if want := "let v4 = 1;\n"; got != want {
		t.Fatalf("duplicate finally not removed: %q, want %q", got, want)
	}
	keep := []Stmt{
		&Let{Name: "v4", Value: intExpr(1)},
		&Let{Name: "$t7", Decl: true, Value: &Call{Callee: varExpr("log"), Args: []Expr{stringExpr("other")}}},
	}
	if out := StmtsToString(dropDuplicateFinally(keep, finally)); out != StmtsToString(keep) {
		t.Fatalf("non-matching trailing call was removed: %q", out)
	}

	// The compiler also inlines the cleanup before an early return inside the
	// protected body. Staging register stores in the extracted finalizer must
	// not hide that duplicate.
	withStaging := []Stmt{
		&Let{Name: "v5", Decl: true, Value: undefinedExpr()},
		&Let{Name: "$t1", Decl: true, Value: cleanup},
		&Assign{Target: varExpr("v5"), Value: varExpr("$acc0")},
		&Assign{Target: varExpr("v7"), Value: varExpr("log")},
	}
	branch := []Stmt{
		&Let{Name: "$t3", Decl: true, Value: cleanup},
		&Return{Value: varExpr("$t2")},
	}
	outer := []Stmt{&If{Cond: varExpr("a3"), Then: branch}}
	got = StmtsToString(dropDuplicateFinally(outer, withStaging))
	want := "if (a3) {\n  return $t2;\n}\n"
	if got != want {
		t.Fatalf("inlined finally before return not removed: %q, want %q", got, want)
	}
}

func TestEmptyTryBodyKeepsExecutableCatch(t *testing.T) {
	src := decompileTryMethod(t, "../../testdata/try_nested.abc", "#*#cont")
	if !strings.Contains(src, "// protected range folded into following statement") {
		t.Fatalf("folded protected range is not marked:\n%s", src)
	}
	if !strings.Contains(src, "return -1;") {
		t.Fatalf("executable catch body was dropped:\n%s", src)
	}
	if strings.Contains(src, "unstructured catch") {
		t.Fatalf("catch was emitted outside its try:\n%s", src)
	}
	catches := strings.Index(src, "} catch ($exception: any) {")
	cont := strings.Index(src, "return (a3 + 1) * 2;")
	if catches < 0 || cont < 0 || cont < catches {
		t.Fatalf("normal continuation is missing after the catch:\n%s", src)
	}
}

// sharedContinuationHandlerMethod mirrors a compiler try table whose handler
// entry is the next statement reached by normal control flow after a jump
// outside the protected range. The handler is shared continuation code, not a
// distinct catch body.
func sharedContinuationHandlerMethod() *abc.Method {
	code := []byte{
		0x00,       // ldundefined
		0x61, 0x00, // sta v0
		0x4d, 0x02, // jmp +2 (to offset 5, outside the protected range)
		0x61, 0x00, // sta v0 (shared continuation / handler entry)
		0x65, // returnundefined
	}
	return &abc.Method{
		Name: "shared_continuation",
		Code: &abc.Code{
			NumVRegs: 1,
			CodeSize: uint32(len(code)),
			Bytes:    code,
			TryBlocks: []abc.TryBlock{{
				StartPC: 0,
				Length:  3,
				Catches: []abc.CatchBlock{{HandlerPC: 5, CodeSize: 0}},
			}},
		},
	}
}

func TestSharedContinuationHandlerStructured(t *testing.T) {
	res, err := Method(&abc.File{}, sharedContinuationHandlerMethod())
	if err != nil {
		t.Fatal(err)
	}
	got := StmtsToString(res.Stmts)
	if strings.Contains(got, "unstructured catch") {
		t.Fatalf("shared continuation was emitted as an unstructured catch:\n%s", got)
	}
	if !strings.Contains(got, "} catch ($exception: any) {\n}\n") {
		t.Fatalf("shared handler did not become an empty catch:\n%s", got)
	}
	if !strings.Contains(got, "return;") {
		t.Fatalf("normal continuation after the handler was dropped:\n%s", got)
	}
	if strings.Contains(got, "goto $L") {
		t.Fatalf("shared continuation degraded to a goto:\n%s", got)
	}
}

// sharedHandlerContinuationMethod mirrors a try table whose handler span also
// covers the completion block that normal control flow jumps to. The handler
// entry is distinct (so it is a real catch), but its recorded end overlaps the
// shared continuation. Emitting the whole span as the catch body would consume
// the continuation and drop the normal return.
func sharedHandlerContinuationMethod() *abc.Method {
	code := []byte{
		0x00,       // ldundefined (protected start 0)
		0x61, 0x00, // sta v0
		0x4d, 0x04, // jmp +4 (to offset 7, outside the protected range)
		0x61, 0x00, // sta v0 (handler entry at 5)
		0x60, 0x00, // lda v0 (shared continuation, normal target 7)
		0x64, // return
	}
	return probeTryMethod("shared_handler_continuation", code, []abc.TryBlock{{
		StartPC: 0,
		Length:  3,
		Catches: []abc.CatchBlock{{HandlerPC: 5, CodeSize: 4}},
	}})
}

func TestCatchBodyStopsAtSharedContinuation(t *testing.T) {
	m := sharedHandlerContinuationMethod()
	c := buildCFG(&abc.File{}, m.Code.Bytes, m.Code.TryBlocks)
	h := c.tries[0].catches[0]
	if got := c.handlerEnd(h); got != 5 {
		t.Fatalf("handlerEnd = %d, want 5 (span covers the continuation)", got)
	}
	if got := c.handlerBodyEnd(h); got != 3 {
		t.Fatalf("handlerBodyEnd = %d, want 3 (shared continuation excluded)", got)
	}
	if !c.sharedWithNormalFlow(3, 2, 5) {
		t.Fatal("shared continuation block was not detected")
	}
	got, _ := decompileProbeTry(t, m)
	if !strings.Contains(got, "} catch ($exception: any) {\n}") {
		t.Fatalf("catch body was not trimmed to the handler prologue:\n%s", got)
	}
	if strings.Contains(got, "return $exception;") {
		t.Fatalf("shared continuation was emitted as the catch body:\n%s", got)
	}
	catches := strings.Index(got, "} catch ($exception: any) {")
	ret := strings.Index(got, "return")
	if ret < 0 || ret < catches {
		t.Fatalf("normal continuation after the catch was dropped:\n%s", got)
	}
}

// TestHandlerBodyEndFixtureSharedReturn pins the real compiler shape observed
// in the async fixture: the inner handler span covers the block that also
// performs the function's normal completion.
func TestHandlerBodyEndFixtureSharedReturn(t *testing.T) {
	f, m := openAbcMethod(t, "../../testdata/generator_state.abc", "#*#af2")
	c := buildCFG(f, m.Code.Bytes, m.Code.TryBlocks)
	var h tryCatch
	found := false
	for _, reg := range c.tries {
		for _, cand := range reg.catches {
			if cand.start == 8 {
				h, found = cand, true
			}
		}
	}
	if !found {
		t.Fatal("inner af2 handler not found")
	}
	if got := c.handlerEnd(h); got != 10 {
		t.Fatalf("handlerEnd = %d, want 10", got)
	}
	if got := c.handlerBodyEnd(h); got != 9 {
		t.Fatalf("handlerBodyEnd = %d, want 9", got)
	}
	if !c.sharedWithNormalFlow(9, h.start, 10) {
		t.Fatal("completion block was not classified as shared")
	}
}

func TestTryGuardJoinStructuresTryArm(t *testing.T) {
	// Guard block 0 branches to join 5 or falls into try protected range
	// [1,4); the protected body has a terminal throw path and a normal jump to
	// the join, and handler 4 terminates. ipdom is unavailable because of the
	// terminal throw, so the explicit try-region proof must identify join 5.
	blocks := []*block{
		tryLoopFlowBlock(0, []int{5, 1}, tryLoopTargetInst(0x004f, 5)),
		tryLoopFlowBlock(1, []int{2, 3}),
		tryLoopFlowBlock(2, nil),
		tryLoopFlowBlock(3, []int{5}, tryLoopTargetInst(0x004d, 5)),
		tryLoopFlowBlock(4, nil, isa.Inst{Insn: isa.Table[0x0065]}),
		tryLoopFlowBlock(5, nil, isa.Inst{Insn: isa.Table[0x0065]}),
	}
	c := regionTestCFG(blocks)
	attachTryTestMetadata(c, tryRegion{
		blockStart: 1, blockEnd: 4,
		catches: []tryCatch{{start: 4, end: 5, typeName: "any"}},
	})
	d := newTestDctx()
	d.cfg = c
	d.tryEmitted = make([]bool, len(c.tries))
	d.handled = map[int]bool{}
	if join := d.tryGuardJoin(0, 5, 1, 6); join != 5 {
		t.Fatalf("tryGuardJoin = %d, want 5", join)
	}

	// An edge leaving the guarded try body to an unrelated block makes the
	// region unsafe to wrap.
	blocks[2].succ = []int{6}
	blocks = append(blocks, tryLoopFlowBlock(6, nil))
	c = regionTestCFG(blocks)
	attachTryTestMetadata(c, tryRegion{
		blockStart: 1, blockEnd: 4,
		catches: []tryCatch{{start: 4, end: 5, typeName: "any"}},
	})
	d = newTestDctx()
	d.cfg = c
	d.tryEmitted = make([]bool, len(c.tries))
	d.handled = map[int]bool{}
	if join := d.tryGuardJoin(0, 5, 1, 7); join != -1 {
		t.Fatalf("unsafe try guard accepted with join %d", join)
	}
}

func TestSimplifyCatchStmtsUnwrapsLiteralGuards(t *testing.T) {
	d := &dctx{decls: map[string]bool{"v0": true}}
	stmts := []Stmt{
		&Assign{Target: varExpr("v0"), Value: intExpr(0)},
		&If{
			Cond: &Un{Op: "!", X: boolExpr(false)},
			Then: []Stmt{
				&ExprStmt{Value: &Call{Callee: varExpr("close")}},
				&If{Cond: boolExpr(false), Then: []Stmt{&Throw{Value: varExpr("$exception")}}},
				&Throw{Value: varExpr("$exception")},
			},
		},
		&If{
			Cond: varExpr("cond"),
			Then: []Stmt{&ExprStmt{Value: &Call{Callee: varExpr("thenFn")}}},
			Else: []Stmt{&ExprStmt{Value: &Call{Callee: varExpr("elseFn")}}},
		},
	}
	got := StmtsToString(d.simplifyCatchStmts(stmts))
	want := "close();\nthrow $exception;\nif (cond) {\n  thenFn();\n} else {\n  elseFn();\n}\n"
	if got != want {
		t.Fatalf("normalized catch:\n%s\nwant:\n%s", got, want)
	}

	// A pure assignment to a placeholder register that is actually read stays.
	used := []Stmt{
		&Assign{Target: varExpr("v0"), Value: intExpr(0)},
		&ExprStmt{Value: &Call{Callee: varExpr("use"), Args: []Expr{varExpr("v0")}}},
	}
	if out := StmtsToString(d.simplifyCatchStmts(used)); out != "v0 = 0;\nuse(v0);\n" {
		t.Fatalf("used register staging was dropped: %q", out)
	}

	// A false literal condition keeps only its else branch.
	drops := []Stmt{&If{
		Cond: boolExpr(false),
		Then: []Stmt{&ExprStmt{Value: varExpr("dead")}},
		Else: []Stmt{&ExprStmt{Value: varExpr("live")}},
	}}
	if out := StmtsToString(d.simplifyCatchStmts(drops)); out != "live;\n" {
		t.Fatalf("false-literal else branch was lost: %q", out)
	}
}

func TestLegacyGuardOnlyTrySuppressesElidedComment(t *testing.T) {
	code := []byte{
		0x60, 0x01, // lda v1
		0xfe, 0x07, 0x00, // throw.ifsupernotcorrectcall 0
		0x65,       // returnundefined
		0x61, 0x00, // sta v0 (handler)
		0x60, 0x00, // lda v0
		0xfe, 0x00, // throw
	}
	m := probeTryMethod("legacy_guard_only", code, []abc.TryBlock{{
		StartPC: 0,
		Length:  5,
		Catches: []abc.CatchBlock{{HandlerPC: 6, CodeSize: 6}},
	}})
	d := decompileMethod(&abc.File{}, m)
	got := StmtsToString(d.stmts)
	if strings.Contains(got, "elided") || strings.Contains(got, "try {") {
		t.Fatalf("compiler guard-only try kept diagnostic noise:\n%s", got)
	}
	if !strings.Contains(got, "return;") {
		t.Fatalf("normal continuation lost:\n%s", got)
	}
}
