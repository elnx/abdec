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

func TestSyntheticTryCatchStructuring(t *testing.T) {
	m := syntheticTryMethod()
	res, err := Method(&abc.File{}, m)
	if err != nil {
		t.Fatal(err)
	}
	want := strings.Join([]string{
		"try {",
		"  throw undefined;",
		"} catch ($exception: any) {",
		"  throw $exception;",
		"}",
		"",
	}, "\n")
	got := StmtsToString(res.Stmts)
	if got != want {
		t.Fatalf("synthetic try output:\n%s\nwant:\n%s", got, want)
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
	marker := strings.Index(src, "// catch (any) elided")
	cont := strings.Index(src, "$module[0] = BetaModel;")
	if marker < 0 {
		t.Fatalf("elided catch is not marked:\n%s", src)
	}
	if cont < 0 || cont < marker {
		t.Fatalf("normal continuation is missing after the elided handler:\n%s", src)
	}
	if !strings.Contains(src, "$module[1] = betaHelper;") {
		t.Fatalf("protected code before the try is missing:\n%s", src)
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

func TestCatchAllFinallyKeepsHandlerAndContinuation(t *testing.T) {
	src := decompileTryMethod(t, "../../testdata/try_nested.abc", "#*#risky")
	if strings.Contains(src, "unstructured catch") {
		t.Fatalf("catchall handler leaked into the protected body:\n%s", src)
	}
	for _, want := range []string{
		`throw "neg";`,      // protected branch
		"return -1;",        // catch handler
		"throw $exception;", // catch-all finally rethrow
		"return;",           // finally continuation
	} {
		if !strings.Contains(src, want) {
			t.Fatalf("missing %q in:\n%s", want, src)
		}
	}
	if got := strings.Count(src, "} catch ($exception: any) {"); got != 2 {
		t.Fatalf("catch clauses = %d, want 2:\n%s", got, src)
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
	cont := strings.Index(src, "return 2 * (1 + a3);")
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
