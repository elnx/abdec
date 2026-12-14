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
