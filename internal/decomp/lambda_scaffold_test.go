package decomp

import (
	"strings"
	"testing"

	"github.com/elnx/abdec/internal/abc"
)

func TestPrefixedGroupLambdaInlines(t *testing.T) {
	fx := newLambdaFixture(t, "#~@0>#run", "#&@0~@1=@1*#", 4, 4,
		[]Stmt{
			&ExprStmt{Value: &New{Callee: varExpr("Promise"), Args: []Expr{varExpr("$lambda")}}},
			&Return{},
		},
		[]Stmt{
			&ExprStmt{Value: &Call{Callee: varExpr("a3"), Args: []Expr{intExpr(1)}}},
			&Return{},
		},
		argDebug("resolve"),
	)
	prepareGroupRendering(fx.f, []*abc.Class{fx.c}, fx.cache)
	if !fx.cache.inlined[fx.c.Methods[1]] {
		t.Fatalf("prefixed group lambda was not inlined:\n%s", renderLambdaFixture(fx))
	}
	out := renderLambdaFixture(fx)
	for _, want := range []string{"new Promise((resolve) => {", "resolve(1);"} {
		if !strings.Contains(out, want) {
			t.Fatalf("missing %q:\n%s", want, out)
		}
	}
	if strings.Contains(out, "$lambda") {
		t.Fatalf("inlined group lambda leaked:\n%s", out)
	}
}

func TestPromiseExecutorMultiUseInlines(t *testing.T) {
	fx := newLambdaFixture(t, "#~@0>#run", "$lambda", 4, 4,
		[]Stmt{
			&Let{Name: "p0", Decl: true, Value: &New{Callee: varExpr("Promise"), Args: []Expr{varExpr("$lambda")}}},
			&Let{Name: "p1", Decl: true, Value: &New{Callee: varExpr("Promise"), Args: []Expr{varExpr("$lambda")}}},
			&Return{},
		},
		[]Stmt{
			&ExprStmt{Value: &Call{Callee: varExpr("a3"), Args: []Expr{intExpr(1)}}},
			&Return{},
		},
		argDebug("resolve"),
	)
	prepareGroupRendering(fx.f, []*abc.Class{fx.c}, fx.cache)
	if !fx.cache.inlined[fx.c.Methods[1]] {
		t.Fatalf("multi-use Promise executor was not inlined:\n%s", renderLambdaFixture(fx))
	}
	out := renderLambdaFixture(fx)
	if got := strings.Count(out, "new Promise((resolve) => {"); got != 2 {
		t.Fatalf("Promise executors inlined = %d, want 2:\n%s", got, out)
	}
	if strings.Contains(out, "$lambda(") || strings.Contains(out, "new Promise($lambda") {
		t.Fatalf("standalone Promise executor leaked:\n%s", out)
	}
}

func TestPromiseExecutorSharedFreeNameInlines(t *testing.T) {
	fx := newLambdaFixture(t, "#~@0>#run", "$lambda", 4, 4,
		[]Stmt{
			&ExprStmt{Value: &New{Callee: varExpr("Promise"), Args: []Expr{varExpr("$lambda")}}},
			&Return{},
		},
		[]Stmt{
			&ExprStmt{Value: &Call{Callee: varExpr("a3"), Args: []Expr{varExpr("STANDARD")}}},
			&Return{},
		},
		argDebug("resolve"),
	)
	prepareGroupRendering(fx.f, []*abc.Class{fx.c}, fx.cache)
	if !fx.cache.inlined[fx.c.Methods[1]] {
		t.Fatalf("Promise executor with shared free name was not inlined:\n%s", renderLambdaFixture(fx))
	}
	out := renderLambdaFixture(fx)
	if !strings.Contains(out, "new Promise((resolve) => {") || !strings.Contains(out, "resolve(STANDARD);") {
		t.Fatalf("missing inlined Promise body:\n%s", out)
	}
	if strings.Contains(out, "$lambda") {
		t.Fatalf("standalone Promise executor leaked:\n%s", out)
	}
}
