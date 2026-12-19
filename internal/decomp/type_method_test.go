package decomp

import (
	"maps"
	"strings"
	"testing"

	"github.com/elnx/abdec/internal/abc"
)

func TestInferMethodReturnJoins(t *testing.T) {
	stmtsFor := func(returns ...Expr) []Stmt {
		out := make([]Stmt, len(returns))
		for i, e := range returns {
			out[i] = &Return{Value: e}
		}
		return out
	}
	m := &abc.Method{Name: "run", Code: &abc.Code{NumVRegs: 4, NumArgs: 1}}
	cases := []struct {
		name  string
		ret   string
		stmts []Stmt
		want  string
	}{
		{name: "agreeing literals", stmts: stmtsFor(intExpr(1), intExpr(2)), want: "number"},
		{name: "conflict", stmts: stmtsFor(intExpr(1), stringExpr("s"))},
		{name: "unknown call", stmts: stmtsFor(&Call{Callee: varExpr("lookup")})},
		{name: "bare return", stmts: []Stmt{&Return{Value: intExpr(1)}, &Return{}}},
		{name: "only bare returns", stmts: stmtsFor(nil), want: "void"},
		{name: "builtin stringify", stmts: stmtsFor(&Call{
			Callee: propExpr("JSON", "stringify"),
			Args:   []Expr{varExpr("a0")},
		}), want: "string"},
		{name: "promise resolve", stmts: stmtsFor(&Call{Callee: propExpr("Promise", "resolve")}), want: "Promise"},
		{name: "object keys", stmts: stmtsFor(&Call{
			Callee: propExpr("Object", "keys"),
			Args:   []Expr{varExpr("a0")},
		}), want: "string[]"},
		{name: "proto agrees", ret: "number", stmts: stmtsFor(intExpr(1)), want: "number"},
		{name: "proto conflicts", ret: "number", stmts: stmtsFor(stringExpr("s"))},
		{name: "typeof branch narrows", stmts: []Stmt{
			&If{
				Cond: &Bin{Op: "===", L: &Un{Op: "typeof", X: varExpr("a0")}, R: stringExpr("string")},
				Then: []Stmt{&Return{Value: varExpr("a0")}},
				Else: []Stmt{&Return{Value: stringExpr("fallback")}},
			},
		}, want: "string"},
		{name: "literal compare narrows", stmts: []Stmt{
			&If{
				Cond: &Bin{Op: "===", L: varExpr("a0"), R: intExpr(1)},
				Then: []Stmt{&Return{Value: varExpr("a0")}},
				Else: []Stmt{&Return{Value: intExpr(2)}},
			},
		}, want: "number"},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			m.Proto = nil
			if tc.ret != "" {
				m.Proto = &abc.Proto{Return: tc.ret}
			}
			got := inferMethodTypes(nil, m, tc.stmts, nil).Return
			if got != tc.want {
				t.Fatalf("return type = %q, want %q", got, tc.want)
			}
		})
	}
}

func TestInferMethodParamTypesMetadataOnly(t *testing.T) {
	m := &abc.Method{
		Code:  &abc.Code{NumVRegs: 4, NumArgs: 3},
		Proto: &abc.Proto{Params: []string{"string"}},
		DebugInfo: &abc.DebugInfo{
			Params: []string{"count", "flag", "size"},
			Locals: []abc.LocalVariable{
				{Name: "count", Register: 0, Type: "number"}, // conflicts with prototype
				{Name: "flag", Register: 1, Type: "boolean"},
				{Name: "size", Register: 6, Type: "number"}, // NumVRegs + 2
				{Name: "empty", Register: 1, Type: "any"},
			},
		},
	}
	got := inferMethodParamTypes(m)
	want := []string{"", "boolean", "number"}
	if len(got) != len(want) || strings.Join(got, ",") != strings.Join(want, ",") {
		t.Fatalf("param types = %v, want %v", got, want)
	}
	namesOnly := &abc.Method{
		Code:      &abc.Code{NumVRegs: 4, NumArgs: 3},
		DebugInfo: &abc.DebugInfo{Params: []string{"count", "name", "size"}},
	}
	got = inferMethodParamTypes(namesOnly)
	want = []string{"", "", ""}
	if len(got) != len(want) || strings.Join(got, ",") != strings.Join(want, ",") {
		t.Fatalf("names must not infer param types: got %v, want %v", got, want)
	}
}

func TestRenderClassSignatureReturnAndParamTypes(t *testing.T) {
	f := &abc.File{Frozen: true}
	c := &abc.Class{ID: 0x40, Name: "Widget"}
	f.ClassByID = map[uint32]*abc.Class{c.ID: c}
	f.Classes = []*abc.Class{c}
	lookup := &abc.Method{
		ID: 0x41, ClassID: c.ID, Name: "lookup",
		Code:  &abc.Code{NumVRegs: 2, NumArgs: 2},
		Proto: &abc.Proto{Params: []string{"number"}, Return: "string"},
	}
	ctor := &abc.Method{
		ID: 0x42, ClassID: c.ID, Name: "<ctor>",
		Code:  &abc.Code{},
		Proto: &abc.Proto{Return: "Widget"},
	}
	c.Methods = []*abc.Method{lookup, ctor}
	cache := newMethodCache()
	cache.m[lookup] = &methodEntry{res: &Result{
		Stmts: []Stmt{&Return{Value: &Bin{Op: "+", L: varExpr("a0"), R: stringExpr("x")}}},
	}}
	cache.m[ctor] = &methodEntry{res: &Result{}}
	var b strings.Builder
	renderClass(&b, f, c, map[string]int{}, cache, &groupBuild{})
	out := b.String()
	for _, want := range []string{
		"  lookup(...args: any[]): string {\n",
		"    let a0: number = args[0];\n",
		"  constructor(...args: any[]) {\n",
	} {
		if !strings.Contains(out, want) {
			t.Fatalf("missing %q in output:\n%s", want, out)
		}
	}
	if strings.Contains(out, "constructor(...args: any[]): Widget") {
		t.Fatalf("constructor gained a return type:\n%s", out)
	}
}

func TestApplyMethodCastsMetadataDowncast(t *testing.T) {
	base := &abc.Class{ID: 0x100, Name: "Base"}
	sub := &abc.Class{ID: 0x200, Name: "Sub", SuperID: base.ID}
	holder := &abc.Class{ID: 0x300, Name: "Holder", Fields: []*abc.Field{
		{Name: "base", TypeText: "Base"},
		{Name: "sub", TypeText: "Sub"},
	}}
	f := &abc.File{
		Classes:   []*abc.Class{base, sub, holder},
		ClassByID: map[uint32]*abc.Class{base.ID: base, sub.ID: sub, holder.ID: holder},
	}
	m := &abc.Method{
		Name:    "run",
		ClassID: holder.ID,
		Code:    &abc.Code{NumVRegs: 8},
		Proto:   &abc.Proto{Return: "Sub"},
	}
	stmts := []Stmt{
		&Assign{Target: propExpr("this", "sub"), Value: propExpr("this", "base")},
		&Assign{Target: propExpr("this", "base"), Value: propExpr("this", "sub")},
		&Assign{Target: propExpr("this", "sub"), Value: varExpr("unknown")},
		&Return{Value: propExpr("this", "base")},
	}
	out := StmtsToString(applyMethodCasts(f, m, stmts, map[string]string{}, nil))
	want := "this.sub = this.base as Sub;\n" +
		"this.base = this.sub;\n" +
		"this.sub = unknown;\n" +
		"return this.base as Sub;\n"
	if out != want {
		t.Fatalf("casts = %q, want %q", out, want)
	}
	// The Cast node renders with the right structural precedence.
	if got := exprString(&Cast{X: &Ternary{Cond: boolExpr(true), Then: intExpr(1), Else: intExpr(2)}, Type: "T"}); got != "(true ? 1 : 2) as T" {
		t.Fatalf("ternary cast = %q", got)
	}
	if got := exprString(&Cast{X: &Bin{Op: "+", L: intExpr(1), R: varExpr("x")}, Type: "number"}); got != "1 + x as number" {
		t.Fatalf("binary cast = %q", got)
	}
}

func TestTypeInferBranchJoinAndNarrowing(t *testing.T) {
	cases := []typeInferCase{
		{name: "typeof narrows both arms", stmts: []Stmt{
			&If{
				Cond: &Bin{Op: "===", L: &Un{Op: "typeof", X: varExpr("a0")}, R: stringExpr("string")},
				Then: []Stmt{typeInferAssign("out", varExpr("a0"))},
				Else: []Stmt{typeInferAssign("out", stringExpr("fallback"))},
			},
		}, decls: []string{"out"}, want: map[string]string{"out": "string"}},
		{name: "single branch assignment stays unknown", stmts: []Stmt{
			&If{Cond: varExpr("c"), Then: []Stmt{typeInferAssign("out", intExpr(1))}},
		}, decls: []string{"out"}},
		{name: "comparison narrows", stmts: []Stmt{
			&If{
				Cond: &Bin{Op: "===", L: varExpr("a0"), R: intExpr(1)},
				Then: []Stmt{typeInferAssign("out", varExpr("a0"))},
				Else: []Stmt{typeInferAssign("out", intExpr(2))},
			},
		}, decls: []string{"out"}, want: map[string]string{"out": "number"}},
		{name: "for of element type", stmts: []Stmt{
			typeInferLet("items", &ArrayLit{Elems: []Expr{intExpr(1), intExpr(2)}}),
			&ForOf{Decl: "item", Iterable: varExpr("items"), Body: []Stmt{typeInferAssign("out", varExpr("item"))}},
		}, decls: []string{"items", "out"}, want: map[string]string{"items": "number[]", "out": "number"}},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			got := inferDeclTypes(nil, nil, tc.stmts, tc.decls)
			if !maps.Equal(got, tc.want) {
				t.Fatalf("inferDeclTypes = %v, want %v", got, tc.want)
			}
		})
	}
}

func TestInferMethodReturnVoidForms(t *testing.T) {
	m := &abc.Method{Name: "run", Code: &abc.Code{NumVRegs: 2, NumArgs: 1}}
	if got := inferMethodTypes(nil, m, []Stmt{&ExprStmt{Value: varExpr("a0")}}, nil).Return; got != "void" {
		t.Fatalf("no-return method type = %q, want void", got)
	}
	if got := inferMethodTypes(nil, m, []Stmt{&Return{Value: varExpr("undefined")}}, nil).Return; got != "void" {
		t.Fatalf("undefined-return method type = %q, want void", got)
	}
	if got := inferMethodTypes(nil, m, []Stmt{&Return{Value: varExpr("a0")}}, nil).Return; got != "" {
		t.Fatalf("unknown-return method type = %q, want empty", got)
	}
}
