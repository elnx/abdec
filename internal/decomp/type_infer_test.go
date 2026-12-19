package decomp

import (
	"maps"
	"regexp"
	"testing"

	"github.com/elnx/abdec/internal/abc"
)

// safeDeclType matches the declaration type spellings inferDeclTypes may
// return. Keeping the check in the test catches junk such as quotes, spaces or
// descriptors leaking from debug or field type text.
var safeDeclType = regexp.MustCompile(`^(?:any|number|string|boolean|Record<string, any>|[A-Za-z_$][A-Za-z0-9_$]*)(?:\[\])*$`)

type typeInferCase struct {
	name   string
	file   *abc.File
	method *abc.Method
	stmts  []Stmt
	decls  []string
	want   map[string]string
}

func runTypeInferCases(t *testing.T, cases []typeInferCase) {
	t.Helper()
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			got := inferDeclTypes(tc.file, tc.method, tc.stmts, tc.decls)
			if !maps.Equal(got, tc.want) {
				t.Fatalf("inferDeclTypes = %v, want %v", got, tc.want)
			}
			for name, typ := range got {
				if !safeDeclType.MatchString(typ) {
					t.Fatalf("decl %q got unsafe type %q", name, typ)
				}
			}
		})
	}
}

func typeInferLet(name string, value Expr) Stmt {
	return &Let{Name: name, Decl: true, Value: value}
}

func typeInferAssign(name string, value Expr) Stmt {
	return &Assign{Target: varExpr(name), Value: value}
}

func TestTypeInferLiterals(t *testing.T) {
	runTypeInferCases(t, []typeInferCase{
		{name: "int", stmts: []Stmt{typeInferLet("v0", intExpr(7))}, decls: []string{"v0"}, want: map[string]string{"v0": "number"}},
		{name: "negative int", stmts: []Stmt{typeInferLet("v0", intExpr(-3))}, decls: []string{"v0"}, want: map[string]string{"v0": "number"}},
		{name: "float", stmts: []Stmt{typeInferLet("v0", floatExpr(1.5))}, decls: []string{"v0"}, want: map[string]string{"v0": "number"}},
		{name: "hex", stmts: []Stmt{typeInferLet("v0", &Const{Text: "0xff"})}, decls: []string{"v0"}, want: map[string]string{"v0": "number"}},
		{name: "double quoted", stmts: []Stmt{typeInferLet("v0", stringExpr("hi"))}, decls: []string{"v0"}, want: map[string]string{"v0": "string"}},
		{name: "single quoted", stmts: []Stmt{typeInferLet("v0", &Const{Text: "'hi'"})}, decls: []string{"v0"}, want: map[string]string{"v0": "string"}},
		{name: "template", stmts: []Stmt{typeInferLet("v0", &Const{Text: "`hi`"})}, decls: []string{"v0"}, want: map[string]string{"v0": "string"}},
		{name: "boolean", stmts: []Stmt{typeInferLet("v0", boolExpr(true))}, decls: []string{"v0"}, want: map[string]string{"v0": "boolean"}},
		{name: "null", stmts: []Stmt{typeInferLet("v0", nullExpr())}, decls: []string{"v0"}, want: map[string]string{"v0": "any"}},
		{name: "undefined", stmts: []Stmt{typeInferLet("v0", undefinedExpr())}, decls: []string{"v0"}, want: map[string]string{"v0": "any"}},
		{name: "assignment", stmts: []Stmt{typeInferAssign("v0", intExpr(1))}, decls: []string{"v0"}, want: map[string]string{"v0": "number"}},
		{name: "plain let assignment", stmts: []Stmt{&Let{Name: "v0", Value: intExpr(1)}}, decls: []string{"v0"}, want: map[string]string{"v0": "number"}},
		{name: "unknown call", stmts: []Stmt{typeInferLet("v0", &Call{Callee: varExpr("lookup")})}, decls: []string{"v0"}},
		{name: "unknown variable", stmts: []Stmt{typeInferLet("v0", varExpr("v9"))}, decls: []string{"v0"}},
		{name: "declared but never assigned", decls: []string{"v0"}},
		{name: "duplicate and empty decls", stmts: []Stmt{typeInferLet("v0", intExpr(1))}, decls: []string{"", "v0", "v0"}, want: map[string]string{"v0": "number"}},
		{name: "self assignment", stmts: []Stmt{typeInferAssign("v0", varExpr("v0"))}, decls: []string{"v0"}},
	})
}

func TestTypeInferConstructExpressions(t *testing.T) {
	runTypeInferCases(t, []typeInferCase{
		{name: "new", stmts: []Stmt{typeInferLet("v0", &New{Callee: varExpr("Foo")})}, decls: []string{"v0"}, want: map[string]string{"v0": "Foo"}},
		{name: "new qualified", stmts: []Stmt{typeInferLet("v0", &New{Callee: propExpr("ns", "Foo")})}, decls: []string{"v0"}, want: map[string]string{"v0": "Foo"}},
		{name: "new argument register", stmts: []Stmt{typeInferLet("v0", &New{Callee: varExpr("a0")})}, decls: []string{"v0"}},
		{name: "new local register", stmts: []Stmt{typeInferLet("v0", &New{Callee: varExpr("v1")})}, decls: []string{"v0"}},
		{name: "new temp", stmts: []Stmt{typeInferLet("v0", &New{Callee: varExpr("$t0")})}, decls: []string{"v0"}},
		{name: "array literal", stmts: []Stmt{typeInferLet("v0", &ArrayLit{Elems: []Expr{intExpr(1), intExpr(2)}})}, decls: []string{"v0"}, want: map[string]string{"v0": "number[]"}},
		{name: "mixed array literal", stmts: []Stmt{typeInferLet("v0", &ArrayLit{Elems: []Expr{intExpr(1), stringExpr("s")}})}, decls: []string{"v0"}, want: map[string]string{"v0": "any[]"}},
		{name: "nested array literal", stmts: []Stmt{typeInferLet("v0", &ArrayLit{Elems: []Expr{&ArrayLit{Elems: []Expr{intExpr(1)}}, &ArrayLit{Elems: []Expr{intExpr(2)}}}})}, decls: []string{"v0"}, want: map[string]string{"v0": "number[][]"}},
		{name: "spread array literal", stmts: []Stmt{typeInferLet("v0", &ArrayLit{Elems: []Expr{varExpr("v9")}, Spread: []bool{true}})}, decls: []string{"v0"}, want: map[string]string{"v0": "any[]"}},
		{name: "empty array", stmts: []Stmt{typeInferLet("v0", &ArrayLit{})}, decls: []string{"v0"}, want: map[string]string{"v0": "any[]"}},
		{name: "object literal", stmts: []Stmt{typeInferLet("v0", &ObjectLit{Fields: []ObjectField{{Key: "a", Value: intExpr(1)}}})}, decls: []string{"v0"}, want: map[string]string{"v0": "Record<string, any>"}},
		{name: "String call", stmts: []Stmt{typeInferLet("v0", &Call{Callee: varExpr("String"), Args: []Expr{varExpr("v9")}})}, decls: []string{"v0"}, want: map[string]string{"v0": "string"}},
		{name: "Number call", stmts: []Stmt{typeInferLet("v0", &Call{Callee: varExpr("Number")})}, decls: []string{"v0"}, want: map[string]string{"v0": "number"}},
		{name: "Boolean call", stmts: []Stmt{typeInferLet("v0", &Call{Callee: varExpr("Boolean")})}, decls: []string{"v0"}, want: map[string]string{"v0": "boolean"}},
		{name: "parseInt call", stmts: []Stmt{typeInferLet("v0", &Call{Callee: varExpr("parseInt")})}, decls: []string{"v0"}, want: map[string]string{"v0": "number"}},
		{name: "isNaN call", stmts: []Stmt{typeInferLet("v0", &Call{Callee: varExpr("isNaN")})}, decls: []string{"v0"}, want: map[string]string{"v0": "boolean"}},
		{name: "shadowed builtin call", stmts: []Stmt{typeInferLet("Number", &New{Callee: varExpr("Box")}), typeInferLet("v0", &Call{Callee: varExpr("Number")})}, decls: []string{"Number", "v0"}, want: map[string]string{"Number": "Box"}},
		{name: "Math method call", stmts: []Stmt{typeInferLet("v0", &Call{Callee: propExpr("Math", "max")})}, decls: []string{"v0"}, want: map[string]string{"v0": "number"}},
		{name: "user method call", stmts: []Stmt{typeInferLet("v0", &Call{Callee: propExpr("svc", "lookup")})}, decls: []string{"v0"}},
		{name: "ternary agreeing", stmts: []Stmt{typeInferLet("v0", &Ternary{Cond: boolExpr(true), Then: intExpr(1), Else: intExpr(2)})}, decls: []string{"v0"}, want: map[string]string{"v0": "number"}},
		{name: "ternary conflicting", stmts: []Stmt{typeInferLet("v0", &Ternary{Cond: boolExpr(true), Then: intExpr(1), Else: stringExpr("s")})}, decls: []string{"v0"}},
		{name: "ternary unknown branch", stmts: []Stmt{typeInferLet("v0", &Ternary{Cond: boolExpr(true), Then: intExpr(1), Else: varExpr("v9")})}, decls: []string{"v0"}},
		{name: "await", stmts: []Stmt{typeInferLet("v0", &Await{X: intExpr(1)})}, decls: []string{"v0"}},
	})
}

func TestTypeInferOperators(t *testing.T) {
	bin := func(op string, l, r Expr) Expr { return &Bin{Op: op, L: l, R: r} }
	runTypeInferCases(t, []typeInferCase{
		{name: "add numbers", stmts: []Stmt{typeInferLet("v0", bin("+", intExpr(1), intExpr(2)))}, decls: []string{"v0"}, want: map[string]string{"v0": "number"}},
		{name: "add unknown", stmts: []Stmt{typeInferLet("v0", bin("+", varExpr("v9"), intExpr(2)))}, decls: []string{"v0"}, want: map[string]string{"v0": "number"}},
		{name: "concat string literal", stmts: []Stmt{typeInferLet("v0", bin("+", stringExpr("a"), intExpr(2)))}, decls: []string{"v0"}, want: map[string]string{"v0": "string"}},
		{name: "concat known string var", stmts: []Stmt{
			typeInferLet("v1", stringExpr("a")),
			typeInferLet("v0", bin("+", varExpr("v1"), intExpr(2))),
		}, decls: []string{"v0", "v1"}, want: map[string]string{"v0": "string", "v1": "string"}},
		{name: "subtract", stmts: []Stmt{typeInferLet("v0", bin("-", intExpr(3), intExpr(1)))}, decls: []string{"v0"}, want: map[string]string{"v0": "number"}},
		{name: "multiply", stmts: []Stmt{typeInferLet("v0", bin("*", intExpr(3), intExpr(1)))}, decls: []string{"v0"}, want: map[string]string{"v0": "number"}},
		{name: "divide", stmts: []Stmt{typeInferLet("v0", bin("/", intExpr(3), intExpr(1)))}, decls: []string{"v0"}, want: map[string]string{"v0": "number"}},
		{name: "modulo", stmts: []Stmt{typeInferLet("v0", bin("%", intExpr(3), intExpr(2)))}, decls: []string{"v0"}, want: map[string]string{"v0": "number"}},
		{name: "power", stmts: []Stmt{typeInferLet("v0", bin("**", intExpr(3), intExpr(2)))}, decls: []string{"v0"}, want: map[string]string{"v0": "number"}},
		{name: "bitwise and", stmts: []Stmt{typeInferLet("v0", bin("&", intExpr(3), intExpr(2)))}, decls: []string{"v0"}, want: map[string]string{"v0": "number"}},
		{name: "bitwise or", stmts: []Stmt{typeInferLet("v0", bin("|", intExpr(3), intExpr(2)))}, decls: []string{"v0"}, want: map[string]string{"v0": "number"}},
		{name: "bitwise xor", stmts: []Stmt{typeInferLet("v0", bin("^", intExpr(3), intExpr(2)))}, decls: []string{"v0"}, want: map[string]string{"v0": "number"}},
		{name: "shift", stmts: []Stmt{typeInferLet("v0", bin(">>>", intExpr(3), intExpr(2)))}, decls: []string{"v0"}, want: map[string]string{"v0": "number"}},
		{name: "strict equality", stmts: []Stmt{typeInferLet("v0", bin("===", varExpr("v1"), intExpr(2)))}, decls: []string{"v0"}, want: map[string]string{"v0": "boolean"}},
		{name: "relational", stmts: []Stmt{typeInferLet("v0", bin("<", intExpr(1), intExpr(2)))}, decls: []string{"v0"}, want: map[string]string{"v0": "boolean"}},
		{name: "in", stmts: []Stmt{typeInferLet("v0", bin("in", stringExpr("a"), varExpr("v1")))}, decls: []string{"v0"}, want: map[string]string{"v0": "boolean"}},
		{name: "instanceof", stmts: []Stmt{typeInferLet("v0", bin("instanceof", varExpr("v1"), varExpr("Foo")))}, decls: []string{"v0"}, want: map[string]string{"v0": "boolean"}},
		{name: "logical and", stmts: []Stmt{typeInferLet("v0", bin("&&", varExpr("v1"), intExpr(1)))}, decls: []string{"v0"}, want: map[string]string{"v0": "boolean"}},
		{name: "logical or", stmts: []Stmt{typeInferLet("v0", bin("||", varExpr("v1"), intExpr(1)))}, decls: []string{"v0"}, want: map[string]string{"v0": "boolean"}},
		{name: "not", stmts: []Stmt{typeInferLet("v0", &Un{Op: "!", X: varExpr("v1")})}, decls: []string{"v0"}, want: map[string]string{"v0": "boolean"}},
		{name: "typeof", stmts: []Stmt{typeInferLet("v0", &Un{Op: "typeof", X: varExpr("v1")})}, decls: []string{"v0"}, want: map[string]string{"v0": "boolean"}},
		{name: "delete", stmts: []Stmt{typeInferLet("v0", &Un{Op: "delete", X: propExpr("v1", "x")})}, decls: []string{"v0"}, want: map[string]string{"v0": "boolean"}},
		{name: "negate", stmts: []Stmt{typeInferLet("v0", &Un{Op: "-", X: intExpr(1)})}, decls: []string{"v0"}, want: map[string]string{"v0": "number"}},
		{name: "bitwise not", stmts: []Stmt{typeInferLet("v0", &Un{Op: "~", X: intExpr(1)})}, decls: []string{"v0"}, want: map[string]string{"v0": "number"}},
	})
}

func TestTypeInferConflictsAndJoins(t *testing.T) {
	runTypeInferCases(t, []typeInferCase{
		{name: "agreeing assignments", stmts: []Stmt{
			typeInferLet("v0", intExpr(1)),
			typeInferAssign("v0", intExpr(2)),
		}, decls: []string{"v0"}, want: map[string]string{"v0": "number"}},
		{name: "conflicting assignments", stmts: []Stmt{
			typeInferLet("v0", intExpr(1)),
			typeInferAssign("v0", stringExpr("s")),
		}, decls: []string{"v0"}},
		{name: "unknown assignment", stmts: []Stmt{
			typeInferLet("v0", intExpr(1)),
			typeInferAssign("v0", &Call{Callee: varExpr("lookup")}),
		}, decls: []string{"v0"}},
		{name: "variables propagate", stmts: []Stmt{
			typeInferLet("v0", intExpr(1)),
			typeInferLet("v1", varExpr("v0")),
			typeInferLet("v2", varExpr("v1")),
		}, decls: []string{"v0", "v1", "v2"}, want: map[string]string{"v0": "number", "v1": "number", "v2": "number"}},
		{name: "unknown variable propagates", stmts: []Stmt{
			typeInferLet("v1", varExpr("v0")),
		}, decls: []string{"v0", "v1"}},
		{name: "if branches agree", stmts: []Stmt{
			&If{Cond: boolExpr(true), Then: []Stmt{typeInferAssign("v0", intExpr(1))}, Else: []Stmt{typeInferAssign("v0", intExpr(2))}},
		}, decls: []string{"v0"}, want: map[string]string{"v0": "number"}},
		{name: "if branches conflict", stmts: []Stmt{
			&If{Cond: boolExpr(true), Then: []Stmt{typeInferAssign("v0", intExpr(1))}, Else: []Stmt{typeInferAssign("v0", stringExpr("s"))}},
		}, decls: []string{"v0"}},
		{name: "while body", stmts: []Stmt{
			&While{Cond: boolExpr(true), Body: []Stmt{typeInferAssign("v0", intExpr(1))}},
		}, decls: []string{"v0"}, want: map[string]string{"v0": "number"}},
		{name: "do while body", stmts: []Stmt{
			&DoWhile{Cond: boolExpr(true), Body: []Stmt{typeInferLet("v0", intExpr(1))}},
		}, decls: []string{"v0"}, want: map[string]string{"v0": "number"}},
		{name: "for init and body", stmts: []Stmt{
			&For{
				Init: []Stmt{typeInferLet("v0", intExpr(0))},
				Post: []Stmt{typeInferAssign("v0", &Bin{Op: "+", L: varExpr("v0"), R: intExpr(1)})},
				Body: []Stmt{typeInferAssign("v1", intExpr(2))},
			},
		}, decls: []string{"v0", "v1"}, want: map[string]string{"v0": "number", "v1": "number"}},
		{name: "for of body", stmts: []Stmt{
			&ForOf{Decl: "item", Iterable: varExpr("v9"), Body: []Stmt{typeInferAssign("v0", intExpr(1))}},
		}, decls: []string{"v0"}, want: map[string]string{"v0": "number"}},
		{name: "switch cases agree", stmts: []Stmt{
			&Switch{Discriminant: varExpr("v9"), Cases: []SwitchCase{
				{Value: intExpr(0), Body: []Stmt{typeInferAssign("v0", intExpr(1))}},
				{Value: nil, Body: []Stmt{typeInferAssign("v0", intExpr(2))}},
			}},
		}, decls: []string{"v0"}, want: map[string]string{"v0": "number"}},
		{name: "switch cases conflict", stmts: []Stmt{
			&Switch{Discriminant: varExpr("v9"), Cases: []SwitchCase{
				{Value: intExpr(0), Body: []Stmt{typeInferAssign("v0", intExpr(1))}},
				{Value: nil, Body: []Stmt{typeInferAssign("v0", stringExpr("s"))}},
			}},
		}, decls: []string{"v0"}},
		{name: "try parts agree", stmts: []Stmt{
			&Try{
				Body:    []Stmt{typeInferAssign("v0", intExpr(1))},
				Catches: []Catch{{Param: "$e", Body: []Stmt{typeInferAssign("v0", intExpr(2))}}},
				Finally: []Stmt{typeInferAssign("v0", intExpr(3))},
			},
		}, decls: []string{"v0"}, want: map[string]string{"v0": "number"}},
	})
}

func TestTypeInferDebugSeeds(t *testing.T) {
	debugMethod := func(numVRegs int, locals ...abc.LocalVariable) *abc.Method {
		return &abc.Method{
			Name:      "run",
			Code:      &abc.Code{NumVRegs: uint32(numVRegs)},
			DebugInfo: &abc.DebugInfo{Locals: locals},
		}
	}
	runTypeInferCases(t, []typeInferCase{
		{
			name:   "match by name",
			method: debugMethod(4, abc.LocalVariable{Name: "count", Register: 1, Type: "number"}),
			decls:  []string{"count"},
			want:   map[string]string{"count": "number"},
		},
		{
			name:   "match by register for vN",
			method: debugMethod(4, abc.LocalVariable{Name: "count", Register: 1, Type: "number"}),
			decls:  []string{"v1"},
			want:   map[string]string{"v1": "number"},
		},
		{
			name:   "match by argument register for aN",
			method: debugMethod(2, abc.LocalVariable{Name: "text", Register: 3, Type: "string"}),
			decls:  []string{"a1"},
			want:   map[string]string{"a1": "string"},
		},
		{
			name:   "register match without code",
			method: &abc.Method{Name: "run", DebugInfo: &abc.DebugInfo{Locals: []abc.LocalVariable{{Name: "flag", Register: 0, Type: "boolean"}}}},
			decls:  []string{"a0"},
			want:   map[string]string{"a0": "boolean"},
		},
		{
			name: "ambiguous by name",
			method: debugMethod(4,
				abc.LocalVariable{Name: "count", Register: 1, Type: "number"},
				abc.LocalVariable{Name: "count", Register: 2, Type: "string"},
			),
			decls: []string{"count"},
		},
		{
			name: "ambiguous across live ranges",
			method: debugMethod(8,
				abc.LocalVariable{Name: "first", Register: 5, Type: "number", StartPC: 0, EndPC: 4},
				abc.LocalVariable{Name: "second", Register: 5, Type: "string", StartPC: 4, EndPC: 8},
			),
			decls: []string{"v5"},
		},
		{
			name: "agreeing live ranges",
			method: debugMethod(8,
				abc.LocalVariable{Name: "count", Register: 5, Type: "number", StartPC: 0, EndPC: 4},
				abc.LocalVariable{Name: "count", Register: 5, Type: "int", StartPC: 4, EndPC: 8},
			),
			decls: []string{"v5"},
			want:  map[string]string{"v5": "number"},
		},
		{
			name: "untyped local is ignored",
			method: debugMethod(4,
				abc.LocalVariable{Name: "count", Register: 1, Type: ""},
				abc.LocalVariable{Name: "count", Register: 2, Type: "boolean"},
			),
			decls: []string{"count"},
			want:  map[string]string{"count": "boolean"},
		},
		{
			name:   "any local is ignored",
			method: debugMethod(4, abc.LocalVariable{Name: "count", Register: 1, Type: "any"}),
			stmts:  []Stmt{typeInferLet("count", intExpr(1))},
			decls:  []string{"count"},
			want:   map[string]string{"count": "number"},
		},
		{
			name:   "seed agrees with assignment",
			method: debugMethod(4, abc.LocalVariable{Name: "count", Register: 1, Type: "number"}),
			stmts:  []Stmt{typeInferLet("count", intExpr(1))},
			decls:  []string{"count"},
			want:   map[string]string{"count": "number"},
		},
		{
			name:   "seed conflicts with assignment",
			method: debugMethod(4, abc.LocalVariable{Name: "count", Register: 1, Type: "number"}),
			stmts:  []Stmt{typeInferLet("count", stringExpr("s"))},
			decls:  []string{"count"},
		},
		{
			name:   "unknown assignment poisons seed",
			method: debugMethod(4, abc.LocalVariable{Name: "count", Register: 1, Type: "number"}),
			stmts:  []Stmt{typeInferAssign("count", &Call{Callee: varExpr("lookup")})},
			decls:  []string{"count"},
		},
		{
			name:   "self assignment keeps seed",
			method: debugMethod(4, abc.LocalVariable{Name: "count", Register: 1, Type: "number"}),
			stmts:  []Stmt{typeInferAssign("count", varExpr("count"))},
			decls:  []string{"count"},
			want:   map[string]string{"count": "number"},
		},
		{
			name:   "other local ignored",
			method: debugMethod(4, abc.LocalVariable{Name: "other", Register: 0, Type: "string"}),
			decls:  []string{"missing"},
		},
		{
			name:   "descriptor type",
			method: debugMethod(4, abc.LocalVariable{Name: "items", Register: 1, Type: "[I"}),
			decls:  []string{"items"},
			want:   map[string]string{"items": "number[]"},
		},
	})
}

func TestTypeInferProtoSeeds(t *testing.T) {
	protoMethod := func(params []string, ret string, names []string) *abc.Method {
		m := &abc.Method{
			Name:  "run",
			Code:  &abc.Code{NumVRegs: 2},
			Proto: &abc.Proto{Return: ret, Params: params},
		}
		if names != nil {
			m.DebugInfo = &abc.DebugInfo{Params: names}
		}
		return m
	}
	runTypeInferCases(t, []typeInferCase{
		{
			name:   "argument index",
			method: protoMethod([]string{"string", "number"}, "boolean", nil),
			decls:  []string{"a0", "a1", "a2"},
			want:   map[string]string{"a0": "string", "a1": "number"},
		},
		{
			name:   "debug parameter name",
			method: protoMethod([]string{"string"}, "void", []string{"name"}),
			decls:  []string{"a0", "name"},
			want:   map[string]string{"a0": "string", "name": "string"},
		},
		{
			name:   "any parameter ignored",
			method: protoMethod([]string{"any"}, "any", nil),
			decls:  []string{"a0"},
		},
		{
			name:   "void parameter ignored",
			method: protoMethod([]string{"void"}, "any", nil),
			decls:  []string{"a0"},
		},
		{
			name:   "class parameter",
			method: protoMethod([]string{"Foo", "number[]"}, "any", nil),
			decls:  []string{"a0", "a1"},
			want:   map[string]string{"a0": "Foo", "a1": "number[]"},
		},
		{
			name:   "return is not a decl",
			method: protoMethod(nil, "number", nil),
			decls:  []string{"v0"},
		},
		{
			name:   "debug seed conflicts with prototype",
			method: &abc.Method{Name: "run", Code: &abc.Code{NumVRegs: 2}, Proto: &abc.Proto{Params: []string{"string"}}, DebugInfo: &abc.DebugInfo{Locals: []abc.LocalVariable{{Name: "a0", Register: 2, Type: "number"}}}},
			decls:  []string{"a0"},
		},
	})
}

func TestTypeInferFieldAccess(t *testing.T) {
	base := &abc.Class{ID: 0x100, Name: "Base", Fields: []*abc.Field{
		{Name: "baseCount", TypeText: "number"},
	}}
	widget := &abc.Class{ID: 0x200, Name: "Widget", SuperID: base.ID, Fields: []*abc.Field{
		{Name: "count", TypeText: "number"},
		{Name: "label", TypeText: "string"},
		{Name: "items", TypeText: "[I"},
		{Name: "owner", TypeText: "Ldemo/Owner;"},
		{Name: "anything", TypeText: "any"},
	}}
	owner := &abc.Class{ID: 0x300, Name: "Owner", Fields: []*abc.Field{
		{Name: "id", TypeText: "string"},
	}}
	f := &abc.File{
		Classes:   []*abc.Class{base, widget, owner},
		ClassByID: map[uint32]*abc.Class{base.ID: base, widget.ID: widget, owner.ID: owner},
	}
	m := &abc.Method{Name: "run", ClassID: widget.ID, Code: &abc.Code{NumVRegs: 16}}
	stmts := []Stmt{
		typeInferLet("v0", propExpr("this", "count")),
		typeInferLet("v1", propExpr("this", "baseCount")),
		typeInferLet("v2", propExpr("this", "items")),
		typeInferLet("v3", &Prop{Obj: propExpr("this", "owner"), Name: "id"}),
		typeInferLet("v4", propExpr("Widget", "count")),
		typeInferLet("v5", propExpr("this", "missing")),
		typeInferLet("v6", propExpr("this", "anything")),
		typeInferLet("v7", propExpr("a1", "count")),
		typeInferLet("v8", propExpr("v9", "count")),
		typeInferLet("v10", &New{Callee: varExpr("Owner")}),
		typeInferLet("v11", propExpr("v10", "id")),
		typeInferLet("v12", propExpr("Math", "PI")),
	}
	decls := []string{"v0", "v1", "v2", "v3", "v4", "v5", "v6", "v7", "v8", "v9", "v10", "v11", "v12"}
	want := map[string]string{
		"v0":  "number",
		"v1":  "number",
		"v2":  "number[]",
		"v3":  "string",
		"v4":  "number",
		"v10": "Owner",
		"v11": "string",
		"v12": "number",
	}
	got := inferDeclTypes(f, m, stmts, decls)
	if !maps.Equal(got, want) {
		t.Fatalf("inferDeclTypes = %v, want %v", got, want)
	}
}

func TestTypeInferNilInputs(t *testing.T) {
	got := inferDeclTypes(nil, nil, []Stmt{typeInferLet("v0", intExpr(3))}, []string{"v0"})
	if want := map[string]string{"v0": "number"}; !maps.Equal(got, want) {
		t.Fatalf("inferDeclTypes = %v, want %v", got, want)
	}
	if got := inferDeclTypes(nil, nil, nil, nil); got != nil {
		t.Fatalf("inferDeclTypes with no decls = %v, want nil", got)
	}
	got = inferDeclTypes(nil, nil, []Stmt{typeInferLet("v0", &New{Callee: varExpr("Foo")})}, []string{"v0"})
	if want := map[string]string{"v0": "Foo"}; !maps.Equal(got, want) {
		t.Fatalf("inferDeclTypes = %v, want %v", got, want)
	}
}

func TestSanitizeDeclType(t *testing.T) {
	cases := []struct{ in, want string }{
		{"", ""},
		{"  number  ", "number"},
		{"number", "number"},
		{"int", "number"},
		{"f64", "number"},
		{"String", "string"},
		{"string", "string"},
		{"boolean", "boolean"},
		{"bool", "boolean"},
		{"any", "any"},
		{"object", "any"},
		{"undefined", "any"},
		{"null", "any"},
		{"void", ""},
		{"never", ""},
		{"Z", "boolean"},
		{"I", "number"},
		{"V", ""},
		{"[I", "number[]"},
		{"[[D", "number[][]"},
		{"[Ldemo/Foo;", "Foo[]"},
		{"Ldemo/Foo;", "Foo"},
		{"Ldemo/Foo<Ldemo/Bar;>;", "Foo"},
		{"Lstd/core/String;", "string"},
		{"std.core.Boolean", "boolean"},
		{"demo.Foo", "Foo"},
		{"Foo[]", "Foo[]"},
		{"string[]", "string[]"},
		{"Array<string>", "string[]"},
		{"Array<any>", "any[]"},
		{"Array<Array<number>>", "any[]"},
		{"Array", "any[]"},
		{"Record", "any"},
		{"\"junk\"", ""},
		{"class Foo", ""},
		{"number|string", ""},
		{"() => void", ""},
		{"this", ""},
		{"Foo Bar", ""},
		{"<T>", ""},
	}
	for _, tc := range cases {
		t.Run(tc.in, func(t *testing.T) {
			got := sanitizeDeclType(tc.in)
			if got != tc.want {
				t.Fatalf("sanitizeDeclType(%q) = %q, want %q", tc.in, got, tc.want)
			}
			if got != "" && !safeDeclType.MatchString(got) {
				t.Fatalf("sanitizeDeclType(%q) = %q, not a safe declaration type", tc.in, got)
			}
		})
	}
	if got := seedType("any"); got != "" {
		t.Fatalf("seedType(any) = %q, want empty", got)
	}
	if got := seedType("number"); got != "number" {
		t.Fatalf("seedType(number) = %q, want number", got)
	}
}
