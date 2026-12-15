package decomp

import (
	"fmt"
	"maps"
	"testing"

	"github.com/elnx/abdec/internal/abc"
)

// TestTypeInferAssignmentChains covers Var-to-Var propagation through the
// equality fixpoint, including a chain longer than the old pass bound and a
// conflicting assignment in the middle of the chain.
func TestTypeInferAssignmentChains(t *testing.T) {
	runTypeInferCases(t, []typeInferCase{
		{name: "assignment chain", stmts: []Stmt{
			typeInferLet("v0", intExpr(1)),
			typeInferAssign("v1", varExpr("v0")),
			typeInferAssign("v2", varExpr("v1")),
			typeInferAssign("v3", varExpr("v2")),
		}, decls: []string{"v0", "v1", "v2", "v3"}, want: map[string]string{
			"v0": "number", "v1": "number", "v2": "number", "v3": "number",
		}},
		{name: "declaration chain", stmts: []Stmt{
			typeInferLet("v0", stringExpr("a")),
			typeInferLet("v1", varExpr("v0")),
			typeInferLet("v2", varExpr("v1")),
		}, decls: []string{"v0", "v1", "v2"}, want: map[string]string{
			"v0": "string", "v1": "string", "v2": "string",
		}},
		{name: "conflict poisons the chain", stmts: []Stmt{
			typeInferLet("v0", intExpr(1)),
			typeInferAssign("v0", stringExpr("s")),
			typeInferLet("v1", varExpr("v0")),
		}, decls: []string{"v0", "v1"}},
		{name: "conflict at the end only drops the target", stmts: []Stmt{
			typeInferLet("v0", boolExpr(true)),
			typeInferLet("v1", varExpr("v0")),
			typeInferAssign("v2", varExpr("v1")),
			typeInferAssign("v2", intExpr(1)),
		}, decls: []string{"v0", "v1", "v2"}, want: map[string]string{
			"v0": "boolean", "v1": "boolean",
		}},
		{name: "chain through loop post", stmts: []Stmt{
			&For{
				Init: []Stmt{typeInferLet("v0", intExpr(0))},
				Post: []Stmt{typeInferAssign("v1", varExpr("v0"))},
				Body: []Stmt{typeInferAssign("v2", varExpr("v1"))},
			},
		}, decls: []string{"v0", "v1", "v2"}, want: map[string]string{
			"v0": "number", "v1": "number", "v2": "number",
		}},
		{name: "self reassignment keeps the type", stmts: []Stmt{
			typeInferLet("v0", intExpr(0)),
			typeInferAssign("v0", &Bin{Op: "+", L: varExpr("v0"), R: intExpr(1)}),
		}, decls: []string{"v0"}, want: map[string]string{"v0": "number"}},
	})
}

// TestTypeInferLongAssignmentChain makes sure the pass bound is large enough
// for the chains real methods produce; the old bound of 32 truncated here and
// fell back to seeds only.
func TestTypeInferLongAssignmentChain(t *testing.T) {
	const n = 40
	stmts := make([]Stmt, 0, n)
	decls := make([]string, 0, n)
	want := make(map[string]string, n)
	for i := range n {
		name := fmt.Sprintf("v%d", i)
		decls = append(decls, name)
		if i == 0 {
			stmts = append(stmts, typeInferLet(name, intExpr(1)))
		} else {
			stmts = append(stmts, typeInferAssign(name, varExpr(fmt.Sprintf("v%d", i-1))))
		}
		want[name] = "number"
	}
	got := inferDeclTypes(nil, nil, stmts, decls)
	if !maps.Equal(got, want) {
		t.Fatalf("inferDeclTypes(long chain) = %v, want every link typed", got)
	}
}

// TestTypeInferJoins covers the lattice join used by ternaries and the
// nullish operator: only agreeing alternatives produce a type.
func TestTypeInferJoins(t *testing.T) {
	ternary := func(a, b Expr) Expr { return &Ternary{Cond: boolExpr(true), Then: a, Else: b} }
	nullish := func(a, b Expr) Expr { return &Bin{Op: "??", L: a, R: b} }
	runTypeInferCases(t, []typeInferCase{
		{name: "ternary agreeing variables", stmts: []Stmt{
			typeInferLet("v0", intExpr(1)),
			typeInferLet("v1", ternary(varExpr("v0"), intExpr(2))),
		}, decls: []string{"v0", "v1"}, want: map[string]string{"v0": "number", "v1": "number"}},
		{name: "ternary disagreeing variables", stmts: []Stmt{
			typeInferLet("v0", stringExpr("s")),
			typeInferLet("v1", ternary(varExpr("v0"), intExpr(2))),
		}, decls: []string{"v0", "v1"}, want: map[string]string{"v0": "string"}},
		{name: "ternary unknown alternative", stmts: []Stmt{
			typeInferLet("v1", ternary(intExpr(1), varExpr("v9"))),
		}, decls: []string{"v1"}},
		{name: "ternary class alternatives", stmts: []Stmt{
			typeInferLet("v0", ternary(&New{Callee: varExpr("Foo")}, &New{Callee: varExpr("Foo")})),
		}, decls: []string{"v0"}, want: map[string]string{"v0": "Foo"}},
		{name: "nullish agreeing", stmts: []Stmt{
			typeInferLet("v0", nullish(intExpr(1), intExpr(2))),
		}, decls: []string{"v0"}, want: map[string]string{"v0": "number"}},
		{name: "nullish disagreeing", stmts: []Stmt{
			typeInferLet("v0", nullish(intExpr(1), stringExpr("s"))),
		}, decls: []string{"v0"}},
		{name: "nullish null fallback", stmts: []Stmt{
			typeInferLet("v0", nullish(&Const{Text: "null"}, intExpr(2))),
		}, decls: []string{"v0"}},
	})
}

// TestTypeInferStringConcat checks that "+" is a concatenation whenever one
// side is proven to be a string, including through a variable chain.
func TestTypeInferStringConcat(t *testing.T) {
	bin := func(op string, l, r Expr) Expr { return &Bin{Op: op, L: l, R: r} }
	runTypeInferCases(t, []typeInferCase{
		{name: "literal concat", stmts: []Stmt{
			typeInferLet("v0", bin("+", stringExpr("n="), intExpr(1))),
		}, decls: []string{"v0"}, want: map[string]string{"v0": "string"}},
		{name: "variable concat", stmts: []Stmt{
			typeInferLet("v0", stringExpr("n=")),
			typeInferLet("v1", bin("+", varExpr("v0"), intExpr(1))),
			typeInferLet("v2", bin("+", varExpr("v1"), intExpr(2))),
		}, decls: []string{"v0", "v1", "v2"}, want: map[string]string{
			"v0": "string", "v1": "string", "v2": "string",
		}},
		{name: "right string concat", stmts: []Stmt{
			typeInferLet("v0", bin("+", intExpr(1), stringExpr("s"))),
		}, decls: []string{"v0"}, want: map[string]string{"v0": "string"}},
		{name: "numeric addition", stmts: []Stmt{
			typeInferLet("v0", bin("+", intExpr(1), intExpr(2))),
			typeInferLet("v1", bin("*", varExpr("v0"), intExpr(2))),
		}, decls: []string{"v0", "v1"}, want: map[string]string{"v0": "number", "v1": "number"}},
		{name: "concat then arithmetic stays string", stmts: []Stmt{
			typeInferLet("v0", bin("+", stringExpr("a"), bin("+", intExpr(1), intExpr(2)))),
		}, decls: []string{"v0"}, want: map[string]string{"v0": "string"}},
	})
}

func TestTypeInferIndexAndLength(t *testing.T) {
	item := &abc.Class{ID: 0x10, Name: "Item", Fields: []*abc.Field{
		{Name: "name", TypeText: "string"},
	}}
	holder := &abc.Class{ID: 0x20, Name: "Holder", Fields: []*abc.Field{
		{Name: "count", TypeText: "number"},
		{Name: "items", TypeText: "[Ldemo/Item;"},
		{Name: "numbers", TypeText: "number[]"},
		{Name: "anything", TypeText: "any[]"},
	}}
	f := &abc.File{
		Classes:   []*abc.Class{item, holder},
		ClassByID: map[uint32]*abc.Class{item.ID: item, holder.ID: holder},
	}
	m := &abc.Method{Name: "run", ClassID: holder.ID, Code: &abc.Code{NumVRegs: 16}}
	stmts := []Stmt{
		typeInferLet("v0", &Index{Obj: propExpr("this", "items"), Idx: intExpr(0)}),
		typeInferLet("v1", propExpr("v0", "name")),
		typeInferLet("v2", &Index{Obj: propExpr("this", "items"), Idx: intExpr(0)}),
		typeInferLet("v2name", propExpr("v2", "name")),
		typeInferLet("v3", propExpr("this", "items")),
		typeInferLet("v3len", propExpr("v3", "length")),
		typeInferLet("v4", &Index{Obj: propExpr("this", "numbers"), Idx: intExpr(1)}),
		typeInferLet("v5", &Index{Obj: propExpr("this", "anything"), Idx: intExpr(1)}),
		typeInferLet("v6", &Index{Obj: stringExpr("abc"), Idx: intExpr(1)}),
		typeInferLet("v7", &Index{Obj: stringExpr("abc"), Idx: intExpr(1)}),
		typeInferLet("v8", &Index{Obj: &New{Callee: varExpr("Holder")}, Idx: stringExpr("count")}),
		typeInferLet("v9", &Index{Obj: varExpr("unknown"), Idx: intExpr(0)}),
		typeInferLet("slen", propExpr("v6", "length")),
		typeInferLet("v10", propExpr("this", "numbers")),
		typeInferLet("v10len", propExpr("v10", "length")),
		typeInferLet("rec", &ObjectLit{Fields: []ObjectField{{Key: "a", Value: intExpr(1)}}}),
		typeInferLet("v11", &Index{Obj: varExpr("rec"), Idx: stringExpr("a")}),
	}
	decls := []string{"v0", "v1", "v2", "v2name", "v3", "v3len", "v4", "v5", "v6", "v7",
		"v8", "v9", "slen", "v10", "v10len", "rec", "v11"}
	want := map[string]string{
		"v0":     "Item",
		"v1":     "string",
		"v2":     "Item",
		"v2name": "string",
		"v3":     "Item[]",
		"v3len":  "number",
		"v4":     "number",
		"v6":     "string",
		"v7":     "string",
		"v8":     "number",
		"slen":   "number",
		"v10":    "number[]",
		"v10len": "number",
		"rec":    "Record<string, any>",
	}
	got := inferDeclTypes(f, m, stmts, decls)
	if !maps.Equal(got, want) {
		t.Fatalf("inferDeclTypes = %v, want %v", got, want)
	}
}

func TestTypeInferBuiltinCalls(t *testing.T) {
	runTypeInferCases(t, []typeInferCase{
		{name: "parseInt", stmts: []Stmt{
			typeInferLet("v0", &Call{Callee: varExpr("parseInt")}),
		}, decls: []string{"v0"}, want: map[string]string{"v0": "number"}},
		{name: "parseFloat", stmts: []Stmt{
			typeInferLet("v0", &Call{Callee: varExpr("parseFloat")}),
		}, decls: []string{"v0"}, want: map[string]string{"v0": "number"}},
		{name: "isFinite", stmts: []Stmt{
			typeInferLet("v0", &Call{Callee: varExpr("isFinite")}),
		}, decls: []string{"v0"}, want: map[string]string{"v0": "boolean"}},
		{name: "isnull helper", stmts: []Stmt{
			typeInferLet("v0", &Call{Callee: varExpr("isnull")}),
		}, decls: []string{"v0"}, want: map[string]string{"v0": "boolean"}},
		{name: "Math method", stmts: []Stmt{
			typeInferLet("v0", &Call{Callee: propExpr("Math", "floor"), Args: []Expr{&Const{Text: "1.5"}}}),
		}, decls: []string{"v0"}, want: map[string]string{"v0": "number"}},
		{name: "Array.isArray", stmts: []Stmt{
			typeInferLet("v0", &Call{Callee: propExpr("Array", "isArray"), Args: []Expr{varExpr("v9")}}),
		}, decls: []string{"v0"}, want: map[string]string{"v0": "boolean"}},
		{name: "string methods", stmts: []Stmt{
			typeInferLet("v0", stringExpr("abc")),
			typeInferLet("v1", &Call{Callee: propExpr("v0", "slice")}),
			typeInferLet("v2", &Call{Callee: propExpr("v0", "indexOf")}),
			typeInferLet("v3", &Call{Callee: propExpr("v0", "includes")}),
			typeInferLet("v4", &Call{Callee: propExpr("v0", "split")}),
		}, decls: []string{"v0", "v1", "v2", "v3", "v4"}, want: map[string]string{
			"v0": "string", "v1": "string", "v2": "number", "v3": "boolean", "v4": "string[]",
		}},
		{name: "array methods", stmts: []Stmt{
			typeInferLet("v0", &ArrayLit{Elems: []Expr{intExpr(1), intExpr(2)}}),
			typeInferLet("v1", &Call{Callee: propExpr("v0", "push")}),
			typeInferLet("v2", &Call{Callee: propExpr("v0", "join")}),
			typeInferLet("v3", &Call{Callee: propExpr("v0", "includes")}),
			typeInferLet("v4", &Call{Callee: propExpr("v0", "slice")}),
			typeInferLet("v5", &Call{Callee: propExpr("v0", "pop")}),
		}, decls: []string{"v0", "v1", "v2", "v3", "v4", "v5"}, want: map[string]string{
			"v0": "number[]", "v1": "number", "v2": "string", "v3": "boolean",
			"v4": "number[]", "v5": "number",
		}},
		{name: "number methods", stmts: []Stmt{
			typeInferLet("v0", floatExpr(1.5)),
			typeInferLet("v1", &Call{Callee: propExpr("v0", "toFixed")}),
		}, decls: []string{"v0", "v1"}, want: map[string]string{"v0": "number", "v1": "string"}},
		{name: "object toString", stmts: []Stmt{
			typeInferLet("v0", &New{Callee: varExpr("Foo")}),
			typeInferLet("v1", &Call{Callee: propExpr("v0", "toString")}),
		}, decls: []string{"v0", "v1"}, want: map[string]string{"v0": "Foo", "v1": "string"}},
		{name: "unknown object method", stmts: []Stmt{
			typeInferLet("v0", &New{Callee: varExpr("Foo")}),
			typeInferLet("v1", &Call{Callee: propExpr("v0", "lookup")}),
		}, decls: []string{"v0", "v1"}, want: map[string]string{"v0": "Foo"}},
		{name: "shadowed builtin", stmts: []Stmt{
			typeInferLet("Number", &New{Callee: varExpr("Box")}),
			typeInferLet("v0", &Call{Callee: varExpr("Number")}),
		}, decls: []string{"Number", "v0"}, want: map[string]string{"Number": "Box"}},
	})
}

// useConstraintFixture builds a small class graph and a method used for the
// field-store and typed-return constraints.
func useConstraintFixture(ret string) (*abc.File, *abc.Method) {
	base := &abc.Class{ID: 0x100, Name: "Base", Fields: []*abc.Field{
		{Name: "baseLabel", TypeText: "string"},
	}}
	sub := &abc.Class{ID: 0x200, Name: "Sub", SuperID: base.ID}
	other := &abc.Class{ID: 0x300, Name: "Other"}
	holder := &abc.Class{ID: 0x400, Name: "Holder", Fields: []*abc.Field{
		{Name: "count", TypeText: "number"},
		{Name: "label", TypeText: "string"},
		{Name: "base", TypeText: "Base"},
		{Name: "numbers", TypeText: "number[]"},
	}}
	f := &abc.File{
		Classes: []*abc.Class{base, sub, other, holder},
		ClassByID: map[uint32]*abc.Class{
			base.ID: base, sub.ID: sub, other.ID: other, holder.ID: holder,
		},
	}
	m := &abc.Method{
		Name:    "run",
		ClassID: holder.ID,
		Code:    &abc.Code{NumVRegs: 8},
		Proto:   &abc.Proto{Return: ret},
	}
	return f, m
}

func TestTypeInferUseConstraints(t *testing.T) {
	type tc struct {
		name   string
		ret    string
		mutate func(*abc.Method)
		stmts  []Stmt
		decls  []string
		want   map[string]string
	}
	cases := []tc{
		{
			name: "typed return agrees", ret: "number",
			stmts: []Stmt{typeInferLet("v0", intExpr(1)), &Return{Value: varExpr("v0")}},
			decls: []string{"v0"}, want: map[string]string{"v0": "number"},
		},
		{
			name: "typed return conflicts", ret: "number",
			stmts: []Stmt{typeInferLet("v0", stringExpr("s")), &Return{Value: varExpr("v0")}},
			decls: []string{"v0"},
		},
		{
			name: "typed return accepts subclass", ret: "Base",
			stmts: []Stmt{typeInferLet("v0", &New{Callee: varExpr("Sub")}), &Return{Value: varExpr("v0")}},
			decls: []string{"v0"}, want: map[string]string{"v0": "Sub"},
		},
		{
			name: "typed return rejects sibling class", ret: "Base",
			stmts: []Stmt{typeInferLet("v0", &New{Callee: varExpr("Other")}), &Return{Value: varExpr("v0")}},
			decls: []string{"v0"},
		},
		{
			name: "typed return keeps external class", ret: "External",
			stmts: []Stmt{typeInferLet("v0", &New{Callee: varExpr("Foo")}), &Return{Value: varExpr("v0")}},
			decls: []string{"v0"}, want: map[string]string{"v0": "Foo"},
		},
		{
			name: "field store agrees",
			stmts: []Stmt{
				typeInferLet("v0", intExpr(1)),
				&Assign{Target: propExpr("this", "count"), Value: varExpr("v0")},
			},
			decls: []string{"v0"}, want: map[string]string{"v0": "number"},
		},
		{
			name: "field store conflicts",
			stmts: []Stmt{
				typeInferLet("v0", stringExpr("s")),
				&Assign{Target: propExpr("this", "count"), Value: varExpr("v0")},
			},
			decls: []string{"v0"},
		},
		{
			name: "field store supertype",
			stmts: []Stmt{
				typeInferLet("v0", &New{Callee: varExpr("Sub")}),
				&Assign{Target: propExpr("this", "base"), Value: varExpr("v0")},
			},
			decls: []string{"v0"}, want: map[string]string{"v0": "Sub"},
		},
		{
			name: "field store through typed argument",
			ret:  "number",
			mutate: func(m *abc.Method) {
				m.Proto.Params = []string{"Holder"}
			},
			stmts: []Stmt{
				typeInferLet("v0", stringExpr("s")),
				&Assign{Target: propExpr("a0", "count"), Value: varExpr("v0")},
			},
			decls: []string{"a0", "v0"},
			want:  map[string]string{"a0": "Holder"},
		},
		{
			name: "field store through index",
			stmts: []Stmt{
				typeInferLet("v0", stringExpr("s")),
				&Assign{Target: &Index{Obj: propExpr("this", "numbers"), Idx: intExpr(0)}, Value: varExpr("v0")},
			},
			decls: []string{"v0"},
		},
		{
			name: "string key field store",
			stmts: []Stmt{
				typeInferLet("v0", intExpr(1)),
				&Assign{Target: &Index{Obj: varExpr("this"), Idx: stringExpr("label")}, Value: varExpr("v0")},
			},
			decls: []string{"v0"},
		},
		{
			name: "expression value is not constrained",
			stmts: []Stmt{
				typeInferLet("v0", stringExpr("s")),
				&Assign{Target: propExpr("this", "count"), Value: &Bin{Op: "+", L: varExpr("v0"), R: intExpr(1)}},
			},
			decls: []string{"v0"}, want: map[string]string{"v0": "string"},
		},
		{
			name: "use conflict drops a debug seed", ret: "number",
			mutate: func(m *abc.Method) {
				m.DebugInfo = &abc.DebugInfo{Locals: []abc.LocalVariable{{Name: "v0", Register: 0, Type: "string"}}}
			},
			stmts: []Stmt{&Return{Value: varExpr("v0")}},
			decls: []string{"v0"},
		},
	}
	for _, c := range cases {
		t.Run(c.name, func(t *testing.T) {
			f, m := useConstraintFixture(c.ret)
			if c.mutate != nil {
				c.mutate(m)
			}
			got := inferDeclTypes(f, m, c.stmts, c.decls)
			if !maps.Equal(got, c.want) {
				t.Fatalf("inferDeclTypes = %v, want %v", got, c.want)
			}
		})
	}
}
