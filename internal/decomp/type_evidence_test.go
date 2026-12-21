package decomp

import (
	"maps"
	"testing"

	"github.com/elnx/abdec/internal/abc"
)

// TestTypeInferHierarchyInterfaceAndCallEvidence covers evidence recovered
// from class fields (including encoded values), method prototypes on the
// class hierarchy and implemented interfaces, typed receivers, and call-site
// argument constraints.
func TestTypeInferHierarchyInterfaceAndCallEvidence(t *testing.T) {
	iface := &abc.Class{ID: 0x10, Name: "INamed", Methods: []*abc.Method{
		{ID: 0x11, ClassID: 0x10, Name: "getName", Code: &abc.Code{}, Proto: &abc.Proto{Return: "string"}},
	}}
	base := &abc.Class{ID: 0x20, Name: "Base", Fields: []*abc.Field{
		{Name: "count", TypeText: "number"},
	}, Methods: []*abc.Method{
		{ID: 0x21, ClassID: 0x20, Name: "compute", Code: &abc.Code{}, Proto: &abc.Proto{Return: "number"}},
	}}
	childCtor := &abc.Method{
		ID: 0x32, ClassID: 0x30, Name: "#~@0=#Child",
		Code:  &abc.Code{NumArgs: 1},
		Proto: &abc.Proto{Params: []string{"string"}},
	}
	selectMethod := &abc.Method{
		ID: 0x33, ClassID: 0x30, Name: "select",
		Code:  &abc.Code{NumArgs: 1},
		Proto: &abc.Proto{Params: []string{"number"}, Return: "void"},
	}
	child := &abc.Class{
		ID: 0x30, Name: "Child", SuperID: base.ID, Interfaces: []uint32{iface.ID},
		Fields: []*abc.Field{
			{Name: "label", TypeText: "string"},
			{Name: "active", TypeText: "any", Value: &abc.FieldValue{Kind: "bool", Bool: true}},
			{Name: "anyField", TypeText: "any"},
		},
		Methods: []*abc.Method{childCtor, selectMethod},
	}
	f := &abc.File{
		Frozen: true,
		Classes: []*abc.Class{
			iface, base, child,
		},
		ClassByID: map[uint32]*abc.Class{
			iface.ID: iface, base.ID: base, child.ID: child,
		},
	}
	probe := &abc.Method{ID: 0x34, ClassID: child.ID, Name: "probe", Code: &abc.Code{NumVRegs: 16}}
	stmts := []Stmt{
		typeInferLet("v0", propExpr("this", "label")),
		typeInferLet("v1", propExpr("this", "count")),
		typeInferLet("v2", propExpr("this", "active")),
		typeInferLet("v3", &Call{Callee: propExpr("this", "getName")}),
		typeInferLet("v4", &Call{Callee: propExpr("this", "compute")}),
		typeInferLet("v5", &New{Callee: varExpr("Child")}),
		typeInferLet("v6", propExpr("v5", "label")),
		typeInferLet("v7", &Call{Callee: propExpr("v5", "getName")}),
		typeInferLet("v8", propExpr("this", "anyField")),
	}
	decls := []string{"v0", "v1", "v2", "v3", "v4", "v5", "v6", "v7", "v8"}
	want := map[string]string{
		"v0": "string",
		"v1": "number",
		"v2": "boolean",
		"v3": "string",
		"v4": "number",
		"v5": "Child",
		"v6": "string",
		"v7": "string",
	}
	if got := inferDeclTypes(f, probe, stmts, decls); !maps.Equal(got, want) {
		t.Fatalf("inferDeclTypes = %v, want %v", got, want)
	}
}

// TestTypeInferCallArgumentAndInterfaceAssignability checks that call-site
// parameter types remove contradicting declaration evidence, that receiver
// types resolved by the fixpoint enable the constraint, and that a class
// implementing an interface is assignable to it.
func TestTypeInferCallArgumentAndInterfaceAssignability(t *testing.T) {
	iface := &abc.Class{ID: 0x40, Name: "IFoo"}
	childCtor := &abc.Method{
		ID: 0x52, ClassID: 0x50, Name: "#~@0=#Child",
		Code:  &abc.Code{NumArgs: 4},
		Proto: &abc.Proto{Params: []string{"string"}},
	}
	consume := &abc.Method{
		ID: 0x53, ClassID: 0x50, Name: "consume",
		Code:  &abc.Code{NumArgs: 4},
		Proto: &abc.Proto{Params: []string{"number"}, Return: "void"},
	}
	child := &abc.Class{
		ID: 0x50, Name: "Child", Interfaces: []uint32{iface.ID},
		Methods: []*abc.Method{childCtor, consume},
	}
	f := &abc.File{
		Frozen: true,
		Classes: []*abc.Class{
			iface, child,
		},
		ClassByID: map[uint32]*abc.Class{iface.ID: iface, child.ID: child},
	}
	probe := &abc.Method{
		ID: 0x54, ClassID: child.ID, Name: "probe",
		Code:  &abc.Code{NumVRegs: 16},
		Proto: &abc.Proto{Return: "IFoo"},
	}
	stmts := []Stmt{
		typeInferLet("bad", stringExpr("x")),
		typeInferLet("good", intExpr(1)),
		&ExprStmt{Value: &Call{Callee: propExpr("this", "consume"), Args: []Expr{varExpr("bad")}}},
		&ExprStmt{Value: &Call{Callee: propExpr("this", "consume"), Args: []Expr{varExpr("good")}}},
		typeInferLet("svc", &New{Callee: varExpr("Child")}),
		typeInferLet("bad2", stringExpr("y")),
		&ExprStmt{Value: &Call{Callee: propExpr("svc", "consume"), Args: []Expr{varExpr("bad2")}}},
		typeInferLet("ctorBad", intExpr(3)),
		&ExprStmt{Value: &New{Callee: varExpr("Child"), Args: []Expr{varExpr("ctorBad")}}},
		typeInferLet("impl", &New{Callee: varExpr("Child")}),
		&Return{Value: varExpr("impl")},
	}
	decls := []string{"bad", "good", "svc", "bad2", "ctorBad", "impl"}
	want := map[string]string{
		"good": "number",
		"svc":  "Child",
		"impl": "Child",
	}
	if got := inferDeclTypes(f, probe, stmts, decls); !maps.Equal(got, want) {
		t.Fatalf("inferDeclTypes = %v, want %v", got, want)
	}
}

// TestInferReturnWithRecoveredFieldTypes verifies that a field type recovered
// from constructor/property assignments by the class field plan reaches return
// inference even when the ABC field metadata only says any.
func TestInferReturnWithRecoveredFieldTypes(t *testing.T) {
	cls := &abc.Class{
		ID: 0x60, Name: "Holder",
		Fields: []*abc.Field{{Name: "value", TypeText: "any"}},
	}
	m := &abc.Method{ID: 0x61, ClassID: cls.ID, Name: "get", Code: &abc.Code{NumVRegs: 2}}
	cls.Methods = []*abc.Method{m}
	f := &abc.File{Frozen: true, Classes: []*abc.Class{cls}, ClassByID: map[uint32]*abc.Class{cls.ID: cls}}
	plan := newClassFieldPlan()
	plan.add("value", "number", 0)
	cache := newMethodCache()
	cache.setClassFieldPlan(cls, plan)
	cache.m[m] = &methodEntry{res: &Result{Stmts: []Stmt{&Return{Value: propExpr("this", "value")}}}}
	mt := methodTypes{Decls: map[string]bool{}, Types: map[string]string{}}
	if got := inferReturnWithFieldTypes(f, m, cache, mt); got != "number" {
		t.Fatalf("inferReturnWithFieldTypes = %q, want number", got)
	}
}
