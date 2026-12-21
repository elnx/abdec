package decomp

import (
	"strings"
	"testing"

	"github.com/elnx/abdec/internal/abc"
)

func TestRenderModuleVarDeclsDestructuresSharedObjectLiteral(t *testing.T) {
	obj := &ObjectLit{Fields: []ObjectField{
		{Key: "a", Value: intExpr(1)},
		{Key: "b", Value: stringExpr("x")},
	}}
	decls := []*modVarDecl{
		{name: "first", typ: "any", value: &Prop{Obj: obj, Name: "a"}},
		{name: "second", typ: "any", value: &Prop{Obj: obj, Name: "b"}},
	}
	got := renderModuleVarDecls(decls)
	const want = "const { a: first, b: second } = { a: 1, b: \"x\" };\n\n"
	if got != want {
		t.Fatalf("destructured output:\n%q\nwant:\n%q", got, want)
	}
	if strings.Count(got, "{ a: 1, b: \"x\" }") != 1 {
		t.Fatalf("object literal was repeated:\n%s", got)
	}
}

func TestRenderModuleVarDeclsDestructuresMatchingKeys(t *testing.T) {
	obj := &ObjectLit{Fields: []ObjectField{
		{Key: "a", Value: boolExpr(true)},
		{Key: "b", Value: intExpr(2)},
	}}
	decls := []*modVarDecl{
		{name: "a", typ: "any", value: &Prop{Obj: obj, Name: "a"}},
		{name: "b", typ: "any", value: &Prop{Obj: obj, Name: "b"}},
	}
	got := renderModuleVarDecls(decls)
	const want = "const { a, b } = { a: true, b: 2 };\n\n"
	if got != want {
		t.Fatalf("destructured output:\n%q\nwant:\n%q", got, want)
	}
}

func TestRenderModuleVarDeclsFailsClosedOnUnsafeGroups(t *testing.T) {
	sideEffectObj := &ObjectLit{Fields: []ObjectField{
		{Key: "a", Value: &Call{Callee: varExpr("make")}},
		{Key: "b", Value: intExpr(2)},
	}}
	decls := []*modVarDecl{
		{name: "a", typ: "any", value: &Prop{Obj: sideEffectObj, Name: "a"}},
		{name: "b", typ: "any", value: &Prop{Obj: sideEffectObj, Name: "b"}},
	}
	got := renderModuleVarDecls(decls)
	if strings.Contains(got, "const {") {
		t.Fatalf("side-effecting literal was destructured:\n%s", got)
	}
	if strings.Count(got, "make()") != 2 {
		t.Fatalf("fallback should preserve both ordered declarations:\n%s", got)
	}

	plain := &ObjectLit{Fields: []ObjectField{
		{Key: "a", Value: intExpr(1)},
		{Key: "b", Value: intExpr(2)},
	}}
	mixed := []*modVarDecl{
		{name: "a", typ: "any", value: &Prop{Obj: plain, Name: "a"}},
		{name: "b", typ: "any", mutable: true, value: &Prop{Obj: plain, Name: "b"}},
	}
	if got := renderModuleVarDecls(mixed); strings.Contains(got, "const {") || strings.Contains(got, "let {") {
		t.Fatalf("mixed const/let group was destructured:\n%s", got)
	}
}

func TestRenderModuleVarsObjectDestructuringFromBytecode(t *testing.T) {
	b, _, _ := newModVarFixture(t,
		lexSlotFixtureMethod{name: "func_main_0", numVRegs: 4},
	)
	scope := b.literalID(scopeNamesLit(map[int]string{0: "a", 1: "b"}))
	objLit := b.literalID([]modLit{
		litStr("a"), litInt(1),
		litStr("b"), litInt(2),
	})
	keyA := b.stringID("a")
	keyB := b.stringID("b")
	code := modConcat(
		modNewLexWithName(2, scope),
		modCreateObjBuffer(objLit),
		modSta(1),
		modLda(1),
		lexLdObjByName(int(keyA)),
		modStLex(0, 0),
		modLda(1),
		lexLdObjByName(int(keyB)),
		modStLex(0, 1),
		modRet(),
	)
	b.c.Methods[0].Code.Bytes = code
	b.c.Methods[0].Code.CodeSize = uint32(len(code))
	out := renderModuleVars(b.f, []*abc.Class{b.c}, nil)
	const want = "const { a, b } = { a: 1, b: 2 };\n\n"
	if out != want {
		t.Fatalf("bytecode destructuring output:\n%q\nwant:\n%q", out, want)
	}
}
