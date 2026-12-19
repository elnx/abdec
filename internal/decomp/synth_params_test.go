package decomp

import (
	"strings"
	"testing"

	"github.com/elnx/abdec/internal/abc"
)

func renderSyntheticMethod(t *testing.T, m *abc.Method, res *Result) (bodyRewrite, string) {
	t.Helper()
	cache := newMethodCache()
	cache.m[m] = &methodEntry{res: res}
	w := planBodyRewrite(m, res)
	var b strings.Builder
	renderMethodBody(&b, nil, m, cache)
	return w, b.String()
}

func TestSyntheticParamsRenderWithoutDebugNames(t *testing.T) {
	m := &abc.Method{Name: "run", Code: &abc.Code{NumArgs: 5}}
	res := &Result{Stmts: []Stmt{
		&Return{Value: &Bin{Op: "+", L: varExpr("a3"), R: varExpr("a4")}},
	}}
	w, body := renderSyntheticMethod(t, m, res)
	if !w.realParams || w.paramList() != "arg0: any, arg1: any" {
		t.Fatalf("signature = %q (real=%v), want arg0: any, arg1: any", w.paramList(), w.realParams)
	}
	if strings.Contains(body, "args[") || strings.Contains(body, "let a3") || strings.Contains(body, "let a4") {
		t.Fatalf("synthetic parameters kept args prologue:\n%s", body)
	}
	if !strings.Contains(body, "return arg0 + arg1;") {
		t.Fatalf("body did not use synthesized names:\n%s", body)
	}
}

func TestSyntheticParamsWithInferredReceiver(t *testing.T) {
	m := &abc.Method{Name: "#~@0>#run", Code: &abc.Code{NumArgs: 4}}
	res := &Result{Stmts: []Stmt{
		&Assign{Target: propExpr("a2", "value"), Value: varExpr("a3")},
		&Return{Value: propExpr("a2", "value")},
	}}
	w, body := renderSyntheticMethod(t, m, res)
	if !w.realParams || w.paramList() != "arg0: any" {
		t.Fatalf("signature = %q (real=%v), want arg0: any", w.paramList(), w.realParams)
	}
	if w.skipArg != 2 || w.renames["a2"] != "this" || w.renames["a3"] != "arg0" {
		t.Fatalf("receiver rewrite = skip %d renames %v", w.skipArg, w.renames)
	}
	if !strings.Contains(body, "this.value = arg0;") || !strings.Contains(body, "return this.value;") {
		t.Fatalf("receiver or parameter not rendered as this/arg0:\n%s", body)
	}
	if strings.Contains(body, "args[") || strings.Contains(body, "a2") || strings.Contains(body, "a3") {
		t.Fatalf("receiver/parameter left raw bindings:\n%s", body)
	}
}

func TestSyntheticParamsRequireAbsentNamesAndSafety(t *testing.T) {
	t.Run("raw a3 is rewritten with the parameter", func(t *testing.T) {
		m := &abc.Method{Name: "run", Code: &abc.Code{NumArgs: 4}}
		res := &Result{Stmts: []Stmt{
			&ExprStmt{Value: &Raw{Text: "helper(a3)"}},
			&Return{Value: varExpr("a3")},
		}}
		w, body := renderSyntheticMethod(t, m, res)
		if !w.realParams || w.paramList() != "arg0: any" {
			t.Fatalf("raw a3 was not renamed: %q (real=%v)", w.paramList(), w.realParams)
		}
		if strings.Contains(body, "args[") || !strings.Contains(body, "helper(arg0);") || !strings.Contains(body, "return arg0;") {
			t.Fatalf("raw a3 was not rewritten:\n%s", body)
		}
	})

	t.Run("opaque template raw a3 keeps fallback", func(t *testing.T) {
		m := &abc.Method{Name: "run", Code: &abc.Code{NumArgs: 4}}
		res := &Result{Stmts: []Stmt{
			&ExprStmt{Value: &Raw{Text: "helper(`${a3}`)"}},
			&Return{Value: varExpr("a3")},
		}}
		w, body := renderSyntheticMethod(t, m, res)
		if w.realParams || !strings.Contains(w.paramList(), "...args") {
			t.Fatalf("opaque template raw a3 was renamed: %q (real=%v)", w.paramList(), w.realParams)
		}
		if !strings.Contains(body, "let a3 = args[3];") {
			t.Fatalf("raw a3 alias was dropped:\n%s", body)
		}
	})

	t.Run("args reference keeps fallback", func(t *testing.T) {
		m := &abc.Method{Name: "run", Code: &abc.Code{NumArgs: 5}}
		res := &Result{Stmts: []Stmt{
			&Return{Value: &Call{Callee: varExpr("args"), Args: []Expr{varExpr("a3")}}},
		}}
		w, body := renderSyntheticMethod(t, m, res)
		if w.realParams || !strings.Contains(w.paramList(), "...args") {
			t.Fatalf("args reference was renamed: %q (real=%v)", w.paramList(), w.realParams)
		}
		if !strings.Contains(body, "args[3]") {
			t.Fatalf("args alias missing:\n%s", body)
		}
	})

	t.Run("arguments reference keeps fallback", func(t *testing.T) {
		m := &abc.Method{Name: "run", Code: &abc.Code{NumArgs: 5}}
		res := &Result{Stmts: []Stmt{
			&Return{Value: &Index{Obj: varExpr("arguments"), Idx: intExpr(3)}},
		}}
		w, _ := renderSyntheticMethod(t, m, res)
		if w.realParams || !strings.Contains(w.paramList(), "...args") {
			t.Fatalf("arguments reference was renamed: %q (real=%v)", w.paramList(), w.realParams)
		}
	})

	t.Run("hidden non-receiver reference keeps fallback", func(t *testing.T) {
		m := &abc.Method{Name: "run", Code: &abc.Code{NumArgs: 5}}
		res := &Result{Stmts: []Stmt{
			&ExprStmt{Value: &Call{Callee: varExpr("a1"), Args: []Expr{varExpr("a3")}}},
		}}
		w, _ := renderSyntheticMethod(t, m, res)
		if w.realParams || !strings.Contains(w.paramList(), "...args") {
			t.Fatalf("hidden a1 reference was renamed: %q (real=%v)", w.paramList(), w.realParams)
		}
	})

	t.Run("ambiguous debug names keep fallback", func(t *testing.T) {
		m := debugMethod(8, 5, nil,
			local("first", "any", 3, 0, 10),
			local("second", "any", 3, 10, 20),
			local("value", "any", 4, 0, 20),
		)
		m.Name = "run"
		res := &Result{Stmts: []Stmt{
			&Return{Value: &Bin{Op: "+", L: varExpr("a3"), R: varExpr("a4")}},
		}}
		w, _ := renderSyntheticMethod(t, m, res)
		if w.realParams || !strings.Contains(w.paramList(), "...args") {
			t.Fatalf("ambiguous debug names were replaced: %q (real=%v)", w.paramList(), w.realParams)
		}
	})

	t.Run("no parameters keeps receiver behavior", func(t *testing.T) {
		m := &abc.Method{Name: "run", Code: &abc.Code{NumArgs: 3}}
		res := &Result{Stmts: []Stmt{
			&Assign{Target: propExpr("a2", "running"), Value: boolExpr(true)},
		}}
		w, body := renderSyntheticMethod(t, m, res)
		if len(w.params) != 0 || w.skipArg != 2 {
			t.Fatalf("no-parameter method rewrite = %+v", w)
		}
		if !strings.Contains(body, "this.running = true;") {
			t.Fatalf("receiver rewrite missing:\n%s", body)
		}
	})
}

func TestSyntheticParamsAvoidBodyCollisions(t *testing.T) {
	m := &abc.Method{Name: "run", Code: &abc.Code{NumArgs: 5}}
	res := &Result{Stmts: []Stmt{
		&Let{Name: "arg0", Decl: true, Value: intExpr(1)},
		&Let{Name: "arg1", Decl: true, Value: intExpr(2)},
		&Return{Value: &Bin{Op: "+", L: varExpr("a3"), R: varExpr("a4")}},
	}}
	w, body := renderSyntheticMethod(t, m, res)
	if !w.realParams {
		t.Fatalf("synthetic parameters were rejected on local name collision: %+v", w)
	}
	if w.paramList() != "arg0_1: any, arg1_1: any" {
		t.Fatalf("signature = %q, want collision-free arg0_1/arg1_1", w.paramList())
	}
	if !strings.Contains(body, "let arg0 = 1;") || !strings.Contains(body, "let arg1 = 2;") {
		t.Fatalf("body declarations changed:\n%s", body)
	}
	if !strings.Contains(body, "return arg0_1 + arg1_1;") {
		t.Fatalf("body parameters did not use collision-free names:\n%s", body)
	}
}

func TestSyntheticParamsWhenDebugInfoHasNoArgNames(t *testing.T) {
	m := &abc.Method{
		Name: "run",
		Code: &abc.Code{NumArgs: 4},
		DebugInfo: &abc.DebugInfo{
			SourceFile: "demo.ets",
			LineStart:  5,
			Locals: []abc.LocalVariable{
				{Name: "4funcObj", Register: 0},
				{Name: "0newTarget", Register: 1},
				{Name: "0this", Register: 2},
			},
		},
	}
	res := &Result{Stmts: []Stmt{
		&Return{Value: varExpr("a3")},
	}}
	w, body := renderSyntheticMethod(t, m, res)
	if !w.realParams || w.paramList() != "arg0: any" {
		t.Fatalf("signature = %q (real=%v), want arg0: any", w.paramList(), w.realParams)
	}
	if strings.Contains(body, "let a3") || !strings.Contains(body, "return arg0;") {
		t.Fatalf("body did not use synthesized parameter:\n%s", body)
	}
}

func TestSyntheticParamsAllowCapturedRawUserArg(t *testing.T) {
	m := &abc.Method{ID: 7, Name: "#~@0>#run", Code: &abc.Code{NumArgs: 5}}
	key := lexOwnSlotKey{method: m.ID, off: 0, slot: 0}
	graph := &closureGraph{
		ownSlots:   map[lexOwnSlotKey]lexSlotNameInfo{key: {name: "a4", flags: lexNameGeneric, seen: true}},
		slotArgs:   map[lexOwnSlotKey]int{key: 4},
		slotArgBad: map[lexOwnSlotKey]bool{},
		argNames:   map[uint32]map[int]string{},
	}
	res := &Result{Stmts: []Stmt{&Return{Value: varExpr("a4")}}}
	w := planBodyRewriteWithGraph(m, res, graph)
	if !w.realParams || w.paramList() != "arg0: any, arg1: any" {
		t.Fatalf("signature = %q (real=%v), want arg0/arg1", w.paramList(), w.realParams)
	}
	if w.renames["a4"] != "arg1" {
		t.Fatalf("captured arg rename = %v, want a4 -> arg1", w.renames)
	}
}

func TestSyntheticParamsRejectCapturedHiddenArg(t *testing.T) {
	m := &abc.Method{ID: 8, Name: "#~@0>#run", Code: &abc.Code{NumArgs: 5}}
	key := lexOwnSlotKey{method: m.ID, off: 0, slot: 0}
	graph := &closureGraph{
		ownSlots:   map[lexOwnSlotKey]lexSlotNameInfo{key: {name: "args", seen: true}},
		slotArgs:   map[lexOwnSlotKey]int{key: 0},
		slotArgBad: map[lexOwnSlotKey]bool{},
		argNames:   map[uint32]map[int]string{},
	}
	res := &Result{Stmts: []Stmt{&Return{Value: varExpr("a4")}}}
	w := planBodyRewriteWithGraph(m, res, graph)
	if w.realParams || !strings.Contains(w.paramList(), "...args") {
		t.Fatalf("hidden capture kept real params: %q", w.paramList())
	}
}
