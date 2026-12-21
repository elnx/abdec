package decomp

import (
	"strings"
	"testing"
)

func forOfTryCloseBody(handlerExtra ...Stmt) []Stmt {
	call := &Call{Callee: &Prop{Obj: &Raw{Text: "getIterator(xs)"}, Name: "next"}}
	prev := &Prop{Obj: varExpr("$r"), Name: "value"}
	tryBody := []Stmt{
		&If{
			Cond: &Call{
				Callee: &Prop{Obj: varExpr("obj"), Name: "hasKey"},
				Args:   []Expr{prev},
			},
			Then: []Stmt{&Continue{}},
		},
		&Assign{
			Target: varExpr("acc"),
			Value:  &Bin{Op: "+", L: &Prop{Obj: varExpr("$r"), Name: "value"}, R: varExpr("acc")},
		},
	}
	catchBody := []Stmt{
		&Assign{
			Target: varExpr("v26"),
			Value:  &Prop{Obj: &Raw{Text: "getIterator(xs)"}, Name: "next"},
		},
	}
	catchBody = append(catchBody, handlerExtra...)
	catchBody = append(catchBody, &Throw{Value: varExpr("$exception")})
	body := forOfDirectNextBody(call, "$r")
	body = append(body,
		&Try{
			Body: tryBody,
			Catches: []Catch{{
				Type:  "any",
				Param: "$exception",
				Body:  catchBody,
			}},
		},
		&Assign{Target: varExpr("v28"), Value: &Prop{Obj: varExpr("$r"), Name: "value"}},
	)
	return body
}

// TestForOfUnwrapsIteratorCloseTryBody covers the compiler iterator-close
// wrapper around a protected loop body: the catch handler only stages the
// spilled iterator protocol and rethrows. The loop must become a clean for-of
// with the original body, including continue inside the protected try, and
// neighboring protocol temp stores must be consumed.
func TestForOfUnwrapsIteratorCloseTryBody(t *testing.T) {
	d := &dctx{stmts: []Stmt{
		&ExprStmt{Value: &Raw{Text: "getIterator(xs)"}},
	}}
	loopStmt := d.recoverForOf(&While{Body: forOfTryCloseBody()})
	loop, ok := loopStmt.(*ForOf)
	if !ok {
		t.Fatalf("iterator-close try body not recovered: %T", loopStmt)
	}
	if got := exprString(loop.Iterable); got != "xs" {
		t.Fatalf("iterable = %s, want xs", got)
	}
	d.stmts = append(d.stmts, loopStmt,
		&Assign{
			Target: varExpr("v26"),
			Value:  &Prop{Obj: &Raw{Text: "getIterator(xs)"}, Name: "next"},
		},
	)
	out := d.recoverForOfStmts(d.stmts)
	got := StmtsToString(out)
	for _, want := range []string{
		"for (const v of xs) {",
		"if (obj.hasKey(v)) {",
		"continue;",
		"acc = v + acc;",
	} {
		if !strings.Contains(got, want) {
			t.Fatalf("recovered for-of missing %q:\n%s", want, got)
		}
	}
	for _, bad := range []string{"try {", "getIterator", "$exception", "v26", "v28", "$r"} {
		if strings.Contains(got, bad) {
			t.Fatalf("protocol leftover %q in:\n%s", bad, got)
		}
	}
}

// TestForOfKeepsIteratorCloseTryWithUserHandler ensures a close wrapper whose
// catch handler contains real user work is never unwrapped or silently
// dropped. The loop still recovers, but the catch semantics stay visible.
func TestForOfKeepsIteratorCloseTryWithUserHandler(t *testing.T) {
	d := &dctx{}
	handlerWork := &ExprStmt{Value: &Call{
		Callee: &Prop{Obj: varExpr("log"), Name: "warn"},
		Args:   []Expr{varExpr("$exception")},
	}}
	body := forOfTryCloseBody(handlerWork)
	// Drop the protocol staging so only real user work blocks unwrapping.
	tryStmt := body[3].(*Try)
	tryStmt.Catches[0].Body = tryStmt.Catches[0].Body[1:]
	loopStmt := d.recoverForOf(&While{Body: body})
	loop, ok := loopStmt.(*ForOf)
	if !ok {
		t.Fatalf("loop with user catch not recovered: %T", loopStmt)
	}
	got := StmtsToString(loop.Body)
	for _, want := range []string{
		"try {",
		"} catch ($exception: any) {",
		"log.warn($exception);",
		"throw $exception;",
		"acc = v + acc;",
	} {
		if !strings.Contains(got, want) {
			t.Fatalf("user catch semantics lost %q:\n%s", want, got)
		}
	}
}

// TestForOfUnwrapsConditionalRethrowTryBody covers the compiler's guarded
// rethrow spelling seen on protected iterator loops: the handler stages the
// caught exception, tests a temporary close flag, and rethrows on both paths.
func TestForOfUnwrapsConditionalRethrowTryBody(t *testing.T) {
	call := &Call{Callee: &Prop{Obj: &Raw{Text: "getIterator(xs)"}, Name: "next"}}
	catchBody := []Stmt{
		&Let{Name: "v34", Value: varExpr("$exception"), Decl: true},
		&If{
			Cond: &Un{Op: "!", X: varExpr("v32")},
			Then: []Stmt{&Throw{Value: varExpr("v34")}},
		},
		&Throw{Value: varExpr("v34")},
	}
	body := forOfDirectNextBody(call, "$r")
	body = append(body, &Try{
		Body: []Stmt{&Assign{
			Target: varExpr("acc"),
			Value:  &Bin{Op: "+", L: &Prop{Obj: varExpr("$r"), Name: "value"}, R: varExpr("acc")},
		}},
		Catches: []Catch{{Type: "any", Param: "$exception", Body: catchBody}},
	})
	d := &dctx{}
	loopStmt := d.recoverForOf(&While{Body: body})
	loop, ok := loopStmt.(*ForOf)
	if !ok {
		t.Fatalf("conditional rethrow try body not recovered: %T", loopStmt)
	}
	got := StmtsToString(loop.Body)
	if !strings.Contains(got, "acc = v + acc;") {
		t.Fatalf("loop body lost:\n%s", got)
	}
	for _, bad := range []string{"try {", "$exception", "v32", "v34", "throw"} {
		if strings.Contains(got, bad) {
			t.Fatalf("conditional rethrow leftover %q in:\n%s", bad, got)
		}
	}
}

// TestForOfRecoversLabeledCloseHandler keeps compiler close-rethrow handlers
// that contain a local fallback label and a nested close protocol try, while a
// real user try/catch in the loop body keeps its catch rethrow.
func TestForOfRecoversLabeledCloseHandler(t *testing.T) {
	d := &dctx{stmts: []Stmt{
		&Let{Name: "$it", Value: &Raw{Text: "getIterator(xs)"}, Decl: true},
	}}
	call := &Call{Callee: &Prop{Obj: varExpr("$it"), Name: "next"}}
	closeTry := &Try{
		Body: []Stmt{
			&ExprStmt{Value: &Call{Callee: &Prop{Obj: varExpr("work"), Name: "run"}}},
		},
		Catches: []Catch{{
			Type:  "any",
			Param: "$exception",
			Body: []Stmt{
				&Try{
					Body: []Stmt{&Let{Name: "$c", Value: &Call{Callee: &Prop{Obj: varExpr("v14"), Name: "return"}}}},
					Catches: []Catch{{
						Type:  "any",
						Param: "$exception",
						Body:  []Stmt{&Goto{Name: "$L39"}},
					}},
				},
				&Label{Name: "$L39"},
				&Throw{Value: varExpr("$exception")},
				&Throw{Value: varExpr("$exception")},
			},
		}},
	}
	userTry := &Try{
		Body: []Stmt{&ExprStmt{Value: &Call{Callee: &Prop{Obj: varExpr("log"), Name: "info"}}}},
		Catches: []Catch{{
			Type:  "any",
			Param: "$exception",
			Body: []Stmt{
				&ExprStmt{Value: &Call{
					Callee: &Prop{Obj: varExpr("log"), Name: "warn"},
					Args:   []Expr{varExpr("$exception")},
				}},
				&Throw{Value: varExpr("$exception")},
			},
		}},
	}
	var body []Stmt
	body = append(body, forOfDirectNextBody(call, "$r")...)
	body = append(body, closeTry, userTry)
	out := d.recoverForOf(&While{Body: body})
	loop, ok := out.(*ForOf)
	if !ok {
		t.Fatalf("labeled close-rethrow loop not recovered: %T", out)
	}
	if got := exprString(loop.Iterable); got != "xs" {
		t.Fatalf("iterable = %s, want xs", got)
	}
	got := StmtsToString(loop.Body)
	for _, want := range []string{"work.run();", "log.info();", "log.warn($exception);", "throw $exception;"} {
		if !strings.Contains(got, want) {
			t.Fatalf("recovered body missing %q:\n%s", want, got)
		}
	}
	for _, bad := range []string{"$it", "$r", "$L39", "v14", ".return()", "getIterator"} {
		if strings.Contains(got, bad) {
			t.Fatalf("close protocol leftover %q:\n%s", bad, got)
		}
	}
	if strings.Count(got, "try {") != 1 || strings.Count(got, "catch ($exception: any)") != 1 {
		t.Fatalf("user try/catch was not preserved exactly:\n%s", got)
	}
}

// TestForOfSubstitutesResultInNestedRawIterable covers a nested recovered for-of
// whose raw iterable text still refers to the outer iterator result.
func TestForOfSubstitutesResultInNestedRawIterable(t *testing.T) {
	d := &dctx{stmts: []Stmt{
		&Let{Name: "$it", Value: &Raw{Text: "getIterator(xs)"}, Decl: true},
	}}
	call := &Call{Callee: &Prop{Obj: varExpr("$it"), Name: "next"}}
	var body []Stmt
	body = append(body, forOfDirectNextBody(call, "$r")...)
	body = append(body, &ForOf{
		Decl:     "x",
		Iterable: &Raw{Text: "$r.value.datas"},
		Body: []Stmt{&ExprStmt{Value: &Call{
			Callee: &Prop{Obj: varExpr("use"), Name: "fn"},
			Args:   []Expr{varExpr("x")},
		}}},
	})
	out := d.recoverForOf(&While{Body: body})
	loop, ok := out.(*ForOf)
	if !ok {
		t.Fatalf("nested raw-result loop not recovered: %T", out)
	}
	got := StmtsToString([]Stmt{loop})
	for _, want := range []string{"for (const v of xs) {", "for (const x of v.datas) {", "use.fn(x);"} {
		if !strings.Contains(got, want) {
			t.Fatalf("missing %q in:\n%s", want, got)
		}
	}
	for _, bad := range []string{"$it", "$r", "getIterator"} {
		if strings.Contains(got, bad) {
			t.Fatalf("protocol leftover %q:\n%s", bad, got)
		}
	}
}

// TestForOfStripsUnusedIteratorSetups removes standalone/residual getIterator
// setup statements only when the bound temporary is unused, keeping a setup
// whose temporary is read by later code.
func TestForOfStripsUnusedIteratorSetups(t *testing.T) {
	d := &dctx{stmts: []Stmt{
		&Let{Name: "$unused", Value: &Raw{Text: "getIterator(xs)"}, Decl: true},
		&ExprStmt{Value: &Raw{Text: "getIterator(xs)"}},
		&ForOf{
			Decl:     "v",
			Iterable: &Raw{Text: "xs"},
			Body:     []Stmt{&ExprStmt{Value: &Call{Callee: &Prop{Obj: varExpr("keep"), Name: "run"}}}},
		},
		&Let{Name: "$used", Value: &Raw{Text: "getIterator(other)"}, Decl: true},
		&ExprStmt{Value: &Call{Callee: varExpr("use"), Args: []Expr{varExpr("$used")}}},
	}}
	out := d.recoverForOfStmts(d.stmts)
	got := StmtsToString(out)
	if strings.Contains(got, "getIterator(xs)") {
		t.Fatalf("unused iterator setup was not removed:\n%s", got)
	}
	for _, want := range []string{"getIterator(other)", "use($used);", "keep.run();"} {
		if !strings.Contains(got, want) {
			t.Fatalf("used setup or body was dropped (%q):\n%s", want, got)
		}
	}
}
