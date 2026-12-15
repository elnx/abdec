package decomp

import (
	"encoding/binary"
	"strings"
	"testing"
)

// TestClosureArgParamPropagation covers both scope-names provenance and a
// guard name observed only in a nested closure: the defining method still gets
// its real parameter name and preserves the captured value.
func TestClosureArgParamPropagation(t *testing.T) {
	t.Run("scope name and nested capture", func(t *testing.T) {
		outer := lexConcat(lexNewEnvWithName(4), lexLda(8), lexStLexVar(0, 0), lexDefineFunc(3), lexRet())
		inner := lexConcat(lexLdLexVar(0, 0), lexRet())
		f, c := lexSlotFixtureFile(t,
			lexSlotFixtureMethod{name: "#~@1>#sleep", code: outer, numVRegs: 5, numArgs: 4},
			lexSlotFixtureMethod{name: "#~@1>@2**#", code: inner, numVRegs: 2},
		)
		putString := func(off int, s string) {
			f.Data[off] = byte(len(s)<<1 | 1)
			copy(f.Data[off+1:], s)
		}
		putString(0x180, "ms")
		pos := 0x160
		binary.LittleEndian.PutUint32(f.Data[pos:], 6)
		pos += 4
		putLit := func(tag byte, value uint32) {
			f.Data[pos] = tag
			binary.LittleEndian.PutUint32(f.Data[pos+1:], value)
			pos += 5
		}
		putLit(0x02, 1)
		putLit(0x05, 0x180)
		putLit(0x02, 0)
		binary.LittleEndian.PutUint32(f.Data[0x30:], 0x160)

		graph := buildClosureGraph(f, c)
		if got, ok := graph.argNameFor(c.Methods[0].ID, 3); !ok || got != "ms" {
			t.Fatalf("outer parameter = %q (ok=%v), want ms", got, ok)
		}
		if got := lexCaptureSlot(t, graph, c.Methods[1], 0, 0); got != "ms" {
			t.Fatalf("nested capture = %q, want ms", got)
		}
		m := c.Methods[0]
		res := &Result{Stmts: []Stmt{&Return{Value: &New{Callee: varExpr("Promise"), Args: []Expr{varExpr("$")}}}}}
		w := planBodyRewriteWithGraph(m, res, graph)
		if !w.realParams || w.paramList() != "ms: any" {
			t.Fatalf("signature = %q (real=%v), want ms: any", w.paramList(), w.realParams)
		}
	})

	t.Run("receiver use keeps closure parameters", func(t *testing.T) {
		outer := lexConcat(lexNewEnvWithName(4), lexLda(8), lexStLexVar(0, 0), lexDefineFunc(3), lexRet())
		inner := lexConcat(lexLdLexVar(0, 0), lexRet())
		f, c := lexSlotFixtureFile(t,
			lexSlotFixtureMethod{name: "#~@1>#createAdapter", code: outer, numVRegs: 5, numArgs: 4},
			lexSlotFixtureMethod{name: "#~@1>@2**#", code: inner, numVRegs: 2},
		)
		putString := func(off int, s string) {
			f.Data[off] = byte(len(s)<<1 | 1)
			copy(f.Data[off+1:], s)
		}
		putString(0x180, "type")
		pos := 0x160
		binary.LittleEndian.PutUint32(f.Data[pos:], 6)
		pos += 4
		putLit := func(tag byte, value uint32) {
			f.Data[pos] = tag
			binary.LittleEndian.PutUint32(f.Data[pos+1:], value)
			pos += 5
		}
		putLit(0x02, 1)
		putLit(0x05, 0x180)
		putLit(0x02, 0)
		binary.LittleEndian.PutUint32(f.Data[0x30:], 0x160)
		graph := buildClosureGraph(f, c)
		res := &Result{Stmts: []Stmt{
			&Return{Value: &Call{
				Callee: &Prop{Obj: varExpr("a2"), Name: "call"},
				Args:   []Expr{intExpr(1), varExpr("$lambda")},
			}},
		}}
		w := planBodyRewriteWithGraph(c.Methods[0], res, graph)
		if !w.realParams || !strings.Contains(w.paramList(), "type: any") {
			t.Fatalf("receiver-using method lost closure params: %q (real=%v)", w.paramList(), w.realParams)
		}
		if w.skipArg != 2 || w.renames["a2"] != "this" {
			t.Fatalf("receiver rewrite missing: skip=%d renames=%v", w.skipArg, w.renames)
		}
	})

	t.Run("nested guard name", func(t *testing.T) {
		outer := lexConcat(lexNewEnv(1), lexLda(8), lexStLexVar(0, 0), lexDefineFunc(3), lexRet())
		inner := lexConcat(lexLdLexVar(0, 0), lexSta(0), lexHoleGuard(0), lexRet())
		f, c := lexSlotFixtureFile(t,
			lexSlotFixtureMethod{name: "#~@1>#outer", code: outer, numVRegs: 5, numArgs: 4},
			lexSlotFixtureMethod{name: "#~@1>@2**#", code: inner, numVRegs: 2},
		)
		graph := buildClosureGraph(f, c)
		if got, ok := graph.argNameFor(c.Methods[0].ID, 3); !ok || got != "captured" {
			t.Fatalf("guard-derived parameter = %q (ok=%v), want captured", got, ok)
		}
		w := planBodyRewriteWithGraph(c.Methods[0], &Result{Stmts: []Stmt{&Return{}}}, graph)
		if !w.realParams || w.paramList() != "captured: any" {
			t.Fatalf("signature = %q (real=%v), want captured: any", w.paramList(), w.realParams)
		}
	})
}

// TestClosureArgParamShadowingFailsClosed covers same-name shadowing by a body
// declaration and conflicting guard names; both must keep the fallback args
// signature instead of emitting an ambiguous parameter.
func TestClosureArgParamShadowingFailsClosed(t *testing.T) {
	t.Run("body declaration shadows parameter", func(t *testing.T) {
		outer := lexConcat(lexNewEnv(1), lexLda(8), lexStLexVar(0, 0), lexDefineFunc(3), lexRet())
		inner := lexConcat(lexLdLexVar(0, 0), lexSta(0), lexHoleGuard(0), lexRet())
		f, c := lexSlotFixtureFile(t,
			lexSlotFixtureMethod{name: "#~@1>#outer", code: outer, numVRegs: 5, numArgs: 4},
			lexSlotFixtureMethod{name: "#~@1>@2**#", code: inner, numVRegs: 2},
		)
		graph := buildClosureGraph(f, c)
		res := &Result{Stmts: []Stmt{
			&Let{Name: "captured", Decl: true, Value: intExpr(1)},
			&Return{},
		}}
		w := planBodyRewriteWithGraph(c.Methods[0], res, graph)
		if w.realParams || !strings.Contains(w.paramList(), "...args") {
			t.Fatalf("shadowed parameter was emitted: %q", w.paramList())
		}
	})

	t.Run("conflicting nested guards", func(t *testing.T) {
		outer := lexConcat(lexNewEnv(1), lexLda(8), lexStLexVar(0, 0), lexDefineFunc(3), lexDefineFunc(4), lexRet())
		first := lexConcat(lexLdLexVar(0, 0), lexSta(0), lexHoleGuard(0), lexRet())
		second := lexConcat(lexLdLexVar(0, 0), lexSta(0), lexHoleGuard(1), lexRet())
		f, c := lexSlotFixtureFile(t,
			lexSlotFixtureMethod{name: "#~@1>#outer", code: outer, numVRegs: 5, numArgs: 4},
			lexSlotFixtureMethod{name: "#~@1>@2**#", code: first, numVRegs: 2},
			lexSlotFixtureMethod{name: "#~@1>@2**#^1", code: second, numVRegs: 2},
		)
		graph := buildClosureGraph(f, c)
		if got, ok := graph.argNameFor(c.Methods[0].ID, 3); ok {
			t.Fatalf("ambiguous guard names produced parameter %q", got)
		}
		w := planBodyRewriteWithGraph(c.Methods[0], &Result{Stmts: []Stmt{&Return{}}}, graph)
		if w.realParams {
			t.Fatalf("ambiguous guard emitted parameter %q", w.paramList())
		}
	})

}
