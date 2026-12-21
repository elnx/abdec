package decomp

import (
	"fmt"
	"testing"

	"github.com/elnx/abdec/internal/abc"
)

func benchRawStmts(n int) []Stmt {
	stmts := make([]Stmt, 0, n)
	for i := range n {
		stmts = append(stmts,
			&Let{
				Name:  fmt.Sprintf("local%d", i),
				Decl:  true,
				Value: &Call{Callee: varExpr("fn"), Args: []Expr{&Raw{Text: fmt.Sprintf("raw%d(a0, a1)", i)}}},
			},
			&If{
				Cond: &Bin{
					Op: "===",
					L:  varExpr(fmt.Sprintf("local%d", i)),
					R:  &Prop{Obj: varExpr("captured"), Name: "value"},
				},
				Then: []Stmt{&ExprStmt{Value: &Call{Callee: varExpr("emit"), Args: []Expr{&ProtocolExpr{Target: varExpr("obj")}}}}},
			},
		)
	}
	return stmts
}

// BenchmarkFreshLambdaBoundName guards the alpha-renaming name-selection hot
// path. The globals set models the large module-wide name set seen in real
// HAPs, which must not be copied on every call.
func BenchmarkFreshLambdaBoundName(b *testing.B) {
	globals := make(map[string]bool, 16384)
	for i := range 16384 {
		globals[fmt.Sprintf("globalName%d", i)] = true
	}
	free := map[string]bool{"cap": true, "this": true}
	bound := map[string]bool{"local": true, "candidate_1": true}
	callerEnv := map[string]string{"arg0": "a0", "arg1": "a1"}
	w := bodyRewrite{
		renames: map[string]string{"a0": "arg0", "a1": "arg1"},
		params:  []argLocalParam{{name: "arg0"}, {name: "arg1"}},
	}
	stmts := benchRawStmts(32)
	b.ReportAllocs()
	b.ResetTimer()
	for i := 0; i < b.N; i++ {
		if got := freshLambdaBoundName("candidate", nil, free, bound, globals, callerEnv, w, stmts); got == "" {
			b.Fatal("fresh name not found")
		}
	}
}

// BenchmarkRawIdentRefs measures the one-time raw identifier scan used to make
// local-arrow collision checks lookup-only.
func BenchmarkRawIdentRefs(b *testing.B) {
	stmts := benchRawStmts(128)
	b.ReportAllocs()
	b.ResetTimer()
	for i := 0; i < b.N; i++ {
		refs := rawIdentRefs(stmts)
		if !refs["raw0"] || !refs["raw127"] {
			b.Fatal("expected identifiers missing")
		}
	}
}

// BenchmarkLocalArrowNameCollides measures per-candidate collision checks
// against a precomputed raw-reference set.
func BenchmarkLocalArrowNameCollides(b *testing.B) {
	stmts := benchRawStmts(128)
	rawRefs := rawIdentRefs(stmts)
	candidates := make([]string, 0, 256)
	for i := range 128 {
		candidates = append(candidates, fmt.Sprintf("raw%d", i), fmt.Sprintf("missing%d", i))
	}
	analysis := &parentScopeAnalysis{
		bindingScopes: map[string][]*localArrowScope{"local0": {&localArrowScope{depth: 0}}},
		writes:        map[string]bool{"local1": true},
	}
	env := &localNameEnv{target: map[string]string{"raw2": "x"}, ambiguous: map[string]bool{"raw3": true}}
	b.ReportAllocs()
	b.ResetTimer()
	for i := 0; i < b.N; i++ {
		for _, name := range candidates {
			_ = localArrowNameCollides(name, analysis, env, rawRefs)
		}
	}
}

func benchLexMethod(b *testing.B) (*abc.File, *abc.Method) {
	b.Helper()
	code := lexConcat(
		lexNewEnv(2),
		lexLda(8),
		lexStLexVar(0, 0),
		lexLdLexVar(0, 0),
		lexSta(0),
		lexRet(),
	)
	f, c := lexSlotFixtureFile(b,
		lexSlotFixtureMethod{name: "#b~@0>#bench", code: code, numVRegs: 5, numArgs: 4},
	)
	return f, c.Methods[0]
}

// BenchmarkLexUniqueOwnDepths measures the CFG-aware environment-flow depth
// computation per method.
func BenchmarkLexUniqueOwnDepths(b *testing.B) {
	_, m := benchLexMethod(b)
	_ = decodedInsts(m)
	b.ReportAllocs()
	b.ResetTimer()
	for i := 0; i < b.N; i++ {
		_ = lexUniqueOwnDepths(m)
	}
}

// BenchmarkDctxLexUniqueOwnDepth measures the per-dctx cached depth lookup used
// by the lexical resolver for every ldlexvar instruction.
func BenchmarkDctxLexUniqueOwnDepth(b *testing.B) {
	f, m := benchLexMethod(b)
	d := &dctx{f: f, m: m, insts: decodedInsts(m)}
	off := d.insts[0].Offset
	_, _ = d.lexUniqueOwnDepth(off)
	b.ReportAllocs()
	b.ResetTimer()
	for i := 0; i < b.N; i++ {
		_, _ = d.lexUniqueOwnDepth(off)
	}
}

// BenchmarkBuildClosureGraph measures the class-wide capture graph build,
// including method preprocessing, scan and slot propagation.
func BenchmarkBuildClosureGraph(b *testing.B) {
	child := lexConcat(lexLdLexVar(0, 0), lexRet())
	outer := func(targetIndex int) []byte {
		return lexConcat(
			lexNewEnv(1),
			lexLda(8),
			lexStLexVar(0, 0),
			lexDefineFunc(targetIndex),
			lexRet(),
		)
	}
	methods := []lexSlotFixtureMethod{
		{name: "#b~@0>#outer0", code: outer(3), numVRegs: 5, numArgs: 4},
		{name: "#b~@0>@1**#inner0", code: child, numVRegs: 2},
		{name: "#b~@0>#outer1", code: outer(5), numVRegs: 5, numArgs: 4},
		{name: "#b~@0>@2**#inner1", code: child, numVRegs: 2},
	}
	f, c := lexSlotFixtureFile(b, methods...)
	for _, m := range c.Methods {
		_ = decodedInsts(m)
	}
	b.ReportAllocs()
	b.ResetTimer()
	for i := 0; i < b.N; i++ {
		if g := buildClosureGraph(f, c); g == nil {
			b.Fatal("nil closure graph")
		}
	}
}

// BenchmarkMethodEntryFor measures one method decompilation entry build:
// decompile, type inference, closure graph attach and body rewrite planning.
func BenchmarkMethodEntryFor(b *testing.B) {
	f, m := benchLexMethod(b)
	// Warm the shared decoded-instruction and closure-graph caches so the
	// benchmark focuses on per-entry decompilation work.
	_ = methodEntryFor(f, m)
	b.ReportAllocs()
	b.ResetTimer()
	for i := 0; i < b.N; i++ {
		if e := methodEntryFor(f, m); e == nil || e.res == nil {
			b.Fatal("nil method entry result")
		}
	}
}
