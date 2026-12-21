package decomp

// methodPass is one statement-level rewrite applied to a method after the
// emitter has produced its statement list. A pass receives the whole context,
// so it can consult method-level analysis, and returns the list that the next
// pass receives.
type methodPass struct {
	name string
	run  func(*dctx) []Stmt
}

// methodPostPasses is the ordered post-emission pipeline. The order is
// semantically significant: for-of recovery must see the raw iterator
// protocol text, before cleanup and temp reduction rewrite its operands.
var methodPostPasses = []methodPass{
	{name: "finishGenerator", run: func(d *dctx) []Stmt { return d.finishGenerator(d.stmts) }},
	// recoverForOfStmts is legacy AST recovery for the compiler's iterator
	// protocol. IR methods emit their own structured loops directly from the
	// region tree and must not have this pass rewrite them (the recognizer
	// also inspects legacy emission state in d.stmts).
	{name: "recoverForOfStmts", run: func(d *dctx) []Stmt {
		if d.ir {
			return d.stmts
		}
		return d.recoverForOfStmts(d.stmts)
	}},
	{name: "resolveLexAliases", run: func(d *dctx) []Stmt { return resolveLexAliases(d) }},
	{name: "foldObjectLiterals", run: func(d *dctx) []Stmt { return foldObjectLiteralStores(d.stmts) }},
	{name: "cleanup", run: func(d *dctx) []Stmt { return cleanup(d.stmts) }},
	{name: "foldObjectLiteralsPostCleanup", run: func(d *dctx) []Stmt { return foldObjectLiteralStores(d.stmts) }},
	{name: "recoverShortCircuit", run: func(d *dctx) []Stmt { return d.recoverShortCircuit(d.stmts) }},
	{name: "foldBranchValues", run: func(d *dctx) []Stmt { return foldBranchValues(d.stmts) }},
	{name: "foldOrderedAccDiamonds", run: func(d *dctx) []Stmt { return foldOrderedAccDiamonds(d.stmts) }},
	{name: "reduceTemps", run: func(d *dctx) []Stmt { return d.reduceTemps(d.stmts) }},
	{name: "inlineMovableTemps", run: func(d *dctx) []Stmt { return inlineMovableTemps(d.stmts) }},
	{name: "foldSingleUseTemps", run: func(d *dctx) []Stmt { return foldSingleUseTemps(d.stmts) }},
	{name: "simplifyBoolConditions", run: func(d *dctx) []Stmt { return simplifyBoolConditions(d.stmts) }},
	{name: "foldAccDiamonds", run: func(d *dctx) []Stmt { return foldAccDiamonds(d.stmts) }},
	{name: "dropDeadLocalStores", run: func(d *dctx) []Stmt { return dropDeadLocalStores(d.stmts, d.decls) }},
	{name: "dropNoOpExprs", run: func(d *dctx) []Stmt { return dropNoOpExprs(d.stmts) }},
	{name: "foldObjectLiteralsLate", run: func(d *dctx) []Stmt { return foldObjectLiteralStores(d.stmts) }},
	{name: "pruneUnusedSuspensions", run: func(d *dctx) []Stmt { return pruneUnusedResumeLets(d.stmts) }},
	{name: "recoverArkUIBuilderChains", run: func(d *dctx) []Stmt { return recoverArkUIBuilderChains(d.stmts) }},
	{name: "hoistEscapingLets", run: func(d *dctx) []Stmt {
		out := hoistEscapingLets(d.stmts, nil)
		// A hoisted declaration is emitted as a top-level Let. Mark it in
		// decls so resultDecls does not emit a second declaration at entry.
		for _, s := range out {
			if l, ok := s.(*Let); ok && l.Decl {
				d.decls[l.Name] = true
			}
		}
		return out
	}},
	{name: "dropPureRethrowCatches", run: func(d *dctx) []Stmt { return dropPureRethrowCatches(d.stmts) }},
	// simplifyGotoGuards runs last: it rewrites the final statement tree
	// after temp/boolean simplification and after hoistEscapingLets has made
	// escaping block declarations explicit, so wrapping a fallback cannot
	// hide a later read. Earlier passes still emit or rely on the raw label
	// and goto shapes.
	{name: "simplifyGotoGuards", run: func(d *dctx) []Stmt { return simplifyGotoGuards(d.stmts) }},
}

// postPasses returns the ordered pipeline. It is the single source of truth
// for pass names and order, which tests and diagnostics may inspect.
func postPasses() []methodPass {
	return methodPostPasses
}

// runPostPasses applies every pass in order, threading the statement list
// through the context.
func runPostPasses(d *dctx) {
	for _, p := range postPasses() {
		d.stmts = p.run(d)
	}
}
