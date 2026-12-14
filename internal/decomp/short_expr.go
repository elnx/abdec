package decomp

// recoverShortCircuit folds expression-level short-circuit branches back into
// && / ||. The default leaves the AST unchanged.
func (d *dctx) recoverShortCircuit(stmts []Stmt) []Stmt { return stmts }
