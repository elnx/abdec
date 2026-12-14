package decomp

// reduceTemps performs semantics-preserving simplification of compiler
// temporaries. The default leaves the emitted statements unchanged.
func (d *dctx) reduceTemps(stmts []Stmt) []Stmt { return stmts }
