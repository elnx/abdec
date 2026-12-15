package decomp

// dropNoOpExprs removes expression statements whose value is provably pure and
// cannot throw. Dead accumulator/condition materialization occasionally leaves
// a comparison or variable read as a statement; it has no observable effect and
// only adds noise to the output.
//
// Calls, allocations, property/index reads, opaque text, await, and mutating
// unary operators are left in place: they may throw or have side effects.
func dropNoOpExprs(stmts []Stmt) []Stmt {
	out := stmts[:0]
	for _, s := range stmts {
		switch x := s.(type) {
		case *If:
			x.Then = dropNoOpExprs(x.Then)
			x.Else = dropNoOpExprs(x.Else)
		case *While:
			x.Body = dropNoOpExprs(x.Body)
		case *DoWhile:
			x.Body = dropNoOpExprs(x.Body)
		case *For:
			x.Init = dropNoOpExprs(x.Init)
			x.Post = dropNoOpExprs(x.Post)
			x.Body = dropNoOpExprs(x.Body)
		case *ForOf:
			x.Body = dropNoOpExprs(x.Body)
		case *Switch:
			for i := range x.Cases {
				x.Cases[i].Body = dropNoOpExprs(x.Cases[i].Body)
			}
		case *Try:
			x.Body = dropNoOpExprs(x.Body)
			for i := range x.Catches {
				x.Catches[i].Body = dropNoOpExprs(x.Catches[i].Body)
			}
			x.Finally = dropNoOpExprs(x.Finally)
		case *ExprStmt:
			if tempSafe(x.Value) {
				continue
			}
		}
		out = append(out, s)
	}
	return out
}
