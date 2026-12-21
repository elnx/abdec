package decomp

// dropNoOpExprs removes expression statements whose value is provably pure and
// cannot throw. Dead accumulator/condition materialization occasionally leaves
// a comparison or variable read as a statement; it has no observable effect and
// only adds noise to the output.
//
// Calls, allocations, property/index reads, opaque text, await, and mutating
// unary operators are left in place: they may throw or have side effects.
func dropNoOpExprs(stmts []Stmt) []Stmt {
	stmts = foldStringConcats(stmts)
	return dropNoOpExprsList(simplifyBranchShapes(stmts))
}

func dropNoOpExprsList(stmts []Stmt) []Stmt {
	out := stmts[:0]
	for _, s := range stmts {
		switch x := s.(type) {
		case *If:
			x.Then = dropNoOpExprsList(x.Then)
			x.Else = dropNoOpExprsList(x.Else)
		case *While:
			x.Body = dropNoOpExprsList(x.Body)
		case *DoWhile:
			x.Body = dropNoOpExprsList(x.Body)
		case *For:
			x.Init = dropNoOpExprsList(x.Init)
			x.Post = dropNoOpExprsList(x.Post)
			x.Body = dropNoOpExprsList(x.Body)
		case *ForOf:
			x.Body = dropNoOpExprsList(x.Body)
		case *Switch:
			for i := range x.Cases {
				x.Cases[i].Body = dropNoOpExprsList(x.Cases[i].Body)
			}
		case *Try:
			x.Body = dropNoOpExprsList(x.Body)
			for i := range x.Catches {
				x.Catches[i].Body = dropNoOpExprsList(x.Catches[i].Body)
			}
			x.Finally = dropNoOpExprsList(x.Finally)
		case *ExprStmt:
			if tempSafe(x.Value) {
				continue
			}
		}
		out = append(out, s)
	}
	return out
}
