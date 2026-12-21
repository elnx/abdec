package decomp

import (
	"slices"
	"strings"
)

// dropDeadLocalStores removes stores to source-level locals that are never
// read. The emitter materializes a register into its source name at merges and
// backedges even when that value is dead; the temporary passes only know about
// $tN/$accN names, so named locals used to keep the noise.
//
// The pass is deliberately whole-list and conservative: it counts every read
// and store of a bare local name, refuses names mentioned by opaque Raw text,
// and only removes a name with zero reads and exactly one value store. A pure
// value is dropped; an effectful value keeps its evaluation as a statement.
// Declarations with no value are removed once their dead stores collapse, so
// `let e; e = log;` disappears completely.
func dropDeadLocalStores(stmts []Stmt, known map[string]bool) []Stmt {
	if len(stmts) == 0 || len(known) == 0 {
		return stmts
	}
	stmts = dropDeadStores(stmts, func(name string) bool {
		return localName(known, name)
	})
	for range 4 {
		reads, stores := localUseCounts(stmts)
		raw := cleanupOpaqueText(stmts)
		next, changed := dropDeadLocalList(stmts, known, reads, stores, raw)
		stmts = next
		if !changed {
			break
		}
	}
	return stmts
}

// localUseCounts summarizes bare local reads and stores across the whole
// statement tree. Raw statements are covered by rawText at the call site.
func localUseCounts(stmts []Stmt) (reads, stores map[string]int) {
	reads = map[string]int{}
	stores = map[string]int{}
	walkExpr := func(e Expr) {
		tempWalkVars(e, func(name string) { reads[name]++ })
	}
	var visit func([]Stmt)
	visit = func(list []Stmt) {
		for _, s := range list {
			switch x := s.(type) {
			case *Let:
				if x.Value != nil {
					stores[x.Name]++
					walkExpr(x.Value)
				}
			case *Assign:
				if v, ok := x.Target.(*Var); ok {
					stores[v.Name]++
				} else {
					walkExpr(x.Target)
				}
				walkExpr(x.Value)
			case *ExprStmt:
				walkExpr(x.Value)
			case *Return:
				walkExpr(x.Value)
			case *Throw:
				walkExpr(x.Value)
			case *If:
				walkExpr(x.Cond)
				visit(x.Then)
				visit(x.Else)
			case *While:
				walkExpr(x.Cond)
				visit(x.Body)
			case *DoWhile:
				visit(x.Body)
				walkExpr(x.Cond)
			case *For:
				visit(x.Init)
				walkExpr(x.Cond)
				visit(x.Post)
				visit(x.Body)
			case *ForOf:
				walkExpr(x.Iterable)
				visit(x.Body)
			case *Switch:
				walkExpr(x.Discriminant)
				for i := range x.Cases {
					walkExpr(x.Cases[i].Value)
					visit(x.Cases[i].Body)
				}
			case *Try:
				visit(x.Body)
				for i := range x.Catches {
					visit(x.Catches[i].Body)
				}
				visit(x.Finally)
			}
		}
	}
	visit(stmts)
	return reads, stores
}

// rawMentionsName reports whether opaque text contains name as a whole
// identifier. A plain substring test would match almost every short local name
// and make the pass useless.
func rawMentionsName(raw, name string) bool {
	return slices.Contains(identTokens(raw), name)
}

// localName reports whether name is a source local the pass may rewrite.
func localName(known map[string]bool, name string) bool {
	if !known[name] || name == "" || strings.HasPrefix(name, "$") {
		return false
	}
	switch name {
	case "this", "super", "arguments", "exports", "globalThis":
		return false
	}
	return true
}

// dropDeadLocalList rewrites one statement list and recurses into nested
// lists. It returns the new list and whether anything changed.
func dropDeadLocalList(stmts []Stmt, known map[string]bool, reads, stores map[string]int, raw string) ([]Stmt, bool) {
	out := stmts[:0]
	changed := false
	for _, s := range stmts {
		switch x := s.(type) {
		case *If:
			var c1, c2 bool
			x.Then, c1 = dropDeadLocalList(x.Then, known, reads, stores, raw)
			x.Else, c2 = dropDeadLocalList(x.Else, known, reads, stores, raw)
			changed = c1 || c2 || changed
		case *While:
			var c bool
			x.Body, c = dropDeadLocalList(x.Body, known, reads, stores, raw)
			changed = c || changed
		case *DoWhile:
			var c bool
			x.Body, c = dropDeadLocalList(x.Body, known, reads, stores, raw)
			changed = c || changed
		case *For:
			var c1, c2, c3 bool
			x.Init, c1 = dropDeadLocalList(x.Init, known, reads, stores, raw)
			x.Post, c2 = dropDeadLocalList(x.Post, known, reads, stores, raw)
			x.Body, c3 = dropDeadLocalList(x.Body, known, reads, stores, raw)
			changed = c1 || c2 || c3 || changed
		case *ForOf:
			var c bool
			x.Body, c = dropDeadLocalList(x.Body, known, reads, stores, raw)
			changed = c || changed
		case *Switch:
			for i := range x.Cases {
				var c bool
				x.Cases[i].Body, c = dropDeadLocalList(x.Cases[i].Body, known, reads, stores, raw)
				changed = c || changed
			}
		case *Try:
			var c bool
			x.Body, c = dropDeadLocalList(x.Body, known, reads, stores, raw)
			changed = c || changed
			for i := range x.Catches {
				x.Catches[i].Body, c = dropDeadLocalList(x.Catches[i].Body, known, reads, stores, raw)
				changed = c || changed
			}
			x.Finally, c = dropDeadLocalList(x.Finally, known, reads, stores, raw)
			changed = c || changed
		}
		drop := false
		switch x := s.(type) {
		case *Let:
			if localName(known, x.Name) && !rawMentionsName(raw, x.Name) {
				switch {
				case x.Value == nil:
					if reads[x.Name] == 0 && stores[x.Name] == 0 {
						drop = true
					}
				case reads[x.Name] == 0 && stores[x.Name] == 1:
					if tempSafe(x.Value) {
						drop = true
					} else if !literalContainer(x.Value) {
						s = &ExprStmt{Value: x.Value}
						changed = true
					}
				}
			}
		case *Assign:
			v, ok := x.Target.(*Var)
			if ok && localName(known, v.Name) && !rawMentionsName(raw, v.Name) &&
				reads[v.Name] == 0 && stores[v.Name] == 1 && x.Value != nil {
				if tempSafe(x.Value) {
					drop = true
				} else if !literalContainer(x.Value) {
					s = &ExprStmt{Value: x.Value}
					changed = true
				}
			}
		}
		if !drop {
			out = append(out, s)
		} else {
			changed = true
		}
	}
	return out, changed
}

// literalContainer reports whether e is an object or array literal. A dead
// literal of this kind is left alone: an object/array cannot stand alone as a
// statement, and its fields may still contain effects.
func literalContainer(e Expr) bool {
	switch e.(type) {
	case *ObjectLit, *ArrayLit:
		return true
	}
	return false
}
