package decomp

import (
	"strconv"
	"strings"
)

// foldContainerStores runs the object-literal folding passes and the array
// literal folding pass. Both are conservative straight-line rewrites for
// compiler temporaries: the literal keeps the same identity and the values move
// only across statements that cannot observe the reordering.
func foldContainerStores(stmts []Stmt) []Stmt {
	stmts = foldObjectLiteralStores(stmts)
	stmts = foldObjectLiteralStoresAcross(stmts)
	return foldArrayLiteralStores(stmts)
}

// foldObjectLiteralStoresAcross extends foldObjectLiteralStores to allow a
// property store to reach its literal across straight-line statements that
// cannot observe the temporary or the moved value. The original pass only folds
// stores immediately following the literal; this pass keeps the same safety
// rules for duplicate fields and observable value ordering but skips comments
// and inert declarations/statements that do not mention the temporary.
func foldObjectLiteralStoresAcross(stmts []Stmt) []Stmt {
	if len(stmts) == 0 {
		return stmts
	}
	raw := cleanupOpaqueText(stmts)
	captures := map[string]bool{}
	collectArrowCaptures(stmts, captures)
	return foldObjectLiteralAcrossList(stmts, raw, captures)
}

func foldObjectLiteralAcrossList(stmts []Stmt, raw string, captures map[string]bool) []Stmt {
	for _, s := range stmts {
		switch x := s.(type) {
		case *If:
			x.Then = foldObjectLiteralAcrossList(x.Then, raw, captures)
			x.Else = foldObjectLiteralAcrossList(x.Else, raw, captures)
		case *While:
			x.Body = foldObjectLiteralAcrossList(x.Body, raw, captures)
		case *DoWhile:
			x.Body = foldObjectLiteralAcrossList(x.Body, raw, captures)
		case *For:
			x.Init = foldObjectLiteralAcrossList(x.Init, raw, captures)
			x.Post = foldObjectLiteralAcrossList(x.Post, raw, captures)
			x.Body = foldObjectLiteralAcrossList(x.Body, raw, captures)
		case *ForOf:
			x.Body = foldObjectLiteralAcrossList(x.Body, raw, captures)
		case *Switch:
			for i := range x.Cases {
				x.Cases[i].Body = foldObjectLiteralAcrossList(x.Cases[i].Body, raw, captures)
			}
		case *Try:
			x.Body = foldObjectLiteralAcrossList(x.Body, raw, captures)
			for i := range x.Catches {
				x.Catches[i].Body = foldObjectLiteralAcrossList(x.Catches[i].Body, raw, captures)
			}
			x.Finally = foldObjectLiteralAcrossList(x.Finally, raw, captures)
		}
	}
	drop := map[int]bool{}
	for i := range stmts {
		if drop[i] {
			continue
		}
		l, ok := stmts[i].(*Let)
		if !ok || l.Value == nil || l.Name == "" || !tempName(l.Name) {
			continue
		}
		lit, ok := l.Value.(*ObjectLit)
		if !ok || optExprUses(lit, l.Name) > 0 || mentionsIdent(raw, l.Name) || captures[l.Name] {
			continue
		}
		fields, fieldPos, ok := objectLiteralFieldIndex(lit)
		if !ok {
			continue
		}
		lastUnsafePos := -1
		for idx, f := range fields {
			if !objLitReorderSafe(f.Value) {
				lastUnsafePos = idx
			}
		}
		var skipped []Stmt
		for j := i + 1; j < len(stmts); j++ {
			s := stmts[j]
			if _, ok := s.(*Comment); ok {
				skipped = append(skipped, s)
				continue
			}
			if !simpleContainerStmt(s) {
				break
			}
			if a, ok := s.(*Assign); ok && objectLiteralStoreTarget(a, l.Name) {
				prop := objectLiteralStoreProp(a)
				if prop == "" || prop == "__proto__" || a.Value == nil ||
					optExprUses(a.Value, l.Name) > 0 ||
					!objectValueCrossesStmts(a.Value, skipped) {
					break
				}
				unsafe := !objLitReorderSafe(a.Value)
				if pos, exists := fieldPos[prop]; exists {
					old := fields[pos].Value
					if !objLitReorderSafe(old) {
						break
					}
					if unsafe && pos <= lastUnsafePos {
						break
					}
					fields[pos].Value = a.Value
					if unsafe {
						lastUnsafePos = pos
					}
				} else {
					pos := len(fields)
					fields = append(fields, ObjectField{Key: prop, Value: a.Value})
					fieldPos[prop] = pos
					if unsafe {
						lastUnsafePos = pos
					}
				}
				drop[j] = true
				continue
			}
			if statementMentionsIdent(s, l.Name) {
				break
			}
			skipped = append(skipped, s)
		}
		if objectLiteralFieldsChanged(lit.Fields, fields) {
			l.Value = &ObjectLit{Fields: fields}
		}
	}
	if len(drop) == 0 {
		return stmts
	}
	out := make([]Stmt, 0, len(stmts)-len(drop))
	for i, s := range stmts {
		if !drop[i] {
			out = append(out, s)
		}
	}
	return out
}

// objectLiteralFieldIndex validates a literal's existing fields and returns a
// writable field list plus key positions. Duplicate keys or __proto__ are
// rejected because replacement order is ambiguous.
func objectLiteralFieldIndex(lit *ObjectLit) ([]ObjectField, map[string]int, bool) {
	fields := make([]ObjectField, len(lit.Fields))
	copy(fields, lit.Fields)
	fieldPos := make(map[string]int, len(fields))
	for i, f := range fields {
		if f.Key == "__proto__" {
			return nil, nil, false
		}
		if _, dup := fieldPos[f.Key]; dup {
			return nil, nil, false
		}
		fieldPos[f.Key] = i
	}
	return fields, fieldPos, true
}

func objectLiteralFieldsChanged(a, b []ObjectField) bool {
	if len(a) != len(b) {
		return true
	}
	for i := range a {
		if a[i].Key != b[i].Key || a[i].Value != b[i].Value {
			return true
		}
	}
	return false
}

func objectLiteralStoreTarget(a *Assign, name string) bool {
	prop, ok := a.Target.(*Prop)
	if !ok || prop.Name == "" {
		return false
	}
	obj, ok := prop.Obj.(*Var)
	return ok && obj.Name == name
}

func objectLiteralStoreProp(a *Assign) string {
	prop, ok := a.Target.(*Prop)
	if !ok {
		return ""
	}
	return prop.Name
}

func simpleContainerStmt(s Stmt) bool {
	switch s.(type) {
	case *Let, *Assign, *ExprStmt, *Comment:
		return true
	}
	return false
}

func statementMentionsIdent(s Stmt, name string) bool {
	if l, ok := s.(*Let); ok && l.Name == name {
		return true
	}
	if optStmtUses(s, name) > 0 {
		return true
	}
	return mentionsIdent(cleanupOpaqueText([]Stmt{s}), name)
}

// objectValueCrossesStmts reports whether V can be evaluated before every
// skipped statement without changing order or exceptions. Property stores in
// object literals define own data properties, so crossing anything that could
// run user code (and alter prototype setters), throw, or write a variable V
// reads is rejected.
func objectValueCrossesStmts(V Expr, skipped []Stmt) bool {
	independent := independentExpr(V)
	stable := stablePureExpr(V)
	if !independent && !stable {
		for _, s := range skipped {
			if _, ok := s.(*Comment); !ok {
				return false
			}
		}
		return true
	}
	reads := map[string]bool{}
	if stable {
		tempWalkVars(V, func(n string) { reads[n] = true })
	}
	for _, s := range skipped {
		if _, ok := s.(*Comment); ok {
			continue
		}
		switch x := s.(type) {
		case *Let:
			if reads[x.Name] {
				return false
			}
			if x.Value == nil {
				continue
			}
			if !pureNonCallExpr(x.Value) && !independentExpr(x.Value) {
				return false
			}
		case *Assign:
			v, ok := x.Target.(*Var)
			if !ok || reads[v.Name] || x.Value == nil {
				return false
			}
			if !isRegisterName(v.Name) && !foldableTempName(v.Name) {
				return false
			}
			if !pureNonCallExpr(x.Value) && !independentExpr(x.Value) {
				return false
			}
		case *ExprStmt:
			if !pureNonCallExpr(x.Value) {
				return false
			}
		default:
			return false
		}
	}
	return true
}

// foldArrayLiteralStores folds direct integer-index stores into a temporary's
// array literal:
//
//	let $t = [];
//	$t[0] = a;
//	$t[1] = b;
//
// becomes `let $t = [a, b];`. Only contiguous indices starting at the literal's
// current length are accepted, so the array has the same identity, length, and
// element evaluation order. Values may not read the temporary itself.
func foldArrayLiteralStores(stmts []Stmt) []Stmt {
	if len(stmts) == 0 {
		return stmts
	}
	raw := cleanupOpaqueText(stmts)
	captures := map[string]bool{}
	collectArrowCaptures(stmts, captures)
	return foldArrayLiteralList(stmts, raw, captures)
}

func foldArrayLiteralList(stmts []Stmt, raw string, captures map[string]bool) []Stmt {
	for _, s := range stmts {
		switch x := s.(type) {
		case *If:
			x.Then = foldArrayLiteralList(x.Then, raw, captures)
			x.Else = foldArrayLiteralList(x.Else, raw, captures)
		case *While:
			x.Body = foldArrayLiteralList(x.Body, raw, captures)
		case *DoWhile:
			x.Body = foldArrayLiteralList(x.Body, raw, captures)
		case *For:
			x.Init = foldArrayLiteralList(x.Init, raw, captures)
			x.Post = foldArrayLiteralList(x.Post, raw, captures)
			x.Body = foldArrayLiteralList(x.Body, raw, captures)
		case *ForOf:
			x.Body = foldArrayLiteralList(x.Body, raw, captures)
		case *Switch:
			for i := range x.Cases {
				x.Cases[i].Body = foldArrayLiteralList(x.Cases[i].Body, raw, captures)
			}
		case *Try:
			x.Body = foldArrayLiteralList(x.Body, raw, captures)
			for i := range x.Catches {
				x.Catches[i].Body = foldArrayLiteralList(x.Catches[i].Body, raw, captures)
			}
			x.Finally = foldArrayLiteralList(x.Finally, raw, captures)
		}
	}
	out := stmts[:0]
	for i := 0; i < len(stmts); {
		l, ok := stmts[i].(*Let)
		if !ok || l.Value == nil || l.Name == "" || !tempName(l.Name) {
			out = append(out, stmts[i])
			i++
			continue
		}
		lit, ok := l.Value.(*ArrayLit)
		if !ok || optExprUses(lit, l.Name) > 0 || mentionsIdent(raw, l.Name) || captures[l.Name] {
			out = append(out, stmts[i])
			i++
			continue
		}
		elems, consumed, ok := foldArrayLiteralRun(lit, l.Name, stmts[i+1:])
		if !ok || consumed == 0 {
			out = append(out, stmts[i])
			i++
			continue
		}
		l.Value = &ArrayLit{Elems: elems}
		out = append(out, stmts[i])
		i += 1 + consumed
	}
	return out
}

// foldArrayLiteralRun folds the longest contiguous prefix of numeric index
// stores following lit.
func foldArrayLiteralRun(lit *ArrayLit, name string, rest []Stmt) ([]Expr, int, bool) {
	for i := range lit.Spread {
		if lit.Spread[i] {
			return nil, 0, false
		}
	}
	elems := make([]Expr, len(lit.Elems))
	copy(elems, lit.Elems)
	nextIdx := len(elems)
	consumed := 0
	for _, s := range rest {
		a, ok := s.(*Assign)
		if !ok || a.Value == nil {
			break
		}
		idx, ok := a.Target.(*Index)
		if !ok {
			break
		}
		obj, ok := idx.Obj.(*Var)
		if !ok || obj.Name != name {
			break
		}
		c, ok := idx.Idx.(*Const)
		if !ok {
			break
		}
		n, err := strconv.Atoi(strings.TrimSpace(c.Text))
		if err != nil || n != nextIdx {
			break
		}
		if optExprUses(a.Value, name) > 0 {
			break
		}
		elems = append(elems, a.Value)
		nextIdx++
		consumed++
	}
	if consumed == 0 {
		return nil, 0, false
	}
	return elems, consumed, true
}
