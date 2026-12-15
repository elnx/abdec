package decomp

import "strings"

// foldObjectLiteralStores folds an object literal creation followed by
// straight-line property stores back into the literal:
//
//	let $t = { a: null, b: 0 };
//	$t.a = value;
//	$t.b = other;
//
// becomes
//
//	let $t = { a: value, b: other };
//
// Only compiler temporaries are rewritten, and only consecutive stores whose
// target is a static property of the same temporary. A read or escape of the
// temporary, a dynamic key, a duplicate store whose earlier value may have an
// effect, or a store that would reorder observable values stops the run. Values
// that may have a side effect, throw, or read an accessor are ordered: their
// final field position must increase in store order so the literal evaluates
// them in the same order as the original assignments.
func foldObjectLiteralStores(stmts []Stmt) []Stmt {
	if len(stmts) == 0 {
		return stmts
	}
	foldObjectLiteralChildren(stmts)
	out := stmts[:0]
	for i := 0; i < len(stmts); {
		l, ok := stmts[i].(*Let)
		if !ok || l.Value == nil || l.Name == "" || !tempName(l.Name) {
			out = append(out, stmts[i])
			i++
			continue
		}
		lit, ok := l.Value.(*ObjectLit)
		if !ok || optExprUses(lit, l.Name) > 0 {
			out = append(out, stmts[i])
			i++
			continue
		}
		fields, stores, ok := foldObjectLiteralRun(lit, l.Name, stmts[i+1:])
		if !ok || stores == 0 {
			out = append(out, stmts[i])
			i++
			continue
		}
		l.Value = &ObjectLit{Fields: fields}
		out = append(out, stmts[i])
		i += 1 + stores
	}
	return out
}

// foldObjectLiteralChildren recursively folds nested statement lists. Folding
// never crosses a statement boundary, a loop, a branch arm, or a try region.
func foldObjectLiteralChildren(stmts []Stmt) {
	for _, s := range stmts {
		switch x := s.(type) {
		case *If:
			x.Then = foldObjectLiteralStores(x.Then)
			x.Else = foldObjectLiteralStores(x.Else)
		case *While:
			x.Body = foldObjectLiteralStores(x.Body)
		case *DoWhile:
			x.Body = foldObjectLiteralStores(x.Body)
		case *For:
			x.Init = foldObjectLiteralStores(x.Init)
			x.Post = foldObjectLiteralStores(x.Post)
			x.Body = foldObjectLiteralStores(x.Body)
		case *ForOf:
			x.Body = foldObjectLiteralStores(x.Body)
		case *Switch:
			for i := range x.Cases {
				x.Cases[i].Body = foldObjectLiteralStores(x.Cases[i].Body)
			}
		case *Try:
			x.Body = foldObjectLiteralStores(x.Body)
			for i := range x.Catches {
				x.Catches[i].Body = foldObjectLiteralStores(x.Catches[i].Body)
			}
			x.Finally = foldObjectLiteralStores(x.Finally)
		}
	}
}

// foldObjectLiteralRun folds the longest safe prefix of direct property stores
// following lit. It returns the updated field list and the number of absorbed
// statements.
func foldObjectLiteralRun(lit *ObjectLit, name string, rest []Stmt) ([]ObjectField, int, bool) {
	fields := make([]ObjectField, len(lit.Fields))
	copy(fields, lit.Fields)
	fieldPos := make(map[string]int, len(fields))
	for i, f := range fields {
		if f.Key == "__proto__" {
			return nil, 0, false
		}
		if _, dup := fieldPos[f.Key]; dup {
			// Duplicate static keys make replacement order ambiguous; leave
			// the literal untouched rather than guessing which one wins.
			return nil, 0, false
		}
		fieldPos[f.Key] = i
	}
	// lastUnsafePos tracks the last literal position assigned a value whose
	// evaluation can be observed. New stores may not place another unsafe
	// value before it, or the object literal would evaluate them out of order.
	lastUnsafePos := -1
	consumed := 0
	for _, s := range rest {
		a, ok := s.(*Assign)
		if !ok {
			break
		}
		prop, ok := a.Target.(*Prop)
		if !ok || prop.Name == "" || prop.Name == "__proto__" {
			break
		}
		obj, ok := prop.Obj.(*Var)
		if !ok || obj.Name != name {
			break
		}
		if a.Value == nil || optExprUses(a.Value, name) > 0 {
			break
		}
		unsafe := !objLitReorderSafe(a.Value)
		if pos, exists := fieldPos[prop.Name]; exists {
			old := fields[pos].Value
			// Replacing a field evaluates the new value at the old position.
			// That is only safe when the dropped old value has no observable
			// evaluation and the new order matches the store order for
			// observable values.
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
			fields = append(fields, ObjectField{Key: prop.Name, Value: a.Value})
			fieldPos[prop.Name] = pos
			if unsafe {
				lastUnsafePos = pos
			}
		}
		consumed++
	}
	if consumed == 0 {
		return nil, 0, false
	}
	return fields, consumed, true
}

// objLitReorderSafe reports whether evaluating e can be moved relative to
// other field values without changing observable behavior. Property/index
// reads may run accessors or throw; calls, allocations with observable field
// values, conversions and raw text are excluded.
func objLitReorderSafe(e Expr) bool {
	switch x := e.(type) {
	case nil, *Const, *Var:
		return true
	case *Bin:
		if x.Op == "in" || x.Op == "instanceof" {
			return false
		}
		return objLitReorderSafe(x.L) && objLitReorderSafe(x.R)
	case *Un:
		switch strings.TrimSpace(x.Op) {
		case "delete", "await", "++", "--", "yield":
			return false
		}
		return objLitReorderSafe(x.X)
	case *Ternary:
		return objLitReorderSafe(x.Cond) && objLitReorderSafe(x.Then) && objLitReorderSafe(x.Else)
	case *Cast:
		return objLitReorderSafe(x.X)
	case *ObjectLit:
		for _, f := range x.Fields {
			if !objLitReorderSafe(f.Value) {
				return false
			}
		}
		return true
	case *ArrayLit:
		for _, el := range x.Elems {
			if !objLitReorderSafe(el) {
				return false
			}
		}
		return true
	}
	return false
}
