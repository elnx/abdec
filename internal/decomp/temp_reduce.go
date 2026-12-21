package decomp

import (
	"sort"
	"strings"
)

// reduceTemps removes compiler temporaries that the accumulator and register
// lowering introduce. Temporaries are names allocated by temp() ("$tN") and by
// the branch materialization in emitIfElse ("$accN").
//
// The pass is purely local: it never renames a variable, never moves an
// expression across a statement boundary, and never drops an evaluation that
// can have an effect. It runs in five linear sweeps:
//
//  1. drop self assignments and adjacent duplicate assignments;
//  2. collect load/store counts and the text of opaque (Raw) expressions;
//  3. delete temporaries that are never loaded and whose stores are all
//     non-throwing, pure values, propagating load counts so chains collapse in
//     one pass;
//  4. fold accumulator diamonds into ternaries and inline single-use values
//     that cannot throw into the immediately following statement;
//  5. rewrite stores that are still dead after 4, keeping the evaluation of
//     effectful values as statements, and propagate plain variable copies.
//
// Before the use summary is collected, liveness-based dead-store cleanup drops
// overwritten stores to temporaries and known source locals (and preserves
// effectful evaluations as statements). That can turn a multi-use temporary
// into a single-use one before tempFreshen inlines it.
func (d *dctx) reduceTemps(stmts []Stmt) []Stmt {
	if len(stmts) == 0 {
		return stmts
	}
	stmts = tempDropRedundant(stmts)
	stmts = dropDeadStores(stmts, func(name string) bool {
		if tempName(name) {
			return true
		}
		return d != nil && localName(d.decls, name)
	})
	stats := make(map[string]*tempInfo)
	var opaque strings.Builder
	tempCollect(stmts, stats, &opaque)
	raw := opaque.String()
	if dead := tempDeadTemps(stats, raw); len(dead) > 0 {
		stmts = tempDropDead(stmts, dead)
	}
	stmts = tempFreshen(stmts, stats, raw)
	stmts = fuseBoolAccDiamonds(stmts, raw)
	// tempFreshen changes which temporaries are read, so the dead-value sweep
	// recomputes the use summary instead of trusting the stale one above.
	stmts = deadValueReduce(stmts)
	return foldStringConcats(stmts)
}

// tempInfo is the use summary of one compiler temporary. A load is a read of
// the value; a store is a Let declaration or an assignment to a bare name.
// safe reports that every stored value is pure and cannot throw, which is what
// allows removing the temporary when it is never loaded.
type tempInfo struct {
	loads  int
	stores int
	safe   bool
	values []Expr
}

// tempName reports whether name is a compiler-generated temporary. Await
// result bindings ($awaitN) are included: a single-use await temporary can be
// inlined into its use without changing how often the await occurs.
func tempName(name string) bool {
	return strings.HasPrefix(name, "$t") || strings.HasPrefix(name, "$acc") ||
		strings.HasPrefix(name, "$await")
}

// tempPure reports whether evaluating e has no observable side effect. Unlike
// pureExpr it also rejects delete, which is a unary expression but mutates its
// operand.
func tempPure(e Expr) bool {
	switch x := e.(type) {
	case nil, *Const, *Var:
		return true
	case *Prop:
		return tempPure(x.Obj)
	case *Index:
		return tempPure(x.Obj) && tempPure(x.Idx)
	case *Call, *New, *Await, *Raw, *ProtocolExpr, *ObjectLit, *ArrayLit:
		return false
	case *Bin:
		return tempPure(x.L) && tempPure(x.R)
	case *Un:
		switch strings.TrimSpace(x.Op) {
		case "delete", "await", "++", "--", "yield":
			return false
		}
		return tempPure(x.X)
	case *Ternary:
		return tempPure(x.Cond) && tempPure(x.Then) && tempPure(x.Else)
	}
	return false
}

// tempSafe is tempPure with the additional guarantee that evaluation cannot
// throw: property and index reads are excluded because they can run accessors
// or fail on a null receiver, and dropping such an evaluation could change
// whether an enclosing try statement catches an exception.
func tempSafe(e Expr) bool {
	switch x := e.(type) {
	case nil, *Const, *Var:
		return true
	case *Prop, *Index, *Call, *New, *Await, *Raw, *ProtocolExpr, *ObjectLit, *ArrayLit:
		return false
	case *Bin:
		return tempSafe(x.L) && tempSafe(x.R)
	case *Un:
		switch strings.TrimSpace(x.Op) {
		case "delete", "await", "++", "--", "yield":
			return false
		}
		return tempSafe(x.X)
	case *Ternary:
		return tempSafe(x.Cond) && tempSafe(x.Then) && tempSafe(x.Else)
	}
	return false
}

// tempInfoFor returns the summary for a temporary name, creating it when
// needed.
func tempInfoFor(stats map[string]*tempInfo, name string) *tempInfo {
	if s := stats[name]; s != nil {
		return s
	}
	s := &tempInfo{safe: true}
	stats[name] = s
	return s
}

// tempCollect counts loads and stores for every temporary and appends the text
// of opaque expressions to opaque. Opaque text cannot be rewritten, so any
// temporary mentioned there is excluded from the rewrites.
func tempCollect(stmts []Stmt, stats map[string]*tempInfo, opaque *strings.Builder) {
	for _, s := range stmts {
		switch x := s.(type) {
		case *Let:
			if tempName(x.Name) {
				info := tempInfoFor(stats, x.Name)
				info.stores++
				info.safe = info.safe && tempSafe(x.Value)
				info.values = append(info.values, x.Value)
			}
			tempCollectExpr(x.Value, stats, opaque)
		case *Assign:
			if v, ok := x.Target.(*Var); ok && tempName(v.Name) {
				info := tempInfoFor(stats, v.Name)
				info.stores++
				info.safe = info.safe && tempSafe(x.Value)
				info.values = append(info.values, x.Value)
			} else {
				tempCollectExpr(x.Target, stats, opaque)
			}
			tempCollectExpr(x.Value, stats, opaque)
		case *ExprStmt:
			tempCollectExpr(x.Value, stats, opaque)
		case *Return:
			tempCollectExpr(x.Value, stats, opaque)
		case *Throw:
			tempCollectExpr(x.Value, stats, opaque)
		case *If:
			tempCollectExpr(x.Cond, stats, opaque)
			tempCollect(x.Then, stats, opaque)
			tempCollect(x.Else, stats, opaque)
		case *While:
			tempCollectExpr(x.Cond, stats, opaque)
			tempCollect(x.Body, stats, opaque)
		case *DoWhile:
			tempCollectExpr(x.Cond, stats, opaque)
			tempCollect(x.Body, stats, opaque)
		case *For:
			tempCollect(x.Init, stats, opaque)
			tempCollectExpr(x.Cond, stats, opaque)
			tempCollect(x.Post, stats, opaque)
			tempCollect(x.Body, stats, opaque)
		case *ForOf:
			tempCollectExpr(x.Iterable, stats, opaque)
			tempCollect(x.Body, stats, opaque)
		case *Switch:
			tempCollectExpr(x.Discriminant, stats, opaque)
			for i := range x.Cases {
				tempCollectExpr(x.Cases[i].Value, stats, opaque)
				tempCollect(x.Cases[i].Body, stats, opaque)
			}
		case *Try:
			tempCollect(x.Body, stats, opaque)
			for i := range x.Catches {
				tempCollect(x.Catches[i].Body, stats, opaque)
			}
			tempCollect(x.Finally, stats, opaque)
		case *RawStmt:
			opaque.WriteString(x.Text)
			opaque.WriteByte('\n')
		}
	}
}

func tempCollectExpr(e Expr, stats map[string]*tempInfo, opaque *strings.Builder) {
	switch x := e.(type) {
	case nil, *Const:
	case *Var:
		if tempName(x.Name) {
			tempInfoFor(stats, x.Name).loads++
		}
	case *Raw:
		opaque.WriteString(x.Text)
		opaque.WriteByte('\n')
	case *ProtocolExpr:
		// A typed compiler intrinsic hides its operands from the structural
		// walk just like Raw text; keep its rendered form opaque.
		opaque.WriteString(exprString(x))
		opaque.WriteByte('\n')
	case *Prop:
		tempCollectExpr(x.Obj, stats, opaque)
	case *Index:
		tempCollectExpr(x.Obj, stats, opaque)
		tempCollectExpr(x.Idx, stats, opaque)
	case *Call:
		tempCollectExpr(x.Callee, stats, opaque)
		for _, a := range x.Args {
			tempCollectExpr(a, stats, opaque)
		}
	case *New:
		tempCollectExpr(x.Callee, stats, opaque)
		for _, a := range x.Args {
			tempCollectExpr(a, stats, opaque)
		}
	case *Bin:
		tempCollectExpr(x.L, stats, opaque)
		tempCollectExpr(x.R, stats, opaque)
	case *Un:
		tempCollectExpr(x.X, stats, opaque)
	case *Ternary:
		tempCollectExpr(x.Cond, stats, opaque)
		tempCollectExpr(x.Then, stats, opaque)
		tempCollectExpr(x.Else, stats, opaque)
	case *ObjectLit:
		for _, f := range x.Fields {
			tempCollectExpr(f.Value, stats, opaque)
		}
	case *ArrayLit:
		for _, el := range x.Elems {
			tempCollectExpr(el, stats, opaque)
		}
	case *Await:
		tempCollectExpr(x.X, stats, opaque)
	case *Cast:
		tempCollectExpr(x.X, stats, opaque)
	case *Arrow:
		if x.Result != nil {
			tempCollectExpr(x.Result, stats, opaque)
		} else {
			tempCollect(x.Body, stats, opaque)
		}
	}
}

// tempDeadTemps returns the temporaries that are never loaded and whose stores
// can all be removed without losing an effect or a throw. Removing a store
// lowers the load count of the temporaries used by its value, so chains such as
// "$t0 = 1; $t1 = $t0;" collapse completely in a single propagation.
func tempDeadTemps(stats map[string]*tempInfo, raw string) map[string]bool {
	dead := make(map[string]bool)
	names := make([]string, 0, len(stats))
	for name := range stats {
		names = append(names, name)
	}
	sort.Strings(names)
	var queue []string
	for _, name := range names {
		info := stats[name]
		if info.stores == 0 || info.loads != 0 || !info.safe || mentionsIdent(raw, name) {
			continue
		}
		dead[name] = true
		queue = append(queue, name)
	}
	for len(queue) > 0 {
		name := queue[0]
		queue = queue[1:]
		for _, value := range stats[name].values {
			tempWalkVars(value, func(used string) {
				info := stats[used]
				if info == nil {
					return
				}
				info.loads--
				if info.loads > 0 || dead[used] || info.stores == 0 || !info.safe {
					return
				}
				if mentionsIdent(raw, used) {
					return
				}
				info.loads = 0
				dead[used] = true
				queue = append(queue, used)
			})
		}
	}
	return dead
}

// tempWalkVars visits every variable read in e.
func tempWalkVars(e Expr, fn func(string)) {
	switch x := e.(type) {
	case nil, *Const, *Raw:
	case *Var:
		fn(x.Name)
	case *Prop:
		tempWalkVars(x.Obj, fn)
	case *Index:
		tempWalkVars(x.Obj, fn)
		tempWalkVars(x.Idx, fn)
	case *Call:
		tempWalkVars(x.Callee, fn)
		for _, a := range x.Args {
			tempWalkVars(a, fn)
		}
	case *New:
		tempWalkVars(x.Callee, fn)
		for _, a := range x.Args {
			tempWalkVars(a, fn)
		}
	case *Bin:
		tempWalkVars(x.L, fn)
		tempWalkVars(x.R, fn)
	case *Un:
		tempWalkVars(x.X, fn)
	case *Ternary:
		tempWalkVars(x.Cond, fn)
		tempWalkVars(x.Then, fn)
		tempWalkVars(x.Else, fn)
	case *ObjectLit:
		for _, f := range x.Fields {
			tempWalkVars(f.Value, fn)
		}
	case *ArrayLit:
		for _, el := range x.Elems {
			tempWalkVars(el, fn)
		}
	case *Await:
		tempWalkVars(x.X, fn)
	case *Cast:
		tempWalkVars(x.X, fn)
	case *ProtocolExpr:
		tempWalkVars(x.Target, fn)
	case *Arrow:
		arrowWalkExprs(x, func(inner Expr) {
			if v, ok := inner.(*Var); ok {
				fn(v.Name)
			}
		})
	}
}

// tempDropDead removes every store of the given temporaries. Only names whose
// stores are all safe reach this point, so dropping them cannot lose an effect.
func tempDropDead(stmts []Stmt, dead map[string]bool) []Stmt {
	out := stmts[:0]
	for _, s := range stmts {
		switch x := s.(type) {
		case *Let:
			if tempName(x.Name) && dead[x.Name] {
				continue
			}
		case *Assign:
			if v, ok := x.Target.(*Var); ok && tempName(v.Name) && dead[v.Name] {
				continue
			}
		case *If:
			x.Then = tempDropDead(x.Then, dead)
			x.Else = tempDropDead(x.Else, dead)
		case *While:
			x.Body = tempDropDead(x.Body, dead)
		case *DoWhile:
			x.Body = tempDropDead(x.Body, dead)
		case *For:
			x.Init = tempDropDead(x.Init, dead)
			x.Post = tempDropDead(x.Post, dead)
			x.Body = tempDropDead(x.Body, dead)
		case *ForOf:
			x.Body = tempDropDead(x.Body, dead)
		case *Switch:
			for i := range x.Cases {
				x.Cases[i].Body = tempDropDead(x.Cases[i].Body, dead)
			}
		case *Try:
			x.Body = tempDropDead(x.Body, dead)
			for i := range x.Catches {
				x.Catches[i].Body = tempDropDead(x.Catches[i].Body, dead)
			}
			x.Finally = tempDropDead(x.Finally, dead)
		}
		out = append(out, s)
	}
	return out
}

// tempFreshen folds accumulator diamonds and inlines single-use pure
// initializers, bottom-up so nested statement lists are simplified before
// their parent list.
func tempFreshen(stmts []Stmt, stats map[string]*tempInfo, raw string) []Stmt {
	for _, s := range stmts {
		switch x := s.(type) {
		case *If:
			x.Then = tempFreshen(x.Then, stats, raw)
			x.Else = tempFreshen(x.Else, stats, raw)
		case *While:
			x.Body = tempFreshen(x.Body, stats, raw)
		case *DoWhile:
			x.Body = tempFreshen(x.Body, stats, raw)
		case *For:
			x.Init = tempFreshen(x.Init, stats, raw)
			x.Post = tempFreshen(x.Post, stats, raw)
			x.Body = tempFreshen(x.Body, stats, raw)
		case *ForOf:
			x.Body = tempFreshen(x.Body, stats, raw)
		case *Switch:
			for i := range x.Cases {
				x.Cases[i].Body = tempFreshen(x.Cases[i].Body, stats, raw)
			}
		case *Try:
			x.Body = tempFreshen(x.Body, stats, raw)
			for i := range x.Catches {
				x.Catches[i].Body = tempFreshen(x.Catches[i].Body, stats, raw)
			}
			x.Finally = tempFreshen(x.Finally, stats, raw)
		}
	}
	for i := 0; i < len(stmts); {
		if next, ok := tempFoldDiamond(stmts, i, stats, raw); ok {
			stmts = next
			continue
		}
		if next, ok := tempInline(stmts, i, stats, raw); ok {
			stmts = next
			continue
		}
		if tempInlineAccCond(stmts, i, stats, raw) {
			continue
		}
		if next, ok := tempDropDecl(stmts, i, stats, raw); ok {
			stmts = next
			continue
		}
		i++
	}
	return stmts
}

// tempInline inlines a single-use initializer into the immediately following
// statement. Pure values can move freely. Effectful or potentially throwing
// values (calls, property/index reads, allocations, awaits) are only moved
// when their unique use is evaluated before any other expression that could
// observe order or throw, and only into unconditional value positions.
func tempInline(stmts []Stmt, i int, stats map[string]*tempInfo, raw string) ([]Stmt, bool) {
	if i+1 >= len(stmts) {
		return stmts, false
	}
	l, ok := stmts[i].(*Let)
	if !ok || l.Value == nil || !tempName(l.Name) ||
		!tempInlineValueAllowed(l.Value) {
		return stmts, false
	}
	info := stats[l.Name]
	if info == nil || info.loads != 1 || info.stores != 1 || mentionsIdent(raw, l.Name) {
		return stmts, false
	}
	j := i + 1
	for ; j < len(stmts); j++ {
		if optStmtUses(stmts[j], l.Name) > 0 {
			break
		}
		if !tempTransparentStmt(stmts[j], l.Value) {
			break
		}
	}
	if j >= len(stmts) {
		return stmts, false
	}
	// Crossing inert statements is only allowed for values that neither call
	// nor await, so their evaluation cannot observe or alter those statements.
	// Comments are truly inert and can always be crossed.
	if j > i+1 && !movableTempExpr(l.Value) {
		for k := i + 1; k < j; k++ {
			if _, ok := stmts[k].(*Comment); !ok {
				return stmts, false
			}
		}
	}
	next := stmts[j]
	var expr Expr
	switch x := next.(type) {
	case *Let:
		if x.Name == l.Name {
			return stmts, false
		}
		expr = x.Value
	case *Assign:
		if !tempInlineInertAssignTarget(x.Target) {
			return stmts, false
		}
		expr = x.Value
	case *ExprStmt:
		expr = x.Value
	case *Return:
		expr = x.Value
	case *Throw:
		expr = x.Value
	case *If:
		expr = x.Cond
	default:
		return stmts, false
	}
	if expr == nil || countUsesInExpr(expr, l.Name) != 1 || conditionalUse(expr, l.Name) {
		return stmts, false
	}
	literalSafe := tempDeadLiteralSafe(l.Value)
	if !tempSafe(l.Value) && !literalSafe {
		found, clean := tempInlineScanExpr(expr, l.Name)
		if !found || !clean {
			return stmts, false
		}
		// Moving a property/index value directly into a call callee binds the
		// property's receiver (`obj.m()`), unlike the detached `$t()` call.
		if isPropOrIndex(l.Value) && tempInlineDirectCallee(expr, l.Name) {
			return stmts, false
		}
	}
	if literalSafe && tempInlineDirectCallee(expr, l.Name) {
		return stmts, false
	}
	if literalSafe {
		if x, ok := next.(*ExprStmt); ok {
			if v, ok := x.Value.(*Var); ok && v.Name == l.Name {
				return stmts, false
			}
		}
	}
	stmts[j] = substStmt(next, l.Name, l.Value)
	info.loads, info.stores = 0, 0
	return append(stmts[:i], stmts[i+1:]...), true
}

// tempTransparentStmt reports whether s can be crossed when moving value down
// the same statement list: it is a comment or a pure local declaration /
// variable assignment that neither observes nor writes any variable value
// reads. Property/call/control-flow statements are barriers.
func tempTransparentStmt(s Stmt, value Expr) bool {
	reads := map[string]bool{}
	tempWalkVars(value, func(name string) { reads[name] = true })
	switch x := s.(type) {
	case *Comment:
		return true
	case *Let:
		if reads[x.Name] {
			return false
		}
		if x.Value == nil {
			return true
		}
		return tempSafe(x.Value)
	case *Assign:
		v, ok := x.Target.(*Var)
		if !ok || reads[v.Name] || x.Value == nil {
			return false
		}
		return tempSafe(x.Value)
	}
	return false
}

// tempInlineInertAssignTarget reports whether evaluating the assignment target
// before the moved value cannot observe order or throw. A bare variable target
// is never evaluated; a property target is safe when its base is a simple
// variable or constant read. Computed indexes and nested property targets can
// convert keys or invoke accessors and stay conservative.
func tempInlineInertAssignTarget(target Expr) bool {
	switch x := target.(type) {
	case *Var:
		return true
	case *Prop:
		switch x.Obj.(type) {
		case *Var, *Const:
			return true
		}
	}
	return false
}

// tempInlineValueAllowed excludes opaque raw forms that cannot be safely
// moved into another statement's syntax.
func tempInlineValueAllowed(e Expr) bool {
	switch e.(type) {
	case *Raw, *ProtocolExpr:
		return false
	}
	return true
}

func isPropOrIndex(e Expr) bool {
	switch e.(type) {
	case *Prop, *Index:
		return true
	}
	return false
}

// tempInlineDirectCallee reports whether name is used as the direct callee of
// a call anywhere in e.
func tempInlineDirectCallee(e Expr, name string) bool {
	switch x := e.(type) {
	case *Call:
		if v, ok := x.Callee.(*Var); ok && v.Name == name {
			return true
		}
		if tempInlineDirectCallee(x.Callee, name) {
			return true
		}
		for _, a := range x.Args {
			if tempInlineDirectCallee(a, name) {
				return true
			}
		}
	case *New:
		if tempInlineDirectCallee(x.Callee, name) {
			return true
		}
		for _, a := range x.Args {
			if tempInlineDirectCallee(a, name) {
				return true
			}
		}
	case *Prop:
		return tempInlineDirectCallee(x.Obj, name)
	case *Index:
		return tempInlineDirectCallee(x.Obj, name) || tempInlineDirectCallee(x.Idx, name)
	case *Bin:
		return tempInlineDirectCallee(x.L, name) || tempInlineDirectCallee(x.R, name)
	case *Un:
		return tempInlineDirectCallee(x.X, name)
	case *Cast:
		return tempInlineDirectCallee(x.X, name)
	case *Ternary:
		return tempInlineDirectCallee(x.Cond, name) ||
			tempInlineDirectCallee(x.Then, name) || tempInlineDirectCallee(x.Else, name)
	case *ObjectLit:
		for _, f := range x.Fields {
			if tempInlineDirectCallee(f.Value, name) {
				return true
			}
		}
	case *ArrayLit:
		for _, el := range x.Elems {
			if tempInlineDirectCallee(el, name) {
				return true
			}
		}
	case *Await:
		return tempInlineDirectCallee(x.X, name)
	}
	return false
}

// tempInlineScanExpr walks e in evaluation order and reports whether it reads
// name and whether every expression evaluated before that read is inert (a
// constant or variable read that cannot throw or have side effects). It is the
// strict ordering check used when moving an effectful value into e.
func tempInlineScanExpr(e Expr, name string) (found, clean bool) {
	switch x := e.(type) {
	case nil:
		return false, true
	case *Const:
		return false, true
	case *Var:
		if x.Name == name {
			return true, true
		}
		return false, true
	case *Prop:
		if f, c := tempInlineScanExpr(x.Obj, name); f {
			return true, c
		} else if !c {
			return false, false
		}
		return false, false
	case *Index:
		if f, c := tempInlineScanExpr(x.Obj, name); f {
			return true, c
		} else if !c {
			return false, false
		}
		f, c := tempInlineScanExpr(x.Idx, name)
		if f {
			return true, c
		}
		return false, false
	case *Call:
		if f, c := tempInlineScanExpr(x.Callee, name); f {
			return true, c
		} else if !c {
			return false, false
		}
		for _, a := range x.Args {
			if f, c := tempInlineScanExpr(a, name); f {
				return true, c
			} else if !c {
				return false, false
			}
		}
		return false, false
	case *New:
		if f, c := tempInlineScanExpr(x.Callee, name); f {
			return true, c
		} else if !c {
			return false, false
		}
		for _, a := range x.Args {
			if f, c := tempInlineScanExpr(a, name); f {
				return true, c
			} else if !c {
				return false, false
			}
		}
		return false, false
	case *Bin:
		if f, c := tempInlineScanExpr(x.L, name); f {
			return true, c
		} else if !c {
			return false, false
		}
		if f, c := tempInlineScanExpr(x.R, name); f {
			return true, c
		}
		return false, false
	case *Un:
		if f, c := tempInlineScanExpr(x.X, name); f {
			return true, c
		}
		return false, false
	case *Cast:
		if f, c := tempInlineScanExpr(x.X, name); f {
			return true, c
		}
		return false, false
	case *Ternary:
		if f, c := tempInlineScanExpr(x.Cond, name); f {
			return true, c
		}
		return false, false
	case *Await:
		if f, c := tempInlineScanExpr(x.X, name); f {
			return true, c
		}
		return false, false
	case *ObjectLit:
		for _, f := range x.Fields {
			if found, ok := tempInlineScanExpr(f.Value, name); found {
				return true, ok
			} else if !ok {
				return false, false
			}
		}
		return false, true
	case *ArrayLit:
		for i, el := range x.Elems {
			if i < len(x.Spread) && x.Spread[i] {
				if countUsesInExpr(el, name) > 0 {
					return true, true
				}
				return false, false
			}
			if found, ok := tempInlineScanExpr(el, name); found {
				return true, ok
			} else if !ok {
				return false, false
			}
		}
		return false, true
	case *Arrow:
		// Creating an arrow does not evaluate its body; it is inert unless
		// the body uses name, which conditionalUse already rejects.
		return false, true
	}
	return false, false
}

// tempInlineAccCond replaces the accumulator read in the condition of the
// statement following its definition. The declaration is kept because any
// remaining readers still bind the value; only the condition reference goes
// away. Like tempInline it refuses property and index reads, because the
// declaration keeps the original evaluation and the condition would read the
// accessor a second time. This is restricted to accumulators so register
// temporaries keep the single-use rule.
func tempInlineAccCond(stmts []Stmt, i int, stats map[string]*tempInfo, raw string) bool {
	if i+1 >= len(stmts) {
		return false
	}
	l, ok := stmts[i].(*Let)
	if !ok || l.Value == nil || !strings.HasPrefix(l.Name, "$acc") || !tempSafe(l.Value) {
		return false
	}
	info := stats[l.Name]
	if info == nil || info.loads <= 1 || mentionsIdent(raw, l.Name) {
		return false
	}
	if countUsesInExpr(l.Value, l.Name) > 0 {
		return false
	}
	cond, ok := stmts[i+1].(*If)
	if !ok || cond.Cond == nil {
		return false
	}
	if countUsesInExpr(cond.Cond, l.Name) != 1 || conditionalUse(cond.Cond, l.Name) {
		return false
	}
	cond.Cond = substExpr(cond.Cond, l.Name, l.Value)
	info.loads--
	return true
}

// tempFoldDiamond folds the accumulator shape
//
//	let $acc = e;
//	if (cond) { $acc = a; } else { $acc = b; }
//
// into "$acc = cond ? a : b". Both branches must only assign the accumulator,
// so the ternary evaluates exactly the same conditional value. The condition
// is reused when it is the stored expression itself or a read of the
// accumulator; an unrelated condition is only accepted when the stored value
// cannot throw, because folding drops it.
func tempFoldDiamond(stmts []Stmt, i int, stats map[string]*tempInfo, raw string) ([]Stmt, bool) {
	if i+1 >= len(stmts) {
		return stmts, false
	}
	l, ok := stmts[i].(*Let)
	if !ok || !strings.HasPrefix(l.Name, "$acc") {
		return stmts, false
	}
	if l.Value != nil && !tempSafe(l.Value) {
		return stmts, false
	}
	info := stats[l.Name]
	if info == nil || mentionsIdent(raw, l.Name) {
		return stmts, false
	}
	if l.Value != nil && countUsesInExpr(l.Value, l.Name) > 0 {
		return stmts, false
	}
	cond, ok := stmts[i+1].(*If)
	if !ok || cond.Cond == nil {
		return stmts, false
	}
	oneArm := len(cond.Else) == 0
	wantStores := 3
	if oneArm {
		wantStores = 2
	}
	if info.stores != wantStores {
		// The pattern accounts for exactly the declaration and the branch
		// assignments. Any other store may need the declaration to survive.
		return stmts, false
	}
	var ternCond Expr
	if l.Value == nil {
		if countUsesInExpr(cond.Cond, l.Name) > 0 {
			return stmts, false
		}
		ternCond = cond.Cond
	} else if v, ok := cond.Cond.(*Var); ok && v.Name == l.Name {
		ternCond = l.Value
	} else if exprEqual(cond.Cond, l.Value) {
		ternCond = l.Value
	} else if tempSafe(l.Value) && tempPure(cond.Cond) && countUsesInExpr(cond.Cond, l.Name) == 0 {
		ternCond = cond.Cond
	} else {
		return stmts, false
	}
	thenVal, ok := tempSoleAccAssign(cond.Then, l.Name)
	if !ok {
		return stmts, false
	}
	var elseVal Expr
	if oneArm {
		if l.Value != nil {
			elseVal = l.Value
		} else {
			elseVal = undefinedExpr()
		}
	} else {
		elseVal, ok = tempSoleAccAssign(cond.Else, l.Name)
		if !ok {
			return stmts, false
		}
	}
	if countUsesInExpr(thenVal, l.Name) > 0 || countUsesInExpr(elseVal, l.Name) > 0 {
		return stmts, false
	}
	if exprEqual(thenVal, elseVal) {
		if !tempSafe(ternCond) {
			return stmts, false
		}
		if info.loads == 0 {
			if tempSafe(thenVal) {
				info.loads, info.stores = 0, 0
				return append(stmts[:i], stmts[i+2:]...), true
			}
			info.stores = 1
			stmts[i] = tempStore(l.Name, l.Decl, thenVal)
			return append(stmts[:i+1], stmts[i+2:]...), true
		}
		info.stores = 1
		stmts[i] = tempStore(l.Name, l.Decl, thenVal)
		return append(stmts[:i+1], stmts[i+2:]...), true
	}
	tern := &Ternary{Cond: ternCond, Then: thenVal, Else: elseVal}
	if info.loads == 0 {
		// The accumulator is never read. Keep the conditional evaluation only
		// when one of the values can have an effect.
		if tempSafe(tern) {
			info.loads, info.stores = 0, 0
			return append(stmts[:i], stmts[i+2:]...), true
		}
		info.stores = 1
		stmts[i] = tempStore(l.Name, l.Decl, tern)
		return append(stmts[:i+1], stmts[i+2:]...), true
	}
	info.stores = 1
	stmts[i] = tempStore(l.Name, l.Decl, tern)
	return append(stmts[:i+1], stmts[i+2:]...), true
}

// tempStore renders a folded value as the same kind of statement the
// accumulator definition used: a declaration or an assignment.
func tempStore(name string, decl bool, value Expr) Stmt {
	if decl {
		return &Let{Name: name, Value: value, Decl: true}
	}
	return &Assign{Target: varExpr(name), Value: value}
}

// tempSoleAccAssign accepts a branch that only assigns the accumulator.
func tempSoleAccAssign(stmts []Stmt, name string) (Expr, bool) {
	if len(stmts) != 1 {
		return nil, false
	}
	a, ok := stmts[0].(*Assign)
	if !ok {
		return nil, false
	}
	v, ok := a.Target.(*Var)
	if !ok || v.Name != name {
		return nil, false
	}
	return a.Value, true
}

// tempDropDecl removes a temporary declaration that is never loaded and has a
// safe value. Dead stores for the same name were already removed by
// tempDropDead; this is the fallback for declarations that became dead after
// inlining.
func tempDropDecl(stmts []Stmt, i int, stats map[string]*tempInfo, raw string) ([]Stmt, bool) {
	l, ok := stmts[i].(*Let)
	if !ok || !tempName(l.Name) {
		return stmts, false
	}
	info := stats[l.Name]
	if info == nil || info.loads != 0 || info.stores != 1 || mentionsIdent(raw, l.Name) {
		return stmts, false
	}
	if l.Value != nil && !tempSafe(l.Value) {
		return stmts, false
	}
	info.stores = 0
	return append(stmts[:i], stmts[i+1:]...), true
}

// tempDropRedundant removes self assignments and duplicate stores that the
// lowering emits but that cannot be observed.
func tempDropRedundant(stmts []Stmt) []Stmt {
	out := stmts[:0]
	for i := 0; i < len(stmts); i++ {
		s := stmts[i]
		switch x := s.(type) {
		case *If:
			x.Then = tempDropRedundant(x.Then)
			x.Else = tempDropRedundant(x.Else)
		case *While:
			x.Body = tempDropRedundant(x.Body)
		case *DoWhile:
			x.Body = tempDropRedundant(x.Body)
		case *For:
			x.Init = tempDropRedundant(x.Init)
			x.Post = tempDropRedundant(x.Post)
			x.Body = tempDropRedundant(x.Body)
		case *ForOf:
			x.Body = tempDropRedundant(x.Body)
		case *Switch:
			for j := range x.Cases {
				x.Cases[j].Body = tempDropRedundant(x.Cases[j].Body)
			}
		case *Try:
			x.Body = tempDropRedundant(x.Body)
			for j := range x.Catches {
				x.Catches[j].Body = tempDropRedundant(x.Catches[j].Body)
			}
			x.Finally = tempDropRedundant(x.Finally)
		case *Assign:
			target, ok := x.Target.(*Var)
			if !ok {
				break
			}
			if v, ok := x.Value.(*Var); ok && v.Name == target.Name {
				// x = x; neither side is evaluated.
				continue
			}
		}
		if i+1 < len(stmts) {
			if v, ok := stmts[i+1].(*Assign); ok && tempDuplicateStore(s, v) {
				i++
			}
		}
		out = append(out, s)
	}
	return out
}

// tempDuplicateStore reports whether the assignment b repeats the value that a
// already stored, when b can be dropped without losing an effect. Only bare
// variable targets are considered: property stores run setters. A value that
// reads its own target is not a duplicate, because the first store may have
// changed the operand.
func tempDuplicateStore(a Stmt, b *Assign) bool {
	target, ok := b.Target.(*Var)
	if !ok || !tempSafe(b.Value) || countUsesInExpr(b.Value, target.Name) > 0 {
		return false
	}
	switch x := a.(type) {
	case *Let:
		if x.Name != target.Name || x.Value == nil || !tempSafe(x.Value) {
			return false
		}
		return exprEqual(x.Value, b.Value)
	case *Assign:
		t, ok := x.Target.(*Var)
		if !ok || t.Name != target.Name || !tempSafe(x.Value) {
			return false
		}
		return exprEqual(x.Value, b.Value)
	}
	return false
}

// exprEqual reports whether two expressions are structurally identical.
func exprEqual(a, b Expr) bool {
	switch x := a.(type) {
	case nil:
		return b == nil
	case *Const:
		y, ok := b.(*Const)
		return ok && x.Text == y.Text
	case *Raw:
		y, ok := b.(*Raw)
		return ok && x.Text == y.Text
	case *ProtocolExpr:
		y, ok := b.(*ProtocolExpr)
		return ok && exprString(x) == exprString(y)
	case *Var:
		y, ok := b.(*Var)
		return ok && x.Name == y.Name
	case *Prop:
		y, ok := b.(*Prop)
		return ok && x.Name == y.Name && exprEqual(x.Obj, y.Obj)
	case *Index:
		y, ok := b.(*Index)
		return ok && exprEqual(x.Obj, y.Obj) && exprEqual(x.Idx, y.Idx)
	case *Call:
		y, ok := b.(*Call)
		return ok && exprEqual(x.Callee, y.Callee) && tempExprsEqual(x.Args, y.Args)
	case *New:
		y, ok := b.(*New)
		return ok && exprEqual(x.Callee, y.Callee) && tempExprsEqual(x.Args, y.Args)
	case *Bin:
		y, ok := b.(*Bin)
		return ok && x.Op == y.Op && exprEqual(x.L, y.L) && exprEqual(x.R, y.R)
	case *Un:
		y, ok := b.(*Un)
		return ok && x.Op == y.Op && exprEqual(x.X, y.X)
	case *Ternary:
		y, ok := b.(*Ternary)
		return ok && exprEqual(x.Cond, y.Cond) && exprEqual(x.Then, y.Then) && exprEqual(x.Else, y.Else)
	case *ObjectLit:
		y, ok := b.(*ObjectLit)
		if !ok || len(x.Fields) != len(y.Fields) {
			return false
		}
		for i := range x.Fields {
			if x.Fields[i].Key != y.Fields[i].Key || !exprEqual(x.Fields[i].Value, y.Fields[i].Value) {
				return false
			}
		}
		return true
	case *ArrayLit:
		y, ok := b.(*ArrayLit)
		if !ok || !tempExprsEqual(x.Elems, y.Elems) || len(x.Spread) != len(y.Spread) {
			return false
		}
		for i := range x.Spread {
			if x.Spread[i] != y.Spread[i] {
				return false
			}
		}
		return true
	case *Await:
		y, ok := b.(*Await)
		return ok && exprEqual(x.X, y.X)
	case *Arrow:
		y, ok := b.(*Arrow)
		if !ok || x.Async != y.Async || len(x.Params) != len(y.Params) {
			return false
		}
		for i := range x.Params {
			if x.Params[i] != y.Params[i] {
				return false
			}
		}
		if !exprEqual(x.Result, y.Result) || len(x.Body) != len(y.Body) {
			return false
		}
		for i := range x.Body {
			if x.Body[i] != y.Body[i] {
				return false
			}
		}
		return true
	}
	return false
}

func tempExprsEqual(a, b []Expr) bool {
	if len(a) != len(b) {
		return false
	}
	for i := range a {
		if !exprEqual(a[i], b[i]) {
			return false
		}
	}
	return true
}
