package decomp

import "strings"

// cleanup performs a conservative single-use inlining pass. Calls are only
// moved into the immediately following statement, which preserves evaluation
// order. Pure values can also be folded into later statements.
//
// Use counts and opaque raw text cover the whole method, not just the current
// statement list: the emitter can leave a register writeback or loop update in
// an enclosing list that still reads a declaration emitted inside a nested
// block. Removing or inlining that declaration locally would leave the outer
// read unresolved.
func cleanup(stmts []Stmt) []Stmt {
	if len(stmts) == 0 {
		return stmts
	}
	uses := map[string]int{}
	for _, s := range stmts {
		collectUses(s, uses)
	}
	raw := cleanupOpaqueText(stmts)
	return foldStringConcats(cleanupList(stmts, uses, raw))
}

// cleanupList performs the cleanup rewrites for one statement list while
// updating the method-wide use counts for every removed or inlined binding.
func cleanupList(stmts []Stmt, uses map[string]int, raw string) []Stmt {
	for i := range stmts {
		switch s := stmts[i].(type) {
		case *If:
			s.Then = cleanupList(s.Then, uses, raw)
			s.Else = cleanupList(s.Else, uses, raw)
		case *While:
			s.Body = cleanupList(s.Body, uses, raw)
		case *DoWhile:
			s.Body = cleanupList(s.Body, uses, raw)
		case *For:
			s.Init = cleanupList(s.Init, uses, raw)
			s.Post = cleanupList(s.Post, uses, raw)
			s.Body = cleanupList(s.Body, uses, raw)
		case *ForOf:
			s.Body = cleanupList(s.Body, uses, raw)
		case *Switch:
			for i := range s.Cases {
				s.Cases[i].Body = cleanupList(s.Cases[i].Body, uses, raw)
			}
		case *Try:
			s.Body = cleanupList(s.Body, uses, raw)
			for i := range s.Catches {
				s.Catches[i].Body = cleanupList(s.Catches[i].Body, uses, raw)
			}
			s.Finally = cleanupList(s.Finally, uses, raw)
		}
	}
	for i := 0; i+1 < len(stmts); {
		l, ok := stmts[i].(*Let)
		if !ok || l.Value == nil || !strings.HasPrefix(l.Name, "$t") {
			i++
			continue
		}
		if strings.Contains(raw, l.Name) || countUsesInExpr(l.Value, l.Name) > 0 {
			i++
			continue
		}
		next := stmts[i+1]
		total := uses[l.Name]
		okInline := false
		switch n := next.(type) {
		case *Assign:
			// Never substitute into the assignment target: a let-bound value
			// is not a valid lvalue, and an object literal target would render
			// as a block statement.
			okInline = total == 1 && countUsesInExpr(n.Target, l.Name) == 0 &&
				countUsesInExpr(n.Value, l.Name) == 1 && !conditionalUse(n.Value, l.Name)
		case *ExprStmt:
			okInline = total == 1 && countUses(n, l.Name) == 1 && !conditionalUse(n.Value, l.Name)
		case *Return:
			okInline = total == 1 && countUses(n, l.Name) == 1 && !conditionalUse(n.Value, l.Name)
		case *Let:
			okInline = total == 1 && countUses(n, l.Name) == 1 && !conditionalUse(n.Value, l.Name)
		case *If:
			// Only the condition itself is evaluated exactly once. A temp used
			// in a short-circuit operand would make the inlined expression
			// conditional.
			okInline = total == 1 && countUsesInCond(n.Cond, l.Name) == 1 &&
				!conditionalUse(n.Cond, l.Name)
		}
		if !okInline {
			i++
			continue
		}
		used := countUses(next, l.Name)
		stmts[i+1] = substStmt(next, l.Name, l.Value)
		uses[l.Name] -= used
		if uses[l.Name] <= 0 {
			delete(uses, l.Name)
		}
		stmts = append(stmts[:i], stmts[i+1:]...)
		// Retry the same position: a chain let t0 = f(); let t1 = t0;
		// return t1; should collapse completely.
		if i > 0 {
			i--
		}
	}
	// Drop unused locals introduced for branch/loop materialization.
	for i := 0; i < len(stmts); {
		l, ok := stmts[i].(*Let)
		if !ok || l.Name == "" || strings.HasPrefix(l.Name, "$") {
			i++
			continue
		}
		if uses[l.Name] == 0 && !strings.Contains(raw, l.Name) &&
			(l.Value == nil || pureExpr(l.Value)) {
			removeExprUses(l.Value, uses)
			delete(uses, l.Name)
			stmts = append(stmts[:i], stmts[i+1:]...)
			continue
		}
		i++
	}
	// Drop pure temporaries that ended up unused.
	for i := 0; i < len(stmts); {
		l, ok := stmts[i].(*Let)
		if !ok || !strings.HasPrefix(l.Name, "$t") || l.Value == nil || !pureExpr(l.Value) {
			i++
			continue
		}
		if uses[l.Name] == 0 && !strings.Contains(raw, l.Name) {
			removeExprUses(l.Value, uses)
			delete(uses, l.Name)
			stmts = append(stmts[:i], stmts[i+1:]...)
			continue
		}
		i++
	}
	return stmts
}

// cleanupOpaqueText collects the text of opaque raw statements and raw
// expressions. Their operands cannot be rewritten, so any name mentioned in
// them must keep its declaration.
func cleanupOpaqueText(stmts []Stmt) string {
	var b strings.Builder
	walkBody(stmts, func(e Expr) {
		switch x := e.(type) {
		case *Raw:
			b.WriteString(x.Text)
			b.WriteByte('\n')
		case *ProtocolExpr:
			b.WriteString(exprString(x))
			b.WriteByte('\n')
		}
	}, func(text string) {
		b.WriteString(text)
		b.WriteByte('\n')
	})
	if raw := rawText(stmts); raw != "" {
		// rawText covers RawStmt nested in lists that walkBody also reaches;
		// writing it once more only makes the check more conservative.
		b.WriteString(raw)
	}
	return b.String()
}

// removeExprUses subtracts the variable reads in e from the use counts. It is
// used when a pure dead binding is dropped so declarations it referenced can
// collapse in the same pass.
func removeExprUses(e Expr, out map[string]int) {
	if e == nil {
		return
	}
	tmp := map[string]int{}
	addUses(e, tmp)
	for name, n := range tmp {
		if v := out[name] - n; v > 0 {
			out[name] = v
		} else {
			delete(out, name)
		}
	}
}

// rawText concatenates the verbatim text of every RawStmt in the list.
func rawText(stmts []Stmt) string {
	var b strings.Builder
	var walk func([]Stmt)
	walk = func(list []Stmt) {
		for _, s := range list {
			switch x := s.(type) {
			case *RawStmt:
				b.WriteString(x.Text)
				b.WriteByte('\n')
			case *If:
				walk(x.Then)
				walk(x.Else)
			case *While:
				walk(x.Body)
			case *DoWhile:
				walk(x.Body)
			case *For:
				walk(x.Init)
				walk(x.Post)
				walk(x.Body)
			case *ForOf:
				walk(x.Body)
			case *Switch:
				for _, c := range x.Cases {
					walk(c.Body)
				}
			case *Try:
				walk(x.Body)
				for _, c := range x.Catches {
					walk(c.Body)
				}
				walk(x.Finally)
			}
		}
	}
	walk(stmts)
	return b.String()
}

// conditionalUse reports whether name is used in a position that is only
// evaluated for some values of an enclosing expression: the right-hand side of
// &&, || or ??, or a ternary arm. Inlining a call there would make the call
// conditional.
func conditionalUse(e Expr, name string) bool {
	switch x := e.(type) {
	case nil:
		return false
	case *Var:
		return false
	case *Prop:
		return conditionalUse(x.Obj, name)
	case *Index:
		return conditionalUse(x.Obj, name) || conditionalUse(x.Idx, name)
	case *Call:
		if conditionalUse(x.Callee, name) {
			return true
		}
		for _, a := range x.Args {
			if conditionalUse(a, name) {
				return true
			}
		}
	case *New:
		if conditionalUse(x.Callee, name) {
			return true
		}
		for _, a := range x.Args {
			if conditionalUse(a, name) {
				return true
			}
		}
	case *Bin:
		if conditionalUse(x.L, name) {
			return true
		}
		if x.Op == "&&" || x.Op == "||" || x.Op == "??" {
			return countUsesInExpr(x.R, name) > 0
		}
		return conditionalUse(x.R, name)
	case *Un:
		return conditionalUse(x.X, name)
	case *Ternary:
		if conditionalUse(x.Cond, name) {
			return true
		}
		return countUsesInExpr(x.Then, name) > 0 || countUsesInExpr(x.Else, name) > 0
	case *ObjectLit:
		for _, f := range x.Fields {
			if conditionalUse(f.Value, name) {
				return true
			}
		}
	case *ArrayLit:
		for _, el := range x.Elems {
			if conditionalUse(el, name) {
				return true
			}
		}
	case *Await:
		return conditionalUse(x.X, name)
	case *Cast:
		return conditionalUse(x.X, name)
	case *ProtocolExpr:
		return conditionalUse(x.Target, name)
	case *Arrow:
		// The arrow body runs later, so moving an effectful value into any
		// reference there would delay evaluation.
		if arrowCountUses(x, name) > 0 {
			return true
		}
	}
	return false
}

func collectUses(s Stmt, out map[string]int) {
	switch x := s.(type) {
	case *Let:
		addUses(x.Value, out)
	case *Assign:
		addUses(x.Target, out)
		addUses(x.Value, out)
	case *ExprStmt:
		addUses(x.Value, out)
	case *Return:
		addUses(x.Value, out)
	case *If:
		addUses(x.Cond, out)
		for _, st := range x.Then {
			collectUses(st, out)
		}
		for _, st := range x.Else {
			collectUses(st, out)
		}
	case *While:
		addUses(x.Cond, out)
		for _, st := range x.Body {
			collectUses(st, out)
		}
	case *DoWhile:
		addUses(x.Cond, out)
		for _, st := range x.Body {
			collectUses(st, out)
		}
	case *For:
		for _, st := range x.Init {
			collectUses(st, out)
		}
		addUses(x.Cond, out)
		for _, st := range x.Post {
			collectUses(st, out)
		}
		for _, st := range x.Body {
			collectUses(st, out)
		}
	case *ForOf:
		addUses(x.Iterable, out)
		for _, st := range x.Body {
			collectUses(st, out)
		}
	case *Switch:
		addUses(x.Discriminant, out)
		for _, c := range x.Cases {
			addUses(c.Value, out)
			for _, st := range c.Body {
				collectUses(st, out)
			}
		}
	case *Throw:
		addUses(x.Value, out)
	case *Try:
		for _, st := range x.Body {
			collectUses(st, out)
		}
		for _, c := range x.Catches {
			for _, st := range c.Body {
				collectUses(st, out)
			}
		}
		for _, st := range x.Finally {
			collectUses(st, out)
		}
	}
}

// collectReadUses records only variable reads in s, unlike collectUses which
// also counts assignment targets as references. Compiler temporaries are
// written by materialization assignments as well as read, so rewrite passes
// need read counts to decide whether a declaration is still observable.
func collectReadUses(s Stmt, out map[string]int) {
	switch x := s.(type) {
	case *Let:
		addUses(x.Value, out)
	case *Assign:
		if _, bare := x.Target.(*Var); !bare {
			addUses(x.Target, out)
		}
		addUses(x.Value, out)
	case *ExprStmt:
		addUses(x.Value, out)
	case *Return:
		addUses(x.Value, out)
	case *If:
		addUses(x.Cond, out)
		for _, st := range x.Then {
			collectReadUses(st, out)
		}
		for _, st := range x.Else {
			collectReadUses(st, out)
		}
	case *While:
		addUses(x.Cond, out)
		for _, st := range x.Body {
			collectReadUses(st, out)
		}
	case *DoWhile:
		addUses(x.Cond, out)
		for _, st := range x.Body {
			collectReadUses(st, out)
		}
	case *For:
		for _, st := range x.Init {
			collectReadUses(st, out)
		}
		addUses(x.Cond, out)
		for _, st := range x.Post {
			collectReadUses(st, out)
		}
		for _, st := range x.Body {
			collectReadUses(st, out)
		}
	case *ForOf:
		addUses(x.Iterable, out)
		for _, st := range x.Body {
			collectReadUses(st, out)
		}
	case *Switch:
		addUses(x.Discriminant, out)
		for _, c := range x.Cases {
			addUses(c.Value, out)
			for _, st := range c.Body {
				collectReadUses(st, out)
			}
		}
	case *Throw:
		addUses(x.Value, out)
	case *Try:
		for _, st := range x.Body {
			collectReadUses(st, out)
		}
		for _, c := range x.Catches {
			for _, st := range c.Body {
				collectReadUses(st, out)
			}
		}
		for _, st := range x.Finally {
			collectReadUses(st, out)
		}
	}
}

func addUses(e Expr, out map[string]int) {
	switch x := e.(type) {
	case *Var:
		out[x.Name]++
	case *Prop:
		addUses(x.Obj, out)
	case *Index:
		addUses(x.Obj, out)
		addUses(x.Idx, out)
	case *Call:
		addUses(x.Callee, out)
		for _, a := range x.Args {
			addUses(a, out)
		}
	case *New:
		addUses(x.Callee, out)
		for _, a := range x.Args {
			addUses(a, out)
		}
	case *Bin:
		addUses(x.L, out)
		addUses(x.R, out)
	case *Un:
		addUses(x.X, out)
	case *Ternary:
		addUses(x.Cond, out)
		addUses(x.Then, out)
		addUses(x.Else, out)
	case *ObjectLit:
		for _, f := range x.Fields {
			addUses(f.Value, out)
		}
	case *ArrayLit:
		for _, el := range x.Elems {
			addUses(el, out)
		}
	case *Await:
		addUses(x.X, out)
	case *Cast:
		addUses(x.X, out)
	case *ProtocolExpr:
		addUses(x.Target, out)
	case *Arrow:
		arrowWalkExprs(x, func(inner Expr) {
			if v, ok := inner.(*Var); ok {
				out[v.Name]++
			}
		})
	}
}

func countUses(s Stmt, name string) int {
	switch x := s.(type) {
	case *Let:
		return countUsesInExpr(x.Value, name)
	case *Assign:
		return countUsesInExpr(x.Target, name) + countUsesInExpr(x.Value, name)
	case *ExprStmt:
		return countUsesInExpr(x.Value, name)
	case *Return:
		return countUsesInExpr(x.Value, name)
	case *If:
		n := countUsesInExpr(x.Cond, name)
		for _, st := range x.Then {
			n += countUses(st, name)
		}
		for _, st := range x.Else {
			n += countUses(st, name)
		}
		return n
	case *While:
		n := countUsesInExpr(x.Cond, name)
		for _, st := range x.Body {
			n += countUses(st, name)
		}
		return n
	case *DoWhile:
		n := countUsesInExpr(x.Cond, name)
		for _, st := range x.Body {
			n += countUses(st, name)
		}
		return n
	case *For:
		n := countUsesInExpr(x.Cond, name)
		for _, st := range x.Init {
			n += countUses(st, name)
		}
		for _, st := range x.Post {
			n += countUses(st, name)
		}
		for _, st := range x.Body {
			n += countUses(st, name)
		}
		return n
	case *ForOf:
		n := countUsesInExpr(x.Iterable, name)
		for _, st := range x.Body {
			n += countUses(st, name)
		}
		return n
	case *Switch:
		n := countUsesInExpr(x.Discriminant, name)
		for _, c := range x.Cases {
			n += countUsesInExpr(c.Value, name)
			for _, st := range c.Body {
				n += countUses(st, name)
			}
		}
		return n
	case *Throw:
		return countUsesInExpr(x.Value, name)
	case *Try:
		n := 0
		for _, st := range x.Body {
			n += countUses(st, name)
		}
		for _, c := range x.Catches {
			for _, st := range c.Body {
				n += countUses(st, name)
			}
		}
		for _, st := range x.Finally {
			n += countUses(st, name)
		}
		return n
	}
	return 0
}

func countUsesInCond(e Expr, name string) int { return countUsesInExpr(e, name) }

func countUsesInExpr(e Expr, name string) int {
	switch x := e.(type) {
	case nil:
		return 0
	case *Var:
		if x.Name == name {
			return 1
		}
	case *Prop:
		return countUsesInExpr(x.Obj, name)
	case *Index:
		return countUsesInExpr(x.Obj, name) + countUsesInExpr(x.Idx, name)
	case *Call:
		n := countUsesInExpr(x.Callee, name)
		for _, a := range x.Args {
			n += countUsesInExpr(a, name)
		}
		return n
	case *New:
		n := countUsesInExpr(x.Callee, name)
		for _, a := range x.Args {
			n += countUsesInExpr(a, name)
		}
		return n
	case *Bin:
		return countUsesInExpr(x.L, name) + countUsesInExpr(x.R, name)
	case *Un:
		return countUsesInExpr(x.X, name)
	case *Ternary:
		return countUsesInExpr(x.Cond, name) + countUsesInExpr(x.Then, name) + countUsesInExpr(x.Else, name)
	case *ObjectLit:
		n := 0
		for _, f := range x.Fields {
			n += countUsesInExpr(f.Value, name)
		}
		return n
	case *ArrayLit:
		n := 0
		for _, el := range x.Elems {
			n += countUsesInExpr(el, name)
		}
		return n
	case *Await:
		return countUsesInExpr(x.X, name)
	case *Cast:
		return countUsesInExpr(x.X, name)
	case *ProtocolExpr:
		return countUsesInExpr(x.Target, name)
	case *Arrow:
		return arrowCountUses(x, name)
	}
	return 0
}

func substStmt(s Stmt, name string, repl Expr) Stmt {
	switch x := s.(type) {
	case *Let:
		x.Value = substExpr(x.Value, name, repl)
	case *Assign:
		x.Target = substExpr(x.Target, name, repl)
		x.Value = substExpr(x.Value, name, repl)
	case *ExprStmt:
		x.Value = substExpr(x.Value, name, repl)
	case *Return:
		x.Value = substExpr(x.Value, name, repl)
	case *If:
		x.Cond = substExpr(x.Cond, name, repl)
		for i := range x.Then {
			x.Then[i] = substStmt(x.Then[i], name, repl)
		}
		for i := range x.Else {
			x.Else[i] = substStmt(x.Else[i], name, repl)
		}
	case *While:
		x.Cond = substExpr(x.Cond, name, repl)
		for i := range x.Body {
			x.Body[i] = substStmt(x.Body[i], name, repl)
		}
	case *DoWhile:
		x.Cond = substExpr(x.Cond, name, repl)
		for i := range x.Body {
			x.Body[i] = substStmt(x.Body[i], name, repl)
		}
	case *For:
		x.Cond = substExpr(x.Cond, name, repl)
		for i := range x.Init {
			x.Init[i] = substStmt(x.Init[i], name, repl)
		}
		for i := range x.Post {
			x.Post[i] = substStmt(x.Post[i], name, repl)
		}
		for i := range x.Body {
			x.Body[i] = substStmt(x.Body[i], name, repl)
		}
	case *ForOf:
		x.Iterable = substExpr(x.Iterable, name, repl)
		for i := range x.Body {
			x.Body[i] = substStmt(x.Body[i], name, repl)
		}
	case *Switch:
		x.Discriminant = substExpr(x.Discriminant, name, repl)
		for i := range x.Cases {
			x.Cases[i].Value = substExpr(x.Cases[i].Value, name, repl)
			for j := range x.Cases[i].Body {
				x.Cases[i].Body[j] = substStmt(x.Cases[i].Body[j], name, repl)
			}
		}
	case *Throw:
		x.Value = substExpr(x.Value, name, repl)
	case *Label, *Goto:
		// Control-flow markers carry no expressions to rewrite.
	case *Try:
		for i := range x.Body {
			x.Body[i] = substStmt(x.Body[i], name, repl)
		}
		for i := range x.Catches {
			for j := range x.Catches[i].Body {
				x.Catches[i].Body[j] = substStmt(x.Catches[i].Body[j], name, repl)
			}
		}
		for i := range x.Finally {
			x.Finally[i] = substStmt(x.Finally[i], name, repl)
		}
	}
	return s
}

func substExpr(e Expr, name string, repl Expr) Expr {
	switch x := e.(type) {
	case nil:
		return nil
	case *Var:
		if x.Name == name {
			return repl
		}
	case *Prop:
		x.Obj = substExpr(x.Obj, name, repl)
	case *Index:
		x.Obj = substExpr(x.Obj, name, repl)
		x.Idx = substExpr(x.Idx, name, repl)
	case *Call:
		x.Callee = substExpr(x.Callee, name, repl)
		for i := range x.Args {
			x.Args[i] = substExpr(x.Args[i], name, repl)
		}
	case *New:
		x.Callee = substExpr(x.Callee, name, repl)
		for i := range x.Args {
			x.Args[i] = substExpr(x.Args[i], name, repl)
		}
	case *Bin:
		x.L = substExpr(x.L, name, repl)
		x.R = substExpr(x.R, name, repl)
	case *Un:
		x.X = substExpr(x.X, name, repl)
	case *Ternary:
		x.Cond = substExpr(x.Cond, name, repl)
		x.Then = substExpr(x.Then, name, repl)
		x.Else = substExpr(x.Else, name, repl)
	case *ObjectLit:
		for i := range x.Fields {
			x.Fields[i].Value = substExpr(x.Fields[i].Value, name, repl)
		}
	case *ArrayLit:
		for i := range x.Elems {
			x.Elems[i] = substExpr(x.Elems[i], name, repl)
		}
	case *Await:
		x.X = substExpr(x.X, name, repl)
	case *Cast:
		x.X = substExpr(x.X, name, repl)
	case *ProtocolExpr:
		x.Target = substExpr(x.Target, name, repl)
	case *Arrow:
		if arrowBoundNames(x)[name] {
			return e
		}
		cp := *x
		if x.Result != nil {
			cp.Result = substExpr(x.Result, name, repl)
		} else {
			cp.Body = make([]Stmt, len(x.Body))
			for i, s := range x.Body {
				cp.Body[i] = substStmt(s, name, repl)
			}
		}
		return &cp
	}
	return e
}

func pureExpr(e Expr) bool {
	switch x := e.(type) {
	case nil, *Const, *Var:
		return true
	case *Prop:
		return pureExpr(x.Obj)
	case *Index:
		return pureExpr(x.Obj) && pureExpr(x.Idx)
	case *Call, *New, *Await:
		return false
	case *Bin:
		return pureExpr(x.L) && pureExpr(x.R)
	case *Un:
		return pureExpr(x.X)
	case *Ternary:
		return pureExpr(x.Cond) && pureExpr(x.Then) && pureExpr(x.Else)
	case *ObjectLit, *ArrayLit:
		// Identity-bearing; never inline or drop, references may be mutated.
		return false
	}
	return false
}

// foldCompilerConditions rewrites provably constant branch conditions and
// removes the compiler's hole/pending-exception completion guards. These
// checks compare the compiler hole sentinel (lowered to undefined) with itself
// or with a temporary explicitly staged to undefined; they are dead when the
// branch only rethrows that sentinel and can be removed without changing
// observable behavior.
func foldCompilerConditions(stmts []Stmt) []Stmt {
	if len(stmts) == 0 {
		return stmts
	}
	out := make([]Stmt, 0, len(stmts))
	for i := range stmts {
		s := stmts[i]
		switch x := s.(type) {
		case *If:
			x.Then = foldCompilerConditions(x.Then)
			x.Else = foldCompilerConditions(x.Else)
			if isCompilerPendingThrow(x) {
				continue
			}
			if i > 0 && isCompilerPendingThrowAfter(stmts[i-1], x) {
				continue
			}
			out = append(out, x)
		case *While:
			x.Body = foldCompilerConditions(x.Body)
			out = append(out, x)
		case *DoWhile:
			x.Body = foldCompilerConditions(x.Body)
			out = append(out, x)
		case *For:
			x.Init = foldCompilerConditions(x.Init)
			x.Post = foldCompilerConditions(x.Post)
			x.Body = foldCompilerConditions(x.Body)
			out = append(out, x)
		case *ForOf:
			x.Body = foldCompilerConditions(x.Body)
			out = append(out, x)
		case *Switch:
			for j := range x.Cases {
				x.Cases[j].Body = foldCompilerConditions(x.Cases[j].Body)
			}
			out = append(out, x)
		case *Try:
			x.Body = foldCompilerConditions(x.Body)
			for j := range x.Catches {
				x.Catches[j].Body = foldCompilerConditions(x.Catches[j].Body)
			}
			x.Finally = foldCompilerConditions(x.Finally)
			out = append(out, x)
		default:
			out = append(out, s)
		}
	}
	return out
}

func isUndefinedLiteral(e Expr) bool {
	c, ok := e.(*Const)
	return ok && c.Text == "undefined"
}

// isCompilerPendingThrow matches: if (undefined != undefined) throw undefined;
// and the single-variable spelling produced when the pending sentinel was
// materialized as a local.
func isCompilerPendingThrow(x *If) bool {
	if x == nil || len(x.Else) != 0 || len(x.Then) != 1 {
		return false
	}
	th, ok := x.Then[0].(*Throw)
	if !ok || th.Value == nil {
		return false
	}
	b, ok := x.Cond.(*Bin)
	if !ok || (b.Op != "!=" && b.Op != "!==") {
		return false
	}
	if isUndefinedLiteral(b.L) && isUndefinedLiteral(b.R) {
		return isUndefinedLiteral(th.Value) || th.Value == nil
	}
	return false
}

// isCompilerPendingThrowAfter matches the staged guard:
//
//	v = undefined;
//	if (undefined != v) throw v;
//
// where prev assigns the same undefined sentinel the guard rethrows.
func isCompilerPendingThrowAfter(prev Stmt, x *If) bool {
	if x == nil || len(x.Else) != 0 || len(x.Then) != 1 {
		return false
	}
	th, ok := x.Then[0].(*Throw)
	if !ok || th.Value == nil {
		return false
	}
	b, ok := x.Cond.(*Bin)
	if !ok || (b.Op != "!=" && b.Op != "!==") {
		return false
	}
	var guard string
	switch v := th.Value.(type) {
	case *Var:
		guard = v.Name
	default:
		return false
	}
	var name string
	var val Expr
	switch a := prev.(type) {
	case *Let:
		name, val = a.Name, a.Value
	case *Assign:
		if v, ok := a.Target.(*Var); ok {
			name, val = v.Name, a.Value
		}
	}
	if name == "" || name != guard || !isUndefinedLiteral(val) {
		return false
	}
	lv, lok := b.L.(*Var)
	rv, rok := b.R.(*Var)
	if lok && lv.Name == name && isUndefinedLiteral(b.R) {
		return true
	}
	if rok && rv.Name == name && isUndefinedLiteral(b.L) {
		return true
	}
	return false
}
