package decomp

// This file makes escaping local declarations explicit at method entry.
//
// The emitters materialize a register at its first store, which can sit inside
// a branch, a loop body or a handler. ArkTS `let` is block scoped, so a later
// read of that name outside the block neither sees the stored value nor, when
// no outer declaration exists, resolves at all. The pass hoists one
// declaration to method entry and rewrites the declaring `Let` into an
// assignment. The value expression stays where it was emitted, so conditional
// evaluation and effect order are unchanged; only the binding becomes
// method-scoped.
//
// The analysis follows the emitted statement order and is conservative:
//   - a declaration escapes when its name is read after the declaring list in
//     an enclosing list, in a later sibling of that list (the else branch of an
//     if, a later switch clause, a catch/finally handler), or by raw text that
//     may mention it;
//   - loop bodies additionally treat condition and post expressions as later,
//     because a body block is not visible there;
//   - `for` initializer declarations keep their header scope, so reads in the
//     condition, body or post do not force a hoist.
//
// Reads that occur only before a declaration are not fixed: the pass never
// moves a binding backwards past its first possible definition. The same holds
// for loop bindings (`for (const x of ...)`), which cannot be hoisted without
// rewriting the loop.

import (
	"slices"
	"strings"
)

// escapedLet collects the hoist metadata for one escaping name.
type escapedLet struct {
	typ      string
	conflict bool
}

// scopeCheck is the state of one hoisting pass.
// readSet tracks only declaration names that appear as reads. It allocates its
// map lazily so empty branch contexts share one zero value without a map.
type readSet struct {
	m map[string]bool
}

func (r *readSet) add(name string) {
	if name == "" {
		return
	}
	if r.m == nil {
		r.m = map[string]bool{}
	}
	r.m[name] = true
}

func (r readSet) has(name string) bool {
	return r.m != nil && r.m[name]
}

type scopeCheck struct {
	// decls holds every `let` declaration name in the method. Raw text is
	// matched against it, so only names a hoist could be about are tracked.
	decls map[string]bool
	// predeclared names are already declared before the body by the caller
	// (renderer entry declarations, arguments). They are never hoisted or
	// rewritten: the existing declaration already makes later reads legal.
	predeclared map[string]bool
	// esc maps an escaping name to the hoist metadata.
	esc map[string]*escapedLet
	// nodes records the exact declarations to turn into assignments. A name
	// can also be declared in a block where it does not escape, so rewrites
	// are keyed by node rather than by name.
	nodes map[*Let]bool
}

// hoistEscapingLets returns stmts with every declaration that is read outside
// its lexical block made explicit at method entry. Each such nested `let`
// becomes an assignment; one `let` declaration is prepended per escaping name
// unless the name is already declared by a direct method-level `let` or by
// predeclared.
//
// predeclared may be nil. It lists names the caller declares before stmts
// (arguments and renderer-provided locals); those names are left untouched.
// The pass preserves every statement and never moves a value expression, so a
// branch-local initializer still only runs when the branch runs.
func hoistEscapingLets(stmts []Stmt, predeclared map[string]bool) []Stmt {
	if len(stmts) == 0 {
		return stmts
	}
	names := make(map[string]bool)
	forEachStmt(stmts, func(s Stmt) {
		if l, ok := s.(*Let); ok && l.Decl && l.Name != "" {
			names[l.Name] = true
		}
	})
	// Repair reads of compiler temporaries whose declaration was removed
	// earlier (for example a for-of setup binding dropped by recovery). A
	// stale copy has no definition and cannot be resolved; a real definition
	// without a declaration gets a method-level declaration.
	declared := make(map[string]bool, len(names)+len(predeclared))
	for name := range names {
		declared[name] = true
	}
	for name := range predeclared {
		declared[name] = true
	}
	stmts, extra := repairUndeclaredTemps(stmts, declared)
	if len(names) == 0 {
		return prependTempDecls(stmts, extra)
	}
	// A direct method-level `let` already covers later reads; hoisting another
	// declaration with the same name would declare it twice in one scope.
	top := make(map[string]bool)
	for _, s := range stmts {
		if l, ok := s.(*Let); ok && l.Decl && l.Name != "" {
			top[l.Name] = true
		}
	}
	c := &scopeCheck{
		decls:       names,
		predeclared: predeclared,
		esc:         make(map[string]*escapedLet),
		nodes:       make(map[*Let]bool),
	}
	c.scanList(stmts, readSet{})
	if len(c.esc) == 0 {
		return prependTempDecls(stmts, extra)
	}
	c.splitEscapingForInit(stmts)
	var prefix []Stmt
	seen := make(map[string]bool, len(c.esc))
	forEachStmt(stmts, func(s Stmt) {
		l, ok := s.(*Let)
		if !ok || !l.Decl || l.Name == "" || !c.nodes[l] {
			return
		}
		name := l.Name
		if seen[name] || top[name] {
			return
		}
		e := c.esc[name]
		if e == nil {
			// A forced for-header declaration whose name the caller already
			// declares before the body needs no hoist.
			return
		}
		seen[name] = true
		typ := e.typ
		if e.conflict {
			// Two escaping declarations of the same name disagree on the
			// recovered type; a bare declaration is the only safe common one.
			typ = ""
		}
		var val Expr
		if strings.HasPrefix(name, "$lex") {
			// Hoisted lexical cells live in a VM environment frame whose
			// untouched slots read as undefined; emit the equivalent initial
			// value instead of leaving a dangling uninitialized declaration.
			val = undefinedExpr()
		}
		prefix = append(prefix, &Let{Name: name, Type: typ, Value: val, Decl: true})
	})
	forEachStmt(stmts, func(s Stmt) {
		if l, ok := s.(*Let); ok && c.nodes[l] {
			l.Decl = false
			l.Type = ""
		}
	})
	if len(extra) > 0 {
		decls := make([]Stmt, 0, len(extra))
		for _, name := range extra {
			decls = append(decls, &Let{Name: name, Decl: true})
		}
		prefix = append(decls, prefix...)
	}
	if len(prefix) == 0 {
		return stmts
	}
	return append(prefix, stmts...)
}

// prependTempDecls prepends bare declarations for repaired temporaries.
func prependTempDecls(stmts []Stmt, extra []string) []Stmt {
	if len(extra) == 0 {
		return stmts
	}
	decls := make([]Stmt, 0, len(extra)+len(stmts))
	for _, name := range extra {
		decls = append(decls, &Let{Name: name, Decl: true})
	}
	return append(decls, stmts...)
}

// repairUndeclaredTemps drops stale compiler-temporary writebacks whose name
// has neither a declaration nor a definition anywhere in the method. For
// remaining undefined temporaries it returns sorted names to declare at method
// entry, so every emitted temporary read resolves in scope.
func repairUndeclaredTemps(stmts []Stmt, declared map[string]bool) ([]Stmt, []string) {
	if len(stmts) == 0 {
		return stmts, nil
	}
	defined := map[string]bool{}
	forEachStmt(stmts, func(s Stmt) {
		switch x := s.(type) {
		case *Let:
			if tempName(x.Name) && !declared[x.Name] {
				defined[x.Name] = true
			}
		case *Assign:
			if v, ok := x.Target.(*Var); ok && tempName(v.Name) && !declared[v.Name] {
				defined[v.Name] = true
			}
		}
	})
	uses := map[string]int{}
	for _, s := range stmts {
		collectUses(s, uses)
	}
	stale := map[string]bool{}
	for name := range uses {
		if tempName(name) && !declared[name] && !defined[name] {
			stale[name] = true
		}
	}
	if len(stale) > 0 {
		stmts = pruneStaleTempStmts(stmts, stale, declared)
	}
	extra := map[string]bool{}
	for name := range defined {
		extra[name] = true
	}
	if len(stale) > 0 {
		remaining := map[string]int{}
		for _, s := range stmts {
			collectUses(s, remaining)
		}
		for name := range stale {
			if remaining[name] > 0 {
				extra[name] = true
			}
		}
		for _, tok := range identTokens(cleanupOpaqueText(stmts)) {
			if stale[tok] {
				extra[tok] = true
			}
		}
	}
	if len(extra) == 0 {
		return stmts, nil
	}
	out := make([]string, 0, len(extra))
	for name := range extra {
		out = append(out, name)
	}
	slices.Sort(out)
	return stmts, out
}

// pruneStaleTempStmts removes side-effect-free statements that only copy or
// evaluate an undefined compiler temporary. Evaluation of a bare variable has
// no effect, and the source program had no such user statement; the writes are
// register materialization left over after the temporary was removed.
func pruneStaleTempStmts(stmts []Stmt, stale, declared map[string]bool) []Stmt {
	out := stmts[:0]
	for _, s := range stmts {
		switch x := s.(type) {
		case *If:
			x.Then = pruneStaleTempStmts(x.Then, stale, declared)
			x.Else = pruneStaleTempStmts(x.Else, stale, declared)
		case *While:
			x.Body = pruneStaleTempStmts(x.Body, stale, declared)
		case *DoWhile:
			x.Body = pruneStaleTempStmts(x.Body, stale, declared)
		case *For:
			x.Init = pruneStaleTempStmts(x.Init, stale, declared)
			x.Post = pruneStaleTempStmts(x.Post, stale, declared)
			x.Body = pruneStaleTempStmts(x.Body, stale, declared)
		case *ForOf:
			x.Body = pruneStaleTempStmts(x.Body, stale, declared)
		case *Switch:
			for i := range x.Cases {
				x.Cases[i].Body = pruneStaleTempStmts(x.Cases[i].Body, stale, declared)
			}
		case *Try:
			x.Body = pruneStaleTempStmts(x.Body, stale, declared)
			for i := range x.Catches {
				x.Catches[i].Body = pruneStaleTempStmts(x.Catches[i].Body, stale, declared)
			}
			x.Finally = pruneStaleTempStmts(x.Finally, stale, declared)
		}
		drop := false
		switch x := s.(type) {
		case *Assign:
			if tv, ok := x.Target.(*Var); ok {
				if v, ok := x.Value.(*Var); ok && stale[v.Name] &&
					(declared[tv.Name] || stale[tv.Name]) {
					drop = true
				}
			}
		case *ExprStmt:
			if v, ok := x.Value.(*Var); ok && stale[v.Name] {
				drop = true
			}
		}
		if !drop {
			out = append(out, s)
		}
	}
	return out
}

// splitEscapingForInit handles a for header that mixes declarations with the
// assignments produced by the rewrite. writeInlineStmts joins the clauses with
// commas, so after one declaration becomes an expression the remaining `let`
// clauses would be invalid or would shadow the hoisted name. Every declaration
// in such a header is hoisted and turned into an assignment instead.
func (c *scopeCheck) splitEscapingForInit(stmts []Stmt) {
	forEachStmt(stmts, func(s Stmt) {
		f, ok := s.(*For)
		if !ok {
			return
		}
		split := false
		for _, init := range f.Init {
			if l, ok := init.(*Let); ok && c.nodes[l] {
				split = true
				break
			}
		}
		if !split {
			return
		}
		for _, init := range f.Init {
			l, ok := init.(*Let)
			if !ok || !l.Decl || l.Name == "" {
				continue
			}
			c.nodes[l] = true
			if !c.predeclared[l.Name] {
				c.noteHoist(l)
			}
		}
	})
}

// scanList marks declarations in list whose name is read after list. outside
// holds the names read after the list in the enclosing context; later is the
// same set extended with reads of the following siblings in list.
func (c *scopeCheck) scanList(list []Stmt, outside readSet) {
	if len(list) == 0 {
		return
	}
	later := c.cloneReads(outside)
	for _, s := range slices.Backward(list) {
		if l, ok := s.(*Let); ok {
			// A read later in the same list is in scope: the declaration only
			// escapes to the enclosing context.
			if l.Decl && l.Name != "" && outside.has(l.Name) {
				c.markEscaping(l)
			}
		} else {
			c.scanNested(s, later)
		}
		c.addStmtReads(s, &later)
	}
}

// markEscaping records l as a declaration to hoist. Names the caller already
// declares before the body need no rewrite.
func (c *scopeCheck) markEscaping(l *Let) {
	if c.predeclared[l.Name] {
		return
	}
	c.nodes[l] = true
	c.noteHoist(l)
}

// noteHoist records the declaration metadata for name. The first non-empty
// type wins; conflicting types leave the hoisted declaration untyped.
func (c *scopeCheck) noteHoist(l *Let) {
	e := c.esc[l.Name]
	if e == nil {
		c.esc[l.Name] = &escapedLet{typ: l.Type}
		return
	}
	if l.Type == "" {
		return
	}
	if e.typ == "" {
		e.typ = l.Type
	} else if e.typ != l.Type {
		e.conflict = true
	}
}

// scanNested scans the child statement lists of s. later holds the names read
// after s in its own list; a child block does not see those, so they are part
// of its outside context.
func (c *scopeCheck) scanNested(s Stmt, later readSet) {
	switch x := s.(type) {
	case *If:
		thenOut := later
		if len(x.Else) > 0 {
			// The else branch is a later sibling, so its reads are outside the
			// then block. Reads in the then branch stay untouched for the else
			// block: they precede the declaration.
			thenOut = c.mergeReads(later, c.readsOfStmts(x.Else))
		}
		c.scanList(x.Then, thenOut)
		c.scanList(x.Else, later)
	case *While:
		// The condition runs again after every iteration, outside the body
		// block.
		c.scanList(x.Body, c.mergeReads(later, c.readsOfExpr(x.Cond)))
	case *DoWhile:
		c.scanList(x.Body, c.mergeReads(later, c.readsOfExpr(x.Cond)))
	case *For:
		// A declaration in the initializer is visible in the condition, body
		// and post clause, so only reads after the loop make it escape.
		c.scanList(x.Init, later)
		c.scanList(x.Post, later)
		bodyOut := c.mergeReads(later, c.readsOfExpr(x.Cond), c.readsOfStmts(x.Post))
		c.scanList(x.Body, bodyOut)
	case *ForOf:
		// The loop variable is its own binding and cannot be hoisted.
		c.scanList(x.Body, later)
	case *Switch:
		for i := range x.Cases {
			out := c.cloneReads(later)
			for j := i + 1; j < len(x.Cases); j++ {
				c.addExprReads(x.Cases[j].Value, &out)
				c.addStmtsReads(x.Cases[j].Body, &out)
			}
			c.scanList(x.Cases[i].Body, out)
		}
	case *Try:
		// Handlers and the finally block run after the try body.
		finally := c.readsOfStmts(x.Finally)
		catches := readSet{}
		for i := range x.Catches {
			c.addStmtsReads(x.Catches[i].Body, &catches)
		}
		c.scanList(x.Body, c.mergeReads(later, catches, finally))
		for i := range x.Catches {
			out := c.cloneReads(later)
			for j := i + 1; j < len(x.Catches); j++ {
				c.addStmtsReads(x.Catches[j].Body, &out)
			}
			c.addReads(&out, finally)
			c.scanList(x.Catches[i].Body, out)
		}
		c.scanList(x.Finally, later)
	}
}

// addStmtsReads adds every name read in list to out.
func (c *scopeCheck) addStmtsReads(list []Stmt, out *readSet) {
	for _, s := range list {
		c.addStmtReads(s, out)
	}
}

// addStmtReads adds every name read in s to out. Declaration names are not
// reads; raw statements and raw expressions are matched against the method's
// declaration names, because their text may mention any of them.
func (c *scopeCheck) addStmtReads(s Stmt, out *readSet) {
	switch x := s.(type) {
	case *Let:
		c.addExprReads(x.Value, out)
	case *Assign:
		c.addExprReads(x.Target, out)
		c.addExprReads(x.Value, out)
	case *ExprStmt:
		c.addExprReads(x.Value, out)
	case *Return:
		c.addExprReads(x.Value, out)
	case *Throw:
		c.addExprReads(x.Value, out)
	case *If:
		c.addExprReads(x.Cond, out)
		c.addStmtsReads(x.Then, out)
		c.addStmtsReads(x.Else, out)
	case *While:
		c.addExprReads(x.Cond, out)
		c.addStmtsReads(x.Body, out)
	case *DoWhile:
		c.addExprReads(x.Cond, out)
		c.addStmtsReads(x.Body, out)
	case *For:
		c.addExprReads(x.Cond, out)
		c.addStmtsReads(x.Init, out)
		c.addStmtsReads(x.Post, out)
		c.addStmtsReads(x.Body, out)
	case *ForOf:
		c.addExprReads(x.Iterable, out)
		c.addStmtsReads(x.Body, out)
	case *Switch:
		c.addExprReads(x.Discriminant, out)
		for _, cl := range x.Cases {
			c.addExprReads(cl.Value, out)
			c.addStmtsReads(cl.Body, out)
		}
	case *Try:
		c.addStmtsReads(x.Body, out)
		for _, cl := range x.Catches {
			c.addStmtsReads(cl.Body, out)
		}
		c.addStmtsReads(x.Finally, out)
	case *RawStmt:
		c.addRawReads(x.Text, out)
	}
}

func (c *scopeCheck) addExprVar(x Expr, out *readSet) {
	switch v := x.(type) {
	case *Var:
		if c.decls[v.Name] {
			out.add(v.Name)
		}
	case *Raw:
		c.addRawReads(v.Text, out)
	}
}

// addExprReads adds every declared name read in e to out.
func (c *scopeCheck) addExprReads(e Expr, out *readSet) {
	if e == nil {
		return
	}
	forOfWalkExpr(e, func(x Expr) {
		c.addExprVar(x, out)
	})
	// walkBody also reaches arrow bodies (forOfWalkExpr treats them as opaque).
	walkBody([]Stmt{&ExprStmt{Value: e}}, func(x Expr) {
		c.addExprVar(x, out)
	}, nil)
}

// addRawReads treats raw text as a mention of every declared name it contains
// as a whole identifier. Raw statements and expressions are emitted verbatim,
// so a name in one cannot be assumed unused.
func (c *scopeCheck) addRawReads(text string, out *readSet) {
	for name := range c.decls {
		if mentionsIdent(text, name) {
			out.add(name)
		}
	}
}

func (c *scopeCheck) readsOfStmts(list []Stmt) readSet {
	if len(list) == 0 {
		return readSet{}
	}
	var out readSet
	c.addStmtsReads(list, &out)
	return out
}

func (c *scopeCheck) readsOfExpr(e Expr) readSet {
	if e == nil {
		return readSet{}
	}
	var out readSet
	c.addExprReads(e, &out)
	return out
}

// cloneReads copies src into a set that the scan can extend.
func (c *scopeCheck) cloneReads(src readSet) readSet {
	if len(src.m) == 0 {
		return readSet{}
	}
	out := make(map[string]bool, len(src.m)+4)
	for name := range src.m {
		out[name] = true
	}
	return readSet{m: out}
}

// mergeReads returns a set with every name from base and extra.
func (c *scopeCheck) mergeReads(base readSet, extra ...readSet) readSet {
	total := len(base.m)
	for _, m := range extra {
		total += len(m.m)
	}
	if total == 0 {
		return readSet{}
	}
	out := make(map[string]bool, total+4)
	for name := range base.m {
		out[name] = true
	}
	for _, m := range extra {
		for name := range m.m {
			out[name] = true
		}
	}
	return readSet{m: out}
}

func (c *scopeCheck) addReads(dst *readSet, src readSet) {
	for name := range src.m {
		dst.add(name)
	}
}
