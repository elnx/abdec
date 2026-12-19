package decomp

import "strings"

// simplifyGotoGuards removes forward goto-only guards whose target label
// immediately follows the guarded fallthrough:
//
//	if (C1) { if (C2) { goto $L; } }
//	fallback;
//	$L:
//	rest;
//
// becomes
//
//	if (!C1 || !C2) { fallback; }
//	rest;
//
// The pass is deliberately conservative and only runs when the label has a
// single definition and a single goto reference in the whole method (plus no
// raw-text mention, labeled break/continue, or other indirect reference). The
// goto must be the sole statement of a chain of else-free condition guards.
// Combining the guards with "&&" and negating the chain with De Morgan
// preserves evaluation order and short-circuiting, so side effects in
// conditions stay in the same order and run under the same predicates.
//
// A non-empty fallback is moved into the new if block only when it is
// structurally safe: no label definitions hide inside it, and any direct let
// declaration in the fallback is not named by the guard conditions or by the
// statements after the label. An empty fallback is removed only when every
// condition is side-effect free, because the guard then evaluates nothing
// observable before reaching the label.
//
// The pass is placed last in the post-emission pipeline: it consumes the final
// statement tree after temp/boolean simplification and after hoistEscapingLets
// has already turned escaping block declarations into method-level declarations
// plus assignments. Earlier passes still emit or recognize labels and gotos
// for for-of and control-flow recovery and must see the original shapes.
func simplifyGotoGuards(stmts []Stmt) []Stmt {
	if len(stmts) == 0 {
		return stmts
	}
	stmts = pruneUnreachableStmts(stmts)
	p := &gotoGuardPass{info: collectGotoGuardInfo(stmts)}
	p.blocked = map[string]bool{}
	for name := range p.info.defs {
		for _, raw := range p.info.raw {
			if mentionsIdent(raw, name) {
				p.blocked[name] = true
				break
			}
		}
	}
	labels := 0
	for _, n := range p.info.defs {
		labels += n
	}
	for range labels + 1 {
		next, changed := p.rewriteList(stmts)
		stmts = next
		if !changed {
			break
		}
	}
	return stmts
}

// gotoGuardInfo counts label definitions and references across a statement
// tree, including arrows nested in expressions and verbatim raw text.
type gotoGuardInfo struct {
	defs map[string]int
	refs map[string]int
	raw  []string
}

type gotoGuardPass struct {
	info    *gotoGuardInfo
	blocked map[string]bool
}

// collectGotoGuardInfo walks statements and expressions. Labeled break and
// continue count as references so a label used by both a goto and a labeled
// loop jump is never removed. Raw text is recorded so a label name mentioned
// opaquely disables rewriting for that label.
func collectGotoGuardInfo(stmts []Stmt) *gotoGuardInfo {
	info := &gotoGuardInfo{defs: map[string]int{}, refs: map[string]int{}}
	count := func(list []Stmt) {
		forEachStmt(list, func(s Stmt) {
			switch x := s.(type) {
			case *Label:
				info.defs[x.Name]++
			case *Goto:
				info.refs[x.Name]++
			case *labeledBreak:
				info.refs[x.Label]++
			case *labeledContinue:
				info.refs[x.Label]++
			}
		})
	}
	count(stmts)
	walkBody(stmts, func(e Expr) {
		switch x := e.(type) {
		case *Raw:
			info.raw = append(info.raw, x.Text)
		case *Arrow:
			count(x.Body)
		}
	}, func(text string) {
		info.raw = append(info.raw, text)
	})
	return info
}

// rewriteList rewrites child statement lists and then the guards in list.
func (p *gotoGuardPass) rewriteList(list []Stmt) ([]Stmt, bool) {
	changed := false
	for _, s := range list {
		if p.rewriteChildren(s) {
			changed = true
		}
	}
	if len(list) == 0 {
		return list, changed
	}
	var out []Stmt
	for i := 0; i < len(list); {
		repl, consumed, ok := p.rewriteAt(list, i)
		if !ok {
			if out != nil {
				out = append(out, list[i])
			}
			i++
			continue
		}
		if out == nil {
			out = make([]Stmt, 0, len(list))
			out = append(out, list[:i]...)
		}
		out = append(out, repl...)
		i += consumed
		changed = true
	}
	if out == nil {
		return list, changed
	}
	return out, changed
}

// rewriteChildren recurses into the statement lists owned by s.
func (p *gotoGuardPass) rewriteChildren(s Stmt) bool {
	changed := false
	var c bool
	switch x := s.(type) {
	case *If:
		x.Then, c = p.rewriteList(x.Then)
		changed = changed || c
		x.Else, c = p.rewriteList(x.Else)
		changed = changed || c
	case *While:
		x.Body, c = p.rewriteList(x.Body)
		changed = changed || c
	case *DoWhile:
		x.Body, c = p.rewriteList(x.Body)
		changed = changed || c
	case *For:
		x.Init, c = p.rewriteList(x.Init)
		changed = changed || c
		x.Post, c = p.rewriteList(x.Post)
		changed = changed || c
		x.Body, c = p.rewriteList(x.Body)
		changed = changed || c
	case *ForOf:
		x.Body, c = p.rewriteList(x.Body)
		changed = changed || c
	case *Switch:
		for i := range x.Cases {
			x.Cases[i].Body, c = p.rewriteList(x.Cases[i].Body)
			changed = changed || c
		}
	case *Try:
		x.Body, c = p.rewriteList(x.Body)
		changed = changed || c
		for i := range x.Catches {
			x.Catches[i].Body, c = p.rewriteList(x.Catches[i].Body)
			changed = changed || c
		}
		x.Finally, c = p.rewriteList(x.Finally)
		changed = changed || c
	}
	return changed
}

// rewriteAt tries to replace list[i] and its following fallback plus label.
// It returns the replacement statements and the number of consumed input
// statements. The label must be forward in the same list and unique.
func (p *gotoGuardPass) rewriteAt(list []Stmt, i int) ([]Stmt, int, bool) {
	conds, label, ok := extractGuardConds(list[i])
	if !ok || label == "" {
		return nil, 0, false
	}
	if p.blocked[label] || p.info.defs[label] != 1 || p.info.refs[label] != 1 {
		return nil, 0, false
	}
	j := -1
	for k := i + 1; k < len(list); k++ {
		if l, ok := list[k].(*Label); ok && l.Name == label {
			j = k
			break
		}
	}
	if j < 0 {
		return nil, 0, false
	}
	fallback := list[i+1 : j]
	rest := list[j+1:]
	if !guardFallbackSafe(fallback, rest, conds) {
		return nil, 0, false
	}
	consumed := j - i + 1
	if len(fallback) == 0 {
		if !guardCondsPure(conds) {
			return nil, 0, false
		}
		p.consumeLabel(label)
		return nil, consumed, true
	}
	cond := guardFallbackCond(conds)
	p.consumeLabel(label)
	return []Stmt{&If{Cond: cond, Then: fallback}}, consumed, true
}

func (p *gotoGuardPass) consumeLabel(label string) {
	p.info.defs[label]--
	p.info.refs[label]--
	if p.info.defs[label] == 0 {
		delete(p.info.defs, label)
	}
	if p.info.refs[label] == 0 {
		delete(p.info.refs, label)
	}
}

// extractGuardConds returns the condition chain of a pure goto guard and the
// jump target. Every if in the chain must have no else and a single-statement
// then path ending in the goto; any other statement in the path disqualifies
// the guard.
func extractGuardConds(s Stmt) ([]Expr, string, bool) {
	ifStmt, ok := s.(*If)
	if !ok || len(ifStmt.Else) != 0 || len(ifStmt.Then) != 1 || ifStmt.Cond == nil {
		return nil, "", false
	}
	switch t := ifStmt.Then[0].(type) {
	case *Goto:
		if t.Name == "" {
			return nil, "", false
		}
		return []Expr{ifStmt.Cond}, t.Name, true
	case *If:
		inner, label, ok := extractGuardConds(t)
		if !ok {
			return nil, "", false
		}
		return append([]Expr{ifStmt.Cond}, inner...), label, true
	default:
		return nil, "", false
	}
}

// guardFallbackCond builds the condition under which the fallback runs. For a
// single guard it is !C; for nested guards it is !C1 || !C2 || ... . The right
// operand of || is evaluated only when all earlier guard conditions were
// truthy, matching the nested ifs' short-circuit order and side effects.
func guardFallbackCond(conds []Expr) Expr {
	var out Expr
	for _, c := range conds {
		neg := negateTruthiness(simplifyBoolCond(c))
		if out == nil {
			out = neg
			continue
		}
		out = &Bin{Op: "||", L: out, R: neg}
	}
	return out
}

func guardCondsPure(conds []Expr) bool {
	for _, c := range conds {
		if !pureExpr(c) {
			return false
		}
	}
	return true
}

// pruneUnreachableStmts drops statements that follow an unconditional
// terminal statement in the same list, stopping at the next label definition
// because later code that jumps there is reachable again. It is safe for the
// common fallback shape where a return/throw/break is followed by markers or
// dead blocks before a label. Statements containing a nested label are kept
// (and re-enable reachability) so a goto into that label cannot be broken.
func pruneUnreachableStmts(stmts []Stmt) []Stmt {
	return pruneUnreachableList(stmts)
}

func pruneUnreachableList(list []Stmt) []Stmt {
	if len(list) == 0 {
		return list
	}
	out := make([]Stmt, 0, len(list))
	dead := false
	changed := false
	for _, s := range list {
		if dead {
			if _, isLabel := s.(*Label); isLabel {
				dead = false
			} else if guardStmtHasLabel(s) {
				// A jump into a label inside the container can fall through.
				dead = false
			} else if l, ok := s.(*Let); ok && l.Decl && l.Name != "" {
				// A lexical declaration still creates a binding for code
				// reached by a later label jump, even though its initializer
				// is unreachable. Keep the bare declaration so that code does
				// not read an otherwise unresolved name.
				out = append(out, &Let{Name: l.Name, Type: l.Type, Decl: true})
				changed = true
				continue
			} else {
				changed = true
				continue
			}
		}
		pruneStmtChildren(s)
		out = append(out, s)
		if pruneTerminalStmt(s) {
			dead = true
		}
	}
	if !changed {
		return list
	}
	return out
}

func pruneStmtChildren(s Stmt) {
	switch x := s.(type) {
	case *If:
		x.Then = pruneUnreachableList(x.Then)
		x.Else = pruneUnreachableList(x.Else)
	case *While:
		x.Body = pruneUnreachableList(x.Body)
	case *DoWhile:
		x.Body = pruneUnreachableList(x.Body)
	case *For:
		x.Init = pruneUnreachableList(x.Init)
		x.Post = pruneUnreachableList(x.Post)
		x.Body = pruneUnreachableList(x.Body)
	case *ForOf:
		x.Body = pruneUnreachableList(x.Body)
	case *Switch:
		for i := range x.Cases {
			x.Cases[i].Body = pruneUnreachableList(x.Cases[i].Body)
		}
	case *Try:
		x.Body = pruneUnreachableList(x.Body)
		for i := range x.Catches {
			x.Catches[i].Body = pruneUnreachableList(x.Catches[i].Body)
		}
		x.Finally = pruneUnreachableList(x.Finally)
	}
}

func pruneTerminalStmt(s Stmt) bool {
	switch s.(type) {
	case *Return, *Throw, *Break, *Continue, *labeledBreak, *labeledContinue, *Goto:
		return true
	}
	return false
}

// guardStmtHasLabel reports whether s contains a label definition in its
// nested statement lists.
func guardStmtHasLabel(s Stmt) bool {
	switch x := s.(type) {
	case *Label:
		return true
	case *If:
		return guardListHasLabel(x.Then) || guardListHasLabel(x.Else)
	case *While:
		return guardListHasLabel(x.Body)
	case *DoWhile:
		return guardListHasLabel(x.Body)
	case *For:
		return guardListHasLabel(x.Init) || guardListHasLabel(x.Post) || guardListHasLabel(x.Body)
	case *ForOf:
		return guardListHasLabel(x.Body)
	case *Switch:
		for i := range x.Cases {
			if guardListHasLabel(x.Cases[i].Body) {
				return true
			}
		}
	case *Try:
		if guardListHasLabel(x.Body) || guardListHasLabel(x.Finally) {
			return true
		}
		for i := range x.Catches {
			if guardListHasLabel(x.Catches[i].Body) {
				return true
			}
		}
	}
	return false
}

// guardFallbackSafe checks the constraints that make moving fallback into an
// if block equivalent to jumping over it. Labels inside fallback could be
// reachable from outside the moved block, raw control text is opaque, and a
// direct let declaration would lose its old block scope; every such case is
// refused rather than rewritten.
func guardFallbackSafe(fallback, rest []Stmt, conds []Expr) bool {
	if len(fallback) == 0 {
		return true
	}
	if guardListHasLabel(fallback) {
		return false
	}
	for _, raw := range guardListRawTexts(fallback) {
		if strings.Contains(raw, "goto") || strings.Contains(raw, ":") {
			return false
		}
	}
	decls := map[string]bool{}
	for _, s := range fallback {
		if l, ok := s.(*Let); ok && l.Decl && l.Name != "" {
			decls[l.Name] = true
		}
	}
	if len(decls) == 0 {
		return true
	}
	for _, c := range conds {
		if guardExprMentions(c, decls) {
			return false
		}
	}
	return !guardStmtsMention(rest, decls)
}

// guardListHasLabel reports whether any statement in the tree defines a
// label, including inside arrow bodies.
func guardListHasLabel(stmts []Stmt) bool {
	found := false
	count := func(list []Stmt) {
		forEachStmt(list, func(s Stmt) {
			if _, ok := s.(*Label); ok {
				found = true
			}
		})
	}
	count(stmts)
	if found {
		return true
	}
	walkBody(stmts, func(e Expr) {
		if a, ok := e.(*Arrow); ok {
			count(a.Body)
		}
	}, nil)
	return found
}

func guardListRawTexts(stmts []Stmt) []string {
	var out []string
	forEachStmt(stmts, func(s Stmt) {
		if r, ok := s.(*RawStmt); ok {
			out = append(out, r.Text)
		}
	})
	walkBody(stmts, func(e Expr) {
		if r, ok := e.(*Raw); ok {
			out = append(out, r.Text)
		}
	}, func(text string) {
		out = append(out, text)
	})
	return out
}

// guardExprMentions reports whether e reads or mentions any name in names.
func guardExprMentions(e Expr, names map[string]bool) bool {
	if e == nil || len(names) == 0 {
		return false
	}
	found := false
	walkBody([]Stmt{&ExprStmt{Value: e}}, func(x Expr) {
		switch v := x.(type) {
		case *Var:
			if names[v.Name] {
				found = true
			}
		case *Raw:
			for name := range names {
				if mentionsIdent(v.Text, name) {
					found = true
				}
			}
		}
	}, func(raw string) {
		for name := range names {
			if mentionsIdent(raw, name) {
				found = true
			}
		}
	})
	return found
}

// guardStmtsMention reports whether stmts reference any of names, including
// declarations and opaque raw text. It errs on the side of treating a mention
// as a use.
func guardStmtsMention(stmts []Stmt, names map[string]bool) bool {
	if len(stmts) == 0 || len(names) == 0 {
		return false
	}
	found := false
	forEachStmt(stmts, func(s Stmt) {
		switch x := s.(type) {
		case *Let:
			if names[x.Name] {
				found = true
			}
		case *ForOf:
			if names[x.Decl] {
				found = true
			}
		case *Try:
			for _, c := range x.Catches {
				if c.Param != "" && names[c.Param] {
					found = true
				}
			}
		}
	})
	if found {
		return true
	}
	walkBody(stmts, func(e Expr) {
		switch x := e.(type) {
		case *Var:
			if names[x.Name] {
				found = true
			}
		case *Raw:
			for name := range names {
				if mentionsIdent(x.Text, name) {
					found = true
				}
			}
		}
	}, func(raw string) {
		for name := range names {
			if mentionsIdent(raw, name) {
				found = true
			}
		}
	})
	return found
}
