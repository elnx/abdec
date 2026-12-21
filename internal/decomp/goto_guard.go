package decomp

import (
	"slices"
	"strings"
)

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
	stmts = simplifyLoopGotos(stmts)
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
	stmts = dropFlowResidue(stmts)
	return dropRedundantFallthroughGotos(stmts)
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
	if repl, consumed, ok := p.rewriteClassicAt(list, i); ok {
		return repl, consumed, true
	}
	return p.rewriteLevelsAt(list, i)
}

// rewriteClassicAt handles a pure guard chain whose every then branch is only
// the next guard or the goto itself. The guarded fallback is wrapped under the
// negated condition with De Morgan so no branch body needs duplication.
func (p *gotoGuardPass) rewriteClassicAt(list []Stmt, i int) ([]Stmt, int, bool) {
	conds, label, ok := extractGuardConds(list[i])
	if !ok || label == "" {
		return nil, 0, false
	}
	j, ok := p.guardLabelAt(list, i, label)
	if !ok {
		return nil, 0, false
	}
	fallback := list[i+1 : j]
	rest := list[j+1:]
	hoist, fallback, ok := guardPrepareFallback(fallback, list[:i], rest, conds)
	if !ok {
		return nil, 0, false
	}
	consumed := j - i + 1
	if len(fallback) == 0 {
		if !guardCondsPure(conds) {
			return nil, 0, false
		}
		p.consumeLabel(label)
		return hoist, consumed, true
	}
	cond := guardFallbackCond(conds)
	p.consumeLabel(label)
	repl := make([]Stmt, 0, len(hoist)+1)
	repl = append(repl, hoist...)
	repl = append(repl, &If{Cond: cond, Then: fallback})
	return repl, consumed, true
}

// guardLabelAt validates that label is unique, unblocked, forward in list
// after i, and returns its index.
func (p *gotoGuardPass) guardLabelAt(list []Stmt, i int, label string) (int, bool) {
	if p.blocked[label] || p.info.defs[label] != 1 || p.info.refs[label] != 1 {
		return 0, false
	}
	for k := i + 1; k < len(list); k++ {
		if l, ok := list[k].(*Label); ok && l.Name == label {
			return k, true
		}
	}
	return 0, false
}

// guardLevel is one conditional layer of a forward goto guard: cond must be
// truthy to continue, prefix executes at that point, and the next level (or a
// direct goto for the innermost level) follows.
type guardLevel struct {
	cond   Expr
	prefix []Stmt
}

// extractGuardLevels collects a chain of else-free conditionals ending in a
// direct goto. Unlike extractGuardConds it allows statements before the nested
// guard or the goto, which encode the source work performed on the goto path.
func extractGuardLevels(s Stmt) ([]guardLevel, string, bool) {
	ifStmt, ok := s.(*If)
	if !ok || ifStmt.Cond == nil || len(ifStmt.Else) != 0 {
		return nil, "", false
	}
	last := guardLastNonComment(ifStmt.Then)
	if last < 0 {
		return nil, "", false
	}
	switch x := ifStmt.Then[last].(type) {
	case *Goto:
		if x.Name == "" {
			return nil, "", false
		}
		return []guardLevel{{cond: ifStmt.Cond, prefix: ifStmt.Then[:last]}}, x.Name, true
	case *If:
		inner, label, ok := extractGuardLevels(x)
		if !ok {
			return nil, "", false
		}
		levels := make([]guardLevel, 0, len(inner)+1)
		levels = append(levels, guardLevel{cond: ifStmt.Cond, prefix: ifStmt.Then[:last]})
		levels = append(levels, inner...)
		return levels, label, true
	}
	return nil, "", false
}

// guardLastNonComment returns the index of the last non-comment statement, or
// -1 for an empty or comment-only list.
func guardLastNonComment(stmts []Stmt) int {
	for i, stmt := range slices.Backward(stmts) {
		if _, ok := stmt.(*Comment); ok {
			continue
		}
		return i
	}
	return -1
}

// rewriteLevelsAt structures forward goto guards that carry prefix statements
// or a body before the goto. When all outer prefixes are empty the condition
// chain collapses to one if/else. When an outer prefix sits between condition
// evaluations, the fallback region is duplicated into each fail edge so the
// original condition/work interleaving is preserved exactly. Duplication is
// fail-closed on labels, raw text, switches, try blocks, transfers and large
// regions.
func (p *gotoGuardPass) rewriteLevelsAt(list []Stmt, i int) ([]Stmt, int, bool) {
	levels, label, ok := extractGuardLevels(list[i])
	if !ok || label == "" {
		return nil, 0, false
	}
	j, ok := p.guardLabelAt(list, i, label)
	if !ok {
		return nil, 0, false
	}
	if !guardLevelsSafe(levels) {
		return nil, 0, false
	}
	fallback := list[i+1 : j]
	rest := list[j+1:]
	conds := guardLevelConds(levels)
	needsDup := false
	for k := 0; k < len(levels)-1; k++ {
		if len(levels[k].prefix) != 0 {
			needsDup = true
			break
		}
	}
	if needsDup && !guardFallbackDuplicable(fallback) {
		return nil, 0, false
	}
	body := levels[len(levels)-1].prefix
	if len(fallback) == 0 && len(body) == 0 && !guardCondsPure(conds) {
		return nil, 0, false
	}
	hoist, fallback, ok := guardPrepareFallback(fallback, list[:i], rest, conds)
	if !ok {
		return nil, 0, false
	}
	if len(hoist) > 0 {
		names := map[string]bool{}
		for _, h := range hoist {
			if l, ok := h.(*Let); ok && l.Name != "" {
				names[l.Name] = true
			}
		}
		for _, lv := range levels {
			if guardExprMentions(lv.cond, names) || guardStmtsMention(lv.prefix, names) {
				return nil, 0, false
			}
		}
	}
	prefixDecls := guardLevelPrefixDecls(levels)
	if len(prefixDecls) > 0 && guardStmtsMention(fallback, prefixDecls) {
		return nil, 0, false
	}
	repl := buildGuardLevels(levels, 0, fallback)
	consumed := j - i + 1
	p.consumeLabel(label)
	if len(hoist) > 0 {
		head := make([]Stmt, 0, len(hoist)+len(repl))
		head = append(head, hoist...)
		repl = append(head, repl...)
	}
	return repl, consumed, true
}

// guardLevelsSafe rejects guard prefixes that own labels, raw control flow, or
// gotos: flattening condition layers or moving prefixes could change their
// targets. The goto itself is the selected trailing jump and already proven
// unique.
func guardLevelsSafe(levels []guardLevel) bool {
	for _, lv := range levels {
		if guardListHasLabel(lv.prefix) {
			return false
		}
		if len(guardListRawTexts(lv.prefix)) != 0 {
			return false
		}
		bad := false
		forEachStmt(lv.prefix, func(s Stmt) {
			if _, ok := s.(*Goto); ok {
				bad = true
			}
		})
		if bad {
			return false
		}
	}
	return true
}

func guardLevelConds(levels []guardLevel) []Expr {
	out := make([]Expr, 0, len(levels))
	for _, lv := range levels {
		out = append(out, lv.cond)
	}
	return out
}

func guardLevelPrefixDecls(levels []guardLevel) map[string]bool {
	var out map[string]bool
	for _, lv := range levels {
		for _, s := range lv.prefix {
			l, ok := s.(*Let)
			if !ok || !l.Decl || l.Name == "" {
				continue
			}
			if out == nil {
				out = map[string]bool{}
			}
			out[l.Name] = true
		}
	}
	return out
}

// guardFallbackDuplicable reports whether the fallback region can be copied
// into multiple fail edges. It must be a small, self-contained, single-exit
// region: no labels, raw text, switches, try blocks, transfers, arrows, or
// unrecognized statements.
func guardFallbackDuplicable(stmts []Stmt) bool {
	if len(stmts) == 0 {
		return true
	}
	if guardListHasLabel(stmts) || len(guardListRawTexts(stmts)) != 0 {
		return false
	}
	arrows := false
	walkBody(stmts, func(e Expr) {
		if _, ok := e.(*Arrow); ok {
			arrows = true
		}
	}, nil)
	if arrows {
		return false
	}
	total := 0
	var check func([]Stmt) bool
	check = func(list []Stmt) bool {
		for _, s := range list {
			total++
			if total > 32 {
				return false
			}
			switch x := s.(type) {
			case *Let, *Assign, *ExprStmt, *Comment:
			case *If:
				if !check(x.Then) || !check(x.Else) {
					return false
				}
			case *While:
				if !check(x.Body) {
					return false
				}
			case *DoWhile:
				if !check(x.Body) {
					return false
				}
			case *For:
				if !check(x.Init) || !check(x.Post) || !check(x.Body) {
					return false
				}
			case *ForOf:
				if !check(x.Body) {
					return false
				}
			default:
				return false
			}
		}
		return true
	}
	return check(stmts)
}

// buildGuardLevels returns the structured replacement for levels[k:] when the
// goto path has just succeeded and the fail path executes fallback.
func buildGuardLevels(levels []guardLevel, k int, fallback []Stmt) []Stmt {
	j := k
	for j < len(levels)-1 && len(levels[j].prefix) == 0 {
		j++
	}
	conds := make([]Expr, 0, j-k+1)
	for idx := k; idx <= j; idx++ {
		conds = append(conds, levels[idx].cond)
	}
	trueCond := guardTrueCond(conds)
	if j == len(levels)-1 {
		body := levels[j].prefix
		if len(body) == 0 {
			if len(fallback) == 0 {
				return nil
			}
			return []Stmt{&If{Cond: guardFallbackCond(conds), Then: guardCloneStmts(fallback)}}
		}
		then := guardCloneStmts(body)
		if len(fallback) == 0 {
			return []Stmt{&If{Cond: trueCond, Then: then}}
		}
		return []Stmt{&If{Cond: trueCond, Then: then, Else: guardCloneStmts(fallback)}}
	}
	inner := buildGuardLevels(levels, j+1, fallback)
	then := append(guardCloneStmts(levels[j].prefix), inner...)
	if len(fallback) == 0 {
		return []Stmt{&If{Cond: trueCond, Then: then}}
	}
	return []Stmt{&If{Cond: trueCond, Then: then, Else: guardCloneStmts(fallback)}}
}

// guardTrueCond combines guard conditions with left-associative &&, preserving
// evaluation order and short-circuiting.
func guardTrueCond(conds []Expr) Expr {
	var out Expr
	for _, c := range conds {
		simplified := simplifyBoolCond(c)
		if out == nil {
			out = simplified
			continue
		}
		out = &Bin{Op: "&&", L: out, R: simplified}
	}
	return out
}

// guardCloneStmts deep-copies a statement list, sharing expression nodes. The
// pass mutates statement lists in later fixpoint rounds, so duplicated fallback
// branches must not share If/loop containers.
func guardCloneStmts(stmts []Stmt) []Stmt {
	if len(stmts) == 0 {
		return nil
	}
	out := make([]Stmt, len(stmts))
	for i, s := range stmts {
		switch x := s.(type) {
		case *Let:
			cp := *x
			out[i] = &cp
		case *Assign:
			cp := *x
			out[i] = &cp
		case *ExprStmt:
			cp := *x
			out[i] = &cp
		case *Return:
			cp := *x
			out[i] = &cp
		case *Throw:
			cp := *x
			out[i] = &cp
		case *Comment:
			cp := *x
			out[i] = &cp
		case *Label:
			cp := *x
			out[i] = &cp
		case *Goto:
			cp := *x
			out[i] = &cp
		case *RawStmt:
			cp := *x
			out[i] = &cp
		case *Break:
			out[i] = &Break{}
		case *Continue:
			cp := *x
			out[i] = &cp
		case *labeledBreak:
			cp := *x
			out[i] = &cp
		case *labeledContinue:
			cp := *x
			out[i] = &cp
		case *If:
			cp := *x
			cp.Then = guardCloneStmts(x.Then)
			cp.Else = guardCloneStmts(x.Else)
			out[i] = &cp
		case *While:
			cp := *x
			cp.Body = guardCloneStmts(x.Body)
			out[i] = &cp
		case *DoWhile:
			cp := *x
			cp.Body = guardCloneStmts(x.Body)
			out[i] = &cp
		case *For:
			cp := *x
			cp.Init = guardCloneStmts(x.Init)
			cp.Post = guardCloneStmts(x.Post)
			cp.Body = guardCloneStmts(x.Body)
			out[i] = &cp
		case *ForOf:
			cp := *x
			cp.Body = guardCloneStmts(x.Body)
			out[i] = &cp
		case *Switch:
			cp := *x
			cp.Cases = make([]SwitchCase, len(x.Cases))
			for j, c := range x.Cases {
				cp.Cases[j] = SwitchCase{Value: c.Value, Body: guardCloneStmts(c.Body)}
			}
			out[i] = &cp
		case *Try:
			cp := *x
			cp.Body = guardCloneStmts(x.Body)
			cp.Catches = make([]Catch, len(x.Catches))
			for j, c := range x.Catches {
				cp.Catches[j] = Catch{Type: c.Type, Param: c.Param, Body: guardCloneStmts(c.Body)}
			}
			cp.Finally = guardCloneStmts(x.Finally)
			out[i] = &cp
		default:
			out[i] = s
		}
	}
	return out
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

// dropRedundantFallthroughGotos removes jumps to a label that normal
// fallthrough reaches immediately:
//
//	goto $L;
//	$L:
//
// and a trailing goto at the end of a conditional branch or try/catch body
// whose target label immediately follows the enclosing statement. Removing the
// jump keeps the same next statement and, for try/finally, the finalizer still
// runs in the same order. Loop and switch bodies are never treated this way
// because falling out of them has different semantics.
func dropRedundantFallthroughGotos(stmts []Stmt) []Stmt {
	if len(stmts) == 0 {
		return stmts
	}
	out := make([]Stmt, 0, len(stmts))
	changed := false
	for i := range stmts {
		s := stmts[i]
		nextLabel := guardNextNonCommentLabel(stmts, i+1)
		switch x := s.(type) {
		case *Goto:
			if l, ok := nextStmtLabel(stmts, i+1); ok && l.Name == x.Name {
				changed = true
				continue
			}
		case *If:
			cp := *x
			cp.Then = dropRedundantFallthroughGotos(x.Then)
			cp.Else = dropRedundantFallthroughGotos(x.Else)
			if nextLabel != "" {
				var c bool
				cp.Then, c = dropTrailingGotoToLabel(cp.Then, nextLabel)
				changed = changed || c
				cp.Else, c = dropTrailingGotoToLabel(cp.Else, nextLabel)
				changed = changed || c
			}
			s = &cp
		case *Try:
			cp := *x
			cp.Body = dropRedundantFallthroughGotos(x.Body)
			cp.Catches = make([]Catch, len(x.Catches))
			for j, h := range x.Catches {
				cp.Catches[j] = Catch{Type: h.Type, Param: h.Param, Body: dropRedundantFallthroughGotos(h.Body)}
			}
			cp.Finally = dropRedundantFallthroughGotos(x.Finally)
			if nextLabel != "" {
				var c bool
				cp.Body, c = dropTrailingGotoToLabel(cp.Body, nextLabel)
				changed = changed || c
				for j := range cp.Catches {
					cp.Catches[j].Body, c = dropTrailingGotoToLabel(cp.Catches[j].Body, nextLabel)
					changed = changed || c
				}
			}
			s = &cp
		case *While:
			cp := *x
			cp.Body = dropRedundantFallthroughGotos(x.Body)
			s = &cp
		case *DoWhile:
			cp := *x
			cp.Body = dropRedundantFallthroughGotos(x.Body)
			s = &cp
		case *For:
			cp := *x
			cp.Init = dropRedundantFallthroughGotos(x.Init)
			cp.Post = dropRedundantFallthroughGotos(x.Post)
			cp.Body = dropRedundantFallthroughGotos(x.Body)
			s = &cp
		case *ForOf:
			cp := *x
			cp.Body = dropRedundantFallthroughGotos(x.Body)
			s = &cp
		case *Switch:
			cp := *x
			cp.Cases = make([]SwitchCase, len(x.Cases))
			for j, c := range x.Cases {
				cp.Cases[j] = SwitchCase{Value: c.Value, Body: dropRedundantFallthroughGotos(c.Body)}
			}
			s = &cp
		}
		out = append(out, s)
	}
	if !changed {
		return stmts
	}
	return out
}

// nextStmtLabel returns the label immediately following index i, skipping
// comments. Any other statement means fallthrough does not reach a label.
func nextStmtLabel(stmts []Stmt, i int) (*Label, bool) {
	for ; i < len(stmts); i++ {
		if _, ok := stmts[i].(*Comment); ok {
			continue
		}
		l, ok := stmts[i].(*Label)
		return l, ok
	}
	return nil, false
}

// guardNextNonCommentLabel returns the name of a label that immediately
// follows a statement at index i, skipping comments.
func guardNextNonCommentLabel(stmts []Stmt, i int) string {
	if l, ok := nextStmtLabel(stmts, i); ok {
		return l.Name
	}
	return ""
}

// dropTrailingGotoToLabel removes a final direct goto to label from a branch or
// handler body when completion already falls through to that label.
func dropTrailingGotoToLabel(stmts []Stmt, label string) ([]Stmt, bool) {
	n := len(stmts)
	for n > 0 {
		if _, ok := stmts[n-1].(*Comment); ok {
			n--
			continue
		}
		break
	}
	if n == 0 {
		return stmts, false
	}
	if g, ok := stmts[n-1].(*Goto); ok && g.Name == label {
		remaining := false
		for _, s := range stmts[:n-1] {
			if _, ok := s.(*Comment); !ok {
				remaining = true
				break
			}
		}
		if !remaining {
			// Keep an empty branch's explicit jump rather than emitting an
			// empty `if`/`try` body; the earlier guard rewrite owns those.
			return stmts, false
		}
		out := make([]Stmt, 0, len(stmts)-1)
		out = append(out, stmts[:n-1]...)
		out = append(out, stmts[n:]...)
		return out, true
	}
	return stmts, false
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

// guardPrepareFallback validates the fallback statements and, when direct
// declarations in the fallback are read after the guard label, hoists a bare
// declaration before the guard and leaves the initializer as an assignment
// inside the guarded block. That keeps the value's conditional evaluation
// and effect order while making the binding visible after the label.
func guardPrepareFallback(fallback, prior, rest []Stmt, conds []Expr) (hoist, out []Stmt, ok bool) {
	if guardListHasLabel(fallback) {
		return nil, nil, false
	}
	for _, raw := range guardListRawTexts(fallback) {
		if strings.Contains(raw, "goto") || strings.Contains(raw, ":") {
			return nil, nil, false
		}
	}
	decls := map[string]bool{}
	var order []string
	for _, s := range fallback {
		l, ok := s.(*Let)
		if !ok || !l.Decl || l.Name == "" {
			continue
		}
		if decls[l.Name] {
			return nil, nil, false
		}
		decls[l.Name] = true
		order = append(order, l.Name)
	}
	if len(decls) == 0 {
		if !guardFallbackSafe(fallback, rest, conds) {
			return nil, nil, false
		}
		return nil, fallback, true
	}
	for _, c := range conds {
		if guardExprMentions(c, decls) {
			return nil, nil, false
		}
	}
	if guardStmtsMention(prior, decls) || guardRawMentions(prior, decls) ||
		guardDirectDeclares(prior, decls) {
		return nil, nil, false
	}
	if guardDirectDeclares(rest, decls) || guardRawMentions(rest, decls) {
		return nil, nil, false
	}
	// A fallback statement before the original declaration must not mention
	// the name: moving the declaration earlier would change its TDZ behavior.
	for idx, s := range fallback {
		l, ok := s.(*Let)
		if !ok || !l.Decl || !decls[l.Name] {
			continue
		}
		if guardStmtsMention(fallback[:idx], map[string]bool{l.Name: true}) {
			return nil, nil, false
		}
	}
	for _, name := range order {
		for _, s := range fallback {
			l, ok := s.(*Let)
			if !ok || !l.Decl || l.Name != name {
				continue
			}
			hoist = append(hoist, &Let{Name: l.Name, Type: l.Type, Decl: true})
			break
		}
	}
	out = make([]Stmt, 0, len(fallback))
	for _, s := range fallback {
		if l, ok := s.(*Let); ok && l.Decl && decls[l.Name] {
			if l.Value != nil {
				out = append(out, &Assign{Target: varExpr(l.Name), Value: l.Value})
			}
			continue
		}
		out = append(out, s)
	}
	if !guardFallbackSafe(out, rest, conds) {
		return nil, nil, false
	}
	return hoist, out, true
}

// guardDirectDeclares reports whether any direct statement in stmts declares
// one of names in the same lexical list.
func guardDirectDeclares(stmts []Stmt, names map[string]bool) bool {
	for _, s := range stmts {
		if l, ok := s.(*Let); ok && l.Decl && names[l.Name] {
			return true
		}
	}
	return false
}

// guardRawMentions reports whether opaque raw text in stmts names any of names.
func guardRawMentions(stmts []Stmt, names map[string]bool) bool {
	for _, raw := range guardListRawTexts(stmts) {
		for name := range names {
			if mentionsIdent(raw, name) {
				return true
			}
		}
	}
	return false
}

// simplifyLoopGotos rewrites a goto to an enclosing loop's synthetic header
// label or continue-stub label as continue, then drops header labels that no
// longer have any reference. The transform is fail-closed: the label must be
// defined exactly once, not named by opaque raw text or labeled break/continue,
// the target loop must be a while/for-of whose continue semantics match the
// header edge, and the goto must be lexically inside that same loop (not inside
// a nested loop, a finally clause, or a loop header expression).
func simplifyLoopGotos(stmts []Stmt) []Stmt {
	if len(stmts) == 0 {
		return stmts
	}
	r := &loopGotoRewriter{
		labels:    map[string]loopGotoCandidate{},
		defs:      map[string]int{},
		blocked:   map[string]bool{},
		ambiguous: map[string]bool{},
	}
	r.collectList(stmts, nil, false, false)
	if len(r.labels) == 0 {
		return stmts
	}
	for name, n := range r.defs {
		if n != 1 {
			r.ambiguous[name] = true
		}
	}
	info := collectGotoGuardInfo(stmts)
	for name := range r.labels {
		if r.ambiguous[name] || info.defs[name] != 1 {
			r.blocked[name] = true
			continue
		}
		for _, raw := range info.raw {
			if mentionsIdent(raw, name) {
				r.blocked[name] = true
				break
			}
		}
	}
	forEachStmt(stmts, func(s Stmt) {
		switch x := s.(type) {
		case *labeledBreak:
			r.blocked[x.Label] = true
		case *labeledContinue:
			r.blocked[x.Label] = true
		}
	})
	walkBody(stmts, func(e Expr) {
		a, ok := e.(*Arrow)
		if !ok {
			return
		}
		forEachStmt(a.Body, func(s Stmt) {
			switch x := s.(type) {
			case *labeledBreak:
				r.blocked[x.Label] = true
			case *labeledContinue:
				r.blocked[x.Label] = true
			}
		})
	}, nil)
	out := r.rewriteList(stmts, nil, false)
	if !r.changed {
		return stmts
	}
	refs := loopGotoRefs(out)
	return r.dropHeaderLabels(out, refs)
}

type loopGotoCandidateKind uint8

const (
	loopGotoHeader loopGotoCandidateKind = iota + 1
	loopGotoContinueStub
	loopGotoReturnUndefined
	loopGotoBodyEnd
)

type loopGotoCandidate struct {
	kind        loopGotoCandidateKind
	loop        Stmt
	explicitUnd bool
}

type loopGotoRewriter struct {
	labels    map[string]loopGotoCandidate
	defs      map[string]int
	blocked   map[string]bool
	ambiguous map[string]bool
	changed   bool
}

func loopSupportsContinue(st Stmt) bool {
	switch st.(type) {
	case *While, *ForOf:
		return true
	}
	return false
}

func (r *loopGotoRewriter) add(name string, cand loopGotoCandidate) {
	if _, exists := r.labels[name]; exists {
		r.ambiguous[name] = true
		return
	}
	r.labels[name] = cand
}

// loopTrailingLabel reports whether the only statements after list[i] are
// comments or other labels, so jumping to list[i] reaches the end of the loop
// body and is equivalent to continue.
func loopTrailingLabel(list []Stmt, i int) bool {
	for j := i + 1; j < len(list); j++ {
		switch list[j].(type) {
		case *Comment, *Label:
		default:
			return false
		}
	}
	return true
}

func (r *loopGotoRewriter) collectList(list []Stmt, curLoop Stmt, inFinally, bodyEnd bool) {
	for i, s := range list {
		switch x := s.(type) {
		case *Label:
			r.defs[x.Name]++
			if bodyEnd && !inFinally && curLoop != nil && loopSupportsContinue(curLoop) && loopTrailingLabel(list, i) {
				r.add(x.Name, loopGotoCandidate{kind: loopGotoBodyEnd, loop: curLoop})
				continue
			}
			n := i + 1
			for n < len(list) {
				if _, ok := list[n].(*Comment); ok {
					n++
					continue
				}
				break
			}
			if n >= len(list) {
				continue
			}
			switch target := list[n].(type) {
			case *While, *ForOf:
				if !inFinally && loopSupportsContinue(target) {
					r.add(x.Name, loopGotoCandidate{kind: loopGotoHeader, loop: target})
				}
			case *For:
				// A for header re-runs its initializer on a label jump while
				// continue runs the post expression; leave that shape alone.
			case *DoWhile:
				// continue checks the condition before the next body run.
			case *Continue:
				if !inFinally && curLoop != nil && loopSupportsContinue(curLoop) {
					r.add(x.Name, loopGotoCandidate{kind: loopGotoContinueStub, loop: curLoop})
				}
			case *Return:
				if !inFinally && returnUndefinedValue(target.Value) != (returnUndefinedNone) {
					r.add(x.Name, loopGotoCandidate{
						kind:        loopGotoReturnUndefined,
						explicitUnd: returnUndefinedValue(target.Value) == returnUndefinedExplicit,
					})
				}
			}
		case *If:
			r.collectList(x.Then, curLoop, inFinally, false)
			r.collectList(x.Else, curLoop, inFinally, false)
		case *While:
			r.collectList(x.Body, x, inFinally, true)
		case *DoWhile:
			r.collectList(x.Body, x, inFinally, true)
		case *For:
			r.collectList(x.Init, curLoop, inFinally, false)
			r.collectList(x.Post, curLoop, inFinally, false)
			r.collectList(x.Body, x, inFinally, true)
		case *ForOf:
			r.collectList(x.Body, x, inFinally, true)
		case *Switch:
			for _, c := range x.Cases {
				r.collectList(c.Body, curLoop, inFinally, false)
			}
		case *Try:
			r.collectList(x.Body, curLoop, inFinally, false)
			for _, h := range x.Catches {
				r.collectList(h.Body, curLoop, inFinally, false)
			}
			r.collectList(x.Finally, curLoop, true, false)
		}
	}
}

type returnUndefinedKind uint8

const (
	returnUndefinedNone returnUndefinedKind = iota
	returnUndefinedEmpty
	returnUndefinedExplicit
)

func returnUndefinedValue(v Expr) returnUndefinedKind {
	switch {
	case v == nil:
		return returnUndefinedEmpty
	case exprString(v) == "undefined":
		if _, ok := v.(*Const); ok {
			return returnUndefinedExplicit
		}
	}
	return returnUndefinedNone
}

func (r *loopGotoRewriter) replacement(g *Goto, curLoop Stmt, inFinally bool) (Stmt, bool) {
	if g == nil || inFinally || r.blocked[g.Name] {
		return nil, false
	}
	cand, ok := r.labels[g.Name]
	if !ok {
		return nil, false
	}
	switch cand.kind {
	case loopGotoReturnUndefined:
		if cand.explicitUnd {
			return &Return{Value: undefinedExpr()}, true
		}
		return &Return{}, true
	case loopGotoHeader, loopGotoContinueStub, loopGotoBodyEnd:
		if curLoop == nil || cand.loop != curLoop || !loopSupportsContinue(curLoop) {
			return nil, false
		}
		return &Continue{}, true
	}
	return nil, false
}

func (r *loopGotoRewriter) rewriteList(list []Stmt, curLoop Stmt, inFinally bool) []Stmt {
	if len(list) == 0 {
		return list
	}
	out := make([]Stmt, 0, len(list))
	for i := range len(list) {
		s := list[i]
		if c, ok := s.(*Comment); ok && strings.HasPrefix(c.Text, "unstructured jump to block ") && i+1 < len(list) {
			if g, ok := list[i+1].(*Goto); ok {
				if _, ok := r.replacement(g, curLoop, inFinally); ok {
					continue
				}
			}
		}
		switch x := s.(type) {
		case *Goto:
			if repl, ok := r.replacement(x, curLoop, inFinally); ok {
				r.changed = true
				out = append(out, repl)
				continue
			}
			out = append(out, s)
		case *If:
			cp := *x
			cp.Then = r.rewriteList(x.Then, curLoop, inFinally)
			cp.Else = r.rewriteList(x.Else, curLoop, inFinally)
			out = append(out, &cp)
		case *While:
			cp := *x
			cp.Body = r.rewriteList(x.Body, x, inFinally)
			out = append(out, &cp)
		case *DoWhile:
			cp := *x
			cp.Body = r.rewriteList(x.Body, x, inFinally)
			out = append(out, &cp)
		case *ForOf:
			cp := *x
			cp.Body = r.rewriteList(x.Body, x, inFinally)
			out = append(out, &cp)
		case *For:
			cp := *x
			cp.Body = r.rewriteList(x.Body, x, inFinally)
			out = append(out, &cp)
		case *Switch:
			cp := *x
			cp.Cases = make([]SwitchCase, len(x.Cases))
			for k, c := range x.Cases {
				cp.Cases[k] = SwitchCase{Value: c.Value, Body: r.rewriteList(c.Body, curLoop, inFinally)}
			}
			out = append(out, &cp)
		case *Try:
			cp := *x
			cp.Body = r.rewriteList(x.Body, curLoop, inFinally)
			cp.Catches = make([]Catch, len(x.Catches))
			for k, h := range x.Catches {
				cp.Catches[k] = Catch{Type: h.Type, Param: h.Param, Body: r.rewriteList(h.Body, curLoop, inFinally)}
			}
			cp.Finally = r.rewriteList(x.Finally, curLoop, true)
			out = append(out, &cp)
		default:
			out = append(out, s)
		}
	}
	return out
}

func loopGotoRefs(stmts []Stmt) map[string]bool {
	refs := map[string]bool{}
	mark := func(list []Stmt) {
		forEachStmt(list, func(s Stmt) {
			switch x := s.(type) {
			case *Goto:
				refs[x.Name] = true
			case *labeledBreak:
				refs[x.Label] = true
			case *labeledContinue:
				refs[x.Label] = true
			}
		})
	}
	mark(stmts)
	walkBody(stmts, func(e Expr) {
		if a, ok := e.(*Arrow); ok {
			mark(a.Body)
		}
	}, nil)
	return refs
}

func (r *loopGotoRewriter) dropHeaderLabels(list []Stmt, refs map[string]bool) []Stmt {
	out := make([]Stmt, 0, len(list))
	for _, s := range list {
		switch x := s.(type) {
		case *Label:
			if cand, ok := r.labels[x.Name]; ok &&
				(cand.kind == loopGotoHeader || cand.kind == loopGotoReturnUndefined || cand.kind == loopGotoBodyEnd) &&
				!r.blocked[x.Name] && !refs[x.Name] {
				if n := len(out); n > 0 {
					if c, ok := out[n-1].(*Comment); ok && strings.HasPrefix(c.Text, "unstructured jump to block ") {
						out = out[:n-1]
					}
				}
				continue
			}
			out = append(out, s)
		case *If:
			cp := *x
			cp.Then = r.dropHeaderLabels(x.Then, refs)
			cp.Else = r.dropHeaderLabels(x.Else, refs)
			out = append(out, &cp)
		case *While:
			cp := *x
			cp.Body = r.dropHeaderLabels(x.Body, refs)
			out = append(out, &cp)
		case *DoWhile:
			cp := *x
			cp.Body = r.dropHeaderLabels(x.Body, refs)
			out = append(out, &cp)
		case *For:
			cp := *x
			cp.Init = r.dropHeaderLabels(x.Init, refs)
			cp.Post = r.dropHeaderLabels(x.Post, refs)
			cp.Body = r.dropHeaderLabels(x.Body, refs)
			out = append(out, &cp)
		case *ForOf:
			cp := *x
			cp.Body = r.dropHeaderLabels(x.Body, refs)
			out = append(out, &cp)
		case *Switch:
			cp := *x
			cp.Cases = make([]SwitchCase, len(x.Cases))
			for k, c := range x.Cases {
				cp.Cases[k] = SwitchCase{Value: c.Value, Body: r.dropHeaderLabels(c.Body, refs)}
			}
			out = append(out, &cp)
		case *Try:
			cp := *x
			cp.Body = r.dropHeaderLabels(x.Body, refs)
			cp.Catches = make([]Catch, len(x.Catches))
			for k, h := range x.Catches {
				cp.Catches[k] = Catch{Type: h.Type, Param: h.Param, Body: r.dropHeaderLabels(h.Body, refs)}
			}
			cp.Finally = r.dropHeaderLabels(x.Finally, refs)
			out = append(out, &cp)
		default:
			out = append(out, s)
		}
	}
	return out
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
