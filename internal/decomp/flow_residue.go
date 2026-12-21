package decomp

import (
	"maps"
	"slices"
	"strings"
)

// dropFlowResidue removes compiler-only iterator protocol residue and the
// duplicate property-read statements left when a dead accumulator store is
// discarded. The pass is fail-closed: it only recognizes exact protocol
// intrinsic shapes or a standalone read that is immediately re-tested by the
// following condition.
func dropFlowResidue(stmts []Stmt) []Stmt {
	if len(stmts) == 0 {
		return stmts
	}
	if flowHasProtocolResidue(stmts) {
		if out, changed := dropProtocolResidueList(stmts, nil); changed {
			stmts = out
		}
	}
	return dropDuplicateReadResidueList(stmts)
}

func flowHasProtocolResidue(stmts []Stmt) bool {
	found := false
	forEachStmt(stmts, func(s Stmt) {
		if found {
			return
		}
		switch x := s.(type) {
		case *Assign:
			if v, ok := x.Target.(*Var); ok && flowTempTargetName(v.Name) && flowProtocolResidueExpr(x.Value) {
				found = true
			}
		case *ExprStmt:
			if flowProtocolResidueExpr(x.Value) {
				found = true
			}
		}
	})
	return found
}

func cloneFlowCounts(in map[string]int) map[string]int {
	out := make(map[string]int, len(in))
	maps.Copy(out, in)
	return out
}

// dropProtocolResidueList removes dead assignments/declarations and standalone
// statements that evaluate only compiler iterator setup. Future reads are
// threaded backward through the list so reads that occur before the spill (for
// example the recovered loop's iterable) do not keep it alive.
func dropProtocolResidueList(stmts []Stmt, outerFuture map[string]int) ([]Stmt, bool) {
	if len(stmts) == 0 {
		return stmts, false
	}
	cur := cloneFlowCounts(outerFuture)
	rev := make([]Stmt, 0, len(stmts))
	changed := false
	for _, s := range slices.Backward(stmts) {
		ns, childChanged := dropProtocolResidueChildren(s, cur)
		if childChanged {
			changed = true
		}
		if dropProtocolResidueStmt(ns, cur) {
			changed = true
			continue
		}
		rev = append(rev, ns)
		flowCountStmtReads(ns, cur)
	}
	if !changed {
		return stmts, false
	}
	out := make([]Stmt, len(rev))
	for i := range rev {
		out[len(rev)-1-i] = rev[i]
	}
	return out, true
}

func dropProtocolResidueChildren(s Stmt, future map[string]int) (Stmt, bool) {
	switch x := s.(type) {
	case *If:
		thenOut, c1 := dropProtocolResidueList(x.Then, future)
		elseOut, c2 := dropProtocolResidueList(x.Else, future)
		if !c1 && !c2 {
			return s, false
		}
		cp := *x
		cp.Then = thenOut
		cp.Else = elseOut
		return &cp, true
	case *While:
		bodyFuture := flowLoopBodyFuture(x, future)
		body, c := dropProtocolResidueList(x.Body, bodyFuture)
		if !c {
			return s, false
		}
		cp := *x
		cp.Body = body
		return &cp, true
	case *DoWhile:
		bodyFuture := flowLoopBodyFuture(x, future)
		body, c := dropProtocolResidueList(x.Body, bodyFuture)
		if !c {
			return s, false
		}
		cp := *x
		cp.Body = body
		return &cp, true
	case *For:
		bodyFuture := flowLoopBodyFuture(x, future)
		body, c := dropProtocolResidueList(x.Body, bodyFuture)
		if !c {
			return s, false
		}
		cp := *x
		cp.Body = body
		return &cp, true
	case *ForOf:
		bodyFuture := flowLoopBodyFuture(x, future)
		body, c := dropProtocolResidueList(x.Body, bodyFuture)
		if !c {
			return s, false
		}
		cp := *x
		cp.Body = body
		return &cp, true
	case *Switch:
		shared := cloneFlowCounts(future)
		flowCountStmtReads(x, shared)
		cp := *x
		cp.Cases = make([]SwitchCase, len(x.Cases))
		changed := false
		for i, cse := range x.Cases {
			body, c := dropProtocolResidueList(cse.Body, shared)
			changed = changed || c
			cp.Cases[i] = SwitchCase{Value: cse.Value, Body: body}
		}
		if !changed {
			return s, false
		}
		return &cp, true
	case *Try:
		post := cloneFlowCounts(future)
		for i := range x.Catches {
			flowCountStmtsReads(x.Catches[i].Body, post)
		}
		flowCountStmtsReads(x.Finally, post)
		bodyOut, c1 := dropProtocolResidueList(x.Body, post)
		catchFuture := cloneFlowCounts(future)
		flowCountStmtsReads(x.Finally, catchFuture)
		cp := *x
		cp.Catches = make([]Catch, len(x.Catches))
		changed := c1
		for i, h := range x.Catches {
			body, c := dropProtocolResidueList(h.Body, catchFuture)
			changed = changed || c
			cp.Catches[i] = Catch{Type: h.Type, Param: h.Param, Body: body}
		}
		finallyOut, c2 := dropProtocolResidueList(x.Finally, future)
		changed = changed || c2
		if !changed {
			return s, false
		}
		cp.Body = bodyOut
		cp.Finally = finallyOut
		return &cp, true
	}
	return s, false
}

func flowLoopBodyFuture(s Stmt, future map[string]int) map[string]int {
	out := cloneFlowCounts(future)
	flowCountStmtReads(s, out)
	return out
}

func dropProtocolResidueStmt(s Stmt, future map[string]int) bool {
	switch x := s.(type) {
	case *Assign:
		v, ok := x.Target.(*Var)
		if !ok || !flowTempTargetName(v.Name) || future[v.Name] != 0 {
			return false
		}
		return flowProtocolResidueExpr(x.Value)
	case *ExprStmt:
		return flowProtocolResidueExpr(x.Value)
	}
	return false
}

func flowTempTargetName(name string) bool {
	if name == "" || strings.HasPrefix(name, "$lex") || strings.HasPrefix(name, "$capture") {
		return false
	}
	return forLooksLikeTemp(name) || strings.HasPrefix(name, "$")
}

// flowProtocolResidueExpr recognizes an unused compiler iterator protocol
// expression: getIterator/getPropIterator applied to a simple read, optionally
// projected through .next/.done. A protocol call whose argument contains user
// calls or operators is not residue and is kept.
func flowProtocolResidueExpr(e Expr) bool {
	switch x := e.(type) {
	case *Prop:
		if x.Name != "next" && x.Name != "done" {
			return false
		}
		return flowProtocolCallExpr(x.Obj)
	case *Call:
		if len(x.Args) != 0 {
			return false
		}
		p, ok := x.Callee.(*Prop)
		if !ok || p.Name != "next" {
			return false
		}
		return flowProtocolCallExpr(p.Obj)
	case *Raw:
		return flowRawProtocolResidue(x.Text)
	case *ProtocolExpr:
		return (x.Kind == ProtocolIterator || x.Kind == ProtocolPropIterator) && flowSimpleReadText(exprString(x.Target))
	}
	return false
}

func flowProtocolCallExpr(e Expr) bool {
	switch x := e.(type) {
	case *ProtocolExpr:
		if x.Kind != ProtocolIterator && x.Kind != ProtocolPropIterator {
			return false
		}
		return flowSimpleReadText(exprString(x.Target))
	case *Raw:
		return flowProtocolCallRaw(x.Text)
	}
	return false
}

func flowRawProtocolResidue(text string) bool {
	t := strings.TrimSpace(text)
	for _, suffix := range []string{".next()", ".next", ".done"} {
		if base, ok := strings.CutSuffix(t, suffix); ok {
			t = strings.TrimSpace(base)
			break
		}
	}
	return flowProtocolCallRaw(t)
}

func flowProtocolCallRaw(text string) bool {
	raw := &Raw{Text: text}
	for _, name := range []string{"getiterator", "getpropiterator"} {
		args, ok := forOfRawArgs(raw, name)
		if !ok {
			continue
		}
		if name == "getiterator" && len(args) == 2 && args[1] == "0" {
			args = args[:1]
		}
		if len(args) != 1 || !flowSimpleReadText(args[0]) {
			return false
		}
		return true
	}
	return false
}

// flowSimpleReadText reports whether a protocol argument is a plain read chain
// with no calls, operators or literals that could carry effects.
func flowSimpleReadText(text string) bool {
	t := strings.TrimSpace(text)
	if t == "" {
		return false
	}
	for _, c := range t {
		switch c {
		case '(', ')', '+', '-', '*', '/', '%', '<', '>', '=', '!', '&', '|', '?', '^', '~', ',', ';', ':':
			return false
		}
	}
	return true
}

// dropDuplicateReadResidue removes a standalone pure property/index read when
// the very next non-comment statement tests the exact same expression. The
// compiler materializes a condition read into a dead register and the
// decompiled condition re-emits the read; keeping the statement duplicates the
// accessor evaluation that the bytecode performed once.
func dropDuplicateReadResidueList(stmts []Stmt) []Stmt {
	if len(stmts) == 0 {
		return stmts
	}
	var out []Stmt
	changed := false
	flush := func(upto int) {
		if out == nil {
			out = make([]Stmt, 0, len(stmts))
			out = append(out, stmts[:upto]...)
		}
	}
	for i := range stmts {
		s := stmts[i]
		if ex, ok := s.(*ExprStmt); ok && flowStandaloneReadResidue(ex.Value) {
			next := -1
			for j := i + 1; j < len(stmts); j++ {
				if _, ok := stmts[j].(*Comment); ok {
					continue
				}
				next = j
				break
			}
			if next >= 0 && flowStmtTestsExpr(stmts[next], ex.Value) {
				flush(i)
				changed = true
				continue
			}
		}
		ns := dropDuplicateReadResidueStmt(s)
		if ns != s {
			flush(i)
			changed = true
		}
		if out != nil {
			out = append(out, ns)
		}
	}
	if !changed {
		return stmts
	}
	return out
}

func dropDuplicateReadResidueStmt(s Stmt) Stmt {
	switch x := s.(type) {
	case *If:
		nd := dropDuplicateReadResidueList(x.Then)
		ne := dropDuplicateReadResidueList(x.Else)
		if len(nd) == len(x.Then) && len(ne) == len(x.Else) {
			return s
		}
		cp := *x
		cp.Then = nd
		cp.Else = ne
		return &cp
	case *While:
		body := dropDuplicateReadResidueList(x.Body)
		if len(body) == len(x.Body) {
			return s
		}
		cp := *x
		cp.Body = body
		return &cp
	case *DoWhile:
		body := dropDuplicateReadResidueList(x.Body)
		if len(body) == len(x.Body) {
			return s
		}
		cp := *x
		cp.Body = body
		return &cp
	case *For:
		init := dropDuplicateReadResidueList(x.Init)
		post := dropDuplicateReadResidueList(x.Post)
		body := dropDuplicateReadResidueList(x.Body)
		if len(init) == len(x.Init) && len(post) == len(x.Post) && len(body) == len(x.Body) {
			return s
		}
		cp := *x
		cp.Init = init
		cp.Post = post
		cp.Body = body
		return &cp
	case *ForOf:
		body := dropDuplicateReadResidueList(x.Body)
		if len(body) == len(x.Body) {
			return s
		}
		cp := *x
		cp.Body = body
		return &cp
	case *Switch:
		cp := *x
		cp.Cases = make([]SwitchCase, len(x.Cases))
		changed := false
		for i, cse := range x.Cases {
			body := dropDuplicateReadResidueList(cse.Body)
			changed = changed || len(body) != len(cse.Body)
			cp.Cases[i] = SwitchCase{Value: cse.Value, Body: body}
		}
		if !changed {
			return s
		}
		return &cp
	case *Try:
		body := dropDuplicateReadResidueList(x.Body)
		cp := *x
		cp.Catches = make([]Catch, len(x.Catches))
		changed := len(body) != len(x.Body)
		for i, h := range x.Catches {
			hb := dropDuplicateReadResidueList(h.Body)
			changed = changed || len(hb) != len(h.Body)
			cp.Catches[i] = Catch{Type: h.Type, Param: h.Param, Body: hb}
		}
		fin := dropDuplicateReadResidueList(x.Finally)
		changed = changed || len(fin) != len(x.Finally)
		if !changed {
			return s
		}
		cp.Body = body
		cp.Finally = fin
		return &cp
	}
	return s
}

func flowStandaloneReadResidue(e Expr) bool {
	switch e.(type) {
	case *Prop, *Index:
	default:
		return false
	}
	return flowReadChainExpr(e)
}

func flowReadChainExpr(e Expr) bool {
	switch x := e.(type) {
	case *Var:
		return x.Name != ""
	case *Const:
		return true
	case *Prop:
		return flowReadChainExpr(x.Obj)
	case *Index:
		return flowReadChainExpr(x.Obj) && flowReadChainExpr(x.Idx)
	}
	return false
}

func flowStmtTestsExpr(s Stmt, target Expr) bool {
	var cond Expr
	switch x := s.(type) {
	case *If:
		cond = x.Cond
	case *While:
		cond = x.Cond
	default:
		return false
	}
	if cond == nil {
		return false
	}
	found := false
	walkBody([]Stmt{&ExprStmt{Value: cond}}, func(e Expr) {
		if !found && e != nil && exprEqual(e, target) {
			found = true
		}
	}, nil)
	return found
}

func flowCountStmtsReads(stmts []Stmt, counts map[string]int) {
	for _, s := range stmts {
		flowCountStmtReads(s, counts)
	}
}

func flowCountStmtReads(s Stmt, counts map[string]int) {
	switch x := s.(type) {
	case *Let:
		flowCountExprReads(x.Value, counts)
	case *Assign:
		if _, ok := x.Target.(*Var); !ok {
			flowCountExprReads(x.Target, counts)
		}
		flowCountExprReads(x.Value, counts)
	case *ExprStmt:
		flowCountExprReads(x.Value, counts)
	case *Return:
		flowCountExprReads(x.Value, counts)
	case *Throw:
		flowCountExprReads(x.Value, counts)
	case *If:
		flowCountExprReads(x.Cond, counts)
		flowCountStmtsReads(x.Then, counts)
		flowCountStmtsReads(x.Else, counts)
	case *While:
		flowCountExprReads(x.Cond, counts)
		flowCountStmtsReads(x.Body, counts)
	case *DoWhile:
		flowCountStmtsReads(x.Body, counts)
		flowCountExprReads(x.Cond, counts)
	case *For:
		flowCountStmtsReads(x.Init, counts)
		flowCountExprReads(x.Cond, counts)
		flowCountStmtsReads(x.Post, counts)
		flowCountStmtsReads(x.Body, counts)
	case *ForOf:
		flowCountExprReads(x.Iterable, counts)
		flowCountStmtsReads(x.Body, counts)
	case *Switch:
		flowCountExprReads(x.Discriminant, counts)
		for _, c := range x.Cases {
			flowCountExprReads(c.Value, counts)
			flowCountStmtsReads(c.Body, counts)
		}
	case *Try:
		flowCountStmtsReads(x.Body, counts)
		for _, h := range x.Catches {
			flowCountStmtsReads(h.Body, counts)
		}
		flowCountStmtsReads(x.Finally, counts)
	case *RawStmt:
		flowAddRawIdents(x.Text, counts)
	}
}

func flowCountExprReads(e Expr, counts map[string]int) {
	switch x := e.(type) {
	case nil:
	case *Var:
		counts[x.Name]++
	case *Raw:
		flowAddRawIdents(x.Text, counts)
	case *Prop:
		flowCountExprReads(x.Obj, counts)
	case *Index:
		flowCountExprReads(x.Obj, counts)
		flowCountExprReads(x.Idx, counts)
	case *Call:
		flowCountExprReads(x.Callee, counts)
		for _, a := range x.Args {
			flowCountExprReads(a, counts)
		}
	case *New:
		flowCountExprReads(x.Callee, counts)
		for _, a := range x.Args {
			flowCountExprReads(a, counts)
		}
	case *Bin:
		flowCountExprReads(x.L, counts)
		flowCountExprReads(x.R, counts)
	case *Un:
		flowCountExprReads(x.X, counts)
	case *Ternary:
		flowCountExprReads(x.Cond, counts)
		flowCountExprReads(x.Then, counts)
		flowCountExprReads(x.Else, counts)
	case *ObjectLit:
		for _, f := range x.Fields {
			flowCountExprReads(f.Value, counts)
		}
	case *ArrayLit:
		for _, el := range x.Elems {
			flowCountExprReads(el, counts)
		}
	case *Await:
		flowCountExprReads(x.X, counts)
	case *Cast:
		flowCountExprReads(x.X, counts)
	case *ProtocolExpr:
		flowCountExprReads(x.Target, counts)
	case *Arrow:
		if x.Result != nil {
			flowCountExprReads(x.Result, counts)
		} else {
			flowCountStmtsReads(x.Body, counts)
		}
	}
}

func flowAddRawIdents(text string, counts map[string]int) {
	for i := 0; i < len(text); {
		if !forOfIdentByte(text[i]) {
			i++
			continue
		}
		j := i + 1
		for j < len(text) && forOfIdentByte(text[j]) {
			j++
		}
		counts[text[i:j]]++
		i = j
	}
}
