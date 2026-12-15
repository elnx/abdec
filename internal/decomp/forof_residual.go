package decomp

import "strings"

// recoverForOfStmts finishes iterator recovery after method emission. Loops
// emitted as structured while statements were handled as they were built;
// this pass cleans remaining compiler close protocol in sibling statement
// lists (including close handlers emitted after a recovered loop), recurses
// into nested bodies, and recovers flat labeled iterator loops whose done
// guard exits through the enclosing loop.
func (d *dctx) recoverForOfStmts(stmts []Stmt) []Stmt {
	proto := newForOfProtocol(stmts)
	stmts = forOfRewriteList(d, stmts, proto, false, false)
	stmts = forOfPruneDeadTempAssigns(stmts)
	return forOfDropOrphanFixupLabels(stmts)
}

func forOfRewriteList(d *dctx, stmts []Stmt, proto *forOfProtocol, inLoop, inCatch bool) []Stmt {
	if len(stmts) == 0 {
		return stmts
	}
	// Transform nested statement lists first so protocol wrappers inside a
	// loop body are gone before flat labeled-loop recovery runs on it.
	prepared := make([]Stmt, 0, len(stmts))
	for _, s := range stmts {
		switch x := s.(type) {
		case *If:
			cp := *x
			cp.Then = forOfRewriteList(d, x.Then, proto, inLoop, inCatch)
			cp.Else = forOfRewriteList(d, x.Else, proto, inLoop, inCatch)
			prepared = append(prepared, &cp)
		case *While:
			cp := *x
			cp.Body = forOfRewriteList(d, x.Body, proto, true, inCatch)
			prepared = append(prepared, &cp)
		case *DoWhile:
			cp := *x
			cp.Body = forOfRewriteList(d, x.Body, proto, true, inCatch)
			prepared = append(prepared, &cp)
		case *For:
			cp := *x
			cp.Init = forOfRewriteList(d, x.Init, proto, inLoop, inCatch)
			cp.Post = forOfRewriteList(d, x.Post, proto, inLoop, inCatch)
			cp.Body = forOfRewriteList(d, x.Body, proto, true, inCatch)
			prepared = append(prepared, &cp)
		case *ForOf:
			cp := *x
			cp.Body = forOfRewriteList(d, x.Body, proto, true, inCatch)
			prepared = append(prepared, &cp)
		case *Switch:
			cp := *x
			cp.Cases = make([]SwitchCase, len(x.Cases))
			for i, c := range x.Cases {
				cp.Cases[i] = SwitchCase{Value: c.Value, Body: forOfRewriteList(d, c.Body, proto, inLoop, inCatch)}
			}
			prepared = append(prepared, &cp)
		case *Try:
			cp := *x
			cp.Body = forOfRewriteList(d, x.Body, proto, inLoop, inCatch)
			cp.Catches = make([]Catch, len(x.Catches))
			for i, h := range x.Catches {
				cp.Catches[i] = Catch{Type: h.Type, Param: h.Param, Body: forOfRewriteList(d, h.Body, proto, inLoop, true)}
			}
			cp.Finally = forOfRewriteList(d, x.Finally, proto, inLoop, inCatch)
			prepared = append(prepared, &cp)
		default:
			prepared = append(prepared, s)
		}
	}
	prepared = forOfRecoverFlatList(d, prepared, proto, inLoop, prepared)
	return forOfCleanStmtList(prepared, proto, inCatch)
}

// forOfRecoverFlatList recovers raw labeled iterator loops inside a statement
// list. The compiler emits this shape when an inner for-of spans protected
// ranges: the header label and guard use continue to leave the inner loop for
// the enclosing loop, and a trailing goto jumps back to the header.
func forOfRecoverFlatList(d *dctx, stmts []Stmt, proto *forOfProtocol, inLoop bool, avoid []Stmt) []Stmt {
	if !inLoop {
		return stmts
	}
	var out []Stmt
	for i := 0; i < len(stmts); {
		if loop, start, consumed, ok := forOfFlatLoopAt(d, stmts, i, proto, avoid); ok {
			out = append(out, loop)
			_ = start
			i += consumed
			continue
		}
		out = append(out, stmts[i])
		i++
	}
	if out == nil {
		return stmts
	}
	return out
}

func forOfFlatLoopAt(d *dctx, stmts []Stmt, i int, proto *forOfProtocol, avoid []Stmt) (*ForOf, int, int, bool) {
	setupIdx := -1
	labelIdx := i
	if _, ok := stmts[i].(*Label); !ok {
		if i+1 >= len(stmts) {
			return nil, 0, 0, false
		}
		if _, ok := stmts[i+1].(*Label); !ok {
			return nil, 0, 0, false
		}
		_, value, ok := forOfBindStmt(stmts[i])
		if !ok || value == nil {
			return nil, 0, 0, false
		}
		if _, ok := forOfIterRawArg(value); !ok {
			return nil, 0, 0, false
		}
		setupIdx = i
		labelIdx = i + 1
	}
	label, ok := stmts[labelIdx].(*Label)
	if !ok || labelIdx+2 >= len(stmts) {
		return nil, 0, 0, false
	}
	res, ok := forOfResultCall(stmts[labelIdx+1])
	if !ok || res.name == "" || res.iterable == nil {
		return nil, 0, 0, false
	}
	guard, ok := stmts[labelIdx+2].(*If)
	if !ok || len(guard.Else) != 0 || len(guard.Then) != 1 {
		return nil, 0, 0, false
	}
	if _, ok := guard.Then[0].(*Continue); !ok {
		return nil, 0, 0, false
	}
	if !forOfDoneCond(guard.Cond, res.name) {
		return nil, 0, 0, false
	}
	setupName := ""
	if setupIdx >= 0 {
		name, value, _ := forOfBindStmt(stmts[setupIdx])
		arg, ok := forOfIterRawArg(value)
		if !ok || !forOfSameIterable(&Raw{Text: arg}, res.iterable) {
			return nil, 0, 0, false
		}
		setupName = name
	}
	back := -1
	for j := labelIdx + 3; j < len(stmts); j++ {
		switch x := stmts[j].(type) {
		case *Goto:
			if x.Name != label.Name {
				return nil, 0, 0, false
			}
			back = j
			j = len(stmts)
		case *Label:
			return nil, 0, 0, false
		}
		if back >= 0 {
			break
		}
	}
	if back < 0 {
		return nil, 0, 0, false
	}
	bodyEnd := back
	for bodyEnd > labelIdx+3 {
		c, ok := stmts[bodyEnd-1].(*Comment)
		if !ok || !strings.HasPrefix(c.Text, "unstructured jump to block ") {
			break
		}
		bodyEnd--
	}
	bodyRaw := stmts[labelIdx+3 : bodyEnd]
	if forOfFlatUnsafeControl(bodyRaw) {
		return nil, 0, 0, false
	}
	elem := forOfFreshNameAvoid(d, bodyRaw, avoid, "v")
	newBody := make([]Stmt, 0, len(bodyRaw))
	for _, s := range forOfCleanBody(bodyRaw, proto) {
		newBody = append(newBody, forOfSubstValueStmt(s, res.name, elem))
	}
	newBody = forOfPruneDeadStores(d, newBody)
	for _, name := range []string{setupName, res.name} {
		if name != "" && forOfMentionsStmts(newBody, name) {
			return nil, 0, 0, false
		}
	}
	if forOfHasProtocolCall(newBody) {
		return nil, 0, 0, false
	}
	start := labelIdx
	if setupIdx >= 0 {
		start = setupIdx
	}
	consumed := back - start + 1
	return &ForOf{Decl: elem, Iterable: res.iterable, Body: newBody}, start, consumed, true
}

func forOfDoneCond(e Expr, resultName string) bool {
	if u, ok := e.(*Un); ok && u.Op == "!!" {
		e = u.X
	}
	p, ok := e.(*Prop)
	return ok && p.Name == "done" && isVar(p.Obj, resultName)
}

// forOfFlatUnsafeControl rejects flat loop bodies containing control flow
// whose target would change when the flat loop becomes a structured loop.
func forOfFlatUnsafeControl(stmts []Stmt) bool {
	for _, s := range stmts {
		switch x := s.(type) {
		case *Break, *Continue, *labeledBreak, *labeledContinue, *Goto, *Label:
			return true
		case *RawStmt:
			if strings.Contains(x.Text, "goto ") {
				return true
			}
		case *If:
			if forOfFlatUnsafeControl(x.Then) || forOfFlatUnsafeControl(x.Else) {
				return true
			}
		case *While, *DoWhile, *For, *ForOf, *Switch:
			return true
		case *Try:
			if forOfFlatUnsafeControl(x.Body) {
				return true
			}
			for _, h := range x.Catches {
				if forOfFlatUnsafeControl(h.Body) {
					return true
				}
			}
			if forOfFlatUnsafeControl(x.Finally) {
				return true
			}
		}
	}
	return false
}

// forOfCleanStmtList drops compiler iterator-close diagnostics left at a
// statement-list level, including close protocol emitted after a loop. Real
// user statements and user try/catch clauses are preserved.
func forOfCleanStmtList(stmts []Stmt, proto *forOfProtocol, inCatch bool) []Stmt {
	drop := map[int]bool{}
	for i := range stmts {
		c, ok := stmts[i].(*Comment)
		if !ok || !forOfUnstructuredCatchComment(c.Text) {
			continue
		}
		if i+1 >= len(stmts) {
			continue
		}
		th, ok := stmts[i+1].(*Throw)
		if !ok || !proto.protocolStmt(th, "$exception") {
			continue
		}
		if !inCatch {
			drop[i] = true
			drop[i+1] = true
			continue
		}
		j := i + 2
		for j < len(stmts) {
			if l, ok := stmts[j].(*Let); ok && l.Value == nil {
				j++
				continue
			}
			break
		}
		if j < len(stmts) {
			if _, ok := stmts[j].(*ForOf); ok {
				drop[i] = true
				drop[i+1] = true
			}
		}
	}
	out := make([]Stmt, 0, len(stmts))
	for i, s := range stmts {
		if drop[i] {
			continue
		}
		switch x := s.(type) {
		case *Comment:
			if proto.noisyComment(x.Text) {
				continue
			}
			if forOfUnstructuredCatchComment(x.Text) && forOfListStartsWithCloseNoise(stmts[i+1:], proto) {
				continue
			}
		case *Try:
			if proto.closeProtocolTry(x) {
				continue
			}
		}
		out = append(out, s)
	}
	if len(out) == len(stmts) {
		return stmts
	}
	return out
}

// forOfPruneDeadTempAssigns drops pure assignments to compiler temporaries
// that are not read anywhere in the method. Loop recovery leaves materialized
// register spills after a removed iterator setup; they can name temporaries
// that no longer exist.
func forOfPruneDeadTempAssigns(stmts []Stmt) []Stmt {
	counts := map[string]int{}
	forOfCollectReads(stmts, counts)
	return forOfDropDeadTempAssignsList(stmts, counts)
}

func forOfDropDeadTempAssignsList(stmts []Stmt, counts map[string]int) []Stmt {
	out := make([]Stmt, 0, len(stmts))
	for _, s := range stmts {
		if a, ok := s.(*Assign); ok {
			if v, ok := a.Target.(*Var); ok && (forLooksLikeTemp(v.Name) || strings.HasPrefix(v.Name, "$")) &&
				counts[v.Name] == 0 && pureExpr(a.Value) {
				continue
			}
		}
		switch x := s.(type) {
		case *If:
			cp := *x
			cp.Then = forOfDropDeadTempAssignsList(x.Then, counts)
			cp.Else = forOfDropDeadTempAssignsList(x.Else, counts)
			s = &cp
		case *While:
			cp := *x
			cp.Body = forOfDropDeadTempAssignsList(x.Body, counts)
			s = &cp
		case *DoWhile:
			cp := *x
			cp.Body = forOfDropDeadTempAssignsList(x.Body, counts)
			s = &cp
		case *For:
			cp := *x
			cp.Init = forOfDropDeadTempAssignsList(x.Init, counts)
			cp.Post = forOfDropDeadTempAssignsList(x.Post, counts)
			cp.Body = forOfDropDeadTempAssignsList(x.Body, counts)
			s = &cp
		case *ForOf:
			cp := *x
			cp.Body = forOfDropDeadTempAssignsList(x.Body, counts)
			s = &cp
		case *Switch:
			cp := *x
			cp.Cases = make([]SwitchCase, len(x.Cases))
			for i, c := range x.Cases {
				cp.Cases[i] = SwitchCase{Value: c.Value, Body: forOfDropDeadTempAssignsList(c.Body, counts)}
			}
			s = &cp
		case *Try:
			cp := *x
			cp.Body = forOfDropDeadTempAssignsList(x.Body, counts)
			cp.Catches = make([]Catch, len(x.Catches))
			for i, h := range x.Catches {
				cp.Catches[i] = Catch{Type: h.Type, Param: h.Param, Body: forOfDropDeadTempAssignsList(h.Body, counts)}
			}
			cp.Finally = forOfDropDeadTempAssignsList(x.Finally, counts)
			s = &cp
		}
		out = append(out, s)
	}
	return out
}

func forOfCollectReads(stmts []Stmt, counts map[string]int) {
	for _, s := range stmts {
		switch x := s.(type) {
		case *Let:
			forOfCountExprReads(x.Value, counts)
		case *Assign:
			if _, ok := x.Target.(*Var); !ok {
				forOfCountExprReads(x.Target, counts)
			}
			forOfCountExprReads(x.Value, counts)
		case *ExprStmt:
			forOfCountExprReads(x.Value, counts)
		case *Return:
			forOfCountExprReads(x.Value, counts)
		case *Throw:
			forOfCountExprReads(x.Value, counts)
		case *If:
			forOfCountExprReads(x.Cond, counts)
			forOfCollectReads(x.Then, counts)
			forOfCollectReads(x.Else, counts)
		case *While:
			forOfCountExprReads(x.Cond, counts)
			forOfCollectReads(x.Body, counts)
		case *DoWhile:
			forOfCountExprReads(x.Cond, counts)
			forOfCollectReads(x.Body, counts)
		case *For:
			forOfCollectReads(x.Init, counts)
			forOfCountExprReads(x.Cond, counts)
			forOfCollectReads(x.Post, counts)
			forOfCollectReads(x.Body, counts)
		case *ForOf:
			forOfCountExprReads(x.Iterable, counts)
			forOfCollectReads(x.Body, counts)
		case *Switch:
			forOfCountExprReads(x.Discriminant, counts)
			for _, c := range x.Cases {
				forOfCountExprReads(c.Value, counts)
				forOfCollectReads(c.Body, counts)
			}
		case *Try:
			forOfCollectReads(x.Body, counts)
			for _, h := range x.Catches {
				forOfCollectReads(h.Body, counts)
			}
			forOfCollectReads(x.Finally, counts)
		case *RawStmt:
			for i := 0; i < len(x.Text); {
				if !forOfIdentByte(x.Text[i]) {
					i++
					continue
				}
				j := i + 1
				for j < len(x.Text) && forOfIdentByte(x.Text[j]) {
					j++
				}
				counts[x.Text[i:j]]++
				i = j
			}
		}
	}
}

func forOfCountExprReads(e Expr, counts map[string]int) {
	if e == nil {
		return
	}
	forOfWalkExpr(e, func(x Expr) {
		switch v := x.(type) {
		case *Var:
			counts[v.Name]++
		case *Raw:
			for i := 0; i < len(v.Text); {
				if !forOfIdentByte(v.Text[i]) {
					i++
					continue
				}
				j := i + 1
				for j < len(v.Text) && forOfIdentByte(v.Text[j]) {
					j++
				}
				counts[v.Text[i:j]]++
				i = j
			}
		}
	})
}

// forOfDropOrphanFixupLabels removes fallback labels that were appended for
// gotos inside a loop body that recovery has since folded away.
func forOfDropOrphanFixupLabels(stmts []Stmt) []Stmt {
	refs := map[string]bool{}
	forOfWalkStmts(stmts, func(s Stmt) {
		if g, ok := s.(*Goto); ok {
			refs[g.Name] = true
		}
	})
	if len(stmts) == 0 {
		return stmts
	}
	return forOfDropLabelsInList(stmts, refs)
}

func forOfDropLabelsInList(stmts []Stmt, refs map[string]bool) []Stmt {
	out := make([]Stmt, 0, len(stmts))
	for _, s := range stmts {
		switch x := s.(type) {
		case *Label:
			if x.Note == "jump target outside the structured walk" && !refs[x.Name] {
				continue
			}
		case *If:
			cp := *x
			cp.Then = forOfDropLabelsInList(x.Then, refs)
			cp.Else = forOfDropLabelsInList(x.Else, refs)
			s = &cp
		case *While:
			cp := *x
			cp.Body = forOfDropLabelsInList(x.Body, refs)
			s = &cp
		case *DoWhile:
			cp := *x
			cp.Body = forOfDropLabelsInList(x.Body, refs)
			s = &cp
		case *For:
			cp := *x
			cp.Init = forOfDropLabelsInList(x.Init, refs)
			cp.Post = forOfDropLabelsInList(x.Post, refs)
			cp.Body = forOfDropLabelsInList(x.Body, refs)
			s = &cp
		case *ForOf:
			cp := *x
			cp.Body = forOfDropLabelsInList(x.Body, refs)
			s = &cp
		case *Switch:
			cp := *x
			cp.Cases = make([]SwitchCase, len(x.Cases))
			for i, c := range x.Cases {
				cp.Cases[i] = SwitchCase{Value: c.Value, Body: forOfDropLabelsInList(c.Body, refs)}
			}
			s = &cp
		case *Try:
			cp := *x
			cp.Body = forOfDropLabelsInList(x.Body, refs)
			cp.Catches = make([]Catch, len(x.Catches))
			for i, h := range x.Catches {
				cp.Catches[i] = Catch{Type: h.Type, Param: h.Param, Body: forOfDropLabelsInList(h.Body, refs)}
			}
			cp.Finally = forOfDropLabelsInList(x.Finally, refs)
			s = &cp
		}
		out = append(out, s)
	}
	return out
}

func forOfListStartsWithCloseNoise(stmts []Stmt, proto *forOfProtocol) bool {
	for _, s := range stmts {
		switch x := s.(type) {
		case *Comment:
			if forOfUnstructuredCatchComment(x.Text) {
				continue
			}
			return proto.noisyComment(x.Text)
		case *Try:
			return proto.closeProtocolTry(x)
		default:
			return false
		}
	}
	return false
}
