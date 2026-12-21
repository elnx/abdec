package decomp

import (
	"slices"
	"strings"
)

// recoverForOfStmts finishes iterator recovery after method emission. Loops
// emitted as structured while statements were handled as they were built;
// this pass cleans remaining compiler close protocol in sibling statement
// lists (including close handlers emitted after a recovered loop), recurses
// into nested bodies, and recovers flat labeled iterator loops whose done
// guard exits through the enclosing loop.
func (d *dctx) recoverForOfStmts(stmts []Stmt) []Stmt {
	proto := newForOfProtocol(stmts)
	stmts = forOfRewriteList(d, stmts, proto, false, false, nil)
	stmts = forOfPruneDeadTempAssigns(stmts, proto)
	stmts = forOfDropUnusedIteratorSetups(stmts, proto)
	stmts = dropFlowResidue(stmts)
	return forOfDropOrphanFixupLabels(stmts)
}

// forOfImmediateLabels returns the labels execution can reach immediately after
// statement index k in stmts without running an executable statement. An empty
// result means the next executable statement is unknown from this list alone,
// so the caller's own after set applies only when the list ends.
func forOfImmediateLabels(stmts []Stmt, k int, after map[string]bool) map[string]bool {
	out := map[string]bool{}
	for j := k + 1; j < len(stmts); j++ {
		switch x := stmts[j].(type) {
		case *Comment:
			continue
		case *Label:
			out[x.Name] = true
			continue
		}
		return out
	}
	for name := range after {
		out[name] = true
	}
	return out
}

func forOfRewriteList(d *dctx, stmts []Stmt, proto *forOfProtocol, inLoop, inCatch bool, after map[string]bool) []Stmt {
	if len(stmts) == 0 {
		return stmts
	}
	// Transform nested statement lists first so protocol wrappers inside a
	// loop body are gone before flat labeled-loop recovery runs on it.
	prepared := make([]Stmt, 0, len(stmts))
	for k, s := range stmts {
		nextAfter := forOfImmediateLabels(stmts, k, after)
		switch x := s.(type) {
		case *If:
			cp := *x
			cp.Then = forOfRewriteList(d, x.Then, proto, inLoop, inCatch, nextAfter)
			cp.Else = forOfRewriteList(d, x.Else, proto, inLoop, inCatch, nextAfter)
			prepared = append(prepared, &cp)
		case *While:
			cp := *x
			cp.Body = forOfRewriteList(d, x.Body, proto, true, inCatch, nil)
			prepared = append(prepared, &cp)
		case *DoWhile:
			cp := *x
			cp.Body = forOfRewriteList(d, x.Body, proto, true, inCatch, nil)
			prepared = append(prepared, &cp)
		case *For:
			cp := *x
			cp.Init = forOfRewriteList(d, x.Init, proto, inLoop, inCatch, nextAfter)
			cp.Post = forOfRewriteList(d, x.Post, proto, inLoop, inCatch, nextAfter)
			cp.Body = forOfRewriteList(d, x.Body, proto, true, inCatch, nil)
			prepared = append(prepared, &cp)
		case *ForOf:
			cp := *x
			cp.Body = forOfRewriteList(d, x.Body, proto, true, inCatch, nil)
			prepared = append(prepared, &cp)
		case *Switch:
			cp := *x
			cp.Cases = make([]SwitchCase, len(x.Cases))
			for i, c := range x.Cases {
				cp.Cases[i] = SwitchCase{Value: c.Value, Body: forOfRewriteList(d, c.Body, proto, inLoop, inCatch, nextAfter)}
			}
			prepared = append(prepared, &cp)
		case *Try:
			cp := *x
			cp.Body = forOfRewriteList(d, x.Body, proto, inLoop, inCatch, nextAfter)
			cp.Catches = make([]Catch, len(x.Catches))
			for i, h := range x.Catches {
				cp.Catches[i] = Catch{Type: h.Type, Param: h.Param, Body: forOfRewriteList(d, h.Body, proto, inLoop, true, nextAfter)}
			}
			cp.Finally = forOfRewriteList(d, x.Finally, proto, inLoop, inCatch, nextAfter)
			prepared = append(prepared, &cp)
		default:
			prepared = append(prepared, s)
		}
	}
	prepared = forOfRecoverMarkerLoops(d, prepared, proto, prepared)
	prepared = forOfRecoverLabeledLoops(d, prepared, proto, after)
	if inLoop {
		prepared = forOfRecoverFlatList(d, prepared, proto, inLoop, prepared)
		prepared = forOfDropRawBreakCloseGuards(prepared, proto)
		prepared = forOfDropBreakCloseGuards(prepared, proto)
	}
	prepared = forOfDropLoopSetupExprs(prepared)
	return forOfCleanStmtList(prepared, proto, inCatch)
}

// forOfDropRawBreakCloseGuards removes the label/goto spelling of the break
// close guard before goto-guard simplification turns it into an if statement:
//
//	if (!!flag) goto $L34;
//	// unstructured conditional jump: if (iter.return == undefined) goto block 34
//	let $t26 = iter.return();
//	$L34:
//	break;
//
// The guard is only dropped when the skip label is defined once and targeted
// only by this guard, the skipped block is just the close call and its
// diagnostic, and break/continue immediately follows the label. Everything is
// inside a loop body and the receiver is a proven iterator temporary.
func forOfDropRawBreakCloseGuards(stmts []Stmt, proto *forOfProtocol) []Stmt {
	drop := map[int]bool{}
	for i := range stmts {
		x, ok := stmts[i].(*If)
		if !ok || len(x.Else) != 0 || len(x.Then) != 1 {
			continue
		}
		g, ok := x.Then[0].(*Goto)
		if !ok || !strings.HasPrefix(g.Name, "$L") || !forOfRawCloseSkipCond(x.Cond) {
			continue
		}
		if forOfGotoCount(stmts, g.Name) != 1 || forOfLabelDefCount(stmts, g.Name) != 1 {
			continue
		}
		labelIdx := -1
		closeIdx := -1
		nonComment := 0
		bad := false
		sawMarker := false
		markerClose := false
		for j := i + 1; j < len(stmts); j++ {
			if l, ok := stmts[j].(*Label); ok && l.Name == g.Name {
				labelIdx = j
				break
			}
			if c, ok := stmts[j].(*Comment); ok {
				if strings.HasPrefix(c.Text, "unstructured conditional jump") {
					sawMarker = true
					if forOfMarkerCloseGuard(proto, c.Text) {
						markerClose = true
					}
				}
				continue
			}
			if nonComment > 0 {
				bad = true
				break
			}
			obj, ok := forOfCloseCallReceiver(stmts[j])
			if !ok {
				bad = true
				break
			}
			v, ok := obj.(*Var)
			if !ok || !proto.tempName(v.Name) {
				bad = true
				break
			}
			closeIdx = j
			nonComment++
		}
		if bad || labelIdx < 0 || !sawMarker || closeIdx < 0 && !markerClose {
			continue
		}
		next := -1
		for j := labelIdx + 1; j < len(stmts); j++ {
			if _, ok := stmts[j].(*Comment); ok {
				continue
			}
			next = j
			break
		}
		if next < 0 {
			continue
		}
		switch stmts[next].(type) {
		case *Break, *Continue:
		default:
			continue
		}
		for j := i; j <= labelIdx; j++ {
			drop[j] = true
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

func forOfRawCloseSkipCond(e Expr) bool {
	for {
		u, ok := e.(*Un)
		if !ok || u.Op != "!" && u.Op != "!!" {
			break
		}
		e = u.X
	}
	switch x := e.(type) {
	case *Var:
		return forLooksLikeTemp(x.Name)
	case *Const:
		return x.Text == "true" || x.Text == "false"
	}
	return false
}

// forOfDropBreakCloseGuards removes the compiler's explicit iterator-close
// guard emitted before break/continue inside a recovered loop body:
//
//	if (!flag) {
//	  // unstructured conditional jump: if (iter.return == undefined) goto block N
//	  iter.return();
//	}
//	break;
//
// Iteration semantics already close the iterator on break/continue, so the
// guard only duplicates that behavior. The condition must be a compiler close
// flag or a dead literal, the branch body must contain only the close call and
// its diagnostic, and the receiver must be a proven iterator temporary. A user
// call to .return() or a guard followed by real work is left untouched.
func forOfDropBreakCloseGuards(stmts []Stmt, proto *forOfProtocol) []Stmt {
	drop := map[int]bool{}
	for i := range stmts {
		x, ok := stmts[i].(*If)
		if !ok || len(x.Else) != 0 || !forOfBreakCloseGuard(x, proto) {
			continue
		}
		dead := forOfDeadFalseCond(x.Cond)
		if !dead {
			next := -1
			for j := i + 1; j < len(stmts); j++ {
				if _, ok := stmts[j].(*Comment); ok {
					continue
				}
				next = j
				break
			}
			if next < 0 {
				continue
			}
			switch stmts[next].(type) {
			case *Break, *Continue:
			default:
				continue
			}
		}
		drop[i] = true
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

// forOfBreakCloseGuard reports whether x is the compiler's conditional close
// guard around a single zero-argument .return() call on a proven iterator
// temporary, accompanied by its unstructured conditional jump diagnostic.
func forOfBreakCloseGuard(x *If, proto *forOfProtocol) bool {
	if x == nil || len(x.Then) == 0 {
		return false
	}
	if !forOfCloseFlagCond(x.Cond) && !forOfDeadFalseCond(x.Cond) {
		return false
	}
	var recv Expr
	sawMarker := false
	markerClose := false
	for _, s := range x.Then {
		if c, ok := s.(*Comment); ok {
			if strings.HasPrefix(c.Text, "unstructured conditional jump") {
				sawMarker = true
				if forOfMarkerCloseGuard(proto, c.Text) {
					markerClose = true
				}
			}
			continue
		}
		obj, ok := forOfCloseCallReceiver(s)
		if !ok {
			return false
		}
		if recv != nil && exprString(recv) != exprString(obj) {
			return false
		}
		recv = obj
	}
	if !sawMarker {
		return false
	}
	if recv == nil {
		// The close call itself may have been elided with the close protocol;
		// the diagnostic still names the guarded iterator temporary.
		return markerClose
	}
	v, ok := recv.(*Var)
	if !ok || !proto.tempName(v.Name) {
		return false
	}
	return true
}

func forOfCloseFlagCond(e Expr) bool {
	u, ok := e.(*Un)
	if !ok || u.Op != "!" {
		return false
	}
	switch x := u.X.(type) {
	case *Var:
		return forLooksLikeTemp(x.Name)
	case *Const:
		return x.Text == "true"
	}
	return false
}

func forOfDeadFalseCond(e Expr) bool {
	u, ok := e.(*Un)
	if !ok || u.Op != "!" {
		return false
	}
	c, ok := u.X.(*Const)
	return ok && c.Text == "true"
}

// forOfRecoverMarkerLoops recovers flat iterator loops whose termination test
// survived only as an "unstructured conditional jump" diagnostic. These loops
// are not confined to another loop: the header label and the explicit backedge
// to it prove the loop, so recovery may run at any statement-list level.
func forOfRecoverMarkerLoops(d *dctx, stmts []Stmt, proto *forOfProtocol, avoid []Stmt) []Stmt {
	var out []Stmt
	for i := 0; i < len(stmts); {
		if loop, _, consumed, ok := forOfMarkerLoopAt(d, stmts, i, proto, avoid); ok {
			out = append(out, loop)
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

// forOfMarkerLoopAt recovers the shape the compiler leaves when the done guard
// of a protected for-of body could not be structured:
//
//	$L8:
//	let $t1 = getIterator(xs).next();
//	// unstructured conditional jump: if (!!$t1.done) goto block 96
//	try { body } catch { iterator close }
//	goto $L8;
//
// Recovery requires the header label, the direct next() result binding, a done
// marker naming that result, and a top-level backedge to the label. The marker
// is the loop's only exit, so folding it into a for-of cannot move control
// flow. Header gotos become continue because the new loop is the destination
// they already targeted; any transfer whose destination would change with the
// new loop makes recovery refuse and keep the original statements.
func forOfMarkerLoopAt(d *dctx, stmts []Stmt, i int, proto *forOfProtocol, avoid []Stmt) (*ForOf, int, int, bool) {
	labelIdx := i
	if _, ok := stmts[i].(*Label); !ok {
		// One or two protocol bindings may precede the header label.
		for k := i; k < len(stmts) && k <= i+2; k++ {
			if _, ok := stmts[k].(*Label); ok {
				labelIdx = k
				break
			}
			name, value, bind := forOfBindStmt(stmts[k])
			if !bind || name == "" || value == nil {
				return nil, 0, 0, false
			}
			if _, ok := forOfIterRawArg(value); ok {
				continue
			}
			if p, ok := value.(*Prop); ok && p.Name == "next" {
				continue
			}
			return nil, 0, 0, false
		}
		if labelIdx == i {
			return nil, 0, 0, false
		}
	}
	label, ok := stmts[labelIdx].(*Label)
	if !ok || !strings.HasPrefix(label.Name, "$L") || labelIdx+3 >= len(stmts) {
		return nil, 0, 0, false
	}
	setupStart, setupIter, setupArg, setupNext, setupOK := forOfLabeledSetup(stmts, labelIdx)
	if labelIdx > i {
		if !setupOK || setupStart != i {
			return nil, 0, 0, false
		}
	} else if setupOK && setupStart < i {
		setupOK = false
	}
	res, ok := forOfResultCall(stmts[labelIdx+1])
	if !ok || res.name == "" {
		return nil, 0, 0, false
	}
	if res.nextName != "" {
		if !setupOK || setupNext == "" || res.nextName != setupNext {
			return nil, 0, 0, false
		}
	}
	if res.iterName != "" && setupOK && setupIter != "" && res.iterName != setupIter {
		return nil, 0, 0, false
	}
	iterable := res.iterable
	if iterable != nil && setupOK && setupArg != "" && !forOfSameIterable(&Raw{Text: setupArg}, iterable) {
		return nil, 0, 0, false
	}
	if iterable == nil {
		if !setupOK || setupArg == "" {
			return nil, 0, 0, false
		}
		iterable = &Raw{Text: setupArg}
	}
	marker, ok := stmts[labelIdx+2].(*Comment)
	if !ok || !forOfDoneMarkerCond(marker.Text, res.name) {
		return nil, 0, 0, false
	}
	bodyStart := labelIdx + 3
	back := -1
	for j := bodyStart; j < len(stmts) && back < 0; j++ {
		switch x := stmts[j].(type) {
		case *Goto:
			if x.Name == label.Name {
				back = j
			}
		case *Break, *Continue, *labeledBreak, *labeledContinue:
			return nil, 0, 0, false
		case *RawStmt:
			if strings.Contains(x.Text, "goto ") && !strings.Contains(x.Text, "goto "+label.Name) {
				return nil, 0, 0, false
			}
		}
	}
	if back <= bodyStart {
		return nil, 0, 0, false
	}
	bodyEnd := back
	for bodyEnd > bodyStart {
		c, ok := stmts[bodyEnd-1].(*Comment)
		if !ok || !strings.HasPrefix(c.Text, "unstructured jump to block ") {
			break
		}
		bodyEnd--
	}
	bodyRaw := stmts[bodyStart:bodyEnd]
	// Every reference to the header label must be inside the body except the
	// backedge itself, otherwise removing the label would strand a jump.
	if forOfGotoCount(avoid, label.Name) != forOfGotoCount(bodyRaw, label.Name)+1 {
		return nil, 0, 0, false
	}
	labels := map[string]bool{}
	forOfWalkStmts(bodyRaw, func(s Stmt) {
		if l, ok := s.(*Label); ok {
			labels[l.Name] = true
		}
	})
	if !forOfMarkerLoopSafe(bodyRaw, label.Name, labels, forOfLoopScope{}) {
		return nil, 0, 0, false
	}
	start := labelIdx
	if setupOK && setupStart < start {
		start = setupStart
	}
	elem := forOfFreshNameAvoid(d, bodyRaw, avoid, "v")
	bodyRaw = forOfUnwrapBodyTries(bodyRaw, proto)
	newBody := make([]Stmt, 0, len(bodyRaw))
	for _, s := range forOfCleanBody(bodyRaw, proto) {
		newBody = append(newBody, forOfSubstValueStmt(s, res.name, elem))
	}
	newBody = forOfLoopLabelContinue(newBody, label.Name)
	newBody = forOfPruneDeadStores(d, newBody, res.name)
	for _, name := range []string{setupIter, setupNext, res.name} {
		if name == "" || !forOfMentionsStmts(newBody, name) {
			continue
		}
		if name == setupNext && d.decls[name] && forOfOnlyWriteMentions(newBody, name) {
			continue
		}
		return nil, 0, 0, false
	}
	if forOfHasProtocolCall(newBody) {
		return nil, 0, 0, false
	}
	return &ForOf{Decl: elem, Iterable: iterable, Body: newBody}, start, back - start + 1, true
}

// forOfDoneMarkerCond reports whether marker names an iterator done guard on
// resultName. Only the decompiler done spelling is accepted; marker guards are
// CFG tests, so a user-authored if can never reach this text.
func forOfDoneMarkerCond(text, resultName string) bool {
	cond, ok := forOfMarkerGuardCond(text)
	if !ok || resultName == "" {
		return false
	}
	done := resultName + ".done"
	if cond == done {
		return true
	}
	for _, prefix := range []string{"!!", "!"} {
		if rest, ok := strings.CutPrefix(cond, prefix); ok && rest == done {
			return true
		}
	}
	for _, op := range []string{"===", "!==", "==", "!="} {
		for _, val := range []string{"true", "false"} {
			if cond == done+" "+op+" "+val || cond == val+" "+op+" "+done {
				return true
			}
		}
	}
	return false
}

// forOfGotoCount counts gotos to name, including nested statement lists.
func forOfGotoCount(stmts []Stmt, name string) int {
	n := 0
	forOfWalkStmts(stmts, func(s Stmt) {
		if g, ok := s.(*Goto); ok && g.Name == name {
			n++
		}
	})
	return n
}

// forOfLoopScope tracks the enclosing structured statements that already bind
// break and continue while checking a candidate loop body.
type forOfLoopScope struct {
	inLoop   bool // a nested loop owns break and continue
	inSwitch bool // a nested switch owns break
	inFinal  bool // a finally clause owns continue wiring
}

// forOfMarkerLoopSafe reports whether wrapping stmts in a new for-of loop
// preserves every transfer. Gotos to the candidate header become continue;
// internal labels and gotos keep their destination. Any transfer the new loop
// would capture is rejected.
func forOfMarkerLoopSafe(stmts []Stmt, loopLabel string, labels map[string]bool, sc forOfLoopScope) bool {
	for _, s := range stmts {
		switch x := s.(type) {
		case *Goto:
			if x.Name == loopLabel {
				if sc.inLoop || sc.inFinal {
					return false
				}
				continue
			}
			if !labels[x.Name] {
				return false
			}
		case *Label:
			// Defined in the body; block scoping does not change.
		case *Break:
			if !sc.inLoop && !sc.inSwitch {
				return false
			}
		case *Continue:
			if !sc.inLoop || sc.inFinal {
				return false
			}
		case *labeledBreak, *labeledContinue:
			return false
		case *RawStmt:
			if strings.Contains(x.Text, "goto ") {
				return false
			}
		case *If:
			if !forOfMarkerLoopSafe(x.Then, loopLabel, labels, sc) ||
				!forOfMarkerLoopSafe(x.Else, loopLabel, labels, sc) {
				return false
			}
		case *While:
			inner := sc
			inner.inLoop = true
			if !forOfMarkerLoopSafe(x.Body, loopLabel, labels, inner) {
				return false
			}
		case *DoWhile:
			inner := sc
			inner.inLoop = true
			if !forOfMarkerLoopSafe(x.Body, loopLabel, labels, inner) {
				return false
			}
		case *For:
			inner := sc
			inner.inLoop = true
			if !forOfMarkerLoopSafe(x.Init, loopLabel, labels, inner) ||
				!forOfMarkerLoopSafe(x.Post, loopLabel, labels, inner) ||
				!forOfMarkerLoopSafe(x.Body, loopLabel, labels, inner) {
				return false
			}
		case *ForOf:
			inner := sc
			inner.inLoop = true
			if !forOfMarkerLoopSafe(x.Body, loopLabel, labels, inner) {
				return false
			}
		case *Switch:
			inner := sc
			inner.inSwitch = true
			for _, c := range x.Cases {
				if !forOfMarkerLoopSafe(c.Body, loopLabel, labels, inner) {
					return false
				}
			}
		case *Try:
			if !forOfMarkerLoopSafe(x.Body, loopLabel, labels, sc) {
				return false
			}
			for _, h := range x.Catches {
				if !forOfMarkerLoopSafe(h.Body, loopLabel, labels, sc) {
					return false
				}
			}
			final := sc
			final.inFinal = true
			if !forOfMarkerLoopSafe(x.Finally, loopLabel, labels, final) {
				return false
			}
		}
	}
	return true
}

// forOfLoopLabelContinue turns gotos to the now-structured loop header into
// continue statements. forOfMarkerLoopSafe already rejected every position
// where continue would bind to a different loop.
func forOfLoopLabelContinue(stmts []Stmt, label string) []Stmt {
	out := make([]Stmt, 0, len(stmts))
	for _, s := range stmts {
		switch x := s.(type) {
		case *Goto:
			if x.Name == label {
				out = append(out, &Continue{})
				continue
			}
		case *If:
			cp := *x
			cp.Then = forOfLoopLabelContinue(x.Then, label)
			cp.Else = forOfLoopLabelContinue(x.Else, label)
			s = &cp
		case *While:
			cp := *x
			cp.Body = forOfLoopLabelContinue(x.Body, label)
			s = &cp
		case *DoWhile:
			cp := *x
			cp.Body = forOfLoopLabelContinue(x.Body, label)
			s = &cp
		case *For:
			cp := *x
			cp.Init = forOfLoopLabelContinue(x.Init, label)
			cp.Post = forOfLoopLabelContinue(x.Post, label)
			cp.Body = forOfLoopLabelContinue(x.Body, label)
			s = &cp
		case *ForOf:
			cp := *x
			cp.Body = forOfLoopLabelContinue(x.Body, label)
			s = &cp
		case *Switch:
			cp := *x
			cp.Cases = make([]SwitchCase, len(x.Cases))
			for i, c := range x.Cases {
				cp.Cases[i] = SwitchCase{Value: c.Value, Body: forOfLoopLabelContinue(c.Body, label)}
			}
			s = &cp
		case *Try:
			cp := *x
			cp.Body = forOfLoopLabelContinue(x.Body, label)
			cp.Catches = make([]Catch, len(x.Catches))
			for i, h := range x.Catches {
				cp.Catches[i] = Catch{Type: h.Type, Param: h.Param, Body: forOfLoopLabelContinue(h.Body, label)}
			}
			cp.Finally = forOfLoopLabelContinue(x.Finally, label)
			s = &cp
		}
		out = append(out, s)
	}
	return out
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
	bodyRaw = forOfUnwrapBodyTries(bodyRaw, proto)
	newBody := make([]Stmt, 0, len(bodyRaw))
	for _, s := range forOfCleanBody(bodyRaw, proto) {
		newBody = append(newBody, forOfSubstValueStmt(s, res.name, elem))
	}
	newBody = forOfPruneDeadStores(d, newBody, res.name)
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
				out = forOfDropCloseMarkerComment(out)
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

// forOfDropCloseMarkerComment removes the unstructured conditional jump
// diagnostic emitted immediately before a compiler iterator-close try. The try
// was already proven to contain only close protocol, so the note describes the
// close branch instead of user control flow.
func forOfDropCloseMarkerComment(stmts []Stmt) []Stmt {
	if n := len(stmts); n > 0 {
		if c, ok := stmts[n-1].(*Comment); ok && strings.HasPrefix(c.Text, "unstructured conditional jump") {
			return stmts[:n-1]
		}
	}
	return stmts
}

// forOfPruneDeadTempAssigns drops pure assignments to compiler temporaries
// that are not read anywhere in the method. Loop recovery leaves materialized
// register spills after a removed iterator setup; they can name temporaries
// that no longer exist. Protocol value stores such as `v = getIterator(x).next`
// are also consumed when the target has no remaining reader.
func forOfPruneDeadTempAssigns(stmts []Stmt, proto *forOfProtocol) []Stmt {
	counts := map[string]int{}
	forOfCollectReads(stmts, counts)
	return forOfDropDeadTempAssignsList(stmts, counts, proto)
}

func forOfDropDeadTempAssignsList(stmts []Stmt, counts map[string]int, proto *forOfProtocol) []Stmt {
	out := make([]Stmt, 0, len(stmts))
	for _, s := range stmts {
		if a, ok := s.(*Assign); ok {
			if v, ok := a.Target.(*Var); ok &&
				!strings.HasPrefix(v.Name, "$lex") && !strings.HasPrefix(v.Name, "$capture") &&
				(forLooksLikeTemp(v.Name) || strings.HasPrefix(v.Name, "$")) {
				pure := pureExpr(a.Value)
				selfReads := 0
				if proto != nil && forOfProtocolStoreValue(a.Value) {
					pure = true
					selfReads = forOfReadCountExpr(a.Value, v.Name)
				}
				if pure && (counts[v.Name] == 0 || selfReads > 0 && counts[v.Name] == selfReads) {
					continue
				}
			}
		}
		switch x := s.(type) {
		case *If:
			cp := *x
			cp.Then = forOfDropDeadTempAssignsList(x.Then, counts, proto)
			cp.Else = forOfDropDeadTempAssignsList(x.Else, counts, proto)
			s = &cp
		case *While:
			cp := *x
			cp.Body = forOfDropDeadTempAssignsList(x.Body, counts, proto)
			s = &cp
		case *DoWhile:
			cp := *x
			cp.Body = forOfDropDeadTempAssignsList(x.Body, counts, proto)
			s = &cp
		case *For:
			cp := *x
			cp.Init = forOfDropDeadTempAssignsList(x.Init, counts, proto)
			cp.Post = forOfDropDeadTempAssignsList(x.Post, counts, proto)
			cp.Body = forOfDropDeadTempAssignsList(x.Body, counts, proto)
			s = &cp
		case *ForOf:
			cp := *x
			cp.Body = forOfDropDeadTempAssignsList(x.Body, counts, proto)
			s = &cp
		case *Switch:
			cp := *x
			cp.Cases = make([]SwitchCase, len(x.Cases))
			for i, c := range x.Cases {
				cp.Cases[i] = SwitchCase{Value: c.Value, Body: forOfDropDeadTempAssignsList(c.Body, counts, proto)}
			}
			s = &cp
		case *Try:
			cp := *x
			cp.Body = forOfDropDeadTempAssignsList(x.Body, counts, proto)
			cp.Catches = make([]Catch, len(x.Catches))
			for i, h := range x.Catches {
				cp.Catches[i] = Catch{Type: h.Type, Param: h.Param, Body: forOfDropDeadTempAssignsList(h.Body, counts, proto)}
			}
			cp.Finally = forOfDropDeadTempAssignsList(x.Finally, counts, proto)
			s = &cp
		}
		out = append(out, s)
	}
	return out
}

// forOfProtocolStoreValue reports a value expression that only reads the
// compiler iterator protocol, such as getIterator(x).next. A Call is excluded
// so a close call with side effects is never discarded as a dead store.
func forOfProtocolStoreValue(e Expr) bool {
	switch x := e.(type) {
	case *Raw:
		return forOfRawIteratorValue(x.Text)
	case *ProtocolExpr:
		return true
	case *Prop:
		return (x.Name == "next" || x.Name == "done") && forOfProtocolStoreValue(x.Obj)
	}
	return false
}

// forOfPruneProtocolStaging drops dead assignments that stage compiler
// iterator-close state from another temporary, such as `v14 = $t6` or
// `v19 = false`. The target must be a compiler temporary with no reads in the
// cleaned body or already emitted siblings, and the value must be a temporary
// or literal so no user computation is discarded. Returns true when anything
// was removed so the caller can re-clean references left behind.
func forOfPruneProtocolStaging(stmts, _ []Stmt, proto *forOfProtocol) ([]Stmt, bool) {
	counts := map[string]int{}
	forOfCollectReads(stmts, counts)
	out, n := forOfDropProtocolStagingSlice(stmts, counts, proto)
	return out, n > 0
}

func forOfDropProtocolStagingSlice(stmts []Stmt, counts map[string]int, proto *forOfProtocol) ([]Stmt, int) {
	out := make([]Stmt, 0, len(stmts))
	removed := 0
	for _, s := range stmts {
		if a, ok := s.(*Assign); ok {
			if v, ok := a.Target.(*Var); ok &&
				!strings.HasPrefix(v.Name, "$lex") && !strings.HasPrefix(v.Name, "$capture") &&
				(forLooksLikeTemp(v.Name) || strings.HasPrefix(v.Name, "$")) &&
				counts[v.Name] == 0 && forOfProtocolStagingValue(a.Value, proto) {
				removed++
				continue
			}
		}
		switch x := s.(type) {
		case *If:
			cp := *x
			var n int
			cp.Then, n = forOfDropProtocolStagingSlice(x.Then, counts, proto)
			removed += n
			cp.Else, n = forOfDropProtocolStagingSlice(x.Else, counts, proto)
			removed += n
			s = &cp
		case *While:
			cp := *x
			var n int
			cp.Body, n = forOfDropProtocolStagingSlice(x.Body, counts, proto)
			removed += n
			s = &cp
		case *DoWhile:
			cp := *x
			var n int
			cp.Body, n = forOfDropProtocolStagingSlice(x.Body, counts, proto)
			removed += n
			s = &cp
		case *For:
			cp := *x
			var n int
			cp.Init, n = forOfDropProtocolStagingSlice(x.Init, counts, proto)
			removed += n
			cp.Post, n = forOfDropProtocolStagingSlice(x.Post, counts, proto)
			removed += n
			cp.Body, n = forOfDropProtocolStagingSlice(x.Body, counts, proto)
			removed += n
			s = &cp
		case *ForOf:
			cp := *x
			var n int
			cp.Body, n = forOfDropProtocolStagingSlice(x.Body, counts, proto)
			removed += n
			s = &cp
		case *Switch:
			cp := *x
			cp.Cases = make([]SwitchCase, len(x.Cases))
			for i, c := range x.Cases {
				body, n := forOfDropProtocolStagingSlice(c.Body, counts, proto)
				removed += n
				cp.Cases[i] = SwitchCase{Value: c.Value, Body: body}
			}
			s = &cp
		case *Try:
			cp := *x
			var n int
			cp.Body, n = forOfDropProtocolStagingSlice(x.Body, counts, proto)
			removed += n
			cp.Catches = make([]Catch, len(x.Catches))
			for i, h := range x.Catches {
				body, hn := forOfDropProtocolStagingSlice(h.Body, counts, proto)
				removed += hn
				cp.Catches[i] = Catch{Type: h.Type, Param: h.Param, Body: body}
			}
			cp.Finally, n = forOfDropProtocolStagingSlice(x.Finally, counts, proto)
			removed += n
			s = &cp
		}
		out = append(out, s)
	}
	return out, removed
}

// forOfProtocolStagingValue reports a compiler staging expression that a close
// protocol temp copy may carry: another temporary or a literal/boolean.
func forOfProtocolStagingValue(e Expr, proto *forOfProtocol) bool {
	switch x := e.(type) {
	case *Var:
		return strings.HasPrefix(x.Name, "$") || forLooksLikeTemp(x.Name) ||
			(proto != nil && proto.tempName(x.Name))
	case *Const:
		return true
	case *Un:
		return (x.Op == "!" || x.Op == "!!") && forOfProtocolStagingValue(x.X, proto)
	}
	return false
}

// forOfDropUnusedIteratorSetups removes iterator setup statements whose bound
// temporary is never read anywhere in the method, plus standalone
// `getIterator(x);` expression statements left behind after a loop recovery.
// These calls are compiler protocol bookkeeping: the recovered for-of already
// evaluates its iterable at the loop header. A setup whose value variable is
// still read, or any user call, is kept.
func forOfDropUnusedIteratorSetups(stmts []Stmt, proto *forOfProtocol) []Stmt {
	counts := map[string]int{}
	forOfCollectReads(stmts, counts)
	out, changed := forOfDropUnusedIteratorSetupsSlice(stmts, counts, proto)
	if !changed {
		return stmts
	}
	return out
}

func forOfDropUnusedIteratorSetupsSlice(stmts []Stmt, counts map[string]int, proto *forOfProtocol) ([]Stmt, bool) {
	changed := false
	out := make([]Stmt, 0, len(stmts))
	for _, s := range stmts {
		switch x := s.(type) {
		case *Let:
			if x.Name != "" && counts[x.Name] == 0 && forOfSetupExprMatchesAny(x.Value) {
				changed = true
				continue
			}
		case *Assign:
			if v, ok := x.Target.(*Var); ok && v.Name != "" && counts[v.Name] == 0 && forOfSetupExprMatchesAny(x.Value) {
				changed = true
				continue
			}
		case *ExprStmt:
			if forOfSetupExprMatchesAny(x.Value) {
				changed = true
				continue
			}
		}
		switch x := s.(type) {
		case *If:
			cp := *x
			var c bool
			cp.Then, c = forOfDropUnusedIteratorSetupsSlice(x.Then, counts, proto)
			changed = changed || c
			cp.Else, c = forOfDropUnusedIteratorSetupsSlice(x.Else, counts, proto)
			changed = changed || c
			s = &cp
		case *While:
			cp := *x
			var c bool
			cp.Body, c = forOfDropUnusedIteratorSetupsSlice(x.Body, counts, proto)
			changed = changed || c
			s = &cp
		case *DoWhile:
			cp := *x
			var c bool
			cp.Body, c = forOfDropUnusedIteratorSetupsSlice(x.Body, counts, proto)
			changed = changed || c
			s = &cp
		case *For:
			cp := *x
			var c bool
			cp.Init, c = forOfDropUnusedIteratorSetupsSlice(x.Init, counts, proto)
			changed = changed || c
			cp.Post, c = forOfDropUnusedIteratorSetupsSlice(x.Post, counts, proto)
			changed = changed || c
			cp.Body, c = forOfDropUnusedIteratorSetupsSlice(x.Body, counts, proto)
			changed = changed || c
			s = &cp
		case *ForOf:
			cp := *x
			var c bool
			cp.Body, c = forOfDropUnusedIteratorSetupsSlice(x.Body, counts, proto)
			changed = changed || c
			s = &cp
		case *Switch:
			cp := *x
			cp.Cases = make([]SwitchCase, len(x.Cases))
			for i, cse := range x.Cases {
				var c bool
				body, sc := forOfDropUnusedIteratorSetupsSlice(cse.Body, counts, proto)
				changed = changed || sc
				_ = c
				cp.Cases[i] = SwitchCase{Value: cse.Value, Body: body}
			}
			s = &cp
		case *Try:
			cp := *x
			var c bool
			cp.Body, c = forOfDropUnusedIteratorSetupsSlice(x.Body, counts, proto)
			changed = changed || c
			cp.Catches = make([]Catch, len(x.Catches))
			for i, h := range x.Catches {
				body, sc := forOfDropUnusedIteratorSetupsSlice(h.Body, counts, proto)
				changed = changed || sc
				cp.Catches[i] = Catch{Type: h.Type, Param: h.Param, Body: body}
			}
			cp.Finally, c = forOfDropUnusedIteratorSetupsSlice(x.Finally, counts, proto)
			changed = changed || c
			s = &cp
		}
		out = append(out, s)
	}
	return out, changed
}

// forOfSetupExprMatchesAny reports whether e is a compiler iterator setup call
// (getIterator/getPropIterator), typed or textual.
func forOfSetupExprMatchesAny(e Expr) bool {
	if e == nil {
		return false
	}
	if _, ok := forOfIterRawArg(e); ok {
		return true
	}
	if p, ok := e.(*Prop); ok && p.Name == "next" && p.Obj != nil {
		// A spilled next method is only a setup value, not a standalone call.
		if obj, ok := p.Obj.(*Var); ok {
			return strings.HasPrefix(obj.Name, "$") || forLooksLikeTemp(obj.Name)
		}
		return flowProtocolResidueExpr(e)
	}
	if _, ok := forOfRawArgs(e, "getpropiterator"); ok {
		return true
	}
	if p, ok := e.(*ProtocolExpr); ok {
		return p.Kind == ProtocolIterator || p.Kind == ProtocolPropIterator
	}
	return flowProtocolResidueExpr(e)
}

// forOfDropLoopSetupExprs removes the bare `getIterator(xs);` setup expression
// the compiler emits immediately before a recovered iterator loop. The setup is
// already represented by the loop header; leaving the expression behind keeps
// protocol text in otherwise clean for-of output. Only a setup naming the same
// iterable directly before a ForOf is removed.
func forOfDropLoopSetupExprs(stmts []Stmt) []Stmt {
	if len(stmts) < 2 {
		return stmts
	}
	drop := map[int]bool{}
	for i, s := range stmts {
		loop, ok := s.(*ForOf)
		if !ok {
			continue
		}
		for j := i - 1; j >= 0; j-- {
			if _, ok := stmts[j].(*Comment); ok {
				continue
			}
			ex, ok := stmts[j].(*ExprStmt)
			if !ok {
				break
			}
			if !forOfSetupExprMatchesIterable(ex.Value, loop.Iterable) {
				break
			}
			drop[j] = true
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

func forOfSetupExprMatchesIterable(e Expr, iterable Expr) bool {
	if arg, ok := forOfIterRawArg(e); ok {
		return forOfSameIterable(&Raw{Text: arg}, iterable)
	}
	if args, ok := forOfRawArgs(e, "getpropiterator"); ok && len(args) == 1 {
		return forOfSameIterable(&Raw{Text: args[0]}, iterable)
	}
	return false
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
		switch x := s.(type) {
		case *Goto:
			refs[x.Name] = true
		case *labeledBreak:
			refs[x.Label] = true
		case *labeledContinue:
			refs[x.Label] = true
		}
	})
	if len(stmts) == 0 {
		return stmts
	}
	stmts = forOfDropUnusedLabelsList(stmts, refs)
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

// forOfRecoverLabeledLoops recovers flat labeled iterator loops emitted when
// the CFG could not structure the loop itself. The compiler protocol is still
// visible in the statement list: an optional getIterator setup, a header
// label, the next() result binding, an optional materialized result alias, and
// either a done guard that jumps to the exit label or an inverted done guard
// wrapping the whole body. Recovery requires the guard and exit transfer to
// match the statement positions around the loop so converting them to
// break/continue cannot retarget an unrelated jump.
func forOfRecoverLabeledLoops(d *dctx, stmts []Stmt, proto *forOfProtocol, after map[string]bool) []Stmt {
	var out []Stmt
	for i := 0; i < len(stmts); {
		if loop, _, consumed, ok := forOfLabeledLoopAt(d, stmts, i, proto, stmts, after); ok {
			out = append(out, loop)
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

// forOfLabeledSetup collects the protocol bindings directly before a loop
// header label. The emitted order is getIterator(iterable) followed by its
// .next method binding when the compiler spilled it; both are removed with the
// recovered loop and must match the result call inside the loop.
func forOfLabeledSetup(stmts []Stmt, labelIdx int) (start int, iterName, iterArg, nextName string, ok bool) {
	start = labelIdx
	for i := labelIdx - 1; i >= 0; i-- {
		switch stmts[i].(type) {
		case *Comment:
			return
		}
		name, value, bind := forOfBindStmt(stmts[i])
		if !bind || name == "" || value == nil {
			break
		}
		if arg, isIter := forOfIterRawArg(value); isIter {
			if iterArg != "" || (iterName != "" && iterName != name) {
				break
			}
			iterName, iterArg, ok = name, arg, true
			start = i
			continue
		}
		if p, isProp := value.(*Prop); isProp && p.Name == "next" {
			obj, isVar := p.Obj.(*Var)
			if !isVar || obj.Name == "" || nextName != "" {
				break
			}
			if iterName != "" && iterName != obj.Name {
				break
			}
			nextName = name
			iterName = obj.Name
			ok = true
			start = i
			continue
		}
		break
	}
	return
}

func forOfLabeledLoopAt(d *dctx, stmts []Stmt, i int, proto *forOfProtocol, avoid []Stmt, after map[string]bool) (*ForOf, int, int, bool) {
	labelIdx := i
	if _, isLabel := stmts[i].(*Label); !isLabel {
		if i+1 >= len(stmts) {
			return nil, 0, 0, false
		}
		if _, isLabel := stmts[i+1].(*Label); !isLabel {
			return nil, 0, 0, false
		}
		labelIdx = i + 1
	}
	label, ok := stmts[labelIdx].(*Label)
	if !ok || !strings.HasPrefix(label.Name, "$L") || labelIdx+1 >= len(stmts) {
		return nil, 0, 0, false
	}
	setupStart, setupIter, setupArg, setupNext, setupOK := forOfLabeledSetup(stmts, labelIdx)
	j := labelIdx + 1
	res, ok := forOfResultCall(stmts[j])
	if !ok || res.name == "" || res.name == label.Name {
		return nil, 0, 0, false
	}
	if res.nextName != "" {
		if setupNext != "" && res.nextName != setupNext {
			return nil, 0, 0, false
		}
		if setupNext == "" {
			return nil, 0, 0, false
		}
	}
	if res.iterName != "" && setupIter != "" && res.iterName != setupIter {
		return nil, 0, 0, false
	}
	var iterable Expr
	switch {
	case res.iterable != nil:
		if setupOK && setupArg != "" && !forOfSameIterable(&Raw{Text: setupArg}, res.iterable) {
			return nil, 0, 0, false
		}
		iterable = res.iterable
	case setupArg != "":
		iterable = &Raw{Text: setupArg}
	default:
		return nil, 0, 0, false
	}
	j++
	aliases := make([]string, 0, 2)
	var prefixDecls []Stmt
	for j < len(stmts) {
		name, value, bind := forOfBindStmt(stmts[j])
		if bind && value != nil {
			v, isVar := value.(*Var)
			if isVar && v.Name == res.name && (strings.HasPrefix(name, "$") || forLooksLikeTemp(name)) {
				aliases = append(aliases, name)
				j++
				continue
			}
		}
		if forOfDoneExprStmt(stmts[j], res.name, aliases) {
			j++
			continue
		}
		// Loop-local declarations and dead pure register stores can be
		// materialized between the next() call and the done guard. Keep
		// declarations in the recovered body; drop a pure store only when its
		// target is read nowhere in the method.
		if l, ok := stmts[j].(*Let); ok {
			if l.Value == nil {
				prefixDecls = append(prefixDecls, stmts[j])
				j++
				continue
			}
			if l.Name != "" && pureExpr(l.Value) && forOfReadCount(l.Name, d.stmts) == 0 {
				j++
				continue
			}
		}
		if a, ok := stmts[j].(*Assign); ok {
			if tv, ok := a.Target.(*Var); ok && pureExpr(a.Value) &&
				forOfReadCount(tv.Name, d.stmts) == 0 {
				j++
				continue
			}
		}
		break
	}
	if j >= len(stmts) {
		return nil, 0, 0, false
	}
	guard, ok := stmts[j].(*If)
	if !ok || len(guard.Else) != 0 {
		return nil, 0, 0, false
	}
	names := append([]string{res.name}, aliases...)

	// Form 1: if (!!r.done) { goto exit; } body... goto header;
	// Form 2: if (!r.done) { body... goto header; }
	var bodyRaw []Stmt
	var exitLabel, headerLabel string
	var consumedEnd int // exclusive index in stmts
	var headerAliases []string
	switch {
	case len(guard.Then) == 1 && forOfDoneCondNames(guard.Cond, names, true):
		exitGoto, ok := guard.Then[0].(*Goto)
		if !ok || exitGoto.Name == "" || exitGoto.Name == label.Name {
			return nil, 0, 0, false
		}
		exitLabel = exitGoto.Name
		backIdx := -1
		for k := j + 1; k < len(stmts); k++ {
			if x, ok := stmts[k].(*Goto); ok {
				if x.Name != label.Name {
					return nil, 0, 0, false
				}
				backIdx = k
				break
			}
		}
		if backIdx < 0 {
			return nil, 0, 0, false
		}
		bodyEnd := backIdx
		bodyEnd, headerAliases = forOfStripTrailingLoopLabels(stmts, bodyEnd, j+1, label.Name)
		bodyRaw = stmts[j+1 : bodyEnd]
		consumedEnd = backIdx + 1
		// A break out of the recovered loop resumes at its next statement;
		// only a label reachable there without running another statement keeps
		// the guard's goto-to-exit equivalent.
		exitReachable := forOfImmediateLabels(stmts, backIdx, after)
		if !exitReachable[exitLabel] {
			return nil, 0, 0, false
		}
	case len(guard.Then) >= 1 && forOfDoneCondNames(guard.Cond, names, false):
		then := guard.Then
		last := then[len(then)-1]
		headerGoto, ok := last.(*Goto)
		if !ok || headerGoto.Name != label.Name {
			return nil, 0, 0, false
		}
		bodyEnd := len(then) - 1
		bodyEnd, headerAliases = forOfStripTrailingLoopLabels(then, bodyEnd, 0, label.Name)
		bodyRaw = then[:bodyEnd]
		consumedEnd = j + 1
	default:
		return nil, 0, 0, false
	}
	headerLabel = label.Name
	headerNames := append([]string{headerLabel}, headerAliases...)
	bodyGotos, avoidGotos := 0, 0
	for _, name := range headerNames {
		bodyGotos += forOfGotoCount(bodyRaw, name)
		avoidGotos += forOfGotoCount(avoid, name)
	}
	if avoidGotos != bodyGotos+1 {
		return nil, 0, 0, false
	}
	// Internal labels are preserved inside the recovered body; the safety
	// checks below reject transfers that would retarget or escape the loop.
	aliasSet := map[string]bool{}
	for _, name := range headerAliases {
		if name == exitLabel || name == label.Name {
			return nil, 0, 0, false
		}
		aliasSet[name] = true
	}
	if len(aliasSet) > 0 {
		bodyRaw = forOfRenameGotosTo(bodyRaw, aliasSet, headerLabel)
	}
	labels := map[string]bool{}
	forOfWalkStmts(bodyRaw, func(s Stmt) {
		if l, ok := s.(*Label); ok {
			labels[l.Name] = true
		}
	})
	if exitLabel != "" && labels[exitLabel] {
		return nil, 0, 0, false
	}
	if labels[headerLabel] {
		return nil, 0, 0, false
	}
	if !forOfLabeledSafe(bodyRaw, headerLabel, exitLabel, labels, forOfLoopScope{}) {
		return nil, 0, 0, false
	}
	elem := forOfFreshNameAvoid(d, bodyRaw, avoid, "v")
	for _, alias := range aliases {
		bodyRaw = forOfRewriteStmts(bodyRaw, func(e Expr) Expr {
			if v, ok := e.(*Var); ok && v.Name == alias {
				return varExpr(res.name)
			}
			return e
		})
	}
	// Rewrite the remaining result alias copies before cleaning so protocol
	// cleanup does not mistake a value extraction for a dead temporary store.
	bodyRaw = forOfUnwrapBodyTries(bodyRaw, proto)
	newBody := make([]Stmt, 0, len(prefixDecls)+len(bodyRaw))
	for _, s := range forOfCleanBody(prefixDecls, proto) {
		newBody = append(newBody, forOfSubstValueStmt(s, res.name, elem))
	}
	for _, s := range forOfCleanBody(bodyRaw, proto) {
		newBody = append(newBody, forOfSubstValueStmt(s, res.name, elem))
	}
	newBody = forOfRewriteNamedGotos(newBody, headerLabel, exitLabel)
	newBody = forOfPruneDeadStores(d, newBody, res.name)
	newBody = forOfDropUnusedLabels(newBody)
	newBody = forOfFoldForwardEntryBranch(newBody)
	newBody = forOfDropUnusedLabels(newBody)
	decl := elem
	if name, promoted, ok := forOfPromoteLoopBinding(newBody, elem); ok {
		outside := append(append([]Stmt(nil), stmts[:i]...), stmts[consumedEnd:]...)
		if !forOfMentionsStmts(outside, name) {
			decl, newBody = name, promoted
		}
	}
	for _, name := range []string{setupIter, setupNext, res.name} {
		if name == "" || !forOfMentionsStmts(newBody, name) {
			continue
		}
		if name == setupNext && d.decls[name] && forOfOnlyWriteMentions(newBody, name) {
			continue
		}
		return nil, 0, 0, false
	}
	for _, alias := range aliases {
		if forOfMentionsStmts(newBody, alias) {
			return nil, 0, 0, false
		}
	}
	if forOfMentionsExpr(iterable, setupIter) || forOfHasProtocolCall(newBody) {
		return nil, 0, 0, false
	}
	start := labelIdx
	if setupOK && setupStart < start {
		start = setupStart
	}
	consumed := consumedEnd - start
	if consumed <= 0 {
		return nil, 0, 0, false
	}
	return &ForOf{Decl: decl, Iterable: iterable, Body: newBody}, start, consumed, true
}

// forOfStripTrailingLoopLabels removes comments and labels that immediately
// precede the loop backedge. A jump to such a label reaches the backedge with
// no intervening statement, so it is a continue: the label becomes an alias of
// the loop header and its transitive goto targets are rewritten to continue.
func forOfStripTrailingLoopLabels(stmts []Stmt, end, lo int, header string) (int, []string) {
	var labels []string
	for end > lo {
		switch x := stmts[end-1].(type) {
		case *Comment:
			if !strings.HasPrefix(x.Text, "unstructured jump to block ") {
				return end, labels
			}
			end--
		case *Label:
			if !strings.HasPrefix(x.Name, "$L") || x.Name == header {
				return end, labels
			}
			labels = append(labels, x.Name)
			end--
		default:
			return end, labels
		}
	}
	return end, labels
}

// forOfRenameGotosTo rewrites gotos to any alias label into gotos to target.
// It is used after the trailing labels of a flat loop were proven to be
// continue aliases of the loop header.
func forOfRenameGotosTo(stmts []Stmt, aliases map[string]bool, target string) []Stmt {
	out := make([]Stmt, 0, len(stmts))
	for _, s := range stmts {
		switch x := s.(type) {
		case *Goto:
			if aliases[x.Name] {
				out = append(out, &Goto{Name: target})
				continue
			}
		case *If:
			cp := *x
			cp.Then = forOfRenameGotosTo(x.Then, aliases, target)
			cp.Else = forOfRenameGotosTo(x.Else, aliases, target)
			s = &cp
		case *While:
			cp := *x
			cp.Body = forOfRenameGotosTo(x.Body, aliases, target)
			s = &cp
		case *DoWhile:
			cp := *x
			cp.Body = forOfRenameGotosTo(x.Body, aliases, target)
			s = &cp
		case *For:
			cp := *x
			cp.Init = forOfRenameGotosTo(x.Init, aliases, target)
			cp.Post = forOfRenameGotosTo(x.Post, aliases, target)
			cp.Body = forOfRenameGotosTo(x.Body, aliases, target)
			s = &cp
		case *ForOf:
			cp := *x
			cp.Body = forOfRenameGotosTo(x.Body, aliases, target)
			s = &cp
		case *Switch:
			cp := *x
			cp.Cases = make([]SwitchCase, len(x.Cases))
			for i, c := range x.Cases {
				cp.Cases[i] = SwitchCase{Value: c.Value, Body: forOfRenameGotosTo(c.Body, aliases, target)}
			}
			s = &cp
		case *Try:
			cp := *x
			cp.Body = forOfRenameGotosTo(x.Body, aliases, target)
			cp.Catches = make([]Catch, len(x.Catches))
			for i, h := range x.Catches {
				cp.Catches[i] = Catch{Type: h.Type, Param: h.Param, Body: forOfRenameGotosTo(h.Body, aliases, target)}
			}
			cp.Finally = forOfRenameGotosTo(x.Finally, aliases, target)
			s = &cp
		}
		out = append(out, s)
	}
	return out
}

// forOfDoneCondNames reports a done test on any of the result/alias names.
// positive selects `r.done` (including the !! truthiness wrapper used by the
// emitter); otherwise the condition must be the negated `!r.done` form.
func forOfDoneCondNames(cond Expr, names []string, positive bool) bool {
	neg := false
	for {
		u, ok := cond.(*Un)
		if !ok || (u.Op != "!" && u.Op != "!!") {
			break
		}
		if u.Op == "!" {
			neg = !neg
		}
		cond = u.X
	}
	isDone, ok := forOfDoneTerm(cond, names)
	if !ok {
		return false
	}
	truthWhenDone := isDone
	if neg {
		truthWhenDone = !truthWhenDone
	}
	return truthWhenDone == positive
}

// forOfDoneTerm reports whether cond is a direct done test and whether it is
// true when the iterator is done. Boolean comparisons are included so guards
// like done !== true and done === false fold the same as !done.
func forOfDoneTerm(cond Expr, names []string) (isDone bool, ok bool) {
	if p, okp := cond.(*Prop); okp && p.Name == "done" {
		v, okv := p.Obj.(*Var)
		if okv && slices.Contains(names, v.Name) {
			return true, true
		}
	}
	b, okb := cond.(*Bin)
	if !okb || (b.Op != "==" && b.Op != "===" && b.Op != "!=" && b.Op != "!==") {
		return false, false
	}
	propDone := func(e Expr) bool {
		p, ok := e.(*Prop)
		if !ok || p.Name != "done" {
			return false
		}
		v, ok := p.Obj.(*Var)
		return ok && slices.Contains(names, v.Name)
	}
	var boolSide Expr
	switch {
	case propDone(b.L):
		boolSide = b.R
	case propDone(b.R):
		boolSide = b.L
	default:
		return false, false
	}
	c, okc := boolSide.(*Const)
	if !okc || (c.Text != "true" && c.Text != "false") {
		return false, false
	}
	eq := b.Op == "==" || b.Op == "==="
	doneWhenTrue := c.Text == "true"
	if !eq {
		doneWhenTrue = !doneWhenTrue
	}
	return doneWhenTrue, true
}

func forOfDoneExprStmt(st Stmt, resultName string, aliases []string) bool {
	ex, ok := st.(*ExprStmt)
	if !ok {
		return false
	}
	names := append([]string{resultName}, aliases...)
	if u, ok := ex.Value.(*Un); ok && u.Op == "!!" {
		return forOfDoneCondNames(u, names, true)
	}
	return forOfDoneCondNames(ex.Value, names, true)
}

// forOfLabeledSafe validates that turning the labeled loop body into a
// structured loop preserves every transfer. Gotos to the header become
// continue, gotos to exit become break, and internal labels keep their
// destinations. Any transfer that would bind to a different nested construct
// is rejected.
func forOfLabeledSafe(stmts []Stmt, header, exit string, labels map[string]bool, sc forOfLoopScope) bool {
	for _, s := range stmts {
		switch x := s.(type) {
		case *Goto:
			if x.Name == header {
				if sc.inLoop || sc.inFinal {
					return false
				}
				continue
			}
			if exit != "" && x.Name == exit {
				if sc.inLoop || sc.inSwitch || sc.inFinal {
					return false
				}
				continue
			}
			if !labels[x.Name] {
				return false
			}
		case *Break:
			if !sc.inLoop && !sc.inSwitch {
				return false
			}
		case *Continue:
			if !sc.inLoop || sc.inFinal {
				return false
			}
		case *labeledBreak, *labeledContinue:
			return false
		case *RawStmt:
			if strings.Contains(x.Text, "goto ") {
				return false
			}
		case *If:
			if !forOfLabeledSafe(x.Then, header, exit, labels, sc) ||
				!forOfLabeledSafe(x.Else, header, exit, labels, sc) {
				return false
			}
		case *While:
			inner := sc
			inner.inLoop = true
			if !forOfLabeledSafe(x.Body, header, exit, labels, inner) {
				return false
			}
		case *DoWhile:
			inner := sc
			inner.inLoop = true
			if !forOfLabeledSafe(x.Body, header, exit, labels, inner) {
				return false
			}
		case *For:
			inner := sc
			inner.inLoop = true
			if !forOfLabeledSafe(x.Init, header, exit, labels, inner) ||
				!forOfLabeledSafe(x.Post, header, exit, labels, inner) ||
				!forOfLabeledSafe(x.Body, header, exit, labels, inner) {
				return false
			}
		case *ForOf:
			inner := sc
			inner.inLoop = true
			if !forOfLabeledSafe(x.Body, header, exit, labels, inner) {
				return false
			}
		case *Switch:
			inner := sc
			inner.inSwitch = true
			for _, c := range x.Cases {
				if !forOfLabeledSafe(c.Body, header, exit, labels, inner) {
					return false
				}
			}
		case *Try:
			if !forOfLabeledSafe(x.Body, header, exit, labels, sc) {
				return false
			}
			for _, h := range x.Catches {
				if !forOfLabeledSafe(h.Body, header, exit, labels, sc) {
					return false
				}
			}
			final := sc
			final.inFinal = true
			if !forOfLabeledSafe(x.Finally, header, exit, labels, final) {
				return false
			}
		}
	}
	return true
}

// forOfRewriteNamedGotos rewrites header gotos to continue and exit gotos to
// break after forOfLabeledSafe proved every position binds to the new loop.
func forOfRewriteNamedGotos(stmts []Stmt, header, exit string) []Stmt {
	out := make([]Stmt, 0, len(stmts))
	for _, s := range stmts {
		switch x := s.(type) {
		case *Goto:
			if x.Name == header {
				out = append(out, &Continue{})
				continue
			}
			if exit != "" && x.Name == exit {
				out = append(out, &Break{})
				continue
			}
		case *If:
			cp := *x
			cp.Then = forOfRewriteNamedGotos(x.Then, header, exit)
			cp.Else = forOfRewriteNamedGotos(x.Else, header, exit)
			s = &cp
		case *While:
			cp := *x
			cp.Body = forOfRewriteNamedGotos(x.Body, header, exit)
			s = &cp
		case *DoWhile:
			cp := *x
			cp.Body = forOfRewriteNamedGotos(x.Body, header, exit)
			s = &cp
		case *For:
			cp := *x
			cp.Init = forOfRewriteNamedGotos(x.Init, header, exit)
			cp.Post = forOfRewriteNamedGotos(x.Post, header, exit)
			cp.Body = forOfRewriteNamedGotos(x.Body, header, exit)
			s = &cp
		case *ForOf:
			cp := *x
			cp.Body = forOfRewriteNamedGotos(x.Body, header, exit)
			s = &cp
		case *Switch:
			cp := *x
			cp.Cases = make([]SwitchCase, len(x.Cases))
			for i, c := range x.Cases {
				cp.Cases[i] = SwitchCase{Value: c.Value, Body: forOfRewriteNamedGotos(c.Body, header, exit)}
			}
			s = &cp
		case *Try:
			cp := *x
			cp.Body = forOfRewriteNamedGotos(x.Body, header, exit)
			cp.Catches = make([]Catch, len(x.Catches))
			for i, h := range x.Catches {
				cp.Catches[i] = Catch{Type: h.Type, Param: h.Param, Body: forOfRewriteNamedGotos(h.Body, header, exit)}
			}
			cp.Finally = forOfRewriteNamedGotos(x.Finally, header, exit)
			s = &cp
		}
		out = append(out, s)
	}
	return out
}

// forOfRewriteStmts transforms every expression in a statement tree with fn.
func forOfRewriteStmts(stmts []Stmt, fn func(Expr) Expr) []Stmt {
	out := make([]Stmt, 0, len(stmts))
	for _, s := range stmts {
		out = append(out, forOfRewriteStmt(s, fn))
	}
	return out
}

func forOfRewriteStmt(st Stmt, fn func(Expr) Expr) Stmt {
	switch x := st.(type) {
	case *Let:
		return &Let{Name: x.Name, Type: x.Type, Value: forOfRewriteExpr(x.Value, fn), Decl: x.Decl}
	case *Assign:
		return &Assign{Target: forOfRewriteExpr(x.Target, fn), Value: forOfRewriteExpr(x.Value, fn)}
	case *ExprStmt:
		return &ExprStmt{Value: forOfRewriteExpr(x.Value, fn)}
	case *Return:
		return &Return{Value: forOfRewriteExpr(x.Value, fn)}
	case *Throw:
		return &Throw{Value: forOfRewriteExpr(x.Value, fn)}
	case *If:
		out := &If{Cond: forOfRewriteExpr(x.Cond, fn)}
		out.Then = forOfRewriteStmts(x.Then, fn)
		out.Else = forOfRewriteStmts(x.Else, fn)
		return out
	case *While:
		out := &While{Cond: forOfRewriteExpr(x.Cond, fn)}
		out.Body = forOfRewriteStmts(x.Body, fn)
		return out
	case *DoWhile:
		out := &DoWhile{Cond: forOfRewriteExpr(x.Cond, fn)}
		out.Body = forOfRewriteStmts(x.Body, fn)
		return out
	case *For:
		out := &For{Cond: forOfRewriteExpr(x.Cond, fn)}
		out.Init = forOfRewriteStmts(x.Init, fn)
		out.Post = forOfRewriteStmts(x.Post, fn)
		out.Body = forOfRewriteStmts(x.Body, fn)
		return out
	case *ForOf:
		out := &ForOf{Decl: x.Decl, Key: x.Key, Iterable: forOfRewriteExpr(x.Iterable, fn)}
		out.Body = forOfRewriteStmts(x.Body, fn)
		return out
	case *Switch:
		out := &Switch{Discriminant: forOfRewriteExpr(x.Discriminant, fn)}
		for _, c := range x.Cases {
			out.Cases = append(out.Cases, SwitchCase{Value: forOfRewriteExpr(c.Value, fn), Body: forOfRewriteStmts(c.Body, fn)})
		}
		return out
	case *Try:
		out := &Try{}
		out.Body = forOfRewriteStmts(x.Body, fn)
		for _, h := range x.Catches {
			out.Catches = append(out.Catches, Catch{Type: h.Type, Param: h.Param, Body: forOfRewriteStmts(h.Body, fn)})
		}
		out.Finally = forOfRewriteStmts(x.Finally, fn)
		return out
	}
	return st
}

func forOfRewriteExpr(e Expr, fn func(Expr) Expr) Expr {
	if e == nil {
		return nil
	}
	switch x := e.(type) {
	case *Prop:
		return fn(&Prop{Obj: forOfRewriteExpr(x.Obj, fn), Name: x.Name})
	case *Index:
		return fn(&Index{Obj: forOfRewriteExpr(x.Obj, fn), Idx: forOfRewriteExpr(x.Idx, fn)})
	case *Call:
		out := &Call{Callee: forOfRewriteExpr(x.Callee, fn)}
		for _, a := range x.Args {
			out.Args = append(out.Args, forOfRewriteExpr(a, fn))
		}
		return fn(out)
	case *New:
		out := &New{Callee: forOfRewriteExpr(x.Callee, fn)}
		for _, a := range x.Args {
			out.Args = append(out.Args, forOfRewriteExpr(a, fn))
		}
		return fn(out)
	case *Bin:
		return fn(&Bin{Op: x.Op, L: forOfRewriteExpr(x.L, fn), R: forOfRewriteExpr(x.R, fn)})
	case *Un:
		return fn(&Un{Op: x.Op, X: forOfRewriteExpr(x.X, fn)})
	case *Ternary:
		return fn(&Ternary{Cond: forOfRewriteExpr(x.Cond, fn), Then: forOfRewriteExpr(x.Then, fn), Else: forOfRewriteExpr(x.Else, fn)})
	case *ObjectLit:
		out := &ObjectLit{}
		for _, f := range x.Fields {
			out.Fields = append(out.Fields, ObjectField{Key: f.Key, Value: forOfRewriteExpr(f.Value, fn)})
		}
		return fn(out)
	case *ArrayLit:
		out := &ArrayLit{Spread: append([]bool(nil), x.Spread...)}
		for _, el := range x.Elems {
			out.Elems = append(out.Elems, forOfRewriteExpr(el, fn))
		}
		return fn(out)
	case *Await:
		return fn(&Await{X: forOfRewriteExpr(x.X, fn)})
	case *ProtocolExpr:
		return fn(&ProtocolExpr{Kind: x.Kind, Target: forOfRewriteExpr(x.Target, fn), Variant: x.Variant})
	}
	return fn(e)
}

// forOfDropUnusedLabels removes synthetic block labels that no goto in the
// list still references. The labels are decompiler scaffolding, not source
// constructs, so an unreferenced one is a no-op.
func forOfDropUnusedLabels(stmts []Stmt) []Stmt {
	refs := map[string]bool{}
	forOfWalkStmts(stmts, func(s Stmt) {
		switch x := s.(type) {
		case *Goto:
			refs[x.Name] = true
		case *labeledBreak:
			refs[x.Label] = true
		case *labeledContinue:
			refs[x.Label] = true
		}
	})
	return forOfDropUnusedLabelsList(stmts, refs)
}

func forOfDropUnusedLabelsList(stmts []Stmt, refs map[string]bool) []Stmt {
	out := make([]Stmt, 0, len(stmts))
	for _, s := range stmts {
		switch x := s.(type) {
		case *Label:
			if strings.HasPrefix(x.Name, "$L") && !refs[x.Name] {
				continue
			}
		case *If:
			cp := *x
			cp.Then = forOfDropUnusedLabelsList(x.Then, refs)
			cp.Else = forOfDropUnusedLabelsList(x.Else, refs)
			s = &cp
		case *While:
			cp := *x
			cp.Body = forOfDropUnusedLabelsList(x.Body, refs)
			s = &cp
		case *DoWhile:
			cp := *x
			cp.Body = forOfDropUnusedLabelsList(x.Body, refs)
			s = &cp
		case *For:
			cp := *x
			cp.Init = forOfDropUnusedLabelsList(x.Init, refs)
			cp.Post = forOfDropUnusedLabelsList(x.Post, refs)
			cp.Body = forOfDropUnusedLabelsList(x.Body, refs)
			s = &cp
		case *ForOf:
			cp := *x
			cp.Body = forOfDropUnusedLabelsList(x.Body, refs)
			s = &cp
		case *Switch:
			cp := *x
			cp.Cases = make([]SwitchCase, len(x.Cases))
			for i, c := range x.Cases {
				cp.Cases[i] = SwitchCase{Value: c.Value, Body: forOfDropUnusedLabelsList(c.Body, refs)}
			}
			s = &cp
		case *Try:
			cp := *x
			cp.Body = forOfDropUnusedLabelsList(x.Body, refs)
			cp.Catches = make([]Catch, len(x.Catches))
			for i, h := range x.Catches {
				cp.Catches[i] = Catch{Type: h.Type, Param: h.Param, Body: forOfDropUnusedLabelsList(h.Body, refs)}
			}
			cp.Finally = forOfDropUnusedLabelsList(x.Finally, refs)
			s = &cp
		}
		out = append(out, s)
	}
	return out
}

// forOfFoldForwardEntryBranch turns the unstructurable protected-body guard
// emitted for a labeled loop:
//
//	if (!cond) { goto $Lbody; }
//	...break/terminal path...
//	try { $Lbody: body } catch ...
//
// into the source shape:
//
//	if (cond) { ...break/terminal path... }
//	try { body } catch ...
//
// It only claims a lone goto to a unique label defined at the start of a
// following try (or as a following standalone label), with no other reference
// to that label. The intermediate statements are proven label/goto-free so
// moving them under the negated guard cannot retarget control flow.
func forOfFoldForwardEntryBranch(stmts []Stmt) []Stmt {
	if len(stmts) == 0 {
		return stmts
	}
	out := make([]Stmt, 0, len(stmts))
	for i := 0; i < len(stmts); {
		ifCond, ok := stmts[i].(*If)
		if ok && len(ifCond.Else) == 0 && len(ifCond.Then) == 1 {
			g, isGoto := ifCond.Then[0].(*Goto)
			if isGoto {
				label := g.Name
				if forOfGotoCount(stmts, label) == 1 && forOfLabelDefCount(stmts, label) == 1 {
					target, kind, targetStmt, ok := forOfFindEntryLabelTarget(stmts, i+1, label)
					if ok {
						between := stmts[i+1 : target]
						if forOfNoLabelsOrGotos(between) {
							if len(between) > 0 {
								out = append(out, &If{Cond: negate(ifCond.Cond), Then: between})
							}
							switch kind {
							case 1: // standalone label: skip it
								i = target + 1
							case 2: // try body entry label: emit modified try
								out = append(out, targetStmt)
								i = target + 1
							}
							continue
						}
					}
				}
			}
		}
		out = append(out, stmts[i])
		i++
	}
	return out
}

func forOfLabelDefCount(stmts []Stmt, name string) int {
	n := 0
	forOfWalkStmts(stmts, func(s Stmt) {
		if l, ok := s.(*Label); ok && l.Name == name {
			n++
		}
	})
	return n
}

// forOfFindEntryLabelTarget locates a unique label as either a standalone
// statement (kind 1) or the first non-comment statement of a try body (kind 2).
func forOfFindEntryLabelTarget(stmts []Stmt, from int, label string) (idx int, kind int, stmt Stmt, ok bool) {
	for j := from; j < len(stmts); j++ {
		if l, isLabel := stmts[j].(*Label); isLabel {
			if l.Name == label {
				return j, 1, nil, true
			}
			continue
		}
		if t, isTry := stmts[j].(*Try); isTry {
			body := t.Body
			k := 0
			for k < len(body) {
				if _, isComment := body[k].(*Comment); isComment {
					k++
					continue
				}
				break
			}
			if k < len(body) {
				if l, isLabel := body[k].(*Label); isLabel && l.Name == label {
					cp := *t
					cp.Body = append(append([]Stmt(nil), t.Body[:k]...), t.Body[k+1:]...)
					return j, 2, &cp, true
				}
			}
		}
	}
	return 0, 0, nil, false
}

func forOfNoLabelsOrGotos(stmts []Stmt) bool {
	clean := true
	forOfWalkStmts(stmts, func(s Stmt) {
		if !clean {
			return
		}
		switch s.(type) {
		case *Label, *Goto, *labeledBreak, *labeledContinue:
			clean = false
		}
	})
	return clean
}

// forOfPromoteLoopBinding hoists a leading `let s = elem` (or `s = elem`)
// value extraction into the for-of binding, producing `for (const s of xs)`.
// It only claims the first non-comment statement and only when the bound name
// is a source identifier rather than a decompiler temp.
func forOfPromoteLoopBinding(body []Stmt, elem string) (string, []Stmt, bool) {
	idx := 0
	for idx < len(body) {
		if _, ok := body[idx].(*Comment); !ok {
			break
		}
		idx++
	}
	if idx >= len(body) {
		return "", body, false
	}
	var name string
	switch x := body[idx].(type) {
	case *Let:
		v, ok := x.Value.(*Var)
		if !ok || v.Name != elem {
			return "", body, false
		}
		name = x.Name
	case *Assign:
		tv, ok := x.Target.(*Var)
		if !ok {
			return "", body, false
		}
		v, ok := x.Value.(*Var)
		if !ok || v.Name != elem {
			return "", body, false
		}
		name = tv.Name
	default:
		return "", body, false
	}
	if name == "" || name == elem || strings.HasPrefix(name, "$") || forLooksLikeTemp(name) {
		return "", body, false
	}
	rest := append([]Stmt(nil), body[:idx]...)
	rest = append(rest, body[idx+1:]...)
	rest = forOfRewriteStmts(rest, func(e Expr) Expr {
		if v, ok := e.(*Var); ok && v.Name == elem {
			return varExpr(name)
		}
		return e
	})
	return name, rest, true
}

// forOfMarkerCloseGuard reports whether a conditional-jump diagnostic names
// the compiler's iterator-close guard. closeGuardComment handles the canonical
// `undefined == recv.return` orientation and the dead literal flag; reversed
// comparisons (`recv.return == undefined`) are also emitted for spilled
// iterator receivers, so accept them only when the receiver is a proven
// iterator temporary.
func forOfMarkerCloseGuard(proto *forOfProtocol, text string) bool {
	if proto.closeGuardComment(text) {
		return true
	}
	cond, ok := forOfMarkerGuardCond(text)
	if !ok {
		return false
	}
	for _, op := range []string{" == undefined", " === undefined"} {
		rest, ok := strings.CutSuffix(cond, op)
		if !ok {
			continue
		}
		rest = strings.TrimSpace(rest)
		if !strings.HasSuffix(rest, ".return") {
			return false
		}
		recv := strings.TrimSpace(strings.TrimSuffix(rest, ".return"))
		return recv != "" && proto.tempName(recv)
	}
	return false
}
