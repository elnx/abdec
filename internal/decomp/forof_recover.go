package decomp

import (
	"slices"
	"sort"
	"strconv"
	"strings"
)

// recoverForOf recognizes ArkTS iterator and property-enumeration loops. ArkTS
// lowers `for (const v of xs)` to an explicit iterator protocol and
// `for (const k in o)` to a property-enumeration protocol. Both appear as
// while (true) loops surrounded by compiler temporaries:
//
//	let $t0 = getiterator(xs, 0);
//	let n = $t0.next;
//	while (true) {
//	  let $t1 = n.call($t0);
//	  if (!!$t1.done) break;
//	  // iterator-close try/catch noise
//	  body, using $t1.value
//	}
//
// The recognizer only rewrites shapes it fully understands: the iterator setup
// must be a single binding immediately preceding the loop (possibly wrapped in
// a try whose body is exactly that binding), the loop prefix must match the
// iterator protocol exactly, and the iterator-close handlers may only contain
// the compiler's own close/rethrow protocol. Anything else keeps the original
// loop untouched. Real statements found inside the close handlers therefore
// never get silently dropped.
//
// Limits: only a single direct getiterator/getpropiterator setup binding is
// recognized; async iterators, destructuring, and multi-binding headers keep
// the raw loop. Lowercase and capitalized compiler helpers are both accepted.
// The for-of element name is synthesized (`v`, `v1`, ...) because the compiler
// drops the source name; for-in reuses the key temporary. The synthesized name
// never collides with a visible local.
func (d *dctx) recoverForOf(st Stmt) Stmt {
	lp, ok := st.(*While)
	if !ok || lp.Cond != nil {
		return st
	}
	if out, ok := d.recoverForOfIterator(lp); ok {
		return out
	}
	if out, ok := d.recoverForOfKeys(lp); ok {
		return out
	}
	return st
}

// forOfIterShape is the recovered iterator setup for a for-of loop.
type forOfIterShape struct {
	iterable   Expr     // getiterator argument, filled from the loop or the setup
	iterName   string   // iterator object temp ($t0)
	nextName   string   // temp holding iter.next (n)
	resultName string   // temp receiving the next() result ($t1)
	guardNames []string // extra copies feeding the for-in termination test
}

// recoverForOfIterator matches the explicit iterator protocol used for for-of.
func (d *dctx) recoverForOfIterator(lp *While) (Stmt, bool) {
	proto := newForOfProtocol(d.stmts, lp.Body)
	shape, body, ok := forOfParseIterBody(lp.Body, proto)
	if !ok {
		return nil, false
	}
	remove, ok := d.forOfResolveIterSetup(&shape, proto)
	if !ok {
		return nil, false
	}
	elem := forOfFreshName(d, body, "v")
	newBody := make([]Stmt, 0, len(body))
	for _, s := range forOfCleanBody(body, proto) {
		newBody = append(newBody, forOfSubstValueStmt(s, shape.resultName, elem))
	}
	newBody = forOfPruneDeadStores(d, newBody)
	// Every reference to the protocol temporaries must be gone before the
	// setup statements are removed, otherwise the output would name undefined
	// variables. Protocol calls left in the body also mean the loop is not
	// fully understood yet.
	for _, name := range []string{shape.iterName, shape.nextName, shape.resultName} {
		if name != "" && forOfMentionsStmts(newBody, name) {
			return nil, false
		}
	}
	if shape.iterable == nil || forOfMentionsExpr(shape.iterable, shape.iterName) ||
		forOfHasProtocolCall(newBody) {
		return nil, false
	}
	d.forOfApplyRemoval(remove)
	return &ForOf{Decl: elem, Iterable: shape.iterable, Body: newBody}, true
}

// recoverForOfKeys matches for-in loops, which enumerate property names.
func (d *dctx) recoverForOfKeys(lp *While) (Stmt, bool) {
	proto := newForOfProtocol(d.stmts, lp.Body)
	shape, keyName, body, ok := forOfParseKeysBody(lp.Body, proto)
	if !ok {
		return nil, false
	}
	remove, ok := d.forOfResolveKeysSetup(&shape, proto)
	if !ok {
		return nil, false
	}
	newBody := forOfPruneDeadStores(d, forOfCleanBody(body, proto))
	if forOfMentionsStmts(newBody, shape.iterName) {
		return nil, false
	}
	for _, name := range shape.guardNames {
		if forOfMentionsStmts(newBody, name) {
			return nil, false
		}
	}
	for _, helper := range []string{"getnextpropname", "getNextPropName"} {
		if forOfMentionsStmts(newBody, helper) {
			return nil, false
		}
	}
	if shape.iterable == nil || forOfMentionsExpr(shape.iterable, shape.iterName) {
		return nil, false
	}
	d.forOfApplyRemoval(remove)
	return &ForOf{Decl: keyName, Key: true, Iterable: shape.iterable, Body: newBody}, true
}

// forOfParseIterBody splits the loop body into the iterator prefix and the
// source-level body. The prefix is consumed in order: optional internal
// bindings, the next() result, and the done guard. Iterator-close noise after
// the guard is dropped; a try that is not pure protocol noise is kept in the
// body so real user statements survive.
func forOfParseIterBody(body []Stmt, proto *forOfProtocol) (forOfIterShape, []Stmt, bool) {
	var sh forOfIterShape
	i := 0
	for i < len(body) {
		s := body[i]
		switch x := s.(type) {
		case *Comment:
			if forOfNoiseComment(x.Text) {
				i++
				continue
			}
		case *Try:
			if proto.neutralTry(x) {
				i++
				continue
			}
		}
		name, value, ok := forOfBindStmt(s)
		if !ok {
			break
		}
		if arg, ok := forOfIterRawArg(value); ok {
			if sh.iterable != nil || arg == "" {
				return sh, nil, false
			}
			sh.iterable = &Raw{Text: arg}
			if sh.iterName != "" {
				return sh, nil, false
			}
			sh.iterName = name
			i++
			continue
		}
		p, ok := value.(*Prop)
		if !ok || p.Name != "next" {
			break
		}
		obj, ok := p.Obj.(*Var)
		if !ok {
			return sh, nil, false
		}
		if sh.nextName != "" || sh.iterName != "" && sh.iterName != obj.Name {
			return sh, nil, false
		}
		sh.nextName = name
		sh.iterName = obj.Name
		i++
	}
	if i >= len(body) {
		return sh, nil, false
	}
	res, ok := forOfResultCall(body[i])
	if !ok {
		return sh, nil, false
	}
	if res.iterName != "" {
		if sh.iterName != "" && sh.iterName != res.iterName {
			return sh, nil, false
		}
		sh.iterName = res.iterName
	}
	if res.nextName != "" {
		if sh.nextName != "" && sh.nextName != res.nextName {
			return sh, nil, false
		}
		sh.nextName = res.nextName
	}
	if res.iterable != nil {
		if sh.iterable != nil && !forOfSameIterable(sh.iterable, res.iterable) {
			return sh, nil, false
		}
		if sh.iterable == nil {
			sh.iterable = res.iterable
		}
	}
	sh.resultName = res.name
	i++
	if i >= len(body) || !forOfDoneGuard(body[i], sh.resultName) {
		return sh, nil, false
	}
	i++
	for i < len(body) {
		if c, ok := body[i].(*Comment); ok && forOfNoiseComment(c.Text) {
			i++
			continue
		}
		if t, ok := body[i].(*Try); ok && proto.protocolTry(t) {
			i++
			continue
		}
		break
	}
	return sh, body[i:], true
}

// forOfParseKeysBody splits a for-in loop into its enumeration prefix and body.
func forOfParseKeysBody(body []Stmt, proto *forOfProtocol) (forOfIterShape, string, []Stmt, bool) {
	var sh forOfIterShape
	i := 0
	for i < len(body) {
		s := body[i]
		switch x := s.(type) {
		case *Comment:
			if forOfNoiseComment(x.Text) {
				i++
				continue
			}
		case *Try:
			if proto.neutralTry(x) {
				i++
				continue
			}
		}
		name, value, ok := forOfBindStmt(s)
		if !ok {
			break
		}
		args, ok := forOfRawArgs(value, "getpropiterator")
		if !ok {
			break
		}
		if len(args) != 1 || !forOfArgIsExpr(args[0]) || sh.iterable != nil {
			return sh, "", nil, false
		}
		sh.iterable = &Raw{Text: strings.TrimSpace(args[0])}
		sh.iterName = name
		i++
	}
	if i >= len(body) {
		return sh, "", nil, false
	}
	keyName, keyValue, ok := forOfBindStmt(body[i])
	if !ok {
		return sh, "", nil, false
	}
	args, ok := forOfRawArgs(keyValue, "getnextpropname")
	if !ok || len(args) != 1 || !forOfArgIsExpr(args[0]) {
		return sh, "", nil, false
	}
	if sh.iterName != "" && sh.iterName != args[0] {
		return sh, "", nil, false
	}
	sh.iterName = args[0]
	if keyName == "" || keyName == sh.iterName {
		return sh, "", nil, false
	}
	i++
	// The decompiler may materialize another copy of getnextpropname and test
	// that copy for undefined; consume and drop the extra bindings.
	for i < len(body) {
		name, value, ok := forOfBindStmt(body[i])
		if !ok || name == "" || name == keyName {
			break
		}
		args, ok := forOfRawArgs(value, "getnextpropname")
		if !ok || len(args) != 1 || args[0] != sh.iterName {
			break
		}
		sh.guardNames = append(sh.guardNames, name)
		i++
	}
	if i >= len(body) {
		return sh, "", nil, false
	}
	guard, ok := body[i].(*If)
	if !ok || len(guard.Else) != 0 || len(guard.Then) != 1 {
		return sh, "", nil, false
	}
	if _, ok := guard.Then[0].(*Break); !ok {
		return sh, "", nil, false
	}
	if !forOfUndefinedTest(guard.Cond, sh.iterName, keyName, sh.guardNames) {
		return sh, "", nil, false
	}
	i++
	for i < len(body) {
		if c, ok := body[i].(*Comment); ok && forOfNoiseComment(c.Text) {
			i++
			continue
		}
		if t, ok := body[i].(*Try); ok && proto.protocolTry(t) {
			i++
			continue
		}
		break
	}
	return sh, keyName, body[i:], true
}

// forOfResultCall recognizes `let r = next.call(iter)` and the direct forms
// `let r = iter.next()` and `let r = getiterator(xs[, 0]).next()`.
type forOfCallInfo struct {
	name, nextName, iterName string
	iterable                 Expr
}

func forOfResultCall(st Stmt) (forOfCallInfo, bool) {
	name, value, ok := forOfBindStmt(st)
	if !ok || name == "" {
		return forOfCallInfo{}, false
	}
	call, ok := value.(*Call)
	if !ok {
		return forOfCallInfo{}, false
	}
	callee, ok := call.Callee.(*Prop)
	if !ok {
		return forOfCallInfo{}, false
	}
	switch callee.Name {
	case "next":
		if len(call.Args) != 0 {
			return forOfCallInfo{}, false
		}
		switch obj := callee.Obj.(type) {
		case *Var:
			if obj.Name == "" {
				return forOfCallInfo{}, false
			}
			return forOfCallInfo{name: name, iterName: obj.Name}, true
		case *Raw:
			arg, ok := forOfIterRawArg(obj)
			if !ok || arg == "" {
				return forOfCallInfo{}, false
			}
			return forOfCallInfo{name: name, iterable: &Raw{Text: arg}}, true
		}
	case "call":
		if len(call.Args) != 1 {
			return forOfCallInfo{}, false
		}
		next, ok := callee.Obj.(*Var)
		if !ok || next.Name == "" {
			return forOfCallInfo{}, false
		}
		iter, ok := call.Args[0].(*Var)
		if !ok || iter.Name == "" || iter.Name == next.Name {
			return forOfCallInfo{}, false
		}
		return forOfCallInfo{name: name, nextName: next.Name, iterName: iter.Name}, true
	}
	return forOfCallInfo{}, false
}

// forOfDoneGuard recognizes `if (result.done) break;` and its `!!` form.
func forOfDoneGuard(st Stmt, resultName string) bool {
	guard, ok := st.(*If)
	if !ok || len(guard.Else) != 0 || len(guard.Then) != 1 {
		return false
	}
	if _, ok := guard.Then[0].(*Break); !ok {
		return false
	}
	e := guard.Cond
	if u, ok := e.(*Un); ok && u.Op == "!!" {
		e = u.X
	}
	p, ok := e.(*Prop)
	return ok && p.Name == "done" && isVar(p.Obj, resultName)
}

// forOfUndefinedTest recognizes the for-in termination test
// `undefined == getnextpropname(iter)` or one of the materialized copies of
// the current key.
func forOfUndefinedTest(cond Expr, iterName, keyName string, guardNames []string) bool {
	b, ok := cond.(*Bin)
	if !ok || b.Op != "==" {
		return false
	}
	leftUndef, rightUndef := forOfIsUndefined(b.L), forOfIsUndefined(b.R)
	if leftUndef == rightUndef {
		return false
	}
	other := b.R
	if rightUndef {
		other = b.L
	}
	if v, ok := other.(*Var); ok {
		if v.Name == keyName {
			return true
		}
		if slices.Contains(guardNames, v.Name) {
			return true
		}
	}
	args, ok := forOfRawArgs(other, "getnextpropname")
	return ok && len(args) == 1 && args[0] == iterName
}

func forOfIsUndefined(e Expr) bool {
	c, ok := e.(*Const)
	return ok && c.Text == "undefined"
}

// forOfResolveIterSetup locates the iterator and iter.next bindings in d.stmts
// and plans their removal. It fails rather than guess when a binding is shaped
// differently.
func (d *dctx) forOfResolveIterSetup(sh *forOfIterShape, proto *forOfProtocol) ([]int, bool) {
	var remove []int
	if sh.iterable == nil {
		if sh.iterName == "" {
			return nil, false
		}
		idx, value, ok := d.forOfFindBinding(sh.iterName, proto, func(e Expr) bool {
			_, ok := forOfIterRawArg(e)
			return ok
		})
		if !ok {
			return nil, false
		}
		arg, ok := forOfIterRawArg(value)
		if !ok || arg == "" {
			return nil, false
		}
		sh.iterable = &Raw{Text: arg}
		remove = append(remove, idx)
	} else if sh.iterName == "" {
		// The loop rebuilds the iterator with getiterator(xs).next(); a
		// matching setup binding emitted just before the loop is optional.
		if idx, name, ok := d.forOfFindIterSetup(sh.iterable, proto); ok {
			sh.iterName = name
			remove = append(remove, idx)
		}
	}
	if sh.nextName != "" {
		if sh.iterName == "" {
			return nil, false
		}
		idx, _, ok := d.forOfFindBinding(sh.nextName, proto, func(e Expr) bool {
			p, ok := e.(*Prop)
			return ok && p.Name == "next" && isVar(p.Obj, sh.iterName)
		})
		if !ok {
			return nil, false
		}
		remove = append(remove, idx)
	}
	return forOfPlanRemoval(d.stmts, remove, proto), true
}

// forOfFindIterSetup finds an optional setup binding matching iterable just
// before the loop. Only declarations, comments, and a protocol-only wrapper
// may sit between the loop and the setup, so an unrelated older binding with
// the same iterable is never removed.
func (d *dctx) forOfFindIterSetup(iterable Expr, proto *forOfProtocol) (int, string, bool) {
	want := strings.TrimSpace(exprString(iterable))
	for i, s := range slices.Backward(d.stmts) {
		if name, value, ok := forOfBindStmt(s); ok {
			if value == nil {
				continue
			}
			arg, ok := forOfIterRawArg(value)
			if !ok || strings.TrimSpace(arg) != want {
				return 0, "", false
			}
			return i, name, true
		}
		switch x := s.(type) {
		case *Comment:
			continue
		case *Try:
			if proto.neutralTry(x) {
				continue
			}
			return forOfFindIterSetupTry(i, x, want, proto)
		}
		return 0, "", false
	}
	return 0, "", false
}

// forOfFindIterSetupTry checks a try wrapper holding just the matching setup
// binding and protocol-only handlers.
func forOfFindIterSetupTry(idx int, t *Try, want string, proto *forOfProtocol) (int, string, bool) {
	name := ""
	nonComment := 0
	for _, s := range t.Body {
		if _, ok := s.(*Comment); ok {
			continue
		}
		nonComment++
		n, v, ok := forOfBindStmt(s)
		if !ok || v == nil {
			return 0, "", false
		}
		arg, ok := forOfIterRawArg(v)
		if !ok || strings.TrimSpace(arg) != want {
			return 0, "", false
		}
		name = n
	}
	if nonComment != 1 || name == "" {
		return 0, "", false
	}
	for _, h := range t.Catches {
		for _, s := range h.Body {
			if !proto.protocolHandlerStmt(s, h.Param) {
				return 0, "", false
			}
		}
	}
	return idx, name, true
}

// forOfResolveKeysSetup finds the getpropiterator binding for a for-in loop.
func (d *dctx) forOfResolveKeysSetup(sh *forOfIterShape, proto *forOfProtocol) ([]int, bool) {
	if sh.iterName == "" {
		return nil, false
	}
	if sh.iterable != nil {
		return nil, true
	}
	idx, value, ok := d.forOfFindBinding(sh.iterName, proto, func(e Expr) bool {
		args, ok := forOfRawArgs(e, "getpropiterator")
		return ok && len(args) == 1 && forOfArgIsExpr(args[0])
	})
	if !ok {
		return nil, false
	}
	args, _ := forOfRawArgs(value, "getpropiterator")
	sh.iterable = &Raw{Text: strings.TrimSpace(args[0])}
	return forOfPlanRemoval(d.stmts, []int{idx}, proto), true
}

// forOfFindBinding scans the already emitted statements backwards for the
// binding of name accepted by match. A try wrapper is accepted only when its
// body is just that binding (plus comments) and its handlers are protocol
// noise; any other shape fails recognition. Scanning stops at the first
// statement that binds the same name: using an older binding would be wrong.
func (d *dctx) forOfFindBinding(name string, proto *forOfProtocol, match func(Expr) bool) (int, Expr, bool) {
	for i, v := range slices.Backward(d.stmts) {
		if n, value, ok := forOfBindStmt(v); ok && n == name {
			if !match(value) {
				return 0, nil, false
			}
			return i, value, true
		}
		t, ok := v.(*Try)
		if !ok {
			continue
		}
		value, found, safe := forOfTryBinding(t, name, proto)
		if !found {
			continue
		}
		if !safe || !match(value) {
			return 0, nil, false
		}
		return i, value, true
	}
	return 0, nil, false
}

// forOfTryBinding returns the binding of name inside a try body. safe is false
// when the try contains anything besides that one binding and comments, or
// when a handler holds non-protocol statements.
func forOfTryBinding(t *Try, name string, proto *forOfProtocol) (value Expr, found, safe bool) {
	handlersOK := true
	for _, h := range t.Catches {
		for _, s := range h.Body {
			if !proto.protocolHandlerStmt(s, h.Param) {
				handlersOK = false
			}
		}
	}
	nonComment := 0
	for _, s := range t.Body {
		if _, ok := s.(*Comment); ok {
			continue
		}
		nonComment++
		if n, v, ok := forOfBindStmt(s); ok && n == name {
			value = v
			found = true
		}
	}
	if !found {
		return nil, false, false
	}
	return value, true, nonComment == 1 && handlersOK
}

// forOfBindStmt returns the name and value of a let or plain assignment.
func forOfBindStmt(st Stmt) (string, Expr, bool) {
	switch x := st.(type) {
	case *Let:
		if x.Name != "" {
			return x.Name, x.Value, true
		}
	case *Assign:
		if v, ok := x.Target.(*Var); ok {
			return v.Name, x.Value, true
		}
	}
	return "", nil, false
}

// forOfProtocol recognizes the compiler's iterator close/rethrow protocol.
// Names starting with $ are decompiler temporaries; vN names are only treated
// as temporaries when materialized from an iterator temporary or helper.
// That keeps a user call such as obj.return() from being mistaken for close
// noise while recognizing the spilled copies of iterator temporaries.
type forOfProtocol struct {
	temps map[string]bool
}

func newForOfProtocol(lists ...[]Stmt) *forOfProtocol {
	p := &forOfProtocol{temps: map[string]bool{}}
	for changed := true; changed; {
		changed = false
		for _, list := range lists {
			for _, s := range list {
				name, value, ok := forOfBindStmt(s)
				if !ok || value == nil || p.tempName(name) {
					continue
				}
				if p.protocolSource(value) {
					p.temps[name] = true
					changed = true
				}
			}
		}
	}
	return p
}

func (p *forOfProtocol) tempName(name string) bool {
	if strings.HasPrefix(name, "$") {
		return true
	}
	return p != nil && p.temps[name]
}

func (p *forOfProtocol) protocolSource(e Expr) bool {
	switch x := e.(type) {
	case *Var:
		return p.tempName(x.Name)
	case *Raw:
		return forOfIsInventoryRaw(x)
	case *Prop:
		return x.Name == "next" && p.protocolSource(x.Obj)
	}
	return false
}

// protocolStmt reports whether a body statement belongs to the compiler's
// iterator close/rethrow protocol.
func (p *forOfProtocol) protocolStmt(st Stmt, param string) bool {
	switch x := st.(type) {
	case *Comment:
		return true
	case *Throw:
		return p.protocolThrow(x.Value, param)
	case *Try:
		return p.protocolTry(x)
	case *Let:
		return p.protocolValue(x.Value)
	case *Assign:
		if _, ok := x.Target.(*Var); !ok {
			return false
		}
		return p.protocolValue(x.Value)
	case *ExprStmt:
		return p.protocolValue(x.Value)
	case *If:
		return p.protocolRethrowIf(x, param)
	}
	return false
}

// protocolHandlerStmt additionally accepts the rethrow spellings seen in
// compiler close handlers, such as throw vN or a constant propagated into an
// exception slot. It is only used inside catch clauses, never to drop a
// standalone statement from user loop body.
func (p *forOfProtocol) protocolHandlerStmt(st Stmt, param string) bool {
	if p.protocolStmt(st, param) {
		return true
	}
	if x, ok := st.(*Throw); ok {
		if x.Value == nil {
			return true
		}
		switch v := x.Value.(type) {
		case *Var:
			return v.Name == param || forLooksLikeTemp(v.Name)
		case *Const:
			return true
		default:
			return p.protocolValue(x.Value)
		}
	}
	return false
}

func (p *forOfProtocol) protocolThrow(e Expr, param string) bool {
	if e == nil {
		return true
	}
	if v, ok := e.(*Var); ok {
		return p.tempName(v.Name) || (param != "" && v.Name == param)
	}
	return p.protocolValue(e)
}

// protocolValue accepts the close/throw calls emitted by the protocol.
// Receivers must be compiler temporaries or raw iterator helpers; a user call
// on a named object inside a surrounding try is not protocol noise.
func (p *forOfProtocol) protocolValue(e Expr) bool {
	switch x := e.(type) {
	case *Call:
		prop, ok := x.Callee.(*Prop)
		if !ok {
			return false
		}
		switch prop.Name {
		case "return", "throw", "next", "call":
		default:
			return false
		}
		switch obj := prop.Obj.(type) {
		case *Var:
			return p.tempName(obj.Name)
		case *Raw:
			return forOfIsInventoryRaw(obj)
		}
	case *Prop:
		switch x.Name {
		case "next", "done", "return", "throw":
		default:
			return false
		}
		switch obj := x.Obj.(type) {
		case *Var:
			return p.tempName(obj.Name)
		case *Raw:
			return forOfIsInventoryRaw(obj)
		}
	case *Raw:
		return forOfRawIteratorValue(x.Text)
	}
	return false
}

func forOfRawIteratorValue(text string) bool {
	text = strings.TrimSpace(text)
	if forOfIsInventoryRaw(&Raw{Text: text}) {
		return true
	}
	for _, suffix := range []string{".next()", ".next", ".return()", ".return", ".throw()", ".throw"} {
		if before, ok := strings.CutSuffix(text, suffix); ok {
			base := strings.TrimSpace(before)
			if forOfIsInventoryRaw(&Raw{Text: base}) {
				return true
			}
		}
	}
	return false
}

func (p *forOfProtocol) protocolRethrowIf(x *If, param string) bool {
	if param == "" {
		param = "$exception"
	}
	b, ok := x.Cond.(*Bin)
	if !ok || (b.Op != "!=" && b.Op != "==") {
		return false
	}
	isParamUndefined := func(a, b Expr) bool {
		v, ok := a.(*Var)
		if !ok || v.Name != param {
			return false
		}
		c, ok := b.(*Const)
		return ok && c.Text == "undefined"
	}
	if !(isParamUndefined(b.L, b.R) || isParamUndefined(b.R, b.L)) {
		return false
	}
	for _, branch := range [][]Stmt{x.Then, x.Else} {
		for _, s := range branch {
			if _, ok := s.(*Comment); ok {
				continue
			}
			th, ok := s.(*Throw)
			if !ok || !p.rethrowValue(th.Value, param) {
				return false
			}
		}
	}
	return true
}

func (p *forOfProtocol) rethrowValue(e Expr, param string) bool {
	if e == nil {
		return true
	}
	v, ok := e.(*Var)
	if !ok {
		return p.protocolValue(e)
	}
	return v.Name == param || p.tempName(v.Name) || forLooksLikeTemp(v.Name)
}

func forOfIsInventoryRaw(e Expr) bool {
	for _, name := range []string{"getiterator", "getpropiterator", "getnextpropname"} {
		if _, ok := forOfRawArgs(e, name); ok {
			return true
		}
	}
	return false
}

// forOfRawNames lists the compiler helper spellings accepted for a canonical
// lowercase intrinsic name.
func forOfRawNames(name string) []string {
	switch name {
	case "getiterator":
		return []string{"getiterator", "getIterator"}
	case "getpropiterator":
		return []string{"getpropiterator", "getPropIterator"}
	case "getnextpropname":
		return []string{"getnextpropname", "getNextPropName"}
	}
	return []string{name}
}

// forOfIterRawArg parses getiterator(x) or getiterator(x, 0) and returns the
// iterable expression text.
func forOfIterRawArg(e Expr) (string, bool) {
	args, ok := forOfRawArgs(e, "getiterator")
	if !ok || len(args) < 1 || len(args) > 2 || len(args) == 2 && args[1] != "0" {
		return "", false
	}
	if !forOfArgIsExpr(args[0]) {
		return "", false
	}
	return strings.TrimSpace(args[0]), true
}

func forOfArgIsExpr(s string) bool {
	return strings.TrimSpace(s) != ""
}

func forOfSameIterable(a, b Expr) bool {
	return strings.TrimSpace(exprString(a)) == strings.TrimSpace(exprString(b))
}

// protocolTry reports whether a try consists only of protocol statements.
func (p *forOfProtocol) protocolTry(t *Try) bool {
	for _, s := range t.Body {
		if !p.protocolStmt(s, "") {
			return false
		}
	}
	for _, h := range t.Catches {
		if h.Type != "" && h.Type != "any" {
			return false
		}
		for _, s := range h.Body {
			if !p.protocolHandlerStmt(s, h.Param) {
				return false
			}
		}
	}
	return true
}

// closeHandler reports whether every statement in a catch clause belongs to
// the iterator-close/rethrow protocol and whether the clause performs a close
// call. closeHandler alone is not enough to drop a user try; unwrapTry also
// requires close evidence and rejects user catch bindings.
func (p *forOfProtocol) closeHandler(h Catch) (hasClose, ok bool) {
	if h.Type != "" && h.Type != "any" {
		return false, false
	}
	if h.Param != "" && h.Param != "$exception" {
		return false, false
	}
	for _, s := range h.Body {
		if !p.protocolHandlerStmt(s, h.Param) {
			return false, false
		}
		if p.closeStmt(s) {
			hasClose = true
		}
	}
	return hasClose, true
}

// unwrapTry unwraps a protected user-body try whose catch handlers are pure
// compiler iterator-close/rethrow protocol. The exception variable may not be
// used by protected or handler user code, and at least one handler must call
// .return() on an iterator temporary.
func (p *forOfProtocol) unwrapTry(t *Try) ([]Stmt, bool) {
	if len(t.Catches) == 0 {
		return nil, false
	}
	hasClose := false
	for _, h := range t.Catches {
		hc, ok := p.closeHandler(h)
		if !ok {
			return nil, false
		}
		hasClose = hasClose || hc
		if h.Param != "" && forOfMentionsStmts(t.Body, h.Param) {
			return nil, false
		}
	}
	if !hasClose {
		return nil, false
	}
	return t.Body, true
}

func (p *forOfProtocol) closeStmt(st Stmt) bool {
	switch x := st.(type) {
	case *Let:
		return p.closeExpr(x.Value)
	case *Assign:
		return p.closeExpr(x.Value)
	case *ExprStmt:
		return p.closeExpr(x.Value)
	case *Try:
		if slices.ContainsFunc(x.Body, p.closeStmt) {
			return true
		}
		for _, h := range x.Catches {
			if slices.ContainsFunc(h.Body, p.closeStmt) {
				return true
			}
		}
	case *If:
		return slices.ContainsFunc(x.Then, p.closeStmt) || slices.ContainsFunc(x.Else, p.closeStmt)
	}
	return false
}

func (p *forOfProtocol) closeExpr(e Expr) bool {
	found := false
	forOfWalkExpr(e, func(x Expr) {
		call, ok := x.(*Call)
		if !ok {
			return
		}
		prop, ok := call.Callee.(*Prop)
		if !ok || prop.Name != "return" {
			return
		}
		switch obj := prop.Obj.(type) {
		case *Var:
			if p.tempName(obj.Name) {
				found = true
			}
		case *Raw:
			if forOfIsInventoryRaw(obj) {
				found = true
			}
		}
	})
	return found
}

// forOfCleanBody removes protocol-only statements that carry no source-level
// behavior. User statements are always preserved.
func forOfCleanBody(stmts []Stmt, proto *forOfProtocol) []Stmt {
	out := make([]Stmt, 0, len(stmts))
	for _, s := range stmts {
		switch x := s.(type) {
		case *Comment:
			if forOfNoiseComment(x.Text) {
				continue
			}
		case *Try:
			if proto.protocolTry(x) {
				continue
			}
			if body, ok := proto.unwrapTry(x); ok {
				out = append(out, forOfCleanBody(body, proto)...)
				continue
			}
		case *Let:
			if x.Value == nil {
				out = append(out, s)
				continue
			}
			if proto.protocolStmt(x, "") {
				continue
			}
		case *Assign, *ExprStmt, *Throw:
			if proto.protocolStmt(s, "") {
				continue
			}
		}
		out = append(out, s)
	}
	return out
}

// forOfHasProtocolCall reports whether recovered body statements still
// mention iterator helpers or .next/.call protocol calls.
func forOfHasProtocolCall(stmts []Stmt) bool {
	return slices.ContainsFunc(stmts, forOfHasProtocolCallStmt)
}

func forOfHasProtocolCallStmt(st Stmt) bool {
	switch x := st.(type) {
	case *Let:
		return forOfHasProtocolCallExpr(x.Value)
	case *Assign:
		return forOfHasProtocolCallExpr(x.Target) || forOfHasProtocolCallExpr(x.Value)
	case *ExprStmt:
		return forOfHasProtocolCallExpr(x.Value)
	case *Return:
		return forOfHasProtocolCallExpr(x.Value)
	case *Throw:
		return forOfHasProtocolCallExpr(x.Value)
	case *If:
		return forOfHasProtocolCallExpr(x.Cond) || forOfHasProtocolCall(x.Then) || forOfHasProtocolCall(x.Else)
	case *While:
		return forOfHasProtocolCallExpr(x.Cond) || forOfHasProtocolCall(x.Body)
	case *DoWhile:
		return forOfHasProtocolCallExpr(x.Cond) || forOfHasProtocolCall(x.Body)
	case *For:
		return forOfHasProtocolCall(x.Init) || forOfHasProtocolCallExpr(x.Cond) ||
			forOfHasProtocolCall(x.Post) || forOfHasProtocolCall(x.Body)
	case *ForOf:
		return forOfHasProtocolCallExpr(x.Iterable) || forOfHasProtocolCall(x.Body)
	case *Switch:
		if forOfHasProtocolCallExpr(x.Discriminant) {
			return true
		}
		for _, c := range x.Cases {
			if forOfHasProtocolCallExpr(c.Value) || forOfHasProtocolCall(c.Body) {
				return true
			}
		}
	case *Try:
		if forOfHasProtocolCall(x.Body) {
			return true
		}
		for _, h := range x.Catches {
			if forOfHasProtocolCall(h.Body) {
				return true
			}
		}
	case *RawStmt:
		return forOfRawProtocolText(x.Text)
	}
	return false
}

func forOfHasProtocolCallExpr(e Expr) bool {
	found := false
	forOfWalkExpr(e, func(x Expr) {
		switch v := x.(type) {
		case *Prop:
			if v.Name == "next" || v.Name == "call" {
				found = true
			}
		case *Raw:
			if forOfRawProtocolText(v.Text) {
				found = true
			}
		}
	})
	return found
}

func forOfRawProtocolText(text string) bool {
	for _, name := range []string{
		"getiterator", "getIterator",
		"getpropiterator", "getPropIterator",
		"getnextpropname", "getNextPropName",
	} {
		if forOfTokenIn(text, name) {
			return true
		}
	}
	return false
}

// neutralTry reports whether a try has only comments in its body and
// protocol-only handlers, so dropping it cannot remove user code.
func (p *forOfProtocol) neutralTry(t *Try) bool {
	for _, s := range t.Body {
		if _, ok := s.(*Comment); !ok {
			return false
		}
	}
	for _, h := range t.Catches {
		for _, s := range h.Body {
			if !p.protocolHandlerStmt(s, h.Param) {
				return false
			}
		}
	}
	return true
}

// forOfNoiseComment reports a decompiler diagnostic comment emitted for an
// iterator-protocol instruction.
func forOfNoiseComment(text string) bool {
	for _, name := range []string{
		"getiterator", "getIterator",
		"getpropiterator", "getPropIterator",
		"getnextpropname", "getNextPropName",
	} {
		if strings.Contains(text, name) {
			return true
		}
	}
	return false
}

// forOfRawArgs parses an unresolved intrinsic call such as getiterator(a, 0).
func forOfRawArgs(e Expr, name string) ([]string, bool) {
	raw, ok := e.(*Raw)
	if !ok {
		return nil, false
	}
	for _, alias := range forOfRawNames(name) {
		prefix := alias + "("
		if !strings.HasPrefix(raw.Text, prefix) || !strings.HasSuffix(raw.Text, ")") {
			continue
		}
		inner := raw.Text[len(prefix) : len(raw.Text)-1]
		if strings.TrimSpace(inner) == "" {
			return nil, true
		}
		return forOfSplitArgs(inner), true
	}
	return nil, false
}

// forOfSplitArgs splits top-level call arguments, respecting nested brackets
// and string literals.
func forOfSplitArgs(s string) []string {
	var out []string
	depth := 0
	start := 0
	var quote byte
	for i := 0; i < len(s); i++ {
		c := s[i]
		if quote != 0 {
			if c == '\\' {
				i++
			} else if c == quote {
				quote = 0
			}
			continue
		}
		switch c {
		case '\'', '"', '`':
			quote = c
		case '(', '[', '{':
			depth++
		case ')', ']', '}':
			if depth > 0 {
				depth--
			}
		case ',':
			if depth == 0 {
				out = append(out, strings.TrimSpace(s[start:i]))
				start = i + 1
			}
		}
	}
	out = append(out, strings.TrimSpace(s[start:]))
	return out
}

// forOfPlanRemoval expands the setup indices with the diagnostic comment and
// neutral try that precede a setup binding, then returns the sorted indices to
// drop. Nothing is changed until recognition has fully succeeded.
func forOfPlanRemoval(stmts []Stmt, idxs []int, proto *forOfProtocol) []int {
	set := map[int]bool{}
	for _, idx := range idxs {
		if idx < 0 || idx >= len(stmts) {
			continue
		}
		set[idx] = true
		j := idx - 1
		for j >= 0 {
			c, ok := stmts[j].(*Comment)
			if !ok || !forOfNoiseComment(c.Text) {
				break
			}
			set[j] = true
			j--
		}
		if j >= 0 {
			if t, ok := stmts[j].(*Try); ok && proto.neutralTry(t) {
				set[j] = true
			}
		}
	}
	out := make([]int, 0, len(set))
	for idx := range set {
		out = append(out, idx)
	}
	sort.Ints(out)
	return out
}

// forOfApplyRemoval removes the planned setup statements from d.stmts.
func (d *dctx) forOfApplyRemoval(remove []int) {
	if len(remove) == 0 {
		return
	}
	drop := make(map[int]bool, len(remove))
	for _, idx := range remove {
		drop[idx] = true
	}
	out := d.stmts[:0]
	for i, s := range d.stmts {
		if !drop[i] {
			out = append(out, s)
		}
	}
	d.stmts = out
}

// forOfSubstValueStmt replaces result.value with the loop element variable.
// The rewrite builds new nodes and never mutates shared expressions.
func forOfSubstValueStmt(st Stmt, resultName, elem string) Stmt {
	switch x := st.(type) {
	case *Let:
		return &Let{Name: x.Name, Type: x.Type, Value: forOfSubstValueExpr(x.Value, resultName, elem), Decl: x.Decl}
	case *Assign:
		return &Assign{Target: forOfSubstValueExpr(x.Target, resultName, elem), Value: forOfSubstValueExpr(x.Value, resultName, elem)}
	case *ExprStmt:
		return &ExprStmt{Value: forOfSubstValueExpr(x.Value, resultName, elem)}
	case *Return:
		return &Return{Value: forOfSubstValueExpr(x.Value, resultName, elem)}
	case *Throw:
		return &Throw{Value: forOfSubstValueExpr(x.Value, resultName, elem)}
	case *If:
		out := &If{Cond: forOfSubstValueExpr(x.Cond, resultName, elem)}
		for _, s := range x.Then {
			out.Then = append(out.Then, forOfSubstValueStmt(s, resultName, elem))
		}
		for _, s := range x.Else {
			out.Else = append(out.Else, forOfSubstValueStmt(s, resultName, elem))
		}
		return out
	case *While:
		out := &While{Cond: forOfSubstValueExpr(x.Cond, resultName, elem)}
		for _, s := range x.Body {
			out.Body = append(out.Body, forOfSubstValueStmt(s, resultName, elem))
		}
		return out
	case *DoWhile:
		out := &DoWhile{Cond: forOfSubstValueExpr(x.Cond, resultName, elem)}
		for _, s := range x.Body {
			out.Body = append(out.Body, forOfSubstValueStmt(s, resultName, elem))
		}
		return out
	case *For:
		out := &For{Cond: forOfSubstValueExpr(x.Cond, resultName, elem)}
		for _, s := range x.Init {
			out.Init = append(out.Init, forOfSubstValueStmt(s, resultName, elem))
		}
		for _, s := range x.Post {
			out.Post = append(out.Post, forOfSubstValueStmt(s, resultName, elem))
		}
		for _, s := range x.Body {
			out.Body = append(out.Body, forOfSubstValueStmt(s, resultName, elem))
		}
		return out
	case *ForOf:
		out := &ForOf{Decl: x.Decl, Key: x.Key, Iterable: forOfSubstValueExpr(x.Iterable, resultName, elem)}
		for _, s := range x.Body {
			out.Body = append(out.Body, forOfSubstValueStmt(s, resultName, elem))
		}
		return out
	case *Switch:
		out := &Switch{Discriminant: forOfSubstValueExpr(x.Discriminant, resultName, elem)}
		for _, c := range x.Cases {
			nc := SwitchCase{Value: forOfSubstValueExpr(c.Value, resultName, elem)}
			for _, s := range c.Body {
				nc.Body = append(nc.Body, forOfSubstValueStmt(s, resultName, elem))
			}
			out.Cases = append(out.Cases, nc)
		}
		return out
	case *Try:
		out := &Try{}
		for _, s := range x.Body {
			out.Body = append(out.Body, forOfSubstValueStmt(s, resultName, elem))
		}
		for _, h := range x.Catches {
			nc := Catch{Type: h.Type, Param: h.Param}
			for _, s := range h.Body {
				nc.Body = append(nc.Body, forOfSubstValueStmt(s, resultName, elem))
			}
			out.Catches = append(out.Catches, nc)
		}
		return out
	}
	return st
}

func forOfSubstValueExpr(e Expr, resultName, elem string) Expr {
	if e == nil {
		return nil
	}
	if p, ok := e.(*Prop); ok && p.Name == "value" && isVar(p.Obj, resultName) {
		return varExpr(elem)
	}
	switch x := e.(type) {
	case *Prop:
		return &Prop{Obj: forOfSubstValueExpr(x.Obj, resultName, elem), Name: x.Name}
	case *Index:
		return &Index{Obj: forOfSubstValueExpr(x.Obj, resultName, elem), Idx: forOfSubstValueExpr(x.Idx, resultName, elem)}
	case *Call:
		out := &Call{Callee: forOfSubstValueExpr(x.Callee, resultName, elem)}
		for _, a := range x.Args {
			out.Args = append(out.Args, forOfSubstValueExpr(a, resultName, elem))
		}
		return out
	case *New:
		out := &New{Callee: forOfSubstValueExpr(x.Callee, resultName, elem)}
		for _, a := range x.Args {
			out.Args = append(out.Args, forOfSubstValueExpr(a, resultName, elem))
		}
		return out
	case *Bin:
		return &Bin{Op: x.Op, L: forOfSubstValueExpr(x.L, resultName, elem), R: forOfSubstValueExpr(x.R, resultName, elem)}
	case *Un:
		return &Un{Op: x.Op, X: forOfSubstValueExpr(x.X, resultName, elem)}
	case *Ternary:
		return &Ternary{
			Cond: forOfSubstValueExpr(x.Cond, resultName, elem),
			Then: forOfSubstValueExpr(x.Then, resultName, elem),
			Else: forOfSubstValueExpr(x.Else, resultName, elem),
		}
	case *ObjectLit:
		out := &ObjectLit{}
		for _, f := range x.Fields {
			out.Fields = append(out.Fields, ObjectField{Key: f.Key, Value: forOfSubstValueExpr(f.Value, resultName, elem)})
		}
		return out
	case *ArrayLit:
		out := &ArrayLit{Spread: append([]bool(nil), x.Spread...)}
		for _, el := range x.Elems {
			out.Elems = append(out.Elems, forOfSubstValueExpr(el, resultName, elem))
		}
		return out
	case *Await:
		return &Await{X: forOfSubstValueExpr(x.X, resultName, elem)}
	}
	return e
}

// forOfPruneDeadStores drops pure assignments to locals that are never read.
// The decompiler materializes loop-written registers as such assignments at
// the backedge; after the protocol has been removed they would otherwise
// reference deleted temporaries or add noise. Assignments with side effects
// and assignments to read variables are kept.
func forOfPruneDeadStores(d *dctx, body []Stmt) []Stmt {
	// emitLoop materializes loop-written registers as a trailing run of plain
	// assignments at the backedge. Only that run is considered; user
	// statements earlier in the body are always preserved.
	start := len(body)
	for start > 0 {
		a, ok := body[start-1].(*Assign)
		if !ok {
			break
		}
		if _, ok := a.Target.(*Var); !ok || !pureExpr(a.Value) {
			break
		}
		start--
	}
	out := append([]Stmt(nil), body[:start]...)
	for _, s := range body[start:] {
		a := s.(*Assign)
		v := a.Target.(*Var)
		if forOfReadCount(v.Name, d.stmts) == 0 && forOfReadCount(v.Name, body) == 0 {
			continue
		}
		out = append(out, s)
	}
	return out
}

// forOfReadCount counts reads of name in value positions.
func forOfReadCount(name string, stmts []Stmt) int {
	n := 0
	for _, s := range stmts {
		n += forOfReadCountStmt(s, name)
	}
	return n
}

func forOfReadCountStmt(st Stmt, name string) int {
	switch x := st.(type) {
	case *Let:
		return forOfReadCountExpr(x.Value, name)
	case *Assign:
		n := forOfReadCountExpr(x.Value, name)
		if v, ok := x.Target.(*Var); !ok || v.Name != name {
			n += forOfReadCountExpr(x.Target, name)
		}
		return n
	case *ExprStmt:
		return forOfReadCountExpr(x.Value, name)
	case *Return:
		return forOfReadCountExpr(x.Value, name)
	case *Throw:
		return forOfReadCountExpr(x.Value, name)
	case *If:
		n := forOfReadCountExpr(x.Cond, name)
		return n + forOfReadCount(name, x.Then) + forOfReadCount(name, x.Else)
	case *While:
		return forOfReadCountExpr(x.Cond, name) + forOfReadCount(name, x.Body)
	case *DoWhile:
		return forOfReadCountExpr(x.Cond, name) + forOfReadCount(name, x.Body)
	case *For:
		n := forOfReadCount(name, x.Init) + forOfReadCountExpr(x.Cond, name) + forOfReadCount(name, x.Post) + forOfReadCount(name, x.Body)
		return n
	case *ForOf:
		return forOfReadCountExpr(x.Iterable, name) + forOfReadCount(name, x.Body)
	case *Switch:
		n := forOfReadCountExpr(x.Discriminant, name)
		for _, c := range x.Cases {
			n += forOfReadCountExpr(c.Value, name) + forOfReadCount(name, c.Body)
		}
		return n
	case *Try:
		n := forOfReadCount(name, x.Body)
		for _, h := range x.Catches {
			n += forOfReadCount(name, h.Body)
		}
		return n
	case *RawStmt:
		if forOfTokenIn(x.Text, name) {
			return 1
		}
	}
	return 0
}

func forOfReadCountExpr(e Expr, name string) int {
	n := 0
	forOfWalkExpr(e, func(x Expr) {
		switch v := x.(type) {
		case *Var:
			if v.Name == name {
				n++
			}
		case *Raw:
			if forOfTokenIn(v.Text, name) {
				n++
			}
		}
	})
	return n
}

// forOfMentionsStmts reports whether any statement names name.
func forOfMentionsStmts(stmts []Stmt, name string) bool {
	for _, s := range stmts {
		if forOfMentionsStmt(s, name) {
			return true
		}
	}
	return false
}

func forOfMentionsStmt(st Stmt, name string) bool {
	switch x := st.(type) {
	case *Let:
		return forOfMentionsExpr(x.Value, name)
	case *Assign:
		return forOfMentionsExpr(x.Target, name) || forOfMentionsExpr(x.Value, name)
	case *ExprStmt:
		return forOfMentionsExpr(x.Value, name)
	case *Return:
		return forOfMentionsExpr(x.Value, name)
	case *Throw:
		return forOfMentionsExpr(x.Value, name)
	case *If:
		return forOfMentionsExpr(x.Cond, name) || forOfMentionsStmts(x.Then, name) || forOfMentionsStmts(x.Else, name)
	case *While:
		return forOfMentionsExpr(x.Cond, name) || forOfMentionsStmts(x.Body, name)
	case *DoWhile:
		return forOfMentionsExpr(x.Cond, name) || forOfMentionsStmts(x.Body, name)
	case *For:
		return forOfMentionsStmts(x.Init, name) || forOfMentionsExpr(x.Cond, name) ||
			forOfMentionsStmts(x.Post, name) || forOfMentionsStmts(x.Body, name)
	case *ForOf:
		return forOfMentionsExpr(x.Iterable, name) || forOfMentionsStmts(x.Body, name)
	case *Switch:
		if forOfMentionsExpr(x.Discriminant, name) {
			return true
		}
		for _, c := range x.Cases {
			if forOfMentionsExpr(c.Value, name) || forOfMentionsStmts(c.Body, name) {
				return true
			}
		}
	case *Try:
		if forOfMentionsStmts(x.Body, name) {
			return true
		}
		for _, h := range x.Catches {
			if forOfMentionsStmts(h.Body, name) {
				return true
			}
		}
	case *RawStmt:
		return forOfTokenIn(x.Text, name)
	}
	return false
}

func forOfMentionsExpr(e Expr, name string) bool {
	found := false
	forOfWalkExpr(e, func(x Expr) {
		switch v := x.(type) {
		case *Var:
			if v.Name == name {
				found = true
			}
		case *Raw:
			if forOfTokenIn(v.Text, name) {
				found = true
			}
		}
	})
	return found
}

// forOfWalkExpr visits every expression node.
func forOfWalkExpr(e Expr, visit func(Expr)) {
	if e == nil {
		return
	}
	visit(e)
	switch x := e.(type) {
	case *Prop:
		forOfWalkExpr(x.Obj, visit)
	case *Index:
		forOfWalkExpr(x.Obj, visit)
		forOfWalkExpr(x.Idx, visit)
	case *Call:
		forOfWalkExpr(x.Callee, visit)
		for _, a := range x.Args {
			forOfWalkExpr(a, visit)
		}
	case *New:
		forOfWalkExpr(x.Callee, visit)
		for _, a := range x.Args {
			forOfWalkExpr(a, visit)
		}
	case *Bin:
		forOfWalkExpr(x.L, visit)
		forOfWalkExpr(x.R, visit)
	case *Un:
		forOfWalkExpr(x.X, visit)
	case *Ternary:
		forOfWalkExpr(x.Cond, visit)
		forOfWalkExpr(x.Then, visit)
		forOfWalkExpr(x.Else, visit)
	case *ObjectLit:
		for _, f := range x.Fields {
			forOfWalkExpr(f.Value, visit)
		}
	case *ArrayLit:
		for _, el := range x.Elems {
			forOfWalkExpr(el, visit)
		}
	case *Await:
		forOfWalkExpr(x.X, visit)
	}
}

// forOfTokenIn reports whether text contains name as a whole identifier token,
// so that "$t1" does not match inside "$t10".
func forOfTokenIn(text, name string) bool {
	if name == "" {
		return false
	}
	for i := 0; i+len(name) <= len(text); {
		j := strings.Index(text[i:], name)
		if j < 0 {
			return false
		}
		j += i
		before := j == 0 || !forOfIdentByte(text[j-1])
		after := j+len(name) == len(text) || !forOfIdentByte(text[j+len(name)])
		if before && after {
			return true
		}
		i = j + 1
	}
	return false
}

func forOfIdentByte(c byte) bool {
	return c == '_' || c == '$' || c >= 'a' && c <= 'z' || c >= 'A' && c <= 'Z' || c >= '0' && c <= '9'
}

// forOfFreshName picks an element variable that does not collide with any name
// already visible in the surrounding statements or in the loop body.
func forOfFreshName(d *dctx, body []Stmt, base string) string {
	for i := range 100 {
		name := base
		if i > 0 {
			name = base + strconv.Itoa(i)
		}
		if forOfMentionsStmts(d.stmts, name) || forOfMentionsStmts(body, name) {
			continue
		}
		return name
	}
	return base
}
