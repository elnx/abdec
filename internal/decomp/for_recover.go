package decomp

import (
	"slices"
	"strconv"
	"strings"
)

// recoverFor recognizes a classic numeric for loop from a recovered while.
//
// The loop shape produced by loopStatement is
//
//	<init>
//	while (i < n) {
//		<body>
//		i = Number(i) + 1
//		<materialization copies>
//	}
//
// The trailing copies exist only because straight-line register writes are
// materialized at the loop backedge. recoverFor moves the loop init into the
// header, moves the counter update into the post clause, and drops copies whose
// temporaries have no other reader. Anything that is not a clear numeric loop
// is returned unchanged.
//
// l is the loop the while was emitted for, or nil when recoverFor is called
// without CFG context. It lets the copy elimination consult method liveness,
// because a register that is live at the loop header or after the loop exit can
// be read by instructions that have not been emitted yet.
func (d *dctx) recoverFor(st Stmt, l *loop) Stmt {
	w, ok := st.(*While)
	if !ok || w.Cond == nil {
		return st
	}
	cond, body := w.Cond, w.Body
	bin, ok := cond.(*Bin)
	if !ok || !forCompareOp(bin.Op) {
		return st
	}
	// Hoisting the update into the header would make a loop-level continue
	// evaluate it, so only continues that jump to the latch/update block may
	// stay in a for body. A continue emitted from a jump to the loop header
	// still targets the condition and would skip the update under for.
	if hasBlockingContinue(body) {
		return st
	}
	condVars := map[string]int{}
	addUses(bin, condVars)
	if len(condVars) == 0 {
		return st
	}
	upd, loopVar, ok := forFindUpdate(body, condVars)
	if !ok {
		return st
	}
	// Multiple possible counter updates cannot be represented by one post
	// clause without changing which update runs on each path.
	if forHasUpdate(body[:upd], loopVar) {
		return st
	}
	// Everything after the counter update must be a backedge materialization:
	// a plain assignment to a register-sized temporary or a debug-named local
	// holding a pure copy of loop state.
	for _, s := range body[upd+1:] {
		a, ok := s.(*Assign)
		if !ok {
			return st
		}
		tv, ok := a.Target.(*Var)
		if !ok || tv.Name == loopVar {
			return st
		}
		if !forLooksLikeTemp(tv.Name) && !forDroppableValue(a.Value) {
			return st
		}
	}

	f := &For{Cond: cond, Body: body[:upd]}
	f.Post = append(f.Post, body[upd])
	// Raw operands are not visible to structured use counting, so a raw
	// reference could hide the only reader of a copy. Keep every copy in that
	// case rather than risk dropping a live value.
	dropSafe := !forExprHasRaw(cond) && !forStmtsHaveRaw(body) && !forStmtsHaveRaw(d.stmts)
	for _, s := range body[upd+1:] {
		if dropSafe && d.forCanDropCopy(s, f.Body, body[upd], body[upd+1:], cond, loopVar, l) {
			continue
		}
		// Keeping an unprovably dead copy in the post clause preserves the
		// original evaluation order without polluting the loop body.
		f.Post = append(f.Post, s)
	}
	if init := d.forTakeInit(loopVar); len(init) > 0 {
		f.Init = init
	}
	return f
}

// hasBlockingContinue reports whether stmts contain a continue that cannot be
// hoisted with the loop update into a for post clause. Latch continues are
// excluded because the bytecode jumps to the update block before the header;
// labeled continues that leave the loop also keep the while shape.
func hasBlockingContinue(stmts []Stmt) bool {
	for _, s := range stmts {
		switch x := s.(type) {
		case *Continue:
			if !x.Latch {
				return true
			}
		case *labeledContinue:
			return true
		case *If:
			if hasBlockingContinue(x.Then) || hasBlockingContinue(x.Else) {
				return true
			}
		case *Try:
			if hasBlockingContinue(x.Body) || hasBlockingContinue(x.Finally) {
				return true
			}
			for _, c := range x.Catches {
				if hasBlockingContinue(c.Body) {
					return true
				}
			}
		case *While:
			if hasLabeledContinue(x.Body) || hasBlockingContinue(x.Body) {
				return true
			}
		case *DoWhile:
			if hasLabeledContinue(x.Body) || hasBlockingContinue(x.Body) {
				return true
			}
		case *For:
			if hasLabeledContinue(x.Init) || hasLabeledContinue(x.Post) || hasLabeledContinue(x.Body) {
				return true
			}
		case *ForOf:
			if hasLabeledContinue(x.Body) {
				return true
			}
		case *Switch:
			for _, c := range x.Cases {
				if hasBlockingContinue(c.Body) || hasLabeledContinue(c.Body) {
					return true
				}
			}
		}
	}
	return false
}

func forCompareOp(op string) bool {
	switch op {
	case "<", "<=", ">", ">=", "!=":
		return true
	}
	return false
}

// forFindUpdate locates the trailing counter update. Statements after it may
// only be simple register-temporary assignments; any other statement before an
// update is found means the body has a shape this recovery does not model.
func forFindUpdate(body []Stmt, condVars map[string]int) (int, string, bool) {
	for i, b := range slices.Backward(body) {
		a, ok := b.(*Assign)
		if !ok {
			return 0, "", false
		}
		tv, ok := a.Target.(*Var)
		if !ok {
			return 0, "", false
		}
		if _, inCond := condVars[tv.Name]; inCond {
			if forExprUpdates(a.Value, tv.Name) {
				return i, tv.Name, true
			}
			return 0, "", false
		}
		if !forLooksLikeTemp(tv.Name) {
			// A debug-named local can also be the target of a backedge
			// materialization copy (for example a loop-live value recorded
			// under a source name). Moving a pure copy into the post clause
			// preserves its position after the counter update as long as the
			// loop has no continue, which the caller already checked.
			if !forDroppableValue(a.Value) {
				return 0, "", false
			}
		}
	}
	return 0, "", false
}

// forExprUpdates reports whether e recomputes name from its own value, which is
// the shape of a classic for-loop counter update.
func forExprUpdates(e Expr, name string) bool {
	switch x := e.(type) {
	case *Bin:
		switch x.Op {
		case "+", "-", "*", "/", "%", "**", "<<", ">>", ">>>", "&", "|", "^":
			return forExprReads(x.L, name) || forExprReads(x.R, name)
		}
	case *Un:
		if x.Op == "++" || x.Op == "--" {
			return forExprReads(x.X, name)
		}
	}
	return false
}

func forExprReads(e Expr, name string) bool {
	if countUsesInExpr(e, name) > 0 {
		return true
	}
	// countUsesInExpr does not look inside Raw text; an unresolved operand may
	// still mention the variable.
	switch x := e.(type) {
	case *Raw:
		return strings.Contains(x.Text, name)
	case *ProtocolExpr:
		return strings.Contains(exprString(x), name)
	}
	return false
}

// forHasUpdate reports whether stmts update name on any path, including inside
// nested control flow.
func forHasUpdate(stmts []Stmt, name string) bool {
	for _, s := range stmts {
		switch x := s.(type) {
		case *Assign:
			if tv, ok := x.Target.(*Var); ok && tv.Name == name && forExprUpdates(x.Value, name) {
				return true
			}
		case *If:
			if forHasUpdate(x.Then, name) || forHasUpdate(x.Else, name) {
				return true
			}
		case *Try:
			if forHasUpdate(x.Body, name) {
				return true
			}
			for _, c := range x.Catches {
				if forHasUpdate(c.Body, name) {
					return true
				}
			}
			if forHasUpdate(x.Finally, name) {
				return true
			}
		case *While:
			if forHasUpdate(x.Body, name) {
				return true
			}
		case *DoWhile:
			if forHasUpdate(x.Body, name) {
				return true
			}
		case *For:
			if forHasUpdate(x.Init, name) || forHasUpdate(x.Post, name) || forHasUpdate(x.Body, name) {
				return true
			}
		case *ForOf:
			if forHasUpdate(x.Body, name) {
				return true
			}
		case *Switch:
			for _, c := range x.Cases {
				if forHasUpdate(c.Body, name) {
					return true
				}
			}
		}
	}
	return false
}

// forStmtsHaveRaw reports whether any statement contains an unresolved raw
// operand that structured use counting cannot inspect.
func forStmtsHaveRaw(stmts []Stmt) bool {
	return slices.ContainsFunc(stmts, forStmtHasRaw)
}

func forStmtHasRaw(s Stmt) bool {
	switch x := s.(type) {
	case *Let:
		return forExprHasRaw(x.Value)
	case *Assign:
		return forExprHasRaw(x.Target) || forExprHasRaw(x.Value)
	case *ExprStmt:
		return forExprHasRaw(x.Value)
	case *Return:
		return forExprHasRaw(x.Value)
	case *Throw:
		return forExprHasRaw(x.Value)
	case *If:
		return forExprHasRaw(x.Cond) || forStmtsHaveRaw(x.Then) || forStmtsHaveRaw(x.Else)
	case *While:
		return forExprHasRaw(x.Cond) || forStmtsHaveRaw(x.Body)
	case *DoWhile:
		return forExprHasRaw(x.Cond) || forStmtsHaveRaw(x.Body)
	case *For:
		return forStmtsHaveRaw(x.Init) || forExprHasRaw(x.Cond) ||
			forStmtsHaveRaw(x.Post) || forStmtsHaveRaw(x.Body)
	case *ForOf:
		return forExprHasRaw(x.Iterable) || forStmtsHaveRaw(x.Body)
	case *Switch:
		if forExprHasRaw(x.Discriminant) {
			return true
		}
		for _, c := range x.Cases {
			if forExprHasRaw(c.Value) || forStmtsHaveRaw(c.Body) {
				return true
			}
		}
	case *Try:
		return forStmtsHaveRaw(x.Body) || forCatchesHaveRaw(x.Catches) || forStmtsHaveRaw(x.Finally)
	case *RawStmt:
		return true
	}
	return false
}

func forCatchesHaveRaw(catches []Catch) bool {
	for _, c := range catches {
		if forStmtsHaveRaw(c.Body) {
			return true
		}
	}
	return false
}

func forExprHasRaw(e Expr) bool {
	switch x := e.(type) {
	case *Raw, *ProtocolExpr:
		return true
	case *Prop:
		return forExprHasRaw(x.Obj)
	case *Index:
		return forExprHasRaw(x.Obj) || forExprHasRaw(x.Idx)
	case *Call:
		if forExprHasRaw(x.Callee) {
			return true
		}
		if slices.ContainsFunc(x.Args, forExprHasRaw) {
			return true
		}
	case *New:
		if forExprHasRaw(x.Callee) {
			return true
		}
		if slices.ContainsFunc(x.Args, forExprHasRaw) {
			return true
		}
	case *Bin:
		return forExprHasRaw(x.L) || forExprHasRaw(x.R)
	case *Un:
		return forExprHasRaw(x.X)
	case *Ternary:
		return forExprHasRaw(x.Cond) || forExprHasRaw(x.Then) || forExprHasRaw(x.Else)
	case *ObjectLit:
		for _, f := range x.Fields {
			if forExprHasRaw(f.Value) {
				return true
			}
		}
	case *ArrayLit:
		if slices.ContainsFunc(x.Elems, forExprHasRaw) {
			return true
		}
	case *Await:
		return forExprHasRaw(x.X)
	}
	return false
}

// forCanDropCopy reports whether a backedge materialization can be deleted.
// The target must be a register temporary that nothing else reads, and the
// value must be an effect-free copy or numeric conversion. A register the
// liveness model reports live at the loop header or exit is never dropped: its
// value is read either by the next iteration or by code after the loop, which
// use counting over already-emitted statements cannot see.
func (d *dctx) forCanDropCopy(s Stmt, body []Stmt, update Stmt, tail []Stmt, cond Expr, loopVar string, l *loop) bool {
	a, ok := s.(*Assign)
	if !ok {
		return false
	}
	tv, ok := a.Target.(*Var)
	if !ok || tv.Name == loopVar || !forLooksLikeTemp(tv.Name) || !forDroppableValue(a.Value) {
		return false
	}
	if reg, ok := d.forCopyReg(tv.Name); ok && d.forCopyLive(l, reg) {
		return false
	}
	uses := map[string]int{}
	for _, st := range body {
		collectUses(st, uses)
	}
	collectUses(update, uses)
	addUses(cond, uses)
	for _, st := range tail {
		if st != s {
			collectUses(st, uses)
		}
	}
	for _, st := range d.stmts {
		collectUses(st, uses)
	}
	return uses[tv.Name] == 0
}

// forCopyReg maps a materialization target back to the local register it
// writes. Only the vN placeholders regName emits for local registers are
// mapped; $t temporaries are decompiler-level locals with no register liveness
// and keep the textual use-count fallback.
func (d *dctx) forCopyReg(name string) (uint32, bool) {
	if d.m == nil || d.m.Code == nil || len(name) < 2 || name[0] != 'v' {
		return 0, false
	}
	n, err := strconv.ParseUint(name[1:], 10, 32)
	if err != nil || n >= uint64(d.m.Code.NumVRegs) {
		return 0, false
	}
	r := uint32(n)
	// A stable debug name would have changed regName and therefore the
	// emitted target, so a mismatch means the name is not this register.
	if d.regName(r) != name {
		return 0, false
	}
	return r, true
}

// forCopyLive reports whether the register written by a backedge copy may still
// be read at the loop header or after the loop exit. Without a loop or CFG the
// model cannot answer, so the caller keeps the textual use-count behavior. A
// register beyond the model's tracked range stays conservatively live.
func (d *dctx) forCopyLive(l *loop, r uint32) bool {
	if l == nil || d.cfg == nil {
		return false
	}
	model := d.liveness()
	if int(r) >= model.regCount() {
		return true
	}
	return model.regLiveIn(l.header, r) || model.regLiveIn(l.end, r)
}

// forDroppableValue allows values whose evaluation has no observable effect.
// Property and index reads are excluded because they may run accessors.
func forDroppableValue(e Expr) bool {
	switch x := e.(type) {
	case nil, *Const, *Var:
		return true
	case *Bin:
		return forDroppableValue(x.L) && forDroppableValue(x.R)
	case *Un:
		return forDroppableValue(x.X)
	case *Call:
		switch c := x.Callee.(type) {
		case *Var:
			switch c.Name {
			case "Number", "String", "Boolean", "BigInt":
			default:
				return false
			}
		case *Raw:
			switch c.Text {
			case "Number", "String", "Boolean", "BigInt":
			default:
				return false
			}
		default:
			return false
		}
		for _, a := range x.Args {
			if !forDroppableValue(a) {
				return false
			}
		}
		return true
	}
	return false
}

// forLooksLikeTemp reports whether name is a compiler-generated register
// temporary. Named declarations are never dropped as materialization copies.
func forLooksLikeTemp(name string) bool {
	digits := name
	if strings.HasPrefix(name, "$t") {
		digits = name[2:]
	} else if len(name) > 1 && name[0] == 'v' {
		digits = name[1:]
	} else {
		return false
	}
	if digits == "" {
		return false
	}
	for _, c := range digits {
		if c < '0' || c > '9' {
			return false
		}
	}
	return true
}

// forTakeInit moves the initializer value into the for header. A lexical let
// initializer keeps its binding in the surrounding statement list: cleanup
// computes let liveness per statement list, so a plain Let inside For.Init
// would look unused, and keeping the binding outside also preserves scope for
// code after the loop. The header itself carries the assignment.
func (d *dctx) forTakeInit(name string) []Stmt {
	i := d.forInitIndex(name)
	if i < 0 {
		return nil
	}
	init := d.stmts[i]
	switch s := init.(type) {
	case *Let:
		assign := &Assign{Target: varExpr(name), Value: s.Value}
		if s.Decl {
			d.stmts[i] = &Let{Name: s.Name, Type: s.Type, Decl: true}
		} else {
			d.stmts = append(d.stmts[:i], d.stmts[i+1:]...)
		}
		return []Stmt{assign}
	case *Assign:
		d.stmts = append(d.stmts[:i], d.stmts[i+1:]...)
		return []Stmt{init}
	}
	return nil
}

// forInitIndex finds the initializer for the loop variable immediately before
// the loop. Bare register declarations emitted by materialization are skipped;
// any other preceding statement belongs to the body or to another variable and
// must not be stolen into the for header.
func (d *dctx) forInitIndex(name string) int {
	i := len(d.stmts) - 1
	for i >= 0 {
		l, ok := d.stmts[i].(*Let)
		if ok && l.Value == nil {
			i--
			continue
		}
		break
	}
	if i < 0 {
		return -1
	}
	switch s := d.stmts[i].(type) {
	case *Let:
		if s.Name == name && s.Value != nil {
			return i
		}
	case *Assign:
		if v, ok := s.Target.(*Var); ok && v.Name == name {
			return i
		}
	}
	return -1
}
