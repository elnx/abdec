package decomp

import (
	"slices"
	"sort"
	"strings"
)

// This file propagates stable debug-info local names from registers to the
// compiler temporaries that carry their values. Before it, a call result stored
// into a debug-named register still rendered as let $tN = call() and the name
// recovered from DebugInfo only appeared if the register happened to be
// materialized at a branch or loop backedge.

// isNumberedDebugTemp reports whether name is a compiler temporary allocated
// for a call, new, materialized identity, or await result.
func isNumberedDebugTemp(name string) bool {
	return numberedGeneratorName(name, "$t") || numberedGeneratorName(name, "$await")
}

// pushScope starts a nested statement-list scope for the legacy emitter.
func (d *dctx) pushScope() {
	d.scopeSeq++
	d.scopeStack = append(d.scopeStack, d.scopeSeq)
}

// popScope ends the innermost nested statement-list scope.
func (d *dctx) popScope() {
	if len(d.scopeStack) > 1 {
		d.scopeStack = d.scopeStack[:len(d.scopeStack)-1]
	}
}

func (d *dctx) currentScope() int {
	if len(d.scopeStack) == 0 {
		return 0
	}
	return d.scopeStack[len(d.scopeStack)-1]
}

// recordScopeDecl records that name was declared in the active statement-list
// scope. Only declarations actually emitted as Let call this.
func (d *dctx) recordScopeDecl(name string) {
	if name == "" {
		return
	}
	if d.scopeDecls == nil {
		d.scopeDecls = map[string][]int{}
	}
	id := d.currentScope()
	if !slices.Contains(d.scopeDecls[name], id) {
		d.scopeDecls[name] = append(d.scopeDecls[name], id)
	}
}

// nameVisible reports whether name was declared in an active enclosing scope.
func (d *dctx) nameVisible(name string) bool {
	for _, id := range d.scopeDecls[name] {
		if slices.Contains(d.scopeStack, id) {
			return true
		}
	}
	return false
}

// exprMentionsIdent reports whether e reads name as a variable or mentions it
// in opaque text.
func exprMentionsIdent(e Expr, name string) bool {
	if e == nil || name == "" {
		return false
	}
	found := false
	forOfWalkExpr(e, func(x Expr) {
		if found {
			return
		}
		switch v := x.(type) {
		case *Var:
			if v.Name == name {
				found = true
			}
		case *Raw:
			if mentionsIdent(v.Text, name) {
				found = true
			}
		}
	})
	return found
}

func (d *dctx) envMentionsIdent(name string, skipReg uint32, skipTempAcc bool, temp string) bool {
	for r, e := range d.env.reg {
		if r == skipReg {
			continue
		}
		if exprMentionsIdent(e, name) {
			return true
		}
	}
	if d.env.acc != nil {
		if skipTempAcc && isVar(d.env.acc, temp) {
			// The accumulator still holds the temporary being renamed; it is
			// updated by the caller.
		} else if exprMentionsIdent(d.env.acc, name) {
			return true
		}
	}
	for _, frame := range d.env.lex {
		for _, e := range frame {
			if exprMentionsIdent(e, name) {
				return true
			}
		}
	}
	return false
}

// debugNameAt returns the source name and type active at the current legacy
// instruction PC. Ranges outside a debug local's live range carry no name, so
// compiler scratch use of a debug register does not become a source write.
func (d *dctx) debugNameAt(r uint32) (string, string) {
	return d.debugNameAtPC(r, d.pc)
}

// debugNameAtPC resolves the source name and type of register r at one
// bytecode offset.
func (d *dctx) debugNameAtPC(r uint32, pc uint32) (string, string) {
	if d == nil || d.debug == nil {
		return "", ""
	}
	name := d.debug.nameAt(r, pc)
	if name == "" {
		return "", ""
	}
	return name, d.debug.typAt(r, pc)
}

// markDebugNameUsed records that a PC-scoped debug local name is referenced.
// The synthetic key lives in d.used so every existing probe/snapshot copy
// already preserves it.
func (d *dctx) markDebugNameUsed(name string) {
	if d == nil || d.debug == nil || name == "" {
		return
	}
	key, ok := d.debug.keyForName(name)
	if !ok {
		return
	}
	if d.used == nil {
		d.used = map[uint32]bool{}
	}
	d.used[key] = true
}

// activeRegName returns the source binding currently held by register r. When
// no binding is recorded, it falls back to the register-wide stable name or
// the vN placeholder.
func (d *dctx) activeRegName(r uint32) string {
	if d.env != nil && d.env.names != nil {
		if name := d.env.names[r]; name != "" {
			return name
		}
	}
	return d.regName(r)
}

func (d *dctx) setActiveRegName(r uint32, name string) {
	if d.env == nil || name == "" {
		return
	}
	if d.env.names == nil {
		d.env.names = map[uint32]string{}
	}
	d.env.names[r] = name
}

// inCatchHandler reports whether the current instruction is inside an
// exception handler body. Assignment materialization in handlers stays
// symbolic, which keeps compiler rethrow wrappers recognizable.
func (d *dctx) inCatchHandler() bool {
	if d == nil || d.cfg == nil || len(d.cfg.blocks) == 0 || len(d.cfg.handlers) == 0 {
		return false
	}
	pc := int(d.pc)
	blocks := d.cfg.blocks
	bi := sort.Search(len(blocks), func(i int) bool { return blocks[i].start > pc }) - 1
	if bi < 0 || pc >= blocks[bi].end {
		return false
	}
	for _, h := range d.cfg.handlers {
		if bi >= h.start && bi < h.end {
			return true
		}
	}
	return false
}

// bindDebugNameValue binds the first declaration of a PC-scoped source local.
func (d *dctx) bindDebugNameValue(r uint32, e Expr) bool {
	if d == nil || d.debug == nil || d.env == nil || e == nil {
		return false
	}
	if v, ok := e.(*Var); ok && isNumberedDebugTemp(v.Name) {
		return false
	}
	name, _ := d.debugNameAt(r)
	if name == "" || d.need[name] || strings.HasPrefix(name, "$") {
		return false
	}
	if d.decls[name] {
		// Later writes to an already declared local stay symbolic. Materializing
		// them here would duplicate control-flow recovery patterns (loop
		// element copies, protocol registers) and is not needed for the
		// declaration itself; branch and loop materialization still commit
		// them where they cross a join.
		return false
	}
	if exprMentionsIdent(e, name) || d.envMentionsIdent(name, r, false, "") {
		return false
	}
	d.setLet(name, e)
	d.finishDebugBind(r, name, e)
	return true
}

func (d *dctx) finishDebugBind(r uint32, name string, e Expr) {
	d.env.reg[r] = varExpr(name)
	d.setActiveRegName(r, name)
	if d.env.acc != nil && d.env.acc == e {
		d.env.acc = varExpr(name)
	}
	d.markDebugNameUsed(name)
}

// adoptDebugName renames a call/new/await/temporary declaration to the source
// name of register r at the current PC. The declaration may be the last
// statement (the common call/new shape) or an earlier statement in the same
// scope, as with an await result followed by the compiler resume guard or an
// object literal whose property stores were emitted after its creation.
func (d *dctx) adoptDebugName(r uint32, e Expr) bool {
	v, ok := e.(*Var)
	if !ok || v == nil || !isNumberedDebugTemp(v.Name) {
		return false
	}
	name, _ := d.debugNameAt(r)
	if name == "" || name == v.Name || d.need[name] {
		return false
	}
	idx := -1
	for i := len(d.stmts) - 1; i >= 0; i-- {
		l, ok := d.stmts[i].(*Let)
		if ok && l.Name == v.Name && l.Decl && l.Value != nil {
			idx = i
			break
		}
	}
	if idx < 0 {
		return false
	}
	// A declaration that is not the most recent statement may be shared with
	// compiler state (the await resume register or an object under
	// construction). Renaming it is safe for await results and literal
	// identities because every emitted and environment reference is rewritten
	// together. Other shared temporaries keep the conservative old check: two
	// live registers holding one call result may represent distinct source
	// values, and rewriting an older declaration would duplicate an assignment
	// pattern that the control-flow recovery passes rely on.
	shared := d.envMentionsIdent(v.Name, r, true, v.Name)
	if shared {
		l := d.stmts[idx].(*Let)
		if !sharedTempRenameSafe(v.Name, l.Value) {
			return false
		}
	}
	l := d.stmts[idx].(*Let)
	if d.decls[name] {
		if !d.nameVisible(name) || d.inCatchHandler() {
			return false
		}
		if d.envMentionsIdent(name, r, false, "") {
			return false
		}
		d.stmts[idx] = &Assign{Target: varExpr(name), Value: l.Value}
	} else {
		if d.envMentionsIdent(name, r, false, "") {
			return false
		}
		l.Name = name
		d.decls[name] = true
		d.recordScopeDecl(name)
	}
	renames := map[string]string{v.Name: name}
	d.stmts = renameStmts(d.stmts, renames)
	for rr, ex := range d.env.reg {
		d.env.reg[rr] = renameExpr(ex, renames)
	}
	if d.env.acc != nil {
		d.env.acc = renameExpr(d.env.acc, renames)
	}
	for i := range d.env.lex {
		for j := range d.env.lex[i] {
			d.env.lex[i][j] = renameExpr(d.env.lex[i][j], renames)
		}
	}
	if d.generatorPending == v.Name {
		d.generatorPending = name
	}
	d.env.reg[r] = varExpr(name)
	d.setActiveRegName(r, name)
	d.markDebugNameUsed(name)
	return true
}

func sharedTempRenameSafe(temp string, value Expr) bool {
	if strings.HasPrefix(temp, "$await") {
		return true
	}
	switch value.(type) {
	case *ObjectLit, *ArrayLit, *New:
		return true
	}
	return false
}

// noteDebugRegister remembers that value src is stored into register r. During
// lifting the register write is still a copy value; copy propagation rewrites
// its uses to the copied value, so the preferred name is attached to the root
// value of the copy chain. A value reaching two differently named registers
// keeps its synthetic temporary.
func (l *irLifter) noteDebugRegister(r uint32, src *irValue) {
	if l == nil || l.d == nil || l.d.debug == nil || src == nil {
		return
	}
	name, _ := l.d.debugNameAtPC(r, l.pc)
	if name == "" {
		return
	}
	root := irCopyRoot(src)
	if root == nil || root.hasName || root.prefConflict {
		return
	}
	if root.Def == nil || root.Def.op == irOpReg || root.Def.op == irOpCopy {
		return
	}
	if root.prefName == "" {
		root.prefName = name
		return
	}
	if root.prefName != name {
		root.prefName = ""
		root.prefConflict = true
	}
}

// irPlanDebugNames finalizes preferred debug names after optimization and
// materialization planning. A debug name is used only when exactly one
// materialized value claims it and no Phi, pinned copy, or implicit register
// read renders under the same name.
func irPlanDebugNames(d *dctx, meth *irMethod) {
	if d == nil || meth == nil {
		return
	}
	reserved := map[string]bool{}
	for _, b := range meth.Blocks {
		if b == nil {
			continue
		}
		for _, phi := range b.Phis {
			if phi == nil || phi.Result == nil {
				continue
			}
			if !phi.Acc && phi.Result.name == "" {
				if name := d.regName(phi.Reg); name != "" {
					reserved[name] = true
				}
			}
			if phi.Result.hasName && phi.Result.name != "" {
				reserved[phi.Result.name] = true
			}
		}
	}
	for _, v := range meth.Values {
		if v == nil {
			continue
		}
		if v.hasName && v.name != "" {
			reserved[v.name] = true
		}
		if v.Def != nil && v.Def.op == irOpReg && v.Def.name != "" {
			reserved[v.Def.name] = true
		}
	}
	claims := map[string][]*irValue{}
	for _, v := range meth.Values {
		if v == nil {
			continue
		}
		if v.prefConflict {
			v.prefName = ""
			continue
		}
		name := v.prefName
		if name == "" {
			continue
		}
		if v.hasName || reserved[name] || !v.materialize || len(v.effectiveUses()) == 0 {
			v.prefName = ""
			continue
		}
		claims[name] = append(claims[name], v)
	}
	for name, list := range claims {
		if len(list) != 1 {
			for _, v := range list {
				v.prefName = ""
			}
			continue
		}
		if d.decls[name] || d.need[name] || !validIdent(name) || isReservedWord(name) || strings.HasPrefix(name, "$") {
			list[0].prefName = ""
		}
	}
}
