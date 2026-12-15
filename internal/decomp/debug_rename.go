package decomp

import (
	"slices"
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

// adoptDebugName renames the fresh temporary declaration at the end of the
// current statement list to the stable debug name of register r. It only does
// so when the temporary is not shared with another live register or lexical
// cell, when the name is not already bound to a different value, and when an
// existing declaration is visible in the current scope.
func (d *dctx) adoptDebugName(r uint32, e Expr) bool {
	v, ok := e.(*Var)
	if !ok || v == nil || !isNumberedDebugTemp(v.Name) {
		return false
	}
	name := d.debug.name(r)
	if name == "" || name == v.Name || d.need[name] {
		return false
	}
	if len(d.stmts) == 0 {
		return false
	}
	l, ok := d.stmts[len(d.stmts)-1].(*Let)
	if !ok || l.Name != v.Name || !l.Decl || l.Value == nil {
		return false
	}
	// The temporary must not be observed by any other register or lexical
	// cell; the accumulator is allowed because it is updated with it.
	if d.envMentionsIdent(v.Name, r, true, v.Name) {
		return false
	}
	if d.decls[name] {
		if !d.nameVisible(name) {
			return false
		}
		if d.envMentionsIdent(name, r, false, "") {
			return false
		}
		d.stmts[len(d.stmts)-1] = &Assign{Target: varExpr(name), Value: l.Value}
	} else {
		if d.envMentionsIdent(name, r, false, "") {
			return false
		}
		l.Name = name
		d.decls[name] = true
		d.recordScopeDecl(name)
	}
	if isVar(d.env.acc, v.Name) {
		d.env.acc = varExpr(name)
	}
	d.env.reg[r] = varExpr(name)
	return true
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
	name := l.d.debug.name(r)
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
