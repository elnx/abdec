package decomp

import (
	"strings"

	"github.com/elnx/abdec/internal/abc"
)

// lexFrameOffset returns the newlexenv instruction offset that created the
// legacy environment frame at idx. idx 0 is the captured base frame and has no
// own offset.
func (d *dctx) lexFrameOffset(idx int) (int, bool) {
	if d == nil || d.env == nil || idx <= 0 || idx >= len(d.env.lex) || idx >= len(d.env.lexOff) {
		return 0, false
	}
	return d.env.lexOff[idx], true
}

// seedOwnLexFrame fills unset slots of a newly created own environment frame
// with names recovered by the class closure graph (scope names, nested guard
// names, and argument origins). Existing scope-names entries are kept as-is.
func (d *dctx) seedOwnLexFrame(frameIdx, off int) {
	if d == nil || d.m == nil || d.env == nil || frameIdx < 0 || frameIdx >= len(d.env.lex) {
		return
	}
	graph := d.closureGraph()
	if graph == nil {
		return
	}
	frame := d.env.lex[frameIdx]
	for slot := range frame {
		if frame[slot] != nil {
			continue
		}
		info, ok := graph.ownSlotInfo(d.m.ID, off, slot)
		if !ok || info.bad || info.name == "" || info.flags&lexNameWeak != 0 {
			continue
		}
		name := info.name
		if info.flags&lexNameGeneric != 0 {
			// A raw argument-register origin can seed its own binding;
			// generic temporaries (vN) are not source names.
			if d.m.Code == nil {
				continue
			}
			if _, ok := argIndex(name, int(d.m.Code.NumArgs)); !ok {
				continue
			}
		}
		if !validIdent(name) || isReservedWord(name) || strings.HasPrefix(name, "$") ||
			name == "this" || name == "args" || name == "arguments" {
			continue
		}
		frame[slot] = varExpr(name)
	}
}

// ownSlotArgAlias reports whether the named own-slot cell is exactly the
// source parameter recovered for the argument stored into that slot, so the
// declaration is redundant with the rendered signature.
func (d *dctx) ownSlotArgAlias(idx, slot int, name string) bool {
	if d == nil || d.m == nil {
		return false
	}
	off, ok := d.lexFrameOffset(idx)
	if !ok {
		return false
	}
	graph := d.closureGraph()
	if graph == nil {
		return false
	}
	key := lexOwnSlotKey{method: d.m.ID, off: off, slot: slot}
	arg, ok := graph.slotArgs[key]
	if !ok || graph.slotArgBad[key] {
		return false
	}
	argName, ok := graph.argNameFor(d.m.ID, arg)
	return ok && argName == name
}

// ownSlotCaptured reports whether a nested closure reads this own-env slot, so
// its local binding must survive dead-store cleanup and stay available to
// lambda inlining.
func (d *dctx) ownSlotCaptured(idx, slot int) bool {
	if d == nil || d.m == nil {
		return false
	}
	off, ok := d.lexFrameOffset(idx)
	if !ok {
		return false
	}
	graph := d.closureGraph()
	return graph != nil && graph.isCapturedSlot(d.m.ID, off, slot)
}

// emitCapturedLocal preserves a source-named local for a captured lexical
// slot. The declaration is hoisted through d.need (not d.decls) and the value
// is emitted as an assignment: cleanup drops unread pure `let` bindings and
// dropDeadLocalStores drops stores for names in d.decls, while a captured
// binding is read by another method's lambda rather than this method's AST.
// Renderers declare d.need names at function entry, and lambda inlining treats
// them as the captured local's bindings.
func (d *dctx) emitCapturedLocal(name string, value Expr) bool {
	if d == nil || name == "" {
		return false
	}
	if v, ok := value.(*Var); ok && v.Name == name {
		return true
	}
	if d.capturedDecls == nil {
		d.capturedDecls = map[string]bool{}
	}
	if !d.capturedDecls[name] {
		d.capturedDecls[name] = true
		declared := false
		for _, s := range d.stmts {
			if l, ok := s.(*Let); ok && l.Name == name && l.Decl {
				declared = true
				break
			}
		}
		if !declared && !d.decls[name] {
			d.need[name] = true
		}
	} else if !d.decls[name] {
		// A snapshot/restore of the emit state may have dropped an earlier need
		// entry while the captured binding was still in use.
		declared := false
		for _, st := range d.stmts {
			if l, ok := st.(*Let); ok && l.Name == name && l.Decl {
				declared = true
				break
			}
		}
		if !declared {
			d.need[name] = true
		}
	}
	if value != nil {
		d.emit(&Assign{Target: varExpr(name), Value: value})
	}
	return true
}

// ownSlotGraphName returns the closure-graph name for one own environment
// slot reached through the legacy env stack.
func (d *dctx) ownSlotGraphName(idx, slot int) (lexSlotNameInfo, bool) {
	if d == nil || d.m == nil {
		return lexSlotNameInfo{}, false
	}
	off, ok := d.lexFrameOffset(idx)
	if !ok {
		return lexSlotNameInfo{}, false
	}
	graph := d.closureGraph()
	if graph == nil {
		return lexSlotNameInfo{}, false
	}
	return graph.ownSlotInfo(d.m.ID, off, slot)
}

// closureArgName returns the closure-graph recovered source name for one user
// argument register of m.
func closureArgName(graph *closureGraph, m *abc.Method, arg int) (string, bool) {
	if graph == nil || m == nil {
		return "", false
	}
	return graph.argNameFor(m.ID, arg)
}
