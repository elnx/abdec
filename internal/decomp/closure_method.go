package decomp

import (
	"fmt"
	"slices"
	"sort"
	"strings"

	"github.com/elnx/abdec/internal/abc"
)

// methodForCache decompiles one method for a source group. Methods whose own
// lexical frame holds captured local bindings stay on the legacy emitter:
// the value-IR lexical lowering declares those cells in d.decls and the shared
// dead-store passes then drop stores that are only read by nested lambda
// methods. The legacy emitter preserves them through emitCapturedLocal, and the
// group lambda passes bind them into the reconstructed callbacks.
func methodForCache(f *abc.File, m *abc.Method) (res *Result, err error) {
	if methodHasCapturedOwnLocals(f, m) {
		return decompileMethodLegacy(f, m)
	}
	return Method(f, m)
}

// decompileMethodLegacy mirrors Method without the IR backend.
func decompileMethodLegacy(f *abc.File, m *abc.Method) (res *Result, err error) {
	defer func() {
		if r := recover(); r != nil {
			err = fmt.Errorf("decompiler panic: %v", r)
			res = nil
		}
	}()
	if m.Code == nil || len(m.Code.Bytes) == 0 {
		return &Result{}, nil
	}
	d := decompileMethod(f, m)
	runPostPasses(d)
	// Emit snapshot/restore around protected ranges can drop need entries
	// registered while emitting a nested loop body. capturedDecls survives the
	// snapshot, so restore the hoisted declarations for captured locals whose
	// bodies still reference them.
	for name := range d.capturedDecls {
		if !d.decls[name] {
			d.need[name] = true
		}
	}
	res = &Result{Stmts: d.stmts, Notes: d.notes, IR: d.ir}
	res.Decls, res.DeclTypes = d.resultDecls()
	if graph := methodClosureGraph(f, m); graph != nil {
		if restoreCapturedArgAliases(m, res, graph) {
			d.stmts = res.Stmts
		}
	}
	d.annotateTypes(res)
	return res, nil
}

// restoreCapturedArgAliases binds a captured argument register under the
// source/closure name its nested lambdas read. The legacy emitter suppresses
// the own-slot store when the recovered slot name matches the argument name;
// when the method renders a variadic prologue instead of a named parameter the
// slot name can still differ from the raw register (for example a compiler
// helper whose closure reads `item` while its argument is `a3`). Inserting the
// local alias keeps the captured name bound and available to local-arrow
// reconstruction and audit.
func restoreCapturedArgAliases(m *abc.Method, res *Result, graph *closureGraph) bool {
	if m == nil || m.Code == nil || res == nil || graph == nil || len(graph.capturedSlots) == 0 {
		return false
	}
	n := int(m.Code.NumArgs)
	hidden := hiddenArgCount(m, n)
	w := planBodyRewriteWithGraph(m, res, graph)
	renderedArg := func(arg int) string {
		if arg < 0 || arg >= n {
			return ""
		}
		raw := argVarName(arg)
		if w.realParams {
			idx := arg - hidden
			if idx >= 0 && idx < len(w.params) {
				return w.params[idx].name
			}
			return ""
		}
		if r := w.renames[raw]; r != "" {
			return r
		}
		return raw
	}
	bound := func(name string) bool {
		if slices.Contains(res.Decls, name) {
			return true
		}
		found := false
		forEachStmt(res.Stmts, func(s Stmt) {
			if found {
				return
			}
			switch x := s.(type) {
			case *Let:
				if x.Decl && x.Name == name {
					found = true
				}
			case *Assign:
				if v, ok := x.Target.(*Var); ok && v.Name == name {
					found = true
				}
			case *ForOf:
				if x.Decl == name {
					found = true
				}
			case *Try:
				for _, c := range x.Catches {
					if c.Param == name {
						found = true
					}
				}
			}
		})
		return found
	}
	var added []string
	seen := map[string]bool{}
	var keys []lexOwnSlotKey
	for key := range graph.capturedSlots {
		if key.method == m.ID {
			keys = append(keys, key)
		}
	}
	sort.Slice(keys, func(i, j int) bool {
		if keys[i].off != keys[j].off {
			return keys[i].off < keys[j].off
		}
		return keys[i].slot < keys[j].slot
	})
	for _, key := range keys {
		info, ok := graph.ownSlots[key]
		if !ok || info.bad || info.name == "" || info.flags&lexNameGeneric != 0 {
			continue
		}
		name := info.name
		if !validIdent(name) || isReservedWord(name) || strings.HasPrefix(name, "$") || !lexSourceName(name) ||
			name == "this" || name == "args" || name == "arguments" {
			continue
		}
		arg, ok := graph.slotArgs[key]
		if !ok || graph.slotArgBad[key] || arg < hidden || arg >= n {
			continue
		}
		if renderedArg(arg) == name || seen[name] || bound(name) {
			continue
		}
		seen[name] = true
		added = append(added, name)
	}
	if len(added) == 0 {
		return false
	}
	// Insert in reverse order after sorting so the emitted prefix follows the
	// slot order.
	sort.Strings(added)
	prefix := make([]Stmt, 0, len(added))
	for _, name := range added {
		arg := -1
		for key := range graph.capturedSlots {
			if key.method == m.ID {
				if info, ok := graph.ownSlots[key]; ok && info.name == name {
					if a, ok := graph.slotArgs[key]; ok {
						arg = a
						break
					}
				}
			}
		}
		if arg < hidden || arg >= n {
			continue
		}
		prefix = append(prefix, &Let{Name: name, Value: varExpr(argVarName(arg)), Decl: true})
	}
	if len(prefix) == 0 {
		return false
	}
	stmts := make([]Stmt, 0, len(prefix)+len(res.Stmts))
	stmts = append(stmts, prefix...)
	stmts = append(stmts, res.Stmts...)
	res.Stmts = stmts
	return true
}

// methodHasCapturedOwnLocals reports whether m creates a lexical frame with a
// captured local binding (not merely a captured user argument). Those locals
// are read only from separate compiled lambda methods, so post-emission
// dead-store cleanup would treat their defining stores as dead.
func methodHasCapturedOwnLocals(f *abc.File, m *abc.Method) bool {
	if f == nil || m == nil || m.Code == nil || len(m.Code.Bytes) == 0 || methodNameSkipped(m) {
		return false
	}
	graph := methodClosureGraph(f, m)
	if graph == nil {
		return false
	}
	if graph.hasCapturedLocal != nil {
		return graph.hasCapturedLocal[m.ID]
	}
	n := int(m.Code.NumArgs)
	hidden := hiddenArgCount(m, n)
	for key := range graph.capturedSlots {
		if key.method != m.ID {
			continue
		}
		info, ok := graph.ownSlots[key]
		if !ok || info.bad || info.name == "" {
			continue
		}
		if info.flags&lexNameGeneric != 0 || strings.HasPrefix(info.name, "$") {
			continue
		}
		if arg, ok := graph.slotArgs[key]; ok && !graph.slotArgBad[key] {
			if arg < hidden {
				continue
			}
			if argName, ok := graph.argNameFor(m.ID, arg); ok && argName == info.name {
				continue
			}
		}
		return true
	}
	return false
}
