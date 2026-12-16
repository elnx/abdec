package decomp

import (
	"fmt"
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
	d.annotateTypes(res)
	return res, nil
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
