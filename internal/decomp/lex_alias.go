package decomp

import (
	"slices"
	"sort"
	"strconv"
	"strings"
)

// resolveLexAliases collapses lexical cells whose value is a proven source
// binding and normalizes constructor receiver cells. Synthetic $lex cells are
// compiler scaffolding: when every write is a pure alias of a module/global
// binding and the cell is dead (or defined once at top level), the cell is
// removed and reads are redirected to the binding. Cells with genuine mutable
// state stay untouched.
func resolveLexAliases(d *dctx) []Stmt {
	if d == nil || len(d.stmts) == 0 {
		return nil
	}
	stmts := d.stmts
	// IR lowering emits entry-placeholder Lets for lex cells. A captured own
	// cell declared at method entry through d.need must keep its assignments:
	// remove the placeholder Let and its local-store tracking so dead-store
	// cleanup cannot drop the value read by a nested closure.
	if d.ir && len(d.capturedDecls) > 0 {
		out := make([]Stmt, 0, len(stmts))
		changed := false
		for _, s := range stmts {
			if l, ok := s.(*Let); ok && l.Decl && l.Value == nil &&
				d.capturedDecls[l.Name] && !strings.HasPrefix(l.Name, "$") {
				delete(d.decls, l.Name)
				d.need[l.Name] = true
				changed = true
				continue
			}
			out = append(out, s)
		}
		if changed {
			stmts = out
		}
	}
	if d.m != nil && d.m.IsConstructor() {
		if cells, _ := constructorReceiverCellNames(stmts); len(cells) > 0 {
			for name := range cells {
				delete(d.decls, name)
				delete(d.need, name)
				delete(d.capturedDecls, name)
			}
			if out, changed := normalizeConstructorReceiverCells(stmts); changed {
				stmts = out
			}
		}
	}
	stmts = resolveLexAliasStmts(d, stmts)
	d.stmts = stmts
	return stmts
}

func resolveLexAliasStmts(d *dctx, stmts []Stmt) []Stmt {
	candidates := map[string]bool{}
	forEachStmt(stmts, func(s Stmt) {
		if l, ok := s.(*Let); ok && strings.HasPrefix(l.Name, "$lex") {
			candidates[l.Name] = true
		}
	})
	for name := range d.decls {
		if strings.HasPrefix(name, "$lex") {
			candidates[name] = true
		}
	}
	for name := range d.need {
		if strings.HasPrefix(name, "$lex") {
			candidates[name] = true
		}
	}
	if len(candidates) == 0 {
		return stmts
	}
	stable := lexAliasStableNames(d)
	if len(stable) == 0 {
		return stmts
	}
	bound := lexLocalBoundNames(d, stmts)
	raw := rawIdentRefs(stmts)
	names := make([]string, 0, len(candidates))
	for name := range candidates {
		names = append(names, name)
	}
	sort.Strings(names)
	var out []Stmt
	for _, name := range names {
		if raw[name] {
			continue
		}
		if out == nil {
			out = append([]Stmt(nil), stmts...)
		}
		out = resolveOneLexAlias(d, out, name, stable, bound)
	}
	if out == nil {
		return stmts
	}
	return out
}

func resolveOneLexAlias(d *dctx, stmts []Stmt, name string, stable, bound map[string]bool) []Stmt {
	reads, stores := localUseCounts(stmts)
	if reads[name] > 0 && stores[name] == 0 {
		return stmts
	}
	writes, decls, bad := lexCellWrites(stmts, name)
	if bad || len(writes) == 0 {
		return stmts
	}
	if reads[name] == 0 {
		captured := lexCellCaptured(d, name)
		for _, w := range writes {
			if captured {
				if _, ok := lexStableAlias(w.value, stable, bound); !ok {
					return stmts
				}
			} else if !lexPureDeadValue(w.value) {
				return stmts
			}
		}
		next, _ := stripLexCellStmtList(stmts, name)
		delete(d.decls, name)
		delete(d.need, name)
		delete(d.capturedDecls, name)
		return next
	}
	alias := ""
	same := true
	for _, w := range writes {
		a, ok := lexStableAlias(w.value, stable, bound)
		if !ok {
			return stmts
		}
		if alias == "" {
			alias = a
		} else if alias != a {
			same = false
		}
	}
	if !same || len(writes) != 1 || writes[0].top < 0 {
		return stmts
	}
	_ = decls
	if lexHasLabels(stmts) {
		return stmts
	}
	for i := range writes[0].top {
		if lexStmtReadsName(stmts[i], name) {
			return stmts
		}
	}
	next, _ := stripLexCellStmtList(stmts, name)
	next = renameStmts(next, map[string]string{name: alias})
	delete(d.decls, name)
	delete(d.need, name)
	delete(d.capturedDecls, name)
	return next
}

type lexCellWrite struct {
	top   int
	value Expr
}

// lexCellWrites collects every value stored into name. top is the top-level
// statement index when the write is a direct top-level statement, or -1
// inside nested control flow. bad reports an unrepresentable binding position
// (loop declaration or catch parameter).
func lexCellWrites(stmts []Stmt, name string) (writes []lexCellWrite, decls int, bad bool) {
	var visit func([]Stmt, int)
	visit = func(list []Stmt, top int) {
		for i, s := range list {
			idx := -1
			if top >= 0 {
				idx = i
			}
			switch x := s.(type) {
			case *Let:
				if x.Name == name {
					if x.Value == nil {
						decls++
					} else {
						writes = append(writes, lexCellWrite{top: idx, value: x.Value})
					}
				}
			case *Assign:
				if v, ok := x.Target.(*Var); ok && v.Name == name {
					writes = append(writes, lexCellWrite{top: idx, value: x.Value})
				}
			case *If:
				visit(x.Then, -1)
				visit(x.Else, -1)
			case *While:
				visit(x.Body, -1)
			case *DoWhile:
				visit(x.Body, -1)
			case *For:
				visit(x.Init, -1)
				visit(x.Post, -1)
				visit(x.Body, -1)
			case *ForOf:
				if x.Decl == name {
					bad = true
				}
				visit(x.Body, -1)
			case *Switch:
				for _, c := range x.Cases {
					visit(c.Body, -1)
				}
			case *Try:
				visit(x.Body, -1)
				for _, c := range x.Catches {
					if c.Param == name {
						bad = true
					}
					visit(c.Body, -1)
				}
				visit(x.Finally, -1)
			}
		}
	}
	visit(stmts, 0)
	return writes, decls, bad
}

// lexCellCaptured reports whether an own lexical slot encoded in a synthetic
// $lex<frameOff>_<slot> cell is read by a nested closure.
func lexCellCaptured(d *dctx, name string) bool {
	if d == nil || d.m == nil || d.f == nil {
		return false
	}
	rest, ok := strings.CutPrefix(name, "$lex")
	if !ok {
		return false
	}
	frame, slotText, ok := strings.Cut(rest, "_")
	if !ok {
		return false
	}
	off, err := strconv.Atoi(frame)
	if err != nil {
		return false
	}
	slot, err := strconv.Atoi(slotText)
	if err != nil {
		return false
	}
	graph := d.closureGraph()
	return graph != nil && graph.isCapturedSlot(d.m.ID, off, slot)
}

// lexPureDeadValue reports whether an unreferenced cell store can be dropped
// without losing evaluation effects. Bare variable reads and primitive
// literals are side-effect free.
func lexPureDeadValue(e Expr) bool {
	switch x := e.(type) {
	case *Var:
		return x != nil && x.Name != ""
	case *Const:
		return x != nil
	}
	return false
}

func lexStableAlias(e Expr, stable, bound map[string]bool) (string, bool) {
	v, ok := e.(*Var)
	if !ok || v == nil || v.Name == "" {
		return "", false
	}
	if bound[v.Name] && v.Name != "this" {
		return "", false
	}
	if v.Name == "this" || stable[v.Name] {
		return v.Name, true
	}
	return "", false
}

// lexAliasStableNames collects source bindings that are stable within a
// method: module imports/exports, top-level functions/classes/enums and the
// module variable names recovered by the decompiler. Local variables are
// excluded by lexLocalBoundNames.
func lexAliasStableNames(d *dctx) map[string]bool {
	names := map[string]bool{}
	if d == nil {
		return names
	}
	if d.f != nil && d.m != nil {
		if c := d.f.ClassAt(d.m.ClassID); c != nil {
			if md := d.f.ModuleDataForClass(c); md != nil {
				for _, imp := range md.Imports {
					if imp.LocalName != "" {
						names[imp.LocalName] = true
					}
				}
				for _, ex := range md.Exports {
					if ex.LocalName != "" {
						names[ex.LocalName] = true
					}
				}
			}
			mainID := uint32(0)
			hasMain := false
			for _, m := range c.Methods {
				if m == nil {
					continue
				}
				if m.Name == "func_main_0" {
					mainID, hasMain = m.ID, true
				}
				info := parseModuleMethod(m)
				switch info.kind {
				case moduleMethodTopNamed:
					if n := lexMethodName(m.Name); n != "" {
						names[n] = true
					}
				case moduleMethodGroupCtor, moduleMethodEnum:
					if info.ctorName != "" {
						names[info.ctorName] = true
					}
				}
			}
			// Module lexical bindings (for example file-scope constants) live in
			// the func_main_0 environment frame. A captured read from that frame
			// proves the binding is stable module scope.
			if hasMain {
				if graph := d.closureGraph(); graph != nil {
					if chain := graph.captures[d.m.ID]; chain != nil {
						for level, origin := range chain.origins {
							if !origin.valid || origin.method != mainID || level >= len(chain.levels) {
								continue
							}
							for slot, name := range chain.levels[level] {
								if chain.isGeneric(level, slot) || !lexSourceName(name) || strings.HasPrefix(name, "$") {
									continue
								}
								names[name] = true
							}
						}
					}
				}
			}
		}
	}
	for _, n := range d.moduleName {
		if n != "" {
			names[n] = true
		}
	}
	for _, n := range d.localNames {
		if n != "" {
			names[n] = true
		}
	}
	for _, n := range d.exportNames {
		if n != "" {
			names[n] = true
		}
	}
	for _, n := range []string{
		"undefined", "globalThis", "Object", "Array", "Math", "JSON", "Map",
		"Set", "Date", "RegExp", "String", "Number", "Boolean", "Promise",
		"Error", "Uint8Array", "Reflect", "Symbol", "console",
	} {
		names[n] = true
	}
	delete(names, "this")
	return names
}

func lexLocalBoundNames(d *dctx, stmts []Stmt) map[string]bool {
	bound := map[string]bool{}
	for name := range d.decls {
		bound[name] = true
	}
	for _, s := range stmts {
		if l, ok := s.(*Let); ok && l.Name != "" {
			bound[l.Name] = true
		}
	}
	forEachStmt(stmts, func(s Stmt) {
		switch x := s.(type) {
		case *Let:
			if x.Name != "" {
				bound[x.Name] = true
			}
		case *Assign:
			if v, ok := x.Target.(*Var); ok && v.Name != "" {
				bound[v.Name] = true
			}
		case *ForOf:
			if x.Decl != "" {
				bound[x.Decl] = true
			}
		case *Try:
			for _, c := range x.Catches {
				if c.Param != "" {
					bound[c.Param] = true
				}
			}
		}
	})
	if d.m != nil {
		for _, p := range d.m.ParamNames() {
			if p = strings.TrimSpace(p); p != "" {
				bound[p] = true
			}
		}
	}
	return bound
}

func lexHasLabels(stmts []Stmt) bool {
	found := false
	forEachStmt(stmts, func(s Stmt) {
		switch s.(type) {
		case *Goto, *Label:
			found = true
		}
	})
	return found
}

func lexStmtReadsName(s Stmt, name string) bool {
	found := false
	walkBody([]Stmt{s}, func(e Expr) {
		if found {
			return
		}
		if v, ok := e.(*Var); ok && v.Name == name {
			found = true
		}
	}, func(text string) {
		if slices.Contains(identTokens(text), name) {
			found = true
		}
	})
	return found
}

func stripLexCellStmtList(stmts []Stmt, name string) ([]Stmt, bool) {
	if len(stmts) == 0 {
		return stmts, false
	}
	out := make([]Stmt, 0, len(stmts))
	changed := false
	for _, s := range stmts {
		switch x := s.(type) {
		case *Let:
			if x.Name == name {
				changed = true
				continue
			}
		case *Assign:
			if v, ok := x.Target.(*Var); ok && v.Name == name {
				changed = true
				continue
			}
		case *If:
			var c1, c2 bool
			x.Then, c1 = stripLexCellStmtList(x.Then, name)
			x.Else, c2 = stripLexCellStmtList(x.Else, name)
			changed = c1 || c2 || changed
		case *While:
			var c bool
			x.Body, c = stripLexCellStmtList(x.Body, name)
			changed = c || changed
		case *DoWhile:
			var c bool
			x.Body, c = stripLexCellStmtList(x.Body, name)
			changed = c || changed
		case *For:
			var c1, c2, c3 bool
			x.Init, c1 = stripLexCellStmtList(x.Init, name)
			x.Post, c2 = stripLexCellStmtList(x.Post, name)
			x.Body, c3 = stripLexCellStmtList(x.Body, name)
			changed = c1 || c2 || c3 || changed
		case *ForOf:
			var c bool
			x.Body, c = stripLexCellStmtList(x.Body, name)
			changed = c || changed
		case *Switch:
			for i := range x.Cases {
				var c bool
				x.Cases[i].Body, c = stripLexCellStmtList(x.Cases[i].Body, name)
				changed = c || changed
			}
		case *Try:
			var c bool
			x.Body, c = stripLexCellStmtList(x.Body, name)
			changed = c || changed
			for i := range x.Catches {
				x.Catches[i].Body, c = stripLexCellStmtList(x.Catches[i].Body, name)
				changed = c || changed
			}
			x.Finally, c = stripLexCellStmtList(x.Finally, name)
			changed = c || changed
		}
		out = append(out, s)
	}
	if !changed {
		return stmts, false
	}
	return out, true
}
