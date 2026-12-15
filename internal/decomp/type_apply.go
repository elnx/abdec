package decomp

import "strings"

// annotateTypes applies the conservative declaration type inference to the
// method's final statement tree. Inline Let statements are annotated in place;
// hoisted declarations are exposed through Result.DeclTypes. Both share one
// inference run so the renderer never has to walk the body again.
//
// Compiler temporaries ($tN, $accN, $lex*, $module, ...) keep their untyped
// form: they are implementation plumbing, not source variables, and annotating
// them would add noise to every emitted expression.
func (d *dctx) annotateTypes(res *Result) {
	if d == nil || res == nil || d.m == nil {
		return
	}
	names := make([]string, 0, len(res.Decls)+8)
	seen := make(map[string]bool, len(res.Decls)+8)
	add := func(name string) {
		if name == "" || strings.HasPrefix(name, "$") || seen[name] {
			return
		}
		seen[name] = true
		names = append(names, name)
	}
	for _, name := range res.Decls {
		add(name)
	}
	forEachStmt(d.stmts, func(s Stmt) {
		if l, ok := s.(*Let); ok {
			add(l.Name)
		}
	})
	types := inferDeclTypes(d.f, d.m, d.stmts, names)
	if len(types) == 0 {
		return
	}
	if res.DeclTypes == nil {
		res.DeclTypes = make(map[string]string, len(types))
	}
	for name, typ := range types {
		// Debug info is direct evidence; keep it when inference cannot prove a
		// type for a hoisted declaration.
		if typ != "" {
			res.DeclTypes[name] = typ
		}
	}
	forEachStmt(d.stmts, func(s Stmt) {
		l, ok := s.(*Let)
		if !ok || strings.HasPrefix(l.Name, "$") {
			return
		}
		typ := types[l.Name]
		if typ == "" {
			return
		}
		if l.Type == "" || l.Type == "any" {
			l.Type = typ
		}
	})
}
