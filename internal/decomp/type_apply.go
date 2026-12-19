package decomp

import (
	"strings"

	"github.com/elnx/abdec/internal/abc"
)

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
	// Temp reduction can remove every use of an accumulator or temporary
	// whose declaration was recorded at method entry. Drop those bindings
	// when no statement or raw text mentions them anymore.
	if len(res.Decls) > 0 {
		refs := referencedNames(d.stmts)
		raw := rawText(d.stmts)
		out := res.Decls[:0]
		for _, name := range res.Decls {
			if tempName(name) && !refs[name] && !mentionsIdent(raw, name) {
				delete(res.DeclTypes, name)
				continue
			}
			out = append(out, name)
		}
		res.Decls = out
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

// applyMethodCasts inserts a conservative `expr as T` only where bytecode
// metadata proves a narrowing: a value whose proven source type is a strict
// superclass of the declared class of a typed field/property store target or a
// prototype return slot. Unknown, any, primitive and unrelated types never
// produce a cast.
func applyMethodCasts(f *abc.File, m *abc.Method, stmts []Stmt, types map[string]string, decls map[string]bool) []Stmt {
	if f == nil || m == nil || len(stmts) == 0 {
		return stmts
	}
	c := &typeInfer{f: f, m: m, decls: decls, types: types}
	if c.types == nil {
		c.types = map[string]string{}
	}
	return c.castStmtList(stmts)
}

func (c *typeInfer) castStmtList(stmts []Stmt) []Stmt {
	var out []Stmt
	for i, s := range stmts {
		ns := c.castStmt(s)
		if ns != s && out == nil {
			out = make([]Stmt, len(stmts))
			copy(out, stmts[:i])
		}
		if out != nil {
			out[i] = ns
		}
	}
	if out == nil {
		return stmts
	}
	return out
}

func (c *typeInfer) castStmt(s Stmt) Stmt {
	switch x := s.(type) {
	case *Return:
		v := c.castValue(x.Value, seedType(c.returnType()))
		if v == x.Value {
			return x
		}
		return &Return{Value: v}
	case *Assign:
		switch x.Target.(type) {
		case *Prop, *Index:
			v := c.castValue(x.Value, c.storeTargetType(x.Target))
			if v != x.Value {
				return &Assign{Target: x.Target, Value: v}
			}
		}
	case *If:
		then := c.castStmtList(x.Then)
		els := c.castStmtList(x.Else)
		if sameStmtSlice(then, x.Then) && sameStmtSlice(els, x.Else) {
			return x
		}
		return &If{Cond: x.Cond, Then: then, Else: els}
	case *While:
		body := c.castStmtList(x.Body)
		if sameStmtSlice(body, x.Body) {
			return x
		}
		return &While{Cond: x.Cond, Body: body}
	case *DoWhile:
		body := c.castStmtList(x.Body)
		if sameStmtSlice(body, x.Body) {
			return x
		}
		return &DoWhile{Cond: x.Cond, Body: body}
	case *For:
		init := c.castStmtList(x.Init)
		post := c.castStmtList(x.Post)
		body := c.castStmtList(x.Body)
		if sameStmtSlice(init, x.Init) && sameStmtSlice(post, x.Post) && sameStmtSlice(body, x.Body) {
			return x
		}
		return &For{Init: init, Cond: x.Cond, Post: post, Body: body}
	case *ForOf:
		body := c.castStmtList(x.Body)
		if sameStmtSlice(body, x.Body) {
			return x
		}
		return &ForOf{Decl: x.Decl, Key: x.Key, Iterable: x.Iterable, Body: body}
	case *Switch:
		changed := false
		cases := make([]SwitchCase, len(x.Cases))
		for i, cs := range x.Cases {
			body := c.castStmtList(cs.Body)
			if !sameStmtSlice(body, cs.Body) {
				changed = true
			}
			cases[i] = SwitchCase{Value: cs.Value, Body: body}
		}
		if !changed {
			return x
		}
		return &Switch{Discriminant: x.Discriminant, Cases: cases}
	case *Try:
		changed := false
		body := c.castStmtList(x.Body)
		if !sameStmtSlice(body, x.Body) {
			changed = true
		}
		catches := make([]Catch, len(x.Catches))
		for i, cs := range x.Catches {
			cb := c.castStmtList(cs.Body)
			if !sameStmtSlice(cb, cs.Body) {
				changed = true
			}
			catches[i] = Catch{Type: cs.Type, Param: cs.Param, Body: cb}
		}
		fin := c.castStmtList(x.Finally)
		if !sameStmtSlice(fin, x.Finally) {
			changed = true
		}
		if !changed {
			return x
		}
		return &Try{Body: body, Catches: catches, Finally: fin}
	}
	return s
}

func (c *typeInfer) castValue(value Expr, expected string) Expr {
	if value == nil || expected == "" || expected == declAny {
		return value
	}
	if cast, ok := value.(*Cast); ok && cast.Type == expected {
		return value
	}
	src := c.exprType(value, 0)
	if src == "" || src == declAny || src == expected {
		return value
	}
	if !c.requiresDowncast(src, expected) {
		return value
	}
	return &Cast{X: value, Type: expected}
}

// requiresDowncast reports whether expected is a strict subclass of src as
// proven by the classes present in the file.
func (c *typeInfer) requiresDowncast(src, expected string) bool {
	if c.f == nil || src == expected {
		return false
	}
	srcCls := classByName(c.f, src)
	dstCls := classByName(c.f, expected)
	if srcCls == nil || dstCls == nil || srcCls == dstCls {
		return false
	}
	return c.classAssignable(dstCls, srcCls)
}
