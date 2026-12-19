package decomp

import (
	"strings"

	"github.com/elnx/abdec/internal/abc"
)

// inlineSingleUseLocalArrowLetsInGroup inlines a synthetic local arrow binding
// (`let $name = (a, b) => ...;`) when it is referenced exactly once as a direct
// call/new argument. This finishes Promise-executor and callback reconstruction
// after local arrows were lifted into their defining method.
func inlineSingleUseLocalArrowLetsInGroup(f *abc.File, classes []*abc.Class, cache *methodCache) {
	if f == nil || cache == nil {
		return
	}
	for _, c := range classes {
		if c == nil {
			continue
		}
		for _, m := range c.Methods {
			if m == nil || m.Code == nil {
				continue
			}
			e := cache.get(f, m)
			if e == nil || e.err != nil || e.res == nil {
				continue
			}
			if out, ok := inlineSingleUseLocalArrowLets(e.res.Stmts); ok {
				e.res.Stmts = out
				e.invalidateNormalized()
				e.rewrite = nil
				e.types = nil
			}
		}
	}
}

func inlineSingleUseLocalArrowLets(stmts []Stmt) ([]Stmt, bool) {
	if len(stmts) == 0 {
		return stmts, false
	}
	cand := map[string]*Arrow{}
	for _, s := range stmts {
		l, ok := s.(*Let)
		if !ok || l == nil || !l.Decl || l.Name == "" || !strings.HasPrefix(l.Name, "$") || l.Value == nil {
			continue
		}
		a, ok := l.Value.(*Arrow)
		if !ok || a == nil {
			continue
		}
		cand[l.Name] = a
	}
	if len(cand) == 0 {
		return stmts, false
	}
	eligible := map[string]bool{}
	for name := range cand {
		if rawMentionsTarget(stmts, name) {
			continue
		}
		if countNamedVarRefs(stmts, name) != 1 {
			continue
		}
		if countDirectArrowArgRefs(stmts, name) != 1 {
			continue
		}
		eligible[name] = true
	}
	if len(eligible) == 0 {
		return stmts, false
	}
	used := map[string]bool{}
	changed := false
	var rewriteExpr func(Expr) (Expr, bool)
	var rewriteStmts func([]Stmt) ([]Stmt, bool)
	rewriteExprArg := func(e Expr) (Expr, bool) {
		if v, ok := e.(*Var); ok && v != nil && eligible[v.Name] && !used[v.Name] {
			a := cand[v.Name]
			if a != nil {
				used[v.Name] = true
				return a, true
			}
		}
		return rewriteExpr(e)
	}
	rewriteExpr = func(e Expr) (Expr, bool) {
		if e == nil {
			return e, false
		}
		switch x := e.(type) {
		case *Call:
			callee, ch := rewriteExpr(x.Callee)
			args := make([]Expr, len(x.Args))
			any := ch
			for i, a := range x.Args {
				na, c := rewriteExprArg(a)
				args[i] = na
				any = any || c
			}
			if !any {
				return e, false
			}
			return &Call{Callee: callee, Args: args}, true
		case *New:
			callee, ch := rewriteExpr(x.Callee)
			args := make([]Expr, len(x.Args))
			any := ch
			for i, a := range x.Args {
				na, c := rewriteExprArg(a)
				args[i] = na
				any = any || c
			}
			if !any {
				return e, false
			}
			return &New{Callee: callee, Args: args}, true
		case *Prop:
			obj, c := rewriteExpr(x.Obj)
			if !c {
				return e, false
			}
			return &Prop{Obj: obj, Name: x.Name}, true
		case *Index:
			obj, c1 := rewriteExpr(x.Obj)
			idx, c2 := rewriteExpr(x.Idx)
			if !c1 && !c2 {
				return e, false
			}
			return &Index{Obj: obj, Idx: idx}, true
		case *Bin:
			l, c1 := rewriteExpr(x.L)
			r, c2 := rewriteExpr(x.R)
			if !c1 && !c2 {
				return e, false
			}
			return &Bin{Op: x.Op, L: l, R: r}, true
		case *Un:
			inner, c := rewriteExpr(x.X)
			if !c {
				return e, false
			}
			return &Un{Op: x.Op, X: inner}, true
		case *Ternary:
			cond, c1 := rewriteExpr(x.Cond)
			then, c2 := rewriteExpr(x.Then)
			els, c3 := rewriteExpr(x.Else)
			if !c1 && !c2 && !c3 {
				return e, false
			}
			return &Ternary{Cond: cond, Then: then, Else: els}, true
		case *ObjectLit:
			fields := make([]ObjectField, len(x.Fields))
			any := false
			for i, f := range x.Fields {
				nv, c := rewriteExpr(f.Value)
				fields[i] = ObjectField{Key: f.Key, Value: nv}
				any = any || c
			}
			if !any {
				return e, false
			}
			return &ObjectLit{Fields: fields}, true
		case *ArrayLit:
			elems := make([]Expr, len(x.Elems))
			any := false
			for i, el := range x.Elems {
				ne, c := rewriteExpr(el)
				elems[i] = ne
				any = any || c
			}
			if !any {
				return e, false
			}
			return &ArrayLit{Elems: elems, Spread: x.Spread}, true
		case *Await:
			inner, c := rewriteExpr(x.X)
			if !c {
				return e, false
			}
			return &Await{X: inner}, true
		case *Cast:
			inner, c := rewriteExpr(x.X)
			if !c {
				return e, false
			}
			return &Cast{X: inner, Type: x.Type}, true
		case *Arrow:
			if x.Result != nil {
				nr, c := rewriteExpr(x.Result)
				if !c {
					return e, false
				}
				cp := *x
				cp.Result = nr
				return &cp, true
			}
			body, c := rewriteStmts(x.Body)
			if !c {
				return e, false
			}
			cp := *x
			cp.Body = body
			return &cp, true
		}
		return e, false
	}
	rewriteStmts = func(list []Stmt) ([]Stmt, bool) {
		out := make([]Stmt, 0, len(list))
		any := false
		for _, s := range list {
			switch x := s.(type) {
			case *Let:
				nv, c := rewriteExpr(x.Value)
				if c {
					any = true
					cp := *x
					cp.Value = nv
					s = &cp
				}
			case *Assign:
				nt, c1 := rewriteExpr(x.Target)
				nv, c2 := rewriteExpr(x.Value)
				if c1 || c2 {
					any = true
					s = &Assign{Target: nt, Value: nv}
				}
			case *ExprStmt:
				nv, c := rewriteExpr(x.Value)
				if c {
					any = true
					s = &ExprStmt{Value: nv}
				}
			case *Return:
				nv, c := rewriteExpr(x.Value)
				if c {
					any = true
					s = &Return{Value: nv}
				}
			case *Throw:
				nv, c := rewriteExpr(x.Value)
				if c {
					any = true
					s = &Throw{Value: nv}
				}
			case *If:
				nc, c1 := rewriteExpr(x.Cond)
				nt, c2 := rewriteStmts(x.Then)
				ne, c3 := rewriteStmts(x.Else)
				if c1 || c2 || c3 {
					any = true
					s = &If{Cond: nc, Then: nt, Else: ne}
				}
			case *While:
				nc, c1 := rewriteExpr(x.Cond)
				nb, c2 := rewriteStmts(x.Body)
				if c1 || c2 {
					any = true
					s = &While{Cond: nc, Body: nb}
				}
			case *DoWhile:
				nc, c1 := rewriteExpr(x.Cond)
				nb, c2 := rewriteStmts(x.Body)
				if c1 || c2 {
					any = true
					s = &DoWhile{Cond: nc, Body: nb}
				}
			case *For:
				ni, c1 := rewriteStmts(x.Init)
				nc, c2 := rewriteExpr(x.Cond)
				np, c3 := rewriteStmts(x.Post)
				nb, c4 := rewriteStmts(x.Body)
				if c1 || c2 || c3 || c4 {
					any = true
					s = &For{Init: ni, Cond: nc, Post: np, Body: nb}
				}
			case *ForOf:
				ni, c1 := rewriteExpr(x.Iterable)
				nb, c2 := rewriteStmts(x.Body)
				if c1 || c2 {
					any = true
					s = &ForOf{Decl: x.Decl, Key: x.Key, Iterable: ni, Body: nb}
				}
			case *Switch:
				nd, c1 := rewriteExpr(x.Discriminant)
				cases := make([]SwitchCase, len(x.Cases))
				cc := false
				for i, sc := range x.Cases {
					nv, c2 := rewriteExpr(sc.Value)
					nb, c3 := rewriteStmts(sc.Body)
					cases[i] = SwitchCase{Value: nv, Body: nb}
					cc = cc || c2 || c3
				}
				if c1 || cc {
					any = true
					s = &Switch{Discriminant: nd, Cases: cases}
				}
			case *Try:
				nb, c1 := rewriteStmts(x.Body)
				catches := make([]Catch, len(x.Catches))
				cc := false
				for i, h := range x.Catches {
					nch, c2 := rewriteStmts(h.Body)
					catches[i] = Catch{Type: h.Type, Param: h.Param, Body: nch}
					cc = cc || c2
				}
				nf, c3 := rewriteStmts(x.Finally)
				if c1 || cc || c3 {
					any = true
					s = &Try{Body: nb, Catches: catches, Finally: nf}
				}
			}
			out = append(out, s)
		}
		return out, any
	}
	out := make([]Stmt, 0, len(stmts))
	for _, s := range stmts {
		if l, ok := s.(*Let); ok && l != nil && l.Decl && eligible[l.Name] && cand[l.Name] != nil {
			out = append(out, s)
			continue
		}
		one, oc := rewriteStmts([]Stmt{s})
		if oc {
			changed = true
		}
		out = append(out, one...)
	}
	final := make([]Stmt, 0, len(out))
	for _, s := range out {
		if l, ok := s.(*Let); ok && l != nil && l.Decl && eligible[l.Name] && cand[l.Name] != nil && used[l.Name] {
			changed = true
			continue
		}
		final = append(final, s)
	}
	if !changed || len(used) == 0 {
		return stmts, false
	}
	return final, true
}

func countDirectArrowArgRefs(stmts []Stmt, name string) int {
	n := 0
	var scanExpr func(Expr)
	var scanStmts func([]Stmt)
	scanExpr = func(e Expr) {
		if e == nil {
			return
		}
		switch x := e.(type) {
		case *Call:
			scanExpr(x.Callee)
			for _, a := range x.Args {
				if v, ok := a.(*Var); ok && v != nil && v.Name == name {
					n++
					continue
				}
				scanExpr(a)
			}
		case *New:
			scanExpr(x.Callee)
			for _, a := range x.Args {
				if v, ok := a.(*Var); ok && v != nil && v.Name == name {
					n++
					continue
				}
				scanExpr(a)
			}
		case *Prop:
			scanExpr(x.Obj)
		case *Index:
			scanExpr(x.Obj)
			scanExpr(x.Idx)
		case *Bin:
			scanExpr(x.L)
			scanExpr(x.R)
		case *Un:
			scanExpr(x.X)
		case *Ternary:
			scanExpr(x.Cond)
			scanExpr(x.Then)
			scanExpr(x.Else)
		case *ObjectLit:
			for _, f := range x.Fields {
				scanExpr(f.Value)
			}
		case *ArrayLit:
			for _, el := range x.Elems {
				scanExpr(el)
			}
		case *Await:
			scanExpr(x.X)
		case *Cast:
			scanExpr(x.X)
		case *Arrow:
			if x.Result != nil {
				scanExpr(x.Result)
			}
			scanStmts(x.Body)
		}
	}
	scanStmts = func(list []Stmt) {
		for _, s := range list {
			switch x := s.(type) {
			case *Let:
				scanExpr(x.Value)
			case *Assign:
				scanExpr(x.Target)
				scanExpr(x.Value)
			case *ExprStmt:
				scanExpr(x.Value)
			case *Return:
				scanExpr(x.Value)
			case *Throw:
				scanExpr(x.Value)
			case *If:
				scanExpr(x.Cond)
				scanStmts(x.Then)
				scanStmts(x.Else)
			case *While:
				scanExpr(x.Cond)
				scanStmts(x.Body)
			case *DoWhile:
				scanStmts(x.Body)
				scanExpr(x.Cond)
			case *For:
				scanStmts(x.Init)
				scanExpr(x.Cond)
				scanStmts(x.Post)
				scanStmts(x.Body)
			case *ForOf:
				scanExpr(x.Iterable)
				scanStmts(x.Body)
			case *Switch:
				scanExpr(x.Discriminant)
				for _, c := range x.Cases {
					scanExpr(c.Value)
					scanStmts(c.Body)
				}
			case *Try:
				scanStmts(x.Body)
				for _, h := range x.Catches {
					scanStmts(h.Body)
				}
				scanStmts(x.Finally)
			}
		}
	}
	scanStmts(stmts)
	return n
}
