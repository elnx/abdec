package decomp

import "strings"

// Arrow is a source-level arrow function expression reconstructed from an
// anonymous compiler lambda. Result carries a concise expression body when
// non-nil (for example `(x) => x + 1`); otherwise Body is a block body.
type Arrow struct {
	Async      bool
	Params     []string
	ParamTypes []string
	ReturnType string
	Result     Expr
	Body       []Stmt
}

func (a *Arrow) prec() int { return int(precArrow) }

func (a *Arrow) write(b *strings.Builder, parent int) {
	wrap := int(precArrow) < parent
	if wrap {
		b.WriteByte('(')
	}
	if a.Async {
		b.WriteString("async ")
	}
	b.WriteByte('(')
	for i, p := range a.Params {
		if i > 0 {
			b.WriteString(", ")
		}
		b.WriteString(p)
		if i < len(a.ParamTypes) && a.ParamTypes[i] != "" {
			b.WriteString(": ")
			b.WriteString(a.ParamTypes[i])
		}
	}
	b.WriteByte(')')
	if a.ReturnType != "" {
		b.WriteString(": ")
		b.WriteString(a.ReturnType)
	}
	b.WriteString(" => ")
	if a.Result != nil {
		if _, ok := a.Result.(*ObjectLit); ok {
			b.WriteByte('(')
			writeChild(b, a.Result, 0)
			b.WriteByte(')')
		} else {
			writeChild(b, a.Result, 0)
		}
	} else {
		b.WriteString("{\n")
		b.WriteString(stmtsString(a.Body, 1))
		b.WriteByte('}')
	}
	if wrap {
		b.WriteByte(')')
	}
}

// arrowBoundNames returns every name bound by an arrow: its parameters and any
// declaration appearing in its block body. It is intentionally flat and
// conservative for rename safety checks; real lexical analysis lives in the
// lambda prepass scope walker.
func arrowBoundNames(a *Arrow) map[string]bool {
	out := map[string]bool{}
	if a == nil {
		return out
	}
	for _, p := range a.Params {
		if p != "" {
			out[p] = true
		}
	}
	forEachStmt(a.Body, func(s Stmt) {
		switch x := s.(type) {
		case *Let:
			if x.Decl && x.Name != "" {
				out[x.Name] = true
			}
		case *ForOf:
			if x.Decl != "" {
				out[x.Decl] = true
			}
		case *Try:
			for _, c := range x.Catches {
				if c.Param != "" {
					out[c.Param] = true
				}
			}
		}
	})
	return out
}

// arrowHasBoundName reports whether any binding inside a uses a name present in
// renames. Callers avoid rewriting inside such an arrow because binding names
// shadow outer rewrites.
func arrowHasBoundName(a *Arrow, renames map[string]string) bool {
	if a == nil || len(renames) == 0 {
		return false
	}
	for name := range arrowBoundNames(a) {
		if _, ok := renames[name]; ok {
			return true
		}
	}
	return false
}

// arrowWalkExprs visits every expression nested inside an arrow body (or its
// concise result expression). The Arrow node itself is not passed to fn.
func arrowWalkExprs(a *Arrow, fn func(Expr)) {
	if a == nil {
		return
	}
	if a.Result != nil {
		walkBody([]Stmt{&ExprStmt{Value: a.Result}}, fn, nil)
	}
	walkBody(a.Body, fn, nil)
}

// arrowCountUses counts bare variable reads of name inside an arrow body.
func arrowCountUses(a *Arrow, name string) int {
	n := 0
	arrowWalkExprs(a, func(e Expr) {
		if v, ok := e.(*Var); ok && v.Name == name {
			n++
		}
	})
	return n
}
