package decomp

import "strings"

// For is a classic for loop: for (init; cond; post) { body }.
type For struct {
	Init []Stmt
	Cond Expr
	Post []Stmt
	Body []Stmt
}

func (s *For) writeStmt(b *strings.Builder, indent int) {
	writeIndent(b, indent)
	b.WriteString("for (")
	writeInlineStmts(b, s.Init)
	b.WriteString("; ")
	if s.Cond != nil {
		writeChild(b, s.Cond, 0)
	}
	b.WriteString("; ")
	writeInlineStmts(b, s.Post)
	b.WriteString(") {\n")
	b.WriteString(stmtsString(s.Body, indent+1))
	writeIndent(b, indent)
	b.WriteString("}\n")
}

// ForOf is a for-of or for-in loop. Key selects for-in; otherwise for-of.
type ForOf struct {
	Decl     string
	Key      bool
	Iterable Expr
	Body     []Stmt
}

func (s *ForOf) writeStmt(b *strings.Builder, indent int) {
	writeIndent(b, indent)
	b.WriteString("for (const ")
	name := s.Decl
	if name == "" {
		name = "$item"
	}
	b.WriteString(name)
	if s.Key {
		b.WriteString(" in ")
	} else {
		b.WriteString(" of ")
	}
	writeChild(b, s.Iterable, 0)
	b.WriteString(") {\n")
	b.WriteString(stmtsString(s.Body, indent+1))
	writeIndent(b, indent)
	b.WriteString("}\n")
}

// Switch is a source-level switch statement. A Case with a nil Value is the
// default clause.
type Switch struct {
	Discriminant Expr
	Cases        []SwitchCase
}

// SwitchCase is one case/default clause.
type SwitchCase struct {
	Value Expr
	Body  []Stmt
}

func (s *Switch) writeStmt(b *strings.Builder, indent int) {
	writeIndent(b, indent)
	b.WriteString("switch (")
	writeChild(b, s.Discriminant, 0)
	b.WriteString(") {\n")
	for _, c := range s.Cases {
		writeIndent(b, indent+1)
		if c.Value == nil {
			b.WriteString("default:\n")
		} else {
			b.WriteString("case ")
			writeChild(b, c.Value, 0)
			b.WriteString(":\n")
		}
		b.WriteString(stmtsString(c.Body, indent+2))
	}
	writeIndent(b, indent)
	b.WriteString("}\n")
}

// writeInlineStmts renders simple statements without indentation or trailing
// newlines, for the three header parts of a for loop.
func writeInlineStmts(b *strings.Builder, stmts []Stmt) {
	first := true
	for _, s := range stmts {
		text := inlineStmt(s)
		if text == "" {
			continue
		}
		if !first {
			b.WriteString(", ")
		}
		b.WriteString(text)
		first = false
	}
}

func inlineStmt(s Stmt) string {
	switch x := s.(type) {
	case *Let:
		var b strings.Builder
		if x.Decl {
			b.WriteString("let ")
		}
		b.WriteString(x.Name)
		if x.Type != "" {
			b.WriteString(": ")
			b.WriteString(x.Type)
		}
		if x.Value != nil {
			b.WriteString(" = ")
			writeChild(&b, x.Value, 0)
		}
		return b.String()
	case *Assign:
		return exprString(x.Target) + " = " + exprString(x.Value)
	case *ExprStmt:
		return exprString(x.Value)
	default:
		return strings.TrimSpace(StmtsToString([]Stmt{s}))
	}
}
