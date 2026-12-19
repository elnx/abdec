package decomp

import (
	"strconv"
	"strings"
)

// Expr is a source-level expression tree.
type Expr interface {
	prec() int
	write(b *strings.Builder, parent int)
}

func exprString(e Expr) string {
	if e == nil {
		return "undefined"
	}
	var b strings.Builder
	e.write(&b, 0)
	return b.String()
}

type precedence int

const (
	precArrow precedence = iota + 1
	precTernary
	precOr
	precAnd
	precBitOr
	precBitXor
	precBitAnd
	precEquality
	precRelational
	precShift
	precAdditive
	precMultiplicative
	precUnary
	precPostfix
	precAtom
)

// Const is a literal or a named primitive value.
type Const struct {
	Text string
}

func (c *Const) prec() int                       { return int(precAtom) }
func (c *Const) write(b *strings.Builder, _ int) { b.WriteString(c.Text) }

func undefinedExpr() Expr { return &Const{Text: "undefined"} }
func nullExpr() Expr      { return &Const{Text: "null"} }
func boolExpr(v bool) Expr {
	if v {
		return &Const{Text: "true"}
	}
	return &Const{Text: "false"}
}
func intExpr(v int64) Expr     { return &Const{Text: strconv.FormatInt(v, 10)} }
func uintExpr(v uint64) Expr   { return &Const{Text: strconv.FormatUint(v, 10)} }
func floatExpr(v float64) Expr { return &Const{Text: strconv.FormatFloat(v, 'g', -1, 64)} }
func stringExpr(s string) Expr { return &Const{Text: strconv.Quote(s)} }

// Var is a local variable or argument.
type Var struct{ Name string }

func (v *Var) prec() int                       { return int(precAtom) }
func (v *Var) write(b *strings.Builder, _ int) { b.WriteString(v.Name) }
func varExpr(name string) Expr                 { return &Var{Name: name} }

// Raw is an unresolved expression or a compiler intrinsic call.
type Raw struct{ Text string }

func (r *Raw) prec() int                       { return int(precAtom) }
func (r *Raw) write(b *strings.Builder, _ int) { b.WriteString(r.Text) }

// Prop is obj.name.
type Prop struct {
	Obj  Expr
	Name string
}

func (p *Prop) prec() int { return int(precPostfix) }
func (p *Prop) write(b *strings.Builder, parent int) {
	if validIdent(p.Name) {
		writeChild(b, p.Obj, int(precPostfix))
		b.WriteByte('.')
		b.WriteString(p.Name)
		return
	}
	p.Index().write(b, parent)
}

func (p *Prop) Index() Expr { return &Index{Obj: p.Obj, Idx: stringExpr(p.Name)} }

// Index is obj[idx].
type Index struct {
	Obj Expr
	Idx Expr
}

func (x *Index) prec() int { return int(precPostfix) }
func (x *Index) write(b *strings.Builder, _ int) {
	writeChild(b, x.Obj, int(precPostfix))
	b.WriteByte('[')
	writeChild(b, x.Idx, 0)
	b.WriteByte(']')
}

// Call is callee(args). When Callee is a Prop it renders as a method call.
type Call struct {
	Callee Expr
	Args   []Expr
}

func (c *Call) prec() int { return int(precPostfix) }
func (c *Call) write(b *strings.Builder, _ int) {
	writeChild(b, c.Callee, int(precPostfix))
	b.WriteByte('(')
	writeArgs(b, c.Args)
	b.WriteByte(')')
}

// New is new callee(args).
type New struct {
	Callee Expr
	Args   []Expr
}

func (n *New) prec() int { return int(precPostfix) }
func (n *New) write(b *strings.Builder, _ int) {
	b.WriteString("new ")
	writeChild(b, n.Callee, int(precPostfix))
	b.WriteByte('(')
	writeArgs(b, n.Args)
	b.WriteByte(')')
}

// Bin is a binary operation.
type Bin struct {
	Op   string
	L, R Expr
}

func (x *Bin) prec() int {
	switch x.Op {
	case "||":
		return int(precOr)
	case "&&":
		return int(precAnd)
	case "|":
		return int(precBitOr)
	case "^":
		return int(precBitXor)
	case "&":
		return int(precBitAnd)
	case "==", "!=", "===", "!==":
		return int(precEquality)
	case "<", ">", "<=", ">=", "in", "instanceof":
		return int(precRelational)
	case "<<", ">>", ">>>":
		return int(precShift)
	case "+", "-":
		return int(precAdditive)
	case "*", "/", "%", "**":
		return int(precMultiplicative)
	}
	return int(precAtom)
}
func (x *Bin) write(b *strings.Builder, parent int) {
	p := x.prec()
	wrap := int(p) < parent
	if wrap {
		b.WriteByte('(')
	}
	// Exponentiation and shift are right/left associative; ArkTS source is
	// overwhelmingly parenthesized by the compiler pattern, so keep both
	// operands at this precedence level.
	writeChild(b, x.L, p)
	b.WriteByte(' ')
	b.WriteString(x.Op)
	b.WriteByte(' ')
	writeChild(b, x.R, p+1)
	if wrap {
		b.WriteByte(')')
	}
}

// Un is a unary or prefix operation.
type Un struct {
	Op string
	X  Expr
}

func (u *Un) prec() int { return int(precUnary) }
func (u *Un) write(b *strings.Builder, _ int) {
	b.WriteString(u.Op)
	if u.Op == "typeof" || u.Op == "await" || u.Op == "void" || u.Op == "delete" {
		b.WriteByte(' ')
	}
	writeChild(b, u.X, int(precUnary))
}

// Ternary is cond ? a : b.
type Ternary struct {
	Cond, Then, Else Expr
}

func (t *Ternary) prec() int { return int(precTernary) }
func (t *Ternary) write(b *strings.Builder, parent int) {
	wrap := int(precTernary) < parent
	if wrap {
		b.WriteByte('(')
	}
	writeChild(b, t.Cond, int(precTernary)+1)
	b.WriteString(" ? ")
	writeChild(b, t.Then, int(precTernary))
	b.WriteString(" : ")
	writeChild(b, t.Else, int(precTernary))
	if wrap {
		b.WriteByte(')')
	}
}

// ObjectField is one key: value pair of an object literal.
type ObjectField struct {
	Key   string
	Value Expr
}

// ObjectLit is { key: value, ... }.
type ObjectLit struct{ Fields []ObjectField }

func (o *ObjectLit) prec() int { return int(precAtom) }
func (o *ObjectLit) write(b *strings.Builder, _ int) {
	if len(o.Fields) == 0 {
		b.WriteString("{}")
		return
	}
	b.WriteString("{ ")
	for i, f := range o.Fields {
		if i > 0 {
			b.WriteString(", ")
		}
		if validIdent(f.Key) {
			b.WriteString(f.Key)
		} else {
			b.WriteString(strconv.Quote(f.Key))
		}
		b.WriteString(": ")
		writeChild(b, f.Value, 0)
	}
	b.WriteString(" }")
}

// ArrayLit is [a, b, ...c].
type ArrayLit struct {
	Elems  []Expr
	Spread []bool
}

func (a *ArrayLit) prec() int { return int(precAtom) }
func (a *ArrayLit) write(b *strings.Builder, _ int) {
	b.WriteByte('[')
	for i, e := range a.Elems {
		if i > 0 {
			b.WriteString(", ")
		}
		if i < len(a.Spread) && a.Spread[i] {
			b.WriteString("...")
		}
		writeChild(b, e, 0)
	}
	b.WriteByte(']')
}

// Await is await x.
type Await struct{ X Expr }

func (a *Await) prec() int { return int(precUnary) }
func (a *Await) write(b *strings.Builder, _ int) {
	b.WriteString("await ")
	writeChild(b, a.X, int(precUnary))
}

// Cast is expr as Type. The decompiler only creates a Cast when bytecode
// metadata proves a narrowing (a typed field or prototype return expects a
// subclass of the expression's proven type).
type Cast struct {
	X    Expr
	Type string
}

func (c *Cast) prec() int { return int(precRelational) }
func (c *Cast) write(b *strings.Builder, parent int) {
	wrap := int(precRelational) < parent
	if wrap {
		b.WriteByte('(')
	}
	writeChild(b, c.X, int(precRelational))
	b.WriteString(" as ")
	b.WriteString(c.Type)
	if wrap {
		b.WriteByte(')')
	}
}

func writeChild(b *strings.Builder, e Expr, parent int) {
	if e == nil {
		b.WriteString("undefined")
		return
	}
	e.write(b, parent)
}

func writeArgs(b *strings.Builder, args []Expr) {
	for i, a := range args {
		if i > 0 {
			b.WriteString(", ")
		}
		writeChild(b, a, 0)
	}
}

func validIdent(s string) bool {
	if s == "" {
		return false
	}
	for i, r := range s {
		if r == '_' || r == '$' || r >= 'a' && r <= 'z' || r >= 'A' && r <= 'Z' || r >= '0' && r <= '9' {
			if i == 0 && r >= '0' && r <= '9' {
				return false
			}
			continue
		}
		return false
	}
	return true
}

// Stmt is a source-level statement.
type Stmt interface {
	writeStmt(b *strings.Builder, indent int)
}

func writeIndent(b *strings.Builder, n int) {
	for range n {
		b.WriteString("  ")
	}
}

func writeStmts(b *strings.Builder, stmts []Stmt, indent int) {
	for _, s := range stmts {
		s.writeStmt(b, indent)
	}
}

func stmtsString(stmts []Stmt, indent int) string {
	var b strings.Builder
	for _, s := range stmts {
		s.writeStmt(&b, indent)
	}
	return b.String()
}

// Let declares (Decl) or assigns a variable.
type Let struct {
	Name  string
	Type  string
	Value Expr
	Decl  bool
}

func (l *Let) writeStmt(b *strings.Builder, indent int) {
	writeIndent(b, indent)
	if l.Decl {
		b.WriteString("let ")
	}
	b.WriteString(l.Name)
	if l.Type != "" {
		b.WriteString(": ")
		b.WriteString(l.Type)
	}
	if l.Value != nil {
		b.WriteString(" = ")
		writeChild(b, l.Value, 0)
	}
	b.WriteString(";\n")
}

// Assign is target = value.
type Assign struct {
	Target Expr
	Value  Expr
}

func (a *Assign) writeStmt(b *strings.Builder, indent int) {
	writeIndent(b, indent)
	writeChild(b, a.Target, 0)
	b.WriteString(" = ")
	writeChild(b, a.Value, 0)
	b.WriteString(";\n")
}

// ExprStmt is an expression evaluated for its side effect.
type ExprStmt struct{ Value Expr }

func (s *ExprStmt) writeStmt(b *strings.Builder, indent int) {
	writeIndent(b, indent)
	writeChild(b, s.Value, 0)
	b.WriteString(";\n")
}

// Return is return value.
type Return struct{ Value Expr }

func (r *Return) writeStmt(b *strings.Builder, indent int) {
	writeIndent(b, indent)
	b.WriteString("return")
	if r.Value != nil {
		b.WriteByte(' ')
		writeChild(b, r.Value, 0)
	}
	b.WriteString(";\n")
}

// If is a conditional statement.
type If struct {
	Cond Expr
	Then []Stmt
	Else []Stmt
}

func (s *If) writeStmt(b *strings.Builder, indent int) {
	writeIndent(b, indent)
	b.WriteString("if (")
	writeChild(b, s.Cond, 0)
	b.WriteString(") {\n")
	writeStmts(b, s.Then, indent+1)
	writeIndent(b, indent)
	if len(s.Else) == 0 {
		b.WriteString("}\n")
		return
	}
	b.WriteString("} else {\n")
	writeStmts(b, s.Else, indent+1)
	writeIndent(b, indent)
	b.WriteString("}\n")
}

// While is while (cond) { body }; a nil condition means while (true).
type While struct {
	Cond Expr
	Body []Stmt
}

func (s *While) writeStmt(b *strings.Builder, indent int) {
	writeIndent(b, indent)
	b.WriteString("while (")
	if s.Cond == nil {
		b.WriteString("true")
	} else {
		writeChild(b, s.Cond, 0)
	}
	b.WriteString(") {\n")
	writeStmts(b, s.Body, indent+1)
	writeIndent(b, indent)
	b.WriteString("}\n")
}

// DoWhile is do { body } while (cond); a nil condition renders as
// while (true).
type DoWhile struct {
	Cond Expr
	Body []Stmt
}

func (s *DoWhile) writeStmt(b *strings.Builder, indent int) {
	writeIndent(b, indent)
	b.WriteString("do {\n")
	writeStmts(b, s.Body, indent+1)
	writeIndent(b, indent)
	b.WriteString("} while (")
	if s.Cond == nil {
		b.WriteString("true")
	} else {
		writeChild(b, s.Cond, 0)
	}
	b.WriteString(");\n")
}

// Break and Continue.
type Break struct{}

func (*Break) writeStmt(b *strings.Builder, indent int) {
	writeIndent(b, indent)
	b.WriteString("break;\n")
}

type Continue struct {
	// Latch marks a jump to the loop's latch/update block that becomes a
	// source continue only when the loop is reconstructed as a for statement.
	// A fallback while keeps the explicit goto to the update block.
	Latch  bool
	Target int
}

func (*Continue) writeStmt(b *strings.Builder, indent int) {
	writeIndent(b, indent)
	b.WriteString("continue;\n")
}

// Throw is a throw statement.
type Throw struct{ Value Expr }

func (t *Throw) writeStmt(b *strings.Builder, indent int) {
	writeIndent(b, indent)
	b.WriteString("throw ")
	writeChild(b, t.Value, 0)
	b.WriteString(";\n")
}

// Catch is one catch clause of a Try statement. Type is the source-level
// exception type ("any" for a catch-all), Param is the bound variable.
type Catch struct {
	Type  string
	Param string
	Body  []Stmt
}

// Try is try/catch/finally exception handling. Handlers are kept in source
// order. Finally is emitted after all catch clauses and may be present without
// catches (for a try/finally with no catch).
type Try struct {
	Body    []Stmt
	Catches []Catch
	Finally []Stmt
}

func (t *Try) writeStmt(b *strings.Builder, indent int) {
	writeIndent(b, indent)
	b.WriteString("try {\n")
	writeStmts(b, t.Body, indent+1)
	if len(t.Catches) == 0 && len(t.Finally) == 0 {
		// A try statement always needs at least one catch or finally clause.
		writeIndent(b, indent)
		b.WriteString("} catch ($exception: any) {\n")
		writeIndent(b, indent+1)
		b.WriteString("throw $exception;\n")
		writeIndent(b, indent)
		b.WriteString("}\n")
		return
	}
	for _, c := range t.Catches {
		param := c.Param
		if param == "" {
			param = "$exception"
		}
		typ := c.Type
		if typ == "" {
			typ = "any"
		}
		writeIndent(b, indent)
		b.WriteString("} catch (")
		b.WriteString(param)
		b.WriteString(": ")
		b.WriteString(typ)
		b.WriteString(") {\n")
		writeStmts(b, c.Body, indent+1)
	}
	if len(t.Finally) > 0 {
		writeIndent(b, indent)
		b.WriteString("} finally {\n")
		writeStmts(b, t.Finally, indent+1)
	}
	writeIndent(b, indent)
	b.WriteString("}\n")
}

// Comment is a // comment line.
type Comment struct{ Text string }

func (c *Comment) writeStmt(b *strings.Builder, indent int) {
	writeIndent(b, indent)
	b.WriteString("// ")
	b.WriteString(c.Text)
	b.WriteByte('\n')
}

// Label marks a control-flow target that could not be expressed with
// structured statements. Note renders as a trailing comment and explains why
// the label exists (for example "unstructured entry").
type Label struct {
	Name string
	Note string
}

func (l *Label) writeStmt(b *strings.Builder, indent int) {
	writeIndent(b, indent)
	b.WriteString(l.Name)
	b.WriteByte(':')
	if l.Note != "" {
		b.WriteString(" // ")
		b.WriteString(l.Note)
	}
	b.WriteByte('\n')
}

// Goto is an explicit jump to a Label. The decompiler only emits it when the
// structured reconstruction is impossible, so the emitted source keeps the
// original control flow auditable instead of silently dropping a branch.
type Goto struct{ Name string }

func (g *Goto) writeStmt(b *strings.Builder, indent int) {
	writeIndent(b, indent)
	b.WriteString("goto ")
	b.WriteString(g.Name)
	b.WriteString(";\n")
}

// RawStmt is emitted verbatim (used for diagnostics and rare intrinsics).
type RawStmt struct{ Text string }

func (r *RawStmt) writeStmt(b *strings.Builder, indent int) {
	writeIndent(b, indent)
	b.WriteString(r.Text)
	if !strings.HasSuffix(r.Text, "\n") {
		b.WriteByte('\n')
	}
}

// StmtsToString renders a statement list.
func StmtsToString(stmts []Stmt) string {
	var b strings.Builder
	for _, s := range stmts {
		s.writeStmt(&b, 0)
	}
	return b.String()
}
