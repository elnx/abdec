package decomp

import "strings"

// foldStringConcats removes redundant empty-string concatenation wrappers when
// doing so provably preserves left-associative string semantics.
//
// The only accepted forms are:
//
//	("" + x) + ""  ->  "" + x   when "" + x is provably a string
//	"" + ("" + x)  ->  "" + x
//	"" + "abc"     ->  "abc"
//
// The conversion of an unknown operand is never removed: `"" + n` stays `"" + n`
// and `n + ""` stays `n + ""`. A value is treated as a string only when it is
// a string literal, a concatenation with a string operand (whose result is a
// string primitive), a ternary whose arms are both strings, or a string cast.
// Removing an empty literal wrapper around such a value cannot change
// evaluation order, coercion count or exceptions: the empty literal has no
// effect and the remaining value is already a string primitive.
func foldStringConcats(stmts []Stmt) []Stmt {
	for _, s := range stmts {
		foldConcatStmt(s)
	}
	return stmts
}

func foldConcatStmt(s Stmt) {
	switch x := s.(type) {
	case *Let:
		x.Value, _ = foldConcatExpr(x.Value)
	case *Assign:
		x.Target, _ = foldConcatExpr(x.Target)
		x.Value, _ = foldConcatExpr(x.Value)
	case *ExprStmt:
		x.Value, _ = foldConcatExpr(x.Value)
	case *Return:
		x.Value, _ = foldConcatExpr(x.Value)
	case *Throw:
		x.Value, _ = foldConcatExpr(x.Value)
	case *If:
		x.Cond, _ = foldConcatExpr(x.Cond)
		foldStringConcats(x.Then)
		foldStringConcats(x.Else)
	case *While:
		x.Cond, _ = foldConcatExpr(x.Cond)
		foldStringConcats(x.Body)
	case *DoWhile:
		x.Cond, _ = foldConcatExpr(x.Cond)
		foldStringConcats(x.Body)
	case *For:
		foldStringConcats(x.Init)
		x.Cond, _ = foldConcatExpr(x.Cond)
		foldStringConcats(x.Post)
		foldStringConcats(x.Body)
	case *ForOf:
		x.Iterable, _ = foldConcatExpr(x.Iterable)
		foldStringConcats(x.Body)
	case *Switch:
		x.Discriminant, _ = foldConcatExpr(x.Discriminant)
		for i := range x.Cases {
			x.Cases[i].Value, _ = foldConcatExpr(x.Cases[i].Value)
			foldStringConcats(x.Cases[i].Body)
		}
	case *Try:
		foldStringConcats(x.Body)
		for i := range x.Catches {
			foldStringConcats(x.Catches[i].Body)
		}
		foldStringConcats(x.Finally)
	}
}

// foldConcatExpr rewrites nested concatenations and reports whether the
// resulting expression is provably a primitive string. The bool is exact for
// completed evaluation; an expression that throws still throws either way.
func foldConcatExpr(e Expr) (Expr, bool) {
	switch x := e.(type) {
	case nil:
		return nil, false
	case *Const:
		_, ok := unquoteConstString(x.Text)
		return x, ok
	case *Var, *Raw, *ProtocolExpr:
		return e, false
	case *Prop:
		x.Obj, _ = foldConcatExpr(x.Obj)
		return x, false
	case *Index:
		x.Obj, _ = foldConcatExpr(x.Obj)
		x.Idx, _ = foldConcatExpr(x.Idx)
		return x, false
	case *Call:
		x.Callee, _ = foldConcatExpr(x.Callee)
		for i := range x.Args {
			x.Args[i], _ = foldConcatExpr(x.Args[i])
		}
		return x, false
	case *New:
		x.Callee, _ = foldConcatExpr(x.Callee)
		for i := range x.Args {
			x.Args[i], _ = foldConcatExpr(x.Args[i])
		}
		return x, false
	case *Bin:
		left, leftStr := foldConcatExpr(x.L)
		right, rightStr := foldConcatExpr(x.R)
		x.L, x.R = left, right
		if strings.TrimSpace(x.Op) != "+" {
			return x, false
		}
		if isEmptyStringLiteral(right) && leftStr {
			return left, true
		}
		if isEmptyStringLiteral(left) && rightStr {
			return right, true
		}
		return x, leftStr || rightStr
	case *Un:
		x.X, _ = foldConcatExpr(x.X)
		return x, false
	case *Ternary:
		x.Cond, _ = foldConcatExpr(x.Cond)
		var thenStr, elseStr bool
		x.Then, thenStr = foldConcatExpr(x.Then)
		x.Else, elseStr = foldConcatExpr(x.Else)
		return x, thenStr && elseStr
	case *ObjectLit:
		for i := range x.Fields {
			x.Fields[i].Value, _ = foldConcatExpr(x.Fields[i].Value)
		}
		return x, false
	case *ArrayLit:
		for i := range x.Elems {
			x.Elems[i], _ = foldConcatExpr(x.Elems[i])
		}
		return x, false
	case *Await:
		x.X, _ = foldConcatExpr(x.X)
		return x, false
	case *Cast:
		x.X, _ = foldConcatExpr(x.X)
		return x, strings.TrimSpace(x.Type) == "string"
	case *Arrow:
		if x.Result != nil {
			x.Result, _ = foldConcatExpr(x.Result)
		} else {
			foldStringConcats(x.Body)
		}
		return x, false
	}
	return e, false
}

func isEmptyStringLiteral(e Expr) bool {
	c, ok := e.(*Const)
	if !ok {
		return false
	}
	s, ok := unquoteConstString(c.Text)
	return ok && s == ""
}
