package decomp

import "strings"

// dropStandaloneExpr reports whether evaluating e as an unused statement has
// no observable effect. tempSafe already covers constants, variables and pure
// operators that cannot throw. The ordered-condition materialization also
// leaves standalone comparisons and boolean coercions over read-only property
// chains, such as `v.routeType === null;` or `!obj.enabled;`.
//
// The whitelist stays narrow: a bare property/index read is not dropped (it
// may be the only evaluation of an accessor), and calls, allocations, awaits,
// updates, delete, `in`, `instanceof`, raw text and arrows are rejected.
func dropStandaloneExpr(e Expr) bool {
	switch x := e.(type) {
	case *Bin:
		switch x.Op {
		case "in", "instanceof":
			// Both throw when the right operand has the wrong runtime kind.
			return false
		case "===", "!==", "==", "!=", "<", ">", "<=", ">=", "&&", "||", "??":
			if pureReadExpr(x.L) && pureReadExpr(x.R) {
				return true
			}
		}
	case *Un:
		switch strings.TrimSpace(x.Op) {
		case "!", "!!", "typeof":
			if pureReadExpr(x.X) {
				return true
			}
		}
	}
	return tempSafe(e)
}

// pureReadExpr reports whether e is a read-only expression tree built from
// literals, variables, static/computed property reads and non-mutating
// operators. It intentionally excludes calls, allocations, awaits, arrows,
// raw nodes, updates, delete, `in` and `instanceof`.
func pureReadExpr(e Expr) bool {
	switch x := e.(type) {
	case nil, *Const, *Var:
		return true
	case *Prop:
		return pureReadExpr(x.Obj)
	case *Index:
		return pureReadExpr(x.Obj) && pureReadExpr(x.Idx)
	case *Cast:
		return pureReadExpr(x.X)
	case *Un:
		switch strings.TrimSpace(x.Op) {
		case "delete", "await", "++", "--", "yield":
			return false
		}
		return pureReadExpr(x.X)
	case *Bin:
		switch x.Op {
		case "in", "instanceof":
			return false
		}
		return pureReadExpr(x.L) && pureReadExpr(x.R)
	case *Ternary:
		return pureReadExpr(x.Cond) && pureReadExpr(x.Then) && pureReadExpr(x.Else)
	}
	return false
}
