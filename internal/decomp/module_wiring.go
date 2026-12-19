package decomp

import "strings"

// matchedNamespaceWiring recognizes the compiler's module-namespace export
// setup:
//
//	exports.Name = undefined;
//	if (Name) { v = Name; } else {
//	  let $t = {};
//	  exports.Name = $t;
//	  v = $t;
//	}
//	Name(v);
//
// and its shorter `let v = Name; if (!Name) { ... } Name(v);` form. Name is
// already rendered as a module declaration or export, so the wiring only
// duplicates the declaration and the trailing call that initializes namespace
// state on the compiled function/class object.
func (ctx *moduleMainContext) matchedNamespaceWiring(stmts []Stmt, i int) (int, []string, bool) {
	if ctx == nil || i < 0 || i >= len(stmts) {
		return 0, nil, false
	}
	declVar := ""
	if l, ok := stmts[i].(*Let); ok && l != nil && l.Decl && l.Value == nil &&
		l.Name != "" && moduleTempName(l.Name) {
		declVar = l.Name
		i++
	}
	var name, tempVar string
	sawIf := false
	for steps := 0; steps < 8 && i < len(stmts); steps++ {
		switch x := stmts[i].(type) {
		case *Assign:
			if n, ok := ctx.namespaceExportTarget(x.Target); ok {
				if !moduleIsUndefinedExpr(x.Value) && !isEmptyModuleObject(x.Value) {
					return 0, nil, false
				}
				if name != "" && name != n {
					return 0, nil, false
				}
				name = n
				i++
				continue
			}
			if v, ok := x.Target.(*Var); ok && v != nil && moduleIsUndefinedExpr(x.Value) &&
				ctx.namespaceDeclared(v.Name) {
				if name != "" && name != v.Name {
					return 0, nil, false
				}
				name = v.Name
				i++
				continue
			}
			if sawIf {
				return 0, nil, false
			}
			tv, ok := x.Target.(*Var)
			if !ok || tv == nil || !moduleTempName(tv.Name) {
				return 0, nil, false
			}
			if moduleIsUndefinedExpr(x.Value) {
				i++
				continue
			}
			nv, ok := x.Value.(*Var)
			if !ok || nv == nil || !ctx.namespaceDeclared(nv.Name) {
				return 0, nil, false
			}
			if name != "" && name != nv.Name || tempVar != "" && tempVar != tv.Name {
				return 0, nil, false
			}
			name, tempVar = nv.Name, tv.Name
			i++
		case *Let:
			if sawIf || x.Name == "" || !moduleTempName(x.Name) || x.Value == nil {
				return 0, nil, false
			}
			if moduleIsUndefinedExpr(x.Value) {
				i++
				continue
			}
			nv, ok := x.Value.(*Var)
			if !ok || nv == nil || !ctx.namespaceDeclared(nv.Name) {
				return 0, nil, false
			}
			if name != "" && name != nv.Name || tempVar != "" && tempVar != x.Name {
				return 0, nil, false
			}
			name, tempVar = nv.Name, x.Name
			i++
		case *If:
			if sawIf {
				return 0, nil, false
			}
			condName, ok := namespaceIfCondition(x.Cond)
			if !ok {
				return 0, nil, false
			}
			tempCond := tempVar != "" && condName == tempVar
			if !tempCond {
				if !ctx.namespaceDeclared(condName) {
					return 0, nil, false
				}
				if name != "" && name != condName {
					return 0, nil, false
				}
				name = condName
			} else if name == "" {
				return 0, nil, false
			}
			wantVar := tempVar
			if tempCond {
				wantVar = ""
			}
			v, ok := namespaceWiringBranches(x, name, wantVar)
			if !ok {
				return 0, nil, false
			}
			tempVar = v
			sawIf = true
			i++
		case *ExprStmt:
			call, ok := x.Value.(*Call)
			if !ok || call == nil {
				return 0, nil, false
			}
			callee, ok := call.Callee.(*Var)
			if !ok || callee == nil || len(call.Args) != 1 {
				return 0, nil, false
			}
			if callee.Name != name && !moduleNamespaceInitHelper(callee.Name) {
				return 0, nil, false
			}
			arg, ok := call.Args[0].(*Var)
			if !ok || arg == nil || arg.Name == "" {
				return 0, nil, false
			}
			if !sawIf || !ctx.namespaceDeclared(name) {
				return 0, nil, false
			}
			if tempVar != "" && arg.Name != tempVar {
				return 0, nil, false
			}
			if declVar != "" && declVar != arg.Name {
				return 0, nil, false
			}
			return i + 1, []string{arg.Name}, true
		default:
			return 0, nil, false
		}
	}
	return 0, nil, false
}

func (ctx *moduleMainContext) namespaceDeclared(name string) bool {
	if name == "" {
		return false
	}
	if ctx.decls[name] || ctx.enums[name] || ctx.byName[name] != nil {
		return true
	}
	if isModuleLexCellName(name) {
		return true
	}
	return moduleMainExportExists(ctx.f, ctx.c, name)
}

// moduleNamespaceInitHelper recognizes the compiler-generated namespace/enum
// initializer function called after the namespace object is created. Hash
// named helpers render as `$`, `$_N` or `$name`; compiler capture cells are
// variables, not initializer functions.
func moduleNamespaceInitHelper(name string) bool {
	if len(name) < 1 || name[0] != '$' {
		return false
	}
	if strings.HasPrefix(name, "$capture_") || strings.HasPrefix(name, "$moduleLex_") {
		return false
	}
	return name != "undefined"
}

func (ctx *moduleMainContext) namespaceExportTarget(target Expr) (string, bool) {
	prop, ok := target.(*Prop)
	if !ok || prop == nil || prop.Name == "" {
		return "", false
	}
	obj, ok := prop.Obj.(*Var)
	if !ok || obj == nil || obj.Name != "exports" {
		return "", false
	}
	if !ctx.namespaceDeclared(prop.Name) {
		return "", false
	}
	return prop.Name, true
}

func namespaceIfCondition(e Expr) (string, bool) {
	switch x := e.(type) {
	case *Var:
		return x.Name, x != nil && x.Name != ""
	case *Un:
		if x == nil || strings.TrimSpace(x.Op) != "!" {
			return "", false
		}
		v, ok := x.X.(*Var)
		if !ok || v == nil || v.Name == "" {
			return "", false
		}
		return v.Name, true
	}
	return "", false
}

func namespaceWiringBranches(x *If, name, wantVar string) (string, bool) {
	v := wantVar
	check := func(list []Stmt) bool {
		for _, s := range list {
			switch y := s.(type) {
			case *Let:
				if y == nil || y.Name == "" || !moduleTempName(y.Name) || !isEmptyModuleObject(y.Value) {
					return false
				}
			case *Assign:
				if y == nil || y.Value == nil {
					return false
				}
				if prop, ok := y.Target.(*Prop); ok {
					obj, ok := prop.Obj.(*Var)
					if !ok || obj == nil || obj.Name != "exports" || prop.Name != name {
						return false
					}
					if moduleIsUndefinedExpr(y.Value) || isEmptyModuleObject(y.Value) {
						continue
					}
					v2, ok := y.Value.(*Var)
					if !ok || v2 == nil || !moduleTempName(v2.Name) {
						return false
					}
					continue
				}
				tv, ok := y.Target.(*Var)
				if !ok || tv == nil {
					return false
				}
				if tv.Name == name {
					switch val := y.Value.(type) {
					case *Var:
						if val == nil || (val.Name != name && !moduleTempName(val.Name)) {
							return false
						}
					case *ObjectLit:
						if len(val.Fields) != 0 {
							return false
						}
					default:
						return false
					}
					continue
				}
				if !moduleTempName(tv.Name) {
					return false
				}
				switch val := y.Value.(type) {
				case *Var:
					if val == nil || (val.Name != name && !moduleTempName(val.Name)) {
						return false
					}
				case *ObjectLit:
					if len(val.Fields) != 0 {
						return false
					}
				default:
					return false
				}
				if v != "" && v != tv.Name {
					return false
				}
				v = tv.Name
			default:
				return false
			}
		}
		return true
	}
	if !check(x.Then) || !check(x.Else) || v == "" {
		return "", false
	}
	return v, true
}

func isEmptyModuleObject(e Expr) bool {
	lit, ok := e.(*ObjectLit)
	return ok && lit != nil && len(lit.Fields) == 0
}

// matchedPrototypeAlias recognizes:
//
//	let $t = Class.prototype;
//	$t.method = method;
//
// where every assignment binds one of the class's rendered methods. The alias
// block is compiler method registration already represented by the class
// declaration.
func (ctx *moduleMainContext) matchedPrototypeAlias(stmts []Stmt, i int) (int, bool) {
	if ctx == nil || i < 0 || i >= len(stmts) {
		return 0, false
	}
	l, ok := stmts[i].(*Let)
	if !ok || l == nil || !l.Decl || l.Name == "" || l.Value == nil || !moduleTempName(l.Name) {
		return 0, false
	}
	prop, ok := l.Value.(*Prop)
	if !ok || prop == nil || prop.Name != "prototype" {
		return 0, false
	}
	cls, ok := prop.Obj.(*Var)
	if !ok || cls == nil || cls.Name == "" || !ctx.decls[cls.Name] {
		return 0, false
	}
	j := i + 1
	n := 0
	for j < len(stmts) {
		a, ok := stmts[j].(*Assign)
		if !ok || a == nil || a.Value == nil {
			break
		}
		t, ok := a.Target.(*Prop)
		if !ok || t == nil || t.Name == "" {
			break
		}
		obj, ok := t.Obj.(*Var)
		if !ok || obj == nil || obj.Name != l.Name {
			break
		}
		val, ok := a.Value.(*Var)
		if !ok || val == nil || (val.Name != t.Name && val.Name != cls.Name) {
			break
		}
		if !ctx.classMethodDeclared(cls.Name, t.Name) {
			break
		}
		n++
		j++
	}
	if n == 0 {
		return 0, false
	}
	return j, true
}
