package decomp

import (
	"slices"
	"strings"
	"sync"

	"github.com/elnx/abdec/internal/abc"
)

// moduleDecorators records compiler-emitted decorator calls from func_main_0 so
// they can be rendered as source decorators on the class/fields/methods they
// describe. The module initializer wiring itself is then safe to suppress or
// strip as scaffolding.
type moduleDecoratorRecord struct {
	mu      sync.Mutex
	classes map[string]*moduleClassDecorators
}

type moduleClassDecorators struct {
	classDecors  []string
	fieldDecors  map[string][]string
	fieldOrder   []string
	methodDecors map[string][]string
}

var moduleDecoratorRegistry sync.Map // map[*abc.Class]*moduleDecoratorRecord

func moduleDecoratorCanonical(f *abc.File, c *abc.Class) *abc.Class {
	if c == nil {
		return nil
	}
	if f != nil && c.ID != 0 {
		if rec := f.ClassAt(c.ID); rec != nil {
			return rec
		}
	}
	return c
}

func moduleDecoratorRecordFor(key *abc.Class) *moduleDecoratorRecord {
	if key == nil {
		return nil
	}
	v, _ := moduleDecoratorRegistry.LoadOrStore(key, &moduleDecoratorRecord{classes: map[string]*moduleClassDecorators{}})
	return v.(*moduleDecoratorRecord)
}

func (r *moduleDecoratorRecord) classInfo(name string) *moduleClassDecorators {
	if r == nil || name == "" {
		return nil
	}
	r.mu.Lock()
	defer r.mu.Unlock()
	if r.classes[name] == nil {
		r.classes[name] = &moduleClassDecorators{
			fieldDecors:  map[string][]string{},
			methodDecors: map[string][]string{},
		}
	}
	return r.classes[name]
}

func appendUniqueString(list []string, value string) []string {
	if value == "" {
		return list
	}
	if slices.Contains(list, value) {
		return list
	}
	return append(list, value)
}

func (r *moduleDecoratorRecord) addClassDecorator(name, decor string) {
	info := r.classInfo(name)
	if info == nil {
		return
	}
	r.mu.Lock()
	info.classDecors = appendUniqueString(info.classDecors, decor)
	r.mu.Unlock()
}

func (r *moduleDecoratorRecord) addFieldDecorator(name, field, decor string) {
	info := r.classInfo(name)
	if info == nil || field == "" {
		return
	}
	r.mu.Lock()
	if _, seen := info.fieldDecors[field]; !seen {
		info.fieldOrder = append(info.fieldOrder, field)
	}
	info.fieldDecors[field] = appendUniqueString(info.fieldDecors[field], decor)
	r.mu.Unlock()
}

func (r *moduleDecoratorRecord) addMethodDecorator(name, method, decor string) {
	info := r.classInfo(name)
	if info == nil || method == "" {
		return
	}
	r.mu.Lock()
	info.methodDecors[method] = appendUniqueString(info.methodDecors[method], decor)
	r.mu.Unlock()
}

func (ctx *moduleMainContext) decoratorRecord() *moduleDecoratorRecord {
	if ctx == nil || ctx.f == nil || ctx.c == nil {
		return nil
	}
	return moduleDecoratorRecordFor(moduleDecoratorCanonical(ctx.f, ctx.c))
}

func (ctx *moduleMainContext) classRendered(name string) bool {
	return ctx.resolveRenderedClass(name) != ""
}

var moduleFieldDecorators = map[string]bool{
	"Trace": true, "Param": true, "Local": true, "Track": true,
	"Event": true, "Once": true, "Provider": true, "Consumer": true,
	"Computed": true,
}

func moduleFieldDecoratorKind(name string) (string, bool) {
	if !moduleFieldDecorators[name] {
		return "", false
	}
	return name, true
}

func stringConstText(e Expr) (string, bool) {
	c, ok := e.(*Const)
	if !ok || c == nil {
		return "", false
	}
	text := strings.TrimSpace(c.Text)
	if len(text) >= 2 && (text[0] == '"' || text[0] == '\'' || text[0] == '`') && text[len(text)-1] == text[0] {
		return text[1 : len(text)-1], true
	}
	return "", false
}

func parsePrototypeRef(e Expr) (string, bool) {
	prop, ok := e.(*Prop)
	if !ok || prop == nil || prop.Name != "prototype" {
		return "", false
	}
	obj, ok := prop.Obj.(*Var)
	if !ok || obj == nil || obj.Name == "" {
		return "", false
	}
	return obj.Name, true
}

func parseObjectCall(e Expr, object, method string) ([]Expr, bool) {
	call, ok := e.(*Call)
	if !ok || call == nil {
		return nil, false
	}
	callee, ok := call.Callee.(*Prop)
	if !ok || callee == nil || callee.Name != method {
		return nil, false
	}
	obj, ok := callee.Obj.(*Var)
	if !ok || obj == nil || obj.Name != object {
		return nil, false
	}
	return call.Args, true
}

func stmtVarAssign(s Stmt) (string, Expr, bool) {
	switch x := s.(type) {
	case *Let:
		if x == nil || x.Name == "" || x.Value == nil {
			return "", nil, false
		}
		return x.Name, x.Value, true
	case *Assign:
		if x == nil || x.Value == nil {
			return "", nil, false
		}
		t, ok := x.Target.(*Var)
		if !ok || t == nil || t.Name == "" {
			return "", nil, false
		}
		return t.Name, x.Value, true
	}
	return "", nil, false
}

// matchedFieldDecorator recognizes `Decorator(Class.prototype, "field")` for
// ArkUI/observed field decorators and records the corresponding source
// decorator.
func (ctx *moduleMainContext) matchedFieldDecorator(stmts []Stmt, i int) (int, bool) {
	if ctx == nil || i < 0 || i >= len(stmts) {
		return 0, false
	}
	es, ok := stmts[i].(*ExprStmt)
	if !ok || es == nil {
		return 0, false
	}
	call, ok := es.Value.(*Call)
	if !ok || call == nil || len(call.Args) != 2 {
		return 0, false
	}
	callee, ok := call.Callee.(*Var)
	if !ok || callee == nil {
		return 0, false
	}
	kind, ok := moduleFieldDecoratorKind(callee.Name)
	if !ok {
		return 0, false
	}
	cls, ok := parsePrototypeRef(call.Args[0])
	if !ok {
		return 0, false
	}
	cls = ctx.resolveRenderedClass(cls)
	if cls == "" {
		return 0, false
	}
	field, ok := stringConstText(call.Args[1])
	if !ok || !validClassFieldName(field) {
		return 0, false
	}
	rec := ctx.decoratorRecord()
	if rec == nil {
		return 0, false
	}
	rec.addFieldDecorator(cls, field, "@"+kind)
	return i + 1, true
}

func observedPureAliasExpr(e Expr, allowed ...string) bool {
	if e == nil {
		return false
	}
	switch x := e.(type) {
	case *Var:
		for _, name := range allowed {
			if name != "" && x.Name == name {
				return true
			}
		}
		return false
	case *Un:
		if x == nil || strings.TrimSpace(x.Op) != "!" {
			return false
		}
		return observedPureAliasExpr(x.X, allowed...)
	case *Ternary:
		if x == nil {
			return false
		}
		return observedPureAliasExpr(x.Cond, allowed...) &&
			observedPureAliasExpr(x.Then, allowed...) &&
			observedPureAliasExpr(x.Else, allowed...)
	case *Cast:
		if x == nil {
			return false
		}
		return observedPureAliasExpr(x.X, allowed...)
	}
	return false
}

func observedTempCondition(e Expr) (string, bool) {
	switch x := e.(type) {
	case *Var:
		if x != nil && x.Name != "" {
			return x.Name, true
		}
	case *Un:
		if x != nil && strings.TrimSpace(x.Op) == "!" {
			if v, ok := x.X.(*Var); ok && v != nil && v.Name != "" {
				return v.Name, true
			}
		}
	}
	return "", false
}

func observedAliasBranch(list []Stmt, allowed []string, alias *string) bool {
	for _, s := range list {
		switch x := s.(type) {
		case *Comment:
			continue
		case *Assign:
			if x == nil || x.Value == nil {
				return false
			}
			tv, ok := x.Target.(*Var)
			if !ok || tv == nil || tv.Name == "" || strings.HasPrefix(tv.Name, "$") {
				return false
			}
			if !observedPureAliasExpr(x.Value, allowed...) {
				return false
			}
			if *alias == "" {
				*alias = tv.Name
			} else if *alias != tv.Name {
				return false
			}
		default:
			return false
		}
	}
	return true
}

func observedResultVar(e Expr, alias, temp string) bool {
	v, ok := e.(*Var)
	if !ok || v == nil || v.Name == "" {
		return false
	}
	if v.Name == temp {
		return true
	}
	return alias != "" && v.Name == alias
}

// matchedObservedDecorator recognizes the compiler's class decorator wiring:
//
//	let $t = ObservedV2(Class);
//	v = $t ? $t : Class;   // or `let v = $t; if (!$t) { v = Class; }`
//	Class = v; exports.Class = v;
//
// The wrapper only decorates the class constructor; the class declaration
// carries the recorded @ObservedV2/@Observed decorator instead.
func (ctx *moduleMainContext) matchedObservedDecorator(stmts []Stmt, i int) (int, bool) {
	if ctx == nil || i < 0 || i >= len(stmts) {
		return 0, false
	}
	// Bare decorator application (`ObservedV2(Class);`) appears when the
	// decorated class is already exported under its own name.
	if es, ok := stmts[i].(*ExprStmt); ok && es != nil {
		call, ok := es.Value.(*Call)
		if !ok || call == nil || len(call.Args) != 1 {
			return 0, false
		}
		callee, ok := call.Callee.(*Var)
		if !ok || callee == nil {
			return 0, false
		}
		decorator := ""
		switch callee.Name {
		case "ObservedV2":
			decorator = "@ObservedV2"
		case "Observed":
			decorator = "@Observed"
		default:
			return 0, false
		}
		clsVar, ok := call.Args[0].(*Var)
		if !ok || clsVar == nil {
			return 0, false
		}
		cls := ctx.resolveRenderedClass(clsVar.Name)
		if cls == "" {
			return 0, false
		}
		rec := ctx.decoratorRecord()
		if rec == nil {
			return 0, false
		}
		rec.addClassDecorator(cls, decorator)
		return i + 1, true
	}
	l, ok := stmts[i].(*Let)
	if !ok || l == nil || l.Name == "" || l.Value == nil || !moduleTempName(l.Name) {
		return 0, false
	}
	call, ok := l.Value.(*Call)
	if !ok || call == nil || len(call.Args) != 1 {
		return 0, false
	}
	callee, ok := call.Callee.(*Var)
	if !ok || callee == nil {
		return 0, false
	}
	var decorator string
	switch callee.Name {
	case "ObservedV2":
		decorator = "@ObservedV2"
	case "Observed":
		decorator = "@Observed"
	default:
		return 0, false
	}
	clsVar, ok := call.Args[0].(*Var)
	if !ok || clsVar == nil || clsVar.Name == "" {
		return 0, false
	}
	cls := ctx.resolveRenderedClass(clsVar.Name)
	if cls == "" {
		return 0, false
	}
	temp := l.Name
	alias := ""
	assigned := false
	j := i + 1
loop:
	for j < len(stmts) {
		switch x := stmts[j].(type) {
		case *Let:
			if x == nil || x.Value == nil || x.Name == "" || x.Name == cls || strings.HasPrefix(x.Name, "$") {
				break loop
			}
			if !observedPureAliasExpr(x.Value, temp, cls) {
				break loop
			}
			if alias != "" && alias != x.Name {
				break loop
			}
			alias = x.Name
			j++
		case *Assign:
			if x == nil || x.Value == nil {
				break loop
			}
			if tv, ok := x.Target.(*Var); ok && tv != nil && tv.Name != "" {
				if tv.Name == cls || ctx.resolveRenderedClass(tv.Name) == cls {
					if observedResultVar(x.Value, alias, temp) {
						assigned = true
						j++
						continue
					}
					break loop
				}
				if !strings.HasPrefix(tv.Name, "$") && observedPureAliasExpr(x.Value, temp, cls) {
					if alias != "" && alias != tv.Name {
						break loop
					}
					alias = tv.Name
					j++
					continue
				}
			}
			if prop, ok := x.Target.(*Prop); ok && prop != nil && prop.Name != "" {
				if obj, ok := prop.Obj.(*Var); ok && obj != nil && obj.Name == "exports" &&
					(prop.Name == cls || prop.Name == "default" || ctx.resolveRenderedClass(prop.Name) == cls) {
					if observedResultVar(x.Value, alias, temp) {
						assigned = true
						j++
						continue
					}
				}
			}
			break loop
		case *If:
			if x == nil {
				break loop
			}
			condName, ok := observedTempCondition(x.Cond)
			if !ok || condName != temp {
				break loop
			}
			if !observedAliasBranch(x.Then, []string{temp, cls}, &alias) ||
				!observedAliasBranch(x.Else, []string{temp, cls}, &alias) {
				break loop
			}
			j++
		default:
			break loop
		}
	}
	if !assigned || j == i+1 {
		return 0, false
	}
	rec := ctx.decoratorRecord()
	if rec == nil {
		return 0, false
	}
	rec.addClassDecorator(cls, decorator)
	return j, true
}

func monitorAliasBranch(list []Stmt, allowed []string, alias *string) bool {
	for _, s := range list {
		switch x := s.(type) {
		case *Comment:
			continue
		case *Assign:
			if x == nil || x.Value == nil {
				return false
			}
			tv, ok := x.Target.(*Var)
			if !ok || tv == nil || tv.Name == "" || strings.HasPrefix(tv.Name, "$") {
				return false
			}
			if !observedPureAliasExpr(x.Value, allowed...) {
				return false
			}
			if *alias == "" {
				*alias = tv.Name
			} else if *alias != tv.Name {
				return false
			}
		default:
			return false
		}
	}
	return true
}

// matchedMonitorDecorator recognizes the compiler's @Monitor accessor wrapper:
//
//	let $m = Monitor("field");
//	let $d = Object.getOwnPropertyDescriptor(Class.prototype, "method");
//	let $r = $m(Class.prototype, "method", $d);
//	v = !$r ? $d : $r;
//	Object.defineProperty(Class.prototype, "method", v);
//
// and records @Monitor(...) on the method.
func (ctx *moduleMainContext) matchedMonitorDecorator(stmts []Stmt, i int) (int, bool) {
	if ctx == nil || i < 0 || i >= len(stmts) {
		return 0, false
	}
	l, ok := stmts[i].(*Let)
	if !ok || l == nil || l.Name == "" || l.Value == nil || !moduleTempName(l.Name) {
		return 0, false
	}
	call, ok := l.Value.(*Call)
	if !ok || call == nil || len(call.Args) < 1 {
		return 0, false
	}
	callee, ok := call.Callee.(*Var)
	if !ok || callee == nil || callee.Name != "Monitor" {
		return 0, false
	}
	var argTexts []string
	for _, a := range call.Args {
		if _, ok := stringConstText(a); !ok {
			return 0, false
		}
		argTexts = append(argTexts, exprString(a))
	}
	monitorName := l.Name
	j := i + 1
	cls, method, descriptor, protoAlias, result, alias := "", "", "", "", "", ""
	// Optional descriptor temporary.
	if j < len(stmts) {
		if target, value, ok := stmtVarAssign(stmts[j]); ok {
			if args, ok := parseObjectCall(value, "Object", "getOwnPropertyDescriptor"); ok && len(args) == 2 {
				if c, ok := parsePrototypeRef(args[0]); ok {
					c = ctx.resolveRenderedClass(c)
					if c != "" {
						if field, ok := stringConstText(args[1]); ok && ctx.classMethodDeclared(c, field) {
							cls, method, descriptor = c, field, target
							j++
						}
					}
				}
			}
		}
	}
	if cls == "" {
		return 0, false
	}
	// Optional Class.prototype alias.
	if j < len(stmts) {
		if target, value, ok := stmtVarAssign(stmts[j]); ok {
			if c, ok := parsePrototypeRef(value); ok && c == cls {
				protoAlias = target
				j++
			}
		}
	}
	// Result of applying Monitor to the descriptor.
	if j >= len(stmts) {
		return 0, false
	}
	target, value, ok := stmtVarAssign(stmts[j])
	if !ok {
		return 0, false
	}
	rCall, ok := value.(*Call)
	if !ok || rCall == nil || len(rCall.Args) < 2 || len(rCall.Args) > 3 {
		return 0, false
	}
	rCallee, ok := rCall.Callee.(*Var)
	if !ok || rCallee == nil || rCallee.Name != monitorName {
		return 0, false
	}
	if c, ok := parsePrototypeRef(rCall.Args[0]); !ok || c != cls {
		return 0, false
	}
	if field, ok := stringConstText(rCall.Args[1]); !ok || field != method {
		return 0, false
	}
	if len(rCall.Args) == 3 {
		if v, ok := rCall.Args[2].(*Var); !ok || v == nil || v.Name != descriptor {
			return 0, false
		}
	} else if descriptor != "" {
		return 0, false
	}
	result = target
	j++
	// Alias result or descriptor.
	if j < len(stmts) {
		if target2, value2, ok := stmtVarAssign(stmts[j]); ok {
			if !strings.HasPrefix(target2, "$") && observedPureAliasExpr(value2, result, descriptor) {
				alias = target2
				j++
			}
		}
	}
	// Optional conditional pick of result over original descriptor.
	if j < len(stmts) {
		if x, ok := stmts[j].(*If); ok && x != nil {
			if condName, ok := observedTempCondition(x.Cond); ok && condName == result {
				if monitorAliasBranch(x.Then, []string{result, descriptor}, &alias) &&
					monitorAliasBranch(x.Else, []string{result, descriptor}, &alias) {
					j++
				}
			}
		}
	}
	if j >= len(stmts) {
		return 0, false
	}
	es, ok := stmts[j].(*ExprStmt)
	if !ok || es == nil {
		return 0, false
	}
	args, ok := parseObjectCall(es.Value, "Object", "defineProperty")
	if !ok || len(args) != 3 {
		return 0, false
	}
	if c, ok := parsePrototypeRef(args[0]); ok {
		if c != cls {
			return 0, false
		}
	} else if v, ok := args[0].(*Var); !ok || v == nil || protoAlias == "" || v.Name != protoAlias {
		return 0, false
	}
	if field, ok := stringConstText(args[1]); !ok || field != method {
		return 0, false
	}
	v, ok := args[2].(*Var)
	if !ok || v == nil || v.Name == "" || (v.Name != alias && v.Name != result && v.Name != descriptor) {
		return 0, false
	}
	rec := ctx.decoratorRecord()
	if rec == nil {
		return 0, false
	}
	rec.addMethodDecorator(cls, method, "@Monitor("+strings.Join(argTexts, ", ")+")")
	return j + 1, true
}

func moduleClassDecoratorInfo(f *abc.File, c *abc.Class) *moduleClassDecorators {
	if c == nil {
		return nil
	}
	key := moduleDecoratorCanonical(f, c)
	if key == nil {
		return nil
	}
	v, ok := moduleDecoratorRegistry.Load(key)
	if !ok {
		return nil
	}
	rec := v.(*moduleDecoratorRecord)
	if rec == nil {
		return nil
	}
	rec.mu.Lock()
	info := rec.classes[c.Name]
	rec.mu.Unlock()
	return info
}

func writeModuleClassDecorators(b *strings.Builder, f *abc.File, c *abc.Class) {
	info := moduleClassDecoratorInfo(f, c)
	if info == nil {
		return
	}
	for _, decor := range info.classDecors {
		b.WriteString(decor)
		b.WriteByte('\n')
	}
}

func applyModuleFieldDecorators(f *abc.File, c *abc.Class, plan *classFieldPlan) {
	if plan == nil {
		return
	}
	info := moduleClassDecoratorInfo(f, c)
	if info == nil || len(info.fieldDecors) == 0 {
		return
	}
	var extras []*classField
	for _, name := range info.fieldOrder {
		decs := info.fieldDecors[name]
		if len(decs) == 0 {
			continue
		}
		fl := plan.byName[name]
		if fl == nil {
			fl = &classField{name: name, typ: "any"}
			plan.byName[name] = fl
			extras = append(extras, fl)
		}
		for _, decor := range decs {
			fl.decors = appendUniqueString(fl.decors, decor)
		}
	}
	if len(extras) > 0 {
		fields := make([]*classField, 0, len(extras)+len(plan.fields))
		fields = append(fields, extras...)
		fields = append(fields, plan.fields...)
		plan.fields = fields
	}
}

func moduleMethodDecorators(f *abc.File, c *abc.Class, method string) []string {
	info := moduleClassDecoratorInfo(f, c)
	if info == nil || method == "" {
		return nil
	}
	return info.methodDecors[method]
}
