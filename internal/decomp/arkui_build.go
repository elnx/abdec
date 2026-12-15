package decomp

import (
	"strconv"
	"strings"

	"github.com/elnx/abdec/internal/abc"
)

// arkui_build.go reconstructs a source-like ArkUI build() method from the
// compiler-generated initialRender method and its builder lambdas.
//
// The ArkTS frontend lowers
//
//	Column() {
//	  Text("x").fontSize(20)
//	}.width("100%")
//
// into an initialRender method that calls observeComponentCreation2 with one
// lambda per component, and lambdas that issue imperative create/attribute
// calls:
//
//	Column.create();
//	Column.width("100%");
//	Text.create("x");
//	Text.fontSize(20);
//	Text.pop();
//	Column.pop();
//
// The reconstruction is all-or-nothing: every statement in initialRender and
// every builder lambda must match the recognized shape. Unsupported control
// flow or unknown statements leave the original output untouched so a partial
// build() is never emitted.

type arkuiBuildAttr struct {
	Name string
	Args []Expr
}

type arkuiBuildNode struct {
	Name     string
	Args     []Expr
	Attrs    []arkuiBuildAttr
	Children []*arkuiBuildNode
}

type arkuiBuildResult struct {
	Roots          []*arkuiBuildNode
	InitialRender  *abc.Method
	BuilderLambdas map[*abc.Method]bool
}

type arkuiPagePlan struct {
	build        *arkuiBuildResult
	skip         map[*abc.Method]bool
	ctorFilter   map[*abc.Method]bool
	suppressMain bool
}

// renderedStmtsFor applies the same source-level receiver/argument rewrite that
// renderMethodBody uses, without argument binding or local declarations. It is
// used to parse method bodies consistently with their rendered form.
func renderedStmtsFor(f *abc.File, m *abc.Method, cache *methodCache) ([]Stmt, bodyRewrite, bool) {
	if m == nil || cache == nil {
		return nil, bodyRewrite{}, false
	}
	e := cache.get(f, m)
	if e == nil || e.err != nil || e.res == nil {
		return nil, bodyRewrite{}, false
	}
	w := planBodyRewrite(m, e.res)
	base := e.res.Stmts
	if len(w.aliases) > 0 {
		base = dropReceiverAliasStmts(base, w.aliases)
	}
	return renameStmts(base, w.renames), w, true
}

func methodNameIndex(names methodNames) map[string]*abc.Method {
	idx := make(map[string]*abc.Method, len(names.byPtr))
	for m, n := range names.byPtr {
		idx[n] = m
	}
	return idx
}

func receiverArgTokens(w bodyRewrite, raw []Stmt) map[string]bool {
	out := map[string]bool{}
	for k, v := range w.renames {
		if v == "this" && isArgVarName(k) {
			out[k] = true
		}
	}
	for alias := range w.aliases {
		if tok := captureArgToken(alias); tok != "" {
			out[tok] = true
		}
	}
	if len(out) == 0 {
		// Fall back to the receiver spelling visible in the unrerewritten body.
		for _, s := range raw {
			es, ok := s.(*ExprStmt)
			if !ok {
				continue
			}
			call, ok := es.Value.(*Call)
			if !ok {
				continue
			}
			prop, ok := call.Callee.(*Prop)
			if !ok {
				continue
			}
			if v, ok := prop.Obj.(*Var); ok {
				if isArgVarName(v.Name) {
					out[v.Name] = true
				} else if tok := captureArgToken(v.Name); tok != "" {
					out[tok] = true
				}
			}
			break
		}
	}
	return out
}

func isArgVarName(s string) bool {
	if len(s) < 2 || s[0] != 'a' {
		return false
	}
	for i := 1; i < len(s); i++ {
		if s[i] < '0' || s[i] > '9' {
			return false
		}
	}
	return true
}

func captureArgToken(name string) string {
	const prefix = "$capture_"
	if !strings.HasPrefix(name, prefix) {
		return ""
	}
	rest := name[len(prefix):]
	if k := strings.IndexByte(rest, '_'); k >= 0 {
		rest = rest[:k]
	}
	if isArgVarName(rest) {
		return rest
	}
	return ""
}

// captureReceiverRenames maps lexical capture cells that hold the enclosing
// method's receiver argument back to this. The ArkTS compiler names those
// cells $capture_a2 (sometimes with a lexical suffix) in nested lambdas.
func captureReceiverRenames(stmts []Stmt, recv map[string]bool) map[string]string {
	if len(recv) == 0 {
		return nil
	}
	renames := map[string]string{}
	for name := range referencedNames(stmts) {
		if name == "$capture_this" {
			renames[name] = "this"
			continue
		}
		const prefix = "$capture_"
		if !strings.HasPrefix(name, prefix) {
			continue
		}
		rest := name[len(prefix):]
		for tok := range recv {
			if rest == tok || strings.HasPrefix(rest, tok+"_") {
				renames[name] = "this"
				break
			}
		}
	}
	if len(renames) == 0 {
		return nil
	}
	return renames
}

func reconstructArkUIBuild(f *abc.File, c *abc.Class, names methodNames, cache *methodCache) *arkuiBuildResult {
	if f == nil || c == nil || cache == nil {
		return nil
	}
	byName := methodNameIndex(names)
	initial := byName["initialRender"]
	if initial == nil {
		return nil
	}
	if byName["build"] != nil && byName["build"] != initial {
		return nil
	}
	e := cache.get(f, initial)
	if e == nil || e.err != nil || e.res == nil {
		return nil
	}
	raw := e.res.Stmts
	stmts, w, ok := renderedStmtsFor(f, initial, cache)
	if !ok {
		return nil
	}
	recv := receiverArgTokens(w, raw)
	res := &arkuiBuildResult{
		InitialRender:  initial,
		BuilderLambdas: map[*abc.Method]bool{},
	}
	var stack []*arkuiBuildNode
	for _, st := range stmts {
		switch s := st.(type) {
		case *Comment:
			continue
		case *Return:
			if s.Value != nil {
				return nil
			}
			continue
		case *ExprStmt:
			call, ok := s.Value.(*Call)
			if !ok {
				return nil
			}
			prop, ok := call.Callee.(*Prop)
			if !ok {
				return nil
			}
			if prop.Name == "observeComponentCreation2" {
				if len(call.Args) != 2 {
					return nil
				}
				lamVar, ok := call.Args[0].(*Var)
				if !ok {
					return nil
				}
				compVar, ok := call.Args[1].(*Var)
				if !ok || !arkuiComponentNameOK(compVar.Name) {
					return nil
				}
				lm := byName[lamVar.Name]
				if lm == nil || lm == initial {
					return nil
				}
				node, ok := parseArkUIBuilderLambda(f, lm, compVar.Name, recv, cache)
				if !ok {
					return nil
				}
				if len(stack) > 0 {
					parent := stack[len(stack)-1]
					parent.Children = append(parent.Children, node)
				} else {
					res.Roots = append(res.Roots, node)
				}
				res.BuilderLambdas[lm] = true
				stack = append(stack, node)
				continue
			}
			if prop.Name == "pop" && len(call.Args) == 0 {
				compVar, ok := prop.Obj.(*Var)
				if !ok {
					return nil
				}
				idx := -1
				for i := len(stack) - 1; i >= 0; i-- {
					if stack[i].Name == compVar.Name {
						idx = i
						break
					}
				}
				if idx < 0 {
					return nil
				}
				// Some leaf components (for example TextArea) do not emit an
				// explicit pop. Closing them here is safe: their children, if
				// any, were already attached when created.
				stack = stack[:idx]
				continue
			}
			return nil
		default:
			return nil
		}
	}
	if len(stack) != 0 || len(res.Roots) == 0 {
		return nil
	}
	return res
}

func arkuiComponentNameOK(name string) bool {
	if name == "" || !validIdent(name) {
		return false
	}
	switch name {
	case "If", "ForEach", "LazyForEach", "Repeat", "ContentSlot":
		return false
	}
	r := rune(name[0])
	if r < 'A' || r > 'Z' {
		return false
	}
	return true
}

type builderLambdaState struct {
	comp        string
	createArgs  []Expr
	hasCreate   bool
	attrs       []arkuiBuildAttr
	temps       map[string]Expr
	createTemps map[string]string
	localNames  map[string]bool
	declaredNil map[string]bool
	declaredUse map[string]int
	bad         bool
}

func parseArkUIBuilderLambda(f *abc.File, lm *abc.Method, comp string, recv map[string]bool, cache *methodCache) (*arkuiBuildNode, bool) {
	stmts, _, ok := renderedStmtsFor(f, lm, cache)
	if !ok {
		return nil, false
	}
	if renames := captureReceiverRenames(stmts, recv); len(renames) > 0 {
		stmts = renameStmts(stmts, renames)
	}
	st := &builderLambdaState{
		comp:        comp,
		temps:       map[string]Expr{},
		createTemps: map[string]string{},
		localNames:  map[string]bool{},
		declaredNil: map[string]bool{},
		declaredUse: map[string]int{},
	}
	for _, raw := range stmts {
		switch s := raw.(type) {
		case *Comment:
			continue
		case *Return:
			if s.Value != nil {
				return nil, false
			}
			continue
		case *Let:
			if s.Decl && s.Value == nil && strings.HasPrefix(s.Name, "$capture_") {
				continue
			}
			st.localNames[s.Name] = true
			if s.Value == nil {
				st.declaredNil[s.Name] = true
				continue
			}
			val := st.inlineExpr(s.Value)
			if st.bad {
				return nil, false
			}
			if prop, ok := val.(*Prop); ok {
				if recv, ok := prop.Obj.(*Var); ok && recv.Name == comp && (prop.Name == "create" || prop.Name == "createWithLabel") {
					st.createTemps[s.Name] = comp
					continue
				}
			}
			if _, exists := st.temps[s.Name]; exists {
				return nil, false
			}
			st.temps[s.Name] = val
		case *Assign:
			if !st.assignStmt(s) {
				return nil, false
			}
		case *If:
			if !st.ifStmt(s) {
				return nil, false
			}
		case *ExprStmt:
			if !st.exprStmt(s.Value) {
				return nil, false
			}
		default:
			return nil, false
		}
	}
	if st.bad || !st.hasCreate {
		return nil, false
	}
	for name, value := range st.temps {
		if st.declaredUse[name] > 1 && exprHasSideEffect(value) {
			return nil, false
		}
	}
	for name := range st.declaredNil {
		if st.declaredUse[name] > 0 {
			return nil, false
		}
	}
	node := &arkuiBuildNode{Name: comp, Args: st.createArgs, Attrs: st.attrs}
	for _, e := range node.Args {
		if exprHasLocalVar(e, st.localNames) {
			return nil, false
		}
	}
	for _, a := range node.Attrs {
		for _, e := range a.Args {
			if exprHasLocalVar(e, st.localNames) {
				return nil, false
			}
		}
	}
	return node, true
}

// ifStmt folds the compiler's if/else lowering of a ternary expression back
// into a temporary expression. Both branches must assign the same local; a
// single-branch assignment is folded as cond ? value : old when the local was
// already initialized.
func (st *builderLambdaState) ifStmt(s *If) bool {
	thenAssign, ok := singleBranchAssign(s.Then)
	if !ok {
		return false
	}
	target, ok := thenAssign.Target.(*Var)
	if !ok {
		return false
	}
	var elseAssign *Assign
	if len(s.Else) > 0 {
		elseAssign, ok = singleBranchAssign(s.Else)
		if !ok {
			return false
		}
		elseTarget, ok := elseAssign.Target.(*Var)
		if !ok || elseTarget.Name != target.Name {
			return false
		}
	}
	old, hadOld := st.temps[target.Name]
	if elseAssign == nil && !hadOld {
		return false
	}
	cond := st.inlineExpr(s.Cond)
	thenVal := st.inlineExpr(thenAssign.Value)
	elseVal := Expr(undefinedExpr())
	if elseAssign != nil {
		elseVal = st.inlineExpr(elseAssign.Value)
	} else {
		elseVal = old
	}
	if st.bad {
		return false
	}
	self := map[string]bool{target.Name: true}
	if exprHasLocalVar(cond, self) || exprHasLocalVar(thenVal, self) || exprHasLocalVar(elseVal, self) {
		return false
	}
	st.localNames[target.Name] = true
	delete(st.declaredNil, target.Name)
	st.temps[target.Name] = &Ternary{Cond: cond, Then: thenVal, Else: elseVal}
	return true
}

func singleBranchAssign(stmts []Stmt) (*Assign, bool) {
	var out *Assign
	for _, s := range stmts {
		switch x := s.(type) {
		case *Comment:
			continue
		case *Assign:
			if out != nil {
				return nil, false
			}
			out = x
		default:
			return nil, false
		}
	}
	return out, out != nil
}

func (st *builderLambdaState) assignStmt(s *Assign) bool {
	switch t := s.Target.(type) {
	case *Var:
		st.localNames[t.Name] = true
		if !st.declaredNil[t.Name] {
			return false
		}
		val := st.inlineExpr(s.Value)
		if st.bad {
			return false
		}
		st.temps[t.Name] = val
		delete(st.declaredNil, t.Name)
		return true
	case *Prop:
		obj, ok := t.Obj.(*Var)
		if !ok {
			return false
		}
		cur, ok := st.temps[obj.Name]
		if !ok {
			return false
		}
		val := st.inlineExpr(s.Value)
		if st.bad {
			return false
		}
		next, ok := setObjectLitField(cur, t.Name, val)
		if !ok {
			return false
		}
		st.temps[obj.Name] = next
		return true
	}
	return false
}

func setObjectLitField(e Expr, key string, value Expr) (Expr, bool) {
	obj, ok := e.(*ObjectLit)
	if !ok {
		return nil, false
	}
	fields := make([]ObjectField, len(obj.Fields))
	copy(fields, obj.Fields)
	for i := range fields {
		if fields[i].Key == key {
			fields[i].Value = value
			return &ObjectLit{Fields: fields}, true
		}
	}
	fields = append(fields, ObjectField{Key: key, Value: value})
	return &ObjectLit{Fields: fields}, true
}

func (st *builderLambdaState) exprStmt(e Expr) bool {
	call, ok := e.(*Call)
	if !ok {
		return false
	}
	prop, ok := call.Callee.(*Prop)
	if !ok {
		return false
	}
	if recv, ok := prop.Obj.(*Var); ok {
		if recv.Name == st.comp && (prop.Name == "create" || prop.Name == "createWithLabel") {
			if st.hasCreate {
				return false
			}
			args := make([]Expr, len(call.Args))
			for i, a := range call.Args {
				args[i] = st.inlineExpr(a)
			}
			if st.bad {
				return false
			}
			st.createArgs = args
			st.hasCreate = true
			return true
		}
		if recv.Name == st.comp && st.hasCreate && prop.Name != "pop" {
			args := make([]Expr, len(call.Args))
			for i, a := range call.Args {
				args[i] = st.inlineExpr(a)
			}
			if st.bad {
				return false
			}
			st.attrs = append(st.attrs, arkuiBuildAttr{Name: prop.Name, Args: args})
			return true
		}
	}
	if prop.Name == "call" {
		// The compiler emits `let t = Comp.create; t.call(Comp, ...)`; temp
		// inlining can collapse that to `Comp.create.call(Comp, ...)`, so
		// accept both shapes.
		direct := false
		switch obj := prop.Obj.(type) {
		case *Var:
			direct = st.createTemps[obj.Name] == st.comp
		case *Prop:
			if recv, ok := obj.Obj.(*Var); ok && recv.Name == st.comp && (obj.Name == "create" || obj.Name == "createWithLabel") {
				direct = true
			}
		}
		if !direct || len(call.Args) == 0 {
			return false
		}
		first, ok := call.Args[0].(*Var)
		if !ok || first.Name != st.comp {
			return false
		}
		if st.hasCreate {
			return false
		}
		args := make([]Expr, len(call.Args)-1)
		for i, a := range call.Args[1:] {
			args[i] = st.inlineExpr(a)
		}
		if st.bad {
			return false
		}
		st.createArgs = args
		st.hasCreate = true
		return true
	}
	return false
}

func (st *builderLambdaState) inlineExpr(e Expr) Expr {
	return inlineTempsExpr(e, st)
}

func inlineTempsExpr(e Expr, st *builderLambdaState) Expr {
	switch x := e.(type) {
	case nil:
		return nil
	case *Var:
		if value, ok := st.temps[x.Name]; ok {
			st.declaredUse[x.Name]++
			return value
		}
		if st.declaredNil[x.Name] {
			st.bad = true
		}
		return x
	case *Const, *Raw:
		return x
	case *Prop:
		obj := inlineTempsExpr(x.Obj, st)
		if obj == x.Obj {
			return x
		}
		return &Prop{Obj: obj, Name: x.Name}
	case *Index:
		obj := inlineTempsExpr(x.Obj, st)
		idx := inlineTempsExpr(x.Idx, st)
		if obj == x.Obj && idx == x.Idx {
			return x
		}
		return &Index{Obj: obj, Idx: idx}
	case *Call:
		callee := inlineTempsExpr(x.Callee, st)
		args := make([]Expr, len(x.Args))
		changed := callee != x.Callee
		for i, a := range x.Args {
			args[i] = inlineTempsExpr(a, st)
			if args[i] != a {
				changed = true
			}
		}
		if !changed {
			return x
		}
		return &Call{Callee: callee, Args: args}
	case *New:
		callee := inlineTempsExpr(x.Callee, st)
		args := make([]Expr, len(x.Args))
		changed := callee != x.Callee
		for i, a := range x.Args {
			args[i] = inlineTempsExpr(a, st)
			if args[i] != a {
				changed = true
			}
		}
		if !changed {
			return x
		}
		return &New{Callee: callee, Args: args}
	case *Bin:
		l := inlineTempsExpr(x.L, st)
		r := inlineTempsExpr(x.R, st)
		if l == x.L && r == x.R {
			return x
		}
		return &Bin{Op: x.Op, L: l, R: r}
	case *Un:
		v := inlineTempsExpr(x.X, st)
		if v == x.X {
			return x
		}
		return &Un{Op: x.Op, X: v}
	case *Ternary:
		c := inlineTempsExpr(x.Cond, st)
		t := inlineTempsExpr(x.Then, st)
		f := inlineTempsExpr(x.Else, st)
		if c == x.Cond && t == x.Then && f == x.Else {
			return x
		}
		return &Ternary{Cond: c, Then: t, Else: f}
	case *ObjectLit:
		fields := make([]ObjectField, len(x.Fields))
		changed := false
		for i, f := range x.Fields {
			fields[i] = ObjectField{Key: f.Key, Value: inlineTempsExpr(f.Value, st)}
			if fields[i].Value != f.Value {
				changed = true
			}
		}
		if !changed {
			return x
		}
		return &ObjectLit{Fields: fields}
	case *ArrayLit:
		elems := make([]Expr, len(x.Elems))
		changed := false
		for i, e := range x.Elems {
			elems[i] = inlineTempsExpr(e, st)
			if elems[i] != e {
				changed = true
			}
		}
		if !changed {
			return x
		}
		return &ArrayLit{Elems: elems, Spread: x.Spread}
	case *Await:
		v := inlineTempsExpr(x.X, st)
		if v == x.X {
			return x
		}
		return &Await{X: v}
	case *Cast:
		v := inlineTempsExpr(x.X, st)
		if v == x.X {
			return x
		}
		return &Cast{X: v, Type: x.Type}
	case *ProtocolExpr:
		target := inlineTempsExpr(x.Target, st)
		if target == x.Target {
			return x
		}
		return &ProtocolExpr{Kind: x.Kind, Target: target, Variant: x.Variant}
	}
	return e
}

func exprHasSideEffect(e Expr) bool {
	switch x := e.(type) {
	case nil, *Const, *Var:
		return false
	case *Prop:
		return exprHasSideEffect(x.Obj)
	case *Index:
		return exprHasSideEffect(x.Obj) || exprHasSideEffect(x.Idx)
	case *Un:
		return exprHasSideEffect(x.X)
	case *Bin:
		return exprHasSideEffect(x.L) || exprHasSideEffect(x.R)
	case *Ternary:
		return exprHasSideEffect(x.Cond) || exprHasSideEffect(x.Then) || exprHasSideEffect(x.Else)
	case *ObjectLit:
		for _, f := range x.Fields {
			if exprHasSideEffect(f.Value) {
				return true
			}
		}
		return false
	case *ArrayLit:
		for _, e := range x.Elems {
			if exprHasSideEffect(e) {
				return true
			}
		}
		return false
	case *Cast:
		return exprHasSideEffect(x.X)
	case *Call, *New, *Await, *ProtocolExpr, *Raw:
		return true
	}
	return true
}

func exprHasLocalVar(e Expr, names map[string]bool) bool {
	found := false
	var walk func(Expr)
	walk = func(e Expr) {
		if found || e == nil {
			return
		}
		switch x := e.(type) {
		case *Var:
			if names[x.Name] {
				found = true
			}
		case *Prop:
			walk(x.Obj)
		case *Index:
			walk(x.Obj)
			walk(x.Idx)
		case *Call:
			walk(x.Callee)
			for _, a := range x.Args {
				walk(a)
			}
		case *New:
			walk(x.Callee)
			for _, a := range x.Args {
				walk(a)
			}
		case *Bin:
			walk(x.L)
			walk(x.R)
		case *Un:
			walk(x.X)
		case *Ternary:
			walk(x.Cond)
			walk(x.Then)
			walk(x.Else)
		case *ObjectLit:
			for _, f := range x.Fields {
				walk(f.Value)
			}
		case *ArrayLit:
			for _, e := range x.Elems {
				walk(e)
			}
		case *Await:
			walk(x.X)
		case *Cast:
			walk(x.X)
		case *ProtocolExpr:
			walk(x.Target)
		}
	}
	walk(e)
	return found
}

func writeArkUIBuildMethod(b *strings.Builder, roots []*arkuiBuildNode) {
	b.WriteString("  build() {\n")
	for _, n := range roots {
		writeArkUIComponentNode(b, n, 2)
		b.WriteByte('\n')
	}
	b.WriteString("  }\n\n")
}

func writeArkUIComponentNode(b *strings.Builder, n *arkuiBuildNode, indent int) {
	writeIndent(b, indent)
	b.WriteString(n.Name)
	b.WriteByte('(')
	writeArgs(b, n.Args)
	b.WriteByte(')')
	if len(n.Children) > 0 {
		b.WriteString(" {\n")
		for _, ch := range n.Children {
			writeArkUIComponentNode(b, ch, indent+1)
			b.WriteByte('\n')
		}
		writeIndent(b, indent)
		b.WriteByte('}')
	}
	for _, a := range n.Attrs {
		b.WriteByte('.')
		b.WriteString(a.Name)
		b.WriteByte('(')
		writeArgs(b, a.Args)
		b.WriteByte(')')
	}
}

func buildArkUIPagePlan(f *abc.File, c *abc.Class, info arkuiClassInfo, names methodNames, cache *methodCache) *arkuiPagePlan {
	if !info.Struct {
		return nil
	}
	build := reconstructArkUIBuild(f, c, names, cache)
	if build == nil {
		return nil
	}
	plan := &arkuiPagePlan{
		build:        build,
		skip:         map[*abc.Method]bool{build.InitialRender: true},
		ctorFilter:   map[*abc.Method]bool{},
		suppressMain: arkuiSuppressModuleMain(f, c, cache),
	}
	for lm := range build.BuilderLambdas {
		plan.skip[lm] = true
	}
	for _, m := range c.Methods {
		if m == nil || plan.skip[m] {
			continue
		}
		mn, ok := names.byPtr[m]
		if !ok {
			continue
		}
		switch {
		case mn == "rerender":
			if arkuiIsCompilerRerender(f, m, cache) {
				plan.skip[m] = true
			}
		case mn == arkuiEntryMarkerMethod:
			if arkuiIsCompilerGetEntryName(f, m, cache) {
				plan.skip[m] = true
			}
		case mn == arkuiV2ResetMethod:
			plan.skip[m] = true
		case m.IsConstructor() || mn == "constructor":
			if arkuiIsCompilerConstructor(f, m, cache) {
				if arkuiFilteredConstructorEmpty(f, m, cache) {
					plan.skip[m] = true
				} else {
					plan.ctorFilter[m] = true
				}
			}
		}
	}
	// Route/registration lambdas are compiler-only when nothing that remains
	// references them. The empty finalizeConstruction stub and the lambda that
	// constructs the page instance for registerNamedRoute match this shape.
	candidates := map[*abc.Method]bool{}
	for _, m := range c.Methods {
		if m == nil || plan.skip[m] {
			continue
		}
		mn, ok := names.byPtr[m]
		if !ok || !strings.HasPrefix(mn, "$lambda") {
			continue
		}
		if arkuiIsEmptyLambda(f, m, cache) || arkuiIsRouteCtorLambda(f, m, cache) {
			candidates[m] = true
		}
	}
	if len(candidates) > 0 {
		refs := map[string]bool{}
		for _, m := range c.Methods {
			if m == nil || plan.skip[m] || candidates[m] {
				continue
			}
			mn, ok := names.byPtr[m]
			if !ok {
				continue
			}
			if plan.suppressMain && mn == "$moduleMain" {
				continue
			}
			if m.Name == "func_main_0" && plan.suppressMain {
				continue
			}
			stmts, _, ok := renderedStmtsFor(f, m, cache)
			if !ok {
				continue
			}
			for n := range referencedNames(stmts) {
				refs[n] = true
			}
		}
		for m := range candidates {
			if !refs[names.byPtr[m]] {
				plan.skip[m] = true
			}
		}
	}
	return plan
}

func substantiveStmts(stmts []Stmt) []Stmt {
	out := make([]Stmt, 0, len(stmts))
	for _, s := range stmts {
		switch x := s.(type) {
		case *Comment:
			continue
		case *Return:
			if x.Value == nil {
				continue
			}
		}
		out = append(out, s)
	}
	return out
}

func arkuiIsCompilerRerender(f *abc.File, m *abc.Method, cache *methodCache) bool {
	stmts, _, ok := renderedStmtsFor(f, m, cache)
	if !ok {
		return false
	}
	sub := substantiveStmts(stmts)
	if len(sub) != 1 {
		return false
	}
	es, ok := sub[0].(*ExprStmt)
	if !ok {
		return false
	}
	call, ok := es.Value.(*Call)
	if !ok {
		return false
	}
	prop, ok := call.Callee.(*Prop)
	if !ok || prop.Name != "updateDirtyElements" || len(call.Args) != 0 {
		return false
	}
	recv, ok := prop.Obj.(*Var)
	if !ok {
		return false
	}
	return recv.Name == "this" || isArgVarName(recv.Name) || strings.HasPrefix(recv.Name, "$capture_")
}

func arkuiIsCompilerGetEntryName(f *abc.File, m *abc.Method, cache *methodCache) bool {
	stmts, _, ok := renderedStmtsFor(f, m, cache)
	if !ok {
		return false
	}
	sub := substantiveStmts(stmts)
	if len(sub) != 1 {
		return false
	}
	ret, ok := sub[0].(*Return)
	if !ok {
		return false
	}
	c, ok := ret.Value.(*Const)
	if !ok {
		return false
	}
	if _, err := strconv.Unquote(c.Text); err != nil {
		return false
	}
	return true
}

func arkuiIsEmptyLambda(f *abc.File, m *abc.Method, cache *methodCache) bool {
	stmts, _, ok := renderedStmtsFor(f, m, cache)
	if !ok {
		return false
	}
	sub := substantiveStmts(stmts)
	if len(sub) != 0 {
		return false
	}
	// Reject an empty method whose AST failed to decompile or has no return;
	// compiler stubs consist of a bare return.
	e := cache.get(f, m)
	if e == nil || e.res == nil || len(e.res.Stmts) == 0 {
		return false
	}
	return true
}

func arkuiIsRouteCtorLambda(f *abc.File, m *abc.Method, cache *methodCache) bool {
	e := cache.get(f, m)
	if e == nil || e.err != nil || e.res == nil {
		return false
	}
	stmts, _, ok := renderedStmtsFor(f, m, cache)
	if !ok {
		return false
	}
	sub := substantiveStmts(stmts)
	if len(sub) != 1 {
		return false
	}
	ret, ok := sub[0].(*Return)
	if !ok {
		return false
	}
	nw, ok := ret.Value.(*New)
	if !ok || len(nw.Args) != 2 {
		return false
	}
	callee, ok := nw.Callee.(*Var)
	if !ok || callee.Name == "" {
		return false
	}
	if _, ok := nw.Args[0].(*Const); !ok {
		return false
	}
	obj, ok := nw.Args[1].(*ObjectLit)
	if !ok || len(obj.Fields) != 0 {
		return false
	}
	return true
}

func arkuiIsSuperCall(e Expr) bool {
	call, ok := e.(*Call)
	if !ok {
		return false
	}
	switch c := call.Callee.(type) {
	case *Var:
		return c.Name == "super"
	case *Raw:
		return strings.HasPrefix(strings.TrimSpace(c.Text), "super(")
	}
	return false
}

func arkuiIsThisCall(e Expr, name string) bool {
	call, ok := e.(*Call)
	if !ok {
		return false
	}
	prop, ok := call.Callee.(*Prop)
	if !ok || prop.Name != name {
		return false
	}
	v, ok := prop.Obj.(*Var)
	return ok && v.Name == "this"
}

func isScaffoldLocalName(name string) bool {
	return name == "elmtId" || name == "paramsLambda"
}

func arkuiIsCompilerConstructor(f *abc.File, m *abc.Method, cache *methodCache) bool {
	stmts, _, ok := renderedStmtsFor(f, m, cache)
	if !ok {
		return false
	}
	for _, s := range stmts {
		switch x := s.(type) {
		case *Let:
			if isScaffoldLocalName(x.Name) {
				return true
			}
		case *Assign:
			if v, ok := x.Target.(*Var); ok && isScaffoldLocalName(v.Name) {
				return true
			}
		case *ExprStmt:
			if arkuiIsSuperCall(x.Value) || arkuiIsThisCall(x.Value, "finalizeConstruction") {
				return true
			}
		}
	}
	return false
}

// filterArkUIConstructorStmts removes compiler scaffolding from a template
// constructor while preserving user field initializers and other user code.
func filterArkUIConstructorStmts(stmts []Stmt) []Stmt {
	out := make([]Stmt, 0, len(stmts))
	for _, s := range stmts {
		switch x := s.(type) {
		case *Comment:
			continue
		case *Let:
			if isScaffoldLocalName(x.Name) {
				continue
			}
			out = append(out, s)
		case *Assign:
			if v, ok := x.Target.(*Var); ok && isScaffoldLocalName(v.Name) {
				continue
			}
			if p, ok := x.Target.(*Prop); ok {
				if v, ok := p.Obj.(*Var); ok && v.Name == "this" && p.Name == "paramsGenerator_" {
					continue
				}
			}
			out = append(out, s)
		case *ExprStmt:
			if arkuiIsSuperCall(x.Value) || arkuiIsThisCall(x.Value, "finalizeConstruction") || arkuiIsThisCall(x.Value, "setInitiallyProvidedValue") {
				continue
			}
			out = append(out, s)
		case *Return:
			if v, ok := x.Value.(*Var); ok && v.Name == "this" {
				continue
			}
			out = append(out, s)
		case *If:
			if arkuiScaffoldIf(x) {
				continue
			}
			out = append(out, s)
		default:
			out = append(out, s)
		}
	}
	return out
}

func arkuiScaffoldIf(s *If) bool {
	if len(s.Else) > 0 {
		// elmtId/paramsLambda default checks have a single assignment branch.
		if !arkuiOnlyScaffoldStmts(s.Then) || !arkuiOnlyScaffoldStmts(s.Else) {
			return false
		}
	}
	if !arkuiOnlyScaffoldStmts(s.Then) {
		return false
	}
	if len(s.Else) > 0 && !arkuiOnlyScaffoldStmts(s.Else) {
		return false
	}
	return arkuiConditionMentionsScaffold(s.Cond)
}

func arkuiConditionMentionsScaffold(e Expr) bool {
	found := false
	var walk func(Expr)
	walk = func(e Expr) {
		if found || e == nil {
			return
		}
		switch x := e.(type) {
		case *Var:
			if isScaffoldLocalName(x.Name) || isArgVarName(x.Name) {
				found = true
			}
		case *Prop:
			if x.Name == "paramsGenerator_" {
				found = true
			}
			walk(x.Obj)
		case *Index:
			walk(x.Obj)
			walk(x.Idx)
		case *Call:
			walk(x.Callee)
			for _, a := range x.Args {
				walk(a)
			}
		case *New:
			walk(x.Callee)
			for _, a := range x.Args {
				walk(a)
			}
		case *Bin:
			walk(x.L)
			walk(x.R)
		case *Un:
			walk(x.X)
		case *Ternary:
			walk(x.Cond)
			walk(x.Then)
			walk(x.Else)
		case *Cast:
			walk(x.X)
		case *Await:
			walk(x.X)
		}
	}
	walk(e)
	return found
}

func arkuiOnlyScaffoldStmts(stmts []Stmt) bool {
	if len(stmts) == 0 {
		return false
	}
	for _, s := range stmts {
		switch x := s.(type) {
		case *Comment:
			continue
		case *Assign:
			switch t := x.Target.(type) {
			case *Var:
				if !isScaffoldLocalName(t.Name) {
					return false
				}
			case *Prop:
				v, ok := t.Obj.(*Var)
				if !ok || v.Name != "this" || t.Name != "paramsGenerator_" {
					return false
				}
			default:
				return false
			}
		case *Let:
			if !isScaffoldLocalName(x.Name) {
				return false
			}
		default:
			return false
		}
	}
	return true
}

func arkuiFilteredConstructorEmpty(f *abc.File, m *abc.Method, cache *methodCache) bool {
	e := cache.get(f, m)
	if e == nil || e.err != nil || e.res == nil {
		return true
	}
	w := planBodyRewrite(m, e.res)
	base := e.res.Stmts
	if len(w.aliases) > 0 {
		base = dropReceiverAliasStmts(base, w.aliases)
	}
	stmts := renameStmts(base, w.renames)
	filtered := filterArkUIConstructorStmts(stmts)
	return len(substantiveStmts(filtered)) == 0
}

// arkuiSuppressModuleMain reports whether the module initializer consists
// solely of compiler route/finalizeConstruction/registration scaffolding for an
// ArkUI page.
func arkuiSuppressModuleMain(f *abc.File, c *abc.Class, cache *methodCache) bool {
	if f == nil || c == nil || cache == nil {
		return false
	}
	info := arkuiClassInfoFor(f, c)
	if !info.Struct {
		return false
	}
	for _, m := range c.Methods {
		if m == nil || m.Name != "func_main_0" || m.Code == nil {
			continue
		}
		stmts, _, ok := renderedStmtsFor(f, m, cache)
		if !ok {
			continue
		}
		if arkuiBoilerplateModuleMain(c.Name, stmts) {
			return true
		}
	}
	return false
}

func arkuiBoilerplateModuleMain(className string, stmts []Stmt) bool {
	saw := false
	for _, s := range stmts {
		if !arkuiBoilerplateModuleMainStmt(s, className, &saw) {
			return false
		}
	}
	return saw
}

func arkuiProtoMethodAssign(t *Prop, value Expr, className string) bool {
	val, ok := value.(*Var)
	if !ok || val.Name != t.Name {
		return false
	}
	if root, ok := t.Obj.(*Var); ok {
		// Static registration: Index.getEntryName = getEntryName.
		return className != "" && root.Name == className
	}
	proto, ok := t.Obj.(*Prop)
	if !ok || proto.Name != "prototype" {
		return false
	}
	root, ok := proto.Obj.(*Var)
	return ok && className != "" && root.Name == className
}

func arkuiBoilerplateModuleMainStmt(s Stmt, className string, saw *bool) bool {
	switch x := s.(type) {
	case *Comment:
		return true
	case *Return:
		return x.Value == nil
	case *Let:
		if x.Name == "" {
			return false
		}
		if x.Value == nil {
			return true
		}
		if isArgVarName(x.Name) || strings.HasPrefix(x.Name, "$") {
			return arkuiFinalizeCheckExpr(x.Value)
		}
		if v, ok := x.Value.(*Var); ok && v.Name == "ViewPU" {
			return true
		}
		return false
	case *Assign:
		switch t := x.Target.(type) {
		case *Prop:
			v, ok := t.Obj.(*Var)
			if ok && v.Name == "exports" && t.Name == "default" {
				*saw = true
				return true
			}
			if arkuiProtoMethodAssign(t, x.Value, className) {
				return true
			}
			return false
		case *Var:
			if strings.HasPrefix(t.Name, "$acc") {
				return x.Value != nil
			}
			if v, ok := x.Value.(*Var); ok && (v.Name == "Reflect" || isLikelyClassName(t.Name) || isLikelyClassName(v.Name)) {
				return true
			}
			return false
		default:
			return false
		}
	case *ExprStmt:
		call, ok := x.Value.(*Call)
		if !ok {
			return false
		}
		prop, ok := call.Callee.(*Prop)
		if ok {
			switch prop.Name {
			case "set":
				if v, ok := prop.Obj.(*Var); ok && v.Name == "Reflect" {
					*saw = true
					return true
				}
				return false
			case "call":
				if v, ok := prop.Obj.(*Var); ok && v.Name == "static_initializer" {
					return true
				}
				return false
			}
			return false
		}
		if callee, ok := call.Callee.(*Var); ok {
			switch callee.Name {
			case "registerNamedRoute":
				*saw = true
				return true
			case "Local":
				return true
			}
		}
		return false
	case *If:
		if !arkuiFinalizeCheckExpr(x.Cond) {
			return false
		}
		for _, inner := range x.Then {
			if !arkuiBoilerplateModuleMainStmt(inner, className, saw) {
				return false
			}
		}
		for _, inner := range x.Else {
			if !arkuiBoilerplateModuleMainStmt(inner, className, saw) {
				return false
			}
		}
		return true
	}
	return false
}

func isLikelyClassName(s string) bool {
	if s == "" {
		return false
	}
	r := rune(s[0])
	return r >= 'A' && r <= 'Z'
}

func arkuiFinalizeCheckExpr(e Expr) bool {
	if e == nil {
		return false
	}
	if v, ok := e.(*Var); ok && strings.HasPrefix(v.Name, "$acc") {
		return true
	}
	text := exprString(e)
	return strings.Contains(text, "finalizeConstruction")
}
