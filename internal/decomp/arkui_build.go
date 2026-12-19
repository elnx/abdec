package decomp

import (
	"fmt"
	"maps"
	"slices"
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

	// If nodes render as an ArkUI conditional block: IfCond is the source
	// condition and IfThen/IfElse hold the lowered branch children.
	IfCond Expr
	IfThen []*arkuiBuildNode
	IfElse []*arkuiBuildNode

	// ForEach nodes render as ForEach(arr, itemLambda, keyLambda). Children
	// hold the item builder's component tree.
	ForEachArr    Expr
	ForEachParams []string
	ForEachKey    Expr
	ForEachKeyPar []string
}

type arkuiBuildResult struct {
	Roots          []*arkuiBuildNode
	InitialRender  *abc.Method
	BuilderLambdas map[*abc.Method]bool
}

type arkuiBuildCtx struct {
	f      *abc.File
	cache  *methodCache
	byName map[string]*abc.Method
	recv   map[string]bool
	result *arkuiBuildResult

	// itemBuilder is the enclosing ForEach item generator while its subtree
	// is parsed; itemArgNames maps its argument registers to reconstructed
	// parameter names so nested builder lambdas can replace capture aliases
	// with the rendered ForEach parameters.
	itemBuilder  *abc.Method
	itemArgNames map[int]string
}

func (ctx *arkuiBuildCtx) mark(m *abc.Method) {
	if ctx != nil && m != nil && ctx.result != nil {
		ctx.result.BuilderLambdas[m] = true
	}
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

// builderStmts renders a builder-lambda body for the ArkUI page parser with
// receiver aliases rewritten to this and captured item-builder slots rewritten
// to the enclosing ForEach parameter names.
func (ctx *arkuiBuildCtx) builderStmts(m *abc.Method) ([]Stmt, bodyRewrite, bool) {
	stmts, w, ok := renderedStmtsFor(ctx.f, m, ctx.cache)
	if !ok {
		return nil, w, false
	}
	if renames := ctx.itemCaptureRenames(m); len(renames) > 0 {
		stmts = renameStmts(stmts, renames)
	}
	if renames := captureReceiverRenames(stmts, ctx.recv); len(renames) > 0 {
		stmts = renameStmts(stmts, renames)
	}
	return stmts, w, true
}

func arkuiBuilderArgNames(m *abc.Method) (map[int]string, []string) {
	args := map[int]string{}
	var order []string
	if m == nil || m.Code == nil {
		return args, order
	}
	n := int(m.Code.NumArgs)
	hidden := hiddenArgCount(m, n)
	count := max(n-hidden, 0)
	debugNames := arkuiDebugRegisterNames(m)
	used := map[string]bool{}
	for i := range count {
		argIdx := hidden + i
		name := debugNames[argIdx]
		if name == "" || !validIdent(name) || isReservedWord(name) || used[name] {
			switch i {
			case 0:
				name = "item"
			case 1:
				name = "index"
			default:
				name = "arg" + strconv.Itoa(i)
			}
			for used[name] {
				name += "_"
			}
		}
		used[name] = true
		args[argIdx] = name
		order = append(order, name)
	}
	return args, order
}

func (ctx *arkuiBuildCtx) itemCaptureRenames(lm *abc.Method) map[string]string {
	if ctx == nil || ctx.f == nil || ctx.itemBuilder == nil || lm == nil || lm == ctx.itemBuilder || lm.Code == nil {
		return nil
	}
	graph := methodClosureGraph(ctx.f, lm)
	if graph == nil {
		return nil
	}
	chain := graph.captures[lm.ID]
	if chain == nil {
		return nil
	}
	itemGraph := methodClosureGraph(ctx.f, ctx.itemBuilder)
	if itemGraph == nil {
		return nil
	}
	legacy := methodHasCapturedOwnLocals(ctx.f, ctx.itemBuilder)
	out := map[string]string{}
	for level := range chain.levels {
		if level >= len(chain.origins) {
			continue
		}
		origin := chain.origins[level]
		if !origin.valid || origin.method != ctx.itemBuilder.ID {
			continue
		}
		envIdx := origin.env
		if legacy {
			envIdx++
		}
		for slot := range chain.levels[level] {
			key := lexOwnSlotKey{method: origin.method, off: origin.off, slot: slot}
			target := ""
			if arg, ok := itemGraph.slotArgs[key]; ok && !itemGraph.slotArgBad[key] {
				target = ctx.itemArgNames[arg]
			}
			raw := chain.levels[level][slot]
			if target == "" && raw != "" && !chain.isGeneric(level, slot) && lexSourceName(raw) && raw != "this" && !strings.HasPrefix(raw, "$") {
				target = raw
			}
			if target == "" {
				continue
			}
			add := func(candidate string) {
				if candidate != "" && candidate != target {
					out[candidate] = target
				}
			}
			if lexSourceName(raw) && raw != "this" && raw != "args" && raw != "arguments" && !strings.HasPrefix(raw, "$") {
				add(lexAliasBase(raw, lexAliasKey{captured: true, level: level, slot: slot}))
				add(lexAliasBase(raw, lexAliasKey{env: envIdx, slot: slot}))
			} else if chain.seenAt(level, slot) {
				add(fmt.Sprintf("$capture_value_l%ds%d", level, slot))
				add(fmt.Sprintf("$capture_value_e%ds%d", envIdx, slot))
			}
		}
	}
	if len(out) == 0 {
		return nil
	}
	return out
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

// markArkUIComponentBuilders adds the initialRender and component-builder
// lambdas of every ArkUI struct class group in c to out. Module records keep
// top-level helper lambdas in the same method table as class-group methods, so
// names must be resolved in the class group's own namespace; otherwise a
// top-level helper can shadow a builder lambda with the same rendered name.
func markArkUIComponentBuilders(f *abc.File, c *abc.Class, cache *methodCache, out map[*abc.Method]bool) {
	if f == nil || c == nil || cache == nil || out == nil {
		return
	}
	mark := func(result *arkuiBuildResult) {
		if result == nil {
			return
		}
		out[result.InitialRender] = true
		for m := range result.BuilderLambdas {
			out[m] = true
		}
	}
	layout := classLayoutBase(f, c)
	if layout.failSafe || layout.record == nil {
		if !arkuiClassInfoFor(f, c).Struct {
			return
		}
		mark(reconstructArkUIBuild(f, c, classMethodNamesCached(f, c), cache))
		return
	}
	for i := range layout.groups {
		g := &layout.groups[i]
		if g == nil || g.name == "" {
			continue
		}
		view := *c
		view.Name = g.name
		view.Methods = g.methods
		if !arkuiClassInfoFor(f, &view).Struct {
			continue
		}
		mark(reconstructArkUIBuild(f, &view, classMethodNamesCached(f, &view), cache))
	}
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
	ctx := &arkuiBuildCtx{
		f:      f,
		cache:  cache,
		byName: byName,
		recv:   recv,
		result: res,
	}
	roots, ok := parseArkUISequence(ctx, stmts, "")
	if !ok || len(roots) == 0 {
		return nil
	}
	res.Roots = roots
	return res
}

// parseArkUISequence parses the observeComponentCreation2/pop statement
// stream shared by initialRender, If branch lambdas, and ForEach item
// builders. It never emits partial output: any unrecognized statement fails
// the whole reconstruction.
func parseArkUISequence(ctx *arkuiBuildCtx, stmts []Stmt, allowEmptyPopComp string) ([]*arkuiBuildNode, bool) {
	var roots []*arkuiBuildNode
	var stack []*arkuiBuildNode
	for _, st := range stmts {
		switch s := st.(type) {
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
			// Reconstructed local-arrow bindings are compiler helper closures
			// consumed by the component lambdas; the page parser resolves their
			// calls through the original method index.
			if s.Decl {
				switch s.Value.(type) {
				case *Arrow, *Var:
					continue
				}
			}
			return nil, false
		case *ExprStmt:
			call, ok := s.Value.(*Call)
			if !ok {
				return nil, false
			}
			prop, ok := call.Callee.(*Prop)
			if !ok {
				return nil, false
			}
			if prop.Name == "observeComponentCreation2" {
				if len(call.Args) != 2 {
					return nil, false
				}
				lamVar, ok := call.Args[0].(*Var)
				if !ok {
					return nil, false
				}
				compVar, ok := call.Args[1].(*Var)
				if !ok || !arkuiComponentNameOK(compVar.Name) {
					return nil, false
				}
				lm := ctx.byName[lamVar.Name]
				if lm == nil || lm == ctx.result.InitialRender {
					return nil, false
				}
				node, ok := parseArkUIComponentNode(ctx, lm, compVar.Name)
				if !ok {
					return nil, false
				}
				if len(stack) > 0 {
					parent := stack[len(stack)-1]
					parent.Children = append(parent.Children, node)
				} else {
					roots = append(roots, node)
				}
				ctx.mark(lm)
				stack = append(stack, node)
				continue
			}
			if prop.Name == "pop" && len(call.Args) == 0 {
				compVar, ok := prop.Obj.(*Var)
				if !ok {
					return nil, false
				}
				idx := -1
				for i, s := range slices.Backward(stack) {
					if s.Name == compVar.Name {
						idx = i
						break
					}
				}
				if idx < 0 {
					if allowEmptyPopComp != "" && compVar.Name == allowEmptyPopComp {
						continue
					}
					return nil, false
				}
				// Some leaf components (for example TextArea) do not emit an
				// explicit pop. Closing them here is safe: their children, if
				// any, were already attached when created.
				stack = stack[:idx]
				continue
			}
			return nil, false
		default:
			return nil, false
		}
	}
	if len(stack) != 0 {
		return nil, false
	}
	return roots, true
}

// parseArkUIComponentNode dispatches one observed component to its builder
// lambda shape. Special builder components (If/ForEach) and deep-render
// optimizations are handled explicitly; everything else uses the ordinary
// create/attribute lambda parser.
func parseArkUIComponentNode(ctx *arkuiBuildCtx, lm *abc.Method, comp string) (*arkuiBuildNode, bool) {
	switch comp {
	case "If":
		return parseArkUIIfNode(ctx, lm, comp)
	case "ForEach":
		return parseArkUIForEachNode(ctx, lm, comp)
	}
	if deep, ok := arkuiDeepRenderFunction(ctx, lm, comp); ok {
		return parseArkUIDeepRenderNode(ctx, lm, deep, comp)
	}
	return parseArkUIBuilderLambda(ctx, lm, comp)
}

func arkuiComponentNameOK(name string) bool {
	if name == "" || !validIdent(name) {
		return false
	}
	switch name {
	case "If", "ForEach":
		return true
	case "LazyForEach", "Repeat", "ContentSlot":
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

func newBuilderLambdaState(comp string, ctx *arkuiBuildCtx, lm *abc.Method) *builderLambdaState {
	st := &builderLambdaState{
		comp:        comp,
		temps:       map[string]Expr{},
		createTemps: map[string]string{},
		localNames:  map[string]bool{},
		declaredNil: map[string]bool{},
		declaredUse: map[string]int{},
	}
	if ctx != nil && ctx.cache != nil && lm != nil {
		if e := ctx.cache.get(ctx.f, lm); e != nil && e.res != nil {
			for _, d := range e.res.Decls {
				if d != "" && !strings.HasPrefix(d, "$capture_") {
					st.localNames[d] = true
				}
			}
		}
	}
	return st
}

func parseArkUIBuilderLambda(ctx *arkuiBuildCtx, lm *abc.Method, comp string) (*arkuiBuildNode, bool) {
	stmts, _, ok := ctx.builderStmts(lm)
	if !ok {
		return nil, false
	}
	st := newBuilderLambdaState(comp, ctx, lm)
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
	if arkuiTempSideEffectRepeated(node, st.temps) {
		return nil, false
	}
	return node, true
}

// arkuiTempSideEffectRepeated reports whether an expression with side effects
// that came from an inlined temporary survives more than once in the emitted
// tree. The final tree is checked instead of substitution-time use counts so
// dead initializers overwritten by a folded conditional do not count.
func arkuiTempSideEffectRepeated(node *arkuiBuildNode, temps map[string]Expr) bool {
	sideEffect := map[Expr]bool{}
	for _, value := range temps {
		if exprHasSideEffect(value) {
			sideEffect[value] = true
		}
	}
	if len(sideEffect) == 0 {
		return false
	}
	seen := map[Expr]int{}
	var walk func(Expr) bool
	walk = func(e Expr) bool {
		if e == nil {
			return false
		}
		if sideEffect[e] {
			seen[e]++
			if seen[e] > 1 {
				return true
			}
		}
		var found bool
		switch x := e.(type) {
		case *Prop:
			found = walk(x.Obj)
		case *Index:
			found = walk(x.Obj) || walk(x.Idx)
		case *Call:
			if walk(x.Callee) {
				return true
			}
			if slices.ContainsFunc(x.Args, walk) {
				return true
			}
		case *New:
			if walk(x.Callee) {
				return true
			}
			if slices.ContainsFunc(x.Args, walk) {
				return true
			}
		case *Bin:
			found = walk(x.L) || walk(x.R)
		case *Un:
			found = walk(x.X)
		case *Ternary:
			found = walk(x.Cond) || walk(x.Then) || walk(x.Else)
		case *ObjectLit:
			for _, f := range x.Fields {
				if walk(f.Value) {
					return true
				}
			}
		case *ArrayLit:
			if slices.ContainsFunc(x.Elems, walk) {
				return true
			}
		case *Await:
			found = walk(x.X)
		case *Cast:
			found = walk(x.X)
		case *ProtocolExpr:
			found = walk(x.Target)
		}
		return found
	}
	check := func(e Expr) bool {
		if walk(e) {
			return true
		}
		return false
	}
	if slices.ContainsFunc(node.Args, check) {
		return true
	}
	for _, a := range node.Attrs {
		if slices.ContainsFunc(a.Args, check) {
			return true
		}
	}
	return false
}

// ifStmt folds the compiler's if/else lowering of a conditional expression or
// nested conditional chain back into temporary expressions. Branches may
// declare and assign branch-local temporaries, contain nested conditionals,
// and leave a branch empty (falling back to the old value when one exists).
func (st *builderLambdaState) ifStmt(s *If) bool {
	if arkuiEmptyIf(s) {
		return !exprHasSideEffect(s.Cond)
	}
	_, ok := st.foldIfTarget(s)
	return ok
}

func arkuiEmptyIf(s *If) bool {
	if s == nil {
		return false
	}
	return len(substantiveStmts(s.Then)) == 0 && len(substantiveStmts(s.Else)) == 0
}

func (st *builderLambdaState) isKnownLocal(name string) bool {
	if name == "" {
		return false
	}
	if st.localNames[name] || st.declaredNil[name] {
		return true
	}
	_, ok := st.temps[name]
	return ok
}

func assignedVarsInStmts(stmts []Stmt, out map[string]bool) {
	for _, s := range stmts {
		switch x := s.(type) {
		case *Assign:
			if v, ok := x.Target.(*Var); ok {
				out[v.Name] = true
			}
		case *If:
			assignedVarsInStmts(x.Then, out)
			assignedVarsInStmts(x.Else, out)
		}
	}
}

// conditionalTarget picks the local whose value is produced by an if/else
// expression lowering. When both branches assign, it must be the sole shared
// assigned local; a single-branch conditional targets a known local assigned
// in that branch.
func (st *builderLambdaState) conditionalTarget(s *If) (string, bool) {
	thenVars := map[string]bool{}
	elseVars := map[string]bool{}
	assignedVarsInStmts(s.Then, thenVars)
	assignedVarsInStmts(s.Else, elseVars)
	var cand []string
	if len(elseVars) > 0 {
		for name := range thenVars {
			if elseVars[name] && st.isKnownLocal(name) {
				cand = append(cand, name)
			}
		}
	} else {
		for name := range thenVars {
			if st.isKnownLocal(name) {
				cand = append(cand, name)
			}
		}
	}
	if len(cand) != 1 {
		return "", false
	}
	return cand[0], true
}

func (st *builderLambdaState) foldIfTarget(s *If) (string, bool) {
	target, ok := st.conditionalTarget(s)
	if !ok {
		return "", false
	}
	cond := st.inlineExpr(s.Cond)
	if st.bad {
		return "", false
	}
	old, hadOld := st.temps[target]
	thenVal, _, ok := st.evalBranchValue(s.Then, target, old, hadOld)
	if !ok {
		return "", false
	}
	elseVal, _, ok := st.evalBranchValue(s.Else, target, old, hadOld)
	if !ok {
		return "", false
	}
	self := map[string]bool{target: true}
	if exprHasLocalVar(cond, self) || exprHasLocalVar(thenVal, self) || exprHasLocalVar(elseVal, self) {
		return "", false
	}
	st.localNames[target] = true
	delete(st.declaredNil, target)
	st.temps[target] = &Ternary{Cond: cond, Then: thenVal, Else: elseVal}
	return target, true
}

func (st *builderLambdaState) cloneForBranch() *builderLambdaState {
	child := &builderLambdaState{
		comp:        st.comp,
		temps:       make(map[string]Expr, len(st.temps)),
		createTemps: make(map[string]string, len(st.createTemps)),
		localNames:  make(map[string]bool, len(st.localNames)),
		declaredNil: make(map[string]bool, len(st.declaredNil)),
		declaredUse: make(map[string]int, len(st.declaredUse)),
		bad:         st.bad,
	}
	maps.Copy(child.temps, st.temps)
	maps.Copy(child.createTemps, st.createTemps)
	maps.Copy(child.localNames, st.localNames)
	maps.Copy(child.declaredNil, st.declaredNil)
	maps.Copy(child.declaredUse, st.declaredUse)
	return child
}

// evalBranchValue executes one conditional branch in an isolated copy of the
// temporary state and returns the value assigned to target. Branch-local lets
// are inlined only inside that branch.
func (st *builderLambdaState) evalBranchValue(stmts []Stmt, target string, old Expr, hadOld bool) (Expr, bool, bool) {
	child := st.cloneForBranch()
	assigned := false
	var result Expr
	for _, raw := range stmts {
		switch s := raw.(type) {
		case *Comment:
			continue
		case *Return:
			if s.Value != nil {
				return nil, false, false
			}
			continue
		case *Let:
			if s.Decl && s.Value == nil && strings.HasPrefix(s.Name, "$capture_") {
				continue
			}
			child.localNames[s.Name] = true
			if s.Value == nil {
				child.declaredNil[s.Name] = true
				continue
			}
			val := child.inlineExpr(s.Value)
			if child.bad {
				return nil, false, false
			}
			if _, exists := child.temps[s.Name]; exists {
				return nil, false, false
			}
			child.temps[s.Name] = val
			if s.Name == target {
				assigned = true
				result = val
			}
		case *Assign:
			t, ok := s.Target.(*Var)
			if !ok {
				return nil, false, false
			}
			if !child.isKnownLocal(t.Name) && !child.declaredNil[t.Name] {
				return nil, false, false
			}
			val := child.inlineExpr(s.Value)
			if child.bad {
				return nil, false, false
			}
			child.localNames[t.Name] = true
			child.temps[t.Name] = val
			delete(child.declaredNil, t.Name)
			if t.Name == target {
				assigned = true
				result = val
			}
		case *If:
			if arkuiEmptyIf(s) {
				if exprHasSideEffect(s.Cond) {
					return nil, false, false
				}
				continue
			}
			innerTarget, ok := child.foldIfTarget(s)
			if !ok {
				return nil, false, false
			}
			if innerTarget == target {
				assigned = true
				result = child.temps[target]
			}
		default:
			return nil, false, false
		}
	}
	if child.bad {
		return nil, false, false
	}
	if assigned {
		return result, true, true
	}
	if hadOld {
		return old, false, true
	}
	if len(substantiveStmts(stmts)) == 0 {
		return undefinedExpr(), false, true
	}
	return nil, false, false
}

func (st *builderLambdaState) assignStmt(s *Assign) bool {
	switch t := s.Target.(type) {
	case *Var:
		if !st.isKnownLocal(t.Name) {
			return false
		}
		val := st.inlineExpr(s.Value)
		if st.bad {
			return false
		}
		st.localNames[t.Name] = true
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
		// The compiler emits `let t = Comp.create; t.call(Comp, ...)` and,
		// for attributes, either `Comp.attr.call(Comp, ...)` or a temporary
		// holding `Comp.attr` followed by `t.call(Comp, ...)`.
		if len(call.Args) == 0 {
			return false
		}
		first, ok := call.Args[0].(*Var)
		if !ok || first.Name != st.comp {
			return false
		}
		var target *Prop
		switch obj := prop.Obj.(type) {
		case *Var:
			if st.createTemps[obj.Name] == st.comp {
				target = &Prop{Obj: varExpr(st.comp), Name: "create"}
			} else if p, ok := st.temps[obj.Name].(*Prop); ok {
				target = p
			}
		case *Prop:
			target = obj
		}
		if target == nil {
			return false
		}
		recv, ok := target.Obj.(*Var)
		if !ok || recv.Name != st.comp {
			return false
		}
		args := make([]Expr, len(call.Args)-1)
		for i, a := range call.Args[1:] {
			args[i] = st.inlineExpr(a)
		}
		if st.bad {
			return false
		}
		if target.Name == "create" || target.Name == "createWithLabel" {
			if st.hasCreate {
				return false
			}
			st.createArgs = args
			st.hasCreate = true
			return true
		}
		if !st.hasCreate || target.Name == "pop" {
			return false
		}
		st.attrs = append(st.attrs, arkuiBuildAttr{Name: target.Name, Args: args})
		return true
	}
	return false
}

func (st *builderLambdaState) inlineExpr(e Expr) Expr {
	return inlineTempsExpr(e, st)
}

// parseArkUIIfNode reconstructs an ArkUI if block. The compiler lowers
//
//	if (cond) { A } else { B }
//
// into If.create(), a negated condition test, and two
// ifElseBranchUpdateFunction calls selecting branch lambdas 0 (then) and 1
// (else). Both branch lambdas are parsed as ordinary builder sequences.
func parseArkUIIfNode(ctx *arkuiBuildCtx, lm *abc.Method, comp string) (*arkuiBuildNode, bool) {
	stmts, _, ok := ctx.builderStmts(lm)
	if !ok {
		return nil, false
	}
	st := newBuilderLambdaState(comp, ctx, lm)
	hasCreate := false
	var lowered *If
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
			return nil, false
		case *ExprStmt:
			call, ok := s.Value.(*Call)
			if !ok {
				return nil, false
			}
			prop, ok := call.Callee.(*Prop)
			if !ok || prop.Name != "create" || len(call.Args) != 0 {
				return nil, false
			}
			recv, ok := prop.Obj.(*Var)
			if !ok || recv.Name != comp || hasCreate {
				return nil, false
			}
			hasCreate = true
		case *If:
			if lowered != nil {
				return nil, false
			}
			lowered = s
		default:
			return nil, false
		}
	}
	if !hasCreate || lowered == nil {
		return nil, false
	}
	updates := map[int]string{}
	collectUpdate := func(list []Stmt) bool {
		sub := substantiveStmts(list)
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
		if !ok || prop.Name != "ifElseBranchUpdateFunction" || len(call.Args) != 2 {
			return false
		}
		recv, ok := prop.Obj.(*Var)
		if !ok || (recv.Name != "this" && recv.Name != comp) {
			return false
		}
		idxConst, ok := call.Args[0].(*Const)
		if !ok {
			return false
		}
		var idx int
		switch strings.TrimSpace(idxConst.Text) {
		case "0":
			idx = 0
		case "1":
			idx = 1
		default:
			return false
		}
		lamVar, ok := call.Args[1].(*Var)
		if !ok {
			return false
		}
		if _, dup := updates[idx]; dup {
			return false
		}
		updates[idx] = lamVar.Name
		return true
	}
	if !collectUpdate(lowered.Then) || !collectUpdate(lowered.Else) {
		return nil, false
	}
	if _, ok := updates[0]; !ok {
		return nil, false
	}
	if _, ok := updates[1]; !ok {
		return nil, false
	}
	cond := st.inlineExpr(lowered.Cond)
	if st.bad || cond == nil {
		return nil, false
	}
	parseBranch := func(name string) ([]*arkuiBuildNode, bool) {
		if name == "" {
			return nil, true
		}
		bm := ctx.byName[name]
		if bm == nil || bm == ctx.result.InitialRender {
			return nil, false
		}
		ctx.mark(bm)
		bs, _, ok := ctx.builderStmts(bm)
		if !ok {
			return nil, false
		}
		return parseArkUISequence(ctx, bs, "")
	}
	thenRoots, ok := parseBranch(updates[0])
	if !ok {
		return nil, false
	}
	elseRoots, ok := parseBranch(updates[1])
	if !ok {
		return nil, false
	}
	return &arkuiBuildNode{
		Name:   comp,
		IfCond: arkuiNegateExpr(cond),
		IfThen: thenRoots,
		IfElse: elseRoots,
	}, true
}

func arkuiNegateExpr(e Expr) Expr {
	if u, ok := e.(*Un); ok && strings.TrimSpace(u.Op) == "!" {
		return u.X
	}
	return &Un{Op: "!", X: e}
}

// stripArkUIParameterAliases removes compiler-emitted local copies of the
// item-builder parameter (for example `item = _item;` after debug-name
// rewriting) that precede the component statements. The builder body's free
// references to the alias become the reconstructed arrow parameter, so keeping
// the copy would make the sequence parser reject an otherwise normal ForEach
// item builder.
func stripArkUIParameterAliases(stmts []Stmt, w bodyRewrite) []Stmt {
	if len(stmts) == 0 || len(w.params) == 0 {
		return stmts
	}
	params := make(map[string]bool, len(w.params))
	for _, p := range w.params {
		if p.name != "" {
			params[p.name] = true
		}
	}
	if len(params) == 0 {
		return stmts
	}
	for len(stmts) > 0 {
		a, ok := stmts[0].(*Assign)
		if !ok {
			break
		}
		target, ok := a.Target.(*Var)
		if !ok {
			break
		}
		value, ok := a.Value.(*Var)
		if !ok || target.Name == "" || target.Name == value.Name || !params[value.Name] {
			break
		}
		stmts = stmts[1:]
	}
	return stmts
}

// parseArkUIForEachNode reconstructs a ForEach call. The component builder
// lambda carries ForEach.create() plus forEachUpdateFunction(elmtId, array,
// itemGenerator, keyGenerator, ...), and the item generator is either a
// regular builder lambda sequence or the ListItem deep-render optimization.
func parseArkUIForEachNode(ctx *arkuiBuildCtx, lm *abc.Method, comp string) (*arkuiBuildNode, bool) {
	stmts, _, ok := ctx.builderStmts(lm)
	if !ok {
		return nil, false
	}
	st := newBuilderLambdaState(comp, ctx, lm)
	hasCreate := false
	sawUpdate := false
	var arr Expr
	var itemFn, keyFn string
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
			return nil, false
		case *ExprStmt:
			call, ok := s.Value.(*Call)
			if !ok {
				return nil, false
			}
			prop, ok := call.Callee.(*Prop)
			if !ok {
				return nil, false
			}
			if prop.Obj != nil {
				recv, ok := prop.Obj.(*Var)
				if !ok {
					return nil, false
				}
				if recv.Name == comp && prop.Name == "create" {
					if len(call.Args) != 0 || hasCreate {
						return nil, false
					}
					hasCreate = true
					continue
				}
				if recv.Name != "this" && recv.Name != comp {
					return nil, false
				}
			}
			if prop.Name != "forEachUpdateFunction" || sawUpdate || len(call.Args) != 6 {
				return nil, false
			}
			for _, flagIdx := range []int{4, 5} {
				flag, ok := call.Args[flagIdx].(*Const)
				if !ok || (flag.Text != "true" && flag.Text != "false") {
					return nil, false
				}
			}
			arr = st.inlineExpr(call.Args[1])
			if st.bad || arr == nil {
				return nil, false
			}
			itemVar, ok := call.Args[2].(*Var)
			if !ok {
				return nil, false
			}
			keyVar, ok := call.Args[3].(*Var)
			if !ok {
				return nil, false
			}
			itemFn, keyFn = itemVar.Name, keyVar.Name
			sawUpdate = true
		default:
			return nil, false
		}
	}
	if !hasCreate || !sawUpdate || itemFn == "" || keyFn == "" {
		return nil, false
	}
	if exprHasLocalVar(arr, st.localNames) {
		return nil, false
	}
	itemM := ctx.byName[itemFn]
	keyM := ctx.byName[keyFn]
	if itemM == nil || keyM == nil || itemM == ctx.result.InitialRender || keyM == ctx.result.InitialRender || itemM == keyM {
		return nil, false
	}
	ctx.mark(itemM)
	is, rewrite, ok := ctx.builderStmts(itemM)
	if !ok {
		return nil, false
	}
	is = stripArkUIParameterAliases(is, rewrite)
	is = stripArkUIItemAliases(is, rewrite)
	itemArgNames, itemHints := arkuiBuilderArgNames(itemM)
	prevItem, prevNames := ctx.itemBuilder, ctx.itemArgNames
	ctx.itemBuilder, ctx.itemArgNames = itemM, itemArgNames
	children, ok := parseArkUISequence(ctx, is, "")
	ctx.itemBuilder, ctx.itemArgNames = prevItem, prevNames
	if !ok {
		return nil, false
	}
	ctx.mark(keyM)
	keyParams, keyExpr, ok := parseArkUIKeyGenerator(ctx, keyM)
	if !ok || keyExpr == nil {
		return nil, false
	}
	itemParams := arkuiItemBuilderParams(children, keyParams, itemHints)
	return &arkuiBuildNode{
		Name:          comp,
		Children:      children,
		ForEachArr:    arr,
		ForEachParams: itemParams,
		ForEachKey:    keyExpr,
		ForEachKeyPar: keyParams,
	}, true
}

// stripArkUIItemAliases drops top-level compiler aliases of the item
// generator's own parameters (for example `let line = _item`) so the rendered
// ForEach builder tree is parsed uniformly. The captured binding is recreated
// from the key-generator parameters on the reconstructed ForEach arrow.
func stripArkUIItemAliases(stmts []Stmt, w bodyRewrite) []Stmt {
	if len(stmts) == 0 || !w.realParams || len(w.params) == 0 {
		return stmts
	}
	params := make(map[string]bool, len(w.params))
	for _, p := range w.params {
		if p.name != "" {
			params[p.name] = true
		}
	}
	var out []Stmt
	for i, st := range stmts {
		if l, ok := st.(*Let); ok && l.Decl && l.Value != nil {
			if v, ok := l.Value.(*Var); ok && params[v.Name] {
				if out == nil {
					out = append([]Stmt(nil), stmts[:i]...)
				}
				continue
			}
		}
		if out != nil {
			out = append(out, st)
		}
	}
	if out == nil {
		return stmts
	}
	return out
}

// parseArkUIKeyGenerator reconstructs the key-generator arrow from its
// lambda method. Argument aliases a3.. are mapped to debug-info parameter
// names when available, otherwise to conventional item/index names.
func parseArkUIKeyGenerator(ctx *arkuiBuildCtx, m *abc.Method) ([]string, Expr, bool) {
	stmts, w, ok := ctx.builderStmts(m)
	if !ok {
		return nil, nil, false
	}
	n := 0
	if m.Code != nil {
		n = int(m.Code.NumArgs)
	}
	count := max(n-3, 0)
	debugNames := arkuiDebugRegisterNames(m)
	params := make([]string, count)
	renames := map[string]string{}
	used := map[string]bool{}
	for i := range count {
		argIdx := 3 + i
		name := debugNames[argIdx]
		if name == "" || !validIdent(name) || isReservedWord(name) || used[name] {
			switch i {
			case 0:
				name = "item"
			case 1:
				name = "index"
			default:
				name = "arg" + strconv.Itoa(i)
			}
			for used[name] {
				name += "_"
			}
		}
		used[name] = true
		params[i] = name
		renames[argVarName(argIdx)] = name
		if rendered, ok := w.renames[argVarName(argIdx)]; ok && rendered != "" {
			renames[rendered] = name
		}
	}
	if len(renames) > 0 {
		stmts = renameStmts(stmts, renames)
	}
	var ret Expr
	for _, raw := range stmts {
		switch s := raw.(type) {
		case *Comment:
			continue
		case *Let:
			if s.Decl && s.Value == nil && strings.HasPrefix(s.Name, "$capture_") {
				continue
			}
			return nil, nil, false
		case *Return:
			if s.Value == nil || ret != nil {
				return nil, nil, false
			}
			ret = s.Value
		default:
			return nil, nil, false
		}
	}
	if ret == nil {
		return nil, nil, false
	}
	return params, ret, true
}

func arkuiDebugRegisterNames(m *abc.Method) map[int]string {
	out := map[int]string{}
	if m == nil || m.DebugInfo == nil {
		return out
	}
	byReg := map[int]map[string]bool{}
	for _, lv := range m.DebugInfo.Locals {
		if lv.Register < 0 {
			continue
		}
		name := strings.TrimSpace(lv.Name)
		if !validIdent(name) || isReservedWord(name) || name == "this" || name == "arguments" || strings.HasPrefix(name, "$") {
			continue
		}
		r := int(lv.Register)
		if byReg[r] == nil {
			byReg[r] = map[string]bool{}
		}
		byReg[r][name] = true
	}
	for r, names := range byReg {
		if len(names) != 1 {
			continue
		}
		for name := range names {
			out[r] = name
		}
	}
	return out
}

// arkuiItemBuilderParams derives the item-builder arrow parameters from the
// free variables of the item's component tree, preferring names that also
// appear in the key-generator signature (which carries debug parameter names).
func arkuiItemBuilderParams(children []*arkuiBuildNode, keyParams, itemHints []string) []string {
	free := map[string]bool{}
	order := []string{}
	var walkExpr func(Expr)
	seen := map[Expr]bool{}
	mark := func(name string) {
		if name == "" || name == "this" || name == "undefined" || name == "null" || name == "true" || name == "false" || strings.HasPrefix(name, "$") || isReservedWord(name) {
			return
		}
		if !free[name] {
			free[name] = true
			order = append(order, name)
		}
	}
	walkExpr = func(e Expr) {
		if e == nil || seen[e] {
			return
		}
		seen[e] = true
		switch x := e.(type) {
		case *Var:
			mark(x.Name)
		case *Prop:
			walkExpr(x.Obj)
		case *Index:
			walkExpr(x.Obj)
			walkExpr(x.Idx)
		case *Call:
			walkExpr(x.Callee)
			for _, a := range x.Args {
				walkExpr(a)
			}
		case *New:
			walkExpr(x.Callee)
			for _, a := range x.Args {
				walkExpr(a)
			}
		case *Bin:
			walkExpr(x.L)
			walkExpr(x.R)
		case *Un:
			walkExpr(x.X)
		case *Ternary:
			walkExpr(x.Cond)
			walkExpr(x.Then)
			walkExpr(x.Else)
		case *ObjectLit:
			for _, f := range x.Fields {
				walkExpr(f.Value)
			}
		case *ArrayLit:
			for _, el := range x.Elems {
				walkExpr(el)
			}
		case *Await:
			walkExpr(x.X)
		case *Cast:
			walkExpr(x.X)
		case *ProtocolExpr:
			walkExpr(x.Target)
		}
	}
	var walkNode func(*arkuiBuildNode)
	walkNode = func(n *arkuiBuildNode) {
		if n == nil {
			return
		}
		for _, e := range n.Args {
			walkExpr(e)
		}
		for _, a := range n.Attrs {
			for _, e := range a.Args {
				walkExpr(e)
			}
		}
		walkExpr(n.IfCond)
		walkExpr(n.ForEachArr)
		walkExpr(n.ForEachKey)
		for _, ch := range n.IfThen {
			walkNode(ch)
		}
		for _, ch := range n.IfElse {
			walkNode(ch)
		}
		for _, ch := range n.Children {
			walkNode(ch)
		}
	}
	for _, ch := range children {
		walkNode(ch)
	}
	var params []string
	used := map[string]bool{}
	for _, p := range keyParams {
		if free[p] && !used[p] {
			params = append(params, p)
			used[p] = true
		}
	}
	for _, p := range itemHints {
		if free[p] && !used[p] {
			params = append(params, p)
			used[p] = true
		}
	}
	if len(params) == 0 {
		for _, name := range order {
			if used[name] {
				continue
			}
			r := rune(name[0])
			if r >= 'A' && r <= 'Z' {
				continue
			}
			params = append(params, name)
			used[name] = true
		}
	}
	return params
}

func arkuiDeepRenderFunction(ctx *arkuiBuildCtx, lm *abc.Method, comp string) (*abc.Method, bool) {
	if comp != "ListItem" {
		return nil, false
	}
	stmts, _, ok := ctx.builderStmts(lm)
	if !ok {
		return nil, false
	}
	sub := substantiveStmts(stmts)
	if len(sub) != 1 {
		return nil, false
	}
	es, ok := sub[0].(*ExprStmt)
	if !ok {
		return nil, false
	}
	call, ok := es.Value.(*Call)
	if !ok {
		return nil, false
	}
	prop, ok := call.Callee.(*Prop)
	if !ok || prop.Name != "create" || len(call.Args) != 2 {
		return nil, false
	}
	recv, ok := prop.Obj.(*Var)
	if !ok || recv.Name != comp {
		return nil, false
	}
	fnVar, ok := call.Args[0].(*Var)
	if !ok {
		return nil, false
	}
	flag, ok := call.Args[1].(*Const)
	if !ok || flag.Text != "true" {
		return nil, false
	}
	deep := ctx.byName[fnVar.Name]
	if deep == nil || deep == lm || deep == ctx.result.InitialRender {
		return nil, false
	}
	return deep, true
}

func arkuiIsDeepWrapper(ctx *arkuiBuildCtx, m *abc.Method, comp string, deep *abc.Method) bool {
	if m == nil || deep == nil {
		return false
	}
	stmts, _, ok := renderedStmtsFor(ctx.f, m, ctx.cache)
	if !ok {
		return false
	}
	var contains func([]Stmt) bool
	contains = func(list []Stmt) bool {
		for _, s := range list {
			switch x := s.(type) {
			case *ExprStmt:
				call, ok := x.Value.(*Call)
				if !ok {
					continue
				}
				prop, ok := call.Callee.(*Prop)
				if !ok || prop.Name != "create" || len(call.Args) < 2 {
					continue
				}
				recv, ok := prop.Obj.(*Var)
				if !ok || recv.Name != comp {
					continue
				}
				fnVar, ok := call.Args[0].(*Var)
				if !ok {
					continue
				}
				if ctx.byName[fnVar.Name] == deep {
					if flag, ok := call.Args[1].(*Const); ok && flag.Text == "true" {
						return true
					}
				}
			case *If:
				if contains(x.Then) || contains(x.Else) {
					return true
				}
			}
		}
		return false
	}
	return contains(stmts)
}

func parseArkUIDeepRenderNode(ctx *arkuiBuildCtx, lm, deep *abc.Method, comp string) (*arkuiBuildNode, bool) {
	stmts, _, ok := ctx.builderStmts(deep)
	if !ok {
		return nil, false
	}
	filtered := make([]Stmt, 0, len(stmts))
	for _, raw := range stmts {
		if es, ok := raw.(*ExprStmt); ok {
			if call, ok := es.Value.(*Call); ok {
				var name string
				switch callee := call.Callee.(type) {
				case *Var:
					name = callee.Name
				case *Prop:
					if recv, ok := callee.Obj.(*Var); ok && recv.Name == "this" {
						name = callee.Name
					}
				}
				if name != "" {
					if wm := ctx.byName[name]; wm != nil && wm != deep && wm != lm && wm != ctx.result.InitialRender {
						if arkuiIsDeepWrapper(ctx, wm, comp, deep) {
							ctx.mark(wm)
							continue
						}
					}
				}
			}
		}
		filtered = append(filtered, raw)
	}
	children, ok := parseArkUISequence(ctx, filtered, comp)
	if !ok {
		return nil, false
	}
	ctx.mark(deep)
	ctx.mark(lm)
	return &arkuiBuildNode{Name: comp, Children: children}, true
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
		return slices.ContainsFunc(x.Elems, exprHasSideEffect)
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

func writeArkUIFnParams(b *strings.Builder, params []string) {
	for i, p := range params {
		if i > 0 {
			b.WriteString(", ")
		}
		b.WriteString(p)
		b.WriteString(": any")
	}
}

func writeArkUIComponentNode(b *strings.Builder, n *arkuiBuildNode, indent int) {
	if n.Name == "If" && n.IfCond != nil {
		writeIndent(b, indent)
		b.WriteString("if (")
		writeChild(b, n.IfCond, 0)
		b.WriteString(") {\n")
		for _, ch := range n.IfThen {
			writeArkUIComponentNode(b, ch, indent+1)
			b.WriteByte('\n')
		}
		writeIndent(b, indent)
		if len(n.IfElse) > 0 {
			b.WriteString("} else {\n")
			for _, ch := range n.IfElse {
				writeArkUIComponentNode(b, ch, indent+1)
				b.WriteByte('\n')
			}
			writeIndent(b, indent)
		}
		b.WriteByte('}')
		return
	}
	if n.Name == "ForEach" && (n.ForEachArr != nil || n.ForEachKey != nil) {
		writeIndent(b, indent)
		b.WriteString("ForEach(")
		writeChild(b, n.ForEachArr, 0)
		b.WriteString(", (")
		writeArkUIFnParams(b, n.ForEachParams)
		b.WriteString(") => {\n")
		for _, ch := range n.Children {
			writeArkUIComponentNode(b, ch, indent+1)
			b.WriteByte('\n')
		}
		writeIndent(b, indent)
		b.WriteString("}, (")
		writeArkUIFnParams(b, n.ForEachKeyPar)
		b.WriteString(") => ")
		writeChild(b, n.ForEachKey, 0)
		b.WriteString(")")
		return
	}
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
	if hasConstructorReceiverCell(stmts) {
		return true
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
	stmts, _ = normalizeConstructorReceiverCells(stmts)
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
