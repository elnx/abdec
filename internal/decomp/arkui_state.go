package decomp

import (
	"slices"
	"strings"
	"sync"

	"github.com/elnx/abdec/internal/abc"
)

// arkuiStatePlanRegistry is the per-cache map from analyzed method pointers to
// the class-state plan that owns them. The plan is rebuilt from the untouched
// cached method bodies and applied during normalization, so rendering remains
// deterministic and the cached Result trees stay pristine.
type arkuiStatePlanRegistry struct {
	mu    sync.RWMutex
	plans map[*abc.Method]*arkuiStatePlan
}

var arkuiStatePlanByCache sync.Map // map[*methodCache]*arkuiStatePlanRegistry

func arkuiStateRegistry(cache *methodCache) *arkuiStatePlanRegistry {
	if cache == nil {
		return nil
	}
	if v, ok := arkuiStatePlanByCache.Load(cache); ok {
		return v.(*arkuiStatePlanRegistry)
	}
	reg := &arkuiStatePlanRegistry{plans: map[*abc.Method]*arkuiStatePlan{}}
	v, _ := arkuiStatePlanByCache.LoadOrStore(cache, reg)
	return v.(*arkuiStatePlanRegistry)
}

func (r *arkuiStatePlanRegistry) store(m *abc.Method, plan *arkuiStatePlan) {
	if r == nil || m == nil || plan == nil {
		return
	}
	r.mu.Lock()
	r.plans[m] = plan
	r.mu.Unlock()
}

func arkuiStatePlanForMethod(cache *methodCache, m *abc.Method) *arkuiStatePlan {
	if cache == nil || m == nil {
		return nil
	}
	v, ok := arkuiStatePlanByCache.Load(cache)
	if !ok {
		return nil
	}
	reg := v.(*arkuiStatePlanRegistry)
	reg.mu.RLock()
	plan := reg.plans[m]
	reg.mu.RUnlock()
	return plan
}

type arkuiStateDecorArg struct {
	key  string
	text string
}

type arkuiStateBinding struct {
	backing        string
	field          string
	decor          string
	decorKey       string
	decorText      string
	decorAlwaysArg bool
	provideArgs    []arkuiStateDecorArg
	runtimeType    string
	typ            string
	initText       string
	hasInit        bool
	initExpr       Expr
	static         bool
	reconcile      bool
	owner          map[*abc.Method]bool
}

type arkuiStatePlan struct {
	className     string
	bindings      []*arkuiStateBinding
	byBacking     map[string]*arkuiStateBinding
	safeByBacking map[string]*arkuiStateBinding
	skip          map[*abc.Method]bool
	receivers     map[*abc.Method]map[string]bool
}

func arkuiStateConstructorLike(m *abc.Method) bool {
	return m != nil && (m.IsConstructor() || m.Name == "constructor")
}

func newArkuiStatePlan(c *abc.Class) *arkuiStatePlan {
	name := ""
	if c != nil {
		name = c.Name
	}
	return &arkuiStatePlan{
		className:     name,
		byBacking:     map[string]*arkuiStateBinding{},
		safeByBacking: map[string]*arkuiStateBinding{},
		skip:          map[*abc.Method]bool{},
		receivers:     map[*abc.Method]map[string]bool{},
	}
}

func (sp *arkuiStatePlan) receiverAllowedFor(m *abc.Method, name string) bool {
	if sp == nil {
		return name == "this"
	}
	if arkuiStateReceiverAllowed(name, m, sp.className) {
		return true
	}
	if m != nil && sp.receivers != nil {
		return sp.receivers[m][name]
	}
	return false
}

// arkuiStateMethodReceivers finds local receiver aliases (for example a
// closure-converted "$capture_..." cell initialized from this) that are safe
// to treat as the instance receiver for state-field reconciliation.
func arkuiStateMethodReceivers(m *abc.Method, stmts []Stmt, className string) map[string]bool {
	out := map[string]bool{"this": true}
	if m == nil {
		return out
	}
	if isStaticInitializerMethod(m) {
		n := 0
		if m.Code != nil {
			n = int(m.Code.NumArgs)
		}
		for i := range n {
			out[argVarName(i)] = true
		}
		if className != "" {
			out[className] = true
		}
	}
	for changed := true; changed; {
		changed = false
		for _, s := range stmts {
			var name string
			var value Expr
			switch x := s.(type) {
			case *Let:
				name, value = x.Name, x.Value
			case *Assign:
				if v, ok := x.Target.(*Var); ok && v != nil {
					name, value = v.Name, x.Value
				}
			}
			if name == "" || name == "this" || out[name] {
				continue
			}
			v, ok := value.(*Var)
			if !ok || v == nil || !out[v.Name] {
				continue
			}
			out[name] = true
			changed = true
		}
	}
	return out
}

func (sp *arkuiStatePlan) reconciledBacking(name string) bool {
	if sp == nil {
		return false
	}
	b := sp.byBacking[name]
	return b != nil && b.reconcile && b.backing != b.field
}

func (sp *arkuiStatePlan) skipBackingField(name string) bool {
	return sp.reconciledBacking(name)
}

func (sp *arkuiStatePlan) applyFields(plan *classFieldPlan) {
	if sp == nil || plan == nil {
		return
	}
	for _, b := range sp.bindings {
		if b == nil || !b.reconcile || b.field == "" || b.decor == "" {
			continue
		}
		decor := arkuiStateBindingDecor(b)
		flags := uint32(0)
		if b.static {
			flags = accessStatic
		}
		fl := plan.add(b.field, b.typ, flags)
		if fl == nil {
			continue
		}
		if b.hasInit && !fl.hasInit {
			plan.setInit(fl, b.initText, b.typ)
		}
		if !arkuiFieldHasDecor(fl, decor) {
			fl.decors = appendUniqueString(fl.decors, decor)
		}
	}
}

func arkuiFieldHasDecor(fl *classField, decor string) bool {
	if fl == nil || decor == "" {
		return false
	}
	return slices.Contains(fl.decors, decor)
}

func (sp *arkuiStatePlan) pruneBackingFields(plan *classFieldPlan) {
	if sp == nil || plan == nil {
		return
	}
	for name := range sp.safeByBacking {
		b := sp.safeByBacking[name]
		if b == nil || b.backing == b.field {
			continue
		}
		plan.remove(name)
	}
}

func arkuiStateDecorForRuntimeType(name string) string {
	switch name {
	case "ObservedPropertySimplePU", "ObservedPropertyObjectPU", "ObservedPropertyPU":
		return "@State"
	case "SynchedPropertyNesedObjectPU":
		return "@ObjectLink"
	}
	if strings.HasPrefix(name, "SynchedProperty") {
		switch {
		case strings.HasSuffix(name, "OneWayPU"):
			return "@Prop"
		case strings.HasSuffix(name, "TwoWayPU"):
			return "@Link"
		}
	}
	return ""
}

func arkuiStateDecorUsesInit(decor string) bool {
	switch decor {
	case "@State", "@Provide", "@StorageLink", "@StorageProp", "@LocalStorageLink", "@LocalStorageProp":
		return true
	}
	return false
}

func arkuiStateBindingDecor(b *arkuiStateBinding) string {
	if b == nil || b.decor == "" {
		return ""
	}
	key, text := b.decorKey, b.decorText
	if b.decor == "@Provide" && len(b.provideArgs) > 0 {
		key, text = "", ""
		for _, arg := range b.provideArgs {
			if arg.key != "" && arg.key != b.field && arg.text != "" {
				key, text = arg.key, arg.text
				break
			}
		}
	}
	if text != "" && (b.decorAlwaysArg || (key != "" && key != b.field)) {
		return b.decor + "(" + text + ")"
	}
	return b.decor
}

type arkuiStateFactory struct {
	runtimeType    string
	decor          string
	sourceName     string
	decorKey       string
	decorText      string
	decorAlwaysArg bool
	initExpr       Expr
}

func parseArkuiStateFactoryValue(e Expr, receiverAllowed func(string) bool) (arkuiStateFactory, bool) {
	if nw, ok := e.(*New); ok && nw != nil {
		callee, ok := nw.Callee.(*Var)
		if !ok || callee == nil {
			return arkuiStateFactory{}, false
		}
		decor := arkuiStateDecorForRuntimeType(callee.Name)
		if decor == "" || len(nw.Args) == 0 {
			return arkuiStateFactory{}, false
		}
		// Compiler state factories receive (initialValue, receiver, "fieldName").
		// Requiring a receiver argument keeps ordinary user construction of the
		// runtime class out of decorator recovery.
		if len(nw.Args) < 2 {
			return arkuiStateFactory{}, false
		}
		recv, ok := nw.Args[1].(*Var)
		if !ok || recv == nil || !receiverAllowed(recv.Name) {
			return arkuiStateFactory{}, false
		}
		sourceName := ""
		if len(nw.Args) >= 3 {
			if name, ok := stringConstText(nw.Args[2]); ok {
				sourceName = name
			}
		}
		return arkuiStateFactory{
			runtimeType: callee.Name,
			decor:       decor,
			sourceName:  sourceName,
			initExpr:    nw.Args[0],
		}, true
	}
	call, ok := e.(*Call)
	if !ok || call == nil {
		return arkuiStateFactory{}, false
	}
	callee, ok := call.Callee.(*Prop)
	if !ok || callee == nil {
		return arkuiStateFactory{}, false
	}
	recv, ok := callee.Obj.(*Var)
	if !ok || recv == nil || !receiverAllowed(recv.Name) {
		return arkuiStateFactory{}, false
	}
	switch callee.Name {
	case "initializeConsume":
		if len(call.Args) < 1 {
			return arkuiStateFactory{}, false
		}
		key, ok := stringConstText(call.Args[0])
		if !ok || key == "" {
			return arkuiStateFactory{}, false
		}
		sourceName := ""
		if len(call.Args) >= 2 {
			if name, ok := stringConstText(call.Args[1]); ok {
				sourceName = name
			}
		}
		return arkuiStateFactory{
			runtimeType: "initializeConsume",
			decor:       "@Consume",
			sourceName:  sourceName,
			decorKey:    key,
			decorText:   exprString(call.Args[0]),
		}, true
	case "createStorageLink", "createStorageProp", "createLocalStorageLink", "createLocalStorageProp":
		if len(call.Args) < 3 {
			return arkuiStateFactory{}, false
		}
		decor := ""
		switch callee.Name {
		case "createStorageLink":
			decor = "@StorageLink"
		case "createStorageProp":
			decor = "@StorageProp"
		case "createLocalStorageLink":
			decor = "@LocalStorageLink"
		case "createLocalStorageProp":
			decor = "@LocalStorageProp"
		}
		key, keyText, ok := arkuiStateDecorKeyText(call.Args[0])
		if !ok || keyText == "" {
			return arkuiStateFactory{}, false
		}
		sourceName := ""
		if name, ok := stringConstText(call.Args[2]); ok {
			sourceName = name
		}
		return arkuiStateFactory{
			runtimeType:    callee.Name,
			decor:          decor,
			sourceName:     sourceName,
			decorKey:       key,
			decorText:      keyText,
			decorAlwaysArg: true,
			initExpr:       call.Args[1],
		}, true
	}
	return arkuiStateFactory{}, false
}

func arkuiStateDecorKeyText(e Expr) (key, text string, ok bool) {
	switch x := e.(type) {
	case *Const:
		if x == nil {
			return "", "", false
		}
		text = exprString(x)
		if text == "" || strings.ContainsAny(text, "\n\r;") {
			return "", "", false
		}
		key, _ = stringConstText(x)
		return key, text, true
	case *Var:
		if x == nil || !validIdent(x.Name) {
			return "", "", false
		}
		return x.Name, x.Name, true
	case *Prop:
		if x == nil || !validIdent(x.Name) {
			return "", "", false
		}
		switch x.Obj.(type) {
		case *Var, *Prop:
			inner, innerText, ok := arkuiStateDecorKeyText(x.Obj)
			if !ok {
				return "", "", false
			}
			return inner + "." + x.Name, innerText + "." + x.Name, true
		}
	}
	return "", "", false
}

func parseArkuiStateProvidedVarCall(e Expr, receiverAllowed func(string) bool) (key, keyText, backing string, ok bool) {
	call, isCall := e.(*Call)
	if !isCall || call == nil || len(call.Args) < 2 {
		return "", "", "", false
	}
	callee, isProp := call.Callee.(*Prop)
	if !isProp || callee == nil || callee.Name != "addProvidedVar" {
		return "", "", "", false
	}
	recv, isVar := callee.Obj.(*Var)
	if !isVar || recv == nil || !receiverAllowed(recv.Name) {
		return "", "", "", false
	}
	key, ok = stringConstText(call.Args[0])
	if !ok || key == "" {
		return "", "", "", false
	}
	prop, isProp := call.Args[1].(*Prop)
	if !isProp || prop == nil || !validIdent(prop.Name) {
		return "", "", "", false
	}
	propRecv, isVar := prop.Obj.(*Var)
	if !isVar || propRecv == nil || !receiverAllowed(propRecv.Name) {
		return "", "", "", false
	}
	return key, exprString(call.Args[0]), prop.Name, true
}

type arkuiStateMethodView struct {
	m     *abc.Method
	stmts []Stmt
	w     bodyRewrite
	e     *methodEntry
}

// buildArkuiStatePlan discovers compiler-emitted V1 state variables and pure
// state accessors/lifecycle methods for c. Discovery reads the base normalized
// method view so it can be repeated without depending on earlier rewrites.
func buildArkuiStatePlan(f *abc.File, c *abc.Class, cache *methodCache, names methodNames) *arkuiStatePlan {
	plan := newArkuiStatePlan(c)
	if c == nil || cache == nil {
		return plan
	}
	if len(names.byPtr) == 0 {
		names = classMethodNamesCached(f, c)
	}
	views := map[*abc.Method]*arkuiStateMethodView{}
	var order []*abc.Method
	for _, m := range c.Methods {
		if m == nil {
			continue
		}
		e := cache.get(f, m)
		if e == nil || e.err != nil || e.res == nil {
			continue
		}
		w := cachedBodyRewrite(m, e)
		stmts := normalizeMethodStmtsBase(f, m, cache, e, w)
		views[m] = &arkuiStateMethodView{m: m, stmts: stmts, w: w, e: e}
		plan.receivers[m] = arkuiStateMethodReceivers(m, stmts, plan.className)
		order = append(order, m)
	}

	// Phase 1: state factory assignments in constructors and static
	// initializers. A compiler state field is initialized as
	// `this.__x = new RuntimeState(init, this, "x")` (or a mangled backing
	// name). Unknown runtime types are left untouched.
	for _, m := range order {
		ctorLike := arkuiStateConstructorLike(m) || isStaticInitializerMethod(m)
		if !ctorLike {
			continue
		}
		v := views[m]
		for _, s := range v.stmts {
			a, ok := s.(*Assign)
			if !ok || a == nil {
				continue
			}
			target, ok := a.Target.(*Prop)
			if !ok || target == nil || !validIdent(target.Name) {
				continue
			}
			recvName, ok := arkuiReceiverVarName(target.Obj)
			if !ok || !plan.receiverAllowedFor(m, recvName) {
				continue
			}
			recvAllowed := func(name string) bool { return plan.receiverAllowedFor(m, name) }
			factory, ok := parseArkuiStateFactoryValue(a.Value, recvAllowed)
			if !ok {
				continue
			}
			backing := target.Name
			field := ""
			if validClassFieldName(factory.sourceName) {
				field = factory.sourceName
			}
			if field == "" && strings.HasPrefix(backing, "__") {
				cand := strings.TrimPrefix(backing, "__")
				if validClassFieldName(cand) {
					field = cand
				}
			}
			if field == "" {
				continue
			}
			if existing := plan.byBacking[backing]; existing != nil {
				if existing.decor != factory.decor || existing.runtimeType != factory.runtimeType || existing.field != field {
					// Conflicting evidence for one backing name: fail closed.
					existing.runtimeType = ""
				}
				if existing.owner == nil {
					existing.owner = map[*abc.Method]bool{}
				}
				existing.owner[m] = true
				continue
			}
			b := &arkuiStateBinding{
				backing:        backing,
				field:          field,
				decor:          factory.decor,
				decorKey:       factory.decorKey,
				decorText:      factory.decorText,
				decorAlwaysArg: factory.decorAlwaysArg,
				runtimeType:    factory.runtimeType,
				typ:            "any",
				initExpr:       factory.initExpr,
				static:         isStaticInitializerMethod(m),
				owner:          map[*abc.Method]bool{m: true},
			}
			plan.byBacking[backing] = b
			plan.bindings = append(plan.bindings, b)
		}
	}
	// Provided variables are declared with @Provide; the compiler registers
	// them through addProvidedVar after the state factory assignment. The
	// registration itself is compiler scaffolding once the decorator is
	// recovered.
	for _, m := range order {
		if !(arkuiStateConstructorLike(m) || isStaticInitializerMethod(m)) {
			continue
		}
		v := views[m]
		recvAllowed := func(name string) bool { return plan.receiverAllowedFor(m, name) }
		for _, s := range v.stmts {
			es, ok := s.(*ExprStmt)
			if !ok || es == nil {
				continue
			}
			key, keyText, backing, ok := parseArkuiStateProvidedVarCall(es.Value, recvAllowed)
			if !ok {
				continue
			}
			b := plan.byBacking[backing]
			if b == nil {
				continue
			}
			if b.decor == "@State" {
				b.decor = "@Provide"
			}
			if b.decor == "@Provide" {
				b.provideArgs = append(b.provideArgs, arkuiStateDecorArg{key: key, text: keyText})
			}
		}
	}
	// Phase 2: pure compiler accessor pair detection. Getter bodies return
	// `this.__x.get()`; setter bodies assign `this.__x.set(arg)`.
	accessors := map[string]*arkuiStateAccessorPair{}
	for _, m := range order {
		if isStaticInitializerMethod(m) {
			continue
		}
		v := views[m]
		backing, kind, ok := arkuiStateAccessorKind(m, v.stmts, v.w)
		if !ok {
			continue
		}
		if plan.byBacking[backing] == nil {
			continue
		}
		name := names.byPtr[m]
		if name == "" {
			continue
		}
		ap := accessors[backing]
		if ap == nil {
			ap = &arkuiStateAccessorPair{}
			accessors[backing] = ap
		}
		switch kind {
		case "get":
			if ap.getter == nil {
				ap.getter = m
				ap.getterName = name
			} else if ap.getterName != name {
				ap.getter = nil
				ap.getterName = ""
			}
		case "set":
			if ap.setter == nil {
				ap.setter = m
				ap.setterName = name
			}
		}
	}
	for _, b := range plan.bindings {
		if b.runtimeType == "" {
			continue
		}
		ap := accessors[b.backing]
		field, paired := arkuiStateAccessorFieldName(ap)
		if field != "" {
			// Prefer the accessor name: it matches source-level property reads
			// emitted elsewhere in minified modules, while the third factory
			// argument may retain a longer unminified runtime label.
			b.field = field
		}
		if paired && ap != nil && ap.getter != nil && ap.setter != nil {
			plan.skip[ap.getter] = true
			plan.skip[ap.setter] = true
		}
	}

	// Phase 3: infer field initializers/types and pure compiler lifecycle
	// methods.
	arkui := arkuiClassInfoFor(f, c)
	isArkui := arkui.Component || arkui.Struct || len(plan.bindings) > 0
	for _, m := range order {
		if isStaticInitializerMethod(m) {
			continue
		}
		if plan.skip[m] {
			continue
		}
		name := names.byPtr[m]
		if name == "" {
			continue
		}
		kind := arkuiLifecycleKind(name)
		if kind == "" {
			continue
		}
		v := views[m]
		if arkuiLifecycleIsPure(kind, m, v.stmts, v.w, plan, isArkui) {
			plan.skip[m] = true
		}
	}

	for _, b := range plan.bindings {
		if b.runtimeType == "" {
			continue
		}
		if arkuiStateDecorUsesInit(b.decor) && b.initExpr != nil {
			if owner := viewsForBindingOwner(views, b); owner != nil {
				locals := arkuiStateMethodLocals(owner)
				if text, typ, ok := arkuiStateInitializer(f, c, owner.m, cache, names, locals, b.initExpr); ok {
					b.initText = text
					b.hasInit = true
					if typ != "" && typ != "any" {
						b.typ = typ
					}
				}
				if b.typ == "" || b.typ == "any" {
					if typ := fieldTypeForValue(b.initExpr); typ != "" && typ != "any" {
						b.typ = typ
					}
				}
			}
		} else if b.initExpr != nil && (b.typ == "" || b.typ == "any") {
			if typ := fieldTypeForValue(b.initExpr); typ != "" && typ != "any" {
				b.typ = typ
			}
		}
		if ap := accessors[b.backing]; ap != nil && ap.setter != nil {
			if typ := arkuiSetterParamType(f, ap.setter, cache); typ != "" {
				b.typ = typ
			}
		}
	}

	// Phase 4: every reference from a rendered method must be a recognized
	// factory initialization, `.get()`, `.set(v)`, or `.reset(v)`. A binding
	// with any other use stays unreconciled so runtime backing semantics are
	// preserved and no user logic is silently dropped.
	scan := &arkuiStateScan{plan: plan, unsafe: map[string]bool{}}
	for _, m := range order {
		if plan.skip[m] {
			continue
		}
		if isStaticInitializerMethod(m) {
			// Static initializers are analyzed for field declarations and never
			// emitted as methods; they cannot make a binding unsafe.
			continue
		}
		v := views[m]
		ctorLike := arkuiStateConstructorLike(m)
		scan.method = m
		scan.ctorLike = ctorLike
		scan.scanStmts(v.stmts, true)
	}
	for _, b := range plan.bindings {
		if b.runtimeType == "" || scan.unsafe[b.backing] {
			b.reconcile = false
			continue
		}
		b.reconcile = true
		plan.safeByBacking[b.backing] = b
	}
	// Accessors for bindings that could not be reconciled stay rendered.
	for _, b := range plan.bindings {
		if b.reconcile {
			continue
		}
		ap := accessors[b.backing]
		if ap == nil {
			continue
		}
		delete(plan.skip, ap.getter)
		delete(plan.skip, ap.setter)
	}
	if len(plan.bindings) > 0 || len(plan.skip) > 0 {
		reg := arkuiStateRegistry(cache)
		for _, m := range order {
			if m == nil {
				continue
			}
			reg.store(m, plan)
			if v := views[m]; v != nil && v.e != nil {
				v.e.invalidateNormalized()
			}
		}
	}
	return plan
}

func viewsForBindingOwner(views map[*abc.Method]*arkuiStateMethodView, b *arkuiStateBinding) *arkuiStateMethodView {
	if b == nil {
		return nil
	}
	for m := range b.owner {
		if v := views[m]; v != nil {
			return v
		}
	}
	return nil
}

func arkuiReceiverVarName(e Expr) (string, bool) {
	v, ok := e.(*Var)
	if !ok || v == nil || v.Name == "" {
		return "", false
	}
	return v.Name, true
}

func arkuiStateReceiverAllowed(name string, m *abc.Method, className string) bool {
	if name == "this" {
		return true
	}
	if isStaticInitializerMethod(m) {
		return isArgVarName(name) || name == className
	}
	return false
}

type arkuiStateAccessorPair struct {
	getter     *abc.Method
	setter     *abc.Method
	getterName string
	setterName string
}

// arkuiStateAccessorFieldName derives the source-level field name from a
// compiler getter/setter pair. Either name may carry the numeric collision
// suffix; prefer the unsuffixed base when the two agree apart from that suffix.
func arkuiStateAccessorFieldName(ap *arkuiStateAccessorPair) (string, bool) {
	if ap == nil {
		return "", false
	}
	getterOK := validClassFieldName(ap.getterName)
	setterOK := validClassFieldName(ap.setterName)
	if getterOK && ap.setterName != "" && arkuiStateSetterNameMatches(ap.setterName, ap.getterName) {
		return ap.getterName, ap.getter != nil && ap.setter != nil
	}
	if setterOK && ap.getterName != "" && arkuiStateSetterNameMatches(ap.getterName, ap.setterName) {
		return ap.setterName, ap.getter != nil && ap.setter != nil
	}
	if getterOK {
		return ap.getterName, false
	}
	if setterOK {
		return ap.setterName, false
	}
	return "", false
}

func arkuiStateSetterNameMatches(setterName, field string) bool {
	if setterName == field {
		return true
	}
	if !strings.HasPrefix(setterName, field+"_") {
		return false
	}
	suffix := setterName[len(field)+1:]
	if suffix == "" {
		return false
	}
	for i := range len(suffix) {
		if suffix[i] < '0' || suffix[i] > '9' {
			return false
		}
	}
	return true
}

func stripCommentsAndTrivialReturn(stmts []Stmt) []Stmt {
	out := make([]Stmt, 0, len(stmts))
	for _, s := range stmts {
		switch x := s.(type) {
		case *Comment:
			continue
		case *Return:
			if x == nil || moduleTrivialDefaultReturn(x.Value) {
				continue
			}
		}
		out = append(out, s)
	}
	return out
}

// arkuiStateAccessorKind recognizes a pure generated state getter or setter.
func arkuiStateAccessorKind(m *abc.Method, stmts []Stmt, w bodyRewrite) (backing, kind string, ok bool) {
	params := arkuiMethodParamNames(m, w)
	sub := stripCommentsAndTrivialReturn(stmts)
	if len(sub) != 1 {
		// A setter body ends with `return;`, so the trivial return above is
		// ignored; a getter's `return expr` remains the single statement.
		// Re-check a two-statement getter/setter shape only if needed.
	}
	// getter: return this.<backing>.get();
	if len(sub) == 1 {
		if ret, isRet := sub[0].(*Return); isRet {
			if call, isCall := ret.Value.(*Call); isCall && len(call.Args) == 0 {
				backing, ok := arkuiStateBackingFromCall(call, "get")
				if ok {
					return backing, "get", true
				}
			}
		}
	}
	// setter: this.<backing>.set(param); optionally followed by return;
	for i, s := range stmts {
		if _, isComment := s.(*Comment); isComment {
			continue
		}
		es, isExpr := s.(*ExprStmt)
		if !isExpr {
			return "", "", false
		}
		call, isCall := es.Value.(*Call)
		if !isCall || len(call.Args) != 1 {
			return "", "", false
		}
		backing, ok := arkuiStateBackingFromCall(call, "set")
		if !ok {
			return "", "", false
		}
		argVar, isVar := call.Args[0].(*Var)
		if !isVar || !arkuiParamArgName(argVar, params) {
			return "", "", false
		}
		for _, rest := range stmts[i+1:] {
			switch x := rest.(type) {
			case *Comment:
				continue
			case *Return:
				if !moduleTrivialDefaultReturn(x.Value) {
					return "", "", false
				}
			default:
				return "", "", false
			}
		}
		return backing, "set", true
	}
	return "", "", false
}

func arkuiStateBackingFromCall(call *Call, method string) (string, bool) {
	if call == nil {
		return "", false
	}
	callee, ok := call.Callee.(*Prop)
	if !ok || callee == nil || callee.Name != method {
		return "", false
	}
	inner, ok := callee.Obj.(*Prop)
	if !ok || inner == nil {
		return "", false
	}
	recv, ok := inner.Obj.(*Var)
	if !ok || recv == nil || recv.Name != "this" {
		return "", false
	}
	if inner.Name == "" || !validIdent(inner.Name) {
		return "", false
	}
	return inner.Name, true
}

func arkuiStateMethodLocals(v *arkuiStateMethodView) map[string]bool {
	locals := map[string]bool{}
	if v == nil {
		return locals
	}
	forEachStmt(v.stmts, func(s Stmt) {
		switch x := s.(type) {
		case *Let:
			if x.Name != "" {
				locals[x.Name] = true
			}
		case *ForOf:
			if x.Decl != "" {
				locals[x.Decl] = true
			}
		case *Try:
			for _, c := range x.Catches {
				if c.Param != "" {
					locals[c.Param] = true
				}
			}
		}
	})
	for name := range arkuiMethodParamNames(v.m, v.w) {
		locals[name] = true
	}
	return locals
}

func arkuiMethodParamNames(m *abc.Method, w bodyRewrite) map[string]bool {
	params := map[string]bool{}
	for _, p := range w.params {
		if p.name != "" {
			params[p.name] = true
		}
	}
	if m == nil || m.Code == nil {
		return params
	}
	n := int(m.Code.NumArgs)
	for i := range n {
		raw := argVarName(i)
		name := raw
		if renamed, ok := w.renames[raw]; ok {
			name = renamed
		}
		if name != "" && name != "this" {
			params[name] = true
		}
	}
	return params
}

func arkuiStateInitializer(f *abc.File, c *abc.Class, m *abc.Method, cache *methodCache, names methodNames, locals map[string]bool, value Expr) (string, string, bool) {
	if value == nil {
		return "", "", false
	}
	if text, typ, _, ok := constructorFieldInitExpr(f, c, m, cache, names, locals, value); ok {
		return text, typ, true
	}
	if arkuiStateSafeNewExpr(value, locals) {
		return exprString(value), fieldTypeForValue(value), true
	}
	return "", "", false
}

func arkuiStateSafeNewExpr(e Expr, locals map[string]bool) bool {
	nw, ok := e.(*New)
	if !ok || nw == nil {
		return false
	}
	callee, ok := nw.Callee.(*Var)
	if !ok || callee == nil || !validIdent(callee.Name) {
		return false
	}
	if strings.HasPrefix(callee.Name, "$") || locals[callee.Name] || isArgVarName(callee.Name) || isSyntheticArgName(callee.Name) {
		return false
	}
	for _, arg := range nw.Args {
		if !safeFieldInitExpr(arg, locals) && !arkuiStateSafeNewExpr(arg, locals) {
			return false
		}
	}
	return true
}

func arkuiSetterParamType(f *abc.File, m *abc.Method, cache *methodCache) string {
	if m == nil || cache == nil || m.Code == nil {
		return ""
	}
	e := cache.get(f, m)
	if e == nil || e.res == nil {
		return ""
	}
	mt := methodTypesForEntry(f, m, e)
	w := cachedBodyRewrite(m, e)
	n := int(m.Code.NumArgs)
	hidden := hiddenArgCount(m, n)
	if hidden < 0 || hidden > n {
		hidden = 0
	}
	for i := hidden; i < n; i++ {
		if i == w.skipArg {
			continue
		}
		if i < len(mt.Params) {
			if typ := cleanFieldType(mt.Params[i]); typ != "any" && typ != "" {
				return typ
			}
		}
		raw := argVarName(i)
		name := raw
		if renamed, ok := w.renames[raw]; ok {
			name = renamed
		}
		if typ := cleanFieldType(mt.Types[raw]); typ != "any" && typ != "" {
			return typ
		}
		if typ := cleanFieldType(mt.Types[name]); typ != "any" && typ != "" {
			return typ
		}
		if e.res.DeclTypes != nil {
			if typ := cleanFieldType(e.res.DeclTypes[name]); typ != "any" && typ != "" {
				return typ
			}
		}
		return ""
	}
	return ""
}

func arkuiLifecycleKind(name string) string {
	if name == "" {
		return ""
	}
	if strings.Contains(name, "__resetStateVarsOnReuse__Internal") {
		return "__resetStateVarsOnReuse__Internal"
	}
	base := name
	if i := strings.LastIndexByte(name, '_'); i > 0 && i+1 < len(name) {
		allDigits := true
		for j := i + 1; j < len(name); j++ {
			if name[j] < '0' || name[j] > '9' {
				allDigits = false
				break
			}
		}
		if allDigits {
			base = name[:i]
		}
	}
	switch base {
	case "updateStateVars", "aboutToBeDeleted", "purgeVariableDependenciesOnElmtId", "setInitiallyProvidedValue", "updateRecycleElmtId":
		return base
	}
	return ""
}

func arkuiLifecycleIsPure(kind string, m *abc.Method, stmts []Stmt, w bodyRewrite, plan *arkuiStatePlan, isArkui bool) bool {
	sub := stripCommentsAndTrivialReturn(stmts)
	if len(sub) == 0 {
		return isArkui
	}
	params := arkuiMethodParamNames(m, w)
	switch kind {
	case "updateStateVars":
		return arkuiUpdateStateVarsPure(sub, params, plan)
	case "purgeVariableDependenciesOnElmtId":
		return arkuiPurgeDependenciesPure(sub, params, plan)
	case "aboutToBeDeleted":
		return arkuiAboutToBeDeletedPure(sub, plan)
	case "setInitiallyProvidedValue":
		return arkuiSetInitiallyProvidedValuePure(sub, params, plan)
	case "updateRecycleElmtId":
		return arkuiUpdateRecycleElmtIdPure(sub, params, plan)
	case "__resetStateVarsOnReuse__Internal":
		return arkuiResetStateVarsInternalPure(sub, params, plan)
	}
	return false
}

func arkuiUpdateRecycleElmtIdPure(sub []Stmt, params map[string]bool, plan *arkuiStatePlan) bool {
	for _, s := range sub {
		b, call, ok := arkuiCallOnStateBacking(s, "updateElmtId", plan)
		if !ok || b == nil || len(call.Args) != 2 {
			return false
		}
		for _, arg := range call.Args {
			if !arkuiParamArgName(arg, params) {
				return false
			}
		}
	}
	return true
}

func arkuiStateBindingProp(e Expr, plan *arkuiStatePlan) (*arkuiStateBinding, bool) {
	prop, ok := e.(*Prop)
	if !ok || prop == nil {
		return nil, false
	}
	recv, ok := prop.Obj.(*Var)
	if !ok || recv == nil || recv.Name != "this" {
		return nil, false
	}
	if plan != nil {
		if b := plan.byBacking[prop.Name]; b != nil {
			return b, true
		}
	}
	if strings.HasPrefix(prop.Name, "__") {
		return &arkuiStateBinding{backing: prop.Name}, true
	}
	return nil, false
}

func arkuiParamArgName(e Expr, params map[string]bool) bool {
	v, ok := e.(*Var)
	if !ok || v == nil || v.Name == "" || v.Name == "this" {
		return false
	}
	if params != nil && params[v.Name] {
		return true
	}
	return isArgVarName(v.Name) || isSyntheticArgName(v.Name)
}

func arkuiCallOnStateBacking(s Stmt, method string, plan *arkuiStatePlan) (*arkuiStateBinding, *Call, bool) {
	es, ok := s.(*ExprStmt)
	if !ok || es == nil {
		return nil, nil, false
	}
	call, ok := es.Value.(*Call)
	if !ok || call == nil {
		return nil, nil, false
	}
	callee, ok := call.Callee.(*Prop)
	if !ok || callee == nil || callee.Name != method {
		return nil, nil, false
	}
	inner, ok := callee.Obj.(*Prop)
	if !ok || inner == nil {
		return nil, nil, false
	}
	recv, ok := inner.Obj.(*Var)
	if !ok || recv == nil || recv.Name != "this" {
		return nil, nil, false
	}
	b, ok := arkuiStateBindingProp(inner, plan)
	if !ok {
		return nil, nil, false
	}
	return b, call, true
}

func arkuiUpdateStateVarsPure(sub []Stmt, params map[string]bool, plan *arkuiStatePlan) bool {
	for _, s := range sub {
		b, call, ok := arkuiCallOnStateBacking(s, "reset", plan)
		if !ok || b == nil || len(call.Args) != 1 {
			return false
		}
		arg, ok := call.Args[0].(*Prop)
		if !ok || arg == nil || !validIdent(arg.Name) || !arkuiParamArgName(arg.Obj, params) {
			return false
		}
	}
	return true
}

func arkuiPurgeDependenciesPure(sub []Stmt, params map[string]bool, plan *arkuiStatePlan) bool {
	for _, s := range sub {
		b, call, ok := arkuiCallOnStateBacking(s, "purgeDependencyOnElmtId", plan)
		if !ok || b == nil || len(call.Args) != 1 {
			return false
		}
		if !arkuiParamArgName(call.Args[0], params) {
			return false
		}
	}
	return true
}

func arkuiAboutToBeDeletedPure(sub []Stmt, plan *arkuiStatePlan) bool {
	hasBody := false
	for _, s := range sub {
		if b, call, ok := arkuiCallOnStateBacking(s, "aboutToBeDeleted", plan); ok && b != nil && len(call.Args) == 0 {
			hasBody = true
			continue
		}
		es, ok := s.(*ExprStmt)
		if !ok || es == nil {
			return false
		}
		if arkuiIsSubscriberDeleteCall(es.Value) || arkuiIsThisNoArgCall(es.Value, "aboutToBeDeletedInternal") {
			hasBody = true
			continue
		}
		return false
	}
	return hasBody
}

func arkuiIsSubscriberDeleteCall(e Expr) bool {
	call, ok := e.(*Call)
	if !ok || call == nil || len(call.Args) != 1 {
		return false
	}
	callee, ok := call.Callee.(*Prop)
	if !ok || callee == nil || callee.Name != "delete" {
		return false
	}
	getCall, ok := callee.Obj.(*Call)
	if !ok || getCall == nil || len(getCall.Args) != 0 {
		return false
	}
	getProp, ok := getCall.Callee.(*Prop)
	if !ok || getProp == nil || getProp.Name != "Get" {
		return false
	}
	base, ok := getProp.Obj.(*Var)
	if !ok || base == nil || base.Name != "SubscriberManager" {
		return false
	}
	argCall, ok := call.Args[0].(*Call)
	if !ok || argCall == nil || len(argCall.Args) != 0 {
		return false
	}
	argProp, ok := argCall.Callee.(*Prop)
	if !ok || argProp == nil || argProp.Name != "id__" {
		return false
	}
	recv, ok := argProp.Obj.(*Var)
	return ok && recv != nil && recv.Name == "this"
}

func arkuiIsThisNoArgCall(e Expr, name string) bool {
	call, ok := e.(*Call)
	if !ok || call == nil || len(call.Args) != 0 {
		return false
	}
	prop, ok := call.Callee.(*Prop)
	if !ok || prop == nil || prop.Name != name {
		return false
	}
	recv, ok := prop.Obj.(*Var)
	return ok && recv != nil && recv.Name == "this"
}

func arkuiSetInitiallyProvidedValuePure(sub []Stmt, params map[string]bool, plan *arkuiStatePlan) bool {
	for _, s := range sub {
		ifStmt, ok := s.(*If)
		if !ok || ifStmt == nil || len(ifStmt.Else) != 0 {
			return false
		}
		param, field, defined, ok := arkuiInitiallyProvidedCond(ifStmt.Cond, params)
		if !ok || field == "" {
			return false
		}
		then := stripCommentsAndTrivialReturn(ifStmt.Then)
		if len(then) != 1 {
			return false
		}
		if defined {
			a, ok := then[0].(*Assign)
			if !ok || a == nil {
				return false
			}
			target, ok := a.Target.(*Prop)
			if !ok || target == nil || target.Name != field {
				return false
			}
			recv, ok := target.Obj.(*Var)
			if !ok || recv == nil || recv.Name != "this" {
				return false
			}
			rhs, ok := a.Value.(*Prop)
			if !ok || rhs == nil || rhs.Name != field {
				return false
			}
			arg, ok := rhs.Obj.(*Var)
			if !ok || arg == nil || arg.Name != param {
				return false
			}
			continue
		}
		// Default branch: if (arg0.x === undefined) this.__x.set(default)
		es, ok := then[0].(*ExprStmt)
		if !ok || es == nil {
			return false
		}
		call, ok := es.Value.(*Call)
		if !ok || call == nil || len(call.Args) != 1 {
			return false
		}
		callee, ok := call.Callee.(*Prop)
		if !ok || callee == nil || callee.Name != "set" {
			return false
		}
		inner, ok := callee.Obj.(*Prop)
		if !ok || inner == nil {
			return false
		}
		recv, ok := inner.Obj.(*Var)
		if !ok || recv == nil || recv.Name != "this" {
			return false
		}
		b := plan.byBacking[inner.Name]
		if b == nil || b.field != field {
			return false
		}
		// The default value must be a simple self-contained expression; if it
		// references the parameter object it is not a compiler literal default.
		if arkuiExprUsesParam(call.Args[0], param) {
			return false
		}
	}
	return true
}

func arkuiInitiallyProvidedCond(e Expr, params map[string]bool) (param, field string, defined, ok bool) {
	bin, ok := e.(*Bin)
	if !ok || bin == nil {
		return "", "", false, false
	}
	if bin.Op != "!==" && bin.Op != "===" {
		return "", "", false, false
	}
	prop, ok := bin.L.(*Prop)
	if !ok || prop == nil || !validIdent(prop.Name) {
		return "", "", false, false
	}
	arg, ok := prop.Obj.(*Var)
	if !ok || arg == nil || !arkuiParamArgName(arg, params) {
		return "", "", false, false
	}
	if !arkuiIsUndefinedExpr(bin.R) {
		return "", "", false, false
	}
	return arg.Name, prop.Name, bin.Op == "!==", true
}

func arkuiIsUndefinedExpr(e Expr) bool {
	switch x := e.(type) {
	case *Const:
		return x != nil && strings.TrimSpace(x.Text) == "undefined"
	case *Var:
		return x != nil && x.Name == "undefined"
	}
	return false
}

func arkuiExprUsesParam(e Expr, param string) bool {
	found := false
	walkBody([]Stmt{&ExprStmt{Value: e}}, func(ex Expr) {
		if v, ok := ex.(*Var); ok && v.Name == param {
			found = true
		}
	}, nil)
	return found
}

func arkuiResetStateVarsInternalPure(sub []Stmt, params map[string]bool, plan *arkuiStatePlan) bool {
	for _, s := range sub {
		if b, call, ok := arkuiCallOnStateBacking(s, "reset", plan); ok && b != nil && len(call.Args) == 1 {
			continue
		}
		if b, call, ok := arkuiCallOnStateBacking(s, "set", plan); ok && b != nil && len(call.Args) == 1 {
			continue
		}
		es, ok := s.(*ExprStmt)
		if !ok || es == nil {
			return false
		}
		call, ok := es.Value.(*Call)
		if !ok || call == nil || len(call.Args) != 1 {
			return false
		}
		prop, ok := call.Callee.(*Prop)
		if !ok || prop == nil || prop.Name != "resetStateVarsOnReuse" {
			return false
		}
		recv, ok := prop.Obj.(*Var)
		if !ok || recv == nil || recv.Name != "this" {
			return false
		}
		if !arkuiParamArgName(call.Args[0], params) {
			return false
		}
	}
	return true
}

// arkuiStateScan validates all references of a candidate binding from rendered
// methods and records any use that cannot be safely rewritten.
type arkuiStateScan struct {
	plan     *arkuiStatePlan
	method   *abc.Method
	ctorLike bool
	unsafe   map[string]bool
}

func (s *arkuiStateScan) markUnsafe(b *arkuiStateBinding) {
	if b != nil {
		s.unsafe[b.backing] = true
	}
}

func (s *arkuiStateScan) scanStmts(stmts []Stmt, top bool) {
	for _, st := range stmts {
		if st == nil {
			continue
		}
		switch x := st.(type) {
		case *Assign:
			if top && s.ctorLike {
				if b, _, ok := s.matchFactoryAssign(x); ok && b != nil {
					s.scanExpr(x.Value)
					continue
				}
			}
			s.scanExpr(x.Target)
			s.scanExpr(x.Value)
		case *ExprStmt:
			if _, _, backing, ok := parseArkuiStateProvidedVarCall(x.Value, s.receiverAllowed); ok && s.plan.byBacking[backing] != nil {
				continue
			}
			if b, kind, arg, ok := s.matchStmtBackingCall(x.Value); ok && b != nil {
				switch kind {
				case "set", "reset":
					s.scanExpr(arg)
				case "get":
				default:
					s.markUnsafe(b)
				}
				continue
			}
			s.scanExpr(x.Value)
		case *Return:
			s.scanExpr(x.Value)
		case *Let:
			s.scanExpr(x.Value)
		case *If:
			s.scanExpr(x.Cond)
			s.scanStmts(x.Then, false)
			s.scanStmts(x.Else, false)
		case *While:
			s.scanExpr(x.Cond)
			s.scanStmts(x.Body, false)
		case *DoWhile:
			s.scanStmts(x.Body, false)
			s.scanExpr(x.Cond)
		case *For:
			s.scanStmts(x.Init, false)
			s.scanExpr(x.Cond)
			s.scanStmts(x.Post, false)
			s.scanStmts(x.Body, false)
		case *ForOf:
			s.scanExpr(x.Iterable)
			s.scanStmts(x.Body, false)
		case *Switch:
			s.scanExpr(x.Discriminant)
			for _, c := range x.Cases {
				s.scanExpr(c.Value)
				s.scanStmts(c.Body, false)
			}
		case *Throw:
			s.scanExpr(x.Value)
		case *Try:
			s.scanStmts(x.Body, false)
			for _, c := range x.Catches {
				s.scanStmts(c.Body, false)
			}
			s.scanStmts(x.Finally, false)
		case *RawStmt:
			s.scanRaw(x.Text)
		}
	}
}

func (s *arkuiStateScan) scanExpr(e Expr) {
	if e == nil {
		return
	}
	switch x := e.(type) {
	case *Call:
		if b, kind, arg, ok := s.matchExprBackingCall(x); ok {
			switch kind {
			case "get":
				return
			case "set":
				// Only statement-position setters are rewritten; nested set
				// expressions stay untouched and make the binding unsafe.
				s.markUnsafe(b)
				s.scanExpr(arg)
				return
			default:
				s.markUnsafe(b)
				s.scanExpr(arg)
				return
			}
		}
		s.scanExpr(x.Callee)
		for _, a := range x.Args {
			s.scanExpr(a)
		}
	case *Prop:
		if b := s.propBinding(x); b != nil {
			// A direct this.__x read/write maps to the declared state field
			// (including recovered build trees and custom-component params).
			return
		}
		if inner, ok := x.Obj.(*Prop); ok {
			if b := s.propBinding(inner); b != nil {
				// Accessing a member of the runtime backing object is not
				// expressible as a state-field access: fail closed.
				s.markUnsafe(b)
				return
			}
		}
		s.scanExpr(x.Obj)
	case *Raw:
		s.scanRaw(x.Text)
	case *Index:
		s.scanExpr(x.Obj)
		s.scanExpr(x.Idx)
	case *New:
		s.scanExpr(x.Callee)
		for _, a := range x.Args {
			s.scanExpr(a)
		}
	case *Bin:
		s.scanExpr(x.L)
		s.scanExpr(x.R)
	case *Un:
		s.scanExpr(x.X)
	case *Ternary:
		s.scanExpr(x.Cond)
		s.scanExpr(x.Then)
		s.scanExpr(x.Else)
	case *ObjectLit:
		for _, f := range x.Fields {
			s.scanExpr(f.Value)
		}
	case *ArrayLit:
		for _, el := range x.Elems {
			s.scanExpr(el)
		}
	case *Await:
		s.scanExpr(x.X)
	case *Cast:
		s.scanExpr(x.X)
	case *ProtocolExpr:
		s.scanExpr(x.Target)
	case *Arrow:
		if x.Result != nil {
			s.scanExpr(x.Result)
		}
		s.scanStmts(x.Body, false)
	}
}

func (s *arkuiStateScan) scanRaw(text string) {
	if text == "" || s.plan == nil {
		return
	}
	for _, tok := range identTokens(text) {
		b := s.plan.byBacking[tok]
		if b != nil && b.backing != b.field {
			s.unsafe[b.backing] = true
		}
	}
}

func (s *arkuiStateScan) receiverAllowed(name string) bool {
	return s.plan.receiverAllowedFor(s.method, name)
}

func (s *arkuiStateScan) propBinding(p *Prop) *arkuiStateBinding {
	if p == nil || p.Obj == nil {
		return nil
	}
	recv, ok := p.Obj.(*Var)
	if !ok || recv == nil {
		return nil
	}
	if !s.receiverAllowed(recv.Name) {
		return nil
	}
	return s.plan.byBacking[p.Name]
}

func (s *arkuiStateScan) matchExprBackingCall(call *Call) (*arkuiStateBinding, string, Expr, bool) {
	if call == nil {
		return nil, "", nil, false
	}
	callee, ok := call.Callee.(*Prop)
	if !ok || callee == nil {
		return nil, "", nil, false
	}
	inner, ok := callee.Obj.(*Prop)
	if !ok || inner == nil {
		return nil, "", nil, false
	}
	b := s.propBinding(inner)
	if b == nil {
		return nil, "", nil, false
	}
	switch callee.Name {
	case "get":
		if len(call.Args) != 0 {
			return nil, "", nil, false
		}
		return b, "get", nil, true
	case "set", "reset":
		if len(call.Args) != 1 {
			return nil, "", nil, false
		}
		return b, callee.Name, call.Args[0], true
	}
	return nil, "", nil, false
}

func (s *arkuiStateScan) matchStmtBackingCall(e Expr) (*arkuiStateBinding, string, Expr, bool) {
	return s.matchExprBackingCallValue(e)
}

func (s *arkuiStateScan) matchExprBackingCallValue(e Expr) (*arkuiStateBinding, string, Expr, bool) {
	call, ok := e.(*Call)
	if !ok {
		return nil, "", nil, false
	}
	return s.matchExprBackingCall(call)
}

func (s *arkuiStateScan) matchFactoryAssign(a *Assign) (*arkuiStateBinding, Expr, bool) {
	if a == nil {
		return nil, nil, false
	}
	target, ok := a.Target.(*Prop)
	if !ok || target == nil || !validIdent(target.Name) {
		return nil, nil, false
	}
	recvName, ok := arkuiReceiverVarName(target.Obj)
	if !ok || !s.receiverAllowed(recvName) {
		return nil, nil, false
	}
	b := s.plan.byBacking[target.Name]
	if b == nil || b.runtimeType == "" || (b.owner != nil && !b.owner[s.method]) {
		return nil, nil, false
	}
	factory, ok := parseArkuiStateFactoryValue(a.Value, s.receiverAllowed)
	if !ok || factory.runtimeType != b.runtimeType {
		return nil, nil, false
	}
	return b, factory.initExpr, true
}

// rewriteArkuiBuildResult rewrites recovered build trees, which are parsed
// before the state plan exists, so backing reads and callbacks in recovered
// component trees agree with the reconciled field declarations.
func (sp *arkuiStatePlan) rewriteArkuiBuildResult(res *arkuiBuildResult) {
	if sp == nil || res == nil || len(sp.safeByBacking) == 0 {
		return
	}
	rw := &arkuiStateRewriter{plan: sp}
	for _, n := range res.Roots {
		rw.rewriteArkuiBuildNode(n)
	}
}

func (r *arkuiStateRewriter) rewriteArkuiBuildNode(n *arkuiBuildNode) {
	if n == nil {
		return
	}
	if len(n.Args) > 0 {
		n.Args = r.rewriteExprs(n.Args)
	}
	for i := range n.Attrs {
		if len(n.Attrs[i].Args) > 0 {
			n.Attrs[i].Args = r.rewriteExprs(n.Attrs[i].Args)
		}
	}
	if len(n.Raw) > 0 {
		n.Raw = r.rewriteStmts(n.Raw, false)
	}
	if len(n.RawBefore) > 0 {
		n.RawBefore = r.rewriteStmts(n.RawBefore, false)
	}
	if len(n.RawAfter) > 0 {
		n.RawAfter = r.rewriteStmts(n.RawAfter, false)
	}
	if n.IfCond != nil {
		n.IfCond = r.rewriteExpr(n.IfCond)
	}
	if n.ForEachArr != nil {
		n.ForEachArr = r.rewriteExpr(n.ForEachArr)
	}
	if n.ForEachKey != nil {
		n.ForEachKey = r.rewriteExpr(n.ForEachKey)
	}
	for _, ch := range n.Children {
		r.rewriteArkuiBuildNode(ch)
	}
	for _, ch := range n.IfThen {
		r.rewriteArkuiBuildNode(ch)
	}
	for _, ch := range n.IfElse {
		r.rewriteArkuiBuildNode(ch)
	}
}

// rewriteMethodStmts applies the recovered state plan to a normalized method
// body. Skipped accessor/lifecycle methods are left untouched because they are
// never rendered.
func (sp *arkuiStatePlan) rewriteMethodStmts(m *abc.Method, stmts []Stmt) []Stmt {
	if sp == nil || m == nil || len(stmts) == 0 || len(sp.safeByBacking) == 0 || sp.skip[m] {
		return stmts
	}
	if !sp.stmtsMentionBacking(stmts) {
		return stmts
	}
	rw := &arkuiStateRewriter{plan: sp, method: m}
	ctorLike := arkuiStateConstructorLike(m) || isStaticInitializerMethod(m)
	return rw.rewriteStmts(stmts, ctorLike)
}

func (sp *arkuiStatePlan) stmtsMentionBacking(stmts []Stmt) bool {
	found := false
	checkRaw := func(text string) {
		if found || text == "" {
			return
		}
		for _, tok := range identTokens(text) {
			if _, ok := sp.safeByBacking[tok]; ok {
				found = true
				return
			}
		}
	}
	walkBody(stmts, func(e Expr) {
		if found {
			return
		}
		switch x := e.(type) {
		case *Prop:
			if x != nil {
				if _, ok := sp.safeByBacking[x.Name]; ok {
					found = true
				}
			}
		case *Raw:
			if x != nil {
				checkRaw(x.Text)
			}
		}
	}, checkRaw)
	return found
}

type arkuiStateRewriter struct {
	plan   *arkuiStatePlan
	method *abc.Method
}

func (r *arkuiStateRewriter) ctorLike() bool {
	return r.method != nil && (arkuiStateConstructorLike(r.method) || isStaticInitializerMethod(r.method))
}

func (r *arkuiStateRewriter) receiverAllowed(name string) bool {
	return r.plan.receiverAllowedFor(r.method, name)
}

func (r *arkuiStateRewriter) stateFieldTarget(b *arkuiStateBinding, recv Expr) Expr {
	if b == nil {
		return varExpr("this")
	}
	if v, ok := recv.(*Var); ok && v != nil {
		if v.Name == "this" || strings.HasPrefix(v.Name, "$capture_") || strings.HasPrefix(v.Name, "$lex") {
			return varExpr("this")
		}
		return varExpr(v.Name)
	}
	return varExpr("this")
}

func (r *arkuiStateRewriter) rewriteStmts(stmts []Stmt, top bool) []Stmt {
	if len(stmts) == 0 {
		return stmts
	}
	changed := false
	out := make([]Stmt, 0, len(stmts))
	for _, st := range stmts {
		if st == nil {
			continue
		}
		ns := r.rewriteStmt(st, top)
		if ns != st {
			changed = true
		}
		if ns != nil {
			out = append(out, ns)
		}
	}
	if !changed {
		return stmts
	}
	return out
}

func (r *arkuiStateRewriter) rewriteStmt(st Stmt, top bool) Stmt {
	switch x := st.(type) {
	case *Assign:
		if top && r.ctorLike() {
			if b, initExpr, ok := r.matchFactoryAssign(x); ok && b != nil {
				if !arkuiStateDecorUsesInit(b.decor) || b.hasInit {
					return nil
				}
				target := &Prop{Obj: varExpr("this"), Name: b.field}
				return &Assign{Target: target, Value: r.rewriteExpr(initExpr)}
			}
		}
		target := r.rewriteExpr(x.Target)
		value := r.rewriteExpr(x.Value)
		if target == x.Target && value == x.Value {
			return x
		}
		return &Assign{Target: target, Value: value}
	case *ExprStmt:
		if _, _, backing, ok := parseArkuiStateProvidedVarCall(x.Value, r.receiverAllowed); ok {
			if b := r.plan.safeByBacking[backing]; b != nil {
				return nil
			}
		}
		if b, kind, arg, ok := r.matchStmtBackingCall(x.Value); ok && b != nil {
			switch kind {
			case "set", "reset":
				return &Assign{
					Target: &Prop{Obj: varExpr("this"), Name: b.field},
					Value:  r.rewriteExpr(arg),
				}
			case "get":
				return &ExprStmt{Value: &Prop{Obj: varExpr("this"), Name: b.field}}
			}
		}
		value := r.rewriteExpr(x.Value)
		if value == x.Value {
			return x
		}
		return &ExprStmt{Value: value}
	case *Return:
		value := r.rewriteExpr(x.Value)
		if value == x.Value {
			return x
		}
		return &Return{Value: value}
	case *Let:
		value := r.rewriteExpr(x.Value)
		if value == x.Value {
			return x
		}
		cp := *x
		cp.Value = value
		return &cp
	case *If:
		cond := r.rewriteExpr(x.Cond)
		then := r.rewriteStmts(x.Then, false)
		els := r.rewriteStmts(x.Else, false)
		if cond == x.Cond && sameStmtSlice(then, x.Then) && sameStmtSlice(els, x.Else) {
			return x
		}
		return &If{Cond: cond, Then: then, Else: els}
	case *While:
		cond := r.rewriteExpr(x.Cond)
		body := r.rewriteStmts(x.Body, false)
		if cond == x.Cond && sameStmtSlice(body, x.Body) {
			return x
		}
		return &While{Cond: cond, Body: body}
	case *DoWhile:
		body := r.rewriteStmts(x.Body, false)
		cond := r.rewriteExpr(x.Cond)
		if sameStmtSlice(body, x.Body) && cond == x.Cond {
			return x
		}
		return &DoWhile{Cond: cond, Body: body}
	case *For:
		init := r.rewriteStmts(x.Init, false)
		cond := r.rewriteExpr(x.Cond)
		post := r.rewriteStmts(x.Post, false)
		body := r.rewriteStmts(x.Body, false)
		if sameStmtSlice(init, x.Init) && cond == x.Cond && sameStmtSlice(post, x.Post) && sameStmtSlice(body, x.Body) {
			return x
		}
		return &For{Init: init, Cond: cond, Post: post, Body: body}
	case *ForOf:
		iter := r.rewriteExpr(x.Iterable)
		body := r.rewriteStmts(x.Body, false)
		if iter == x.Iterable && sameStmtSlice(body, x.Body) {
			return x
		}
		cp := *x
		cp.Iterable = iter
		cp.Body = body
		return &cp
	case *Switch:
		disc := r.rewriteExpr(x.Discriminant)
		cases := make([]SwitchCase, len(x.Cases))
		changed := false
		for i, c := range x.Cases {
			val := r.rewriteExpr(c.Value)
			body := r.rewriteStmts(c.Body, false)
			if val != c.Value || !sameStmtSlice(body, c.Body) {
				changed = true
			}
			cases[i] = SwitchCase{Value: val, Body: body}
		}
		if disc == x.Discriminant && !changed {
			return x
		}
		return &Switch{Discriminant: disc, Cases: cases}
	case *Throw:
		val := r.rewriteExpr(x.Value)
		if val == x.Value {
			return x
		}
		return &Throw{Value: val}
	case *Try:
		body := r.rewriteStmts(x.Body, false)
		catchChanged := false
		catches := make([]Catch, len(x.Catches))
		for i, c := range x.Catches {
			cb := r.rewriteStmts(c.Body, false)
			if !sameStmtSlice(cb, c.Body) {
				catchChanged = true
			}
			nc := c
			nc.Body = cb
			catches[i] = nc
		}
		fin := r.rewriteStmts(x.Finally, false)
		if sameStmtSlice(body, x.Body) && !catchChanged && sameStmtSlice(fin, x.Finally) {
			return x
		}
		return &Try{Body: body, Catches: catches, Finally: fin}
	}
	return st
}

func (r *arkuiStateRewriter) rewriteExpr(e Expr) Expr {
	if e == nil {
		return nil
	}
	switch x := e.(type) {
	case *Call:
		if b, kind, _, ok := r.matchExprBackingCall(x); ok && b != nil {
			switch kind {
			case "get":
				return &Prop{Obj: varExpr("this"), Name: b.field}
			case "set", "reset":
				// Nested set/reset calls are not safely expressible as an
				// expression; the scan marks such bindings unsafe, so leave it.
				return x
			}
		}
		callee := r.rewriteExpr(x.Callee)
		args := r.rewriteExprs(x.Args)
		if callee == x.Callee && sameExprSlice(args, x.Args) {
			return x
		}
		return &Call{Callee: callee, Args: args}
	case *Prop:
		if b := r.propBinding(x); b != nil {
			if b.backing == b.field {
				return x
			}
			return &Prop{Obj: r.stateFieldTarget(b, x.Obj), Name: b.field}
		}
		obj := r.rewriteExpr(x.Obj)
		if obj == x.Obj {
			return x
		}
		return &Prop{Obj: obj, Name: x.Name}
	case *Index:
		obj := r.rewriteExpr(x.Obj)
		idx := r.rewriteExpr(x.Idx)
		if obj == x.Obj && idx == x.Idx {
			return x
		}
		return &Index{Obj: obj, Idx: idx}
	case *New:
		callee := r.rewriteExpr(x.Callee)
		args := r.rewriteExprs(x.Args)
		if callee == x.Callee && sameExprSlice(args, x.Args) {
			return x
		}
		return &New{Callee: callee, Args: args}
	case *Bin:
		l := r.rewriteExpr(x.L)
		rhs := r.rewriteExpr(x.R)
		if l == x.L && rhs == x.R {
			return x
		}
		return &Bin{Op: x.Op, L: l, R: rhs}
	case *Un:
		inner := r.rewriteExpr(x.X)
		if inner == x.X {
			return x
		}
		return &Un{Op: x.Op, X: inner}
	case *Ternary:
		cond := r.rewriteExpr(x.Cond)
		then := r.rewriteExpr(x.Then)
		els := r.rewriteExpr(x.Else)
		if cond == x.Cond && then == x.Then && els == x.Else {
			return x
		}
		return &Ternary{Cond: cond, Then: then, Else: els}
	case *ObjectLit:
		fields := make([]ObjectField, len(x.Fields))
		changed := false
		for i, f := range x.Fields {
			val := r.rewriteExpr(f.Value)
			if val != f.Value {
				changed = true
			}
			fields[i] = ObjectField{Key: f.Key, Value: val}
		}
		if !changed {
			return x
		}
		return &ObjectLit{Fields: fields}
	case *ArrayLit:
		elems := r.rewriteExprs(x.Elems)
		if sameExprSlice(elems, x.Elems) {
			return x
		}
		return &ArrayLit{Elems: elems, Spread: x.Spread}
	case *Await:
		inner := r.rewriteExpr(x.X)
		if inner == x.X {
			return x
		}
		return &Await{X: inner}
	case *Cast:
		inner := r.rewriteExpr(x.X)
		if inner == x.X {
			return x
		}
		return &Cast{X: inner, Type: x.Type}
	case *ProtocolExpr:
		target := r.rewriteExpr(x.Target)
		if target == x.Target {
			return x
		}
		cp := *x
		cp.Target = target
		return &cp
	case *Arrow:
		if x.Result != nil {
			res := r.rewriteExpr(x.Result)
			if res == x.Result {
				return x
			}
			cp := *x
			cp.Result = res
			return &cp
		}
		body := r.rewriteStmts(x.Body, false)
		if sameStmtSlice(body, x.Body) {
			return x
		}
		cp := *x
		cp.Body = body
		return &cp
	}
	return e
}

func (r *arkuiStateRewriter) rewriteExprs(in []Expr) []Expr {
	var out []Expr
	for i, e := range in {
		ne := r.rewriteExpr(e)
		if ne != e && out == nil {
			out = make([]Expr, len(in))
			copy(out, in[:i])
		}
		if out != nil {
			out[i] = ne
		}
	}
	if out == nil {
		return in
	}
	return out
}

func (r *arkuiStateRewriter) propBinding(p *Prop) *arkuiStateBinding {
	if p == nil || p.Obj == nil || r.plan == nil {
		return nil
	}
	recv, ok := p.Obj.(*Var)
	if !ok || recv == nil || !r.receiverAllowed(recv.Name) {
		return nil
	}
	return r.plan.safeByBacking[p.Name]
}

func (r *arkuiStateRewriter) matchExprBackingCall(call *Call) (*arkuiStateBinding, string, Expr, bool) {
	if call == nil {
		return nil, "", nil, false
	}
	callee, ok := call.Callee.(*Prop)
	if !ok || callee == nil {
		return nil, "", nil, false
	}
	inner, ok := callee.Obj.(*Prop)
	if !ok || inner == nil {
		return nil, "", nil, false
	}
	b := r.propBinding(inner)
	if b == nil {
		return nil, "", nil, false
	}
	switch callee.Name {
	case "get":
		if len(call.Args) != 0 {
			return nil, "", nil, false
		}
		return b, "get", nil, true
	case "set", "reset":
		if len(call.Args) != 1 {
			return nil, "", nil, false
		}
		return b, callee.Name, call.Args[0], true
	}
	return nil, "", nil, false
}

func (r *arkuiStateRewriter) matchStmtBackingCall(e Expr) (*arkuiStateBinding, string, Expr, bool) {
	call, ok := e.(*Call)
	if !ok {
		return nil, "", nil, false
	}
	return r.matchExprBackingCall(call)
}

func (r *arkuiStateRewriter) matchFactoryAssign(a *Assign) (*arkuiStateBinding, Expr, bool) {
	if a == nil {
		return nil, nil, false
	}
	target, ok := a.Target.(*Prop)
	if !ok || target == nil || !validIdent(target.Name) {
		return nil, nil, false
	}
	recvName, ok := arkuiReceiverVarName(target.Obj)
	if !ok || !r.receiverAllowed(recvName) {
		return nil, nil, false
	}
	b := r.plan.safeByBacking[target.Name]
	if b == nil || b.runtimeType == "" || (b.owner != nil && !b.owner[r.method]) {
		return nil, nil, false
	}
	factory, ok := parseArkuiStateFactoryValue(a.Value, r.receiverAllowed)
	if !ok || factory.runtimeType != b.runtimeType {
		return nil, nil, false
	}
	return b, factory.initExpr, true
}
