package decomp

import (
	"maps"
	"slices"
	"strconv"
	"strings"
	"sync"

	"github.com/elnx/abdec/internal/abc"
)

const (
	// maxTypeInferDepth bounds recursive expression and type-text analysis so
	// pathological input cannot exhaust the stack.
	maxTypeInferDepth = 16
	// maxTypeInferPasses bounds the declaration-type fixpoint. Every pass can
	// resolve one link of a Var-to-Var assignment chain, so methods with up
	// to this many declarations converge; longer methods keep their seeds.
	maxTypeInferPasses = 64
)

// inferDeclTypes infers a conservative ArkTS declaration type for the locals in
// decls. The returned map only holds names whose type could be determined; a
// missing entry, or an empty value, means unknown and the renderer should fall
// back to "any".
//
// Types come from debug local types, the method prototype, assignments to the
// declared names, and typed use positions (a field store or a typed return).
// All observations are merged by equality: agreeing observations keep the
// type, disagreeing observations leave the name unknown. A declaration is
// never given a guessed union type, and an assignment whose value cannot be
// typed makes the declaration unknown because the variable's type is no
// longer provable.
func inferDeclTypes(f *abc.File, m *abc.Method, stmts []Stmt, decls []string) map[string]string {
	ti := &typeInfer{f: f, m: m, decls: make(map[string]bool, len(decls))}
	order := make([]string, 0, len(decls))
	for _, name := range decls {
		if name == "" || ti.decls[name] {
			continue
		}
		ti.decls[name] = true
		order = append(order, name)
	}
	if len(order) == 0 {
		return nil
	}
	base := ti.seeds()
	// Field stores are resolved through seeded receivers (this, class names,
	// typed arguments) before the fixpoint. A receiver typed only by an
	// assignment appears later and its stores stay unconstrained.
	ti.types = base
	ti.collectUses(stmts)
	for name, typ := range base {
		// A use is a static fact, so a seed that contradicts it can go now.
		if ti.useConflicts(name, typ) {
			delete(base, name)
		}
	}
	cur := make(map[string]string, len(base))
	maps.Copy(cur, base)
	passes := min(len(order)+2, maxTypeInferPasses)
	dynamicUses := fileHasMethodProtos(f)
	converged := false
	for range passes {
		ti.types = cur
		ti.acc = nil
		ti.accBase = nil
		// Receivers resolved by earlier fixpoint passes can expose typed
		// call sites; re-collect static use constraints only when the file
		// actually carries prototype metadata that can produce them.
		if dynamicUses {
			ti.collectUses(stmts)
		}
		ti.collect(stmts)
		changed := false
		next := make(map[string]string, len(order))
		for _, name := range order {
			typ := mergeObserved(base[name], ti.acc[name])
			if ti.useConflicts(name, typ) {
				typ = ""
			}
			if typ != cur[name] {
				changed = true
			}
			if typ != "" {
				next[name] = typ
			}
		}
		cur = next
		if !changed {
			converged = true
			break
		}
	}
	if !converged {
		// The assignment walk did not settle; keep only the independently
		// sourced seeds instead of reporting a half-converged guess.
		return base
	}
	if len(cur) == 0 {
		return nil
	}
	return cur
}

// methodTypes is the conservative signature and expression-type environment
// inferred for one method. Params is indexed by argument register order and
// only holds types sourced from debug/proto metadata (never from names).
// Return is empty when the return type is unknown or any; Types holds the
// inferred declaration types used for cast checks.
type methodTypes struct {
	Params []string
	Return string
	Types  map[string]string
	Decls  map[string]bool
}

// inferMethodTypes infers the method's signature and declaration types in one
// pass. The return type is the equality join of every return expression; mixed
// or unknown returns fall back to any. Parameter types come only from
// prototype and debug local metadata.
func inferMethodTypes(f *abc.File, m *abc.Method, stmts []Stmt, decls []string) methodTypes {
	mt := methodTypes{Params: inferMethodParamTypes(m)}
	names := collectBindingNames(m, stmts, decls)
	types := inferDeclTypes(f, m, stmts, names)
	declSet := make(map[string]bool, len(names))
	for _, name := range names {
		if name != "" {
			declSet[name] = true
		}
	}
	c := &typeInfer{f: f, m: m, decls: declSet, types: types}
	mt.Types = types
	mt.Decls = declSet
	mt.Return = c.inferMethodReturnType(stmts)
	return mt
}

// inferMethodParamTypes reads parameter types from prototype and debug local
// metadata only. The compiler copies incoming arguments into the first NumArgs
// frame registers (mov vK, aK), so a debug local at register K names argument
// K; older/synthetic tables may instead use NumVRegs+K. Both are accepted, and
// disagreeing observations drop the type.
func inferMethodParamTypes(m *abc.Method) []string {
	if m == nil || m.Code == nil || m.Code.NumArgs == 0 {
		return nil
	}
	n := int(m.Code.NumArgs)
	acc := make([]*typeAccum, n)
	observe := func(i int, raw string) {
		if i < 0 || i >= n {
			return
		}
		typ := seedType(raw)
		if typ == "" {
			return
		}
		if acc[i] == nil {
			acc[i] = &typeAccum{}
		}
		acc[i].observe(typ)
	}
	if m.Proto != nil {
		for i, raw := range m.Proto.Params {
			if i >= n {
				break
			}
			observe(i, raw)
		}
	}
	if m.DebugInfo != nil {
		nv := int32(m.Code.NumVRegs)
		for _, lv := range m.DebugInfo.Locals {
			if lv.Register < 0 {
				continue
			}
			r := lv.Register
			switch {
			case r < int32(n):
				observe(int(r), lv.Type)
			case r >= nv && r < nv+int32(n):
				observe(int(r-nv), lv.Type)
			}
		}
	}
	out := make([]string, n)
	for i, a := range acc {
		if a != nil {
			out[i] = a.result()
		}
	}
	return out
}

func collectBindingNames(m *abc.Method, stmts []Stmt, decls []string) []string {
	names := make([]string, 0, len(decls)+8)
	seen := make(map[string]bool, len(decls)+8)
	add := func(name string) {
		if name == "" || seen[name] {
			return
		}
		seen[name] = true
		names = append(names, name)
	}
	for _, name := range decls {
		add(name)
	}
	if m != nil && m.Code != nil {
		for i := range int(m.Code.NumArgs) {
			add(argVarName(i))
		}
	}
	forEachStmt(stmts, func(s Stmt) {
		switch x := s.(type) {
		case *Let:
			add(x.Name)
		case *Assign:
			if v, ok := x.Target.(*Var); ok {
				add(v.Name)
			}
		}
	})
	return names
}

// inferMethodReturnType joins every return expression in stmts. A bare return
// or an untyped expression makes the result unknown; a typed prototype return
// that contradicts the inferred type also degrades to unknown. When the method
// has no return statement at all, a typed prototype return is the only
// evidence.
func (c *typeInfer) inferMethodReturnType(stmts []Stmt) string {
	var acc typeAccum
	seen := false
	sawBare := false
	sawValue := false
	sawRaw := false
	var walk func([]Stmt, map[string]string)
	walk = func(list []Stmt, narrow map[string]string) {
		for _, s := range list {
			switch x := s.(type) {
			case *Return:
				seen = true
				if x.Value == nil || returnExprIsUndefined(x.Value) {
					sawBare = true
					continue
				}
				sawValue = true
				old := c.types
				if len(narrow) > 0 {
					merged := make(map[string]string, len(old)+len(narrow))
					maps.Copy(merged, old)
					for k, v := range narrow {
						if k != "" && v != "" && v != declAny {
							merged[k] = v
						}
					}
					c.types = merged
				}
				acc.observe(c.exprType(x.Value, 0))
				c.types = old
			case *RawStmt:
				// Verbatim text may hide a value return; keep the signature
				// unknown instead of claiming void.
				sawRaw = true
			case *If:
				walk(x.Then, mergeNarrow(narrow, c.conditionTypes(x.Cond, true)))
				walk(x.Else, mergeNarrow(narrow, c.conditionTypes(x.Cond, false)))
			case *While:
				walk(x.Body, mergeNarrow(narrow, c.conditionTypes(x.Cond, true)))
			case *DoWhile:
				walk(x.Body, narrow)
			case *For:
				walk(x.Init, narrow)
				walk(x.Post, narrow)
				walk(x.Body, mergeNarrow(narrow, c.conditionTypes(x.Cond, true)))
			case *ForOf:
				walk(x.Body, narrow)
			case *Switch:
				for _, cs := range x.Cases {
					walk(cs.Body, narrow)
				}
			case *Try:
				walk(x.Body, narrow)
				for _, cs := range x.Catches {
					walk(cs.Body, narrow)
				}
				walk(x.Finally, narrow)
			}
		}
	}
	walk(stmts, nil)
	if !seen {
		if proto := seedType(c.returnType()); proto != "" {
			return proto
		}
		if sawRaw || len(stmts) == 0 {
			return ""
		}
		// A body with statements and no value return falls through with
		// undefined, which is conservatively void.
		return "void"
	}
	if sawBare && !sawValue && !sawRaw {
		// Every return is a bare or undefined return, so no value can escape.
		// A conflicting prototype return stays unknown rather than claiming a
		// type that contradicts the metadata.
		if proto := seedType(c.returnType()); proto != "" {
			return ""
		}
		return "void"
	}
	if sawBare {
		// Mixing bare and value returns yields number|undefined (or similar),
		// which has no equality-joined spelling in the lattice.
		return ""
	}
	ret := acc.result()
	if ret == declUnknown || ret == declAny {
		return ""
	}
	if proto := seedType(c.returnType()); proto != "" && !c.typeAssignable(ret, proto) {
		return ""
	}
	return ret
}

func returnExprIsUndefined(e Expr) bool {
	switch x := e.(type) {
	case *Const:
		return strings.TrimSpace(x.Text) == "undefined"
	case *Var:
		return x.Name == "undefined"
	}
	return false
}

func mergeNarrow(base, extra map[string]string) map[string]string {
	if len(extra) == 0 {
		return base
	}
	out := make(map[string]string, len(base)+len(extra))
	maps.Copy(out, base)
	for k, v := range extra {
		if k == "" || v == "" || v == declAny {
			continue
		}
		if old, ok := out[k]; ok && old != v {
			out[k] = ""
			continue
		}
		out[k] = v
	}
	return out
}

// typeAccum merges type observations for one declaration. An unknown or
// conflicting observation makes the result unknown for good.
type typeAccum struct {
	typ     string
	unknown bool
}

func (a *typeAccum) observe(typ string) {
	if typ == "" {
		a.unknown = true
		return
	}
	switch {
	case a.typ == "":
		a.typ = typ
	case a.typ != typ:
		a.unknown = true
	}
}

func (a *typeAccum) result() string {
	if a == nil || a.unknown {
		return ""
	}
	return a.typ
}

// mergeObserved merges the seed type with the assignments seen in one pass.
func mergeObserved(seed string, a *typeAccum) string {
	if a == nil {
		return seed
	}
	if a.unknown {
		return ""
	}
	if a.typ == "" {
		return seed
	}
	if seed == "" || seed == a.typ {
		return a.typ
	}
	return ""
}

// typeInfer resolves the type of expressions and assignment targets for one
// method. It is created per call and is not safe for concurrent use; the
// per-file class index it consults is shared and read-only.
type typeInfer struct {
	f     *abc.File
	m     *abc.Method
	decls map[string]bool
	// types holds the types converged so far, used to resolve Var operands.
	types map[string]string
	// uses holds the expected type of each use position that carries a
	// static type (field stores, typed returns).
	uses    map[string][]string
	acc     map[string]*typeAccum
	accBase *typeAccFrame

	// fieldTypes maps a receiver class's field names to recovered declaration
	// types from the class field plan, filling gaps left by ABC field metadata.
	fieldTypes map[string]string

	thisDone bool
	thisCls  *abc.Class
}

// seeds collects independently sourced declaration types: debug local types
// and prototype parameter types. Conflicting sources drop the seed.
func (c *typeInfer) seeds() map[string]string {
	acc := make(map[string]*typeAccum)
	add := func(name, typ string) {
		if typ == "" || !c.decls[name] {
			return
		}
		a := acc[name]
		if a == nil {
			a = &typeAccum{}
			acc[name] = a
		}
		a.observe(typ)
	}
	c.addDebugSeeds(add)
	c.addProtoSeeds(add)
	out := make(map[string]string, len(acc))
	for name, a := range acc {
		if typ := a.result(); typ != "" {
			out[name] = typ
		}
	}
	return out
}

// addDebugSeeds uses the debug local table. A decl matches a local by name, or
// by frame register when the decl still carries its compiler name (vN/aN). A
// type is used only when every live range of the matched variable agrees.
func (c *typeInfer) addDebugSeeds(add func(string, string)) {
	if c.m == nil || c.m.DebugInfo == nil || len(c.m.DebugInfo.Locals) == 0 {
		return
	}
	locals := c.m.DebugInfo.Locals
	byName := make(map[string][]int, len(locals))
	byReg := make(map[int32][]int, len(locals))
	for i := range locals {
		lv := &locals[i]
		byReg[lv.Register] = append(byReg[lv.Register], i)
		if lv.Name == "" {
			continue
		}
		byName[lv.Name] = append(byName[lv.Name], i)
		if name := sanitizeMember(lv.Name); name != lv.Name {
			byName[name] = append(byName[name], i)
		}
	}
	for name := range c.decls {
		for _, i := range byName[name] {
			add(name, seedType(locals[i].Type))
		}
		if reg, ok := declRegister(c.m, name); ok {
			for _, i := range byReg[int32(reg)] {
				add(name, seedType(locals[i].Type))
			}
		}
		if c.m.Code != nil {
			if idx, ok := argIndex(name, int(c.m.Code.NumArgs)); ok {
				// The compiler copies incoming arguments into the first
				// NumArgs frame registers (mov vK, aK), so the debug local
				// table names the argument at register K rather than at
				// NumVRegs+K.
				for _, i := range byReg[int32(idx)] {
					add(name, seedType(locals[i].Type))
				}
			}
		}
	}
}

// addProtoSeeds maps prototype parameter types by argument index. Parameter
// names from debug info are used as well when their index lines up.
func (c *typeInfer) addProtoSeeds(add func(string, string)) {
	if c.m == nil || c.m.Proto == nil {
		return
	}
	params := c.m.Proto.Params
	names := c.m.ParamNames()
	for i, raw := range params {
		typ := seedType(raw)
		if typ == "" {
			continue
		}
		add(argVarName(i), typ)
		if i < len(names) {
			add(names[i], typ)
		}
	}
}

// collect records assignment observations from stmts. Sequential assignments
// merge by equality; branches collect independently from the entry state and
// join, so an assignment present on only one path leaves the declaration
// unknown instead of leaking into the other path. Branch conditions narrow
// proven types (typeof, literal comparisons, instanceof) while collecting
// their guarded statements.
func (c *typeInfer) collect(stmts []Stmt) {
	for _, s := range stmts {
		c.collectStmt(s)
	}
}

func (c *typeInfer) collectStmt(s Stmt) {
	switch x := s.(type) {
	case *Let:
		c.observe(x.Name, x.Value)
	case *Assign:
		if v, ok := x.Target.(*Var); ok {
			c.observe(v.Name, x.Value)
		}
	case *If:
		thenAcc := c.collectIsolated(x.Then, x.Cond, true)
		elseAcc := c.collectIsolated(x.Else, x.Cond, false)
		c.joinArms([]map[string]*typeAccum{thenAcc, elseAcc})
	case *While:
		c.collectNarrowed(x.Body, x.Cond, true)
	case *DoWhile:
		c.collect(x.Body)
	case *For:
		c.collect(x.Init)
		c.collect(x.Post)
		c.collectNarrowed(x.Body, x.Cond, true)
	case *ForOf:
		c.collectForOf(x)
	case *Switch:
		c.collectSwitch(x)
	case *Try:
		c.collectTry(x)
	}
}

func (c *typeInfer) observe(name string, value Expr) {
	if value == nil || !c.decls[name] {
		return
	}
	if v, ok := value.(*Var); ok && v.Name == name {
		// A self assignment does not change the type.
		return
	}
	base := c.baseEffective(name)
	cur := mergeAcc(base, c.acc[name])
	next := observeAcc(cur, c.exprType(value, 0))
	if d := deltaFor(base, next); d == nil {
		if c.acc != nil {
			delete(c.acc, name)
		}
	} else {
		if c.acc == nil {
			c.acc = map[string]*typeAccum{}
		}
		c.acc[name] = d
	}
}

// exprType returns the source type of e, or "" when it cannot be proven.
func (c *typeInfer) exprType(e Expr, depth int) string {
	if e == nil || depth > maxTypeInferDepth {
		return ""
	}
	switch x := e.(type) {
	case *Const:
		return constType(x.Text)
	case *Var:
		return c.types[x.Name]
	case *ArrayLit:
		return c.arrayLiteralType(x, depth)
	case *ObjectLit:
		return declRecord
	case *New:
		return newType(x)
	case *Call:
		return c.callType(x)
	case *Bin:
		return c.binType(x, depth)
	case *Un:
		return unaryType(x.Op)
	case *Ternary:
		return typeJoin(c.exprType(x.Then, depth+1), c.exprType(x.Else, depth+1))
	case *Prop:
		return c.propType(x, depth)
	case *Index:
		return c.indexReadType(x, depth)
	case *Cast:
		if typ := seedType(x.Type); typ != "" && typ != declAny {
			return typ
		}
		return ""
	}
	return ""
}

// constType maps a literal's rendered text to its type.
func constType(text string) string {
	switch text {
	case "true", "false":
		return "boolean"
	case "null", "undefined":
		return "any"
	}
	if text == "" {
		return ""
	}
	switch text[0] {
	case '"', '\'', '`':
		return "string"
	}
	if isNumericText(text) {
		return "number"
	}
	return ""
}

func isNumericText(s string) bool {
	if s == "" {
		return false
	}
	if _, err := strconv.ParseUint(s, 0, 64); err == nil {
		return true
	}
	if _, err := strconv.ParseInt(s, 0, 64); err == nil {
		return true
	}
	_, err := strconv.ParseFloat(s, 64)
	return err == nil
}

// newType maps a construction to the constructed class. Register and synthetic
// callee names are not classes and are rejected.
func newType(n *New) string {
	switch callee := n.Callee.(type) {
	case *Var:
		return constructedType(callee.Name)
	case *Prop:
		return constructedType(callee.Name)
	}
	return ""
}

func constructedType(name string) string {
	if name == "" || isRegisterName(name) || isArgRegisterName(name) || strings.HasPrefix(name, "$") {
		return ""
	}
	if !validIdent(name) || isReservedWord(name) {
		return ""
	}
	return name
}

func (c *typeInfer) binType(x *Bin, depth int) string {
	switch x.Op {
	case "*", "/", "%", "**", "-", "&", "|", "^", "<<", ">>", ">>>":
		return "number"
	case "+":
		// "+" concatenates when either side is known to be a string;
		// otherwise it is numeric addition.
		if c.exprType(x.L, depth+1) == "string" || c.exprType(x.R, depth+1) == "string" {
			return "string"
		}
		return "number"
	case "==", "!=", "===", "!==", "<", ">", "<=", ">=", "in", "instanceof", "&&", "||":
		return "boolean"
	case "??":
		// Both operands are possible results; only an agreeing pair is
		// provable without a union type.
		return typeJoin(c.exprType(x.L, depth+1), c.exprType(x.R, depth+1))
	}
	return ""
}

func unaryType(op string) string {
	switch op {
	case "!", "typeof", "delete":
		return "boolean"
	case "-", "+", "~", "++", "--":
		return "number"
	case "void":
		return declAny
	}
	return ""
}

// propType resolves a property access. Fixed receiver contracts (array and
// string length) are checked first, then a declared class field. Only a
// straightforward receiver (this, a class reference, or a local already known
// to hold that class) is resolved; anything else is unknown.
func (c *typeInfer) propType(p *Prop, depth int) string {
	if typ := c.propReadType(p, depth); typ != declUnknown {
		return typ
	}
	cls := c.classOf(p.Obj, depth+1)
	if cls == nil {
		return ""
	}
	if len(c.fieldTypes) > 0 && cls == c.thisClass() {
		if typ := c.fieldTypes[p.Name]; typ != "" {
			return typ
		}
	}
	field, _ := c.findField(cls, p.Name)
	if field == nil {
		return ""
	}
	return fieldDeclType(field)
}

func (c *typeInfer) classOf(e Expr, depth int) *abc.Class {
	if depth > maxTypeInferDepth {
		return nil
	}
	switch x := e.(type) {
	case *Var:
		if x.Name == "this" {
			return c.thisClass()
		}
		if typ := c.types[x.Name]; typ != "" {
			if cls := classByName(c.f, typ); cls != nil {
				return cls
			}
		}
		if c.decls[x.Name] || isRegisterName(x.Name) || isArgRegisterName(x.Name) || strings.HasPrefix(x.Name, "$") {
			// A local of unknown type is not a class reference.
			return nil
		}
		return classByName(c.f, x.Name)
	case *Prop:
		return classByName(c.f, c.exprType(x, depth+1))
	}
	// Any expression whose proven type is a class name is a class-typed
	// receiver: a call result, a new expression, an array element, ...
	if typ := c.exprType(e, depth+1); typ != declUnknown {
		return classByName(c.f, typ)
	}
	return nil
}

func (c *typeInfer) thisClass() *abc.Class {
	if c.thisDone {
		return c.thisCls
	}
	c.thisDone = true
	if c.m == nil || c.f == nil {
		return nil
	}
	if c.f.ClassByID != nil {
		c.thisCls = c.f.ClassByID[c.m.ClassID]
		return c.thisCls
	}
	// Synthetic files may not build the ID index; find the class directly.
	for _, cls := range c.f.Classes {
		if cls == nil {
			continue
		}
		if cls.ID == c.m.ClassID {
			c.thisCls = cls
			return cls
		}
	}
	for _, cls := range c.f.Classes {
		if cls == nil {
			continue
		}
		if slices.Contains(cls.Methods, c.m) {
			c.thisCls = cls
			return cls
		}
	}
	return nil
}

type classFieldIndex struct {
	field *abc.Field
	owner *abc.Class
}

var typeClassFieldIndexCache sync.Map // map[*abc.Class]map[string]classFieldIndex

func typeClassFieldIndex(c *abc.Class) map[string]classFieldIndex {
	if c == nil {
		return nil
	}
	if v, ok := typeClassFieldIndexCache.Load(c); ok {
		return v.(map[string]classFieldIndex)
	}
	idx := make(map[string]classFieldIndex, len(c.Fields))
	for _, f := range c.Fields {
		if f == nil || f.Name == "" {
			continue
		}
		if _, ok := idx[f.Name]; !ok {
			idx[f.Name] = classFieldIndex{field: f, owner: c}
		}
	}
	actual, _ := typeClassFieldIndexCache.LoadOrStore(c, idx)
	return actual.(map[string]classFieldIndex)
}

func (c *typeInfer) findField(cls *abc.Class, name string) (*abc.Field, *abc.Class) {
	seen := make([]*abc.Class, 0, 4)
	for cls != nil {
		if slices.Contains(seen, cls) {
			return nil, nil
		}
		seen = append(seen, cls)
		if hit, ok := typeClassFieldIndex(cls)[name]; ok {
			return hit.field, hit.owner
		}
		cls = c.superClass(cls)
	}
	return nil, nil
}

func (c *typeInfer) superClass(cls *abc.Class) *abc.Class {
	if c.f == nil || cls == nil || cls.SuperID == 0 || cls.SuperID == cls.ID {
		return nil
	}
	if c.f.ClassByID != nil {
		return c.f.ClassByID[cls.SuperID]
	}
	for _, cand := range c.f.Classes {
		if cand != nil && cand.ID == cls.SuperID {
			return cand
		}
	}
	return nil
}

// declRegister maps a compiler register name to its frame register. Argument
// registers start after the local registers.
func declRegister(m *abc.Method, name string) (uint32, bool) {
	if len(name) < 2 {
		return 0, false
	}
	prefix := name[0]
	if prefix != 'v' && prefix != 'a' {
		return 0, false
	}
	var n uint64
	for i := 1; i < len(name); i++ {
		d := name[i]
		if d < '0' || d > '9' {
			return 0, false
		}
		n = n*10 + uint64(d-'0')
		if n > 1<<20 {
			return 0, false
		}
	}
	var offset uint64
	if prefix == 'a' && m != nil && m.Code != nil {
		offset = uint64(m.Code.NumVRegs)
	}
	return uint32(offset + n), true
}

func isArgRegisterName(name string) bool {
	if len(name) < 2 || name[0] != 'a' {
		return false
	}
	for i := 1; i < len(name); i++ {
		if name[i] < '0' || name[i] > '9' {
			return false
		}
	}
	return true
}

// declClassIndex caches class-name lookups per ABC file. A file is immutable
// after abc.Open, so every method rendered from it can share the index, and
// rendering runs in parallel.
var declClassIndex sync.Map // map[*abc.File]map[string]*abc.Class

func classByName(f *abc.File, name string) *abc.Class {
	if f == nil || name == "" || isPrimitiveDeclType(name) {
		return nil
	}
	idx := classIndexFor(f)
	return idx[name]
}

func isPrimitiveDeclType(typ string) bool {
	switch typ {
	case "number", "string", "boolean", "any", "Record<string, any>":
		return true
	}
	return strings.HasSuffix(typ, "[]")
}

func classIndexFor(f *abc.File) map[string]*abc.Class {
	if v, ok := declClassIndex.Load(f); ok {
		return v.(map[string]*abc.Class)
	}
	idx := make(map[string]*abc.Class, len(f.Classes))
	dup := make(map[string]bool)
	for _, cls := range f.Classes {
		if cls == nil || cls.Name == "" {
			continue
		}
		if _, ok := idx[cls.Name]; ok {
			dup[cls.Name] = true
			continue
		}
		idx[cls.Name] = cls
	}
	for name := range dup {
		// A duplicated class name is ambiguous and cannot name one class.
		delete(idx, name)
	}
	actual, _ := declClassIndex.LoadOrStore(f, idx)
	return actual.(map[string]*abc.Class)
}

// sanitizeDeclType maps a compiler type spelling (debug local, prototype
// parameter or field type) to a declaration type that is safe to print. It
// returns "" when the spelling cannot be rendered as a plain type.
func sanitizeDeclType(raw string) string {
	return sanitizeDeclTypeDepth(raw, 0)
}

func sanitizeDeclTypeDepth(raw string, depth int) string {
	if depth > maxTypeInferDepth {
		return ""
	}
	s := strings.TrimSpace(raw)
	if s == "" {
		return ""
	}
	if strings.HasSuffix(s, "[]") {
		return arrayType(sanitizeDeclTypeDepth(s[:len(s)-2], depth+1))
	}
	if s[0] == '[' {
		return arrayType(sanitizeDeclTypeDepth(s[1:], depth+1))
	}
	if inner, ok := arrayGeneric(s); ok {
		return arrayType(sanitizeDeclTypeDepth(inner, depth+1))
	}
	switch s {
	case "number", "Number", "int", "Integer", "long", "Long", "short", "Short",
		"byte", "Byte", "float", "Float", "double", "Double",
		"i8", "i16", "i32", "i64", "u8", "u16", "u32", "u64", "f32", "f64":
		return "number"
	case "string", "String":
		return "string"
	case "boolean", "Boolean", "bool":
		return "boolean"
	case "any", "object", "Object", "undefined", "null":
		return "any"
	case "void", "V":
		return ""
	case "Z":
		return "boolean"
	case "B", "S", "I", "J", "F", "D", "C":
		return "number"
	}
	return sanitizeDeclClassName(s)
}

func arrayType(elem string) string {
	if elem == "" {
		elem = "any"
	}
	return elem + "[]"
}

// arrayGeneric accepts a flat Array<T> instantiation. Nested or union element
// types are flattened to any[].
func arrayGeneric(s string) (string, bool) {
	const prefix = "Array<"
	if !strings.HasPrefix(s, prefix) || !strings.HasSuffix(s, ">") {
		return "", false
	}
	inner := strings.TrimSpace(s[len(prefix) : len(s)-1])
	if inner == "" {
		return "", false
	}
	if strings.ContainsAny(inner, "<>,|") {
		return "any", true
	}
	return inner, true
}

func sanitizeDeclClassName(s string) string {
	name := s
	if strings.HasPrefix(name, "L") && strings.HasSuffix(name, ";") {
		name = name[1 : len(name)-1]
	}
	if i := strings.IndexAny(name, "<;"); i >= 0 {
		name = name[:i]
	}
	name = strings.Trim(name, "&")
	if i := strings.LastIndexAny(name, "/."); i >= 0 {
		name = name[i+1:]
	}
	switch name {
	case "String":
		return "string"
	case "Number", "Integer", "Long", "Short", "Byte", "Float", "Double":
		return "number"
	case "Boolean":
		return "boolean"
	case "Object":
		return "any"
	case "Array":
		return "any[]"
	case "Record":
		return "any"
	}
	if !validIdent(name) || isReservedWord(name) {
		return ""
	}
	return name
}

// seedType maps compiler-provided type text to declaration evidence. The top
// type any carries no information, and compiler debug tables use it for
// locals without a source type, so it must not defeat assignment inference.
func seedType(raw string) string {
	if typ := sanitizeDeclType(raw); typ != "any" {
		return typ
	}
	return ""
}
