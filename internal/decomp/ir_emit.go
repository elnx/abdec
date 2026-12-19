package decomp

import (
	"fmt"
	"slices"
	"strings"
)

// This file renders the value IR back to the existing Expr/Stmt AST. Pure
// values are inlined at their uses. Values whose evaluation must stay at a
// specific point (calls, new, awaits, property/index reads, conversions and
// object identities) are materialized into compiler temporaries in program
// order. Register copies are transparent: they only exist to give each write a
// distinct value ID.

// irEmitter renders one lifted method.
type irEmitter struct {
	d    *dctx
	meth *irMethod

	// seedFor reserves, per conditional node, the accumulator Phi that gets a
	// pre-branch seed binding. seedDone records the Phis already bound while
	// emitting. Reserving at planning time keeps a nested conditional that
	// shares the join from declaring the variable in an inner scope.
	seedFor  map[*region]*irPhi
	seedDone map[*irPhi]bool

	// loop is the innermost loop region being emitted; its parent chain
	// follows nested loops. It turns backedge/exit edges into continue/break
	// statements with the right Phi writes.
	loop *irLoopCtx

	// Try support. bridge lists compiler finalizer completion-bridge blocks
	// that emit no source statements. contStack contains the continuation
	// block targets of enclosing try regions, and tryBlockStack contains the
	// block leaves owned by each active try (used to prove a nested arm exit
	// only skips empty continuation blocks).
	bridge        map[int]bool
	contStack     []int
	tryBlockStack []map[int]bool

	// condUsed lists values that are branch conditions, so an effectful call
	// whose value is only observed by the branch is materialized before the
	// condition instead of being emitted twice (statement and inline test).
	condUsed map[*irValue]bool
}

// emitIR materializes the planned values and emits the effect statements of
// meth into d.stmts. It returns false only for a malformed IR instruction or a
// region tree the IR code generator cannot render. With a CFG-derived region
// tree the emitter walks regions only; a synthetic method without one falls
// back to a straight block walk so unit tests can build IR by hand.
func emitIR(d *dctx, meth *irMethod) bool {
	if d == nil || meth == nil {
		return false
	}
	irPlanMaterialization(meth)
	e := &irEmitter{d: d, meth: meth, condUsed: map[*irValue]bool{}}
	for _, b := range meth.Blocks {
		if b != nil && b.Cond != nil {
			e.condUsed[b.Cond] = true
		}
	}
	if d.cfg != nil && len(d.cfg.tries) != 0 {
		bridge, ok := irFinalizerBridge(d.cfg)
		if !ok {
			return false
		}
		e.bridge = bridge
	}
	e.planLexDecls()
	irPlanDebugNames(d, meth)
	e.planPhiNames()
	if d.cfg != nil && d.regions != nil && len(meth.Blocks) == len(d.cfg.blocks) {
		e.planPhiSeeds(d.regions)
		return e.emitRegion(d.regions, len(meth.Blocks))
	}
	for _, b := range meth.Blocks {
		for _, in := range b.Insns {
			if !e.emitInsn(in) {
				return false
			}
		}
	}
	return true
}

// planPhiNames gives every Phi its emitted variable and makes sure the variable
// is declared at method entry. A register Phi reuses the register name, so a
// local register joins the declaration list; an accumulator Phi gets a fresh
// compiler accumulator temporary that is declared at entry unless a seed
// binding declares it in the scope of its conditional. Assigning a Phi inside a
// branch therefore never declares the variable there.
func (e *irEmitter) planPhiNames() {
	numVRegs := -1
	if e.meth.m != nil && e.meth.m.Code != nil {
		numVRegs = int(e.meth.m.Code.NumVRegs)
	}
	for _, b := range e.meth.Blocks {
		for _, phi := range b.Phis {
			if phi.Result == nil {
				continue
			}
			if phi.Acc {
				name := phi.Result.prefName
				if name != "" {
					// A stable debug local owns the merged accumulator
					// value. Keep the entry declaration fallback; a seed or
					// loop preheader binding replaces it with an inline Let.
					e.d.markDebugNameUsed(name)
					e.d.need[name] = true
				} else {
					// Keep the emitter's accumulator naming convention so the
					// short-circuit post pass recognizes the merged value.
					name = fmt.Sprintf("$acc%d", e.d.tempN)
					e.d.tempN++
					e.d.need[name] = true
				}
				phi.Result.name = name
				phi.Result.hasName = true
				continue
			}
			name := e.d.regName(phi.Reg)
			named := false
			if p := phi.Result.prefName; p != "" && p != name {
				name = p
				named = true
			}
			phi.Result.name = name
			phi.Result.hasName = true
			if named {
				e.d.markDebugNameUsed(name)
			}
			// A local register is declared by resultDecls; an argument
			// register is bound from args and must not be redeclared.
			if !named && (numVRegs < 0 || phi.Reg < uint32(numVRegs)) {
				e.d.used[phi.Reg] = true
			}
		}
	}
}

// irPlanMaterialization decides which values get a temporary. The rules are:
//
//   - effectful instructions always execute at their definition point;
//   - ordered values (property/index reads, conversions) are hoisted when
//     they are used more than once or when an effectful instruction separates
//     their definition from every use;
//   - object/array identities are hoisted when they are used more than once,
//     because inlining would create two objects.
//
// Register copies are looked through, so a property read stored into a
// register and consumed after a call is still hoisted before the call.
func irPlanMaterialization(meth *irMethod) {
	for _, v := range meth.Values {
		in := v.Def
		if in == nil || in.op == irOpCopy {
			continue
		}
		if in.effect {
			v.materialize = true
			continue
		}
		ordered := irValueOrdered(v)
		if !ordered && !v.identity {
			continue
		}
		uses := v.effectiveUses()
		if len(uses) == 0 {
			continue
		}
		// An ordered value that feeds a Phi is evaluated at its definition
		// point. Inlining it into the arm-end assignment would move the read
		// across every statement in between.
		if ordered {
			for _, u := range uses {
				if u.op == irOpPhi || (u.op == irOpCopy && u.pin) {
					v.materialize = true
					break
				}
			}
			if v.materialize {
				continue
			}
		}
		if len(uses) > 1 {
			v.materialize = true
			continue
		}
		if v.identity {
			// An object literal used as a store target must be materialized:
			// "{} .x = 1" is not valid statement syntax.
			switch uses[0].op {
			case irOpStoreProp, irOpStoreIndex:
				v.materialize = true
				continue
			}
			if uses[0].op == irOpCopy && uses[0].pin {
				v.materialize = true
				continue
			}
		}
		first := uses[0].index
		for _, b := range meth.Blocks {
			for _, other := range b.Insns {
				if other.index > in.index && other.index < first && other.effect {
					v.materialize = true
					break
				}
			}
		}
	}
	// A property read or conversion that feeds a loop-header Phi from its
	// backedge can stay inline when it is defined in the latch block with no
	// later statement on that edge; the arm-end rule above is for acyclic
	// joins. Processing in reverse definition order lets a later value in the
	// same block relax first so the earlier check sees the final decisions.
	for _, v := range slices.Backward(meth.Values) {

		if v == nil || !v.ordered || !v.materialize || v.Def == nil || v.Def.effect {
			continue
		}
		if irOrderedLoopPhiSafe(meth, v, v.Def) {
			v.materialize = false
		}
	}
}

func (e *irEmitter) emitInsn(in *irInsn) bool {
	switch in.op {
	case irOpCopy:
		if !in.pin {
			return true
		}
		if len(in.args) == 0 || in.result == nil {
			return false
		}
		name := in.result.name
		if name == "" {
			name = e.d.regName(in.reg)
		}
		value := e.expr(in.args[0])
		if v, ok := value.(*Var); ok && v.Name == name {
			return true
		}
		e.d.emit(&Assign{Target: varExpr(name), Value: value})
	case irOpStoreProp:
		if len(in.args) < 2 {
			return false
		}
		e.d.emit(&Assign{
			Target: &Prop{Obj: e.expr(in.args[0]), Name: in.name},
			Value:  e.expr(in.args[1]),
		})
	case irOpStoreIndex:
		if len(in.args) < 3 {
			return false
		}
		e.d.emit(&Assign{
			Target: &Index{Obj: e.expr(in.args[0]), Idx: e.expr(in.args[1])},
			Value:  e.expr(in.args[2]),
		})
	case irOpStoreGlobal:
		if len(in.args) < 1 {
			return false
		}
		e.d.emit(&Assign{Target: globalName(in.name), Value: e.expr(in.args[0])})
	case irOpStoreModule:
		if len(in.args) < 1 {
			return false
		}
		var target Expr
		if in.name != "" {
			target = &Prop{Obj: varExpr("exports"), Name: in.name}
		} else {
			target = &Index{Obj: varExpr("$module"), Idx: intExpr(in.imm)}
		}
		e.d.emit(&Assign{Target: target, Value: e.expr(in.args[0])})
	case irOpLexStore:
		if len(in.args) < 1 || in.name == "" {
			return false
		}
		e.requireLexDecl(in)
		e.d.emit(&Assign{Target: varExpr(in.name), Value: e.expr(in.args[0])})
	case irOpLexLoad:
		if in.name == "" {
			return false
		}
		e.requireLexDecl(in)
		if in.result != nil && in.result.materialize {
			e.materialize(in)
		}
	case irOpThrow:
		var value Expr
		if len(in.args) > 0 {
			value = e.expr(in.args[0])
		}
		e.d.emit(&Throw{Value: value})
	case irOpReturn:
		if len(in.args) == 0 {
			e.d.emit(&Return{})
		} else {
			e.d.emit(&Return{Value: e.expr(in.args[0])})
		}
	case irOpEffect:
		e.d.emit(&ExprStmt{Value: in.expr})
	case irOpCall, irOpNew, irOpAwait:
		if !in.effect {
			if in.result != nil && in.result.materialize {
				e.materialize(in)
			}
			return true
		}
		if in.result == nil || (len(in.result.effectiveUses()) == 0 && !e.condUsed[in.result]) {
			e.d.emit(&ExprStmt{Value: e.valueExpr(in)})
			return true
		}
		e.materialize(in)
	default:
		if in.result != nil && in.result.materialize {
			e.materialize(in)
		}
	}
	return true
}

// materialize emits a Let for the value defined by in. The expression is built
// before the name is assigned so recursive rendering cannot observe the
// temporary it is defining.
func (e *irEmitter) materialize(in *irInsn) {
	v := in.result
	if v == nil || v.hasName {
		return
	}
	expr := e.valueExpr(in)
	name := e.d.temp()
	if p := v.prefName; p != "" && !e.d.need[p] {
		name = p
	}
	v.name = name
	v.hasName = true
	e.d.setLet(name, expr)
}

// valueExpr renders the direct expression produced by in. Infinite recursion
// is impossible because every value is defined before its uses.
func (e *irEmitter) valueExpr(in *irInsn) Expr {
	switch in.op {
	case irOpCall:
		return e.callExpr(in)
	case irOpNew:
		if len(in.args) == 0 {
			return &Raw{Text: "new /* missing callee */"}
		}
		return &New{Callee: e.expr(in.args[0]), Args: e.exprs(in.args[1:])}
	case irOpAwait:
		if len(in.args) == 0 {
			return &Await{X: undefinedExpr()}
		}
		return &Await{X: e.expr(in.args[0])}
	}
	return e.expr(in.result)
}

// expr renders a value. A materialized value is a plain variable reference;
// everything else is inlined recursively.
func (e *irEmitter) expr(v *irValue) Expr {
	if v == nil {
		return undefinedExpr()
	}
	if v.hasName {
		return varExpr(v.name)
	}
	in := v.Def
	if in == nil {
		return undefinedExpr()
	}
	switch in.op {
	case irOpConst:
		return in.expr
	case irOpReg:
		return varExpr(in.name)
	case irOpCopy:
		if len(in.args) == 0 {
			return undefinedExpr()
		}
		return e.expr(in.args[0])
	case irOpBin:
		if len(in.args) < 2 {
			return undefinedExpr()
		}
		bin := &Bin{Op: in.name, L: e.expr(in.args[0]), R: e.expr(in.args[1])}
		if v, ok := evalConstExpr(bin); ok && v.kind == constBool {
			return boolExpr(v.b)
		}
		return bin
	case irOpUn:
		if len(in.args) == 0 {
			return undefinedExpr()
		}
		return &Un{Op: in.name, X: e.expr(in.args[0])}
	case irOpProp:
		if len(in.args) == 0 {
			return undefinedExpr()
		}
		return &Prop{Obj: e.expr(in.args[0]), Name: in.name}
	case irOpIndex:
		if len(in.args) < 2 {
			return undefinedExpr()
		}
		return &Index{Obj: e.expr(in.args[0]), Idx: e.expr(in.args[1])}
	case irOpObject, irOpArray:
		return in.expr
	case irOpMethod, irOpField, irOpClass:
		return e.entityExpr(in)
	case irOpLexLoad:
		if in.name == "" {
			return undefinedExpr()
		}
		e.requireLexDecl(in)
		return varExpr(in.name)
	case irOpCall, irOpNew, irOpAwait:
		return e.valueExpr(in)
	}
	return undefinedExpr()
}

// requireLexDecl declares a lexical memory cell when the lifter marked it as a
// method-local/alias cell, or when a synthetic IR instruction uses the
// conventional $lex/$capture spelling.
func (e *irEmitter) requireLexDecl(in *irInsn) {
	if e == nil || e.d == nil || in == nil || in.name == "" {
		return
	}
	if in.lexDecl || strings.HasPrefix(in.name, "$lex") || strings.HasPrefix(in.name, "$capture") {
		e.d.need[in.name] = true
	}
}

// planLexDecls emits one method-entry declaration for every lexical memory cell
// that must be bound in this method. The declaration lives in the statement
// list so it stays visible across branches and loops; d.need is still recorded
// so the binding is tracked like other synthetic names.
func (e *irEmitter) planLexDecls() {
	if e == nil || e.d == nil || e.meth == nil {
		return
	}
	for _, b := range e.meth.Blocks {
		if b == nil {
			continue
		}
		for _, in := range b.Insns {
			if in == nil || (in.op != irOpLexLoad && in.op != irOpLexStore) || in.name == "" {
				continue
			}
			if !(in.lexDecl || strings.HasPrefix(in.name, "$lex") || strings.HasPrefix(in.name, "$capture")) {
				continue
			}
			e.d.need[in.name] = true
			if e.d.decls[in.name] {
				continue
			}
			e.d.declare(in.name)
			e.d.emit(&Let{Name: in.name, Type: "any", Decl: true})
		}
	}
}

// entityExpr renders a method/field/class reference. The name is resolved now,
// through the dctx method-name cache, so a reference matches its definition.
// Unresolved entities fall back to the legacy expression or to the same
// placeholder the old emitter used.
func (e *irEmitter) entityExpr(in *irInsn) Expr {
	if name := e.d.irEntityName(in.entity); name != "" {
		return varExpr(name)
	}
	if in.name != "" {
		return varExpr(in.name)
	}
	if in.expr != nil {
		return in.expr
	}
	switch in.op {
	case irOpClass:
		return varExpr("$class")
	case irOpField:
		return varExpr("$field")
	default:
		return varExpr("$func")
	}
}

func (e *irEmitter) exprs(values []*irValue) []Expr {
	if len(values) == 0 {
		return nil
	}
	out := make([]Expr, len(values))
	for i, v := range values {
		out[i] = e.expr(v)
	}
	return out
}

// callExpr reconstructs a call. For callthis* the callee and receiver are
// separate when the callee is a plain function: f.call(this, args). When the
// callee is a property/index read, the receiver is already the object of that
// access and rendering f.m(args) keeps the method-call shape.
func (e *irEmitter) callExpr(in *irInsn) Expr {
	if in.name != "" {
		return &Call{Callee: &Prop{Obj: e.expr(in.recv), Name: in.name}, Args: e.exprs(in.args)}
	}
	if len(in.args) == 0 {
		return &Call{}
	}
	callee := e.expr(in.args[0])
	args := e.exprs(in.args[1:])
	if in.recv != nil {
		switch callee.(type) {
		case *Prop, *Index:
			return &Call{Callee: callee, Args: args}
		default:
			return &Call{
				Callee: &Prop{Obj: callee, Name: "call"},
				Args:   append([]Expr{e.expr(in.recv)}, args...),
			}
		}
	}
	return &Call{Callee: callee, Args: args}
}
