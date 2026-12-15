package decomp

import (
	"fmt"
	"slices"
	"strings"

	"github.com/elnx/abdec/internal/isa"
)

// Stable names for values delivered by the generator state machine.
const (
	generatorResumeValue = "$resume"
	generatorResumeMode  = "$resumeMode"
	// generatorIterResultPending marks a suspension that the compiler wrapped
	// with createiterresultobj, i.e. a source-level yield. It lets an
	// undefined value stay visible as `yield undefined` while the unmarked
	// undefined suspension used to prime the generator object is still dropped.
	generatorIterResultPending = "\x00iterresult"
)

// execGeneratorOp handles generator/async state-machine opcodes:
//
//	suspendgenerator <gen>  ; yield/await to the consumer
//	resumegenerator         ; acc receives the value passed to next()/throw()
//	getresumemode           ; acc receives the completion mode (0 next, 1 throw, ...)
//
// The suspension stays visible as the original yield/await expression and the
// resumed value is recovered as a local result (`$awaitN`) where possible.
// The surrounding state-machine guards are removed by finishGenerator. The
// hook declines opcodes it does not own so the normal fallback runs.
func (d *dctx) execGeneratorOp(in *isa.Inst) bool {
	switch baseMnemonic(in.Insn.Mnemonic) {
	case "suspendgenerator":
		d.suspendGenerator(in)
		return true
	case "resumegenerator":
		d.resumeGenerator()
		return true
	case "getresumemode":
		d.need[generatorResumeMode] = true
		d.setAcc(varExpr(generatorResumeMode))
		return true
	case "creategeneratorobj", "createasyncgeneratorobj":
		// State-machine setup for the method's own generator object. It has no
		// source-level value; later instructions only pass it back as the
		// generator register of suspendgenerator/resumegenerator.
		d.setAcc(undefinedExpr())
		return true
	case "createiterresultobj":
		// The iterator result {value, done} is the compiler's representation
		// of a yield; the source-level yield operand is its value register.
		// Lowering to the value keeps `yield <expr>` intact instead of
		// leaking a compiler intrinsic call.
		if regs := regsOf(in); len(regs) > 0 {
			d.setAcc(d.reg(regs[0]))
		} else {
			d.setAcc(undefinedExpr())
		}
		d.generatorPending = generatorIterResultPending
		return true
	case "setgeneratorstate":
		// Internal lifecycle marker; no user-visible effect.
		return true
	}
	return false
}

// nextGeneratorVar allocates a fresh `$awaitN` name. The per-method counter and
// collision check keep names unique even if the method already declares one.
func (d *dctx) nextGeneratorVar(prefix string) string {
	for {
		name := fmt.Sprintf("%s%d", prefix, d.generatorAwaitN)
		d.generatorAwaitN++
		if !validIdent(name) {
			continue
		}
		if d.generatorVars[name] || d.decls[name] || d.need[name] {
			continue
		}
		if d.generatorVars == nil {
			d.generatorVars = map[string]bool{}
		}
		d.generatorVars[name] = true
		return name
	}
}

// suspendGenerator lowers one suspension point. The yielded value is kept as a
// source-level expression so the generator does not lose it:
//
//   - an await already produced by asyncfunctionawaituncaught becomes
//     `let $awaitN = <await expr>;` exactly once and is remembered as the
//     pending resume result;
//   - a plain value becomes `let $resumeN = yield value;`; the fresh name is
//     the pending resume result. Every suspension therefore binds its own
//     resumed value instead of sharing one unassigned marker, which would
//     conflate the values delivered at different yield points;
//   - undefined carries no information and is dropped;
//   - an unresolved intrinsic (Raw) is dropped too: its text can mention
//     temporaries that cleanup cannot traverse, so inlining it would be unsound.
//
// The value delivered on resumption comes from resumegenerator, so acc is reset
// to undefined after the suspension.
func (d *dctx) suspendGenerator(in *isa.Inst) {
	iterResult := d.generatorPending == generatorIterResultPending
	d.generatorPending = ""
	value := d.suspendGeneratorValue(in)
	switch v := value.(type) {
	case *Await:
		name := d.nextGeneratorVar("$await")
		d.setLet(name, v)
		d.generatorPending = name
	case *Raw:
		// Compiler intrinsic; not source information. Consume as a no-op.
	case *ProtocolExpr:
		// Typed compiler intrinsic; same as Raw, consume as a no-op.
	default:
		if c, ok := value.(*Const); ok && c.Text == "undefined" && !iterResult {
			break
		}
		name := d.nextGeneratorVar("$resume")
		d.setLet(name, &Un{Op: "yield ", X: value})
		d.generatorPending = name
	}
	d.setAcc(undefinedExpr())
}

// resumeGenerator binds the value passed to next()/throw() to the source-level
// suspension result. When no result variable was emitted (for example a
// resumption after a dropped undefined suspension), the stable $resume marker
// is kept so unusual or deprecated shapes remain explicit.
func (d *dctx) resumeGenerator() {
	if name := d.generatorPending; name != "" && name != generatorIterResultPending {
		d.generatorPending = ""
		d.setAcc(varExpr(name))
		return
	}
	d.generatorPending = ""
	d.need[generatorResumeValue] = true
	d.setAcc(varExpr(generatorResumeValue))
}

// suspendGeneratorValue returns the value passed to the consumer. The modern
// encoding carries it in the accumulator; the deprecated two-register encoding
// carries the generator in v1 and the value in v2.
func (d *dctx) suspendGeneratorValue(in *isa.Inst) Expr {
	if in.Insn.Acc != isa.AccInOut {
		if regs := regsOf(in); len(regs) >= 2 {
			return d.reg(regs[1])
		}
	}
	return d.acc()
}

// finishGenerator performs the generator/async lowering pass over the emitted
// method body: it removes compiler resume guards, replaces true generator
// throw()/return() paths with explicit markers, and drops synthetic marker
// declarations once nothing references them. Async await guards are removed
// without markers because source await already propagates rejections. It runs
// before the generic cleanup/temp passes so those passes cannot rewrite guard
// operands first.
//
// Residual state-machine semantics: removing a guard for the throw path loses
// the compiler's `.throw()` injection at that suspension point. The marker
// comment keeps that path auditable while the normal next() flow stays clean.
// Guards with user statements, non-exact conditions or a non-empty else are
// left in place so their meaning stays explicit.
func (d *dctx) finishGenerator(stmts []Stmt) []Stmt {
	stmts = d.pruneGeneratorGuardsWith(stmts, awaitAssignedNames(stmts))
	stmts = pruneUnusedResumeLets(stmts)
	if len(d.need) == 0 {
		return stmts
	}
	text := StmtsToString(stmts)
	for _, name := range []string{generatorResumeValue, generatorResumeMode} {
		if d.need[name] && !mentionsIdent(text, name) {
			delete(d.need, name)
		}
	}
	return stmts
}

// pruneGeneratorGuards removes compiler resume-mode guards from every nested
// statement list and leaves a marker comment in their place unless they are
// async await machinery.
func (d *dctx) pruneGeneratorGuards(stmts []Stmt) []Stmt {
	return d.pruneGeneratorGuardsWith(stmts, awaitAssignedNames(stmts))
}

func (d *dctx) pruneGeneratorGuardsWith(stmts []Stmt, awaitVars map[string]bool) []Stmt {
	out := make([]Stmt, 0, len(stmts))
	for _, s := range stmts {
		switch x := s.(type) {
		case *If:
			x.Then = d.pruneGeneratorGuardsWith(x.Then, awaitVars)
			x.Else = d.pruneGeneratorGuardsWith(x.Else, awaitVars)
			if kind, mode, isConst, ok := classifyGeneratorResumeGuard(x); ok {
				if !d.suppressGeneratorGuardMarker(generatorGuardValue(x.Then[0])) {
					out = append(out, &Comment{Text: generatorGuardMarker(kind, mode, isConst)})
				}
				continue
			}
			if _, ok := d.classifyAsyncRenamedGuard(x, awaitVars); ok {
				continue
			}
		case *While:
			x.Body = d.pruneGeneratorGuardsWith(x.Body, awaitVars)
		case *DoWhile:
			x.Body = d.pruneGeneratorGuardsWith(x.Body, awaitVars)
		case *For:
			x.Init = d.pruneGeneratorGuardsWith(x.Init, awaitVars)
			x.Post = d.pruneGeneratorGuardsWith(x.Post, awaitVars)
			x.Body = d.pruneGeneratorGuardsWith(x.Body, awaitVars)
		case *ForOf:
			x.Body = d.pruneGeneratorGuardsWith(x.Body, awaitVars)
		case *Switch:
			for i := range x.Cases {
				x.Cases[i].Body = d.pruneGeneratorGuardsWith(x.Cases[i].Body, awaitVars)
			}
		case *Try:
			x.Body = d.pruneGeneratorGuardsWith(x.Body, awaitVars)
			for i := range x.Catches {
				x.Catches[i].Body = d.pruneGeneratorGuardsWith(x.Catches[i].Body, awaitVars)
			}
			x.Finally = d.pruneGeneratorGuardsWith(x.Finally, awaitVars)
		}
		out = append(out, s)
	}
	return out
}

// awaitAssignedNames collects the local names bound to an await result. The
// compiler state machine may rename `$awaitN` to a source debug local before
// guard pruning, so the guard's thrown/returned variable cannot be recognized
// by its synthetic spelling alone.
func awaitAssignedNames(stmts []Stmt) map[string]bool {
	names := map[string]bool{}
	yieldNames := map[string]bool{}
	peel := func(e Expr) Expr {
		for {
			c, ok := e.(*Cast)
			if !ok {
				return e
			}
			e = c.X
		}
	}
	isAwaitValue := func(e Expr) bool {
		_, ok := peel(e).(*Await)
		return ok
	}
	isYieldValue := func(e Expr) bool {
		u, ok := peel(e).(*Un)
		return ok && strings.TrimSpace(u.Op) == "yield"
	}
	var visit func([]Stmt)
	visit = func(list []Stmt) {
		for _, s := range list {
			switch x := s.(type) {
			case *Let:
				if isAwaitValue(x.Value) {
					names[x.Name] = true
				} else if isYieldValue(x.Value) {
					yieldNames[x.Name] = true
				}
			case *Assign:
				if v, ok := x.Target.(*Var); ok {
					if isAwaitValue(x.Value) {
						names[v.Name] = true
					} else if isYieldValue(x.Value) {
						yieldNames[v.Name] = true
					}
				}
			case *If:
				visit(x.Then)
				visit(x.Else)
			case *While:
				visit(x.Body)
			case *DoWhile:
				visit(x.Body)
			case *For:
				visit(x.Init)
				visit(x.Post)
				visit(x.Body)
			case *ForOf:
				visit(x.Body)
			case *Switch:
				for _, c := range x.Cases {
					visit(c.Body)
				}
			case *Try:
				visit(x.Body)
				for _, c := range x.Catches {
					visit(c.Body)
				}
				visit(x.Finally)
			}
		}
	}
	visit(stmts)
	for name := range yieldNames {
		delete(names, name)
	}
	return names
}

// pruneUnusedResumeLets keeps the suspension visible when the value delivered
// back into a yield or await is never read. suspendGenerator binds every plain
// yield to a fresh `$resumeN` and every await to a fresh `$awaitN`; when the
// result is discarded the same statement renders as a bare `yield`/`await`,
// preserving suspension order and rejection semantics. The read set is
// computed once over the whole method, because a resumed value bound in a
// nested block can be read after it. Raw expression text is included because
// it renders verbatim and can mention the local without a Var node.
func pruneUnusedResumeLets(stmts []Stmt) []Stmt {
	refs := generatorBodyRefs(stmts)
	return pruneResumeLetsList(stmts, refs)
}

// generatorBodyRefs collects every identifier mentioned by the statement tree
// that can refer to a local. Unlike the generic cleanup use counter it walks
// Cast nodes and raw expression text, so a resumed value nested in a cast or an
// unresolved intrinsic is never pruned from under its read.
func generatorBodyRefs(stmts []Stmt) map[string]bool {
	refs := map[string]bool{}
	var walkExpr func(Expr)
	walkExpr = func(e Expr) {
		switch x := e.(type) {
		case nil, *Const:
		case *Var:
			refs[x.Name] = true
		case *Raw:
			for _, tok := range identTokens(x.Text) {
				refs[tok] = true
			}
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
	walk := func(list []Stmt) {}
	walk = func(list []Stmt) {
		for _, s := range list {
			switch x := s.(type) {
			case *Let:
				walkExpr(x.Value)
			case *Assign:
				walkExpr(x.Target)
				walkExpr(x.Value)
			case *ExprStmt:
				walkExpr(x.Value)
			case *Return:
				walkExpr(x.Value)
			case *Throw:
				walkExpr(x.Value)
			case *If:
				walkExpr(x.Cond)
				walk(x.Then)
				walk(x.Else)
			case *While:
				walkExpr(x.Cond)
				walk(x.Body)
			case *DoWhile:
				walk(x.Body)
				walkExpr(x.Cond)
			case *For:
				walk(x.Init)
				walkExpr(x.Cond)
				walk(x.Post)
				walk(x.Body)
			case *ForOf:
				walkExpr(x.Iterable)
				walk(x.Body)
			case *Switch:
				walkExpr(x.Discriminant)
				for _, c := range x.Cases {
					walkExpr(c.Value)
					walk(c.Body)
				}
			case *Try:
				walk(x.Body)
				for _, c := range x.Catches {
					walk(c.Body)
				}
				walk(x.Finally)
			case *RawStmt:
				for _, tok := range identTokens(x.Text) {
					refs[tok] = true
				}
			}
		}
	}
	walk(stmts)
	return refs
}

func pruneResumeLetsList(stmts []Stmt, refs map[string]bool) []Stmt {
	out := make([]Stmt, 0, len(stmts))
	for _, s := range stmts {
		switch x := s.(type) {
		case *If:
			x.Then = pruneResumeLetsList(x.Then, refs)
			x.Else = pruneResumeLetsList(x.Else, refs)
		case *While:
			x.Body = pruneResumeLetsList(x.Body, refs)
		case *DoWhile:
			x.Body = pruneResumeLetsList(x.Body, refs)
		case *For:
			x.Init = pruneResumeLetsList(x.Init, refs)
			x.Post = pruneResumeLetsList(x.Post, refs)
			x.Body = pruneResumeLetsList(x.Body, refs)
		case *ForOf:
			x.Body = pruneResumeLetsList(x.Body, refs)
		case *Switch:
			for i := range x.Cases {
				x.Cases[i].Body = pruneResumeLetsList(x.Cases[i].Body, refs)
			}
		case *Try:
			x.Body = pruneResumeLetsList(x.Body, refs)
			for i := range x.Catches {
				x.Catches[i].Body = pruneResumeLetsList(x.Catches[i].Body, refs)
			}
			x.Finally = pruneResumeLetsList(x.Finally, refs)
		case *Let:
			if (isResumeResultName(x.Name) || isAwaitResultName(x.Name)) &&
				x.Value != nil && !refs[x.Name] {
				out = append(out, &ExprStmt{Value: x.Value})
				continue
			}
		}
		out = append(out, s)
	}
	return out
}

// generatorGuardValue returns the thrown or returned expression of a single-
// statement resume guard body.
func generatorGuardValue(stmt Stmt) Expr {
	switch s := stmt.(type) {
	case *Throw:
		return s.Value
	case *Return:
		return s.Value
	}
	return nil
}

// classifyAsyncRenamedGuard recognizes an async state-machine resume guard
// whose resumed await value was renamed to a source debug local before guard
// pruning. The await-bound variable set separates await machinery from yield
// resume guards in async generators, so only the await guard is removed
// without a marker, just like the synthetic `$awaitN` form.
func (d *dctx) classifyAsyncRenamedGuard(s *If, awaitVars map[string]bool) (generatorGuardKind, bool) {
	if d == nil || !d.isAsyncMethod() {
		return generatorGuardNone, false
	}
	if len(s.Else) != 0 || len(s.Then) != 1 {
		return generatorGuardNone, false
	}
	_, mode, isConst, ok := resumeGuardComparison(s.Cond)
	if !ok || !isConst {
		return generatorGuardNone, false
	}
	var value Expr
	var kind generatorGuardKind
	switch body := s.Then[0].(type) {
	case *Throw:
		value, kind = body.Value, generatorGuardThrow
	case *Return:
		value, kind = body.Value, generatorGuardReturn
	default:
		return generatorGuardNone, false
	}
	v, ok := value.(*Var)
	if !ok || !awaitVars[v.Name] {
		return generatorGuardNone, false
	}
	if mode%2 == 0 && kind != generatorGuardReturn {
		return generatorGuardNone, false
	}
	if mode%2 == 1 && kind != generatorGuardThrow {
		return generatorGuardNone, false
	}
	return kind, true
}

// isGeneratorResumeGuard reports whether an if statement is one of the
// compiler-generated resume dispatch guards. The comparison constant may be
// any nonnegative mode (even for return, odd for throw); see
// classifyGeneratorResumeGuard for the exact shape.
func isGeneratorResumeGuard(s *If) bool {
	_, _, _, ok := classifyGeneratorResumeGuard(s)
	return ok
}

func isGeneratorResumeValue(e Expr) bool {
	v, ok := e.(*Var)
	if !ok {
		return false
	}
	return v.Name == generatorResumeValue || isAwaitResultName(v.Name) || isResumeResultName(v.Name)
}

// isAwaitResultName matches the `$awaitN` names allocated by nextGeneratorVar.
func isAwaitResultName(name string) bool {
	return numberedGeneratorName(name, "$await")
}

// isResumeResultName matches the `$resumeN` names allocated for the values
// delivered back into a suspension. The stable `$resume` fallback marker is
// matched separately because it carries no digits.
func isResumeResultName(name string) bool {
	return numberedGeneratorName(name, "$resume")
}

func numberedGeneratorName(name, prefix string) bool {
	rest, ok := strings.CutPrefix(name, prefix)
	if !ok || rest == "" {
		return false
	}
	for i := range len(rest) {
		if rest[i] < '0' || rest[i] > '9' {
			return false
		}
	}
	return true
}

// mentionsIdent reports whether text mentions name as a whole identifier, so
// checking $resume does not match $resumeMode.
func mentionsIdent(text, name string) bool {
	if name == "" {
		return false
	}
	for off := 0; off < len(text); {
		i := strings.Index(text[off:], name)
		if i < 0 {
			return false
		}
		start := off + i
		end := start + len(name)
		before := start == 0 || !identByte(text[start-1])
		after := end == len(text) || !identByte(text[end])
		if before && after {
			return true
		}
		off = start + 1
	}
	return false
}

func identByte(c byte) bool {
	return c == '_' || c == '$' ||
		c >= 'a' && c <= 'z' || c >= 'A' && c <= 'Z' ||
		c >= '0' && c <= '9'
}

// stmtsHaveAwait reports whether any statement contains an await expression.
// It is used to render `async` on the reconstructed method signature.
func stmtsHaveAwait(stmts []Stmt) bool {
	for _, s := range stmts {
		switch x := s.(type) {
		case *Let:
			if exprHasAwait(x.Value) {
				return true
			}
		case *Assign:
			if exprHasAwait(x.Target) || exprHasAwait(x.Value) {
				return true
			}
		case *ExprStmt:
			if exprHasAwait(x.Value) {
				return true
			}
		case *Return:
			if exprHasAwait(x.Value) {
				return true
			}
		case *Throw:
			if exprHasAwait(x.Value) {
				return true
			}
		case *If:
			if exprHasAwait(x.Cond) || stmtsHaveAwait(x.Then) || stmtsHaveAwait(x.Else) {
				return true
			}
		case *While:
			if exprHasAwait(x.Cond) || stmtsHaveAwait(x.Body) {
				return true
			}
		case *DoWhile:
			if exprHasAwait(x.Cond) || stmtsHaveAwait(x.Body) {
				return true
			}
		case *For:
			if stmtsHaveAwait(x.Init) || exprHasAwait(x.Cond) ||
				stmtsHaveAwait(x.Post) || stmtsHaveAwait(x.Body) {
				return true
			}
		case *ForOf:
			if exprHasAwait(x.Iterable) || stmtsHaveAwait(x.Body) {
				return true
			}
		case *Switch:
			if exprHasAwait(x.Discriminant) {
				return true
			}
			for _, c := range x.Cases {
				if exprHasAwait(c.Value) || stmtsHaveAwait(c.Body) {
					return true
				}
			}
		case *Try:
			if stmtsHaveAwait(x.Body) {
				return true
			}
			for _, c := range x.Catches {
				if stmtsHaveAwait(c.Body) {
					return true
				}
			}
			if stmtsHaveAwait(x.Finally) {
				return true
			}
		}
	}
	return false
}

func exprHasAwait(e Expr) bool {
	switch x := e.(type) {
	case nil, *Const, *Var, *Raw:
		return false
	case *Await:
		return true
	case *Cast:
		return exprHasAwait(x.X)
	case *ProtocolExpr:
		return exprHasAwait(x.Target)
	case *Prop:
		return exprHasAwait(x.Obj)
	case *Index:
		return exprHasAwait(x.Obj) || exprHasAwait(x.Idx)
	case *Call:
		if exprHasAwait(x.Callee) {
			return true
		}
		if slices.ContainsFunc(x.Args, exprHasAwait) {
			return true
		}
	case *New:
		if exprHasAwait(x.Callee) {
			return true
		}
		if slices.ContainsFunc(x.Args, exprHasAwait) {
			return true
		}
	case *Bin:
		return exprHasAwait(x.L) || exprHasAwait(x.R)
	case *Un:
		return exprHasAwait(x.X)
	case *Ternary:
		return exprHasAwait(x.Cond) || exprHasAwait(x.Then) || exprHasAwait(x.Else)
	case *ObjectLit:
		for _, f := range x.Fields {
			if exprHasAwait(f.Value) {
				return true
			}
		}
	case *ArrayLit:
		if slices.ContainsFunc(x.Elems, exprHasAwait) {
			return true
		}
	}
	return false
}
