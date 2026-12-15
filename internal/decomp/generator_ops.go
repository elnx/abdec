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
		if c, ok := value.(*Const); ok && c.Text == "undefined" {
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
	if d.generatorPending != "" {
		name := d.generatorPending
		d.generatorPending = ""
		d.setAcc(varExpr(name))
		return
	}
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
	stmts = d.pruneGeneratorGuards(stmts)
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
	out := make([]Stmt, 0, len(stmts))
	for _, s := range stmts {
		switch x := s.(type) {
		case *If:
			x.Then = d.pruneGeneratorGuards(x.Then)
			x.Else = d.pruneGeneratorGuards(x.Else)
			if kind, mode, isConst, ok := classifyGeneratorResumeGuard(x); ok {
				if !d.suppressGeneratorGuardMarker(generatorGuardValue(x.Then[0])) {
					out = append(out, &Comment{Text: generatorGuardMarker(kind, mode, isConst)})
				}
				continue
			}
		case *While:
			x.Body = d.pruneGeneratorGuards(x.Body)
		case *DoWhile:
			x.Body = d.pruneGeneratorGuards(x.Body)
		case *For:
			x.Init = d.pruneGeneratorGuards(x.Init)
			x.Post = d.pruneGeneratorGuards(x.Post)
			x.Body = d.pruneGeneratorGuards(x.Body)
		case *ForOf:
			x.Body = d.pruneGeneratorGuards(x.Body)
		case *Switch:
			for i := range x.Cases {
				x.Cases[i].Body = d.pruneGeneratorGuards(x.Cases[i].Body)
			}
		case *Try:
			x.Body = d.pruneGeneratorGuards(x.Body)
			for i := range x.Catches {
				x.Catches[i].Body = d.pruneGeneratorGuards(x.Catches[i].Body)
			}
			x.Finally = d.pruneGeneratorGuards(x.Finally)
		}
		out = append(out, s)
	}
	return out
}

// pruneUnusedResumeLets keeps the suspension visible when the value delivered
// back into a yield is never read. suspendGenerator binds every plain yield to
// a fresh `$resumeN`, which is exactly what a suspension whose result is used
// needs; for a discarded result the same statement renders as a bare yield.
// The read set is computed once over the whole method, because a resumed value
// bound in a nested block can be read after it.
func pruneUnusedResumeLets(stmts []Stmt) []Stmt {
	reads := map[string]int{}
	for _, s := range stmts {
		collectUses(s, reads)
	}
	raw := identTokens(rawText(stmts))
	return pruneResumeLetsList(stmts, reads, raw)
}

func pruneResumeLetsList(stmts []Stmt, reads map[string]int, raw []string) []Stmt {
	out := make([]Stmt, 0, len(stmts))
	for _, s := range stmts {
		switch x := s.(type) {
		case *If:
			x.Then = pruneResumeLetsList(x.Then, reads, raw)
			x.Else = pruneResumeLetsList(x.Else, reads, raw)
		case *While:
			x.Body = pruneResumeLetsList(x.Body, reads, raw)
		case *DoWhile:
			x.Body = pruneResumeLetsList(x.Body, reads, raw)
		case *For:
			x.Init = pruneResumeLetsList(x.Init, reads, raw)
			x.Post = pruneResumeLetsList(x.Post, reads, raw)
			x.Body = pruneResumeLetsList(x.Body, reads, raw)
		case *ForOf:
			x.Body = pruneResumeLetsList(x.Body, reads, raw)
		case *Switch:
			for i := range x.Cases {
				x.Cases[i].Body = pruneResumeLetsList(x.Cases[i].Body, reads, raw)
			}
		case *Try:
			x.Body = pruneResumeLetsList(x.Body, reads, raw)
			for i := range x.Catches {
				x.Catches[i].Body = pruneResumeLetsList(x.Catches[i].Body, reads, raw)
			}
			x.Finally = pruneResumeLetsList(x.Finally, reads, raw)
		case *Let:
			if isResumeResultName(x.Name) && x.Value != nil && reads[x.Name] == 0 &&
				!slices.Contains(raw, x.Name) {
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
