package decomp

import (
	"fmt"
	"strings"

	"github.com/elnx/abdec/internal/abc"
)

// provenCaptureBindings lists capture aliases declared or used by m whose
// captured origin is proven to be a bound outer value: either a defining
// method's argument or a lexical slot the defining method assigned (named or
// unnamed). The audit uses this to distinguish a genuine closure capture from
// an uninitialized decompiler placeholder.
func provenCaptureBindings(f *abc.File, m *abc.Method, res *Result) map[string]bool {
	out := map[string]bool{}
	if f == nil || m == nil || res == nil || m.Code == nil {
		return out
	}
	wanted := declaredCaptureNames(res)
	if len(wanted) == 0 {
		return out
	}
	graph := methodClosureGraph(f, m)
	if graph == nil {
		return out
	}
	chain := graph.captures[m.ID]
	if chain == nil {
		return out
	}
	c := f.ClassAt(m.ClassID)
	if c == nil {
		return out
	}
	// First map every candidate alias spelling to its origin slot. Only names
	// actually declared by m are materialized, keeping this cheap for the vast
	// majority of methods with no capture aliases.
	origins := map[string][]lexOwnSlotKey{}
	note := func(name string, key lexOwnSlotKey) {
		if name == "" || !wanted[name] {
			return
		}
		origins[name] = append(origins[name], key)
	}
	legacyCache := map[uint32]bool{}
	legacyOf := func(om *abc.Method) bool {
		if om == nil {
			return false
		}
		if v, ok := legacyCache[om.ID]; ok {
			return v
		}
		v := methodHasCapturedOwnLocals(f, om)
		legacyCache[om.ID] = v
		return v
	}
	for level := range chain.levels {
		var origin lexFrameOrigin
		if level < len(chain.origins) {
			origin = chain.origins[level]
		}
		if !origin.valid {
			continue
		}
		om := methodByIDIn(c, origin.method)
		legacy := legacyOf(om)
		envIdx := origin.env
		if legacy {
			envIdx++
		}
		slots := map[int]bool{}
		for slot := range chain.levels[level] {
			slots[slot] = true
		}
		if level < len(chain.seen) {
			for slot := range chain.seen[level] {
				slots[slot] = true
			}
		}
		for slot := range slots {
			key := lexOwnSlotKey{method: origin.method, off: origin.off, slot: slot}
			raw := chain.levels[level][slot]
			generic := chain.isGeneric(level, slot)
			touched := chain.seenAt(level, slot)
			if raw != "" {
				note(lexAliasBase(raw, lexAliasKey{captured: true, level: level, slot: slot}), key)
				if level == 0 && slot == 0 {
					note(fmt.Sprintf("$capture_%s_l0s0", lexAliasToken(raw)), key)
				}
				if generic {
					note(lexAliasBase(raw, lexAliasKey{env: envIdx, slot: slot}), key)
				} else if candidate := lexAliasBase(raw, lexAliasKey{env: envIdx, slot: slot}); wanted[candidate] &&
					lexSourceName(raw) && raw != "this" && raw != "args" &&
					raw != "arguments" && !strings.HasPrefix(raw, "$") &&
					methodStaticNameCollides(om, raw) {
					note(candidate, key)
				}
			} else if touched {
				if !legacy {
					note(fmt.Sprintf("$capture_value_e%ds%d", envIdx, slot), key)
				}
				note(fmt.Sprintf("$capture_value_l%ds%d", level, slot), key)
			}
			// IR fallback for an unresolved captured cell encodes the
			// captured-chain level and slot.
			note(fmt.Sprintf("$lex%d_%d", level, slot), key)
		}
	}
	for name, keys := range origins {
		if len(keys) == 0 {
			continue
		}
		proven := true
		for _, key := range keys {
			if !captureOriginProven(graph, key) {
				proven = false
				break
			}
		}
		if proven {
			out[name] = true
		}
	}
	return out
}

// declaredCaptureNames collects capture names declared anywhere in the method
// result, including declarations nested in arrow and catch blocks.
func declaredCaptureNames(res *Result) map[string]bool {
	out := map[string]bool{}
	add := func(name string) {
		if isCaptureName(name) {
			out[name] = true
		}
	}
	if res != nil {
		for _, d := range res.Decls {
			add(d)
		}
	}
	var walkArist func([]Stmt)
	walkArist = func(stmts []Stmt) {
		for _, s := range stmts {
			switch x := s.(type) {
			case *Let:
				add(x.Name)
				walkExprArrows(x.Value, walkArist)
			case *ForOf:
				add(x.Decl)
				walkExprArrows(x.Iterable, walkArist)
				walkArist(x.Body)
			case *Try:
				walkArist(x.Body)
				for _, c := range x.Catches {
					add(c.Param)
					walkArist(c.Body)
				}
				walkArist(x.Finally)
			case *ExprStmt:
				walkExprArrows(x.Value, walkArist)
			case *Assign:
				walkExprArrows(x.Value, walkArist)
			case *Return:
				walkExprArrows(x.Value, walkArist)
			case *Throw:
				walkExprArrows(x.Value, walkArist)
			case *If:
				walkExprArrows(x.Cond, walkArist)
				walkArist(x.Then)
				walkArist(x.Else)
			case *While:
				walkExprArrows(x.Cond, walkArist)
				walkArist(x.Body)
			case *DoWhile:
				walkArist(x.Body)
				walkExprArrows(x.Cond, walkArist)
			case *For:
				walkArist(x.Init)
				walkExprArrows(x.Cond, walkArist)
				walkArist(x.Post)
				walkArist(x.Body)
			case *Switch:
				walkExprArrows(x.Discriminant, walkArist)
				for _, c := range x.Cases {
					walkExprArrows(c.Value, walkArist)
					walkArist(c.Body)
				}
			}
		}
	}
	if res != nil {
		walkArist(res.Stmts)
	}
	return out
}

func walkExprArrows(e Expr, walk func([]Stmt)) {
	if e == nil {
		return
	}
	switch x := e.(type) {
	case *Arrow:
		if x.Result != nil {
			walkExprArrows(x.Result, walk)
		}
		walk(x.Body)
	case *Call:
		walkExprArrows(x.Callee, walk)
		for _, a := range x.Args {
			walkExprArrows(a, walk)
		}
	case *New:
		walkExprArrows(x.Callee, walk)
		for _, a := range x.Args {
			walkExprArrows(a, walk)
		}
	case *Prop:
		walkExprArrows(x.Obj, walk)
	case *Index:
		walkExprArrows(x.Obj, walk)
		walkExprArrows(x.Idx, walk)
	case *Bin:
		walkExprArrows(x.L, walk)
		walkExprArrows(x.R, walk)
	case *Un:
		walkExprArrows(x.X, walk)
	case *Ternary:
		walkExprArrows(x.Cond, walk)
		walkExprArrows(x.Then, walk)
		walkExprArrows(x.Else, walk)
	case *ObjectLit:
		for _, f := range x.Fields {
			walkExprArrows(f.Value, walk)
		}
	case *ArrayLit:
		for _, el := range x.Elems {
			walkExprArrows(el, walk)
		}
	case *Await:
		walkExprArrows(x.X, walk)
	case *Cast:
		walkExprArrows(x.X, walk)
	case *ProtocolExpr:
		walkExprArrows(x.Target, walk)
	}
}

func captureOriginProven(graph *closureGraph, key lexOwnSlotKey) bool {
	if graph == nil {
		return false
	}
	if _, ok := graph.slotArgs[key]; ok && !graph.slotArgBad[key] {
		return true
	}
	info, ok := graph.ownSlots[key]
	if !ok || info.bad {
		return false
	}
	// A named or unnamed slot the defining method assigned carries a concrete
	// value into the captured environment.
	return info.seen
}
