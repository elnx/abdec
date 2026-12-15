package decomp

// This file is the IR optimization pass. It runs between lifting and code
// generation, so the emitter only sees canonical values:
//
//   - copies are propagated into their users and disappear, because a copy is
//     an identity and the emitter already renders through it;
//   - pure values whose result is unobservable and unused are deleted;
//   - dead Phis are dropped together with their incoming use markers.
//
// The pass is deliberately conservative. Instructions with an effect, ordered
// values (property/index reads and conversions, which can run accessors or user
// code), Phis carrying an ordered incoming value, and object/array identities
// are never deleted. Branch conditions and Phi incoming lists count as uses, so
// a value only reachable from control flow survives.

import "slices"

// irOptimize runs the value-IR optimization pass. It is safe to call on any
// method produced by liftIR and is a no-op for nil or empty IR.
func irOptimize(meth *irMethod) {
	if meth == nil || len(meth.Blocks) == 0 {
		return
	}
	// Collect the existing Phi use markers before propagation rewrites the
	// incoming lists; rebuild uses the same marker and keeps its instruction
	// index, so materialization planning sees the same evaluation point.
	markers := irPhiMarkers(meth)
	irPropagateCopies(meth)
	// Copy propagation rewrites operands without touching use lists, so
	// rebuild them before dead elimination inspects them.
	irRebuildUses(meth, markers)
	irEliminateDead(meth)
	irRebuildUses(meth, markers)
}

// irPropagateCopies replaces every use of a copy result with the copied value
// and resolves copy chains to their root. Copy instructions then have no uses
// and are removed by the dead-value pass.
func irPropagateCopies(meth *irMethod) {
	for _, v := range meth.Values {
		in := v.Def
		if in == nil || in.op != irOpCopy || in.result != v || len(in.args) != 1 || in.pin {
			continue
		}
		src := irCopyRoot(in.args[0])
		if src == nil || src == v {
			continue
		}
		irReplaceValue(meth, v, src)
	}
}

// irCopyRoot follows a chain of copies to the first non-copy value. A cycle,
// which a well-formed lift never creates, stops the walk.
func irCopyRoot(v *irValue) *irValue {
	seen := map[*irValue]bool{}
	for v != nil {
		in := v.Def
		if in == nil || in.op != irOpCopy || in.result != v || len(in.args) != 1 || in.pin {
			return v
		}
		if seen[v] {
			return v
		}
		seen[v] = true
		v = in.args[0]
	}
	return v
}

// irReplaceValue rewrites every IR reference to old as new, including Phi
// incoming lists and a block's branch condition. The Uses lists are rebuilt
// once after the pass, so this only edits pointers.
func irReplaceValue(meth *irMethod, old, new *irValue) {
	if old == nil || new == nil || old == new {
		return
	}
	for _, b := range meth.Blocks {
		if b == nil {
			continue
		}
		if b.Cond == old {
			b.Cond = new
		}
		for _, in := range b.Insns {
			if in == nil {
				continue
			}
			for i, a := range in.args {
				if a == old {
					in.args[i] = new
				}
			}
			if in.recv == old {
				in.recv = new
			}
		}
		for _, phi := range b.Phis {
			for i, a := range phi.Incoming {
				if a == old {
					phi.Incoming[i] = new
				}
			}
		}
	}
}

// irEliminateDead removes pure instructions whose result is not live and Phis
// whose result is not live. Liveness follows definitions and Phi incoming
// edges from effectful instructions, ordered evaluations, stored/returned
// values and branch conditions.
func irEliminateDead(meth *irMethod) {
	phiOf := make(map[*irValue]*irPhi)
	for _, b := range meth.Blocks {
		for _, phi := range b.Phis {
			if phi.Result != nil {
				phiOf[phi.Result] = phi
			}
		}
	}

	live := make(map[*irValue]bool, len(meth.Values))
	var queue []*irValue
	mark := func(v *irValue) {
		if v == nil || live[v] {
			return
		}
		live[v] = true
		queue = append(queue, v)
	}

	// Roots: control-flow conditions, every instruction whose evaluation is
	// observable (effect, or an ordered leaf such as a property/index read,
	// lexical read or conversion), and operands of kept instructions. A
	// binary/unary instruction whose result is only marked ordered because an
	// operand is ordered is not itself a root: the ordered operand keeps its
	// own evaluation alive, and an unused wrapper can be dropped without
	// dropping that evaluation.
	for _, b := range meth.Blocks {
		mark(b.Cond)
		for _, in := range b.Insns {
			if in == nil {
				continue
			}
			if !in.effect {
				if in.result == nil || !irValueOrdered(in.result) || irOrderedWrapper(in) {
					continue
				}
			}
			for _, a := range in.args {
				mark(a)
			}
			mark(in.recv)
		}
	}

	for len(queue) > 0 {
		v := queue[0]
		queue = queue[1:]
		if in := v.Def; in != nil {
			for _, a := range in.args {
				mark(a)
			}
			mark(in.recv)
		}
		if phi := phiOf[v]; phi != nil {
			for _, a := range phi.Incoming {
				mark(a)
			}
		}
	}

	for _, b := range meth.Blocks {
		keptInsns := b.Insns[:0]
		for _, in := range b.Insns {
			if in != nil && in.result != nil && !live[in.result] &&
				(irDeadRemovable(in) || irDeadOrderedWrapperRemovable(in, live)) {
				in.result.Def = nil
				continue
			}
			keptInsns = append(keptInsns, in)
		}
		b.Insns = keptInsns

		keptPhis := b.Phis[:0]
		for _, phi := range b.Phis {
			if phi.Result != nil && !live[phi.Result] && irPhiRemovable(phi) {
				phi.Result.Def = nil
				continue
			}
			keptPhis = append(keptPhis, phi)
		}
		b.Phis = keptPhis
	}
}

// irDeadRemovable reports whether an instruction may be deleted when its result
// is unused. Only provably pure, non-throwing operations qualify, and an
// ordered operand keeps the instruction because dropping it would drop an
// observable evaluation.
func irDeadRemovable(in *irInsn) bool {
	if in == nil || in.effect || in.result == nil {
		return false
	}
	// A lex store is an observable write to a captured/loop-crossing cell; it
	// is effectful in lifted IR and never deleted even if a synthetic test
	// forgot to flag it.
	if in.op == irOpLexStore {
		return false
	}
	// A copy is an identity: dropping an unused copy never drops the
	// evaluation of its source value.
	if in.op == irOpCopy {
		return true
	}
	if irValueOrdered(in.result) {
		return false
	}
	switch in.op {
	case irOpConst, irOpReg, irOpBin, irOpUn, irOpMethod, irOpField:
	default:
		return false
	}
	if slices.ContainsFunc(in.args, irValueOrdered) {
		return false
	}
	if irValueOrdered(in.recv) {
		return false
	}
	return true
}

// irOrderedWrapper reports whether in only inherits its ordered flag from its
// operands. Property/index reads, lexical loads and conversions have intrinsic
// evaluation order and are not wrappers.
func irOrderedWrapper(in *irInsn) bool {
	if in == nil || in.effect || in.result == nil {
		return false
	}
	if in.op != irOpBin && in.op != irOpUn {
		return false
	}
	return irValueOrdered(in.result)
}

// irDeadOrderedWrapperRemovable reports whether an unused ordered binary/unary
// wrapper can be deleted without losing the evaluation of its ordered
// operands. It only accepts the wrapper when every ordered operand is still
// read by a surviving instruction (an effect, a live value, or a non-removable
// ordered instruction), so removing the wrapper cannot change materialization
// or drop an observable read.
func irDeadOrderedWrapperRemovable(in *irInsn, live map[*irValue]bool) bool {
	if !irOrderedWrapper(in) {
		return false
	}
	checked := false
	for _, a := range in.args {
		if !irValueOrdered(a) {
			continue
		}
		checked = true
		if !irValueHasSurvivingUseOtherThan(a, in, live) {
			return false
		}
	}
	if irValueOrdered(in.recv) {
		checked = true
		if !irValueHasSurvivingUseOtherThan(in.recv, in, live) {
			return false
		}
	}
	return checked
}

// irValueHasSurvivingUseOtherThan reports whether v is read by an instruction
// that will remain after dead-value elimination, ignoring skip.
func irValueHasSurvivingUseOtherThan(v *irValue, skip *irInsn, live map[*irValue]bool) bool {
	if v == nil {
		return false
	}
	for _, u := range v.Uses {
		if u == nil || u == skip {
			continue
		}
		if u.effect || u.op == irOpPhi {
			return true
		}
		if u.result != nil && live[u.result] {
			return true
		}
		if !irDeadRemovable(u) {
			return true
		}
	}
	return false
}

// irPhiRemovable reports whether a Phi with an unused result may be dropped. A
// Phi that carries an ordered incoming value is kept: the evaluation happens on
// the predecessor edge even when the merged value is never read, and the Phi
// use marker is what makes the emitter materialize it.
func irPhiRemovable(phi *irPhi) bool {
	if phi == nil || phi.Result == nil {
		return true
	}
	return !slices.ContainsFunc(phi.Incoming, irValueOrdered)
}

// irPhiMarkers associates each Phi with the synthetic use instruction recorded
// by meth.phiUse. A marker is shared by all incoming values of one Phi, so an
// incoming value that feeds several Phis has one marker per Phi; the
// intersection below recovers the right one.
func irPhiMarkers(meth *irMethod) map[*irPhi]*irInsn {
	markers := make(map[*irPhi]*irInsn)
	for _, b := range meth.Blocks {
		for _, phi := range b.Phis {
			if m := irFindPhiMarker(phi); m != nil {
				markers[phi] = m
			}
		}
	}
	return markers
}

// irFindPhiMarker returns the first irOpPhi use instruction shared by every
// incoming value of phi, or nil when the Phi has no marker (synthetic IR built
// without meth.phiUse).
func irFindPhiMarker(phi *irPhi) *irInsn {
	if phi == nil || len(phi.Incoming) == 0 || phi.Incoming[0] == nil {
		return nil
	}
	for _, u := range phi.Incoming[0].Uses {
		if u == nil || u.op != irOpPhi {
			continue
		}
		ok := true
		for _, other := range phi.Incoming[1:] {
			if other == nil {
				continue
			}
			found := slices.Contains(other.Uses, u)
			if !found {
				ok = false
				break
			}
		}
		if ok {
			return u
		}
	}
	return nil
}

// irRebuildUses recomputes every value's use list from the surviving IR. The
// original Phi markers are preserved so materialization planning keeps the same
// evaluation points; a synthetic Phi without a marker gets one.
func irRebuildUses(meth *irMethod, markers map[*irPhi]*irInsn) {
	for _, v := range meth.Values {
		v.Uses = nil
	}
	for _, b := range meth.Blocks {
		for _, in := range b.Insns {
			if in == nil {
				continue
			}
			for _, a := range in.args {
				if a != nil {
					a.Uses = append(a.Uses, in)
				}
			}
			if in.recv != nil {
				in.recv.Uses = append(in.recv.Uses, in)
			}
		}
		for _, phi := range b.Phis {
			m := markers[phi]
			if m == nil {
				m = &irInsn{index: meth.nextInsn, op: irOpPhi}
				meth.nextInsn++
				markers[phi] = m
			}
			for _, a := range phi.Incoming {
				if a != nil {
					a.Uses = append(a.Uses, m)
				}
			}
		}
	}
}
