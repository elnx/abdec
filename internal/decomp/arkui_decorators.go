package decomp

import (
	"strings"

	"github.com/elnx/abdec/internal/abc"
	"github.com/elnx/abdec/internal/isa"
)

// arkuiClassInfo summarizes evidence-based ArkUI component facts for one ABC
// class. The ABC format does not store ArkTS decorator annotations, so every
// flag is inferred from compiler-emitted metadata and only strong evidence
// sets it. Class names and source paths are never enough by themselves.
type arkuiClassInfo struct {
	// Component is true for a ViewPU/ViewV2/View subclass with a build-like
	// method, or for a build-like class whose bytecode calls the ViewPU
	// component creation hook (compilers may erase the runtime base record).
	Component bool
	// ComponentV2 marks the @ComponentV2 form when the class extends ViewV2
	// or carries the V2 compiler-generated resetStateVarsOnReuse method.
	// Component is also true for V2 components.
	ComponentV2 bool
	// Struct is true only for strong component evidence: such declarations
	// originate from ArkTS `struct` components. A plain class with build() but
	// no component base or component-creation hook stays a class.
	Struct bool
	// Entry is true only when a component carries explicit @Entry evidence:
	// the compiler-generated getEntryName method. EntryAbility does not qualify.
	Entry bool
	// Base is the direct superclass name resolved through c.SuperID, or "" when
	// the ABC record has no resolvable superclass.
	Base string
	// Name is the ABC class name (c.Name).
	Name string
}

const (
	arkuiObserveComponentCall = "observeComponentCreation2"
	arkuiEntryMarkerMethod    = "getEntryName"
	arkuiV2ResetMethod        = "resetStateVarsOnReuse"
)

// arkuiClassInfoFor inspects a class's superclass, method names, and build-like
// bytecode for ArkUI component evidence. Abstract classes are never inferred as
// structs.
func arkuiClassInfoFor(f *abc.File, c *abc.Class) arkuiClassInfo {
	if c == nil {
		return arkuiClassInfo{}
	}
	moduleRecord := isModuleRecordClass(f, c)
	base, componentBase, baseV2 := arkuiBase(f, c)
	info := arkuiClassInfo{Name: c.Name, Base: base}
	if c.AccessFlags&accessAbstract != 0 {
		return info
	}

	used := map[string]int{}
	var buildLike, lifecycle, hasEntry, hasInitialRender, hasV2Reset bool
	var scanMethods []*abc.Method
	for _, m := range c.Methods {
		if m == nil {
			continue
		}
		name := methodDisplayName(m, used)
		switch {
		case name == "build" || name == "initialRender":
			buildLike = true
			if name == "initialRender" {
				hasInitialRender = true
			}
			scanMethods = append(scanMethods, m)
		case name == "aboutToAppear" || name == "onPageShow" ||
			name == "aboutToDisappear" || name == "onPageHide":
			lifecycle = true
			scanMethods = append(scanMethods, m)
		case name == arkuiEntryMarkerMethod:
			hasEntry = true
		case name == arkuiV2ResetMethod:
			hasV2Reset = true
		}
	}

	// A module record may hold a top-level @Builder function named build;
	// only an initialRender method proves it also owns an ArkUI component.
	if moduleRecord && !hasInitialRender {
		return info
	}
	component := componentBase && buildLike
	if !component && !componentBase && (buildLike || lifecycle) {
		component = arkuiAnyMethodCalls(f, scanMethods, arkuiObserveComponentCall)
	}
	if !component {
		return info
	}

	info.Component = true
	info.Struct = true
	info.ComponentV2 = baseV2 || hasV2Reset
	info.Entry = hasEntry
	return info
}

// arkuiBase resolves c's superclass chain and reports the direct base name,
// whether a known ArkUI component base is in the chain, and whether that base
// is ViewV2.
func arkuiBase(f *abc.File, c *abc.Class) (string, bool, bool) {
	if f == nil || c == nil || c.SuperID == 0 {
		return "", false, false
	}
	direct := ""
	componentBase := false
	v2 := false
	seen := map[uint32]bool{}
	for cur := f.ClassAt(c.SuperID); cur != nil && !seen[cur.ID]; cur = f.ClassAt(cur.SuperID) {
		seen[cur.ID] = true
		name := cur.Name
		if name == "" && cur.Descriptor != "" {
			name = abc.ArkTSClassName(cur.Descriptor)
		}
		if direct == "" {
			direct = name
		}
		switch name {
		case "ViewPU", "View":
			componentBase = true
		case "ViewV2":
			componentBase = true
			v2 = true
		}
		if cur.SuperID == 0 {
			break
		}
	}
	return direct, componentBase, v2
}

// arkuiAnyMethodCalls reports whether any method's bytecode references the
// given string. Only string operands are inspected, so this stays metadata-level
// and rejects unrelated code without decompiling a body.
func arkuiAnyMethodCalls(f *abc.File, methods []*abc.Method, want string) bool {
	if f == nil {
		return false
	}
	for _, m := range methods {
		if m == nil || m.Code == nil || len(m.Code.Bytes) == 0 {
			continue
		}
		for _, in := range decodedInsts(m) {
			for _, v := range in.Values {
				if v.Kind != isa.ID || v.IDKind != isa.IDKindString {
					continue
				}
				if off, ok := f.ResolveOffsetByIndex(m.ID, uint32(v.U)); ok && f.String(off) == want {
					return true
				}
			}
		}
	}
	return false
}

// arkuiClassKeyword returns the declaration keyword renderClass should emit.
func arkuiClassKeyword(info arkuiClassInfo) string {
	if info.Struct {
		return "struct"
	}
	return "class"
}

// writeArkUIDecorators writes inferred decorator lines before a class/struct
// declaration. It writes nothing for ordinary classes.
func writeArkUIDecorators(b *strings.Builder, info arkuiClassInfo) {
	if !info.Component || !info.Struct {
		return
	}
	if info.Entry {
		b.WriteString("@Entry\n")
	}
	if info.ComponentV2 {
		b.WriteString("@ComponentV2\n")
	} else {
		b.WriteString("@Component\n")
	}
}

// isModuleRecordClass reports whether c is a compiler-generated module record
// rather than a user class. Module records carry the moduleRecordIdx metadata
// field; treating them as ArkUI structs would make a top-level @Builder
// function named build look like a component build method.
func isModuleRecordClass(f *abc.File, c *abc.Class) bool {
	if c == nil {
		return false
	}
	// Class-group views are shallow copies of the module record that keep its
	// metadata fields; only the canonical record is not a user class.
	if f != nil && c.ID != 0 {
		if rec := f.ClassAt(c.ID); rec != nil && rec != c {
			return false
		}
	}
	for _, fl := range c.Fields {
		if fl != nil && fl.Name == "moduleRecordIdx" {
			return true
		}
	}
	return false
}
