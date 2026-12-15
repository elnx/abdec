package decomp

import "github.com/elnx/abdec/internal/abc"

// prepareGroupRendering runs after all methods in a source group are
// decompiled and before rendering starts. It is the integration point for
// cross-method expression recovery such as lambda inlining.
func prepareGroupRendering(f *abc.File, classes []*abc.Class, cache *methodCache) {
	inlineLambdasInGroup(f, classes, cache)
	resolveGroupCaptures(f, classes, cache)
}

// skipInlinedMethod reports whether m was consumed by an inlining pass and
// must not be emitted as a standalone method definition.
func skipInlinedMethod(m *abc.Method, cache *methodCache) bool {
	return cache != nil && cache.inlined != nil && cache.inlined[m]
}
