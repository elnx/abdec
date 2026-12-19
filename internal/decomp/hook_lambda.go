package decomp

import "github.com/elnx/abdec/internal/abc"

// prepareGroupRendering runs after all methods in a source group are
// decompiled and before rendering starts. It is the integration point for
// cross-method expression recovery such as lambda inlining.
func prepareGroupRendering(f *abc.File, classes []*abc.Class, cache *methodCache) {
	prepareLocalArrowsBeforeInlining(f, classes, cache)
	inlineLambdasInGroup(f, classes, cache)
	inlineSingleUseLocalArrowLetsInGroup(f, classes, cache)
	resolveGroupCaptures(f, classes, cache)
	prepareGroupStaticInitializers(f, classes, cache)
}

// prepareGroupStaticInitializers expands static_initializer.call(Class)
// wrappers in every method of the source group, not only func_main_0, because
// older compilers also emit the intrinsic inside ordinary methods.
func prepareGroupStaticInitializers(f *abc.File, classes []*abc.Class, cache *methodCache) {
	if f == nil || cache == nil {
		return
	}
	for _, c := range classes {
		if c == nil {
			continue
		}
		prepareLegacyStaticInitializers(f, c, cache)
		for _, m := range c.Methods {
			if m == nil || m.Code == nil {
				continue
			}
			prepareModuleStaticInitializers(f, c, m, cache)
		}
	}
}

// skipInlinedMethod reports whether m was consumed by an inlining pass and
// must not be emitted as a standalone method definition.
func skipInlinedMethod(m *abc.Method, cache *methodCache) bool {
	return cache != nil && cache.inlined != nil && cache.inlined[m]
}
