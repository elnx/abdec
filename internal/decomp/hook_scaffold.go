package decomp

import (
	"fmt"
	"strings"

	"github.com/elnx/abdec/internal/abc"
)

// renderClassFields renders the field declarations at the top of a class.
// It is the integration point for field/initializer recovery; the default
// keeps the historical inferred-field behavior.
func renderClassFields(b *strings.Builder, f *abc.File, c *abc.Class, cache *methodCache, names methodNames) {
	fields := inferFields(f, c, cache)
	for _, fl := range fields {
		fmt.Fprintf(b, "  %s%s: %s;\n", fieldModifiers(fl.flags), fl.name, fl.typ)
	}
	if len(fields) > 0 {
		b.WriteByte('\n')
	}
}

// suppressModuleMainExtra reports whether func_main_0 rendering can be omitted
// beyond the ArkUI page plan (for example a pure exports/static-initializer
// shell whose effects are represented elsewhere).
func suppressModuleMainExtra(f *abc.File, c *abc.Class, cache *methodCache) bool {
	return false
}

// skipScaffoldMethod reports whether a compiler-generated class method should
// be omitted from rendered output.
func skipScaffoldMethod(f *abc.File, c *abc.Class, m *abc.Method, cache *methodCache) bool {
	return false
}
