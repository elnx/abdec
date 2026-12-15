package decomp

import (
	"strings"
	"testing"

	"github.com/elnx/abdec/internal/abc"
)

func TestArkUIClassInfoFor(t *testing.T) {
	viewPU := &abc.Class{ID: 0x100, Name: "ViewPU"}
	viewV2 := &abc.Class{ID: 0x101, Name: "ViewV2"}
	uiAbility := &abc.Class{ID: 0x102, Name: "UIAbility"}
	f := &abc.File{ClassByID: map[uint32]*abc.Class{
		viewPU.ID:    viewPU,
		viewV2.ID:    viewV2,
		uiAbility.ID: uiAbility,
	}}

	cases := []struct {
		name string
		file *abc.File
		cls  *abc.Class
		want arkuiClassInfo
	}{
		{
			name: "viewpu subclass with build",
			file: f,
			cls: &abc.Class{
				ID: 0x200, Name: "Home", SuperID: viewPU.ID,
				Methods: []*abc.Method{{Name: "build"}, {Name: "aboutToAppear"}},
			},
			want: arkuiClassInfo{
				Component: true, Struct: true, Base: "ViewPU", Name: "Home",
			},
		},
		{
			name: "viewpu subclass with compiler initialRender",
			file: f,
			cls: &abc.Class{
				ID: 0x201, Name: "Mangled", SuperID: viewPU.ID,
				Methods: []*abc.Method{{Name: "#~@0>#initialRender"}},
			},
			want: arkuiClassInfo{
				Component: true, Struct: true, Base: "ViewPU", Name: "Mangled",
			},
		},
		{
			name: "viewpu subclass without build-like method",
			file: f,
			cls: &abc.Class{
				ID: 0x202, Name: "OnlyLifecycle", SuperID: viewPU.ID,
				Methods: []*abc.Method{{Name: "aboutToAppear"}, {Name: "onPageShow"}},
			},
			want: arkuiClassInfo{Base: "ViewPU", Name: "OnlyLifecycle"},
		},
		{
			name: "viewv2 subclass with build",
			file: f,
			cls: &abc.Class{
				ID: 0x203, Name: "V2Page", SuperID: viewV2.ID,
				Methods: []*abc.Method{{Name: "build"}},
			},
			want: arkuiClassInfo{
				Component: true, ComponentV2: true, Struct: true,
				Base: "ViewV2", Name: "V2Page",
			},
		},
		{
			name: "plain class",
			file: f,
			cls: &abc.Class{
				ID: 0x204, Name: "Helper",
				Methods: []*abc.Method{{Name: "run"}},
			},
			want: arkuiClassInfo{Name: "Helper"},
		},
		{
			name: "entry ability is not a struct",
			file: f,
			cls: &abc.Class{
				ID: 0x205, Name: "EntryAbility", SuperID: uiAbility.ID,
				Methods: []*abc.Method{
					{Name: "onCreate"}, {Name: "onWindowStageCreate"},
					{Name: "buildCapsXml"},
				},
			},
			want: arkuiClassInfo{Base: "UIAbility", Name: "EntryAbility"},
		},
		{
			name: "entry ability with build method still not a struct",
			file: f,
			cls: &abc.Class{
				ID: 0x206, Name: "EntryAbility", SuperID: uiAbility.ID,
				Methods: []*abc.Method{{Name: "build"}, {Name: "onPageShow"}},
			},
			want: arkuiClassInfo{Base: "UIAbility", Name: "EntryAbility"},
		},
		{
			name: "abstract viewpu class stays a class",
			file: f,
			cls: &abc.Class{
				ID: 0x207, Name: "AbstractBase", SuperID: viewPU.ID,
				AccessFlags: accessAbstract,
				Methods:     []*abc.Method{{Name: "build"}},
			},
			want: arkuiClassInfo{Base: "ViewPU", Name: "AbstractBase"},
		},
		{
			name: "build without component base is conservative",
			file: f,
			cls: &abc.Class{
				ID: 0x208, Name: "Builder",
				Methods: []*abc.Method{{Name: "build"}, {Name: "aboutToAppear"}},
			},
			want: arkuiClassInfo{Name: "Builder"},
		},
		{
			name: "entry marker on component",
			file: f,
			cls: &abc.Class{
				ID: 0x209, Name: "Index", SuperID: viewPU.ID,
				Methods: []*abc.Method{{Name: "build"}, {Name: "getEntryName"}},
			},
			want: arkuiClassInfo{
				Component: true, Struct: true, Entry: true,
				Base: "ViewPU", Name: "Index",
			},
		},
		{
			name: "getEntryName on plain class is not entry",
			file: f,
			cls: &abc.Class{
				ID: 0x20a, Name: "Helper",
				Methods: []*abc.Method{{Name: "getEntryName"}},
			},
			want: arkuiClassInfo{Name: "Helper"},
		},
		{
			name: "nil file keeps build-only class conservative",
			file: nil,
			cls: &abc.Class{
				ID: 0x20b, Name: "Builder",
				Methods: []*abc.Method{{Name: "build"}},
			},
			want: arkuiClassInfo{Name: "Builder"},
		},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			got := arkuiClassInfoFor(tc.file, tc.cls)
			if got != tc.want {
				t.Fatalf("arkuiClassInfoFor() = %+v, want %+v", got, tc.want)
			}
		})
	}
	if got := arkuiClassInfoFor(nil, nil); got != (arkuiClassInfo{}) {
		t.Fatalf("nil class = %+v, want zero", got)
	}
}

func TestArkUIRenderHelpers(t *testing.T) {
	cases := []struct {
		name        string
		info        arkuiClassInfo
		wantDecs    string
		wantKeyword string
	}{
		{
			name:        "entry component",
			info:        arkuiClassInfo{Component: true, Struct: true, Entry: true, Name: "Index"},
			wantDecs:    "@Entry\n@Component\n",
			wantKeyword: "struct",
		},
		{
			name:        "v2 component",
			info:        arkuiClassInfo{Component: true, ComponentV2: true, Struct: true, Name: "Page"},
			wantDecs:    "@ComponentV2\n",
			wantKeyword: "struct",
		},
		{
			name:        "plain class",
			info:        arkuiClassInfo{Name: "Helper"},
			wantDecs:    "",
			wantKeyword: "class",
		},
		{
			name:        "component without struct evidence",
			info:        arkuiClassInfo{Component: true},
			wantDecs:    "",
			wantKeyword: "class",
		},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			var b strings.Builder
			writeArkUIDecorators(&b, tc.info)
			if got := b.String(); got != tc.wantDecs {
				t.Fatalf("decorators = %q, want %q", got, tc.wantDecs)
			}
			if got := arkuiClassKeyword(tc.info); got != tc.wantKeyword {
				t.Fatalf("keyword = %q, want %q", got, tc.wantKeyword)
			}
		})
	}
}
