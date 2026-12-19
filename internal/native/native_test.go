package native

import (
	"encoding/binary"
	"reflect"
	"testing"
)

func minimalELF64(machine uint16) []byte {
	data := make([]byte, 64+64) // ELF header plus one null section header
	copy(data, []byte{0x7f, 'E', 'L', 'F', 2, 1, 1})
	le := binary.LittleEndian
	le.PutUint16(data[16:], 3) // ET_DYN
	le.PutUint16(data[18:], machine)
	le.PutUint32(data[20:], 1)  // EV_CURRENT
	le.PutUint64(data[40:], 64) // e_shoff
	le.PutUint16(data[52:], 64) // e_ehsize
	le.PutUint16(data[58:], 64) // e_shentsize
	le.PutUint16(data[60:], 1)  // e_shnum
	return data
}

func TestInspectELFMetadata(t *testing.T) {
	info := Inspect("libs/arm64-v8a/libprobe.so", minimalELF64(183)) // EM_AARCH64
	if info.Path != "libs/arm64-v8a/libprobe.so" || info.Module != "probe" {
		t.Fatalf("path/module = %+v", info)
	}
	if info.Class != "ELF64" || info.Machine != "EM_AARCH64" {
		t.Fatalf("class/machine = %q/%q", info.Class, info.Machine)
	}
	if info.NAPI || info.Imports != 0 || info.Exports != 0 || info.SOName != "" || len(info.Needed) != 0 {
		t.Fatalf("unexpected metadata: %+v", info)
	}
}

func TestInspectRejectsNonELF(t *testing.T) {
	info := Inspect("arm64-v8a/libbroken.so", []byte("not an elf"))
	want := Info{Path: "arm64-v8a/libbroken.so", Module: "broken"}
	if !reflect.DeepEqual(info, want) {
		t.Fatalf("info = %+v, want %+v", info, want)
	}
}
