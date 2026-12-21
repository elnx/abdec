package hap

import (
	"archive/zip"
	"encoding/binary"
	"os"
	"path/filepath"
	"testing"
)

func benchPayload(n int, seed uint64) []byte {
	out := make([]byte, n)
	x := seed
	for i := range out {
		x ^= x << 13
		x ^= x >> 7
		x ^= x << 17
		out[i] = byte(x)
	}
	return out
}

// BenchmarkOpen measures archive decompression and in-memory member loading.
// Payloads are deterministic and low-compressibility so most of the work is
// actual decompression plus allocation.
func BenchmarkOpen(b *testing.B) {
	dir := b.TempDir()
	p := filepath.Join(dir, "bench.hap")
	f, err := os.Create(p)
	if err != nil {
		b.Fatal(err)
	}
	zw := zip.NewWriter(f)
	add := func(name string, body []byte) {
		w, err := zw.Create(name)
		if err != nil {
			b.Fatal(err)
		}
		if _, err := w.Write(body); err != nil {
			b.Fatal(err)
		}
	}
	add("module.json", []byte(`{"module":{"name":"entry"}}`))
	abc := make([]byte, 128<<10)
	binary.LittleEndian.PutUint64(abc, uint64(len(abc)))
	add("ets/modules.abc", abc)
	for i := range 8 {
		add("resources/rawfile/payload"+string(rune('a'+i))+".bin", benchPayload(32<<10, uint64(0x9e3779b97f4a7c15)+uint64(i)))
	}
	if err := zw.Close(); err != nil {
		b.Fatal(err)
	}
	if err := f.Close(); err != nil {
		b.Fatal(err)
	}

	b.ReportAllocs()
	b.ResetTimer()
	for i := 0; i < b.N; i++ {
		a, err := Open(p)
		if err != nil {
			b.Fatal(err)
		}
		if len(a.ABCs) != 1 || len(a.Files) != 9 {
			b.Fatalf("unexpected archive contents: abc=%d files=%d", len(a.ABCs), len(a.Files))
		}
	}
}
