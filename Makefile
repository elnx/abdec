VERSION ?= $(shell git describe --tags --always --dirty 2>/dev/null || echo dev)
LDFLAGS := -s -w -X main.version=$(VERSION)
BIN := abdec
PKG := ./cmd/abdec

ISA_URL ?= https://raw.gitcode.com/openharmony/arkcompiler_runtime_core/raw/master/isa/isa.yaml
ISA_YAML ?= tmp/isa.yaml
ISA_TABLE ?= internal/isa/table_gen.go
ISA_TMP ?= tmp/table_gen.go
UPDATE ?= 1

.PHONY: all update build test vet bench fmt dist clean linux darwin windows

all: build

update:
	@mkdir -p tmp
	curl -fsSL --retry 3 "$(ISA_URL)" -o "$(ISA_YAML)"
	python3 tools/genisa.py "$(ISA_YAML)" > "$(ISA_TMP)"
	gofmt -w "$(ISA_TMP)"
	mv "$(ISA_TMP)" "$(ISA_TABLE)"
	@echo "updated $(ISA_TABLE) from $(ISA_URL)"

ifeq ($(UPDATE),1)
build: update
linux darwin windows: update
endif

build:
	CGO_ENABLED=0 go build -trimpath -ldflags "$(LDFLAGS)" -o bin/$(BIN) $(PKG)

test:
	go test ./...

vet:
	go vet ./...

POC ?=
BENCH_ARGS ?=

bench:
	@test -n "$(POC)" || (echo "usage: make bench POC=/path/to/corpus [BENCH_ARGS=...]" >&2; exit 2)
	CGO_ENABLED=0 go run ./cmd/abbench -poc "$(POC)" -out tmp/abbench $(BENCH_ARGS)

fmt:
	gofmt -w $$(find . -name '*.go' -not -path './vendor/*')

dist: linux darwin windows

linux:
	mkdir -p dist
	CGO_ENABLED=0 GOOS=linux GOARCH=amd64 go build -trimpath -ldflags "$(LDFLAGS)" -o dist/$(BIN)-linux-amd64 $(PKG)
	CGO_ENABLED=0 GOOS=linux GOARCH=arm64 go build -trimpath -ldflags "$(LDFLAGS)" -o dist/$(BIN)-linux-arm64 $(PKG)

darwin:
	mkdir -p dist
	CGO_ENABLED=0 GOOS=darwin GOARCH=amd64 go build -trimpath -ldflags "$(LDFLAGS)" -o dist/$(BIN)-darwin-amd64 $(PKG)
	CGO_ENABLED=0 GOOS=darwin GOARCH=arm64 go build -trimpath -ldflags "$(LDFLAGS)" -o dist/$(BIN)-darwin-arm64 $(PKG)

windows:
	mkdir -p dist
	CGO_ENABLED=0 GOOS=windows GOARCH=amd64 go build -trimpath -ldflags "$(LDFLAGS)" -o dist/$(BIN)-windows-amd64.exe $(PKG)

clean:
	rm -rf bin dist
