VERSION ?= $(shell git describe --tags --always --dirty 2>/dev/null || echo dev)
LDFLAGS := -s -w -X main.version=$(VERSION)
BIN := abdec
PKG := ./cmd/abdec

ISA_URL ?= https://raw.gitcode.com/openharmony/arkcompiler_runtime_core/raw/master/isa/isa.yaml
ISA_URLS ?= $(ISA_URL) \
	https://api.gitcode.com/api/v5/repos/openharmony/arkcompiler_runtime_core/raw/isa/isa.yaml \
	https://gitcode.com/api/v5/repos/openharmony/arkcompiler_runtime_core/raw/isa/isa.yaml
ISA_YAML ?= tmp/isa.yaml
ISA_TABLE ?= internal/isa/table_gen.go
UPDATE ?= 1

.PHONY: all update build run test vet bench fmt dist clean linux darwin windows help

all: build

update:
	@mkdir -p tmp
	@set -e; \
	work=$$(mktemp -d tmp/update.XXXXXX); \
	trap 'rm -rf "$$work"' EXIT; \
	yaml_file="$$work/isa.yaml"; \
	table_file="$$work/table_gen.go"; \
	ok=0; \
	for url in $(ISA_URLS); do \
		if curl -fsSL --connect-timeout 10 --max-time 60 --retry 3 "$$url" -o "$$yaml_file" 2>/dev/null \
			&& python3 tools/genisa.py "$$yaml_file" > "$$table_file" 2>/dev/null \
			&& [ -s "$$table_file" ] \
			&& grep -q '^package isa$$' "$$table_file" \
			&& grep -q '^var Table = map' "$$table_file" \
			&& gofmt -w "$$table_file"; then \
			ok=1; \
			break; \
		fi; \
		echo "  WARNING: invalid or failed response from $$url" >&2; \
	done; \
	if [ "$$ok" -ne 1 ]; then \
		echo "  WARNING: fetch failed or blocked, using existing $(ISA_TABLE)." >&2; \
		exit 0; \
	fi; \
	cp "$$yaml_file" "$(ISA_YAML)"; \
	if cmp -s "$$table_file" "$(ISA_TABLE)"; then \
		echo "  $(ISA_TABLE) is up to date."; \
	else \
		mv "$$table_file" "$(ISA_TABLE)"; \
		echo "  Updated $(ISA_TABLE) from upstream."; \
	fi

ifeq ($(UPDATE),1)
build: update
dist: update
endif

build:
	@mkdir -p bin
	CGO_ENABLED=0 go build -trimpath -ldflags "$(LDFLAGS)" -o bin/$(BIN) $(PKG)

run:
	go run $(PKG) $(ARGS)

test:
	go test ./...

vet:
	go vet ./...

POC ?=
BENCH_ARGS ?=

bench:
	@test -n "$(POC)" || (echo "usage: make bench POC=/path/to/corpus [BENCH_ARGS=...]" >&2; exit 2)
	@mkdir -p tmp
	CGO_ENABLED=0 go run ./cmd/abbench -poc "$(POC)" -out tmp/abbench $(BENCH_ARGS)

fmt:
	gofmt -w $$(find . -name '*.go' -not -path './vendor/*')

dist:
	@$(MAKE) --no-print-directory linux darwin windows

linux:
	@mkdir -p dist
	CGO_ENABLED=0 GOOS=linux GOARCH=amd64 go build -trimpath -ldflags "$(LDFLAGS)" -o dist/$(BIN)-linux-x64 $(PKG)
	CGO_ENABLED=0 GOOS=linux GOARCH=arm64 go build -trimpath -ldflags "$(LDFLAGS)" -o dist/$(BIN)-linux-arm64 $(PKG)

darwin:
	@mkdir -p dist
	CGO_ENABLED=0 GOOS=darwin GOARCH=amd64 go build -trimpath -ldflags "$(LDFLAGS)" -o dist/$(BIN)-darwin-x64 $(PKG)
	CGO_ENABLED=0 GOOS=darwin GOARCH=arm64 go build -trimpath -ldflags "$(LDFLAGS)" -o dist/$(BIN)-darwin-arm64 $(PKG)

windows:
	@mkdir -p dist
	CGO_ENABLED=0 GOOS=windows GOARCH=amd64 go build -trimpath -ldflags "$(LDFLAGS)" -o dist/$(BIN)-windows-x64.exe $(PKG)
	CGO_ENABLED=0 GOOS=windows GOARCH=arm64 go build -trimpath -ldflags "$(LDFLAGS)" -o dist/$(BIN)-windows-arm64.exe $(PKG)

clean:
	rm -rf bin dist

help:
	@echo "Available targets:"
	@echo "  build        - Update ISA table + build abdec into bin/"
	@echo "  dist         - Update ISA table + cross-build all platforms into dist/"
	@echo "  linux        - Build linux/x64 and linux/arm64"
	@echo "  darwin       - Build darwin/x64 and darwin/arm64"
	@echo "  windows      - Build windows/x64 and windows/arm64"
	@echo "  update       - Fetch latest isa.yaml and regenerate ISA table"
	@echo "  bench        - Run decompilation benchmark (POC=..., BENCH_ARGS=...)"
	@echo "  clean        - Remove bin/ and dist/"
	@echo "  run ARGS=... - Run abdec with arguments"
	@echo "  fmt          - Format Go code with gofmt"
	@echo "  test         - Run tests"
	@echo "  vet          - Run go vet"
