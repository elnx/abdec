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

.PHONY: all update build run test vet bench fmt dist clean linux darwin windows help FORCE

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

# Cross-compile matrix: add "<os>/<arch>" entries to extend the dist targets.
DIST_BINS := $(BIN)
DIST_PLATFORMS := linux/amd64 linux/arm64 darwin/amd64 darwin/arm64 windows/amd64 windows/arm64

platform_os = $(word 1,$(subst /, ,$(1)))
platform_arch = $(word 2,$(subst /, ,$(1)))
arch_label = $(if $(filter amd64,$(1)),x64,$(1))
platform_label = $(call platform_os,$(1))-$(call arch_label,$(call platform_arch,$(1)))
platform_ext = $(if $(filter windows,$(call platform_os,$(1))),.exe,)
platform_targets = $(foreach b,$(DIST_BINS),dist/$(b)-$(call platform_label,$(1))$(call platform_ext,$(1)))
os_targets = $(foreach p,$(filter $(1)/%,$(DIST_PLATFORMS)),$(call platform_targets,$(p)))

DIST_TARGETS := $(foreach p,$(DIST_PLATFORMS),$(call platform_targets,$(p)))

dist: $(if $(filter 1,$(UPDATE)),update)
	@$(MAKE) --no-print-directory $(DIST_TARGETS)

linux: $(call os_targets,linux)
darwin: $(call os_targets,darwin)
windows: $(call os_targets,windows)

# Target name format: dist/<bin>-<os>-<arch>[.exe].
# Each artifact is an independent target, so `make -j dist` builds every
# OS/arch/binary combination in parallel.
target_bin = $(word 1,$(subst -, ,$(1)))
target_os = $(word 2,$(subst -, ,$(1)))
target_arch = $(patsubst x64,amd64,$(basename $(word 3,$(subst -, ,$(1)))))
dist/%: FORCE
	@mkdir -p dist
	CGO_ENABLED=0 GOOS=$(call target_os,$*) GOARCH=$(call target_arch,$*) go build -trimpath -ldflags "$(LDFLAGS)" -o $@ ./cmd/$(call target_bin,$*)

FORCE:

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
