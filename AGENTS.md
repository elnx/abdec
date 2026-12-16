# AGENTS.md

## 仓库约定

- 所有 Git 提交信息使用英文。
- `README.md` 使用中文，面向使用者，只保留功能、构建、使用、输出、实现概要和已知限制。
- 开发要求、约束和贡献规则只写在 `AGENTS.md`，不写进 `README.md`。
- 实现保持纯 Go，不引入 CGO、JDK 或 Java 运行时依赖，也不依赖外部反编译服务。
- 文档和提交信息中避免写入不必要的产品专名。
- ISA 表通过 `make update` 从上游 `isa.yaml` 生成并提交；`make build` / `make dist` 默认会先更新（`UPDATE=0` 可跳过）。
- 构建、测试、发布使用 `make build`、`make test`、`make dist`；格式化/静态检查使用 `make fmt`、`make vet`。
- 完成小功能后，release 版本号（git tag）可按补丁位递增到 x.y.z+1，例如 v0.1.0 → v0.1.1。
- 测试运行 `abdec` 时如无必要不要指定 `-jobs`，默认按 `GOMAXPROCS` 吃满所有 CPU，以节省时间。
- 每次提交前运行 `go fix ./...`，并把修复结果一并提交。
- 中间产物放在 `tmp/`，不要提交；生成的 `internal/isa/table_gen.go` 需要提交。

## 项目结构

```text
cmd/abdec/           CLI
cmd/abbench/         反编译质量基准 CLI
internal/abc/        ABC 解析
internal/isa/        ISA 表与指令解码
internal/disasm/     pandasm 风格文本输出（调试/注解用）
internal/decomp/     基本块、控制流、表达式、源码渲染
internal/hap/        HAP/HSP 解包
internal/bench/      基准语料发现与质量评分
internal/native/     ELF/NAPI 模块探测
internal/project/    输出目录管理
tools/genisa.py      ISA 生成器
```

## 并行开发

- 并行任务使用独立 `git worktree` 和独立分支，按文件明确所有权，避免多人同时修改同一文件。
- 功能分支提交前先 `git rebase master`，合并时只使用 `git merge --ff-only`；不要在主分支上产生 merge commit。
- 需要合并多个并行分支时，逐个 rebase 到最新 `master` 后再 fast-forward；无法 fast-forward 时先解决冲突，不要用 `--no-ff` 掩盖。
- 临时输出和验证目录放在 `tmp/` 或仓库外，不要提交。

## 性能与缓存

- 默认并发使用 `GOMAXPROCS`，不要依赖 `-jobs` 或引入全局信号量；分组调度按源码文件并行并优先调度大组，组内使用有界本地 worker 池，避免大组饥饿和尾延迟。
- 保持输出顺序和结果确定性，不以并发换输出顺序。
- 热点路径避免重复解码和重复扫描：方法指令解码、方法索引、闭包图、类布局、模块变量等结果共享缓存；直接或间接改写 AST 后必须同步失效或增量更新相关缓存。
- 继续优化的方向主要是分配/GC 和 I/O：进一步压缩 `Value`/指令结构、流式写文件而不是把所有反编译结果留在内存，以及将 HAP 资源直接流式解包到目标目录；当前每个方法都会构造 AST，GC 仍是并行扩展的主要上限。
