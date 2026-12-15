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
internal/abc/        ABC 解析
internal/isa/        ISA 表与指令解码
internal/disasm/     pandasm 风格文本输出（调试/注解用）
internal/decomp/     基本块、控制流、表达式、源码渲染
internal/hap/        HAP/HSP 解包
internal/native/     ELF/NAPI 模块探测
internal/project/    输出目录管理
tools/genisa.py      ISA 生成器
```

## 并行开发

- 并行任务使用独立 `git worktree` 和独立分支，按文件明确所有权，避免多人同时修改同一文件。
- 功能分支提交前先 `git rebase master`，合并时只使用 `git merge --ff-only`；不要在主分支上产生 merge commit。
- 需要合并多个并行分支时，逐个 rebase 到最新 `master` 后再 fast-forward；无法 fast-forward 时先解决冲突，不要用 `--no-ff` 掩盖。
- 临时输出和验证目录放在 `tmp/` 或仓库外，不要提交。
