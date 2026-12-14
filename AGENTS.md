# AGENTS.md

## 仓库约定

- 所有 Git 提交信息使用英文。
- `README.md` 使用中文。
- 上述语言约定和贡献规则只写在 `AGENTS.md`，不写进 `README.md`。
- 实现保持纯 Go，不引入 CGO、JDK 或 Java 运行时依赖。
- ISA 表通过 `make update` 从上游 `isa.yaml` 生成并提交；`make build` / `make dist` 默认会先更新。
- 构建、测试、发布使用 `make build`、`make test`、`make dist`。
- 中间产物放在 `tmp/`，不要提交。
