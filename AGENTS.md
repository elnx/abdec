# AGENTS.md

## 仓库约定

- 所有 Git 提交信息使用英文。
- `README.md` 使用中文，面向使用者，只保留功能、构建、使用、输出和已知限制等用法介绍；架构设计、实现细节和性能优化设计放在 `AGENTS.md`，不写进 `README.md`。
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

## ISA 生成与自动发布

`make update` 依次尝试以下来源：

```text
https://raw.gitcode.com/openharmony/arkcompiler_runtime_core/raw/master/isa/isa.yaml
https://api.gitcode.com/api/v5/repos/openharmony/arkcompiler_runtime_core/raw/isa/isa.yaml
https://gitcode.com/api/v5/repos/openharmony/arkcompiler_runtime_core/raw/isa/isa.yaml
```

下载并校验 `isa.yaml` 后，用 `tools/genisa.py` 生成 `internal/isa/table_gen.go`（经 gofmt 格式化，内容变化时才覆盖），并把 `isa.yaml` 保存到 `tmp/isa.yaml`；上游不可达或响应无效时打印警告并沿用现有文件。也可手动执行：

```bash
python3 tools/genisa.py /path/to/arkcompiler/runtime_core/isa/isa.yaml > internal/isa/table_gen.go
```

`.github/workflows/daily-release.yml` 每天北京时间 00:00 以及 push 到 `master` 时自动执行 `make update`：ISA 表有变化（或 push 事件）时以 `vX.Y.Z-YYYYMMDD` 为版本构建全部平台二进制，提交变更、打 tag 并发布 Release，随后清理旧 Release。

## 性能与缓存

- 默认并发使用 `GOMAXPROCS`，不要依赖 `-jobs` 或引入全局信号量；分组调度按源码文件并行并优先调度大组，组内使用有界本地 worker 池，避免大组饥饿和尾延迟。
- 保持输出顺序和结果确定性，不以并发换输出顺序。
- 热点路径避免重复解码和重复扫描：方法指令解码、方法索引、闭包图、类布局、模块变量等结果共享缓存；直接或间接改写 AST 后必须同步失效或增量更新相关缓存。
- 继续优化的方向主要是分配/GC 和 I/O：进一步压缩 `Value`/指令结构、流式写文件而不是把所有反编译结果留在内存，以及将 HAP 资源直接流式解包到目标目录；当前每个方法都会构造 AST，GC 仍是并行扩展的主要上限。

### 并行实现与基准数据

当前实现会把每个方法只反编译一次，并按源码文件分组并行，大源码组优先调度。以某大型应用 HAP（ABC 13.0.1.0，11401 类 / 313399 方法，输出 9493 个源码文件，72 核机器）为例：

| 场景 | 优化前 | 优化后 |
| --- | ---: | ---: |
| `entry.hap` 全流程 | ~293.7s | **~12.2s** |
| 仅 `modules.abc` | — | **~10.0s** |

并行与缓存要点：

- HAP/HSP 解包文件落盘与反编译源码写出各使用一组有界 worker 池；
- 源码组之间并行构建，大源码组优先调度；组内方法预热的 worker 池相互独立，不被全局信号量串行化，结果仍按固定顺序输出；
- ABC 方法在 `Open` 后建立只读方法索引；字符串、字面量、模块记录、类布局、模块变量、闭包图和指令解码结果按需缓存，重复分析共享结果；
- 方法指令解码结果为共享缓存，基本块复用解码切片，减少分配和拷贝。

## 架构与实现

### 1. ABC 文件解析（`internal/abc`）

按 `libpandafile` 的磁盘格式实现：

- 文件头、版本、类索引表、Index Section；
- 类的内联 MUTF-8 描述符、父类、接口、`SOURCE_LANG` / `SOURCE_FILE` 等 tagged data；
- 字段：类型编码、名称、访问标志、常量值；
- 方法：原型、访问标志、`CODE` / `DEBUG_INFO` 等 tag、代码项、try/catch 表；
- 字符串池：MUTF-8、ASCII 标记、NUL 终止；
- 字面量数组：`string` / `method` / `i32` / `u1` / `null_value` / 嵌套字面量等 tag；
- 16 位 id 操作数统一通过方法 Index 表解析（与 `ResolveOffsetByIndex` 一致）。

### 2. ISA 指令表（`internal/isa`）

`tools/genisa.py` 从 OpenHarmony `arkcompiler/runtime_core/isa/isa.yaml` 生成 `internal/isa/table_gen.go`，包含：

- 332 个具体 opcode 编码（含 `throw.` / `wide.` / `deprecated.` / `callruntime.` 前缀）；
- 每个字段的位偏移、位宽、操作数类型、操作数读写方向、累加器读写效果、跳转/条件跳转/返回标记；
- 解码器按位读取（支持 4 位寄存器、跨字节字段、64 位立即数）。

生成文件已提交，构建不需要 Python 或 YAML 解析器。

### 3. 反编译器（`internal/decomp`）

流程：

1. **解码 + 基本块**：按跳转目标和跳转后指令切分基本块，建立前驱/后继。
2. **支配关系**：计算 dominator、post-dominator、直接后支配节点，识别自然循环。
3. **结构恢复**：恢复 `if/else`、`while (true) { ... break ... }`、早退 return 守卫；条件臂只从入口可达块生成，避免兄弟臂串入或共享目标分支重复；空分支、无副作用死条件与可证明的提前返回守卫会清理；循环使用显式 `break`，避免依赖复杂的 phi 恢复。
4. **表达式重建**：寄存器/累加器符号执行，折叠 `sta`/`lda`/`mov`/`ldobjbyname`/`stobjbyname` 等链；二元指令严格按 `input0 <op> accumulator` 保留左右操作数顺序（字符串拼接与副作用求值顺序）；函数调用立即落成临时变量以保证求值顺序。
5. **数据流与变量恢复**：基于 CFG 的 def-use/liveness 只把汇合点仍存活的值写回；删除未读取的临时变量和纯局部存储，未使用但有副作用的表达式保留为语句；从 debug info 按寄存器 live range/PC 范围恢复局部变量名与类型（含寄存器复用、await 结果、调用/`new`、materialized 三元/循环/Phi 值），方法原型、字段、赋值和常见标准库方法用于补充类型，纯裸返回方法保守推断 `: void`；单次使用的副作用临时量和死临时声明会收敛；发布包缺少调试参数名且闭包图也无名称证据时，按参数寄存器个数合成 `arg0`/`arg1` 参数签名并去掉 `args[N]` 别名序言；闭包捕获的参数/接收者别名、可重命名裸表达式及可证明的字段初始化转发可恢复固定参数签名，隐藏参数/`args` 捕获保持 fail-closed；前导布尔 `$acc` 菱形会折叠进后续条件并清除死累加器声明；返回类型由字段计划、`this` 字段访问、裸返回/`void`、`async` 的 `Promise<T>`/`Promise<void>` 与生成器约束推断，未知/冲突保持 `any`；多存储死 `$t*`/`$acc*` 绑定在保留副作用语句的前提下删除，纯字面量单次临时量安全内联。
6. **表达式化简**：在汇合点物化分支内写过的值；两臂对同一变量的纯值赋值合并为 ternary（phi-lite）；折叠对象字面量创建后的连续属性赋值、有序累加器菱形（含单次使用布尔取反直写、多用途条件赋值及单用途消费下推到两臂）、字段默认初始化菱形（`let $t = obj.x; if (!$t) obj.x = {}` 等价形状）、数组/对象容器存储折叠、单次使用且可安全内联的局部临时变量/`$await`；删除可证明无副作用的独立比较/`!!` 强转等表达式语句并在产生空分支时修剪；按 switch fallthrough/break/continue 语义做死存储删除（含 decode switch 默认臂）；简化编译器生成的布尔条件形状。
7. **源工程组织**：按 `SOURCE_FILE` 分组；从 ABC module record 拆出顶层 `#*#` 函数、`#%#` 顶层 enum、嵌套类组（含 `#&@...&@...~@...` 嵌套作用域前缀和命名类组）和匿名 lambda 字段，渲染独立类、enum 与顶层函数；从 `func_main_0` 等初始化函数的 `defineclasswithbuffer` 超类寄存器恢复 `extends`（支持导入、本地类链和 `$ns.Base` 命名空间路径，无法证明时省略）；从 `func_main_0` 的 `newlexenvwithname` / `newlexenv` / `stlexvar` / `stmodulevar` 恢复模块级 `const`/`let`（含字面量、数组/对象、`Date.now()` 等简单全局调用、`new` 构造、`new` 初始化数组、lazy/sendable 模块变量载入），对全局检查等 prologue 控制流按 CFG 判定无条件初始化，识别性能埋点 `$perfTracers`/`$perfTargetClasses` 守卫（含新旧 `callrange` 调用点元数据编码和寄存器搬运变体）并作为透明脚手架剥离，不确定/有条件初始化保持 fail-closed；被提升函数捕获的模块词法单元在 `func_main_0` 与闭包间共享文件级绑定，无源名时生成确定性的 `$moduleLex_*` 声明；识别 `definefunc` 对象字面量与非可变接收者属性写入，恢复模块导出槽位/命名空间 wiring 和 `$moduleMain` 中的原型/导出赋值；从 `func_main_0` 恢复 `ObservedV2`/`Observed` 类装饰器与 `Trace`/`Param`/`Local`/`Track`/`Event`/`Once`/`Provider`/`Consumer`/`Computed` 字段装饰器、`Monitor` 方法装饰器并剥离对应 wiring；恢复安全的静态字段初始化（`new`、调用/成员读取、BigInt、位移等），添加类别名/命名空间 helper/临时条件命名空间/默认导出别名清理；恢复静态/实例字段及其初始化，展开/移除可由字段表示的 `static_initializer.call` 与纯 `$moduleMain`/合成构造器/`$perfTraceStates` 脚手架；把项目内模块请求改写为相对路径，并把内部 `@ohos:` 模块映射为公开 `@ohos.*` 或分组后的 `@kit.*` 命名导入。
8. **ArkUI/回调/控制流恢复**：对有 `initialRender` / `observeComponentCreation2` 证据的 `@Component` 页面，从组件 lambda 的 `create`/属性/`pop` 重建声明式 `build()`（含嵌套子组件、条件、`If`/`ForEach`/`ListItem`、自定义组件、动画包装和 key/item generator）；同时恢复有同类组件流证据的类 builder 方法和顶层 `@Builder` 函数并保留前导语句/未知 raw 节点，`build()` 之外的方法不再整体保持 raw observe 形态；恢复是增量的：识别出的组件树正常生成，未识别的语句按原顺序作为 raw 节点保留，不再因单个未知形状放弃整个 `build()`，且 `initialRender` 统一还原为 `build()` 不重复输出；识别 `ObservedProperty*PU`/`SynchedProperty*PU` 状态字段和访问器对，恢复 `@State`/`@Prop`/`@Link`/`@Provide`/`@Consume`/`@ObjectLink` 及存储装饰器、字段初值/类型并统一 `this.__x` 为 `this.x`，覆盖 build/回调/对象字面量中的直接 backing 读取与 `addProvidedVar`/`initializeConsume` 脚手架，跳过纯编译器生成的访问器和 ArkUI 生命周期脚手架；已恢复页面和 builder 的组件/方法命名解析按记录顺序稳定选择，修复重复渲染名导致的非确定性；`catch (any) elided` 诊断仅对无法证明为编译器纯重抛 guard 的异常块输出，构造器/类 prologue 等合成 guard 静默省略；克隆的嵌套 builder lambda 会合并去重，捕获别名在声明顺序上先于引用，对安全的匿名箭头回调，在调用点内联或重建为定义方法内的局部箭头，保留捕获的外层局部/参数；lambda 局部绑定与调用方参数/别名冲突时可证明时做 alpha 重命名，已知全局（如 ArkUI 常量/`$` 模块全局）作为自由引用放行，Promise executor 等构造器实参 lambda 在可证明时内联并抑制独立定义；有定义证据的捕获单元会将 origin 方法参数/词法槽视为闭包捕获，可证明的接收者/默认参数/只写初始化可变捕获单元解析为参数或 `this` 并删除死 staging 存储；跨帧/IR/ArkUI builder 的捕获别名与嵌套声明经 `try`/`catch`/`finally`/`for-of` 传播，提升的 `$lex` 单元以 `undefined` 初始化；嵌套类捕获经闭包图证明后转为实例字段与构造参数并更新实例化点（固定参数重写下按渲染后的参数名匹配并保留原始捕获表达式）；`definefunc` 图证明的嵌套局部函数可在父函数内联后重构，方法作用域内的嵌套类组会独立拆分；Promise/链式回调与定时器闭包保留父方法局部绑定；分组/带前缀匿名 lambda、Promise executor、单次局部箭头 let 与安全对象字面量回调会内联为局部箭头或参数并抑制独立定义；无捕获的模块命名空间/导出/原型 wiring 函数会剥离；前向 guard goto 按可证明 CFG 形状恢复为 `if/else`（含嵌套 guard 链和 fallback 复制保护），未使用的迭代器协议 staging/重复属性读取会被清理；try/catch 内循环的 out-of-line latch 在保证不可抛异常时归入 protected body，恢复结构化 for-of/循环；try 保护臂/短路分支不会把外层 handler 泄漏为重复 `unstructured catch`，可证明的共享 continuation guard、终止臂内的 try/catch、for-of close staging 与 async 纯 undefined 返回会结构化；共享直线终止收尾可内联到显式出口，条件跳转到 update-only 循环 latch 时可恢复为 `continue`；异常循环跨度可覆盖仅处理异常的 handler 尾部，前向 guard 可跨越 try prelude/后置完成尾部，纯重抛 `$exception` 的编译器 catch 包装会在保留语义时移除，`k` 前缀枚举标签支持 switch 恢复；finally/catch 联合清理、try 守卫与 for-of `return` 清理按可证明形状恢复为结构化语句；try-split 循环、重试循环计数器条件、安全前向 goto 守卫与不可达尾部会化简或剪除，其余保持 fail-closed；`undefined == undefined` 等完成检查临时量、常量比较、BigInt/宽松相等及两臂相同的三元会按副作用安全性折叠，保留可能含受保护 `throw` 或 label/opaque 标记的分支。

直线代码、无环分支、自然循环、词法环境和可证明的 try/catch/finally 方法会先经过 value IR 后端（`ir_lift.go` / `ir_cfg.go` / `ir_emit.go` / `ir_region.go` / `ir_loop.go` / `ir_lex.go` / `ir_try.go`）：每次寄存器/累加器写入得到独立的 value，汇合点使用 Phi，控制流只按 Region 树生成，调用/属性读取按字节码顺序物化（同一接收者的属性方法调用直接还原为 `recv.method(...)`，不再生成 `tmp.call(recv, ...)`），支持共享目标短路/可选链/nullish 区域、常量比较折叠及 `ldbigint`、`definegettersetterbyvalue`、`delobjprop`、`setobjectwithproto`、`copydataproperties`、`dynamicimport`、`apply`、`copyrestargs`、`supercallspread`、`getunmappedargs` 等 value/protocol opcode，再进入现有 AST 和后置 pass。switch/for-of、生成器/异步和无法证明结构的异常形状仍回退旧 emitter。CLI 输出和 `abdec-report.json` 的 `ir_methods` 记录实际走 IR 的方法数；`ABDEC_IR=0` 可关闭 IR 路径用于对比。

已覆盖大部分 ArkTS 应用常见指令，包括：

- 属性/索引读写、对象/数组字面量、`createobjectwithbuffer` / `createarraywithbuffer`；
- `callarg*` / `callargs*` / `callthis*withname` / `callthisrange*` / `newobjrange` / `supercallthisrange`；
- 算术、比较、位运算、`typeof` / `in` / `instanceof` / `await`；
- `ldlexvar` / `stlexvar` 闭包变量、`ldexternalmodulevar` / `ldlocalmodulevar` / `stmodulevar`；
- 字符串、整数、浮点、布尔、null/undefined 常量。

未实现或无法可靠恢复的指令会输出 `// unsupported ... at 0x...` 注释，并尽量保留副作用。

### 4. HAP 解包（`internal/hap`）

- 使用标准库 `archive/zip`；
- 解析根目录 `module.json` 得到模块名；
- 保留 `resources/`、`resources.index`、`libs/`、`module.json` 等原文件；
- `.abc` 保留在 `entry/src/main/ets/` 下供复核；
- 所有 ZIP 路径做穿越校验。

### 5. NAPI 与源码路径推导细节

- 解析每个 record 的 module record（`moduleRecordIdx`），还原 `ldexternalmodulevar` 槽位到 `native` 等 import 本地名；槽位按 import 表索引（0-based），ABC 12.0.6.0 与 24+ 一致；
- 兼容旧版 `L&entry/...&;` 描述符与新版 `Lcom.bundle/entry/...;` 描述符的源码路径推导；
- native 导出名通过字节码 CFG/寄存器与累加器追踪解析，覆盖别名、命名空间、懒加载与重导出。
