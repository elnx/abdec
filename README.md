# abdec: Arkts Bytecode DECompiler

`abdec` 是一个鸿蒙 ArkTS 字节码（`.abc`）反编译工具。它可以读取单个 ABC 文件或 HAP/HSP 包，解析 ArkCompiler 方舟字节码、类/方法/字段/字面量等元数据，重建控制流和表达式，并按原工程的源码路径输出一个类似 ArkTS 工程的目录树。

- 支持 Linux / macOS / Windows 交叉编译。
- 解析失败或遇到未实现指令时不会中断整个文件：会跳过坏方法、在输出中留注释并写入报告。

> 输出的目标不是“可重新编译的原始工程”，而是**尽可能接近原始 ArkTS 语义的伪源码**。编译器降级、闭包、状态管理装饰器等会丢失部分原始写法，详见“限制”。

## 构建

```bash
make update         # 拉取最新 isa.yaml 并重新生成 ISA 表
make build          # 自动先执行 update，输出 bin/abdec
make test           # 单元测试
make vet            # go vet
make fmt            # gofmt
make dist           # 自动先执行 update，输出 dist/ 下 6 个平台二进制
make linux          # 单独构建 dist/abdec-linux-x64、dist/abdec-linux-arm64
make darwin         # 单独构建 dist/abdec-darwin-x64、dist/abdec-darwin-arm64
make windows        # 单独构建 dist/abdec-windows-x64.exe、dist/abdec-windows-arm64.exe
make bench POC=/path/to/corpus
make clean          # 清理 bin/ 和 dist/

# 离线构建（跳过 update）
UPDATE=0 make build
UPDATE=0 make dist

# 覆盖 ISA 来源 / 输出
ISA_URL=/path/to/isa.yaml make update
```

`make update` 依次尝试以下来源：

```text
https://raw.gitcode.com/openharmony/arkcompiler_runtime_core/raw/master/isa/isa.yaml
https://api.gitcode.com/api/v5/repos/openharmony/arkcompiler_runtime_core/raw/isa/isa.yaml
https://gitcode.com/api/v5/repos/openharmony/arkcompiler_runtime_core/raw/isa/isa.yaml
```

下载并校验 `isa.yaml` 后，用 `tools/genisa.py` 生成 `internal/isa/table_gen.go`（经 gofmt 格式化，内容变化时才覆盖），并把 `isa.yaml` 保存到 `tmp/isa.yaml`。该步骤需要 `curl`、`python3` 和 PyYAML（`python3 -m pip install pyyaml`）；上游不可达或响应无效时打印警告并沿用现有文件。生成的表已提交，程序运行和普通构建不依赖 Python。

`.github/workflows/daily-release.yml` 每天北京时间 00:00 以及 push 到 `master` 时自动执行 `make update`：ISA 表有变化（或 push 事件）时以 `vX.Y.Z-YYYYMMDD` 为版本构建全部平台二进制，提交变更、打 tag 并发布 Release，随后清理旧 Release。

## 使用

```bash
# HAP / HSP
./abdec -in HiNotePad.hap -out out

# 单个 ABC
./abdec -in modules.abc -out out

# 输入目录（递归处理 .abc / .hap / .hsp）
./abdec -in ./samples -out out

# 指定没有源码信息时使用的模块目录
./abdec -in modules.abc -out out -module entry
```

参数：

| 参数 | 说明 |
| --- | --- |
| `-in` | 输入 `.abc`、`.hap`、`.hsp` 或目录 |
| `-out` | 输出工程目录 |
| `-module` | ABC 中没有 `SOURCE_FILE` 信息时使用的默认模块名，默认 `entry` |
| `-jobs` | 并发反编译 worker 数，默认 `GOMAXPROCS`；通常无需指定，内存受限时可调小 |
| `-version` | 打印版本 |

运行后会输出每个 ABC 的版本、类数、方法数和写出的文件数，并生成 `abdec-report.json`。

## 反编译质量基准（abbench）

仓库自带 `cmd/abbench`，用于把一组 HAP 的反编译结果与原始 ArkTS 源码对比，输出可比较的分数。它不是单元测试；语料放在仓库外，按目录约定发现用例：

```text
corpus/
  case/
    hap/...                     # 原始工程，可含多个子工程
    artifact/*.hap              # 签名 HAP
```

运行：

```bash
go run ./cmd/abbench -poc /path/to/corpus -out tmp/abbench -jobs 16

# 或
make bench POC=/path/to/corpus
```

- 只评测实际编译进 HAP 的源文件（按 ABC 的 `SOURCE_FILE` 过滤），未参与编译的工程文件不计入分母。
- 多工程 `hap/{attacker,victim,...}/` 会拆成多个用例，按 `AppScope/app.json5` 的 `bundleName` 选择对应 HAP；签名、非系统变体优先。
- 源文件与反编译文件优先按路径精确匹配，`.ts`/`.ets` 互换；模块名不一致时才按文件名加目录后缀回退。

每个文件计算：

| 指标 | 权重 | 说明 |
| --- | ---: | --- |
| Token F1 | 30% | 去除注释、临时变量（`$t*`、`a*` 参数等）后的 token 多重集合 F1 |
| 4-gram Dice | 20% | 局部 token 顺序相似度 |
| 声明召回 | 30% | 源码中的类/方法/字段/顶层变量名在反编译结果中出现的比例 |
| 字符串召回 | 20% | 源码字符串字面量在反编译结果中出现的比例 |

缺失（未生成）文件按 0 分计入；综合分数为上述加权和，用例分数按文件宏平均。`-out` 下生成 `bench.json`（逐文件明细）和 `summary.md`（汇总、最好/最差用例）。`-keep` 保留反编译目录，`-filter`/`-limit` 用于快速回归。

除相似度分数外，`bench.json` 和 `summary.md` 还输出独立的审计质量指标（不参与分数权重）：输出字节数、`: any` 标注数、合成/真实标识符比例，以及残留的 `initialRender`/`observeComponentCreation2`、`$capture_*`、`$moduleLex_*`、`goto $L*`、`$tN`/`$accN` 和 elided catch 计数，并列出残留最多的用例和文件，便于跟踪反编译脚手架清理效果。

这是“与源码的相似度”，不是可编译性或语义等价性证明；声明/字符串召回对重命名敏感，token F1 对额外临时变量和结构重排敏感。比较版本时应使用同一语料和同一 `abbench` 版本。

## 性能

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

调优：

```bash
# 默认按 GOMAXPROCS 并发，通常无需指定 -jobs
./abdec -in entry.hap -out out

# 内存受限时限制并发
./abdec -in entry.hap -out out -jobs 16

# GC 压力大、内存充足时降低 GC CPU（峰值内存会上升）
GOGC=200 ./abdec -in entry.hap -out out
```

## 输出结构

HAP 包会先按工程结构解包，再反编译其中的 ABC：

```text
out/
├── entry/
│   ├── libs/arm64-v8a/libentry.so
│   └── src/main/
│       ├── ets/
│       │   ├── modules.abc              # 保留原始字节码，便于复核
│       │   ├── entryability/EntryAbility.ets
│       │   ├── pages/Index.ets
│       │   └── ...
│       ├── module.json
│       ├── module.json5
│       ├── resources/
│       ├── resources.index
│       └── ...
├── pkg_modules/...                      # HAP 内捆绑的第三方 ABC 反编译结果
├── _abc/                                # 直接输入 ABC 时的原始副本
└── abdec-report.json
```

源码路径优先来自 ABC 的 `SOURCE_FILE` 元数据。例如 `entry|entry|1.0.0|src/main/ets/pages/Index.ts` 会被归一化为 `entry/src/main/ets/pages/Index.ets`。没有源码信息时，会根据类描述符推导路径。

反编译结果示例：

```ts
// Decompiled by abdec from ets/modules.abc (abc 24.0.0.0)
// Original source: entry/src/main/ets/pages/Index.ets
// Best-effort reconstruction; the output is not guaranteed to compile.

export class Index {
  storage: any;
  windowKey: string;

  constructor(...args: any[]) {
    this.__isShow = this.createLocalStorageLink(LocalStoragePropName.IS_SHOW_DETAIL, false, "isShow");
    this.storage = LocalStorage.getShared();
    // ...
  }

  $lambda(...args: any[]): any {
    let $t0 = Logger.info($lex0_1, "startLoadWeb");
    // ...
  }
}
```

### ArkTS 通过 NAPI 调用 native

`import native from 'libnfcprobe.so'` 这类 NAPI 场景会恢复为：

```ts
// NAPI native module: libnfcprobe.so (used: trigger, version)
import native from 'libnfcprobe.so';

export class Index {
  run(...args: any[]): any {
    let $t0 = native.version();
    // ...
    let $t2 = native.trigger();
    // ...
  }
}
```

处理内容：

- 解析每个 record 的 module record（`moduleRecordIdx`），还原 `ldexternalmodulevar` 槽位到 `native` 等 import 本地名；槽位按 import 表索引（0-based），ABC 12.0.6.0 与 24+ 一致；
- 兼容旧版 `L&entry/...&;` 描述符与新版 `Lcom.bundle/entry/...;` 描述符的源码路径推导；
- `.so` / `.dylib` / `.dll` 请求会输出真实 `import` 语句，并通过扫描字节码恢复在 native 对象上实际调用的导出名；
- `abdec-report.json` 增加：
  - `abc[].native_imports`：本地名、导入名、`.so`、已使用导出（通过字节码 CFG/寄存器与累加器追踪、别名、命名空间/懒加载/重导出解析调用与引用名，减少简单 lookahead 误报）；
  - `native_libs`：HAP 内 `.so` 列表、NAPI 判定（`napi_module_register` / `napi_define_properties`），以及 `class`/`machine`/`soname`/`needed`/`imports`/`exports` 元数据；
  - `abc[].audit_warning_counts` / `abc[].audit_warnings`：审计校验告警计数与有界详情（未初始化或未绑定的 `$capture_*`/`$lex*`、无定义标签、`// unstructured` 回退、未解析标识符、常量条件、空 `if` 分支、两臂相同的三元、`undefined` 属性访问、unsupported/unknown opcode）。详情带输出文件、方法和可用时的行号（`line`，按最终输出文件行号）。CLI 也会打印 `audit warnings: N (...)` 摘要；详情按文件和 ABC 以种类配额保留，避免某类告警挤占其他种类，计数保持完整。可证明的 `try { obj.prop = prop; } catch {}` 运行时全局探测（RHS 为同名环境全局、catch 为空/注释且无 finally）计入 `ignored_ambient`，不计入未解析标识符告警；
  - `abc[].audit_summary`：基于全部告警（不受详情配额影响）的汇总，包含 `total`、`methods`、`ir_methods`、`fallback_methods`、`raw_warnings`、`rendered_warnings`，以及每种 kind 的 `top_names`/`top_files`/`top_methods` 和各文件告警/置信度明细，便于定位 top offender；`ignored_ambient` 另外记录被分类为环境全局探测的 `total`/`global_probe`/`top_names`/`top_files`/`top_methods`（不计入告警总数）；`residuals` 单独统计编译器和反编译脚手架残留（elided catch、`initialRender`/`observeComponentCreation2`、`$capture_*`、`$moduleLex_*`、`goto $L*`、`$tN`/`$accN`），不计入告警总数；`file_index` 为所有含告警、回退方法或残留的文件输出按路径排序的紧凑完整索引，`indicators` 汇总 NAPI 使用导出/调用、动态 import/代码执行、WebView 加载/脚本、文件/网络/剪贴板/加密等审计关注点的完整计数与有界 top names/files/methods，并为每种指标保留最多 64 条按输出文件/行号/方法排序的 `sites`（`file`/`method`/`line`/`name`），CLI 也会打印 `audit indicators: N (...)` 摘要；`undeclared_backing_member` 告警仅提示未声明且无法从 ArkUI 状态 backing、构造器/字段计划或类 brand 证明的 `this.__*` 引用；原有计数与样本字段保持不变。
  - `abc[].fallback_reasons`：按确定性原因（如 `opaque region`、`generator/async`、具体 opcode、`arkui build` 等）统计未走 value IR 后端的已渲染方法数，便于定位 IR 覆盖短板；正常情况下各项之和等于 `methods - ir_methods`。

native 侧 C/C++ 实现不在 ABC 中，abdec 不会反编译 `.so` 函数体；需要分析 native 漏洞时，可结合 `readelf`、`objdump` 或 Ghidra 对 `.so` 进一步分析。`libnfcprobe.so` 的示例报告：

```json
"native_libs": [
  {
    "path": "libs/arm64-v8a/libc++_shared.so",
    "napi": false,
    "module": "c++_shared",
    "class": "ELF64",
    "machine": "EM_AARCH64",
    "soname": "libc++_shared.so",
    "needed": ["libc.so", "libdl.so"],
    "imports": 42,
    "exports": 12
  },
  { "path": "libs/arm64-v8a/libnfcprobe.so", "napi": true, "module": "nfcprobe" }
]
```

## 实现概要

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

生成文件已提交，构建不需要 Python 或 YAML 解析器。修改 ISA 后重新生成：

```bash
python3 tools/genisa.py /path/to/arkcompiler/runtime_core/isa/isa.yaml > internal/isa/table_gen.go
```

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

## 支持范围与限制

- **动态 ArkTS ABC**：已用 ABC 24.0.0.0（OpenHarmony 6.x）真机系统应用、SDK 文件以及 ABC 12.0.6.0 的 NAPI PoC 工程验证。ISA 表同步到 26.0.1.0。
- **静态 libarkfile**：版本字节中的 static 标记会被识别并拒绝，不会误解析。
- **异常处理**：value IR 与后置恢复支持结构可证明的 try/catch/finally、联合 catch+finally、嵌套 finalizer、try 守卫和异常边循环；异常边 Phi 仍使用保守的 try 入口状态，不可归约/共享 handler/finalizer 控制流等复杂形状仍 fail-closed 回退旧 emitter 或输出注释/线性代码。
- **闭包/装饰器**：`#~@N>#foo`、`$lambda`、`$lex` 等编译器内部命名会尽量清洗或恢复；类/ArkUI 组件的 receiver 捕获映射为 `this`，可证明的外层捕获映射到源绑定并在父方法保留被捕获局部，词法单元按内存单元保留读写而不是折叠为初始化常量，但可证明的模块/全局稳定别名和构造器 receiver 单元会折叠，protobuf 等命名空间 installer 参数捕获会解析为命名空间绑定；嵌套类捕获通过闭包图转为字段/构造参数，匿名箭头回调（含 ArkUI 事件/状态处理器）在调用点内联或重建为局部箭头，少部分无源名、跨闭包遮蔽或缺少实例化证据的捕获仍 fail-closed 保留独立定义/`$capture_` 单元。ArkUI 的 `@Entry`/`@Component`/`@ComponentV2`、`struct` 和 `build()` 依据基类/组件创建/路由证据重建，无法证明的页面保留原样，不等同于完整源码。
- **NAPI/native**：只恢复 ArkTS 侧的 import 与调用边界；native 函数体、参数类型和返回值语义在 `.so` 中，不在 ABC 内。
- **控制流**：多分支 switch（含分组 case、enum/常量标签）、带 try 包装/结果 spill/内层标签的迭代器 for-of、仅含协议清理并 rethrow 的迭代器关闭 try/catch 包装、`while (true) + getIterator(...).next().done` 迭代器循环恢复、try-split/重试循环、guarded-try、安全前向 goto 守卫、可证明前向 guard goto→`if/else`、指向循环体尾标签的 goto→`continue` 与可证明冗余 fallthrough goto 会从 CFG 恢复或化简，未使用迭代器 staging 与重复属性读取会清理，不可达尾部会剪除；编译器纯重抛 guard/类 prologue 的 elided-catch 注释静默省略。仍无法归约的控制流、含用户逻辑的复杂迭代器清理/异常包装、生成器/异步状态机仍输出保守代码或 `unstructured ...` 注释。输出和 `abdec-report.json` 提供审计校验告警及 IR 回退原因统计，帮助定位未初始化捕获、未解析标签/标识符、常量条件、非结构化回退与 IR 覆盖短板。
- **变量名与类型**：局部名和类型从 debug info 的 live range/PC 范围恢复（支持寄存器复用、await 结果、参数、materialized 三元/循环/Phi 值）；发布包缺少 debug info 或局部表缺失时回退 `vN`/`$tN`，缺少参数名时按 arity 合成 `argN`。构造器判定优先依据 ArkTS 方法名编码（`=#`），避免部分 release ABC 把构造器访问标志标到普通编译器成员上导致误判。类型还会从赋值、字段、常量字段值、类/接口继承方法原型、构造器参数和调用点实参约束保守推断；方法返回类型和参数类型在元数据/证据一致时标注，缺失或冲突时回退 `any`。数据流清理会做保守的跨分支/循环/异常路径活跃性死存储删除（有副作用的值保留求值顺序）、单次使用 `$awaitN` 折叠、安全的空字符串拼接折叠，并把连续从同一纯对象字面量解构的模块变量合并为一次绑定；含标签/goto/raw 的方法跳过激进删除。新 value IR 已覆盖分支/循环 Phi、copy propagation、词法环境和 try 入口状态；异常边的精确 Phi 仍是保守近似。类型-only 的 import/interface/const 声明可能被编译器擦除，无法从 ABC 恢复。
- **类层次与类型**：`extends` 从 `func_main_0`/初始化函数的 `defineclasswithbuffer` 超类寄存器恢复（覆盖导入、本地类链和命名空间路径，无法证明时省略）；`implements`/interface 等类型-only 信息可能被编译器擦除。
- **不是可编译工程**：类型、可见性、装饰器、泛型、import 关系等元数据在字节码中不完整，输出主要用于阅读、审计和二次分析。

## 致谢

- OpenHarmony `arkcompiler/runtime_core`：ABC 格式、ISA 定义与解释器语义；
- [abc-decompiler](https://github.com/ohos-decompiler/abc-decompiler)：反编译思路参考；
- `ark_disasm`：用于对照验证反汇编与指令编码。
