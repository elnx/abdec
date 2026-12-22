# abdec: Arkts Bytecode DECompiler

`abdec` 是一个鸿蒙 ArkTS 字节码（`.abc`）反编译工具。它可以读取单个 ABC 文件或 HAP/HSP 包，解析 ArkCompiler 方舟字节码、类/方法/字段/字面量等元数据，重建控制流和表达式，并按原工程的源码路径输出一个类似 ArkTS 工程的目录树。

- 支持 Linux / macOS / Windows 交叉编译。
- 解析失败或遇到未实现指令时不会中断整个文件：会跳过坏方法、在输出中留注释并写入报告。

> 输出的目标不是“可重新编译的原始工程”，而是**尽可能接近原始 ArkTS 语义的伪源码**。编译器降级、闭包、状态管理装饰器等会丢失部分原始写法，详见“支持范围与限制”。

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

# 覆盖 ISA 来源
ISA_URL=/path/to/isa.yaml make update
```

`make update` 需要 `curl`、`python3` 和 PyYAML（`python3 -m pip install pyyaml`）；上游不可达或响应无效时会沿用仓库中已提交的 ISA 表。生成的表已提交，程序运行和普通构建不依赖 Python。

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

运行后会输出每个 ABC 的版本、类数、方法数和写出的文件数，并生成 `abdec-report.json`。默认会启用 value IR 后端，`ABDEC_IR=0` 可关闭 IR 路径用于对比。

### 性能调优

```bash
# 默认按 GOMAXPROCS 并发，通常无需指定 -jobs
./abdec -in entry.hap -out out

# 内存受限时限制并发
./abdec -in entry.hap -out out -jobs 16

# GC 压力大、内存充足时降低 GC 频率（峰值内存会上升）
GOGC=200 ./abdec -in entry.hap -out out
```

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

处理内容与报告字段：

- `.so` / `.dylib` / `.dll` 请求会输出真实 `import` 语句，并通过扫描字节码恢复在 native 对象上实际调用的导出名（支持别名、命名空间、懒加载与重导出）；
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
