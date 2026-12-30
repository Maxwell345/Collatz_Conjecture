# 考拉兹轨道中的首次下降与二进赋值 · Lean 4 证明草稿

对应 2026 年 12 月 30 日中英文手稿《考拉兹轨道中的首次下降与二进赋值》 / *First descent and dyadic valuations in Collatz orbits*。

**未运行，未编译，尚未通过 Lean 内核验证。** 本包覆盖定理 1 的证明链及部分扩展结果，[逐项对照](MAP.md)列出了仍缺的证明和条件。 这份源码供同行检查，可能存在语法、类型推断、库接口或证明策略错误。文中的“已写”只表示文件内给出了证明脚本。请勿将本包标为已经形式化验证的论文或考拉兹猜想的证明。

## 只看定理 1

直接看 [Hailstone.lean](Hailstone.lean)。文件只导入 Mathlib，不依赖本包的其他文件。搜索以下声明即可从结论往前读。

| 想检查什么 | 在命名空间 `Hailstone` 中搜索 |
|---|---|
| 固定正整数 k，区间位置可变，式（1） | `hailstone_divisibility` |
| 先选误差与统一阈值，再选区间的左端点 | `hailstone_fixed_uniform` |
| 同时允许 k 随 X 增长的完整一致性 | `hailstone_uniform` |
| 两个参数都取为 X 的函数 | `hailstone_moving` |
| 分母最终非空和式（4）的定量估计 | `paper_eq_four` |

普通映射 C 把奇数的乘三加一和随后的除二分别记作一步。I 取半开区间 [a,a+X)，有 X 个整数。L 用 `Nat.clog 2 X` 表示，`horizon_formula` 对正 X 证明它等于向上取整的二进对数。定理只对正左端点、正指数作出断言。

`NoDrop` 从时刻 0 检查到 L，第 0 步恒等于起点。定理 1 的 `Hit` 包含第 L 步。第 2 节的 `Waiting` 检查 0 到 t−1，允许在 t 命中。第 1.1 节的 `J` 统计奇数发起的命中，连续除二不会重复计数。

## 单文件和拆分版

单独提供的 `CollatzPowers.lean` 依次合并下表中的 24 个证明模块，移除了本地导入，保留 `import Mathlib`。它不包含两份审查指令。压缩包使用拆分版，便于群友分工审阅。两种布局包含相同的证明声明，选择其中一种即可。

## 文件与范围

| 文件 | 内容 |
|---|---|
| [Hailstone.lean](Hailstone.lean) | 第 1 节定理 1 的证明草稿，包括式（1）至（4） |
| [Frequency.lean](Frequency.lean) | 第 1.1 节式（5）的依概率收敛，入口为 `paper_eq_five` |
| [Orbits.lean](Orbits.lean) | 最小反例的性质、必遇四的倍数、循环避开八、式（14）及单个同余类的取整误差 |
| [Renewal.lean](Renewal.lean) | 式（8）至（10）、（13）、（15），式（16）中等待概率的双边界，附录 A 的根和均值比较 |
| [Waiting.lean](Waiting.lean) | 第 3 节实际轨道与停止串的唯一对应、精确分拆和有限计数误差 |
| [ShortInterval.lean](ShortInterval.lean) | 第 4 节的分组取整误差、等待集合大小、时刻 L 的有限事件概率误差 |
| [Concentration.lean](Concentration.lean) | 式（17）在所需停止前缀的版本、引理 4 及式（18） |
| [Growth.lean](Growth.lean) | 定理 2(a) 式（6）、定理 2(b) 在 j=L 的部分、式（19）、（20）和大指数截断 |
| [Band.lean](Band.lean) | 式（23）、（24）及截至 1.7L 的下降，延至 2L 的 `band_from_overrun` 显式要求式（25） |
| [Clusters.lean](Clusters.lean) | 最大赋值、连续命中段数及定理 1 对极值下侧的直接推论 |
| [CriticalRoot.lean](CriticalRoot.lean) | 零漂移参数的唯一性、式（47）、对数展开的二次余项 |
| [Positive.lean](Positive.lean) | 式（49）至（51）、从式（53）与（62）的序列版本推出泊松点概率和式（45）的条件推论 |
| [Peaks.lean](Peaks.lean) | 式（46）第一行的条件推论，第二行在 t=L 的独立论证 |
| [Terminal.lean](Terminal.lean) | 定理 18 的最后片段、线性条件和精确权重 |
| [LinearCount.lean](LinearCount.lean) | 正路径的线性计数和双同余类误差 |
| [CriticalBounds.lean](CriticalBounds.lean) | 定理 18 所需的较弱一致常数界及参考和上界 |
| [FirstNegative.lean](FirstNegative.lean) | 式（57）、整数间距、起点界和截断权重 |
| [Direct.lean](Direct.lean) | 式（56）的直接计数，入口为 `paper_eq_fifty_six` |
| [DirectLimit.lean](DirectLimit.lean) | t=L 时仅以式（53）为额外分析输入的泊松推论 |
| [IntervalMoment.lean](IntervalMoment.lean) | 引理 5，离散三角权和等指数 Hölder 不等式 |
| [Spacing.lean](Spacing.lean) | 引理 6，以子空间定理所给的有限直线结论 `TwoForms` 为显式输入 |
| [Binary.lean](Binary.lean) | 引理 7 的带状态估计、式（22）和两个可用常数 |
| [ClusterTails.lean](ClusterTails.lean) | 第 20 节在生成函数上界下的集中界、方差的上下界和三阶误差 |
| [Normal.lean](Normal.lean) | 在一致泰勒估计与扩展权重转移条件下的标准化矩母函数极限 |
| [AuditMore.lean](AuditMore.lean) | 供审阅者检查扩展模块结论类型、条件及公理依赖的可选命令 |
| [Audit.lean](Audit.lean) | 主文件通过后可选的定理类型和公理依赖检查指令 |

完整的逐项对照见 [MAP.md](MAP.md)。未覆盖的论证未作为公理或假设并入定理 1。

## 交给审阅者

目标环境为 Lean 4.24.0 和 mathlib v4.24.0，版本信息见 `lean-toolchain` 与 `lakefile.toml`。压缩包仅含源码与说明，无依赖缓存、编译产物或验证日志。

有现成对应版本 Mathlib 工程的审阅者可先单独打开主文件。使用本目录的 Lake 工程时，以下为供审阅者选择的命令，本次均未执行。

```sh
lake update
lake exe cache get
lake build Hailstone
lake env lean Audit.lean
```

主文件之外的模块可以分别检查，`Frequency` 和 `Orbits` 都导入 `Hailstone`，`Renewal` 导入 `Orbits`，`Waiting` 导入 `Renewal`。

```sh
lake build Frequency
lake build Band
lake build Peaks
lake build DirectLimit
lake build IntervalMoment Binary Spacing Normal
lake env lean AuditMore.lean
```

反馈问题时请记录首条错误的文件名、行号和完整诊断。检查条件推论时，请同时查看声明的类型和公理依赖，显式输入不会出现在公理清单里。

原始发布包 `collatz-powers.zip` 的 SHA-256 为 `7602efd711b5b87578b1fd02d044fd73ba1ee39e9374c04aae1cec3b2db5828f`。
