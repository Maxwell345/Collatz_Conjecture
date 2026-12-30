# 考拉兹猜想证明

**Proof of the Collatz Conjecture · Work in progress**

> **目前只完成了部分研究，尚未证明考拉兹猜想。**
>
> 我们的两周目标是在 **2027 年 1 月 13 日** 前给出一份可独立核查的完整证明。现阶段，手稿研究的是有限时间内一批起点的统计规律，仍需排除始终落在例外集合中的单个起点。
>
> **Only partial results are available. The conjecture remains open.**
>
> Our two-week goal is to produce a complete, independently checkable proof by **January 13, 2027**. The manuscript studies statistics over finite windows. It remains to rule out individual starting values that could stay exceptional at every scale.

## 阶段性成果 · Current results

《考拉兹轨道中的首次下降与二进赋值》 · *First descent and dyadic valuations in Collatz orbits*

2026 年 12 月 30 日 · 30 December 2026

[中文论文 PDF](paper/power-zh.pdf) · [English PDF](paper/power-en.pdf) · [定理 1 源码](lean/Hailstone.lean) · [论文与代码对照表](lean/MAP.md) · [下载整个仓库](https://github.com/Maxwell345/Collatz_Conjecture/archive/refs/heads/main.zip)

**验证状态**　中英文手稿尚待独立审阅。Lean 4 源码尚未编译或通过内核验证，部分推导依赖尚未证明的估计，具体范围见[逐项对照表](lean/MAP.md)。

**Verification status**　The manuscripts await independent review. The Lean 4 drafts have not been compiled or checked by the Lean kernel. The [coverage table](lean/MAP.md) identifies incomplete proofs and conditional arguments.

## 定理 1　冰雹穿幂定理

从任意连续的 $X$ 个正整数出发，令 $L=\lceil\log_2 X\rceil$，只保留前 $L$ 步里始终没有跌破起点的轨道。手稿的主结论是，对每个固定的正整数 $k$，这批轨道中在时刻 $0$ 至 $L$ 经过 $2^k$ 的倍数的比例趋于 $1$，且收敛对区间位置一致。

奇数的乘三加一和随后的除二各计一步。上述比例极限仍允许个别轨道一直成为例外。

## Theorem 1 · Hailstone Divisibility Theorem

Take any interval of $X$ consecutive positive integers and set $L=\lceil\log_2 X\rceil$. Retain the orbits that never fall below their starting values during the first $L$ ordinary Collatz steps. The manuscript states that for each fixed positive integer $k$, the proportion of retained orbits visiting a multiple of $2^k$ by time $L$ tends to one, uniformly in the location of the interval.

Both endpoints count. Tripling an odd integer and adding one counts as one step, and the following halving counts as another. A density statement can still allow individual exceptions.

## Lean 4 审阅入口 · Reviewing the code

| 文件 | 用途 |
|---|---|
| [Hailstone.lean](lean/Hailstone.lean) | 定理 1 的独立草稿，仅导入 Mathlib · Theorem 1 in one file |
| [CollatzPowers.lean](standalone/CollatzPowers.lean) | 24 个证明模块的合并版 · Combined source for all included proof modules |
| [lean/](lean/) | 可分工审查的 Lake 工程 · Modular Lake project |
| [MAP.md](lean/MAP.md) | 逐条标注 23 个编号结果的覆盖情况 · Coverage and outstanding assumptions |
| [审阅说明](lean/README.md) | 版本配置与可选检查命令 · Toolchain and suggested checks |

先看 `Hailstone.hailstone_divisibility` 和 `Hailstone.hailstone_uniform`，再沿对照表回查证明。合并版与拆分版包含相同的证明声明，选一种即可。

For Theorem 1, start with `Hailstone.hailstone_divisibility` and `Hailstone.hailstone_uniform`. The combined file and the modular project are alternative layouts of the same draft. The target versions are Lean 4.24.0 and Mathlib v4.24.0.

欢迎在 [Issues](https://github.com/Maxwell345/Collatz_Conjecture/issues) 反馈数学或代码问题，请附上论文式号或源码位置，以及可复现的诊断信息。

For review comments, please include the equation number or source location and any reproducible diagnostics.
