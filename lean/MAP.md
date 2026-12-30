# 论文与 Lean 源码对照

本说明与源文件配套使用。这里只标记写出了哪些推导，不报告任何 Lean 检查结果。

## 全文 23 个编号结果

“有脚本”指已经写下相应的论证，全部尚待 Lean 检查。“部分”仅覆盖指定范围。“条件”需要给出所列输入的独立证明。“未写”表示本包没有这一结果的证明脚本。

| 手稿编号 | 范围 | 对应声明或尚缺环节 |
|---|---|---|
| 定理 1 | 有脚本 | `hailstone_uniform` 与 `hailstone_divisibility`，固定与增长指数均含 |
| 定理 2 | 部分及条件 | (a) 见 `paper_eq_six`，(b) 见 `band_to_seventeen_tenths`，全段还需式（25） |
| 定理 3 | 部分 | 时刻 L 且 2≤m≤L/10⁶ 的 `early_B_error` 与 `early_packet_law`，尚缺完整时间区间及高赋值记录的全部转移 |
| 引理 4 | 有脚本 | `paper_lemma_four` 与 `Typical`，打包了式（18）的三个条件 |
| 引理 5 | 有脚本 | `IntervalMoment.paper_lemma_five` 的离散三角权与 Hölder 分组估计 |
| 引理 6 | 条件 | `Spacing.lemma_six_of_two_forms` 的外部输入为 `TwoForms` |
| 引理 7 | 有脚本 | `Binary.paper_eq_twenty_two`，含通用与特殊参数两种偏差界 |
| 引理 8 | 未写 | 在最大项处切分的混合矩估计 |
| 定理 9 | 未写 | 两倍对数时间的例外数幂次界 |
| 引理 10 | 未写 | 一般时间范围的片段长度尾界 |
| 引理 11 | 未写 | 变参数局部中心极限定理 |
| 定理 12 | 未写 | 条件相位的格点频率和 |
| 引理 13 | 未写 | 非零进位成本的指数矩 |
| 推论 14 | 未写 | 布朗运动的函数极限 |
| 推论 15 | 部分 | 仅在 t=L 的全体极值结论见 `all_peak_at_L`，使用含末时刻的约定，未写整个时间范围的成串命中分布 |
| 定理 16 | 部分及条件 | `peak_lower_window` 与 `all_peak_at_L` 有脚本，`peak_limit_of_inputs`、`poisson_of_inputs`、`survivor_peak_of_inputs` 需要式（53）、（62）的相应输入 |
| 引理 17 | 部分 | `positiveRef_upper` 是较弱的上界，`reference_free_lower` 是无约束情形的较弱下界，未给式（52）、（53）的完整证明 |
| 定理 18 | 有绝对误差脚本 | `paper_eq_fifty_six` 与 `direct_unrestricted`，一般相对误差推论需结合式（52） |
| 引理 19 | 未写 | 保持正路径的六位互换 |
| 引理 20 | 未写 | 首次过界和最大偏差的联合估计 |
| 定理 21 | 部分及条件 | 在 t=L 由 `weighted_at_L` 输入式（53）得到所需比值极限，未写整个区间及指定误差阶的式（62） |
| 推论 22 | 未写 | `waiting_and_surviving` 处理交集事件，未给反向条件的渐近式 |
| 定理 23 | 部分及条件 | `chernoff_of_envelope` 需要 `PgfEnvelope`，`normal_mgf_of_inputs` 需要 `NormalTaylor` 与 `NearOneTransfer`，未给出由矩母函数极限推出弱收敛的最后一步 |

## 定理 1 的证明链

| 论文中的步骤 | Hailstone.lean 入口 | 对照要点 |
|---|---|---|
| 式（1）与样本 | `C`、`T`、`horizon_formula`、`survivors`、`hits`、`proportion` | 起点与终点都计入命中时刻，全程未跌破起点 |
| 普通步与合并步 | `cost_clock`、`bits_add`、`bits_split` | 每个 1 比 0 多用一个原始步 |
| 式（2） | `affine`、`offset_sum`、`paper_eq_two` | 先归纳递推，再恢复按位显式求和 |
| 余数类的双射 | `code_iff_modEq`、`period_image`、`period_fiber`、`fiber_bounds` | 从任意左端点起取完整周期，各字恰好一次 |
| 换权 | `R_formula`、`tilt_zero`、`tilt_one`、`R_lower`、`R_upper`、`change_of_weight` | 两种位的恒等式相乘，得到文中的 R 与 b |
| 停止字 | `cut_cost`、`stopped_trace`、`stop_mass` | 最后可能多用一个除二步，通过补齐到固定长度把互斥性写成精确有限和 |
| 最低点移位 | `minimum_cut`、`rising_rotation`、`Rising.strict`、`rotation_count` | 采用不等号 ≥ 0 定义前缀条件，非空前缀由 `height_ne_zero` 得到严格正 |
| 式（3） | `rising_survives`、`lower_cylinders`、`stirling_window`、`centre_facts`、`denominator` | 取整到中心层，前缀增益转回普通步，用 Stirling 对数余项给出统一常数 |
| 加一修正 | `log_steps`、`clock_inputs`、`surviving_height` | x ≥ t 时校正有界，允许末尾一步，H ≥ −2 |
| 未命中上界 | `needle`、`avoidWeight_exact`、`hit_after_prefix`、`stopped_avoid_bound`、`transfer_large`、`numerator` | 首先检查前 ⌊t/2⌋ 位内互不相交的组，匹配是命中的充分条件 |
| 式（4） | `small_normalization`、`count_split`、`gap_identity`、`paper_eq_four` | 给 x < t 的起点留出至多 t 个名额，误差中的因子为 t√t |
| 一致极限 | `range_lower`、`block_lower`、`avoid_power`、`small_power`、`scaled_error` | 对数窗口内，括号中的两个误差各压到 t 的负四次幂以下，阈值与位置无关 |
| 定理 1 | `hailstone_uniform`、`hailstone_fixed_uniform`、`hailstone_divisibility`、`hailstone_moving` | 分别给出一致阈值、固定指数及序列形式 |

## 第 1.1 节式（5）

文件 `Frequency.lean`。入口 `paper_eq_five`，其事件见 `frequencyBad` 与 `J_card`。在原文的无限独立位串中这里只使用前 t 位，因此直接在固定长度的有限空间求和。

1. `trigger_iff` 和 `J_clock` 把奇数触发次数转为读到的模式数。
2. `clock_window_error` 允许末端至多 k 个不完整模式和一个时钟误差。
3. `referenceLength` 把 t/(1+p) 向下取到 k 的整数倍，便于把所有起始位置恰分成 k 类。`cost_increment` 与 `length_control` 用耗时随位数至少每位加一的单调性控制随机停止长度。这把原文的两个确定时刻尾界改写成一个确定时刻的偏差界。
4. `class_decomposition` 把所有模式按起始位置模 k 分类。`fluct_mgf` 只在一类之内做乘积分解，`envelope_mean` 对不同类求和。
5. `trigger_comparison`、`bad_stop_bound`、`frequency_numerator` 依次控制确定性误差、倾斜概率和实际坏起点数。
6. `transfer_ratio` 和 `frequency_uniform` 用式（3）还原条件概率，`rate_formula` 把结果写成 q^(k−1)/(1+θ)。

## 第 2 至第 3 节

| 所在文件 | 论文中的位置与入口 |
|---|---|
| Orbits | `least_counterexample`，`avoid_four_affine`，`avoid_four_dvd`，`hits_four`，`cycle_avoids_eight` |
| Orbits | `waiting_succ_iff`、`waiting_and_surviving` 处理两种截止约定，`paper_eq_fourteen` 在同余式两边乘以 3^K，`fiber_discrepancy` 给出一个同余类的绝对误差 |
| Renewal | `waiting_root_exists`、`paper_eq_eight`、`mean_step`、`theta_fine`、`paper_eq_nine`、`drift_switch`、`mean_tends_two` |
| Renewal | `paper_eq_ten` 和 `waitingMass` 给出 P 和 b 的递推。非正剩余时间统一写为自然数 0 |
| Renewal | `paths`、`path_stats`、`path_last`、`paper_eq_thirteen`、`path_normalization`、`path_tilt`、`paper_eq_fifteen`、`overshoot_bounds`、`waiting_scale` |
| Waiting | `run_valuation`、`waiting_run`、`odd_packet_iff`、`packet_unique`、`waiting_code`、`packets_partition`、`packet_reference`、`event_rounding`、`B_rounding` |

## 第 4 节

- 在 ShortInterval.lean 中可搜索 `packet_count`。对于小 K，`damp_paths` 使用原文的 1/4 标记权，把各停止长度的和放在一起估计。对于大 K，`many_tiles` 从码长推得每个包的参考质量下界。`early_B` 和 `early_packet_law` 只处理 t=L 且 2 ≤ m ≤ L/10⁶ 的情形。
- `gap_mgf`、`prefix_mgf`、`tilted_maximal` 给出独立抽取片段后在停止处截断的前缀偏差估计。停止后的和保持常值，只有停止前的部分用于式（18）。`K_close`、`atypical_count`、`paper_lemma_four` 处理三个同时成立的条件及例外比例。
- `ordinary_packet` 确认 N(h+s)=K，`ordinary_separation` 利用相邻两次输入不能同为奇数。`paper_eq_nineteen` 对任意 j≤2L 给出高度包络，`paper_eq_twenty` 给出停止点的上界。
- `paper_eq_six` 的例外比例有统一正指数。`narrow_down`、`initial_union_bound`、`truncate_complement` 和 `switch_at_L_down` 处理第 L 步的下降及任意高的目标。

## 第 5 节的三个工具

- `IntervalMoment` 中 N 对应 2ᴸ，Q 对应位数决定的模数。小于 N 的圆周距离写成两点差。`tent_majorant` 和 `tent_support` 从区间点对计数出发，`tent_fourier` 给出非负傅里叶系数，`weighted_holder` 处理等指数 Hölder，`moment_bound` 展开 r 正 r 负的 2r 次矩。
- `Spacing` 把子空间定理用到的有限直线特例单列为 `TwoForms`，没有在本包中证明这一外部结果。`near_lift` 清除奇系数，`separation` 排除有限个非一斜率，`packing` 从间距推到计数。字母 M=n_tot−u，代码将 g·3ᵇ 的指数上界写成显式参数 A。
- `Binary` 从状态 l 的转移概率出发，`scaledPsi_sum` 给出 3ᶠ ψ 的整数式。`residueProbability` 把余数目标也乘以同一单位 3ᶠ。`parity_indicator`、`next_bias_bound` 和 `probability_potential` 逐列递推。`binary_general`、`binary_special` 对应 2/3 和 0.42。
- 这些工具分开给出，尚未把它们拼接成式（25）的完整八次矩证明。

## 第 6 节的初等部分及条件推论

`Band.lean` 中的 `paper_eq_twenty_three` 先做公平位串的指数矩估计，再用 `suffix_inj` 转回区间。式（24）的时间包络见 `paper_eq_twenty_four`。`first_band` 和 `second_band` 分别处理 1.7L 之前和之后的时间。

`band_to_seventeen_tenths` 覆盖 L ≤ j ≤ 1.7L。对于整个 L ≤ j ≤ 2L，`band_from_overrun` 是一个条件推论。其输入 `OverrunEstimate` 是式（25）的明确数学陈述，只有在给出该输入的证明后才能据此得到定理 2(b) 全文结论。

## 最大赋值与命中段数

- Clusters.lean 中 `clusterStart` 记录一段命中的首个时刻，`cluster_count` 保留初始时刻的指示项，`clusters_iff_peak` 对正起点证明 N=0 当且仅当 M≤m。`peak_lower_window` 由定理 1 得到 t=L 的下侧界。
- CriticalRoot.lean 中 `balance_zero_iff`、`critical_root_exists`、`critical_bounds` 和 `critical_mean_eq` 给出均值方程的根及界。为减少对微积分接口的依赖，`critical_log_expansion` 用对数的切线不等式和幂差界控制泰勒余项，保留 m²q^(2m) 的一致界。
- Positive.lean 中 `terminalLists` 保留完整片段列表，`endMass` 包含式（51）的 1/2，`paper_eq_fifty_one` 直接对每一条路径相加而不合并同高度项。`coefficients_from_pgf` 逐项提取概率生成函数的系数。`poisson_of_inputs` 和 `peak_limit_of_inputs` 需要 `ReferenceRatio` 与 `WeightedTransfer`，分别是式（53）和式（62）在给定序列上所需的估计。
- Peaks.lean 中 `survivor_peak_of_inputs` 使用上述两项输入在上下阈值处的实例。`all_peak_at_L` 在全体起点上涵盖 0 到 L 的观测，使用第 4 节的有限计数在 L+1 时刻估计等待集合，并未声称已覆盖推论 15 的整个时间范围。

## 定理 18 的独立路线

1. `terminal_exists`、`terminal_unique` 将正奇数起点分解到最后一次奇数操作。`terminal_positive` 按每个片段先升后降的顺序证明逐步的线性条件等价于式（50）。`terminal_weight` 保留最后一个片段的真实触发条件。
2. `cyl_weight_short` 在 b≤m 时减去 1−u 倍的长片段同余类，`cyl_weight_long` 在 b>m 时直接乘 u。`linear_count_bound` 把取整误差加总。
3. `kappa_bounds`、`weak_R_lower` 和 `direct_base_lower` 只取本节够用的常数界。`stopped_critPath` 证明定长停止路径质量不超过一，`positiveRef_upper` 给出 d≤8Rᵗ。这里不声称证明式（48）全部精确界或式（52）。
4. `first_negative_exists`、`paper_eq_fifty_seven`、`extra_size`、`charge_first_negative` 处理实际未下降而线性条件首次失败的多余起点，使用对数切线界 1/(3ᴷ+1) 和整数间距，放宽到每个同余类至多 j 个起点。
5. `red_total`、`sum_extra` 与 `paper_eq_fifty_six` 合并两个误差来源，给出绝对常数 336。`direct_unrestricted` 对应无约束情形。
6. `weighted_at_L` 以式（3）给无约束分母下界，用式（56）在 t=L 控制实际计数，只需再输入式（53）在所选序列上的实例，就得到 `poisson_at_L_of_reference`。该步骤未借用式（62）的长时间结论。

## 第 20 节的集中界和波动

`ClusterTails.lean` 用 `PgfEnvelope` 明确要求生成函数在 [0.99,1.01] 的上界。`chernoff_of_envelope` 按论文取 u=1±ε/100，以指数 Markov 不等式得到式（64）的条件版本。`variance_sandwich` 直接从方差公式得到统一下界，`scaled_cubic` 控制标准化后的三阶误差。

`Normal.lean` 将 s=0 附近的三阶一致余项和权重转移分别列为 `NormalTaylor` 与 `NearOneTransfer`。`normal_mgf_of_inputs` 在这两个前提下得到 exp(b²/2) 的矩母函数极限，未在 Lean 中证明这两个前提，也未将该极限转换为分布弱收敛。

## 边界

目前这些证明脚本覆盖定理 1、式（5）、定理 2(a)、引理 4、定理 18 的绝对误差界及上述辅助结果。参考分布的漂移符号本身不能推出实际整数的整段估计，逐个余数类的取整误差也不能直接推出长时间内的全变差估计。文中编号 2 至 23 的结果未全部形式化，尤其长时间的相位估计、首次过界、极值的泊松极限与中心极限定理不在主文件的证明链中。
