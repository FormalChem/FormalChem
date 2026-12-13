# 合成氨反应机理

> 中文译本，对应英文 [`Papers/NH3SynthesisMechanisms/README.md`](README.md)，以英文版为准。
> 同步标记：与英文页同提交维护。

面向热催化与电化学合成氨中五类典型机理家族的标准模型套件。

**来源。** 本套件形式化一个在此定义的标准模型。每一机理家族均具有各自的速率方程与假设条件，且每一条定理均严格从这些假设推导得证。共享定义位于 `Papers/NH3SynthesisMechanisms/Common.lean`。各机理家族的模型假设载于各自文件的模块文档注释中。公开定理陈述汇总于 `Papers/NH3SynthesisMechanisms/Statement.lean`，共 39 条，每条均以同名方式显式转发其所属模块的定理。

**目录条目。** `M4-A6` —— `proved`、`standard_only`、39 条定理。

## 共享定义

`Common.lean` 固定了全套件使用的核心对象。

- `ModelAssumptions` 描述平衡覆盖度分支。它携带正的解离吸附常数 `K`、满足 `-4 < a` 的侧向相互作用参数 `a`、对任意 `p > 0` 落在开区间 `(0,1)` 内的覆盖度 `θ p`、`θ` 的可微性，以及 Fowler–Guggenheim 平衡条件 `log √(K p) = logActivity a (θ p)`。
- `reactionOrder r p` 是正速率对分压的点弹性：

  ```
  reactionOrder r p = p · d/dp log r(p)
  ```

  即对应分压的反应级数。在速率 `r` 取正值且导数为 `v` 的点处，`reactionOrder_of_hasDerivAt` 将其改写为 `p · (v / r p)`。
- 两种单中心速率为 `dissRate = A (1-θ)² e^{-b θ}`（双空位）与 `assistedRate = A θ (1-θ) e^{-b θ}`（一空位加一吸附氢位）。其中 `A` 为正的速率指前因子，`b` 为过渡态侧向相互作用系数，与平衡相互作用参数 `a` 区分。级数函数 `diss` 与 `assisted` 由精确级数定理和分离界定理共用。
- `langmuir_branch_exists` 与 `modelAssumptions_nonempty` 证明该分支族非空：任意正的 `K` 均给出 `a = 0` 的 Langmuir 成员。

## 模块布局

| 文件 | 作用 |
|---|---|
| `Common.lean` | 反应级数泛函、`ModelAssumptions`、`dissRate`、`assistedRate` 与级数函数 |
| `FrumkinTemkin.lean` | Fowler–Guggenheim 平衡、覆盖度上界、纯解离与氢辅助级数、Temkin 位点平均 |
| `VolcanoDecoupling.lean` | 仿射能垒、火山图极小值、CHE 限制电位、双功能极小极大界与串联 TOF |
| `MvKDegeneracy.lean` | 空位占比、反应级数三元组 `(α, β, γ)`、分支匹配、钉扎空位瞬态交换 |
| `ElectroLiSEI.lean` | 竞争 Langmuir 通量、损失比与损失份额、FE 上确界、LiH 分支、锂相电位窗口 |
| `FalsificationKernel.lean` | 区间见证、盒覆盖排除、级数间隙界、单模态同位素比、`RetainedMode`、`CleavageFit` |
| `Statement.lean` | 公开定理陈述，每条结果对应一个入口，均以同名显式转发模块定理 |

公开定理位于命名空间 `Papers.NH3SynthesisMechanisms`。模块内部定理再深一层命名空间，例如 `Papers.NH3SynthesisMechanisms.FrumkinTemkin`。

## 定理映射

每一行对应 `Statement.lean` 中的一条定理。公开声明按名称调用对应模块定理、复述其完整签名并保持相同短名，因此本映射为每项结果指向唯一的公开入口。

### A. Frumkin 平衡与氢反应级数（7）

| 声明 | 陈述与假设 |
|---|---|
| `frumkin_equilibrium_exists_unique` | 对任意 `K > 0` 与 `a > -4`，存在满足 `M.K = K` 与 `M.a = a` 的分支，且对任意 `p > 0` 与 `x ∈ (0,1)`，`log √(K p) = logActivity a x` 成立当且仅当 `θ p = x`。每一正分压处覆盖度唯一。 |
| `frumkin_coverage_cap_iff` | 对任意 `p > 0` 与 `t ∈ (0,1)`，`θ p ≤ t` 当且仅当 `K p ≤ (t/(1-t) · e^{a t})²`。 |
| `frumkin_strict_slope_and_log_deriv` | `logActivity a` 在 `(0,1)` 上严格递增当且仅当 `a ≥ -4`。在 `a = -4` 时其导数在 `x = 1/2` 处为零；其导数在每一内点均为正当且仅当 `a > -4`。此外 `p · θ'(p) = θ(1-θ) / (2(1 + a θ (1-θ))) > 0`。 |
| `frumkin_pure_dissoc_order_exact` | `A (1-θ)² e^{-b θ}` 的反应级数为 `diss(θ, a, b)`。当 `a = b = 0` 时覆盖度退化为 `√(K p)` 处的 Langmuir 等温式，级数为 `-θ`。 |
| `frumkin_pure_dissoc_order_interval_bounds` | 三种区间界：当 `a ∈ [0,W]` 且 `b ∈ [0,B]` 时，`-(1 + B/8) < order < 0`；当 `b ≥ -2` 时，`order < 0`；当 `a ∈ [-W,W]`、`b ∈ [-B,B]` 且 `W < 4`、`B > 2` 时，`order ≤ (B-2)² / (8B(1 - W/4))`。 |
| `frumkin_h_assisted_order_exact_and_ceiling` | `A θ (1-θ) e^{-b θ}` 的反应级数为 `assisted(θ, a, b)`，等价于 `1/2 - θ (2 + (a+b)(1-θ)) / (2(1 + a θ (1-θ)))`。当 `a ≥ 0` 且 `a + b ≥ 0` 时严格小于 `1/2`。 |
| `temkin_heterogeneous_pure_dissoc_order_neg` | 对 `[0,1]` 上连续非负且至少在一点严格为正的权重 `A`，位点平均速率 `∫₀¹ A(s)(1-θ_s)² ds` 为正，在 `p` 处导数为 `-∫₀¹ A(s)(1-θ_s)² θ_s ds / p`，反应级数为负；每一局部位点分布均为内点占据。 |

### B. 单中心与双功能标度关系（5）

| 声明 | 陈述与假设 |
|---|---|
| `single_site_volcano_ceiling` | 对 `a₁, a₂ > 0`，`volcanoMinimum a₁ a₂ b₁ b₂ ≤ max(a₁ x + b₁, -a₂ x + b₂)`，等号成立当且仅当 `x = (b₂-b₁)/(a₁+a₂)`。该仿射上包络有唯一极小值点。 |
| `electrochemical_che_overpotential_floor` | 若 `-(a₁+a₂) Ueq < a₂ b₁ + a₁ b₂`，则 CHE 过电位 `Ueq + volcanoMinimum` 严格为正，且任意描述符给出的过电位均不低于该值。限制电位 `-singleBarrier` 按每个限速步转移单电子解释。 |
| `bifunctional_minimax_and_breakthrough_iff` | 对 `γ > 0`，`dualMinimum` 是双功能能垒上包络可取到的最小值；存在双中心描述符对严格突破单中心极小值当且仅当两个转移偏置 `δ₀, δ₁` 均严格低于单中心极小值。 |
| `bifunctional_tof_general_comparison` | 在正斜率 `a₁, a₂`、正指前因子 `A₁, A₂, Atr` 与正 `R, T` 下，显式给出的 `optimal_tof` 是两步串联 TOF 的全局最大值；三步串联 TOF 超过它当且仅当三步总等待时间小于该最大值的倒数。 |
| `bifunctional_tof_beats_sabatier_peak_symmetric` | 在对称斜率与公共指前因子 `A` 下，两步峰值为 `A e^{-V/RT}/2`；若极小极大描述符对处的能垒节省 `V - dualMinimum` 超过 `R T log(3/2)`，则其三步 TOF 严格更高。 |

过电位下界是 CHE 路径上的热力学界。两条 TOF 比较定理引入带有正 Arrhenius 指前因子的串联动力学，定量刻画两步与三步循环的转换频率。

### C. 晶格空位与同位素交换（5）

| 声明 | 陈述与假设 |
|---|---|
| `mvk_vacancy_equilibrium_orders` | 对 `k, K, n, p, a > 0`、`m ∈ ℕ`、正自然数 `ν` 以及在 `(p, a)` 处正则的表面因子 `ψ`，空位分数落在 `(0,1)` 内且 `α = 1`；氢和氨级数为 `β = m/2 + (3ν/2)(1-vacancy) + bψ` 与 `γ = -ν(1-vacancy) + gψ`，并满足 `β - m/2 - bψ ∈ (0, 3ν/2)` 及 `γ - gψ ∈ (-ν, 0)`。 |
| `mvk_order_elimination_invariant` | 对任意 `m ∈ ℕ` 与正自然数 `ν`，`β + (3/2) γ = m/2 + bψ + (3/2) gψ`，空位项精确消去。 |
| `mvk_m0_m1_matched_beta_gamma_gap` | `m = 0` 与 `m = 1` 拟合同时匹配速率、氮级数 `α = 1` 与氢级数 `β` 当且仅当 `β - bψ ∈ (1/2, 3ν/2)`。相等氢级数必然导出 `γ₁ - γ₀ = 1/3`，对称误差区间不相交的充要条件为 `δ < 1/6`。 |
| `mvk_m0_shared_kv_identity` | 两条直接补位分支在全部正 `(n, p, a)` 上具有相同 `(α, β, γ)` 当且仅当 `K₁ = K₂`。 |
| `mvk_prereduced_transient_nier_separability` | 两条通道在 `p > 0` 时均有交换；当 `p → 0⁺` 时，`m = 0` 直接裂解通道趋于 `η k₁ n φ₀^ν > 0`，而 `m = 1` 通道趋于 `0`（其中 `φ₀ ∈ (0,1)`、`η ∈ (0,1]`）。交换计数 `nier` 为 `η` 乘以钉扎空位裂解速率，因此该定理刻画固定空位分数下的瞬态交换。 |

指数 `ν` 计数速率中的空位幂次且为正自然数。`ν = 1` 与 `ν = 2` 分别对应单空位与双空位补位，对应级数窗口 `(0, 3/2)`、 `(-1, 0)` 以及 `(0, 3)`、`(-2, 0)`。

### D. 法拉第效率与锂相电位窗口（15）

| 声明 | 陈述与假设 |
|---|---|
| `sei_fe_from_fluxes` | 对 `η ≥ 0`、`e > 0` 与 `c > 0`，产氨通量为正且 `FE = 1 / (1 + η + (hCoeff/(3 nCoeff)) c e)`。位点平衡分母 `1 + KH c e + KN aN` 虽依赖 `c`，但其公共因子在正供给下从比值中消去。 |
| `aqueous_her_suppression_and_sei_threshold` | 零寄生损失且 `ε ∈ (0,1)` 时，高低两个质子活度阈值均为正且锐：`FE < ε` 当且仅当 `c > threshold e ε`，`1 - ε < FE` 当且仅当 `c < threshold e (1-ε)`。 |
| `loss_ratio_and_share_from_fluxes` | 对正 `F, rNH3, rLoss` 且两通量均按 `3F` 折算时，`jLoss/jN = rLoss/rNH3`，且 `jLoss/(jN + jLoss) = lossShare (rLoss/rNH3)`。 |
| `loss_ratio_to_share` | 对 `η > 0`，`lossShare η ∈ (0,1)`、`lossRatio (lossShare η) = η`，且 `1/(1+η) = 1 - lossShare η`。 |
| `loss_share_to_ratio` | 对 `f ∈ (0,1)`，`lossRatio f > 0` 且 `lossShare (lossRatio f) = f`。 |
| `li_sei_parasitic_fe_supremum` | 对 `η > 0` 与 `e > 0`，`1/(1+η)` 是正 `c` 上 FE 的最小上界，在 `c → 0⁺` 时趋近；任意正供给下的 FE 均严格低于该上界，且产氨通量趋于 `0`。 |
| `sei_ceiling_requires_vanishing_flux` | 任意使 FE 趋于 `1/(1+η)` 的正供给序列均必有 `c → 0⁺` 且产氨通量趋于 `0`。 |
| `sei_loss_disjoint_threshold` | `1/(1+η) < 94/100`、`η > 3/47` 与 `lossShare η > 6/100` 两两等价，且闭区间 `[0, 1/(1+η)]` 与 `[94/100, 1]` 不相交当且仅当 `η > 3/47`。 |
| `sei_six_percent_ratio_overlap` | 当 `η = 6/100` 时，`lossShare = 3/53`，最小上界 `50/53` 超过 `94/100`，两闭区间重叠，且存在 `c > 0` 使 `FE ∈ (94/100, 1)`。 |
| `sei_critical_ratio_endpoint` | 当 `η = 3/47` 时，`lossShare = 6/100` 且上确界为 `94/100`。闭上包络 `[0, 94/100]` 与带 `[94/100, 1]` 仅交于单点 `94/100`；任意正供给 FE 严格小于 `94/100`，故 `c > 0` 上的 FE 值域与 `[94/100, 1]` 不相交。 |
| `sei_eight_percent_ratio_disjoint` | 当 `η = 8/100` 时，`lossShare = 2/27 > 6/100`，上确界 `25/27` 低于 `94/100`，闭上包络与 `[94/100, 1]` 严格不相交。 |
| `lih_competing_branch_fe_ceiling` | 令 `vN = 3 F rNH3`、`vLiH = 2 F rLiH` 且 `fraction ∈ (0,1]`，则 LiH 竞争分支的 FE 不超过 `vN/(vN + fraction·vLiH) = 1/(1 + fraction·vLiH/vN) < 1`；非负的 `rH2` 与 `η ≥ 0` 只会进一步压低 FE。 |
| `lih_fe_ceiling_strict_anti` | 若 LiH 对氮的电子通量比关于 `c` 严格递增，则归一化 LiH 分支上界关于 `c` 严格递减。 |
| `underpotential_window_width` | 对合金活度 `a ∈ (0,1)`，Nernst 电位窗口 `equilibrium a - equilibrium 1 = (RT/F) log(1/a)` 严格为正。 |
| `bulk_li0_vs_underpotential_alloy_separability` | 在 `0 < kAlloy`、`0 < aN`、`0 < c`、零初始体相锂库存、`jBulk ≥ 0`、`0 < jBulk + jBulkSide`、`jAlloySide ≥ 0`、全程经 iR 校正的有效电位满足 `effective t ∈ (E(1), E(a))`（`t ∈ [0, duration]`）以及体相前提（`0 < jBulk` 要求正初始库存或某时刻 `effective t ≤ E(1)`）下，体相电流为 `0`、合金电流为正、体相 FE 为 `0`、合金 FE 严格更大。 |

### E. 条件排除、级数分离与同位素不可辨识性（7）

| 声明 | 陈述与假设 |
|---|---|
| `rat_disjoint_witness_sound` | 满足 `hi < yL` 或 `yH < lo` 的有理端点保证对应实闭区间不相交。 |
| `box_cover_contrapositive_falsification_linear` | 给定参数域的有限盒覆盖、每盒上的有理模型包络以及加性分离 `H + δ < yL` 或 `yH < L - δ`，对域中任意点及任意满足 `abs e ≤ δ` 的加性误差 `e` 均排除观测区间。 |
| `box_cover_contrapositive_falsification_log` | 乘性误差版本的排除定理：有理数 `fLo, fHi` 包络 `exp(±δ)`、每盒下界 `L` 为正且满足乘性分离时，对任意满足 `abs e ≤ δ` 的乘性因子 `exp(e)` 均排除观测区间。 |
| `robust_low_pressure_order_separation_bound` | 当 `0 < x ≤ t < 1/2`、`a ∈ [0,A]`、`b ∈ [0,B]`、`z ∈ (0,1)`、`c, d ≥ 0` 且 `1 - 2t - B t (1-t) > 0` 时，`orderGapBound t A B > 0`，氢辅助级数不低于该界，纯解离级数为负，两者之差严格大于该界。 |
| `uniform_low_pressure_gap_iff` | 对 `0 < t < 1/2`、`A ≥ 0`、`B ≥ 0`，该区域上氢辅助级数与纯解离级数存在一致正间隙当且仅当 `1 - 2t - B t (1-t) > 0`。 |
| `harmonic_ratio_realization` | 对 `0 < H < D`、`T > 0` 与任意 `κ > 0`，单保留简谐模态可精确实现零点能因子 `κ`：`κ > 1` 对应软化产物模态且 KIE `> 1`，`κ < 1` 对应硬化模态且 KIE `< 1`。基态速率比精确等于 `κ`，定温完整简谐商保留各不等式方向。 |
| `single_point_inverse_kie_unidentifiable_zpe` | 在单一正进料点 `(n,p)` 上，任意目标速率 `r₀ > 0` 与逆 H/D 比 `ρ ∈ (0,1)` 均可被同一 `CleavageFit` 的纯解离通道与氢辅助通道同时精确实现（`H/D = r_H/r_D = ρ`），同位素位移分别作用于 `K_H`（`K_H/K_D > 1`）与 `k_a`（`k_a/k_aD = ρ`）。 |

## 形式化固定的假设

- **内点 Fowler–Guggenheim 分支。** 记录字段 `interaction : -4 < a` 作为显式假设保证 `logActivity a` 在每一内点覆盖度处导数严格为正，`frumkin_strict_slope_and_log_deriv` 据此得到处处正斜率。临界值 `a = -4` 仅出现在单调性条款 `a ≥ -4` 中，此时函数仍严格递增但在半覆盖度处切线水平。对任意相互作用参数，每一正分压处均存在内点平衡。`frumkin_coverage_cap_iff` 通过记录字段读取该界。
- **Temkin 平均是连续的。** 非均相速率是对连续非负位点权重 `A(s)` 与连续正亲和常数 `K(s)` 的积分。权重可在子区间上为零，只要求至少在一位点为正。本套件未覆盖离散位点集合、有限位点分布或位点阻断模型。
- **CHE 每步单电子转移。** `singleBarrier` 为两条仿射描述符能量的较大值，`limitingPotential` 为其相反数；电位以伏特计，按每个限速步转移一个电子解释。本模块不向二者添加额外动力学内容，过电位下界是该热力学路径上的界。
- **TOF 串联动力学。** `singleTOF` 是两不可逆步的 Mars–van Krevelen 串联速率，带有正的常数 Arrhenius 指前因子；`dualTOF` 为三步总等待时间的倒数。指前因子不含覆盖度或电位依赖。
- **空位占比与补位级数。** 空位分数为 `coverage K (√p³ / a)`，即 `K √p³ / a` 对应的 Langmuir 占据率。`√p ^ m` 中的指数 `m` 为自然数，空位幂次 `ν` 为正自然数，从而同时涵盖 `m = 0`、`m = 1` 与 `ν ≥ 1`。表面因子 `ψ` 为正且在工作点处具有两项偏导。本模型中氮级数精确满足 `α = 1`。
- **固定 Butler–Volmer 因子。** 质子活度 `c` 变化时，正向 Butler–Volmer 因子与吸附常数保持固定。位点平衡分母 `1 + KH c e + KN aN` 仍通过氢项依赖 `c`，该公共因子在正供给下同时出现在两个通量中并在 `seiFE` 中消去，这是上确界与阈值定理成立的原因。每次氮周转生成两分子氨（每分子 NH₃ 计 3 电子、每分子 H₂ 计 2 电子）。寄生损失电流与氮电流成正比，`lossShare` 仅针对这两股电流定义，析氢电流作为分母独立项出现。
- **FE 上界是最小上确界。** `1/(1+η)` 仅在 `c → 0⁺` 时趋近，同时产氨通量趋于零；任何正供给下的 FE 均严格低于该上界，且 `sei_ceiling_requires_vanishing_flux` 证明任何趋近该上界的序列必然丧失全部通量。没有任何定理宣称该上界可在正通量处达到。
- **固定有理端点。** `6/100`、`3/47`、`8/100` 与带边 `94/100` 是在本套件中一次性固定的有理常数。相应定理定位闭上包络 `[0, 1/(1+η)]` 与 `[94/100, 1]` 的交点关系：在 `η = 3/47` 处两闭区间仅交于单点 `94/100`，而正 `c` 上的 FE 值域严格低于 `94/100` 并因此与该带不相交。这些数字并非对任何数据集的拟合。
- **LiH 化学计量。** 每分子 LiH 计 2 电子，每分子氨计 3 电子。`fraction ∈ (0,1]` 为计入氮分支损失的不可逆 LiH 电流比例。`lihFE` 将析氢电流与氮比例损失保留为分母独立项，故上界公式不含二者。
- **预存锂库存与合金动力学。** 合金分支在 `E(a)` 以下具有六电子 Butler–Volmer 因子与正速率常数 `kAlloy`。分离定理将全部前提显式写入签名：初始库存为零、`jBulk ≥ 0`、`jBulk + jBulkSide > 0`；体相前提 `hrequires` 要求正体相电流必须有正初始库存或某时刻有效电位不高于 `E(1)`；电位历史 `hhistory` 将全程经 iR 校正的有效电位置于 `(E(1), E(a))` 内；参数 `kAlloy`、`aN`、`c` 为正，合金副电流非负且有限。热力学窗口宽度与 `kAlloy` 无关。
- **盒覆盖作为外部前提。** 在证伪核中，有限盒覆盖、每盒有理包络与分离不等式均作为输入前提；Lean 证明由此推导出排除结论，但不构造覆盖，也不在内核中验证外部包络、区间算术证书或实验测量。有理见证引理仅负责端点推理。
- **单保留简谐模态。** 同位素定理在每个方向使用单个保留简谐模态及其零点能因子 `zpeKIE` 与基态速率 `groundRate`，属于关于拟合存在性的陈述：单工作点无法分离两条通道的同位素位移，而力常数可实现两种方向。定理不对特定催化剂或实测同位素效应作断言。

## 验证

本套件使用 Lean 4.36.0 编译。在仓库根目录运行以下命令块，其中 `F` 指向同样以 Lean 4.36.0 预构建的同版本 FormalChem 检出目录。循环按依赖顺序将七个模块编译到前置入 `LEAN_PATH` 的临时目录中，并在退出时清理。

```bash
set -euo pipefail

: "${F:?set F to a prebuilt FormalChem checkout built with Lean 4.36.0}"
test -d "$F/.lake/build/lib/lean"
lean --version | grep -F 'version 4.36.0' > /dev/null

P=Papers/NH3SynthesisMechanisms
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
mkdir -p "$tmp/$P"
export LEAN_PATH="$tmp:$F/.lake/build/lib/lean$(printf ':%s' "$F"/.lake/packages/*/.lake/build/lib/lean)"

for m in Common FrumkinTemkin VolcanoDecoupling MvKDegeneracy ElectroLiSEI FalsificationKernel Statement; do
  lean -DautoImplicit=false -DrelaxedAutoImplicit=false -o "$tmp/$P/$m.olean" "$P/$m.lean"
done
```

## 未形式化

- 与实测速率、特定催化剂能量学或反应器性能的任何定量对比；本套件不建模也不复现具体实验结果。
- 标度斜率与截距 `a₁, a₂, b₁, b₂, γ, δ₀, δ₁` 的电子结构起源及其背后的第一性原理能量或标度关系。
- 覆盖度依赖的溶剂化、双电层与界面电场修正。
- Temkin 位点的离散化、超出连续位点权重的表面非均相性，以及超出平均场 Fowler–Guggenheim 形式的侧向相互作用。
- 多模态或非谐零点能、量子隧穿以及完整 Bigeleisen–Mayer 配分函数；同位素定理仅覆盖单保留简谐模态。
- SEI 生长动力学、随时间演化的锂库存与离子输运；效率陈述是在固定质子活度下的代数结果。
- 证伪核所用盒覆盖与有理包络的显式构造、数值检查或区间算术认证。
- 反应器级质量与能量衡算、$\mathrm{N_2/H_2/NH_3}$ 混合气的气相热力学，以及传热与传质过程。
