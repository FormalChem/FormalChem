# 合成氨深度理论

> 中文译本，对应英文 [`Papers/NH3SynthesisDeepTheory/README.md`](README.md)，以英文版为准。
> 同步标记：与英文页同提交维护。

面向固氮酶电子计量、动态界面与非 CHE 能垒、次表面交换、位点系综表观能垒、多模态同位素效应以及带可认证排除的有理区间核的标准模型套件。

**来源。** 本套件扩展自 `Papers/NH3SynthesisMechanisms`。四个物理模块（`NitrogenaseFeMoCo`、`DynamicInterfaceAndNonCHE`、`SubsurfaceAndDynamicEnsemble` 与 `MultiModeKIE`）在其文档注释的 `## ModelAssumptions` 节中逐一声明模型假设。`Common.lean` 与 `CertifiedIntervalKernel.lean` 不包含化学模型，因此无该节。每一条定理均严格从这些模型假设及其签名中的显式前提推导得证。共享定义位于 `Papers/NH3SynthesisDeepTheory/Common.lean`。公开定理陈述汇总于 `Papers/NH3SynthesisDeepTheory/Statement.lean`，共 36 条，每条均以同名方式显式转发其所属模块的定理。本套件中没有任何定理引用实测数据。

**目录条目。** `M4-A7` —— `proved`、`standard_only`、36 条定理。

## 共享定义

`Common.lean` 固定了区间核使用的核心对象。

- `RatInterval` 是有理数对 `lo hi : ℚ`，附带有效条件 `valid : lo ≤ hi`。`InInterval I x` 表示 `(I.lo : ℝ) ≤ x ∧ x ≤ (I.hi : ℝ)`。
- `RatBox n` 定义为 `Fin n → RatInterval`，`InBox B x` 表示在每一坐标轴 `i` 上均有 `InInterval (B i) (x i)`。
- `dyadicScale k = 2 ^ k`（在 `ℚ` 中），由 `dyadicScale_pos` 保证严格为正，用作指数包络中自变量二进缩放的除数。
- `crossLT` 与 `ratLT` 通过正分母整数交叉乘法比较有理数。`crossLT_sound` 与 `ratLT_iff`（`ratLT a b = true ↔ a < b`）将它们连接到 `ℝ` 与 `ℚ` 上的序关系。
- `CertTree n k` 是二叉树。叶节点 `leaf` 携带 `Fin k` 中的可观测量索引与一个有理区间；分裂节点 `split` 携带 `Fin n` 中的坐标轴、有理切点以及左右子树。
- `CertTree.Valid check` 从根盒出发对树递归定义。叶节点有效当且仅当 `check B j I` 成立；分裂节点有效当且仅当切点落在父盒对应坐标轴的区间内 `(B i).lo ≤ c ≤ (B i).hi`，且左右子树分别在 `CertTree.lower B i c` 与 `CertTree.upper B i c` 上有效。子盒完全由根盒与切点决定，因此证书树不可能遗漏任何坐标轴片段。

`DynamicInterfaceAndNonCHE.lean` 复用了 `Papers/NH3SynthesisMechanisms/VolcanoDecoupling.lean` 中的 `singleBarrier`、`volcanoMinimum` 与 `single_site_volcano_ceiling`，以及 `Chemlib.Foundations.Stoichiometry` 中的 `ElementBalanced`。

## 模块布局

| 文件 | 作用 |
|---|---|
| `Common.lean` | `RatInterval`、`InInterval`、`RatBox`、`InBox`、二进缩放、有理比较、`CertTree` 与 `CertTree.Valid` |
| `NitrogenaseFeMoCo.lean` | Lowe–Thorneley 电子计量、ATP 下限、还原消除热力学、H₂ 抑制、D₂ 到 HD 计量平衡、ATP 做功窗口 |
| `DynamicInterfaceAndNonCHE.lean` | 抛物线 SEI 供给、有限锂库存、Stark 与 pH 位移火山图极小值、有界电场优化、氢化物–亚胺–氨基平衡、化学链窗口、碱金属功函数能垒 |
| `SubsurfaceAndDynamicEnsemble.lean` | 次表面稳态、同位素瞬态、固定权重及逆温度依赖权重的有限位点系综表观能垒 |
| `MultiModeKIE.lean` | 多模态零点能乘积分解、单温不可辨识性、Wigner 比值及其曲率、双温与三温陈述 |
| `CertifiedIntervalKernel.lean` | 区间算术可靠性、带二进缩放的 `exp` 有理 Taylor 包络、一维与二维 Krawczyk 压缩、树覆盖与联合多可观测量排除 |
| `Statement.lean` | 公开定理陈述，每条结果对应一个入口，均以同名显式转发模块定理 |

公开定理位于命名空间 `Papers.NH3SynthesisDeepTheory`。模块内部定理再深一层命名空间，例如 `Papers.NH3SynthesisDeepTheory.NitrogenaseFeMoCo`。`Common.lean` 中的定义（包括 `dyadicScale`）直接位于 `Papers.NH3SynthesisDeepTheory`。`RatInterval` 运算（`add`、`sub`、`mul`、`inv`、`pow`、`taylor`）位于子命名空间 `Papers.NH3SynthesisDeepTheory.RatInterval`；`CertTree.Valid`、`CertTree.lower` 与 `CertTree.upper` 位于 `Papers.NH3SynthesisDeepTheory.CertTree`。区间核定理以及 `expandedBand`、`separated`、`leafExcludes`、`Vec2`、`box2` 与 `rhoD` 位于 `Papers.NH3SynthesisDeepTheory.CertifiedIntervalKernel`。

## 定理映射

每一行对应 `Statement.lean` 中的一条定理，按该文件顺序排列。公开声明按名称调用对应模块定理、复述完整签名并保持相同短名。第三列陈述该定理依赖的模型假设；签名中显式出现的前提列于第二列。

### A. 固氮酶电子平衡与 H₂ 消除（6）

| 声明 | 陈述与假设 | 模型假设 |
|---|---|---|
| `lt_mandatory_eight_electron_stoichiometry` | 对 `f ≥ 0`，`ltElectrons f = 8 + 2f` 且 `bioFE f = 6/(8 + 2f)`；同时 `bioFE f ≤ 3/4`，`bioFE` 在 `[0, ∞)` 上严格递减，且 `bioFE f = 3/4` 当且仅当 `f = 0`。 | 固定 1 分子 N₂ 生成 2 分子 NH₃（每分子 3 电子），伴随 1 分子强制 H₂（2 电子）与额外 `f` 当量 H₂；`f` 为非负实数。 |
| `lt_atp_coupling_floor` | 对 `nATP ≥ 2`、`f ≥ 0` 与 `extra ≥ 0`，总消耗 `nATP (8 + 2f) + extra` 不少于 `16`，等号成立当且仅当 `nATP = 2`、`f = 0` 且 `extra = 0`。 | 偶联消耗按每个转移电子计，额外 ATP 消耗按每分子 N₂ 计。 |
| `re_oa_thermodynamic_rescue` | 对任意 `ΔGre, ΔGbind`，`ΔGre + ΔGbind ≤ 0` 当且仅当 `ΔGre ≤ -ΔGbind`。若 `ΔGbind > 0` 且 `ΔGre ≤ -ΔGbind`，则 `-ΔGbind < 0` 且净自由能非正。 | 净自由能为 H₂ 还原消除与 N₂ 结合自由能之和；还原消除的逆过程为 H₂ 或 D₂ 氧化加成。 |
| `re_oa_h2_inhibition_monotone` | 对 `pN₂, kf, kr, kcat > 0`，每一 `pH₂ > 0` 处 `n2Occupancy` 均落在 `(0,1)` 内；`turnover` 在 `(0, ∞)` 上严格递减且在 `pH₂ → ∞` 时趋于 `0`。 | 固定氮压与速率常数下的预平衡占据率 `kf pN₂ / (kf pN₂ + kr pH₂)`，下游周转率为 `kcat` 乘以该占据率。 |
| `re_oa_d2_hd_stoichiometry_bound` | 给定 `re = 2 rD₂ + rOther`、`re = rHD + rOther`、`re > 0` 与 `rOther ≥ 0`：有 `rHD = 2 rD₂`、`rHD / re ≤ 1`，且 `rHD / re = 1` 当且仅当 `rOther = 0`。 | 质子溶液中的 `D₂ + 2H⁺ + 2e⁻ → 2HD`。两条电子通量平衡（分别按 D₂ 消耗与质子并入 HD 计数）作为假设输入；`rOther` 汇总其余电子去向。 |
| `atp_conformational_ratchet_window` | 对 `W > 0`、`W ≤ 2 \|ΔGATP\|`、`F > 0` 与 `ΔGbare > 0`：有 `0 < W/F ≤ 2 \|ΔGATP\| / F`，且 `ΔGbare - W < 0` 当且仅当 `0 < ΔGbare ∧ ΔGbare < W`。 | 每电子可用功 `W` 以两倍 `\|ΔGATP\|` 为上界作为假设；电位移动为 `W/F`。 |

### B. 动态界面、非 CHE 能垒与化学链（8）

| 声明 | 陈述与假设 | 模型假设 |
|---|---|---|
| `dynamic_sei_parabolic_flux_and_fe` | 对 `L₀, D, κ, c₀, α, A > 0`、`η ≥ 0` 与 `Kₕ, Kₙ ≥ 0`：`protonSupply` 在 `[0, ∞)` 上严格递减；沿该供给的 `instantaneousFE` 严格递增且对每一 `t ≥ 0` 严格低于 `1/(1 + η)`；`ammoniaCurrent` 严格递减。 | 厚度 `L(t) = √(L₀² + 2Dt)`、供给 `c(t) = c₀ / (1 + κ L(t))`、`FE(c) = 1/(1 + η + α c)`、产氨电流 `A c / (1 + Kₕ c + Kₙ)`。吸附参数固定且不含额外 LiH 分支。 |
| `finite_li_inventory_cumulative_fe_bound` | 对 `η ≥ 0`、`h ∈ [0,1)`、`0 < (1+η) QN`、`(1+η) QN ≤ Qtot` 与 `Qrec ≤ (1-h) QN`：有 `Qrec/Qtot ≤ (1-h)/(1+η)`，且 `h > 0` 时严格低于 `1/(1+η)`。 | 积分电量关系。`h ∈ [0, 1)` 是积分氮电量 `QN` 中未回收份额的下界（`h ≤ 1 - Qrec / QN`，由 `Qrec ≤ (1 - h) * QN` 编码），而不必等于实际的精确未回收份额；经 `Li₃N` 水解并被回收的氨计入 `Qrec`，不计为损失。 |
| `non_che_stark_ph_weighted_shift` | 对 `a₁, a₂ > 0`，`P.minimum E ΔpH` 是 `P.barrier E ΔpH` 在全部实描述符上的最小值，且等于 `P.minimum 0 0 - μeff E - αeff E²/2 + ceff ΔpH`，其中每一有效系数为 `(a₂ · first + a₁ · second)/(a₁ + a₂)`。 | 两条斜率为 `a₁` 与 `-a₂` 的仿射能垒与无约束实描述符；每一截距在统一单位下平移 `-μE - αE²/2 + cΔpH`。 |
| `non_che_overpotential_common_mode_invariance` | 对 `a₁, a₂ > 0`，对一切 `E, ΔpH` 有 `P.floor U₀ eq E ΔpH = P.floor U₀ eq 0 0` 当且仅当 `μeff = μeq`、`αeff = αeq` 且 `ceff = ceq`。若两步响应均与平衡响应相同（`P.first = eq` 且 `P.second = eq`），则该不变性成立。 | 过电位下界为平衡电位 `U₀ + μeq E + αeq E²/2 - ceq ΔpH` 与平移后火山图极小值之和。 |
| `non_che_bounded_field_breakthrough_iff` | 对 `a₁, a₂ > 0` 与 `M > 0`，在 `ΔpH = 0`、`D = [-M, M]` 上令 `μ = μeff - μeq`、`α = αeff - αeq`：`f E - f 0 = -μE - αE²/2`。当 `α = 0` 时，存在严格降低当且仅当 `μ ≠ 0`，最大降幅为 `\|μ\| M`。当 `α < 0` 时，`f` 在 `D` 上严格凸，唯一极小值点为 `max(-M, min(M, μ/\|α\|))`，存在严格降低当且仅当 `μ ≠ 0`。当 `α > 0` 时，`f` 在 `D` 上严格凹，存在端点 `b ∈ {-M, M}` 使 `f` 达最小且 `f b < f 0`、`f 0 - f b = \|μ\| M + α M²/2`。在所有情形下，存在严格降低当且仅当 `μ ≠ 0 ∨ 0 < α`。 | 固定 pH 偏移为零，电场窗口为有限闭区间 `[-M, M]`，下界为上一行给出的二次函数。在 `α > 0` 情形下定理给出端点极小值点的存在性而不指定哪一端点。 |
| `hydride_imide_amide_stoichiometric_closure` | 每一阶段向量均守恒 Li、N 与 H。满足 `nitridation + imideHydrogenation = net`，且 `1·nitridation + 2·amideFormation + 2·amideHydrogenation = net`，其中 `net` 为 `N₂ + 3H₂ → 2NH₃`。 | 仅含整数原子计量。氮化：`4LiH + N₂ → 2Li₂NH + H₂`；亚胺加氢：`2Li₂NH + 4H₂ → 4LiH + 2NH₃`；氨基生成：`Li₂NH + H₂ → LiH + LiNH₂`；氨基加氢：`LiNH₂ + H₂ → LiH + NH₃`。 |
| `chemical_looping_decoupling_window` | 对任意 `ΔG₁, ΔG₂ : ℝ → ℝ → ℝ`，`max (ΔG₁ T₁ P₁) (ΔG₂ T₂ P₂) < 0` 当且仅当两者均为负。 | 对分别在 `(T₁, P₁)` 与 `(T₂, P₂)` 处求值的两个任意阶段自由能函数给出的逻辑等价（`max_lt_iff`）。此处不对两阶段之间的循环功或热力学耦合建模，也不将两阶段自由能之和与单一条件下的总反应自由能关联。 |
| `alkali_promoter_work_function_barrier_shift` | 对 `Φ, k, γ > 0`，`workFunctionShift Φ k` 在 `[0,1]` 上严格递增且严格凹，二阶导数为 `-2kΦ/(1 + kθ)³ < 0`；`promotedBarrier E₀ γ Φ k` 在 `[0,1]` 上严格递减，下界为 `E₀ - γΦ/(1 + k)`，等号成立当且仅当 `θ = 1`。 | 功函数位移为 `Φ θ / (1 + kθ)`（带正的退极化参数 `k`），能垒为 `E₀ - γ · shift`。 |

### C. 次表面交换与动态系综（6）

| 声明 | 陈述与假设 | 模型假设 |
|---|---|---|
| `subsurface_steady_state_equilibrium_ratio` | 对 `kIn, kOut > 0` 与 `θs, θb ∈ (0,1)`，`kIn θs (1-θb) = kOut θb (1-θs)` 当且仅当 `θb/(1-θb) = (kIn/kOut) · θs/(1-θs)`。 | 表面与次表面互迁通量均需目标层存在空位；稳态指内点覆盖度下两层间净通量为零。 |
| `subsurface_steady_state_scale_invariance` | 对 `s > 0`，`steadyStates (s kIn) (s kOut) = steadyStates kIn kOut`。对任意分支集合与任意可观测量 `obs`，`branch ∩ steadyStates` 在 `obs` 下的像不受共同缩放影响。 | 稳态集合直接为 `ℝ × ℝ` 上的通量方程解集，不预设覆盖度约束或分支唯一性。 |
| `subsurface_transient_initial_slope_and_dilution` | 对 `Cs, r, J > 0`，`surfaceLabel Cs r J` 与 `baselineLabel Cs r` 在 `0` 处的导数均为 `r/Cs`；对一切 `t > 0` 有 `surfaceLabel < baselineLabel`；当 `t → ∞` 时 `surfaceLabel` 趋于 `r/(r+J) < 1`。 | 次表面储库保持未标记。两条曲线直接以解析闭式 `r/(r+J) · (1 - e^{-(r+J)t/Cs})` 与 `1 - e^{-rt/Cs}` 给出，本定理不从微分方程推导它们。 |
| `dynamic_ensemble_apparent_ea_mean` | 对有限非空指标集 `I`、满足 `w i > 0` 的权重与任意实数 `β`：`ensembleRate I w E β > 0`，位点概率之和为 `1`，且 `apparentEa (ensembleRate I w E) β = meanBarrier I w E β`（按位点概率加权的 `E i` 均值）。 | 有限系综速率 `Σ w i · exp(-β E i)`，权重与 `β` 无关，能垒为固定实数；`apparentEa R β` 定义为 `-d/dβ log R`。 |
| `dynamic_ensemble_non_arrhenius_convexity` | 在相同假设下：`d/dβ apparentEa = -Var_p(E) ≤ 0` 且 `(log R)'' = Var_p(E) ≥ 0`，两项严格不等号成立当且仅当存在 `i, j ∈ I` 使 `E i ≠ E j`。`log R` 在 `ℝ` 上为凸函数，且严格凸当且仅当存在两个不同能垒。对任意 `c > 0`，`T ↦ apparentEa R (c/T)` 在 `(0, ∞)` 上严格递增当且仅当存在两个不同能垒。 | 与上条相同的固定正权重有限系综。`Var_p` 为 `β` 处位点概率分布下 `E i` 的方差。 |
| `dynamic_ensemble_temp_dependent_weight_shift` | 对有限非空 `I`，若在 `β` 处 `w i β > 0` 且 `w i` 可微，则 `variableRate I w E β > 0` 且 `apparentEa (variableRate I w E) β = Σ pᵢ Eᵢ - Σ pᵢ · w'ᵢ(β)/wᵢ(β)`，其中 `pᵢ` 为权重 `wᵢ(β)` 对应的位点概率。 | 权重为任意关于 `β` 的函数，仅在观测点要求正性与可微性，不预设位点密度随温度变化的具体物理模型。 |

### D. 多模态同位素效应（6）

| 声明 | 陈述与假设 | 模型假设 |
|---|---|---|
| `multimode_zpe_product_factorization` | 对任意 `M`、`ΔE : Fin M → ℝ` 与 `β`，`∏ exp(β ΔEᵢ) = exp(β Σ ΔEᵢ)`；当 `M = 1` 时乘积退化为单因子 `exp(β ΔEᵢ)`。 | 独立简谐模态及其带符号的零点能差 `ΔEᵢ`。 |
| `multimode_single_temp_unidentifiable` | 对任意旁观模态 `ΔE` 与总非谐位移 `anh`，在 `Qt, β₀, p, K, r₀ > 0` 与 `ρ ∈ (0,1)` 下，存在保留模态位移 `δeq, δts` 与速率尺度 `kd, ka`，使纯解离与氢辅助两条通道同时达到氢速率 `r₀` 与 H/D 比值 `ρ`。在纯解离通道中满足 `KH/KD = R δeq`，且当 `1 ≤ Qt` 时有 `KD < KH`；在辅助通道中满足 `kaH/ka = ρ`。 | 单一温度与单一分压。纯解离通道（双空位）移动互为倒数的 H/D 吸附负载；辅助通道保持 `K` 不变并移动过渡态系数；固定隧穿比 `Qt` 乘在两条通道的 H 速率上。每条构造拟合一个带符号保留模态与一个正尺度。 |
| `wigner_tunneling_strict_gt_one_and_limit` | 对 `0 < cD < cH`，对一切 `β > 0` 有 `wigner cH cD β > 1`，且当 `β → 0⁺` 时 `wigner cH cD` 趋于 `1`。 | `wigner cH cD β = (1 + cH β²)/(1 + cD β²)`。 |
| `wigner_log_second_deriv_exact_and_domain` | 对 `0 < cD < cH` 与任意 `β`，`(ln wigner)''(β) = 2(cH - cD) · wignerMargin / ((1 + cH β²)² (1 + cD β²)²)`，其中 `wignerMargin = 1 - (cH + cD) β² - 3 cH cD β⁴`。二阶导数为正当且仅当 `wignerMargin > 0`；条件 `cH β² < 1/3` 是正曲率的充分条件。 | 同一 Wigner 比值。精确曲率判据为 `wignerMargin`；`1/3` 界仅为充分条件，并非等价条件。 |
| `two_temperature_kie_linear_inversion` | 对 `β₁ ≠ β₂` 与任意 `y₁, y₂`，斜率 `ΔE = (y₂ - y₁)/(β₂ - β₁)` 与截距 `logA = y₁ - ΔE β₁` 精确拟合 `semiLogKIE` 的两点观测，且任何同时拟合两点的 `(a, e)` 必等于 `(logA, ΔE)`。 | 半经典线性关系 `ln KIE = logA + ΔE β`，截距与能差不依赖温度，不含隧穿项。 |
| `three_temperature_wigner_secant_separation` | 对 `0 < cD < cH`、`0 < wignerMargin cH cD βmax` 与 `0 < β₁ < β₂ < β₃ ≤ βmax`，`semiLogKIE + logWigner` 的相邻割线斜率满足 `slope(β₁,β₂) < slope(β₂,β₃)`，而纯 `semiLogKIE` 的相邻割线斜率严格相等。 | 半经典直线叠加 Wigner 对数比值。右端点 `βmax` 处的正裕度保证 `logWigner` 在 `[0, βmax]` 上严格凸。 |

### E. 可认证区间核（10）

| 声明 | 陈述与假设 | 模型假设 |
|---|---|---|
| `ratInterval_add_sound` | `InInterval A x` 与 `InInterval B y` 推出 `InInterval (A.add B) (x + y)`。 | 有理端点，端点精确相加。 |
| `ratInterval_sub_sound` | `InInterval A x` 与 `InInterval B y` 推出 `InInterval (A.sub B) (x - y)`。 | 端点为 `A.lo - B.hi` 与 `A.hi - B.lo`。 |
| `ratInterval_mul_sound` | `InInterval A x` 与 `InInterval B y` 推出 `InInterval (A.mul B) (x * y)`。 | 包络取四个端点乘积的最小值与最大值。 |
| `ratInterval_inv_sound` | 在 `0 < A.lo ∨ A.hi < 0` 与 `InInterval A x` 下，有 `InInterval (A.inv h) x⁻¹`。 | 假设 `h` 排除零点。 |
| `ratInterval_pow_sound` | 对任意 `n : ℕ`，`InInterval A x` 推出 `InInterval (A.pow n) (x ^ n)`。 | 偶数次幂（含 `n = 0`）按区间到零点的距离给出下端；奇数次幂利用单调性直接取端点幂。 |
| `rat_exp_taylor_enclosure_sound` | 对 `x : ℚ`、`N, k : ℕ`，在 `0 < N` 且 `\|x / 2^k\| ≤ 1` 时，`InInterval ((RatInterval.taylor (x / dyadicScale k) N).pow (2 ^ k)) (Real.exp x)`。 | `taylor z N` 的端点由 Mathlib `Real.exp_bound` 给出，为 `Σ_{m<N} z^m/m! ± \|z\|^N (N+1)/(N! N)`；自变量缩减利用 `exp x = (exp (x/2^k))^(2^k)`。 |
| `krawczyk_1d_root_exists_unique` | 对 `a < b`、`Y ≠ 0`、`q < 1`（`q : ℝ≥0`），若 `f` 在 `[a,b]` 每点具有区间内导数 `f'`，映射 `x ↦ x - Y f x` 将 `[a,b]` 映入自身，且在 `[a,b]` 上 `\|1 - Y f' x\| ≤ q`，则 `f` 在 `[a,b]` 内存在唯一零点。 | 自映射与导数界前提由调用方提供。 |
| `krawczyk_2d_normalized_contraction_sound` | 对 `Vec2 = Fin 2 → ℝ`、`D i > 0`、单射 `Y`、`q < 1`，若在 `box2 m D` 上处处 `HasFDerivAt f (J x) x`，步长 `x - Y (f x)` 将 `box2 m D` 映入自身，且每点满足 `rhoD (id - Y ∘ J x) D ≤ q`，则 `f` 在 `box2 m D` 内存在唯一零点。 | `box2 m D = {x \| ∀ i, \|x i - m i\| ≤ D i}` 为物理盒。`rhoD M D` 为物理导数矩阵两条加权行和 `rowBound M D i = Σ_j \|M i j\| D j / D i` 的较大值。证明在内部经 `diag D` 共轭到单位无穷范数盒并调用压缩不动点定理。 |
| `certTree_binary_split_cover_sound` | 对 `tree.Valid check B` 与叶节点蕴涵 `check b j I → ∀ x, InBox b x → excluded x`，`InBox B` 中的每一 `x` 均满足 `excluded x`。 | 覆盖性通过对树结构归纳得证：分裂盒中的任一点必落入下子盒或上子盒。树、`check` 与叶蕴涵均为前提。 |
| `joint_multi_observable_certTree_falsification` | 对在 `B` 上关于 `leafExcludes model bands` 有效的树（其中 `bands j = expandedBand (obs j) (δ j)`、有理 `δ j ≥ 0`），不存在 `x ∈ InBox B` 使对所有 `j` 均有 `model x j ∈ bands j`。 | 每个叶节点提供一个可观测量索引 `j`、包络该叶盒上所有 `model x j` 的区间 `I`，以及可判定的有理分离条件 `separated I (bands j) = true`。各叶盒上的模型包络为定理前提。 |

## 形式化固定的假设

- **D₂ 到 HD 平衡。** `re_oa_d2_hd_stoichiometry_bound` 将两条电子通量平衡 `re = 2 rD₂ + rOther` 与 `re = rHD + rOther` 作为显式假设；恒等式 `rHD = 2 rD₂` 由消去法直接得出，定理本身不从微观机理推导这两条平衡。`rOther` 为自由非负通量，因此界 `rHD / re ≤ 1` 及其等号情形仅刻画除其他汇项外无额外降低 HD 份额的通道。
- **有界电场最优值。** 电场窗口为自由参数 `M > 0` 对应的闭区间 `[-M, M]`，且 pH 偏移固定为零。净极化率 `α = αeff - αeq` 的符号决定分支：当 `α < 0` 时极小值点为裁剪到窗口内的无约束顶点；当 `α > 0` 时下界函数严格凹，窗口内最小值必在端点取得，故总存在严格降低。定理不固定 `M` 的具体数值，也不断言实际界面能够承受电场 `M`。
- **次表面瞬态。** 未标记次表面储库对应的表面标记分数曲线以闭式解析函数直接给出。定理证明初始斜率相等、任意正时刻严格稀释以及极限 `r/(r+J) < 1`，但不从速率微分方程推导这两条曲线。
- **有限系综。** 指标集有限非空、权重严格为正、`β` 为 `exp(-β E)` 中的自由实变量。表观能垒定义为总速率对数的负 `β`-导数。固定权重给出均值能垒与方差恒等式；依赖 `β` 的权重引入权重对数导数修正项。修正定理仅在观测点要求正性与可微性，不对位点权重如何随温度演化建模。
- **Wigner 比值。** `wigner cH cD β = (1 + cH β²)/(1 + cD β²)`（`0 < cD < cH`）。曲率恒等式对全部实数 `β` 精确成立；正曲率等价于 `wignerMargin > 0`，而不等式 `cH β² < 1/3` 仅为充分条件。割线斜率分离定理在温度三元组的右端点 `βmax` 处要求正裕度。
- **单温不可辨识性。** 该陈述是存在性定理：在单一温度、单一压力与给定旁观模态下，可在两条通道中分别选取一个保留模态与一个速率尺度，精确复现任意目标速率 `r₀` 与逆同位素比 `ρ ∈ (0,1)`。定理不断言某一真实催化剂遵循哪条通道。
- **氢化物、亚胺与氨基平衡。** 闭合性指整数原子守恒及两组阶段反应向量之和；化学链窗口定理是将 `max_lt_iff` 应用于各阶段自由能。两者均不附加额外热力学或动力学内容。
- **有理 Taylor 包络与二进深度。** `rat_exp_taylor_enclosure_sound` 对一切深度 `k : ℕ`（含 `k = 0`）均成立，只要缩减后自变量满足 `|x / 2^k| ≤ 1` 且阶数 `N` 为正。该缩减界是唯一限制，包络为 `exp(x / 2^k)` 的 Taylor 区间的 `2^k` 次区间幂。
- **物理二维盒。** 在 `krawczyk_2d_normalized_contraction_sound` 中，盒 `box2 m D`、导数 `J`、自映射与加权行和界 `rhoD ≤ q` 全部在物理盒上陈述。证明在内部变换到单位无穷范数球内的归一化坐标 `u = D⁻¹ (x - m)`，调用方无需提供归一化量，零点的存在唯一性直接由上述假设得出。
- **证书前提与已证覆盖。** 本套件证明有效的二分分裂树覆盖其根盒，且有效叶数据排除该盒内的每一个点。树结构、逐叶包络 `∀ x ∈ b, model x j ∈ I`、观测区间与 Krawczyk 前提均为输入前提；Lean 既不构造树与包络，也不将 `model` 实例化为具体合成氨速率方程。有理比较 `separated` 是可判定的；具体证书须另行释放这些前提。

## 验证

本套件通过仓库的 `lake` 工程在 Lean 4.36.0 下编译。从仓库根目录运行以下命令块。最后一条命令逐一校验从 `Statement.lean` 提取的全部 36 个名称：确认其均为 `Papers.NH3SynthesisDeepTheory.Statement` 中定义的定理，且公理依赖仅限于 `propext`、`Classical.choice` 与 `Quot.sound`，不含 `sorryAx`、`Lean.ofReduceBool` 或 `Lean.trustCompiler`。

```bash
set -euo pipefail

lake build Papers.NH3SynthesisDeepTheory.Statement

mapfile -t names < <(
  sed -nE 's/^theorem ([A-Za-z0-9_]+).*/Papers.NH3SynthesisDeepTheory.\1/p' \
    Papers/NH3SynthesisDeepTheory/Statement.lean
)
test "${#names[@]}" -eq 36

scripts/verify_axioms.sh --profile standard_only \
  Papers.NH3SynthesisDeepTheory.Statement "${names[@]}"
```

## 未形式化

- 与实测速率、效率、ATP 消耗、同位素效应或特定催化剂能量学的任何定量对比；本套件不建模也不复现具体实验结果。
- Lowe–Thorneley 循环的动力学、FeMoCo 的电子结构，以及自由能 `ΔGre`、`ΔGbind`、`ΔGbare` 与 `ΔGATP` 的微观起源。
- SEI 生长定律与质子供给、锂库存动力学、离子输运，以及次表面同位素瞬态背后速率方程的推导。
- 响应系数 `μ`、`α` 与 `c` 的电子结构起源、界面可承受电场的量级，以及电场依赖的溶剂化效应。
- 化学链各阶段自由能、温压依赖关系，以及阶段间热功与压缩功。
- 功函数位移与碱金属覆盖度动力学的物理起源；位移公式直接作为定义，且 `k = 0` 不在所述假设范围内。
- 超出两态空位门控通量的表层–次表层扩散，以及该通量与任何速率方程的耦合。
- 位点密度或位点权重随温度演化的具体物理模型（例如表面预熔）；权重位移定理将权重函数视为给定输入。
- 超出固定隧穿比与 Wigner 比值的非谐与隧穿模型、振动模态指认及同位素数据拟合；双温与三温陈述为精确代数与曲率结果。
- 面向具体速率模型的证书树与区间包络的构造或外部核验、Krawczyk 前提生成器、向外舍入实现、除 `exp` 之外函数的包络，以及三维及更高维度的 Krawczyk 压缩。
