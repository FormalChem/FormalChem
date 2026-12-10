# 域目录

> 中文译本，对应英文 [`docs/domains.md`](../domains.md)，以英文版为准。
> 同步标记：与英文页同提交维护。

21 个登记域——19 个科学域加 `Megatheorems` 与 `Meta`——界定了化学在仓库中的位置。本页记录每个域已验证了什么、结论所依赖的假设、以及仍然开放的部分。计数与定理名以 [`formalization.yaml`](../../formalization.yaml) 和 [`PROOFS.md`](../../PROOFS.md) 为准；下面的逐条目叙述是阅读辅助，不是第二个事实来源。

状态与公理配置的定义见 [`architecture.md`](architecture.md)，产出它们的审计见 [`verification.md`](verification.md)。
## 域分层

21 个登记命名空间不变；为便于导航，文档按四层呈现。`Dynamics` 归入系统底座而非某个化学分支，因为它提供的是被多个域复用的轨迹词汇。

| 层 | 域 | 数量 |
|---|---|---|
| **数学与系统底座** | `Foundations`, `Dynamics`, `Megatheorems`, `Meta` | 4 |
| **核心物理与理论化学** | `Structure`, `QuantumChemistry`, `Thermodynamics`, `StatisticalMechanics`, `Kinetics`, `SpectroscopyAndPhotochemistry` | 6 |
| **化学分支与计算** | `OrganicAndInorganic`, `AnalyticalChemistry`, `Biochemistry`, `NuclearAndRadiochemistry`, `ComputationalChemistry` | 5 |
| **材料、界面与应用化学** | `SurfaceAndCatalysis`, `Electrochemistry`, `MaterialsAndSolidState`, `PolymerAndSoftMatter`, `ChemicalEngineering`, `EnvironmentalAndGeochemistry` | 6 |

---

## 数学与系统底座

### `Foundations` —— 4 个条目，49 条定理


| 条目 | 模块 | 定理 | 内容 |
|---|---|---|---|
| `CORE-FOUND-01` | `Foundations/Units.lean` | 16 | 类型化维度与量、导出的热力学与电化学维度、2019 SI 定义常数的精确值（$N_A$、$k_B$、$e$、$h$）及其正性，$R = N_A k_B$、$F = N_A e$ 以乘积定义 |
| `M2-Stoichiometry` | `Foundations/Stoichiometry.lean` | 15 | 整数/有理/实化学计量矩阵、元素与电荷守恒 $ES = 0$、守恒子空间、秩-零化度、相容类、开放系统分块守恒 |
| `M2-Farkas` | `Foundations/Farkas.lean` | 8 | 有限生成锥闭包、矩阵 Farkas 等式与不等式择一定理、有理与自然数正核提升、整数 Gordan 与 Stiemke 择一 |
| `M2-ReactionBalancing` | `Foundations/ReactionBalancing.lean` | 10 | 单反应非平凡与严格正自然数配平判据及不可能性证书；网络稳态通量判据 |

*假设。* 化学计量是无热力学内容的精确整数算术。底层锥与择一定理在有序域上表述；公开的配平判据使用整数元素矩阵、自然数系数与实数分离证书。此处不假设任何速率律。

*开放。* 周期表与同位素数据的类型化结构及标准丰度单纯形；物理维度到外部单位系统的经审计桥接。

### `Dynamics` —— 共享动力学基础设施


| 条目 | 模块 | 定理 | 内容 |
|---|---|---|---|
| `M1-Flow` | `Dynamics/Flow.lean` | 2 | `Ici 0` 上的全局前向解刻画；Horn–Jackson 赝 Helmholtz 自由能的非负性 |

*假设。* 前向解谓词针对给定初态的自治向量场；不内建光滑性，因为下游结论会把光滑性作为假设传入。Horn–Jackson 能量是正卦限上的有限维构造。

*说明。* 该模块刻意保持精简：它承载动力学、催化与箱室模型复用的轨迹词汇，而不是某一域的专属结论。

---

### `Megatheorems` —— 0 条登记公理


准入条件、schema 与消解流程见 [`ChemPaperLib/Megatheorems/README.zh-CN.md`](../../ChemPaperLib/Megatheorems/README.zh-CN.md)，本页不再复述。注册表为空，因此每个登记定理都使用 `standard_only` 配置。

---

### `Meta` —— 1 个条目，2 条定理（`CORE-META-01`）


`ChemPaperLib/Meta/Status.lean` 定义类型化分类：`Domain`、`EntryKind`、`ProofStatus`、`AxiomProfile`、`FormalizationMeta` 记录，以及 `isKernelVerified` 谓词及其两条定理。它们是 `formalization.yaml` 在 Lean 侧的镜像；只存在于散文里的域是缺陷。

---

## 核心物理与理论化学

### `Structure` —— 0 个条目（Wave 3）


*计划目标。* 带价态与键级约束的分子图、度数和与圈数不变量；经 $S_4/A_4$ 置换奇偶性的立体化学与顺反不变量；有限点群与晶体学限制定理，以及特征标正交关系。

---

### `QuantumChemistry` —— 0 个条目（Wave 3）


*计划目标。* Kohn–Sham 可表示性边界与近似边界审计；连接功函数、零电荷电位与吸附物耦合的界面电子结构；带参数导数的 Born–Oppenheimer 分离与维里正则性；Woodward–Hoffmann 轨道对称性守恒。基础 DFT 有意留给姊妹项目而非重复实现，见 [`ROADMAP.md`](../../ROADMAP.zh-CN.md) 的上游政策。

### `Thermodynamics` —— 6 个条目，66 条定理


| 条目 | 模块 | 定理 | 内容 |
|---|---|---|---|
| `M2-LiebYngvason` | `Thermodynamics/LiebYngvason.lean` | 18 | 无流形假定的 Lieb–Yngvason 绝热序与缩放，覆盖单系统及其有限正缩放乘积；熵的存在性、可加性、广延性与仿射唯一性（Lieb–Yngvason §II, Theorem 2.2） |
| `M2-LegendreStability` | `Thermodynamics/LegendreStability.lean` | 10 | 部分 Legendre–Fenchel 变换给出 $F$ 与 $G$、双共轭恢复、在 $(T,p)$ 上的凹性与在 $(V,n)$ 上的凸性、$C_V \ge 0$、压力严格单调、$\kappa_T > 0$ 及局部可逆 |
| `M2-GibbsDuhem` | `Thermodynamics/GibbsDuhem.lean` | 7 | 开锥上的 Euler 齐次性、内能的 Fréchet 导数、双线性与微分 Gibbs–Duhem 关系、开放系统自由能导数适配器 |
| `M2-GibbsPhaseRule` | `Thermodynamics/GibbsPhaseRule.lean` | 17 | 共存流形的隐函数参数化；反应相律 $F + P + r = N + 2$、非反应 $F = N - P + 2$、三相点不变性、Gibbs–Duhem 相导数特化 |
| `M1-A3` | `Thermodynamics/OpenThermodynamics.lean` | 8 | 熵产生的非负性与取零刻画、循环亲和势、Wegscheider 闭环恒等式、熵与自由能平衡 |
| `M2-ThermoBridge` | `Thermodynamics/StoichiometryBridge.lean` | 6 | 内部、储库与电子交换块接入 `Foundations.Stoichiometry`；分块通量恒等式、全系统元素守恒、闭系统归约 |

*假设。* Lieb–Yngvason 部分是公理化展开：可比较性与缩放是假设，不是流形模型的推论。`LegendreStability` 需要凸性与下半连续性才能做双共轭恢复，经典二阶陈述需要光滑性。`GibbsPhaseRule` 要求严格可微的残差且联合导数满射，这正是相律"局部而非全局"的原因。`M1-A3` 假设有限反应网络、正速率与一个熵产生泛函。

*开放。* 由 Schwarz 对称性推出的 Maxwell 关系与 Jacobian 热力学恒等式；微观可逆性下的 Onsager 倒易关系；Carathéodory 绝热不可达性；多系统热平衡。

### `StatisticalMechanics` —— 0 个条目（Wave 3）


*计划目标。* 正则与巨正则配分函数及累积量恒等式；微正则熵、Helmholtz 自由能与巨势之间的 Legendre–Fenchel 对偶；能量与粒子数约束下 Boltzmann、Fermi–Dirac、Bose–Einstein 分布的最大熵推导；带显式透射系数的 Eyring 过渡态理论。

### `Kinetics` —— 7 个条目，33 条定理


| 条目 | 模块 | 定理 | 内容 |
|---|---|---|---|
| `M1-Network` | `Kinetics/Network.lean` | 8 | 有限反应网络、复合物、连接类、亏度 $\delta = n - \ell - s$ |
| `M1-MassAction` | `Kinetics/MassAction.lean` | 4 | 质量作用向量场、正速率、复平衡、化学计量相容类 |
| `M2-KineticsBridge` | `Kinetics/StoichiometryBridge.lean` | 7 | 整数净化学计量矩阵映射进 `Foundations.Stoichiometry`；化学计量子空间与秩相等、相容类守恒、秩-零化度 |
| `M1-B1` | `Papers/DeficiencyTheory` | 8 | Feinberg 亏零与亏一定理：无弱可逆时不存在正平衡与正周期轨道；正相容类内的存在唯一性；局部渐近稳定性；至多一个与弱可逆唯一性陈述 |
| `M1-B2` | `Papers/ComplexBalancedGAC` | 4 | 复平衡全局吸引子定理：单连接类（Anderson 2011）、Wiuf（2026）主定理与局部排边界、以及一般复平衡情形 |
| `M1-GAC-Conjecture` | `Conjectures/ComplexBalancedGAC.lean` | 1 | 有限质量作用网络上全局吸引子猜想的正式陈述，经适配器消解。本条目及其余条目的独立语义审查记录为待核定，见 [`AI-POLICY.md`](../../AI-POLICY.zh-CN.md) |
| `M1-GAC-Comparator` | `ComparatorChallenges/ComplexBalancedGAC.lean` | 1 | 同一断言的最小导入自包含接口，不依赖 `ChemPaperLib` |

*假设。* 有限网络上的质量作用动力学与正常数速率；经典反应图约定要求 `HasDistinctComplexes`，因为核心允许不同顶点标签具有相同复合物向量。三个 GAC 陈述的假设集不同：一般定理只假设正速率、正复平衡见证与正初态，弱可逆与 persistence 在证明内部导出；Wiuf 定理把 siphon 与 diamond 条件作为前提；局部排边界则假设带正状态的全局前向解及补集上的极限。

*开放。* 弱可逆质量作用范围之外的持久性；非质量作用速率律的全局稳定性；锐利的多稳态与 Hopf 阈值。

### `SpectroscopyAndPhotochemistry` —— 2 个条目，51 条定理


| 条目 | 模块 | 定理 | 内容 |
|---|---|---|---|
| `M3-SelectionRules` | `SpectroscopyAndPhotochemistry/SelectionRules.lean` | 30 | 含中心对合的群上的互斥定则：红外算符与反演反对易、拉曼算符与之对易，因此**同一对反演本征态**上的两个跃迁矩阵元不能同时非零；Morse 振子有限束缚能级与 Birge–Sponer 解离求和 |
| `M3-Photophysics` | `SpectroscopyAndPhotochemistry/Photophysics.lean` | 21 | Jablonski 量子产率守恒与 Stern–Volmer 猝灭；单一阻尼相干给出的 Lorentz 线型及 $\mathrm{FWHM} = 2/T_2$；弱激发 Bloch 稳态吸收与色散 |

*假设。* 选择定则是表示论式的、刻意抽象：特征 $\ne 2$ 的域上带中心对合的群线性作用，配以可能退化或非对称的群不变双线性型。混合宇称态被明确排除——文档字符串给出了反例——因此定理针对反演本征态。Morse 模型要求正谐振频率与小于 1 的非谐性才能保证基态束缚。光物理假设激发态布居稳态、辐射衰减一阶、非辐射与猝灭速率非负、无激基缔合物、单一均匀 $T_2$ 且无多普勒与仪器展宽，Bloch 部分采用旋转波近似。

*开放。* 振动进展与 Franck–Condon 因子；非均匀展宽；光化学产物通道。

---

## 化学分支与计算

### `OrganicAndInorganic` —— 0 个条目（Wave 3）


*计划目标。* $O_h$、$T_d$、$D_{4h}$ 下的配体场分裂与晶体场稳定化能界；18 电子计数与 *closo*、*nido*、*arachno* 簇的 Wade–Mingos 骨架电子对；Hammett 与 Brønsted 线性自由能关系，以及 `Supramolecular` 子命名空间下的超分子主客体等温式。

### `AnalyticalChemistry` —— 3 个条目，48 条定理


| 条目 | 模块 | 定理 | 内容 |
|---|---|---|---|
| `M3-AcidBase` | `AnalyticalChemistry/AcidBase.lean` | 18 | 完整电荷平衡下的单元酸平衡与单调滴定曲线；酸对模型的 Van Slyke 缓冲容量在 $\mathrm{pH} = \mathrm{p}K_a$ 取唯一最大值。完整水溶液容量为正，但在该点的导数一般不取零，且两端发散 |
| `M3-BeerLambert` | `AnalyticalChemistry/BeerLambert.lean` | 12 | 多组分吸光度可加性、浓度反演满秩可辨识性、算子范数扰动界、最小二乘标定的 Gauss–Markov 最优性 |
| `M3-Chromatography` | `AnalyticalChemistry/Chromatography.lean` | 18 | van Deemter 板高在 $u_{\mathrm{opt}} = \sqrt{B/C}$ 取唯一最小 $A + 2\sqrt{BC}$；Purnell 分辨率的单调性 |

*假设。* 浓度代表固定标准尺度下理想稀溶液中的活度；分析酸浓度在 pH 变化时保持不变，因此不建模滴定剂稀释，电荷平衡含自由氢离子。Beer–Lambert 假设无相互作用、无荧光、无散射，光程严格为正。色谱假设 $A \ge 0$、$B, C > 0$、$u > 0$。

*开放。* IUPAC 检出限界；线性模型之外的化学计量学误差传播。

### `Biochemistry` —— 3 个条目，44 条定理


| 条目 | 模块 | 定理 | 内容 |
|---|---|---|---|
| `M2-FluxCone` | `Biochemistry/FluxCone.lean` | 10 | 尖不可逆稳态通量锥、支撑极小基本通量模式、正缩放下的唯一性、与极射线等价、锥张成分解、可逆拆分 |
| `M2-FBA` | `Biochemistry/FBA.lean` | 10 | 有界稳态通量多面体的紧性、原问题可达、弱强 LP 对偶、互补松弛、守恒代谢池不变量与物种上界 |
| `M3-QSSA` | `Biochemistry/QSSA.lean` | 24 | Michaelis–Menten 守恒与 Segel–Slemrod 非渐近误差界：以复合物浓度相对准稳态曲线 $c = c_{\mathrm{QSS}}(s)$ 的偏差（该曲线上复合物生成速率为零）为对象，用区间比较估计界定瞬态与强制分量，不取奇异极限 |

*假设。* 稳态通量分析假设固定化学计量矩阵与有限通量界；不可逆性正是通量锥为尖的条件，热力学环路律过滤仍是开放项。QSSA 带显式速率与初值正性，不假设小参数。

*开放。* 代谢控制分析的求和与连接定理；通量模式的热力学环路律过滤。

### `NuclearAndRadiochemistry` —— 2 个条目，41 条定理


| 条目 | 模块 | 定理 | 内容 |
|---|---|---|---|
| `M3-DecayChains` | `NuclearAndRadiochemistry/DecayChains.lean` | 23 | 母体、一个放射性子体与稳定终端子体的显式 Bateman 解（异速率与等速率两种情形）、非负性、串级链总核素守恒、子体峰值与活度比、暂态与长期平衡极限 |
| `M3-IsotopeAndStability` | `NuclearAndRadiochemistry/IsotopeAndStability.lean` | 18 | Bethe–Weizsäcker 同量异位质量作为 $Z$ 的严格凸二次型与唯一最稳电荷；Rayleigh 分馏 $R/R_0 = f^{\alpha-1}$ 及由符号决定的单调性；谐振零点动力学同位素效应 $k_H/k_D > 1$ 及高温极限 $\omega_H/\omega_D$ |

*假设。* 每次衰变为一阶、常数正速率，且恰好产生一个下一物种核；链封闭，无活化或外部源。质量公式为省略对能项的平滑球形液滴；唯一性陈述对实数 $Z$ 量化，配套的整数结果把整数极小定位在该电荷的取下整或上取整，因此相邻整数可能并列。Rayleigh 分馏假设瞬时平衡与常数正分馏因子。KIE 使用含零点能的完整单模谐振配分函数，旁观模式相消。

*开放。* 分支衰变网络；对能与壳修正；非谐振反应坐标模型。

### `ComputationalChemistry` —— 2 个条目，20 条定理


| 条目 | 模块 | 定理 | 内容 |
|---|---|---|---|
| `M3-Equivariance` | `ComputationalChemistry/Equivariance.lean` | 7 | 对平移与 $O(3)$ 不变的势能面，保守力场 $O(3)$ 等变，且净力 $\sum_i F_i = 0$、净力矩 $\sum_i r_i \times F_i = 0$ |
| `M3-MolecularDynamics` | `ComputationalChemistry/MolecularDynamics.lean` | 13 | Velocity Verlet 的 kick–drift–kick 分解：精确时间可逆、辛性 $D\Phi^\top J D\Phi = J$、Jacobian 行列式为 1（Liouville 保体积），以及在谐振子且步长满足 $h^2 k < 4m$ 时的守恒影子能量与全时能量误差界 |

*假设。* 等变性要求势能面可微且对整个欧氏群不变。分子动力学采用标准可分 Hamilton 量与逐粒子质量的正性结构；辛性陈述针对映射，而不是有限网格上的数值轨迹。

*开放。* 嵌套基组交错（Hylleraas–Undheim–MacDonald）与变分单调性；PES 驻点 Hessian 指标与鞍点下降锥。

---

## 材料、界面与应用化学

### `SurfaceAndCatalysis` —— 2 个条目，16 条定理


| 条目 | 模块 | 定理 | 内容 |
|---|---|---|---|
| `M1-Simplex` | `SurfaceAndCatalysis/Simplex.lean` | 5 | 正卦限与闭/开单纯形坐标等价；位点守恒恒等式 $\sum_i \theta_i + \theta_* = 1$ |
| `M1-A2` | `Papers/FrumkinMultistationarity` | 11 | 非质量作用 Frumkin/Temkin 侧向相互作用网络：单稳刻画、全局收敛、两中间体 Jacobian 推导、循环亲和 $\log 9 + \eta$、单稳阈值 $a \le 4$、$a > 4$ 时存在恰好三个稳态的窗口（两个稳定结点夹一个鞍点，窗口两端为非退化鞍结分岔）、以及 $a = 6, \eta = 0$ 的显式见证 |

*假设。* 对称相互作用矩阵下的平均场侧向相互作用；位点守恒精确成立，所以状态空间是单纯形而非正卦限。三稳态窗口是关于折叠函数的区间陈述，中间支为鞍点、外侧两支为稳定结点，即**双稳**而非三稳，且不是数值近似。收敛结论针对稳态电流，不是沿每一条轨迹恒定的量。

*开放。* 带空间关联的超越平均场相互作用；Langmuir/Frumkin/Temkin 等温式的独立推导；标度关系下的 Sabatier 火山界。

### `Electrochemistry` —— 3 个条目，37 条定理


| 条目 | 模块 | 定理 | 内容 |
|---|---|---|---|
| `M1-ButlerVolmer` | `Electrochemistry/ButlerVolmer.lean` | 4 | 电位耦合的基元电子转移速率、正性、热力学比值恒等式 |
| `M3-Marcus` | `Electrochemistry/Marcus.lean` | 25 | 等力常数的透热（diabatic）自由能抛物线、重组能 $\lambda$、交叉点势垒 $\Delta G^\ddagger = \frac{(\lambda + \Delta G^\circ)^2}{4\lambda}$、反转区单调性与交叉关系（Marcus, Rev. Mod. Phys. 65 (1993) 599–610） |
| `M1-A1` | `Papers/ElectrocatalysisHER_OER` | 8 | Volmer–Heyrovsky–Tafel 与四步 OER 表面网络：二维到一维归约、唯一 NESS 与指数收敛；在非零过电位且参数组热力学一致时，电流非零、熵产生为正；零电流非 Wegscheider 反例；HER 极化严格单调；OER 依转移系数是否落在 $[0,1]$ 表现为单调或负微分电导 |

*假设。* Marcus 使用零电子耦合的透热近似、公共正力常数与算术平均重组能；交叉关系另需几何平均前因子。HER 假设内向通量条件与位点守恒；非零电流结论另需 $\eta \ne 0$ 与 `p.ThermodynamicallyConsistent`。OER 假设四步循环上正速率常数，单调性二分由转移系数 $\alpha_i$ 控制。

*开放。* 由电化学势相等推导 Nernst 平衡电位；Tafel 渐近与交换电流扩展；标度关系下的多中间体过电位界。

### `MaterialsAndSolidState` —— 0 个条目（Wave 3）


*计划目标。* Bravais 格与倒易基、Wigner–Seitz 与布里渊区几何；Bloch 分解与能带周期性；带公切线证书的凸包相稳定性；零通量平衡下的 Fick 与 Nernst–Planck 输运。

---

### `PolymerAndSoftMatter` —— 2 个条目，38 条定理


| 条目 | 模块 | 定理 | 内容 |
|---|---|---|---|
| `M3-StepGrowth` | `PolymerAndSoftMatter/StepGrowth.lean` | 22 | Carothers 关系、Schulz–Flory 分布与分散度 $Đ = 1 + p$、Flory–Stockmayer 凝胶阈值 $p_c = 1/(f-1)$ 与重均聚合度发散、树状簇支化模型 |
| `M3-FloryHuggins` | `PolymerAndSoftMatter/FloryHuggins.lean` | 16 | 不可压缩二元格点混合自由能、旋节线、$N \ge 1$ 时唯一临界会溶点 $(\phi_c, \chi_c)$ |

*假设。* 理想逐步增长，转化率 $p$，初始官能团比 $r$；支化模型描述凝胶点以下的树状簇，因此凝胶后连通性不在其范围内。Flory–Huggins 假设不可压缩格点，每个溶剂分子占一位、每条链占 $N$ 位，求导时 $\chi$ 固定。

*开放。* 自由连接链统计与 Langevin 力-伸长单调性；自组装与胶束化。

### `ChemicalEngineering` —— 3 个条目，47 条定理


| 条目 | 模块 | 定理 | 内容 |
|---|---|---|---|
| `M3-Reactors` | `ChemicalEngineering/Reactors.lean` | 14 | 严格递增正速率律下 PFR 相对 CSTR 的停留时间占优、$N$-CSTR 级联单调逼近、一阶串联釜；Semenov 稳态与 Frank-Kamenetskii 临界相切 $\psi_c = 1/e$ |
| `M3-Transport` | `ChemicalEngineering/Transport.lean` | 12 | 平板 $(\tanh\phi)/\phi$ 与球形几何的 Thiele 模数与内有效因子：界、严格递减、小/大模数渐近 |
| `M3-Separations` | `ChemicalEngineering/Separations.lean` | 21 | 全回流下 Fenske 最小理论板数、有限板数 Kremser 吸收回收率、原子经济性与 E-因子物料效率界 |

*假设。* 反应器假设体积流量恒定、无压降与温梯、理想平推流或完全混合，且操作区间内消耗速率正、严格递增。Semenov 模型采用集总热容、单一零级 Arrhenius 热源、线性 Newton 冷却，并仅在指数项上做 Frank-Kamenetskii 线性化。输运假设等温一阶反应、常数扩散系数、Fick 准稳态扩散、无外传质阻力、Thiele 模数严格为正。分离假设理想级与恒定摩尔流；Fenske 另需恒定相对挥发度 $\alpha > 1$ 与全回流；Kremser 使用有限正吸收因子 $A = L/(mV)$、稀溶质、线性平衡关系与无溶质入口溶剂（或以入口平衡为基准的浓度）。

*开放。* 集总 Semenov 模型之外的非等温反应器稳定性；瞬态与多维输运；级效率修正。

---

### `EnvironmentalAndGeochemistry` —— 2 个条目，44 条定理


| 条目 | 模块 | 定理 | 内容 |
|---|---|---|---|
| `M3-AquaticAndPourbaix` | `EnvironmentalAndGeochemistry/AquaticAndPourbaix.lean` | 21 | Pourbaix 优势域为仿射半空间之交及其连续性与重叠结构、具有共同 Nernst 斜率的水稳定窗口、碳酸盐 Bjerrum 物种单纯形与碱度守恒及 Revelle 缓冲因子 |
| `M3-AtmosphericAndBoxModels` | `EnvironmentalAndGeochemistry/AtmosphericAndBoxModels.lean` | 23 | Leighton $\mathrm{NO}_x$–$\mathrm{O}_3$ 光稳态、Chapman 臭氧平衡的精确二次式与平方根近似及忽略判据、开放线性 Metzler 箱室模型的唯一稳态与停留时间恒等式 $\tau = \mathbf{1}^\top M^*/F_{\mathrm{in}}$ |

*假设。* Pourbaix 坐标为 $(E_h, \mathrm{pH})$；固定氧化态与配位态时每个物种的自由能为仿射函数，平衡取有限物种族上的全局最小值，忽略动力学亚稳性，因此优势域可能为空或无界。单位活度下氢与氧边界共享斜率 $-RT\ln 10/F$。碳酸盐系统封闭、稀溶液、活度系数为 1、解离常数正。大气模型采用稳态光化学平衡、理想气体、均匀温度与光解速率、忽略输运；Leighton 平衡吸收 $\mathrm{O} + \mathrm{NO}_2 \to \mathrm{NO} + \mathrm{O}_2$ 支路。箱室模型良好混合、源非负恒定、一阶交换与流出、系数时不变、无化学转化，且每个隔室都能到达流出。

*开放。* 动力学（亚稳）优势区与钝化；多相与输运耦合的大气化学。

