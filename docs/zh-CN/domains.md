# 域目录

> 中文译本，对应英文 [`docs/domains.md`](../domains.md)，以英文版为准。
> 同步标记：与英文页同提交维护。

22 个登记域——19 个科学域加 `Composition` 接口域、`Megatheorems` 与 `Meta`——界定了化学在仓库中的位置。本页记录每个域已验证了什么、结论所依赖的假设、以及仍然开放的部分。计数与定理名以 [`formalization.yaml`](../../formalization.yaml) 和 [`PROOFS.md`](../../PROOFS.md) 为准；下面的逐条目叙述是阅读辅助，不是第二个事实来源。

状态与公理配置的定义见 [`architecture.md`](architecture.md)，产出它们的审计见 [`verification.md`](verification.md)。
## 状态总览

- **20 个目录域现已全部有内核验证模块**——19 个科学域加 `Composition` 接口域——另有 `Meta` 与 `Megatheorems` 两个基础设施命名空间。登记簿现有 **95 个条目**：87 条 `proved` 条目共 **1,460 条定理**，另有 8 个 `statement_audited` 条目，带 18 个已审声明：八个尚未证明的一般命题与十个见证及健全性引理；22 个登记命名空间中 21 个有内容，`Megatheorems` 未登记任何公理。
- **按层：** 系统底座 9 条目 / 98 定理；核心物理与理论化学 38 / 463；化学分支与计算 19 / 282；材料、界面与应用化学 29 / 617。
- **`Megatheorems`** 是已审计上游公理的注册表，当前为空，因此每个登记定理都使用 `standard_only` 配置：`propext`、`Classical.choice`、`Quot.sound`。由上游模块编译而来的 vendored 代码逐条目注明。
- **下一条覆盖线**不是新域，而是深度：尚未进入登记簿的地基模块目标、以 comparator 挑战形式陈述的经典硬定理，以及真正开放的猜想，三者分别追踪。见 [`CONTRIBUTING.zh-CN.md`](../../CONTRIBUTING.zh-CN.md) 的两条参与路径。

## 域分层

22 个登记命名空间不变；为便于导航，文档按四层呈现。`Dynamics` 归入系统底座而非某个化学分支，因为它提供的是被多个域复用的轨迹词汇。

| 层 | 域 | 数量 |
|---|---|---|
| **数学与系统底座** | `Foundations`, `Dynamics`, `Composition`, `Megatheorems`, `Meta` | 5 |
| **核心物理与理论化学** | `Structure`, `QuantumChemistry`, `Thermodynamics`, `StatisticalMechanics`, `Kinetics`, `SpectroscopyAndPhotochemistry` | 6 |
| **化学分支与计算** | `OrganicAndInorganic`, `AnalyticalChemistry`, `Biochemistry`, `NuclearAndRadiochemistry`, `ComputationalChemistry` | 5 |
| **材料、界面与应用化学** | `SurfaceAndCatalysis`, `Electrochemistry`, `MaterialsAndSolidState`, `PolymerAndSoftMatter`, `ChemicalEngineering`, `EnvironmentalAndGeochemistry` | 6 |

---

## 数学与系统底座

### `Foundations` —— 5 个条目，64 条定理


| 条目 | 模块 | 定理 | 内容 |
|---|---|---|---|
| `CORE-FOUND-01` | `Foundations/Units.lean` | 16 | 类型化维度与量、导出的热力学与电化学维度、2019 SI 定义常数的精确值（$N_A$、$k_B$、$e$、$h$）及其正性，$R = N_A k_B$、$F = N_A e$ 以乘积定义 |
| `M2-Stoichiometry` | `Foundations/Stoichiometry.lean` | 15 | 整数/有理/实化学计量矩阵、元素与电荷守恒 $ES = 0$、守恒子空间、秩-零化度、相容类、开放系统分块守恒 |
| `M2-Farkas` | `Foundations/Farkas.lean` | 8 | 有限生成锥闭包、矩阵 Farkas 等式与不等式择一定理、有理与自然数正核提升、整数 Gordan 与 Stiemke 择一 |
| `M2-ReactionBalancing` | `Foundations/ReactionBalancing.lean` | 10 | 单反应非平凡与严格正自然数配平判据及不可能性证书；网络稳态通量判据 |
| `M4-W2-JensenConvexity` | `Foundations/JensenConvexity.lean` | 15 | Jensen 不等式、凸性的二阶导数判据、凸函数的局部极小即全局极小及严格凸下的唯一性、凸性在求和、加线性项与逐点取最大下的封闭性，以及非负二次势的凸性 |

*假设。* 化学计量是无热力学内容的精确整数算术。底层锥与择一定理在有序域上表述；公开的配平判据使用整数元素矩阵、自然数系数与实数分离证书。此处不假设任何速率律。

*开放。* 周期表与同位素数据的类型化结构及标准丰度单纯形；物理维度到外部单位系统的经审计桥接。

### `Dynamics` —— 共享动力学基础设施


| 条目 | 模块 | 定理 | 内容 |
|---|---|---|---|
| `M1-Flow` | `Dynamics/Flow.lean` | 2 | `Ici 0` 上的全局前向解刻画；Horn–Jackson 赝 Helmholtz 自由能的非负性 |
| `M4-W2-LogisticGrowth` | `Dynamics/LogisticGrowth.lean` | 15 | Logistic 方程的闭式解及其正性与承载容量上下界、严格单调性、向承载容量的收敛、零解与容量两个平衡点，以及正前向解的唯一性 |

*假设。* 前向解谓词针对给定初态的自治向量场；不内建光滑性，因为下游结论会把光滑性作为假设传入。Horn–Jackson 能量是正卦限上的有限维构造。Logistic 相关结论假设内禀增长率为正、承载容量为正，并在该区制下成立。

*说明。* `Dynamics/Flow.lean` 刻意保持精简：它承载动力学、催化与箱室模型复用的轨迹词汇，而不是某一域的专属结论。`LogisticGrowth` 是置于此处的第一个具体单物种增长模型。

---

### `Composition` —— 1 个条目，15 条定理


| 条目 | 模块 | 定理 | 内容 |
|---|---|---|---|
| `M4-W3-StoichiometricMonoid` | `Composition/StoichiometricMonoid.lean` | 15 | 化学计量作为自由交换幺半群上的单射幺半群同态：元素与反应守恒化为列守恒、反应复合，以及净络合与单项式映射 |

*假设。* 相关结论是关于自由交换幺半群上配平反应的组合记账；不含热力学内容，也不假设任何速率律。

### `Megatheorems` —— 0 条登记公理


准入条件、schema 与消解流程见 [`ChemPaperLib/Megatheorems/README.zh-CN.md`](../../ChemPaperLib/Megatheorems/README.zh-CN.md)，本页不再复述。注册表为空，因此每个登记定理都使用 `standard_only` 配置。

---

### `Meta` —— 1 个条目，2 条定理（`CORE-META-01`）


`ChemPaperLib/Meta/Status.lean` 定义类型化分类：`Domain`、`EntryKind`、`ProofStatus`、`AxiomProfile`、`FormalizationMeta` 记录，以及 `isKernelVerified` 谓词及其两条定理。它们是 `formalization.yaml` 在 Lean 侧的镜像；只存在于散文里的域是缺陷。

---

## 核心物理与理论化学

### `Structure` —— 5 个条目，102 条定理

| 条目 | 模块 | 定理 | 内容 |
|---|---|---|---|
| `M3-MolecularGraph` | `Structure/MolecularGraph.lean` | 11 | 有限 $\sigma$ 骨架图与键级余量、四价碳骨架上的氢计数、交替烃的宇称类 |
| `M3-Stereochemistry` | `Structure/Stereochemistry.lean` | 12 | 由四个配体位置的有向体积判定手性、置换奇偶的作用，以及有限点群在四个位点上的轨道 |
| `Conjecture-Mohar-MedianEigenvalues` | `Conjectures/Mohar` | 64 | 对所有最大度 $d \ge 2$ 的 Mohar 中位特征值猜想 $\lvert\lambda_h\rvert, \lvert\lambda_\ell\rvert \le \sqrt{d-1}$；平均度松弛版本的连通与非连通反例；$\sqrt{6}$、$\sqrt{10}$、$\sqrt{3}$ 之下的一致间隙；面向 $\pm\sqrt{2}$ 阈值的结构界与矩不可行定理 |
| `CMP-CoulsonRushbrooke` | `ComparatorChallenges/CoulsonRushbrooke.lean` | — | `statement_audited`。Coulson–Rushbrooke 配对：对对角块为零、跨部键级非负的二分 Hückel 矩阵，$P(-\lambda) = (-1)^{p+q}P(\lambda)$，且每个特征值 $\lambda$ 都有 $-\lambda$ 与之镜像；2 条已审陈述 |
| `M4-W2-BurnsideOrbits` | `Structure/BurnsideOrbits.lean` | 15 | Burnside 轨道计数引理（轨道数等于平均不动点数）、轨道–稳定化子整除关系、乘积作用下的行为，以及双位点分子二元取代模式的计数 |

*假设。* 分子图是每对成键顶点一条边的有限简单图；键级余量每多一个 π 键计一单位；氢计数针对单键四价碳骨架，每个顶点度数不超过四。交替烃上的 $\mathbb{Z}/2$ 标号是共轭骨架顶点的两个二分图类。立体化学把四个配体位置固定在笛卡尔坐标中，对**非共面构型**按给定配体顺序用有向体积的符号判定手性；空间变换行列式为 $-1$，不要求正交；有限点群作用于四个位点且须保持配体标签，不假设任何分子点群分类。

*假设（Mohar 套件）。* 图有限、简单且非空；中位特征值取邻接谱的中间指标，偶数阶时两个中位指标不同，但特征值可以相等，例如两个孤立顶点给出两个零特征值。一般结论对最大度 $d \ge 2$ 无条件成立；$d = 11$ 的间隙以 `¬ HasProjectivePlane 10` 为显式前提，那是 Lam–Thiel–Swiercz 非存在定理的重述，不是公理。矩定理使用一组存储的矩，配套手稿将其归于一个含 $78$ 个顶点、围长为 $6$ 的图：对 $x > \sqrt{2}$ 或 $x < -\sqrt{2}$ 的每个尾部，存在支在 $(-4,4]$ 内、尾部质量大于 $1/2$ 的正有理匹配测度，该测度有十个有理支撑点，匹配零至八阶归一化矩，并在 $4$ 处赋予 $1/78$ 的质量；因此，在这些有理点上逐点支配该尾部指示函数的任意至多八次实系数多项式，其谱矩加权值均大于 $1/2$。这不是宣称 $\pm\sqrt{2}$ 阈值不成立。该条目 `kind: conjecture`，属猜想路线；状态为 `proved`，即登记的陈述已有经验证的证明。登记簿不记录该目标首次登记时是否仍属开放。其陈述文件**不在** `scripts/statement_hashes.json` 的覆盖范围内：锁的模式是 `Conjectures/*.lean`、`ComparatorChallenges/*.lean` 与 `Papers/*/Statement.lean`，都不匹配 `Conjectures/Mohar/` 下的文件。

*开放。* 连续点群、特征标表与晶体学限制定理不在本套件覆盖范围内，`ChemicalTopology` 的不变量（分子结、索烃、轮烷）亦然。Mohar 套件内部，围长 6 处的猜想 6.2 阈值在至多八次多项式的矩障碍结论之外仍未解决。

---

### `QuantumChemistry` —— 5 个条目，54 条定理

| 条目 | 模块 | 定理 | 内容 |
|---|---|---|---|
| `M3-VariationalPrinciple` | `QuantumChemistry/VariationalPrinciple.lean` | 8 | Rayleigh–Ritz 变分原理、激发态 Rayleigh 商的下界、归一化复系数下的二态久期方程结果，以及仿射参数族的 Hellmann–Feynman 定理 |
| `M3-HohenbergKohnAndHuckel` | `QuantumChemistry/HohenbergKohnAndHuckel.lean` | 16 | 有限格点上的离散 Hohenberg–Kohn 定理，以及环状与开链的 Hückel 谱 |
| `CMP-BrillouinStationarity` | `ComparatorChallenges/BrillouinStationarity.lean` | — | `statement_audited`。对对称的 $F$ 与正交占据投影 $P$，在任意反对称旋转生成元下的驻值性推出 Fock 矩阵的 $(1-P)FP$ 块为零；2 条已审陈述 |
| `M4-W1-SpinHalf` | `QuantumChemistry/SpinHalf.lean` | 15 | Pauli 自旋半代数、方向谱与 Bloch 球双射 |
| `M4-W3-DeterminantExpansion` | `QuantumChemistry/DeterminantExpansion.lean` | 15 | Slater 行列式按 Laplace 展开的置换表达式及其反对称性、换位变号、重复或线性相关轨道时为零，以及按行与余子式展开 |

*假设。* 单粒子 Hamilton 量在有限格点上取实对称动能矩阵与对角外势；态的振幅为实数且平方范数为 1。第一密度定理要求存在变分基态，且第一个势的基态本征空间是一维；势差恢复使用支撑为全集的共同本征态。约束搜索在总质量为一的可表示密度上进行。Hückel 环（至少三个位点）与开链使用正交位点轨道、共同位点能与最近邻跃迁，对应独立的 π 电子；双位点模型使用实跃迁振幅，在显式构造中取正。

*开放。* Kohn–Sham 可表示性边界、近似边界审计、界面电子结构与 Born–Oppenheimer 分离不在本套件覆盖范围内。与姊妹项目如何分工是 [`ROADMAP.zh-CN.md`](../../ROADMAP.zh-CN.md) 的问题，不是这些模块能证明的结论。

### `Thermodynamics` —— 9 个条目，96 条定理


| 条目 | 模块 | 定理 | 内容 |
|---|---|---|---|
| `M2-LiebYngvason` | `Thermodynamics/LiebYngvason.lean` | 18 | 无流形假定的 Lieb–Yngvason 绝热序与缩放，覆盖单系统及其有限正缩放乘积；熵的存在性、可加性、广延性与仿射唯一性（Lieb–Yngvason §II, Theorem 2.2） |
| `M2-LegendreStability` | `Thermodynamics/LegendreStability.lean` | 10 | 部分 Legendre–Fenchel 变换给出 $F$ 与 $G$、双共轭恢复、在 $(T,p)$ 上的凹性与在 $(V,n)$ 上的凸性、$C_V \ge 0$、压力严格单调、$\kappa_T > 0$ 及局部可逆 |
| `M2-GibbsDuhem` | `Thermodynamics/GibbsDuhem.lean` | 7 | 开锥上的 Euler 齐次性、内能的 Fréchet 导数、双线性与微分 Gibbs–Duhem 关系、开放系统自由能导数适配器 |
| `M2-GibbsPhaseRule` | `Thermodynamics/GibbsPhaseRule.lean` | 17 | 共存流形的隐函数参数化；反应相律 $F + P + r = N + 2$、非反应 $F = N - P + 2$、三相点不变性、Gibbs–Duhem 相导数特化 |
| `M1-A3` | `Thermodynamics/OpenThermodynamics.lean` | 8 | 熵产生的非负性与取零刻画、循环亲和势、Wegscheider 闭环恒等式、熵与自由能平衡 |
| `M2-ThermoBridge` | `Thermodynamics/StoichiometryBridge.lean` | 6 | 内部、储库与电子交换块接入 `Foundations.Stoichiometry`；分块通量恒等式、全系统元素守恒、闭系统归约 |
| `CMP-OnsagerReciprocity` | `ComparatorChallenges/OnsagerReciprocity.lean` | — | `statement_audited`。细致平衡处，线性化质量作用 Jacobian 经正对角加权后对称，即 Onsager 矩阵 $L = -J\,\mathrm{diag}(c)$ 对称；2 条已审陈述 |
| `M4-W1-IdealSolutionMixing` | `Thermodynamics/IdealSolutionMixing.lean` | 15 | 理想溶液混合 Gibbs 能与熵，以及 Raoult 定律性质 |
| `M4-W3-LeverRule` | `Thermodynamics/LeverRule.lean` | 15 | 两相质量平衡：杠杆分数之和为一、落在单位区间内并可还原相的量，且总组成落在相组成区间内 |

*假设。* Lieb–Yngvason 部分是公理化展开：可比较性与缩放是假设，不是流形模型的推论。`LegendreStability` 需要凸性与下半连续性才能做双共轭恢复，经典二阶陈述需要光滑性。`GibbsPhaseRule` 要求严格可微的残差且联合导数满射，这正是相律"局部而非全局"的原因。`M1-A3` 假设有限反应网络、正速率与一个熵产生泛函。

*开放。* 由 Schwarz 对称性推出的 Maxwell 关系与 Jacobian 热力学恒等式；微观可逆性下的 Onsager 倒易关系；Carathéodory 绝热不可达性；多系统热平衡。

### `StatisticalMechanics` —— 5 个条目，58 条定理

| 条目 | 模块 | 定理 | 内容 |
|---|---|---|---|
| `M3-BoltzmannGibbs` | `StatisticalMechanics/BoltzmannGibbs.lean` | 18 | 有限正则系综、Boltzmann 概率、Gibbs 不等式与涨落-耗散恒等式 |
| `M3-IdealGasAndEnsembles` | `StatisticalMechanics/IdealGasAndEnsembles.lean` | 10 | Sackur–Tetrode 熵、Gibbs 佯谬、绝热路径与 Carnot 界，以及有限巨正则系综 |
| `CMP-OneDIsingCorrelation` | `ComparatorChallenges/OneDIsingCorrelation.lean` | — | `statement_audited`。有限开边界 Ising 链、至少一条键、均匀近邻耦合 $J$、外场为零且 $\beta > 0$ 时，对 $i \le j$ 两点关联等于 $\tanh(\beta J)^{j-i}$；2 条已审陈述 |
| `M4-W1-Equipartition` | `StatisticalMechanics/Equipartition.lean` | 15 | 经典能量均分定理，含理想气体与简谐振子热容 |
| `M4-W3-RigidRotor` | `StatisticalMechanics/RigidRotor.lean` | 15 | 量子刚性转子能级阶梯与配分函数、其经典极限、能量均分值，以及高温趋于 R、低温趋于零的转动热容与对称数带来的熵平移 |

*假设。* 正则系综有有限多个微观态且至少一个；能量为固定实数并允许简并；温度为正、**体积固定**，单位取 $k_B = 1$、$\beta = 1/T$。Gibbs 不等式比较一个概率分布（可在某些态上为零）与一个严格正分布。气体为经典、单原子、非相对论且无相互作用，粒子数至少为一；修正熵在热力学极限下使用 Stirling 近似，而代数结论对每个正参数上的该公式精确成立。绝热路径为准静态，热容比大于一且恒定。Carnot 界是另一组假设：它要求 Clausius 不等式、正的吸热以及有序的正热源温度。巨正则系综有正逆温度、固定实能量，并对从零到有限截断的每个粒子数各取一个态。

*开放。* Fermi–Dirac 与 Bose–Einstein 占据的最大熵推导，以及带显式透射系数的 Eyring 过渡态理论，不在本套件覆盖范围内。

### `Kinetics` —— 11 个条目，87 条定理


| 条目 | 模块 | 定理 | 内容 |
|---|---|---|---|
| `M1-Network` | `Kinetics/Network.lean` | 8 | 有限反应网络、复合物、连接类、亏度 $\delta = n - \ell - s$ |
| `M1-MassAction` | `Kinetics/MassAction.lean` | 4 | 质量作用向量场、正速率、复平衡、化学计量相容类 |
| `M2-KineticsBridge` | `Kinetics/StoichiometryBridge.lean` | 7 | 整数净化学计量矩阵映射进 `Foundations.Stoichiometry`；化学计量子空间与秩相等、相容类守恒、秩-零化度 |
| `M4-A5` | `Papers/NonIdealCRNT` | 24 | 非理想复平衡网络：活度为理想单项式乘以侧向相互作用的 Boltzmann 因子，给出广义 Horn–Jackson 自由能与耗散、正速率与对称正半定相互作用下每个正相容类至多有一个正的非理想复平衡态、正半定相互作用下的 Frumkin 单稳桥，以及一个非弱可逆网络，其正平衡态所在的相容类内有一条趋于零的正轨迹 |
| `M1-B1` | `Papers/DeficiencyTheory` | 8 | Feinberg 亏零与亏一定理：无弱可逆时不存在正平衡与正周期轨道；正相容类内的存在唯一性；局部渐近稳定性；至多一个与弱可逆唯一性陈述 |
| `M1-B2` | `Papers/ComplexBalancedGAC` | 4 | 复平衡全局吸引子定理：单连接类（Anderson 2011）、Wiuf（2026）主定理与局部排边界、以及一般复平衡情形 |
| `M1-GAC-Conjecture` | `Conjectures/ComplexBalancedGAC.lean` | 1 | 有限质量作用网络上全局吸引子猜想的正式陈述，经适配器消解。本已证条目的独立语义审查记录待核定，见 [`AI-POLICY.md`](../../AI-POLICY.zh-CN.md) |
| `M1-GAC-Comparator` | `ComparatorChallenges/ComplexBalancedGAC.lean` | 1 | 同一断言的最小导入自包含接口，不依赖 `ChemPaperLib` |
| `CMP-GaleNikaidoInjectivity` | `ComparatorChallenges/GaleNikaidoInjectivity.lean` | — | `statement_audited`。速率常数严格为正时，若质量作用速度场的 Jacobian 在正卦限的每一点上都是 P-矩阵，则该场在正卦限上单射；2 条已审陈述 |
| `M4-W1-ArrheniusLaw` | `Kinetics/ArrheniusLaw.lean` | 15 | Arrhenius 速率定律：单调性、曲率拐点与双温度反转 |
| `M4-W3-CollisionTheory` | `Kinetics/CollisionTheory.lean` | 15 | 硬球碰撞的折合质量与平均相对速率、碰撞频率作为按密度与速率缩放的流量，以及带立体因子（受截面约束）的阈值速率系数 |

*假设。* 有限网络上的质量作用动力学与正常数速率；经典反应图约定要求 `HasDistinctComplexes`，因为核心允许不同顶点标签具有相同复合物向量。三个 GAC 陈述的假设集不同：一般定理只假设正速率、正复平衡见证与正初态，弱可逆与 persistence 在证明内部导出；Wiuf 定理把 siphon 与 diamond 条件作为前提；局部排边界则假设带正状态的全局前向解及补集上的极限。

*开放。* 弱可逆质量作用范围之外的持久性；非质量作用速率律的全局稳定性；锐利的多稳态与 Hopf 阈值。

### `SpectroscopyAndPhotochemistry` —— 3 个条目，66 条定理


| 条目 | 模块 | 定理 | 内容 |
|---|---|---|---|
| `M3-SelectionRules` | `SpectroscopyAndPhotochemistry/SelectionRules.lean` | 30 | 含中心对合的群上的互斥定则：红外算符与反演反对易、拉曼算符与之对易，因此**同一对反演本征态**上的两个跃迁矩阵元不能同时非零；Morse 振子有限束缚能级与 Birge–Sponer 解离求和 |
| `M3-Photophysics` | `SpectroscopyAndPhotochemistry/Photophysics.lean` | 21 | Jablonski 量子产率守恒与 Stern–Volmer 猝灭；单一阻尼相干给出的 Lorentz 线型及 $\mathrm{FWHM} = 2/T_2$；弱激发 Bloch 稳态吸收与色散 |
| `M4-W2-RotationalSpectrum` | `SpectroscopyAndPhotochemistry/RotationalSpectrum.lean` | 15 | 刚性转子的转动能级、等间距谱线位置与恒定间距，以及带峰值转动量子数、单调上升再下降的热强度包络 |

*假设。* 选择定则是表示论式的、刻意抽象：特征 $\ne 2$ 的域上带中心对合的群线性作用，配以可能退化或非对称的群不变双线性型。混合宇称态被明确排除——文档字符串给出了反例——因此定理针对反演本征态。Morse 模型要求正谐振频率与小于 1 的非谐性才能保证基态束缚。光物理假设激发态布居稳态、辐射衰减一阶、非辐射与猝灭速率非负、无激基缔合物、单一均匀 $T_2$ 且无多普勒与仪器展宽，Bloch 部分采用旋转波近似。

*开放。* 振动进展与 Franck–Condon 因子；非均匀展宽；光化学产物通道。

---

## 化学分支与计算

### `OrganicAndInorganic` —— 3 个条目，39 条定理

| 条目 | 模块 | 定理 | 内容 |
|---|---|---|---|
| `M3-AromaticityAndPericyclic` | `OrganicAndInorganic/AromaticityAndPericyclic.lean` | 10 | 轮烯的 Hückel $4n+2$ 芳香性规则与 Woodward–Hoffmann 电环化选择定则 |
| `M3-CoordinationChemistry` | `OrganicAndInorganic/CoordinationChemistry.lean` | 14 | 八面体与四面体晶体场分裂、高自旋填充、自旋交叉与 18 电子规则 |
| `M4-W2-HammettEquation` | `OrganicAndInorganic/HammettEquation.lean` | 15 | Hammett 取代基常数与速率比之间的线性自由能关系、它与活化自由能差关系的等价及能垒降低的符号判据，以及由参考平衡常数比定义取代基常数的性质（符号判据、对换反号与对数差分解） |

*假设。* 轮烯环平面且刚性，电子独立，最近邻耦合均匀，无 Jahn–Teller 畸变；闭式 Hückel 谱是模型数据，采用化学惯例 $\beta < 0$，每个空间轨道容纳两个电子，简并本身不选定某个多电子组态。电环化分析假设端基 $p_z$ 轴平行、同旋 $C_2$ 轴位于分子平面内、异旋镜面与之垂直，且这些对称操作都平分成键或断键的键；正端基重叠定义成键，热反应取 HOMO，光化学情形把一电子提升到下一轨道。晶体场：理想场把五个 $d$ 轨道劈裂为**三重简并与二重简并的两组轨道**；八面体与四面体分裂参量相互独立；壳层至多容纳十个电子，同一简并组内电子先占据不同轨道再配对，任一种自旋构型下每对电子的配对代价相同。18 电子计数采用每个配体提供两个电子、金属贡献其 $d$ 电子的模型。

*开放。* 簇合物的 Wade–Mingos 骨架电子计数、超出 Hammett 系列的线性自由能关系与超分子主客体等温式不在本套件覆盖范围内。

### `AnalyticalChemistry` —— 5 个条目，78 条定理


| 条目 | 模块 | 定理 | 内容 |
|---|---|---|---|
| `M3-AcidBase` | `AnalyticalChemistry/AcidBase.lean` | 18 | 完整电荷平衡下的单元酸平衡与单调滴定曲线；酸对模型的 Van Slyke 缓冲容量在 $\mathrm{pH} = \mathrm{p}K_a$ 取唯一最大值。完整水溶液容量为正，但在该点的导数一般不取零，且两端发散 |
| `M3-BeerLambert` | `AnalyticalChemistry/BeerLambert.lean` | 12 | 多组分吸光度可加性、浓度反演满秩可辨识性、算子范数扰动界、最小二乘标定的 Gauss–Markov 最优性 |
| `M3-Chromatography` | `AnalyticalChemistry/Chromatography.lean` | 18 | van Deemter 板高在 $u_{\mathrm{opt}} = \sqrt{B/C}$ 取唯一最小 $A + 2\sqrt{BC}$；Purnell 分辨率的单调性 |
| `M4-W1-SolubilityProductPrecipitation` | `AnalyticalChemistry/SolubilityProductPrecipitation.lean` | 15 | 溶度积平衡、同离子凸性与选择性沉淀判据 |
| `M4-W3-UncertaintyPropagation` | `AnalyticalChemistry/UncertaintyPropagation.lean` | 15 | 一阶不确定度传播：导出方差为偏导平方项之和、对输入不确定度单调，以及乘积与商形式的相对误差 |

*假设。* 浓度代表固定标准尺度下理想稀溶液中的活度；分析酸浓度在 pH 变化时保持不变，因此不建模滴定剂稀释，电荷平衡含自由氢离子。Beer–Lambert 假设无相互作用、无荧光、无散射，光程严格为正。色谱假设 $A \ge 0$、$B, C > 0$、$u > 0$。

*开放。* IUPAC 检出限界；线性模型之外的化学计量学误差传播。

### `Biochemistry` —— 5 个条目，74 条定理


| 条目 | 模块 | 定理 | 内容 |
|---|---|---|---|
| `M2-FluxCone` | `Biochemistry/FluxCone.lean` | 10 | 尖不可逆稳态通量锥、支撑极小基本通量模式、正缩放下的唯一性、与极射线等价、锥张成分解、可逆拆分 |
| `M2-FBA` | `Biochemistry/FBA.lean` | 10 | 有界稳态通量多面体的紧性、原问题可达、弱强 LP 对偶、互补松弛、守恒代谢池不变量与物种上界 |
| `M3-QSSA` | `Biochemistry/QSSA.lean` | 24 | Michaelis–Menten 守恒与 Segel–Slemrod 非渐近误差界：以复合物浓度相对准稳态曲线 $c = c_{\mathrm{QSS}}(s)$ 的偏差（该曲线上复合物生成速率为零）为对象，用区间比较估计界定瞬态与强制分量，不取奇异极限 |
| `M4-W1-HaldaneRelationReversibleKinetics` | `Biochemistry/HaldaneRelationReversibleKinetics.lean` | 15 | 可逆酶动力学、细致平衡与 Haldane 关系 |
| `M4-W3-TwoStateProteinFolding` | `Biochemistry/TwoStateProteinFolding.lean` | 15 | 两态折叠：由平衡常数给出折叠分数，随折叠自由能与变性剂递减且中点在自由能为零处，van 't Hoff 斜率等于量热焓 |

*假设。* 稳态通量分析假设固定化学计量矩阵与有限通量界；不可逆性正是通量锥为尖的条件，热力学环路律过滤仍是开放项。QSSA 带显式速率与初值正性，不假设小参数。

*开放。* 代谢控制分析的求和与连接定理；通量模式的热力学环路律过滤。

### `NuclearAndRadiochemistry` —— 3 个条目，56 条定理


| 条目 | 模块 | 定理 | 内容 |
|---|---|---|---|
| `M3-DecayChains` | `NuclearAndRadiochemistry/DecayChains.lean` | 23 | 母体、一个放射性子体与稳定终端子体的显式 Bateman 解（异速率与等速率两种情形）、非负性、串级链总核素守恒、子体峰值与活度比、暂态与长期平衡极限 |
| `M3-IsotopeAndStability` | `NuclearAndRadiochemistry/IsotopeAndStability.lean` | 18 | Bethe–Weizsäcker 同量异位质量作为 $Z$ 的严格凸二次型与唯一最稳电荷；Rayleigh 分馏 $R/R_0 = f^{\alpha-1}$ 及由符号决定的单调性；谐振零点动力学同位素效应 $k_H/k_D > 1$ 及高温极限 $\omega_H/\omega_D$ |
| `M4-W2-RadiocarbonDating` | `NuclearAndRadiochemistry/RadiocarbonDating.lean` | 15 | 放射性碳活度的衰减、年龄由平均寿命乘活度比对数给出（含半衰期特例）、破坏单射性的校正曲线平台，以及年龄不确定度的线性传播 |

*假设。* 每次衰变为一阶、常数正速率，且恰好产生一个下一物种核；链封闭，无活化或外部源。质量公式为省略对能项的平滑球形液滴；唯一性陈述对实数 $Z$ 量化，配套的整数结果把整数极小定位在该电荷的取下整或上取整，因此相邻整数可能并列。Rayleigh 分馏假设瞬时平衡与常数正分馏因子。KIE 使用含零点能的完整单模谐振配分函数，旁观模式相消。

*开放。* 分支衰变网络；对能与壳修正；非谐振反应坐标模型。

### `ComputationalChemistry` —— 3 个条目，35 条定理


| 条目 | 模块 | 定理 | 内容 |
|---|---|---|---|
| `M3-Equivariance` | `ComputationalChemistry/Equivariance.lean` | 7 | 对平移与 $O(3)$ 不变的势能面，保守力场 $O(3)$ 等变，且净力 $\sum_i F_i = 0$、净力矩 $\sum_i r_i \times F_i = 0$ |
| `M3-MolecularDynamics` | `ComputationalChemistry/MolecularDynamics.lean` | 13 | Velocity Verlet 的 kick–drift–kick 分解：精确时间可逆、辛性 $D\Phi^\top J D\Phi = J$、Jacobian 行列式为 1（Liouville 保体积），以及在谐振子且步长满足 $h^2 k < 4m$ 时的守恒影子能量与全时能量误差界 |
| `M4-W2-ConformationalAveraging` | `ComputationalChemistry/ConformationalAveraging.lean` | 15 | 正且归一的 Boltzmann 构象权重、系综平均与配分函数的界、自由能界及均匀能量平移下的加性规律，以及高能构象贡献的衰减 |

*假设。* 等变性要求势能面可微且对整个欧氏群不变。分子动力学采用标准可分 Hamilton 量与逐粒子质量的正性结构；辛性陈述针对映射，而不是有限网格上的数值轨迹。

*开放。* 嵌套基组交错（Hylleraas–Undheim–MacDonald）与变分单调性；PES 驻点 Hessian 指标与鞍点下降锥。

---

## 材料、界面与应用化学

### `SurfaceAndCatalysis` —— 4 个条目，46 条定理


| 条目 | 模块 | 定理 | 内容 |
|---|---|---|---|
| `M1-Simplex` | `SurfaceAndCatalysis/Simplex.lean` | 5 | 正卦限与闭/开单纯形坐标等价；位点守恒恒等式 $\sum_i \theta_i + \theta_* = 1$ |
| `M1-A2` | `Papers/FrumkinMultistationarity` | 11 | 非质量作用 Frumkin/Temkin 侧向相互作用网络：单稳刻画、全局收敛、两中间体 Jacobian 推导、循环亲和 $\log 9 + \eta$、单稳阈值 $a \le 4$、$a > 4$ 时存在恰好三个稳态的窗口（两个稳定结点夹一个鞍点，窗口两端为非退化鞍结分岔）、以及 $a = 6, \eta = 0$ 的显式见证 |
| `M4-W1-LangmuirIsotherm` | `SurfaceAndCatalysis/LangmuirIsotherm.lean` | 15 | Langmuir 等温线及其凹性、Lineweaver–Burk 线性化与容量回收 |
| `M4-W3-CompetitiveLangmuir` | `SurfaceAndCatalysis/CompetitiveLangmuir.lean` | 15 | 双组分竞争 Langmuir 吸附：由位点平衡给出覆盖度，各组分覆盖度随自身压力单调增、随竞争物递减，分离选择性以 Henry 比值表示 |

*假设。* 对称相互作用矩阵下的平均场侧向相互作用；位点守恒精确成立，所以状态空间是单纯形而非正卦限。三稳态窗口是关于折叠函数的区间陈述，中间支为鞍点、外侧两支为稳定结点，即**双稳**而非三稳，且不是数值近似。收敛结论针对稳态电流，不是沿每一条轨迹恒定的量。

*开放。* 带空间关联的超越平均场相互作用；Langmuir/Frumkin/Temkin 等温式的独立推导；标度关系下的 Sabatier 火山界。

### `Electrochemistry` —— 8 个条目，327 条定理


| 条目 | 模块 | 定理 | 内容 |
|---|---|---|---|
| `M1-ButlerVolmer` | `Electrochemistry/ButlerVolmer.lean` | 4 | 电位耦合的基元电子转移速率、正性、热力学比值恒等式 |
| `M3-Marcus` | `Electrochemistry/Marcus.lean` | 25 | 等力常数的透热（diabatic）自由能抛物线、重组能 $\lambda$、交叉点势垒 $\Delta G^\ddagger = \frac{(\lambda + \Delta G^\circ)^2}{4\lambda}$、反转区单调性与交叉关系（Marcus, Rev. Mod. Phys. 65 (1993) 599–610） |
| `M1-A1` | `Papers/ElectrocatalysisHER_OER` | 8 | Volmer–Heyrovsky–Tafel 与四步 OER 表面网络：二维到一维归约、唯一 NESS 与指数收敛；在非零过电位且参数组热力学一致时，电流非零、熵产生为正；零电流非 Wegscheider 反例；HER 极化严格单调；OER 依转移系数是否落在 $[0,1]$ 表现为单调或负微分电导 |
| `M4-A4` | `Papers/ElectrocatalysisScalingWall` | 21 | 四电子 OER/ORR 循环的热力学标度墙：线性标度关系与循环闭合固定两组不相交步骤能之和，两组均值中的较大值给出最高步骤自由能的下界、进而界定理论过电位，且有显式参数族取到该界；标度墙在临界标度截距处恰好消失 |
| `CMP-NernstPlanckEquilibrium` | `ComparatorChallenges/NernstPlanckEquilibrium.lean` | — | `statement_audited`。在一维电池中，单一物种的零通量微分方程推出 Boltzmann 浓度分布 $c(x) = c(0)\,e^{-\kappa z(\phi(x)-\phi(0))}$；2 个已审声明，一个一般命题与一个见证 |
| `M4-W1-NernstEquation` | `Electrochemistry/NernstEquation.lean` | 15 | Nernst 方程、与平衡常数的关系，以及 Gibbs 能的温度–压力系数 |
| `M4-W3-TafelKinetics` | `Electrochemistry/TafelKinetics.lean` | 15 | 电极动力学的 Tafel 渐近：净阳极电流为正缩放的电流且反向支可忽略、Tafel 对数仿射且斜率由传递系数决定，以及 Tafel 线的常数十倍频平移 |
| `Electrochemistry-TafelIdentifiability` | `Electrochemistry/TafelIdentifiability/` | 239 | Tafel 斜率的机理非唯一性：局部 Tafel 斜率等于十进电压除以表观传递系数，五类动力学模型的显式假设台账、破坏可辨识性的可观测量与证据界，并附中英双语综述 |

*假设。* Marcus 使用零电子耦合的透热近似、公共正力常数与算术平均重组能；交叉关系另需几何平均前因子。HER 假设内向通量条件与位点守恒；非零电流结论另需 $\eta \ne 0$ 与 `p.ThermodynamicallyConsistent`。OER 假设四步循环上正速率常数，单调性二分由转移系数 $\alpha_i$ 控制。标度墙套件假设平衡电位 $U$ 下的四电子循环满足线性关系 $\Delta G_{\mathrm{OOH}} = \Delta G_{\mathrm{OH}} + c$；其结论给出最高步骤自由能与理论过电位，并有参数族取到过电位下界。

*开放。* 由电化学势相等推导 Nernst 平衡电位；Tafel 渐近与交换电流扩展；标度关系下的多中间体过电位界。

### `MaterialsAndSolidState` —— 3 个条目，40 条定理

| 条目 | 模块 | 定理 | 内容 |
|---|---|---|---|
| `M3-Crystallography` | `MaterialsAndSolidState/Crystallography.lean` | 9 | 倒易格的双正交性、Laue 条件与 Bragg 衍射几何 |
| `M3-BandTheory` | `MaterialsAndSolidState/BandTheory.lean` | 16 | 一维紧束缚色散、群速度、有效质量与 SSH Peierls 能隙 |
| `M4-W2-CrystalPacking` | `MaterialsAndSolidState/CrystalPacking.lean` | 15 | 简单立方、体心立方与面心立方结构由接触条件给出的原子堆积分数，以及严格序 简单立方 < 体心立方 < 面心立方 < 1 |

*假设。* 实矩阵的三行是周期格点在笛卡尔坐标下的三个原胞基矢；物理原胞行列式非零，体积取有向体积；倒易基采用物理学惯例，含 $2\pi$ 因子；Miller 指数与直接格点坐标为整数；面间距使用 $\mathbb{R}^3$ 上的欧氏范数。Bragg 关系描述正波长、正面间距、正级次的几何衍射，不涉及结构因子、原子形状因子、吸收、超晶格、非周期结构与空间群手性。链上每个格点一个轨道，最近邻跃迁为实数，无相互作用与自旋–轨道耦合；单原子链的晶格常数与跃迁均为正，群速度与有效质量在曲率非零处分别取 $E'/\hbar$ 与 $\hbar^2/E''$。SSH 链每原胞两个格点，跃迁交替取实数，二聚化独立于晶格能量学给定；其直接带隙在同一波矢上比较两支能量。

*开放。* 带公切线证书的凸包相稳定性，以及 Fick 与 Nernst–Planck 输运不在本套件覆盖范围内。

---

### `PolymerAndSoftMatter` —— 6 个条目，68 条定理


| 条目 | 模块 | 定理 | 内容 |
|---|---|---|---|
| `M3-StepGrowth` | `PolymerAndSoftMatter/StepGrowth.lean` | 22 | Carothers 关系、Schulz–Flory 分布与分散度 $Đ = 1 + p$、Flory–Stockmayer 凝胶阈值 $p_c = 1/(f-1)$ 与重均聚合度发散、树状簇支化模型 |
| `M3-FloryHuggins` | `PolymerAndSoftMatter/FloryHuggins.lean` | 16 | 不可压缩二元格点混合自由能、旋节线、$N \ge 1$ 时唯一临界会溶点 $(\phi_c, \chi_c)$ |
| `CMP-FloryHugginsSpinodal` | `ComparatorChallenges/FloryHugginsSpinodal.lean` | — | `statement_audited`。多组分 Flory–Huggins 旋节线判据：在单形上驻值且 Hessian 在其切空间上正定，是严格局部极小的充分条件；2 条已审陈述 |
| `CONJ-SquareLatticeSAW` | `Conjectures/SquareLatticeSAW.lean` | — | `statement_audited`。方晶格自回避行走的 Nienhuis 标度猜想，以实指数与强渐近形式陈述，另附 $n = 0, 1, 2$ 处行走计数的三条健全性引理；4 个已审声明 |
| `M4-W1-StokesEinstein` | `PolymerAndSoftMatter/StokesEinstein.lean` | 15 | Einstein 关系、Stokes–Einstein 扩散系数与三维均方位移 |
| `M4-W2-SedimentationEquilibrium` | `PolymerAndSoftMatter/SedimentationEquilibrium.lean` | 15 | 沉降平衡的气压式浓度分布及其标高对浮质量与温度的依赖、平衡时漂移–扩散净通量为零，以及离散自由能极小的刻画 |

*假设。* 理想逐步增长，转化率 $p$，初始官能团比 $r$；支化模型描述凝胶点以下的树状簇，因此凝胶后连通性不在其范围内。Flory–Huggins 假设不可压缩格点，每个溶剂分子占一位、每条链占 $N$ 位，求导时 $\chi$ 固定。

*开放。* 自由连接链统计与 Langevin 力-伸长单调性；自组装与胶束化。

### `ChemicalEngineering` —— 5 个条目，77 条定理


| 条目 | 模块 | 定理 | 内容 |
|---|---|---|---|
| `M3-Reactors` | `ChemicalEngineering/Reactors.lean` | 14 | 严格递增正速率律下 PFR 相对 CSTR 的停留时间占优、$N$-CSTR 级联单调逼近、一阶串联釜；Semenov 稳态与 Frank-Kamenetskii 临界相切 $\psi_c = 1/e$ |
| `M3-Transport` | `ChemicalEngineering/Transport.lean` | 12 | 平板 $(\tanh\phi)/\phi$ 与球形几何的 Thiele 模数与内有效因子：界、严格递减、小/大模数渐近 |
| `M3-Separations` | `ChemicalEngineering/Separations.lean` | 21 | 全回流下 Fenske 最小理论板数、有限板数 Kremser 吸收回收率、原子经济性与 E-因子物料效率界 |
| `M4-W1-HeatExchangerLMTD` | `ChemicalEngineering/HeatExchangerLMTD.lean` | 15 | 对数平均温差上下界、单调性与换热面积恒等式 |
| `M4-W3-HagenPoiseuille` | `ChemicalEngineering/HagenPoiseuille.lean` | 15 | 抛物型 Hagen–Poiseuille 速度剖面（无滑移壁面下径向 ODE 的唯一解）、流量对半径的四次依赖、平均速度与壁面剪切 |

*假设。* 反应器假设体积流量恒定、无压降与温梯、理想平推流或完全混合，且操作区间内消耗速率正、严格递增。Semenov 模型采用集总热容、单一零级 Arrhenius 热源、线性 Newton 冷却，并仅在指数项上做 Frank-Kamenetskii 线性化。输运假设等温一阶反应、常数扩散系数、Fick 准稳态扩散、无外传质阻力、Thiele 模数严格为正。分离假设理想级与恒定摩尔流；Fenske 另需恒定相对挥发度 $\alpha > 1$ 与全回流；Kremser 使用有限正吸收因子 $A = L/(mV)$、稀溶质、线性平衡关系与无溶质入口溶剂（或以入口平衡为基准的浓度）。

*开放。* 集总 Semenov 模型之外的非等温反应器稳定性；瞬态与多维输运；级效率修正。

---

### `EnvironmentalAndGeochemistry` —— 3 个条目，59 条定理


| 条目 | 模块 | 定理 | 内容 |
|---|---|---|---|
| `M3-AquaticAndPourbaix` | `EnvironmentalAndGeochemistry/AquaticAndPourbaix.lean` | 21 | Pourbaix 优势域为仿射半空间之交及其连续性与重叠结构、具有共同 Nernst 斜率的水稳定窗口、碳酸盐 Bjerrum 物种单纯形与碱度守恒及 Revelle 缓冲因子 |
| `M3-AtmosphericAndBoxModels` | `EnvironmentalAndGeochemistry/AtmosphericAndBoxModels.lean` | 23 | Leighton $\mathrm{NO}_x$–$\mathrm{O}_3$ 光稳态、Chapman 臭氧平衡的精确二次式与平方根近似及忽略判据、开放线性 Metzler 箱室模型的唯一稳态与停留时间恒等式 $\tau = \mathbf{1}^\top M^*/F_{\mathrm{in}}$ |
| `M4-W2-IsotopeMixing` | `EnvironmentalAndGeochemistry/IsotopeMixing.lean` | 15 | δ 记号同位素比值作为仿射映射、守恒总量的两端元质量平衡、混合物的精确同位素组成，以及由实测 δ 反推混合分数 |

*假设。* Pourbaix 坐标为 $(E_h, \mathrm{pH})$；固定氧化态与配位态时每个物种的自由能为仿射函数，平衡取有限物种族上的全局最小值，忽略动力学亚稳性，因此优势域可能为空或无界。单位活度下氢与氧边界共享斜率 $-RT\ln 10/F$。碳酸盐系统封闭、稀溶液、活度系数为 1、解离常数正。大气模型采用稳态光化学平衡、理想气体、均匀温度与光解速率、忽略输运；Leighton 平衡吸收 $\mathrm{O} + \mathrm{NO}_2 \to \mathrm{NO} + \mathrm{O}_2$ 支路。箱室模型良好混合、源非负恒定、一阶交换与流出、系数时不变、无化学转化，且每个隔室都能到达流出。

*开放。* 动力学（亚稳）优势区与钝化；多相与输运耦合的大气化学。

