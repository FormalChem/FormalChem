# FormalChem 前提账目

*本页为英文页的中文镜像，条目一一对应；英文页为准。*


本页记录 `FormalChem` 中每一个承载前提的结构体：它假设了什么、其所属模块登记了哪些声明、该假设在多大范围内成立、以及被违反时哪些结论失效。覆盖 20 个域、`FormalChem` **308 个模块中 82 个声明了前提结构体的模块里的 102 个领域语义结构体**（登记于 `catalog/premise_structures.yaml`；781 个字段：699 个本地显式字段 + 82 个继承自上游 `Chemlib/Foundations/Premises.lean` 共享前提底座的字段），全部 **102/102（100.0%）** 具备同文件公开零参数可满足性见证，全部 **308/308（100.0%）** 个库模块均配备 `## Physical Scope` 模块文档串小节（其中全部 **82/82** 个含前提模块满足五点式门禁）。

域目录回答"每个域证了什么"；本页回答"这些结论在什么前提下成立、这些前提有多强"。两页互相链接，不互相复制。

阅读约定：每条记录以结构体的完整限定名为主键。`行` 为记录基线下源码中的声明行号。`字段` 统计结构体 `where` 块内声明的显式字段；经 `extends` 继承的字段属于父结构，不在子结构处重复计数。`同模块登记声明` 引用 `formalization.yaml` 中同一模块登记的声明，并给出该模块的声明总数：其中模型级定理在自己的类型签名中承载其前提，既可以是显式接收该模块的前提结构体（如 `BETIsothermModel`），也可以像 `ChemicalEngineering/HenryLaw.pressure_eq_henry_mul_activity` 那样直接把正性与平衡假设逐条列在签名里，而同模块的辅助恒等式与基础定义可以不依赖这些前提陈述。

> 英文版：[`../ASSUMPTION_LEDGER.md`](../ASSUMPTION_LEDGER.md)；本页为全中文镜像，与英文版逐节、逐域、逐条目一致。

配套阅读：域目录 [`domains/README.md`](domains/README.md) 回答“每个域证明了什么”；本页回答“这些结论在何种前提下成立、前提有多强”。定理索引见 [`../PROOFS.md`](../PROOFS.md)，机器可读登记见 [`../../formalization.yaml`](../../formalization.yaml)。

## 1. 总览与方法

### 1.1 零物理公理的写法

`FormalChem` 不把任何物理定律作为公理。全库执行三条规则：

1. **符号参数即记录字段。** 参数以字段形式引入，并同时携带关于它的全部已知信息：多数是正性（`0 < T`），偶尔是符号、区间或归一化条件。
2. **每条可证伪的近似都写在类型里。** 物理近似必须是具名字段或具名 `Prop`。公式不得把假设藏进 `def`；读者必须能从承载它的结构体中看到该近似。
3. **常数之间的数值恒等式只陈述一次。** 物理常数之间的关系只写在 `Chemlib/Foundations/Units.lean`，模型模块不再重复断言。

写法沿用 Seiberg–Witten 形式化（`mrdouglasny/seiberg-witten`）的分析假设纪律：分析假设逐条命名，每条定理由显式的一组假设证出。本仓采纳的是方法而非代码，下列条目全部按仓库自身的限定名重建。

由此有两点阅读上的后果。其一，库中每条定理都是条件性的，结论不会超出前提。其二，前提可以在不重新证明任何结论的情况下审计，因为一条定理的前提集合恰是它所量化的假设结构体，加上陈述中显式列出的正性旁条件。

### 1.2 常数的两种记录

常数以两种形态出现，账目把二者分开：

| 记录形态 | 位置 | 内容 | 作用 |
|---|---|---|---|
| 符号参数记录 | `Foundations/Premises.lean`（共享前提底座，已启用） | `PositiveTemperature`（`T`、`T_pos`）、`GasConstant`（`R`、`R_pos`）、`BoltzmannConstant`（`kB`、`kB_pos`）、`FaradayConstant`（`F`、`F_pos`）、`PlanckConstant`（`h`、`h_pos`），以及组合记录 `ThermalState extends PositiveTemperature, GasConstant` | 只声明该符号为正实数；不携带量纲与数值 |
| 量纲常数 | `Foundations/Units.lean`（既有） | `Dimension`、`Quantity d`、`gasConstant`、`boltzmannConstant`、`faradayConstant`、`planckConstant`，以及它们的取值恒等式与正性定理 | 定义量纲、数值与常数之间的恒等式 |
| 单位–前提桥接 | `Chemlib/Foundations/Units.lean`（上游，已启用） | `gasConstantOfUnits`、`boltzmannConstantOfUnits`、`faradayConstantOfUnits`、`planckConstantOfUnits`、`thermalStateOf`、`thermalStateOfQuantity` 及 SI 恒等式与量纲定理 | 在不改动既有定理签名的前提下，以 2019 SI 精确值实例化符号前提记录 |

共享底座刻意**不**使用 `Quantity`：把继承字段计入后，781 个字段（699 个本地显式字段 + 82 个共享前提底座继承字段）中有 205 个的类型就是 `ℝ`（164 个本地字段 + 41 个经共享底座继承的字段），改动它们会改变每一条提及该字段的定理陈述。两种记录之间的一致性已由 `Chemlib/Foundations/Units.lean` 与 `FormalChem/Foundations/DimensionalChains.lean` 在代码中机械桥接，并在账目（§4 域表的 `继承` 列、§6 迁移登记表的 `底座` 列）中记录。

### 1.3 互操作参考：`leanprover-community/physlib`

`physlib` 只作为**互操作参考，不作为构建依赖**。`Chemlib/Foundations/Units.lean` 自足；引入外部库会让 308 个模块耦合到外部发布节奏与实例解析行为上。命名对应关系（量纲名、常数名、正性引理名）记录在适用条件文字中，使未来的对齐只是机械改名，而不是重新推导。

### 1.4 实验证伪接口

物理模型模块中不硬编码任何数值有效区间或标定容差。每个第 2 层条目改为记录**无量纲有效区间**（若模型自身的前提给出），并标注有量纲或结构性的区间为待标定。通用的实验证伪接口已在 `FormalChem/Composition/ExperimentalFalsification.lean`（`DeviationBound`、`MonotoneWindow`、`AntitoneWindow`）中实现，满足三条结构条件：

1. 偏差谓词为逐点条件——`DeviationBound δ y f := |y − f| ≤ δ`——观测值落在扩大后的端点包络之外时，排除在 `Set.Icc lo hi` 上存在任意参数 `p` 同时满足 `assumptions p ∧ DeviationBound δ y (f p)`；
2. 区间非空（`lo ≤ hi`）与 `δ ≥ 0` 均为携带证明的字段，不接受裸端点；通用结构 `MonotoneWindow` 与 `AntitoneWindow` 提供前向包络（`forward`）、证伪（`falsification`）以及连续可实现性（`realizable_of_continuous`，在连续且假设于整个 `Set.Icc lo hi` 上成立的条件下）定理，其中前向包络与证伪定理已为 Arrhenius、Nernst、Langmuir 与 Henry 模型实例化；
3. 第 1 层的正性与守恒前提不参与任何偏差界。

由于具体参考数据集仍保存在本仓之外，`ExperimentalFalsification.lean` 只陈述区间假设、端点包络与证伪之间的精确逻辑联系。下表中的 `有效区间` 列仍是该接口的输入清单，而不是与实验数值符合的断言。

### 1.5 抽取协议与可复现性

账目由对 `FormalChem/**/*.lean` 的只读扫描产生，扫描前剥离注释：

1. 结构体名称以 `Assumptions`、`Hypotheses`、`Premise` 或 `Regularity` 结尾者计为承载前提的结构体；
2. 其 `where` 块为缩进深于 `structure` 关键字、直到首个缩进不大于该关键字的非空行为止的行集合；
3. 显式字段是块内最小缩进处、其顶层 `:` 把名称（可带绑定组）与类型分开的行；经 `extends` 继承的字段不计；
4. 追踪命名空间，使嵌套结构体获得完整限定名。

该协议复现 **82 个模块中的 102 个结构体、781 个字段（699 个本地显式字段 + 82 个共享前提底座继承字段）**，各域合计见 §2。另做两项一致性校验。第一，对 18 个继承共享前提底座的结构体，其本地字段数与继承字段数之和与该结构体记录的字段数逐一相等，全库合计核对为 699 个本地字段 + 82 个继承字段 = 781。第二，28 个 `extends` 声明（18 个继承自 `Chemlib/Foundations/Premises.lean`，10 个继承自本地或上游库内记录）是唯一在子结构体处计数的情形；其余 74 个非继承结构体完全按其自身 `where` 块计数。781 个字段中（含 `Chemlib/Foundations/Premises.lean` 的 82 个继承字段），**195（25.0%）为形如 `0 < x` 的正性字段**（154 个本地字段加上 41 个继承正性字段），5 个为求和归一化字段（`∑ xᵢ = 1` 或其加权形式），22 个为正则性或正定性字段（`Continuous`、`ContDiff`、`Differentiable`、`Measurable`、`Integrable`、`Lipschitz`、凸性、`PosDef`、`IsHermitian`、`Orthonormal`、`LinearIndependent` 等），**205（26.2%）的类型为 `ℝ`**（164 个本地字段 + 41 个共享前提底座继承字段）。上述分类按字段类型的首个谓词计，各分类之间不互斥。

## 2. 全仓汇总


<!-- generated:ledger-summary:begin -->
| 域 | 结构体 | 模块 | 本地字段 | 继承字段 | data | prop | 共享底座迁移 | 有见证的结构体 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `AnalyticalChemistry` | 6 | 6 | 26 | 6 | 2 | 4 | 1 | 6/6 |
| `Biochemistry` | 1 | 1 | 20 | 2 | 1 | 0 | 1 | 1/1 |
| `ChemicalEngineering` | 8 | 8 | 86 | 6 | 8 | 0 | 2 | 8/8 |
| `Composition` | 2 | 2 | 16 | 0 | 1 | 1 | 0 | 2/2 |
| `ComputationalChemistry` | 12 | 12 | 55 | 8 | 8 | 4 | 1 | 12/12 |
| `Dynamics` | 6 | 3 | 30 | 0 | 5 | 1 | 0 | 6/6 |
| `Electrochemistry` | 7 | 6 | 43 | 24 | 5 | 2 | 4 | 7/7 |
| `EnvironmentalAndGeochemistry` | 5 | 5 | 62 | 8 | 2 | 3 | 2 | 5/5 |
| `Foundations` | 1 | 1 | 3 | 0 | 0 | 1 | 0 | 1/1 |
| `Kinetics` | 1 | 1 | 12 | 0 | 1 | 0 | 0 | 1/1 |
| `MaterialsAndSolidState` | 1 | 1 | 4 | 0 | 0 | 1 | 0 | 1/1 |
| `NuclearAndRadiochemistry` | 9 | 7 | 84 | 0 | 7 | 2 | 0 | 9/9 |
| `OrganicAndInorganic` | 5 | 5 | 20 | 0 | 1 | 4 | 0 | 5/5 |
| `PolymerAndSoftMatter` | 9 | 6 | 48 | 14 | 9 | 0 | 3 | 9/9 |
| `QuantumChemistry` | 6 | 4 | 48 | 0 | 5 | 1 | 0 | 6/6 |
| `SpectroscopyAndPhotochemistry` | 9 | 3 | 51 | 2 | 9 | 0 | 1 | 9/9 |
| `StatisticalMechanics` | 5 | 3 | 49 | 4 | 4 | 1 | 1 | 5/5 |
| `Structure` | 4 | 3 | 6 | 0 | 1 | 3 | 0 | 4/4 |
| `SurfaceAndCatalysis` | 4 | 4 | 31 | 8 | 3 | 1 | 2 | 4/4 |
| `Thermodynamics` | 1 | 1 | 5 | 0 | 0 | 1 | 0 | 1/1 |
| **合计** | **102** | **82** | **699** | **82** | **72** | **30** | **18** | **102/102** |
<!-- generated:ledger-summary:end -->

合计：**102 个结构体 / 82 个模块 / 781 个字段（699 个本地显式字段 + 82 个共享前提底座继承字段）**，其中数据型（`Type`）72 个、命题型（`: Prop`）30 个；28 个结构体使用 `extends`，其中 **18 个**继承共享前提底座 `Chemlib/Foundations/Premises.lean`（其余 10 个仅继承本地或上游库内记录）。本地字段共 **699** 个，另有 **82** 个字段经共享前提底座继承；`本地 + 继承 = 781`。共享前提层提供六个基类——`PositiveTemperature`（`T`、`T_pos`）、`GasConstant`（`R`、`R_pos`）、`BoltzmannConstant`（`kB`、`kB_pos`）、`FaradayConstant`（`F`、`F_pos`）、`PlanckConstant`（`h`、`h_pos`）与组合记录 `ThermalState extends PositiveTemperature, GasConstant`——各自附带无条件的 `*_nonempty` 非空见证，并由 `Chemlib/Foundations/Units.lean` 以 2019 SI 精确值实例化。

“有见证的结构体”统计同文件内零前置参数的公开声明中构造、定义、实例化或断言存在该前提结构体居民的数目：**102 个中全部 102 个（100.0%）**，覆盖全部 **82 个含前提模块（100.0%）**（细目见 §5.2）。该总数由 **82** 个直接零参数的领域特定前提结构体见证（即 `v0.12.0` 中由通用 `ModelAssumptions` 结构体改名而来的前提结构体）以及其余后缀命名前提结构体的 **20** 个直接零参数见证组成，全库剩余缺证结构体数为 **0**。

## 3. 三档分层

### 3.1 第 1 层：物理公设与数学正则性

前提若并非模型选择，而是所涉量的基本性质，或是使陈述良定所必需的正则条件，则属于第 1 层。满足下列任一规则的前提即为第 1 层，并在此终止，不再继续归约。

- 热力学温度、绝对量与定义常数的正性（`0 < T`、`0 < R`、`0 < kB`、`0 < F`、`0 < h`）；
- 守恒与化学计量恒等式（元素、电荷、质量守恒；归一化 `∑ x_i = 1`）；
- 数学正则性：`Continuous`、`ContDiff`、`DifferentiableAt`、`Measurable`、`Integrable`、凸性与凹性、`Lipschitz`；
- 正定、对称与正交归一（`PosDef`、`PosSemidef`、`IsHermitian`、`Orthonormal`、`LinearIndependent`）。

规模：正性字段 195 处（154 个本地字段加上 41 个共享前提底座继承正性字段），求和归一化字段 5 处，正则性或正定性字段 22 处。

### 3.2 第 2 层：有界区间的近似与本构模型

前提若只在某个尺度区间或某个物理条件下成立，且失效时结论不是"错"而是"超出适用范围"，则属于第 2 层。本仓中的代表：理想溶液（`IdealSolutionMixing`、`ActivityCoefficients`、`HenryLaw`）、Langmuir 与 BET 吸附（`LangmuirIsotherm`、`CompetitiveLangmuir`、`BETIsotherm`）、准谐振固体（`Equipartition`、`RigidRotor`、`DebyeModel`、`EinsteinSolid`）、弱场与线性响应（`TafelKinetics` 的常数传递系数、`HammettEquation` 的线性自由能关系）、定常或良混合运行（`FilmTheory`、`ResidenceTimeDistribution`）、平均场理论（`MeanFieldMagnetization`、`CurieWeiss`、`FowlerGuggenheim`）以及稀薄气体（`KineticTheory`、`CollisionTheory`）。

每个第 2 层条目必须填写三列：`适用条件`（显式条件，最好是某个无量纲参数或区间）、`同模块登记声明`（`formalization.yaml` 中该结构体所属模块登记的声明，其中模型级定理在自己的类型签名中承载该前提，或作为前提结构体，或作为逐条列出的假设）与`失效后果`（前提被违反时哪些结论失效，或哪条不等式仍然成立）。不允许空列。

### 3.3 第 3 层：可继续向下归约的经验定律

前提若其结论本身是经验公式，且本仓已经（或存在明确路径）从更底层——配分函数、主方程、化学势平衡、细致平衡——推出它，则属于第 3 层。判据看源码，不看模块名或公式形态。

共有四个结构体带第 3 层条目：`AnalyticalChemistry.Chromatography`（van Deemter 板高关联式）、`OrganicAndInorganic.BensonGroupAdditivity`（基团加和）、`OrganicAndInorganic.HammettEquation`（线性自由能关系）与 `SurfaceAndCatalysis.ThermalDesorption`（Polanyi–Wigner 脱附）。其中仅 `OrganicAndInorganic.BensonGroupAdditivity` 仍为本仓 `FormalChem/` 内的本地第 3 层结构体；其余三条结构体已随 v0.5 上移至上游 `Chemlib/`（`Chemlib/AnalyticalChemistry/Chromatography`、`Chemlib/OrganicAndInorganic/HammettEquation`、`Chemlib/SurfaceAndCatalysis/ThermalDesorption`）。四者的伴随推导模块均保留在本仓，在明确陈述的微观或结构假设下给出向下归约（`AnalyticalChemistry/VanDeemterDerivation.lean`、`OrganicAndInorganic/GraphGroupAdditivity.lean`、`OrganicAndInorganic/HammettMicroscopic.lean` 与 `SurfaceAndCatalysis/PolanyiWigner.lean`），并辅以 `Composition/MicroMacroBridges.lean`、`Composition/ControlReactionBridge.lean`、`Composition/ExperimentalFalsification.lean` 及上游 `Chemlib/Foundations/Units.lean` 的跨层桥接；剩余更深层的物理归约在 §3.4 如实列出。

### 3.4 跨层第一性原理归约与本构/推导缺口

下表对每个受审模块记录三项：**(a) 已证起点**（附源码行号）、**(b) 已证终点**（含专门的配套推导或桥接模块）、**(c) 通往更深层推导的剩余缺口**。该表如实记录当前边界，既反映已完成的向下归约，也不把本构或离散模型夸大为完整偏微分方程或多体量子力学推导。

| # | 模块（及配套桥接模块） | (a) 已证起点 | (b) 已证终点 | (c) 剩余更深层缺口 |
|---|---|---|---|---|
| 1 | `Chemlib/StatisticalMechanics/MeanFieldMagnetization.lean`（已于 `chemlib@v0.15.0` 晋升至上游） | `:236` `selfConsistent_iff_spin_average`：Weiss 自洽方程等价于有效场下两个自旋态的正则平均，分母取自上游 `IsingChain.partition`；`:117` `mfFreeEnergy` 与 `IsingChain.freeEnergy` 在 `:229` 附近对齐 | 平均场自洽方程等价于单点配分函数恒等式 | 有限格点的 Bogoliubov 变分界（可选未来目标） |
| 2 | `SurfaceAndCatalysis/BETIsotherm.lean` | `:67` `BETIsothermModel`（`c > 0`、压力比 `x ∈ (0,1)`、逐层平衡 `first`／`nextLayer`、归一化 `normalized`）；`:117` `layerFractions_of_balance`；`:123` `moment_of_balance` | `:147` `coverage_of_layer_balance`：对任意满足该结构体的 `M` 给出闭式 BET 覆盖率；`:92` `meanLayers` 作为占有矩之和 | 无：BET 闭式在 `c > 0`、`0 < x < 1` 上由层平衡与归一化完整推出 |
| 3 | `PolymerAndSoftMatter/OsmoticVirial.lean` + `Composition/MicroMacroBridges.lean` | `OsmoticVirial`：`:76` `solventPotential_eq_freeEnergy_sub` 配合 `FloryHuggins.hasDerivAt_fhFreeEnergy`；`MicroMacroBridges`：`:160` `finiteLattice_osmoticPressure_tendsto`、`:185` `osmoticPressure_secondDeriv_zero`、`:212` `osmoticPressure_taylor_remainder_bound`、`:247` `henryConstant_of_lattice_excess` | 溶剂化学势 `F − φ·∂F/∂φ`（`:58`、`:62`）；固定浓度下把有限格点自由能 `f_k` 与连续导数项 `φ·∂F/∂φ` 结合并证明收敛到 `osmoticPressure m c`（`:160`）；连续模型的零浓度二阶曲率（`:185`）与三次 Taylor 余项界（`:212`）；以及 Flory–Huggins 无限稀释 Henry 常数偏移（`:247`） | 不借助连续导数项或热力学极限自由能，直接由离散巨正则格点配分和导出有限粒子数渗透压差 |
| 4 | `AnalyticalChemistry/Chromatography.lean` + `AnalyticalChemistry/VanDeemterDerivation.lean` | `Chromatography`：`:29` `vanDeemter`、`:97` `hasDerivAt_vanDeemter`、`:125` `strictConvexOn_vanDeemter`；`VanDeemterDerivation`：`:18` `finite_law_of_total_variance`、`:42` `PathEnsemble`、`:74` `DispersionMixture` | `VanDeemterDerivation`：`:96` `totalVariance_eq_decomposition`、`:103` `plateHeight_eq_vanDeemter`、`:118` `derived_plateHeight_min_attainable`、`:132` `existsUnique_plateHeight_eq_hMin`：由两阶段弥散混合模型（路径长度方差 + Einstein 扩散 + 液膜弛豫弥散）推出 `A + B/u + C·u` 及其唯一极小点 | 偏微分方程层面：由一维对流–扩散–吸附 PDE（Giddings / Aris–Taylor）导出纵向扩散与传质方差项 |
| 5 | `ChemicalEngineering/FilmTheory.lean` | `:34` `slab_film_law`（Fick 平板边值解）；`:251` `TwoFilmModel` | `:98` `overall_flux`：由 Fick 解加 Henry 平衡给出双膜总传质系数与界面浓度（`:43` `interfaceC`、`:81` `overallGas`） | 无：定常双膜模型已由 Fick 定律完整推出 |
| 6 | `Kinetics/RRKMRate.lean` | `:282` `thermal_rate_eq_tst`：由微正则态和、测度平移（`measurePreserving_add_right`）与密度相消得到速率 | 热速率等于 `kB·T/h · (Q‡/Q) · exp(−E0/(kB·T))`（`:242` `thermalRate`） | 若把模型扩展到多反应坐标，需要多维鞍点积分 |
| 7 | `MaterialsAndSolidState/CurieWeiss.lean` | `:81` `curie_law`（Langevin 顺磁体）；`:153` `curie_weiss_law`（分子场反馈加可微分支） | 由配分函数与分子场自洽推出居里–外斯定律（`:78` `classicalMagnetization`） | 无 |
| 8 | `Biochemistry/KineticProofreading.lean` | `:68` `stationary_exit_currents`、`:61` `detailedBalance_odds`、`:76` `cascade_odds`、`:89` `cascade_strict_floor` | 由多步不可逆循环的稳态解给出稳态出口流与级联几率（`:35` `pass`、`:38` `current`），另含 `:120` `finite_rate_counterexample` | 无 |
| 9 | `EnvironmentalAndGeochemistry/KohlerActivation.lean` | `:52` `raoultLog_firstOrder`、`:116` `excessSaturation_firstOrder` | `:84` `kohlerCurve`：Kelvin 曲率项加 Raoult 一阶展开给出临界过饱和度（`:48` `logSupersaturation` 及其导数） | 高阶曲率项与溶质项（可选） |
| 10 | `OrganicAndInorganic/HammettEquation.lean` + `OrganicAndInorganic/HammettMicroscopic.lean` | `HammettEquation`：`:90` `hammett_relation_of_rates`、`:98` `hammett_iff_freeEnergy`、`:123` `barrier_lowered_iff`；`HammettMicroscopic`：`:19` `eq_affine_of_constant_slope`、`:29` `microscopicSeriesRate` | `HammettMicroscopic`：`:44` `hasDerivAt_log10_seriesRate_zero`（在 `A、R、T` 均为正时，由 `φ` 在 `0` 与 `E_mol` 在 `φ 0` 的逐点导数得到 `0` 处局部斜率）、`:59` `hammett_of_electrostatic_perturbation`、`:88` `hammett_of_electrostatic_perturbation_SI`（在 `φ` 与 `E_mol` 全局常导数假设下推出全局 Hammett 恒等式） | 从多电子量子化学电子结构计算直接导出 `E_mol(σ)` 本身（及其全局线性区制） |
| 11 | `SurfaceAndCatalysis/ThermalDesorption.lean` + `SurfaceAndCatalysis/PolanyiWigner.lean` | `Chemlib/SurfaceAndCatalysis/ThermalDesorption`：`:112` `coverage_eq_redhead_form`（直接正性假设，无前提结构体）；`PolanyiWigner`：`:46` `multidentateDesorptionRatePerSite`、`:69` `recombinativeRatePerSite`、`:77` `twice_card_edges_eq_coordination_mul_card` | `PolanyiWigner`：`:50` `multidentate_desorption_is_first_order`、`:83` `recombinative_desorption_is_second_order`、`:94` `eyring_firstOrder_rate_eq_gibbsRate`、`:99` `recombinative_tpd_ode`：导出 1 级位点平衡速率，并以平均场对占据 `θ²` 作为输入、由正则晶格握手引理推出 2 级复合脱附中的配位数前因子 `z`，同时将 Eyring 前因子与 Gibbs 速率形式对齐 | 超越平均场 `θ²` 的关联对占据概率以及随覆盖度变化的脱附活化能 |
| 12 | `OrganicAndInorganic/BensonGroupAdditivity.lean` + `OrganicAndInorganic/GraphGroupAdditivity.lean` | `BensonGroupAdditivity`：`:66` `enthalpy_count_formula`（基于出现列表的加和估计，直接假设，无前提结构体）；`GraphGroupAdditivity`：`:29` `firstShell`、`:35` `vertexEnv`、`:48` `groupMultiset`、`:62` `firstShell_map_iso` | `GraphGroupAdditivity`：`:105` `estimate_eq_vertexSum`、`:117` `composition_eq_vertexSum`、`:129` `occurrences_perm_of_iso`、`:154` `estimate_eq_of_iso`、`:173` `composition_eq_of_iso`：由带标记第一配位壳层导出同构不变的 Benson 基团多重集与加和估计 | 基团增量的量子热化学推导以及超越第一配位壳层的位阻/环张力修正 |

另有多项跨层桥接模块补充上述推导：上游 `Chemlib/Foundations/Units.lean` 以 2019 SI 精确常数实例化 `Chemlib/Foundations/Premises.lean` 记录；`Composition/MicroMacroBridges.lean` 另证得由 Arrhenius 速率到单点 Boltzmann 占据的 Langmuir 桥接（`:48` `langmuir_kinetic_eq_singleSite_boltzmann`）与反应网络的 Eyring 鞍点细致平衡（`:101` `detailedBalance_of_eyring_saddle`）；`Composition/ControlReactionBridge.lean` 证得放热 CSTR 反应平衡与箱体边界内向证书（`:128` `cstr_box_faces_inward`）；`Composition/ExperimentalFalsification.lean` 为 Arrhenius、Nernst、Langmuir 与 Henry 模型提供参数区间偏差包络与证伪定理。

### 3.5 域表中的列约定

- `结构体（FQN）`——完整限定名，条目主键；带“共享底座”注记者继承 `Chemlib/Foundations/Premises.lean` 的前提基类，其继承字段在父结构体处计数。
- `类型`——数据型（`Type`）记 `data`，命题型（`: Prop`）记 `prop`。
- `行`——当前源码中的声明行号。
- `继承`——父结构体；继承字段在父结构体处计数，此处不重复。
- `字段`——本地显式字段数，后接前三个模型特有的字段名；若有继承字段，另以括号注明继承数。
- `见证`——`✓` 表示存在同文件公开零参数可满足性见证（全部 102/102 个结构体均已见证）。
- `层级`——§3 的分类；结构体取其前提中的最高层级。
- `适用条件`——前提成立的条件，包括 `x ∈ (0,1)` 一类的区间条件。
- `同模块登记声明`——`formalization.yaml` 中该结构体所属模块登记的声明，并给出该模块的声明总数。其中的模型级定理在自己的类型签名中承载该前提——或作为显式的前提结构体参数，或像 `HenryLaw.pressure_eq_henry_mul_activity` 那样把正性与平衡假设逐条列出——因而前提进入其结论类型；同模块的辅助恒等式与基础定义可以不依赖该结构体。
- `失效后果`——前提被违反时哪些结论失效，或哪条更弱的陈述仍然成立。
- `有效区间`——无量纲有效区间；若不存在独立无量纲参数，则说明原因。

## 4. 分域完整账目

每小节列出该域全部承载前提的结构体，按模块排序。`继承` 列给出父结构体，其字段不在此处重复计数。

### 4.1 AnalyticalChemistry — 分析化学


<!-- generated:ledger-table:AnalyticalChemistry:begin -->
| # | 结构体（全名） | 类型 | 行号 | 继承 | 字段 | 见证 | 档位 | 适用范围 | 登记模块声明 | 被违反时 | 适用范围窗口 |
|---:|---|---|---:|---|---|---|---|---|---|---|---|
| 1 | `FormalChem.AnalyticalChemistry.ConductometricTitration.ConductometricTitrationModel` | `data` | 53 | — | 6 · `acidMoles`, `initialVolume`, `baseConcentration` | ✓ | Tier 2 | 酸的物质的量、初始体积与滴定剂浓度均为正 | `FormalChem.AnalyticalChemistry.ConductometricTitration.dilution_correction`, `FormalChem.AnalyticalChemistry.ConductometricTitration.extent_eq_min_iff`, `FormalChem.AnalyticalChemistry.ConductometricTitration.stoichiometry_iff` (+14 more) | 若滴定剂浓度为零，等当体积趋于无穷，电导滴定拐点不存在 | 电导与离子浓度成线性的稀溶液区间；忽略稀释校正 |
| 2 | `FormalChem.AnalyticalChemistry.IonSelectiveElectrodeSelectivity.IonSelectiveElectrodeModel` | `prop` | 61 | — | 5 · `gasConstant_pos`, `temperature_pos`, `faraday_pos` | ✓ | Tier 2 | `R`、`T`、`F` 为正，离子电荷 `z` 非零，且对每个正活度 `x` 满足 Nernst 平衡 `z·F·(E − E0) = R·T·log x` | `FormalChem.AnalyticalChemistry.IonSelectiveElectrodeSelectivity.nernstPotentialDifference`, `FormalChem.AnalyticalChemistry.IonSelectiveElectrodeSelectivity.nikolskyEisenman`, `FormalChem.AnalyticalChemistry.IonSelectiveElectrodeSelectivity.apparentActivity_eq` (+28 more) | 若电极响应非 Nernst 型（斜率偏低），选择性系数只是条件常数而非热力学量；对数要求 `x > 0` | 活度系数取 1 的热力学活度区间；理想 Nernst 区间 |
| 3 | `FormalChem.AnalyticalChemistry.PhotometricErrorPropagation.PhotometricBeerLambertModel` | `prop` | 48 | — | 4 · `absorptivity_pos`, `path_pos`, `trans_pos` | ✓ | Tier 2 | 摩尔吸光系数与光程为正，透射率严格介于 0 与 1 之间 | `FormalChem.AnalyticalChemistry.PhotometricErrorPropagation.absorbance_hasDerivAt`, `FormalChem.AnalyticalChemistry.PhotometricErrorPropagation.beer_lambert`, `FormalChem.AnalyticalChemistry.PhotometricErrorPropagation.concentration_hasDerivAt` (+16 more) | 当 `T → 0`，吸光度的相对误差发散；`T ≥ 1` 对应无吸收或增益，超出 Beer–Lambert 区间 | Beer–Lambert 线性区间：吸光度 ≲ 1；T ∈ (0,1)，最佳点约在 T = e⁻¹ |
| 4 | `FormalChem.AnalyticalChemistry.PolyproticSpeciationAndTitration.PolyproticSpeciationModel` | `prop` | 56 | — | 4 · `protic`, `constants_pos`, `acid_pos` | ✓ | Tier 2 | 质子数为正，各级酸常数为正，分析酸浓度为正，且水的自偶电离常数 `Kw` 为正 | `FormalChem.AnalyticalChemistry.PolyproticSpeciationAndTitration.alpha_pos`, `FormalChem.AnalyticalChemistry.PolyproticSpeciationAndTitration.sum_alpha`, `FormalChem.AnalyticalChemistry.PolyproticSpeciationAndTitration.equilibrium_iff` (+13 more) | 若某常数取零，对应去质子化步骤变为完全反应，形态分布多项式丢失一项；忽略 `Kw` 则滴定曲线失去水分支 | 活度系数取 1 的稀水溶液，且各级 pKa 相互分离 |
| 5 | `FormalChem.AnalyticalChemistry.RedoxIndicatorTransition.RedoxIndicatorTransitionModel` | `data` | 64 | `ThermalState`, `FaradayConstant` | 1 · `formalPotential` | ✓ | Tier 2 | `R`、`T`、`F` 为正，指示剂电对具有形式电位 | `FormalChem.AnalyticalChemistry.RedoxIndicatorTransition.potential_eq_log_ratio`, `FormalChem.AnalyticalChemistry.RedoxIndicatorTransition.potential_strictMonoOn`, `FormalChem.AnalyticalChemistry.RedoxIndicatorTransition.potential_at_equal_activities` (+20 more) | 若 `T ≤ 0` 或 `F ≤ 0`，Nernst 斜率失去符号；形式电位取零虽允许，但把变色点限定在中性电对 | 活度系数取 1 的可逆单电子 Nernst 电对 |
| 6 | `FormalChem.AnalyticalChemistry.SignalAveragingAndFiltering.SignalAveragingModel` | `prop` | 46 | — | 6 · `count_pos`, `sigma_pos`, `square_integrable` | ✓ | Tier 2 | 样本数与噪声标准差为正，误差平方可积、均值为零，且两两独立并具有共同方差 | `FormalChem.AnalyticalChemistry.SignalAveragingAndFiltering.filtered_expectation`, `FormalChem.AnalyticalChemistry.SignalAveragingAndFiltering.filtered_variance`, `FormalChem.AnalyticalChemistry.SignalAveragingAndFiltering.normalized_filter_preserves_dc` (+14 more) | 若噪声跨样本相关，平均值的方差下降慢于 `1/n`，√n 增益高估改进幅度 | 平稳独立白噪声；方差降为单样本方差的 n 分之一 |
<!-- generated:ledger-table:AnalyticalChemistry:end -->

### 4.2 Biochemistry — 生物化学


<!-- generated:ledger-table:Biochemistry:begin -->
| # | 结构体（全名） | 类型 | 行号 | 继承 | 字段 | 见证 | 档位 | 适用范围 | 登记模块声明 | 被违反时 | 适用范围窗口 |
|---:|---|---|---:|---|---|---|---|---|---|---|---|
| 1 | `FormalChem.Biochemistry.OsmoticVirial.OsmoticVirialEquationModel` | `data` | 201 | `Chemlib.Foundations.Premises.PositiveTemperature` | 20 · `M`, `v`, `mass_pos` | ✓ | Tier 2 | 摩尔质量、温度与比容为正，壳层亏损权重可积，且在浓度趋于零时活度／压力／尾项具有渐近展开 | `FormalChem.Biochemistry.OsmoticVirial.secondVirial_of_meanForce`, `FormalChem.Biochemistry.OsmoticVirial.secondVirial_split`, `FormalChem.Biochemistry.OsmoticVirial.secondVirial_pos_iff` (+15 more) | 若集团尾项在 `c → 0` 不消失，维里展开不是幂级数，第二维里系数不等于给定集团积分 | 稀溶液极限 c → 0；维里系数即集团展开的首项 |
<!-- generated:ledger-table:Biochemistry:end -->

### 4.3 ChemicalEngineering — 化学工程


<!-- generated:ledger-table:ChemicalEngineering:begin -->
| # | 结构体（全名） | 类型 | 行号 | 继承 | 字段 | 见证 | 档位 | 适用范围 | 登记模块声明 | 被违反时 | 适用范围窗口 |
|---:|---|---|---:|---|---|---|---|---|---|---|---|
| 1 | `FormalChem.ChemicalEngineering.AdiabaticReactor.AdiabaticReactorModel` | `data` | 410 | `Chemlib.Foundations.Premises.ThermalState` | 11 · `outlet`, `tau`, `k` | ✓ | Tier 2 | 正热状态、出口温度、停留时间、速率系数、热容与热惯性为正，放热焓且满足一阶稳态绝热釜平衡 | `FormalChem.ChemicalEngineering.AdiabaticReactor.enthalpy_balance_iff`, `FormalChem.ChemicalEngineering.AdiabaticReactor.exothermic_rise`, `FormalChem.ChemicalEngineering.AdiabaticReactor.endothermic_temperature_strictAnti` (+17 more) | 若反应为吸热或热惯性非正，稳态升温比与标量斜率稳定判据失去符号或单调性 | 定密度与定热容，无轴功与传热，ΔCp = 0，稳态搅拌釜平衡 |
| 2 | `FormalChem.ChemicalEngineering.DryingKinetics.DryingKineticsModel` | `data` | 47 | — | 14 · `mass`, `area`, `equilibrium` | ✓ | Tier 2 | 质量与面积为正，平衡含水量非负且低于临界含水量，表面湿度高于主体，传质系数为正且随流速单调增 | `FormalChem.ChemicalEngineering.DryingKinetics.constantRate_pos`, `FormalChem.ChemicalEngineering.DryingKinetics.constantRate_of_surface_equilibrium`, `FormalChem.ChemicalEngineering.DryingKinetics.rate_of_critical_le` (+27 more) | 含水量高于临界值时表面保持饱和，恒速段取代降速律；若主体湿度高于表面，通量反向（吸附） | 降速干燥段，气膜控制传质系数 |
| 3 | `FormalChem.ChemicalEngineering.FilmTheory.ResistiveFilmModel` | `data` | 178 | — | 16 · `gas`, `liquid`, `slope` | ✓ | Tier 2 | 两个正的 Fick 平板、正的 Henry 压力斜率、非负被动界面动力学阻力、非负的体相压力与浓度，以及穿过两层膜与界面的共同定常通量 | `FormalChem.ChemicalEngineering.FilmTheory.resistiveTotal_pos`, `FormalChem.ChemicalEngineering.FilmTheory.ResistiveInterface.pressure_balance`, `FormalChem.ChemicalEngineering.FilmTheory.resistiveInterface_iff` (+14 more) | 主动或非线性界面、膜内化学反应增强或界面累积会破坏通量相等或线性串联阻力律 | 定常平面双膜传质，膜系数与被动界面阻力恒定，零动力学压降处满足线性 Henry 平衡 |
| 4 | `FormalChem.ChemicalEngineering.FilmTheory.TwoFilmModel` | `data` | 251 | — | 14 · `gas`, `liquid`, `solubility` | ✓ | Tier 2 | 两个正的 Fick 平板、正的 Henry 溶解度、非负的体相压力与浓度，以及穿过两层膜的共同定常通量 | `FormalChem.ChemicalEngineering.FilmTheory.balanced_iff_coordinates`, `FormalChem.ChemicalEngineering.FilmTheory.tieLine_iff_balance`, `FormalChem.ChemicalEngineering.FilmTheory.unique_tieLine_intersection` (+18 more) | 界面阻力、膜内化学反应或浓度相关的扩散系数会破坏跨界面的通量连续 | 两层静止平面膜，有效扩散系数为常数，界面处满足局部线性 Henry 平衡 |
| 5 | `FormalChem.ChemicalEngineering.PinchAnalysis.PinchNetworkAssumptions` | `data` | 646 | — | 10 · `problem`, `d`, `approach` | ✓ | Tier 2 | 可行热回收问题：正温差夹点、由允许的正热负荷且冷流入口温度为正的匹配组成的网络，以及正的总体传热系数 | `FormalChem.ChemicalEngineering.PinchAnalysis.shifted_match_dominance`, `FormalChem.ChemicalEngineering.PinchAnalysis.interval_energy_balance`, `FormalChem.ChemicalEngineering.PinchAnalysis.utility_targets_extrema` (+16 more) | 不被允许的匹配、非正热负荷或冷流温度、或非正 U 会使级联、匹配间隙与实际 LMTD 面积界失效 | 稳态逆流匹配、允许任意分流与混合；每个换热器总体 U 恒定 |
| 6 | `FormalChem.ChemicalEngineering.ReactionEnthalpy.ReactionEnthalpyModel` | `data` | 393 | `Chemlib.Foundations.Premises.PositiveAmount` | 5 · `nu`, `reactant`, `consumed` | ✓ | Tier 2 | 正进料量、带被消耗参考反应物的带符号化学计量，以及位于 [0, 1] 的反应物转化率 | `FormalChem.ChemicalEngineering.ReactionEnthalpy.molarEnthalpy_hasDerivAt`, `FormalChem.ChemicalEngineering.ReactionEnthalpy.reactionEnthalpy_eq_reference_add_integral`, `FormalChem.ChemicalEngineering.ReactionEnthalpy.reactionEnthalpy_hasDerivAt` (+19 more) | 若参考物种未被消耗或转化率离开 [0, 1]，书写反应进度与进料或分数转化热负荷均无定义 | 恒压单相标准态反应焓；不含潜热或压力贡献 |
| 7 | `FormalChem.ChemicalEngineering.TransportAndStoichiometryBridge.TransportStoichiometryModel` | `data` | 55 | — | 6 · `outer`, `inner`, `exchange` | ✓ | Tier 2 | 两个正的 Fick 平板、正的交换电流密度，以及落在 `(0, 1)` 的传递系数 | `FormalChem.ChemicalEngineering.TransportAndStoichiometryBridge.TransportStoichiometryModel_nonempty`, `FormalChem.ChemicalEngineering.TransportAndStoichiometryBridge.atoms_and_charge`, `FormalChem.ChemicalEngineering.TransportAndStoichiometryBridge.extent_coordinates` (+7 more) | 副反应电流会破坏反应进度与电流的换算；阴离子活度变化或非理想逸度会改变反应商 | 单电子等温耦合还原，浓度标度统一，两层共享定常摩尔通量 |
| 8 | `FormalChem.ChemicalEngineering.UnderwoodReflux.UnderwoodRefluxModel` | `data` | 64 | — | 10 · `vol`, `feed`, `heavy` | ✓ | Tier 2 | 挥发度为正且互不相同，进料分数为正且和为 1，重／轻关键组分严格有序，并满足挥发度次序上的相邻条件 | `FormalChem.ChemicalEngineering.UnderwoodReflux.sum_strictMonoOn`, `FormalChem.ChemicalEngineering.UnderwoodReflux.feed_strictMonoOn`, `FormalChem.ChemicalEngineering.UnderwoodReflux.feed_tendsto_atBot` (+26 more) | 若挥发度不互异，Underwood 根重合，简捷法方程奇异；关键组分不相邻则非关键组分分配失真 | 全塔相对挥发度恒定，进料为饱和液体 |
<!-- generated:ledger-table:ChemicalEngineering:end -->

### 4.4 Composition — 组合与网络


<!-- generated:ledger-table:Composition:begin -->
| # | 结构体（全名） | 类型 | 行号 | 继承 | 字段 | 见证 | 档位 | 适用范围 | 登记模块声明 | 被违反时 | 适用范围窗口 |
|---:|---|---|---:|---|---|---|---|---|---|---|---|
| 1 | `FormalChem.Composition.MarkovComposition.MarkovCompositionModel` | `prop` | 46 | — | 3 · `generator`, `positive`, `balance` | ✓ | Tier 2 | 生成元为真正的连续时间生成元，平稳权重严格为正，且满足细致平衡 | `FormalChem.Composition.MarkovComposition.serial_detailed_balance`, `FormalChem.Composition.MarkovComposition.blackBox_reciprocity`, `FormalChem.Composition.MarkovComposition.blackBox_dissipation` (+12 more) | 若某权重为零，链非遍历，组合系数在该状态上无定义；缺少细致平衡则组合代数不交换 | 良混合的 Markov 组合：模块间转移无记忆 |
| 2 | `FormalChem.Composition.MultiPointFalsification.TwoPointObservationAssumptions` | `data` | 57 | — | 13 · `x₁`, `x₂`, `y₁` | ✓ | Tier 2 | 两组严格有序的正输入、正观测值与非负确定性误差界 | `FormalChem.Composition.MultiPointFalsification.twoPointObservationAssumptions_nonempty`, `FormalChem.Composition.MultiPointFalsification.falsification_of_disjoint_param_intervals`, `FormalChem.Composition.MultiPointFalsification.affine_two_point_slope_bounds` (+44 more) | 若观测超出声明误差或物理参数在观测间漂移，不相交斜率/参数区间不能证伪底层物理定律 | 确定性闭区间误差带；对数与倒数变换要求下界严格为正 |
<!-- generated:ledger-table:Composition:end -->

### 4.5 ComputationalChemistry — 计算化学


<!-- generated:ledger-table:ComputationalChemistry:begin -->
| # | 结构体（全名） | 类型 | 行号 | 继承 | 字段 | 见证 | 档位 | 适用范围 | 登记模块声明 | 被违反时 | 适用范围窗口 |
|---:|---|---|---:|---|---|---|---|---|---|---|---|
| 1 | `FormalChem.ComputationalChemistry.AlchemicalFreeEnergy.AlchemicalFreeEnergyModel` | `data` | 117 | — | 7 · `β`, `beta_pos`, `H` | ✓ | Tier 2 | 逆温度为正，各阶段转移核非负、行随机，并保持相应 Boltzmann 分布 | `FormalChem.ComputationalChemistry.AlchemicalFreeEnergy.exp_neg_deltaF`, `FormalChem.ComputationalChemistry.AlchemicalFreeEnergy.perturbation_reweighting`, `FormalChem.ComputationalChemistry.AlchemicalFreeEnergy.zwanzig` (+13 more) | 若某转移核不是 `boltz β H n` 的平稳核，逐段自由能差不能望远镜求和为真实 ΔF | 炼金术插值，各窗口采样充分；核假定混合良好 |
| 2 | `FormalChem.ComputationalChemistry.BasisSetSuperpositionError.BasisSetSuperpositionErrorModel` | `prop` | 138 | — | 3 · `ownA`, `ownB`, `complexFull` | ✓ | Tier 1 | 片段与复合物的试探空间均非空 | `FormalChem.ComputationalChemistry.BasisSetSuperpositionError.basisEnergy_ge_groundEnergy`, `FormalChem.ComputationalChemistry.BasisSetSuperpositionError.basisEnergy_antitone`, `FormalChem.ComputationalChemistry.BasisSetSuperpositionError.basisEnergy_lt_iff_trial` (+13 more) | 若某片段基组空间为空，反向校正与零结果比较，BSSE 估计无意义 | 无；试探空间非空 |
| 3 | `FormalChem.ComputationalChemistry.GaussianIntegrals.GaussianIntegralModel` | `prop` | 770 | — | 2 · `h`, `apart` | ✓ | Tier 2 | 非零中心位移 R 与正的 Gaussian 指数 a、b | `FormalChem.ComputationalChemistry.GaussianIntegrals.productCenter_on_segment`, `FormalChem.ComputationalChemistry.GaussianIntegrals.gaussian_product`, `FormalChem.ComputationalChemistry.GaussianIntegrals.overlap` (+16 more) | 非正指数使 Gaussian 不可积；R = 0 时采用 Coulomb 核重合处约定 | 自由空间归一化球对称 s 原函数，中心互异；Coulomb 核在重合处取零 |
| 4 | `FormalChem.ComputationalChemistry.GeometryOptimization.GeometryOptimizationModel` | `data` | 778 | — | 2 · `matrix`, `symmetric` | ✓ | Tier 2 | 有限维 Cartesian Hessian 矩阵为 Hermitian，即在实数域上对称 | `FormalChem.ComputationalChemistry.GeometryOptimization.curvature_nonnegative_on_minimum`, `FormalChem.ComputationalChemistry.GeometryOptimization.minimum_iff_positive_definite_hessian`, `FormalChem.ComputationalChemistry.GeometryOptimization.minimum_iff_positive_eigenvalues` (+19 more) | 非 Hermitian 矩阵没有实正交特征基，谱正定性判据不适用 | 驻点附近的二次模型，配以给定的正交特征基或无约束 Cartesian Hessian |
| 5 | `FormalChem.ComputationalChemistry.HartreeFockSCF.HartreeFockSCFModel` | `data` | 53 | — | 11 · `S`, `overlap`, `h` | ✓ | Tier 2 | 重叠矩阵正定，核心 Hamiltonian 对称，Coulomb／交换算符互易且对称，并满足给定的自积分恒等式 | `FormalChem.ComputationalChemistry.HartreeFockSCF.energy_hasDerivAt`, `FormalChem.ComputationalChemistry.HartreeFockSCF.roothaanHall_iff_stationary`, `FormalChem.ComputationalChemistry.HartreeFockSCF.canonical_roothaanHall` (+13 more) | 若重叠矩阵非正定，广义特征问题出现伪零方向；`J` 或 `K` 不互易会破坏 Fock 算符的对称性与 SCF 不动点 | 有限 Gaussian 基组中的闭壳层 Hartree–Fock，参考态固定 |
| 6 | `FormalChem.ComputationalChemistry.KernelMachineLearningPotentials.KernelPotentialModel` | `prop` | 410 | — | 8 · `kernel_psd`, `noise_pos`, `training_cov` | ✓ | Tier 2 | 核半正定，噪声水平为正，训练与查询目标零均值且平方可积，并满足给定的协方差恒等式 | `FormalChem.ComputationalChemistry.KernelMachineLearningPotentials.expansion_evaluation`, `FormalChem.ComputationalChemistry.KernelMachineLearningPotentials.ridgeMatrix_posDef`, `FormalChem.ComputationalChemistry.KernelMachineLearningPotentials.ridge_coefficients_unique` (+13 more) | 若核非半正定，后验协方差不成其为协方差，预测方差可能为负；非零均值须先扣除才能套用 GP 公式 | 平稳核的 Gaussian 过程回归；训练点覆盖相关构型空间 |
| 7 | `FormalChem.ComputationalChemistry.MolecularDynamics.MassAssumptions` | `prop` | 48 | — | 1 · `pos` | ✓ | Tier 1 | 所有粒子质量严格为正 | `FormalChem.ComputationalChemistry.MolecularDynamics.verletStep_eq_explicit`, `FormalChem.ComputationalChemistry.MolecularDynamics.verletStep_reversible`, `FormalChem.ComputationalChemistry.MolecularDynamics.verletStep_momFlip_symm` (+11 more) | 质量为零或负会使动能为非正，velocity Verlet 更新奇异 | 无；质量正性 |
| 8 | `FormalChem.ComputationalChemistry.MollerPlessetPerturbation.MollerPlessetPerturbationModel` | `data` | 132 | — | 5 · `occupied`, `virtual`, `integral` | ✓ | Tier 2 | 占据与虚轨道能量给定，双电子积分张量对称，且占据能级严格低于虚能级 | `FormalChem.ComputationalChemistry.MollerPlessetPerturbation.firstOrder_hartreeFock`, `FormalChem.ComputationalChemistry.MollerPlessetPerturbation.firstOrder_amplitude_iff`, `FormalChem.ComputationalChemistry.MollerPlessetPerturbation.secondOrder_energy_formula` (+13 more) | 若占据能级高于虚能级，参考态不是 Hartree–Fock 基态，MP 分母变号 | 正则 Hartree–Fock 参考态，HOMO–LUMO 能隙非零 |
| 9 | `FormalChem.ComputationalChemistry.NormalModesThermochemistry.NormalModesThermochemistryModel` | `data` | 446 | `ThermalState`, `PlanckConstant`, `BoltzmannConstant` | 2 · `omega`, `omega_pos` | ✓ | Tier 2 | 正温度、SI Planck 与 Boltzmann 常数，以及具有带量纲能级间距的正角频率 | `FormalChem.ComputationalChemistry.NormalModesThermochemistry.weightedRigid_injective`, `FormalChem.ComputationalChemistry.NormalModesThermochemistry.rigid_rank_six`, `FormalChem.ComputationalChemistry.NormalModesThermochemistry.normal_mode_count` (+20 more) | 非正频率或热标度会破坏振子迹收敛与正间距 | 谐振 RRHO 理想气体因子化；非线性 3N − 6 构型，正频率且外部谱可求和 |
| 10 | `FormalChem.ComputationalChemistry.TensorNetworkDMRG.TensorNetworkDMRGModel` | `data` | 57 | — | 3 · `leftBlock`, `rightBlock`, `normalized` | ✓ | Tier 2 | 左右分块映射，键上的截断谱已归一化 | `FormalChem.ComputationalChemistry.TensorNetworkDMRG.schmidtRank_le_bond`, `FormalChem.ComputationalChemistry.TensorNetworkDMRG.exact_bond_factorization`, `FormalChem.ComputationalChemistry.TensorNetworkDMRG.canonical_forms_equivalent` (+13 more) | 若截断奇异值未归一，环境张量不构成密度矩阵，扫描能量不具变分性 | 固定键维 χ 的矩阵乘积态截断 |
| 11 | `FormalChem.ComputationalChemistry.ThermostatsAndBarostats.ThermostatBarostatModel` | `data` | 48 | — | 4 · `β`, `Q`, `beta_pos` | ✓ | Tier 2 | 逆温度为正，恒温器惯量为正 | `FormalChem.ComputationalChemistry.ThermostatsAndBarostats.extendedEnergy_conserved`, `FormalChem.ComputationalChemistry.ThermostatsAndBarostats.phaseDivergence_eq`, `FormalChem.ComputationalChemistry.ThermostatsAndBarostats.weightedLiouville_stationary` (+13 more) | 若惯量为零，恒温器方程奇异，扩展系统动力学没有良定的质量矩阵 | 扩展系统（Nosé–Hoover／Langevin）恒温器，弛豫时间有限 |
| 12 | `FormalChem.ComputationalChemistry.UmbrellaSamplingWHAM.UmbrellaSamplingModel` | `data` | 116 | — | 7 · `kernel`, `hist`, `kernel_nonneg` | ✓ | Tier 2 | 伞形采样直方图与核函数非负，各窗口在采样点上有正权重，各直方图总权为正，且直方图支撑处核函数非零 | `FormalChem.ComputationalChemistry.UmbrellaSamplingWHAM.windowPartition_pos`, `FormalChem.ComputationalChemistry.UmbrellaSamplingWHAM.windowLaw_sum_one`, `FormalChem.ComputationalChemistry.UmbrellaSamplingWHAM.singleWindow_reweight` (+13 more) | 若某窗口为空，该处偏置因子无定义，WHAM 方程丢失该窗口；核函数支撑不足使似然不自洽 | 伞形窗口重叠充分，WHAM 自洽 |
<!-- generated:ledger-table:ComputationalChemistry:end -->

### 4.6 Dynamics — 动力系统


<!-- generated:ledger-table:Dynamics:begin -->
| # | 结构体（全名） | 类型 | 行号 | 继承 | 字段 | 见证 | 档位 | 适用范围 | 登记模块声明 | 被违反时 | 适用范围窗口 |
|---:|---|---|---:|---|---|---|---|---|---|---|---|
| 1 | `FormalChem.Dynamics.CenterManifold.CenterManifoldModel` | `data` | 96 | `DominatedModel` | 1 · `center_growth` | ✓ | Tier 2 | 受支配的线性模型，中心块的增长率低于指数增长 | `FormalChem.Dynamics.CenterManifold.center_positive_multiplier`, `FormalChem.Dynamics.CenterManifold.CenterManifoldModel_nonempty`, `FormalChem.Dynamics.CenterManifold.dominatedModel_nonempty` (+3 more) | 若中心块指数增长，谱隙条件失效，中心流形不再吸引 | 谱隙条件：中心特征值次指数增长，稳定特征值严格收缩 |
| 2 | `FormalChem.Dynamics.CenterManifold.ODEAssumptions` | `data` | 148 | `DominatedODE` | 1 · `center_growth` | ✓ | Tier 2 | 受支配的常微分方程，中心块增长率低于指数增长 | `FormalChem.Dynamics.CenterManifold.center_positive_multiplier`, `FormalChem.Dynamics.CenterManifold.CenterManifoldModel_nonempty`, `FormalChem.Dynamics.CenterManifold.dominatedModel_nonempty` (+3 more) | 与映射情形相同的谱隙失效：中心块指数增长破坏不变流形构造 | 流上的谱隙条件，向量场局部 Lipschitz |
| 3 | `FormalChem.Dynamics.CenterManifold.RateAssumptions` | `data` | 306 | — | 6 · `α`, `L`, `neutral` | ✓ | Tier 2 | 谱隙 `α > 0`，强迫项 Lipschitz 常数 `L`，中心方向中性、稳定方向耗散，且满足小性条件 `4L < α` | `FormalChem.Dynamics.CenterManifold.center_positive_multiplier`, `FormalChem.Dynamics.CenterManifold.CenterManifoldModel_nonempty`, `FormalChem.Dynamics.CenterManifold.dominatedModel_nonempty` (+3 more) | 若 `4L ≥ α`，非线性压过谱隙，流形近似的速率估计失效 | 小非线性区间 4L/α < 1；流形为近似流形，误差由该比值控制 |
| 4 | `FormalChem.Dynamics.HopfBifurcation.FlowAssumptions` | `data` | 63 | `PlanarJet` | 9 · `smooth`, `positive_frequency`, `crossing` | ✓ | Tier 2 | 光滑族在原点有平衡点，虚部频率为正，实部穿越速度非零，第一 Lyapunov 系数非零，且存在解该方程的光滑流 | `FormalChem.Dynamics.HopfBifurcation.flowAssumptions_nonempty`, `FormalChem.Dynamics.HopfBifurcation.HopfBifurcationModel_nonempty`, `FormalChem.Dynamics.HopfBifurcation.scalar_implicit` (+3 more) | 若穿越速度为零，特征值非横截穿越，不发生分岔；Lyapunov 系数为零使分岔退化 | 非退化 Hopf：横截性 d ≠ 0、第一 Lyapunov 系数 a ≠ 0、通有开折 |
| 5 | `FormalChem.Dynamics.HopfBifurcation.HopfBifurcationModel` | `data` | 355 | `PlanarJet` | 6 · `smooth`, `equilibrium`, `positive_frequency` | ✓ | Tier 2 | 光滑平面族，原点对所有参数均为平衡点，频率为正，穿越速度与第一 Lyapunov 系数非零 | `FormalChem.Dynamics.HopfBifurcation.flowAssumptions_nonempty`, `FormalChem.Dynamics.HopfBifurcation.HopfBifurcationModel_nonempty`, `FormalChem.Dynamics.HopfBifurcation.scalar_implicit` (+3 more) | 与流情形相同：横截性或曲率为零使分岔退化，规范形结论失效 | 非退化 Hopf 规范形；参数以一阶进入线性部分 |
| 6 | `FormalChem.Dynamics.SaddleNodeBifurcation.SaddleNodeModel` | `prop` | 270 | — | 7 · `regularity`, `equilibrium`, `critical` | ✓ | Tier 2 | C² 族在 `(x₀,μ₀)` 有平衡点，一阶导数为零，曲率为 `2a`，横向导数为 `b`，且 `a ≠ 0`、`b ≠ 0` | `FormalChem.Dynamics.SaddleNodeBifurcation.reflected_solution`, `FormalChem.Dynamics.SaddleNodeBifurcation.negative_parameter`, `FormalChem.Dynamics.SaddleNodeBifurcation.critical_equilibrium` (+14 more) | 若 `a = 0`，折叠退化为高阶；若 `b = 0`，参数不能开折折叠，不发生分岔 | 非退化折叠：二次规范形，开折参数非零 |
<!-- generated:ledger-table:Dynamics:end -->

### 4.7 Electrochemistry — 电化学


<!-- generated:ledger-table:Electrochemistry:begin -->
| # | 结构体（全名） | 类型 | 行号 | 继承 | 字段 | 见证 | 档位 | 适用范围 | 登记模块声明 | 被违反时 | 适用范围窗口 |
|---:|---|---|---:|---|---|---|---|---|---|---|---|
| 1 | `FormalChem.Electrochemistry.CottrellResponse.CottrellResponseModel` | `prop` | 54 | — | 5 · `electrons_pos`, `faraday_pos`, `area_pos` | ✓ | Tier 2 | 电子数、Faraday 常数、电极面积、体相浓度与扩散系数为正 | `FormalChem.Electrochemistry.CottrellResponse.erf_eq_integral`, `FormalChem.Electrochemistry.CottrellResponse.depletion_eq_erfc`, `FormalChem.Electrochemistry.CottrellResponse.concentration_surface` (+22 more) | 若扩散系数为零，耗竭层不增长，`1/√t` 律失效；体相浓度为零则无信号 | 平面半无限线性扩散，阶跃至传质控制 |
| 2 | `FormalChem.Electrochemistry.DonnanEquilibrium.DonnanEquilibriumModel` | `data` | 37 | `ThermalState`, `FaradayConstant` | 0 ·  | ✓ | Tier 2 | 气体常数 `R`、绝对温度 `T` 与 Faraday 常数 `F` 为正 | `FormalChem.Electrochemistry.DonnanEquilibrium.ionEquilibrium_iff_potential`, `FormalChem.Electrochemistry.DonnanEquilibrium.potential_from_both_ions`, `FormalChem.Electrochemistry.DonnanEquilibrium.valence_power_product` (+33 more) | 若 `R`、`T` 或 `F` 非正，Nernst–Donnan 电势标度与渗透压失去物理符号 | 含不可渗透带电物种的半透膜两侧理想稀 1:1 对称电解质平衡 |
| 3 | `FormalChem.Electrochemistry.DonnanEquilibrium.MembraneAssumptions` | `data` | 351 | `DonnanEquilibriumModel` | 14 · `salt`, `fixedCharge`, `positiveIon` | ✓ | Tier 2 | 盐、阳离子与阴离子浓度为正，带符号的固定电荷满足电中性，且两相间两种离子均达平衡 | `FormalChem.Electrochemistry.DonnanEquilibrium.ionEquilibrium_iff_potential`, `FormalChem.Electrochemistry.DonnanEquilibrium.potential_from_both_ions`, `FormalChem.Electrochemistry.DonnanEquilibrium.valence_power_product` (+33 more) | 活度系数修正或两侧储液盐浓度不等会破坏显式组成、膜电势与渗透压超额公式；相不电中性则违反电荷守恒 | 理想稀对称 1:1 盐，外部储液浓度相等，各物种共用标准态 |
| 4 | `FormalChem.Electrochemistry.FaradayLaws.FaradayLawsModel` | `data` | 105 | — | 7 · `electronNumber_pos`, `molarMass_pos`, `productRate` | ✓ | Tier 2 | 电子数与摩尔质量为正，产物速率与电子速率可积，满足化学计量平衡与电流平衡 | `FormalChem.Electrochemistry.FaradayLaws.electronRate_eq_stoich`, `FormalChem.Electrochemistry.FaradayLaws.passedCharge_add_adjacent`, `FormalChem.Electrochemistry.FaradayLaws.passedCharge_constant` (+21 more) | 若电流效率低于 100%，积分电荷高估产物量；化学计量不平衡则质量与电荷记账不一致 | 电流效率 100%，单一电子转移化学计量 |
| 5 | `FormalChem.Electrochemistry.RandlesSevcik.RandlesSevcikModel` | `data` | 98 | `ThermalState`, `FaradayConstant` | 8 · `n`, `A`, `D` | ✓ | Tier 2 | `R`、`T`、电子数、`F`、面积、扩散系数与体相浓度为正 | `FormalChem.Electrochemistry.RandlesSevcik.nernst_linear_ramp`, `FormalChem.Electrochemistry.RandlesSevcik.nernst_coverage_bounds`, `FormalChem.Electrochemistry.RandlesSevcik.planar_step_diffusion` (+13 more) | 若 `D ≤ 0`，不形成扩散层；面积为零则电流为零；浓度为零则峰消失 | 可逆循环伏安，平面半无限扩散，活度系数取 1 |
| 6 | `FormalChem.Electrochemistry.SandEquation.SandEquationModel` | `prop` | 209 | — | 5 · `electrons_pos`, `faraday_pos`, `bulk_pos` | ✓ | Tier 2 | 电子数、Faraday 常数、体相浓度、扩散系数与外施电流密度为正 | `FormalChem.Electrochemistry.SandEquation.concentration_eq`, `FormalChem.Electrochemistry.SandEquation.concentration_time_zero`, `FormalChem.Electrochemistry.SandEquation.concentration_bulk` (+19 more) | 若外施电流低于扩散极限，不存在过渡时间；扩散系数非正则无耗竭层 | 恒流计时电位法，平面半无限扩散 |
| 7 | `FormalChem.Electrochemistry.WarburgImpedance.WarburgImpedanceModel` | `data` | 40 | `RandlesSevcik.RandlesSevcikModel` | 4 · `Dred`, `Cred`, `Dred_pos` | ✓ | Tier 2 | 在 Randles–Sevcik 模型之上，还原态扩散系数与浓度为正 | `FormalChem.Electrochemistry.WarburgImpedance.waveNumber_sq`, `FormalChem.Electrochemistry.WarburgImpedance.concentration_hasDerivAt`, `FormalChem.Electrochemistry.WarburgImpedance.harmonic_diffusion` (+18 more) | 若还原态浓度为零，Warburg 导纳消失，扩散尾不存在；`1/√(iω)` 形式要求半无限边界 | 半无限线性扩散与可逆氧化还原电对 |
<!-- generated:ledger-table:Electrochemistry:end -->

### 4.8 EnvironmentalAndGeochemistry — 环境与地球化学


<!-- generated:ledger-table:EnvironmentalAndGeochemistry:begin -->
| # | 结构体（全名） | 类型 | 行号 | 继承 | 字段 | 见证 | 档位 | 适用范围 | 登记模块声明 | 被违反时 | 适用范围窗口 |
|---:|---|---|---:|---|---|---|---|---|---|---|---|
| 1 | `FormalChem.EnvironmentalAndGeochemistry.DepositionVelocity.DepositionVelocityModel` | `prop` | 236 | — | 8 · `height_pos`, `aerodynamic_pos`, `sublayer_pos` | ✓ | Tier 2 | 边界层高度与空气动力、片层、表面阻力为正，光解速率非负，并满足阻力通量平衡与柱收支 | `FormalChem.EnvironmentalAndGeochemistry.DepositionVelocity.fluxBalance_iff`, `FormalChem.EnvironmentalAndGeochemistry.DepositionVelocity.existsUnique_fluxBalance`, `FormalChem.EnvironmentalAndGeochemistry.DepositionVelocity.velocity_pos` (+21 more) | 若表面阻力极大则沉降消失，而收支仍假定有汇；浓度剖面不连续会破坏地表通量连续 | 阻力串联干沉降模型，边界层良混合 |
| 2 | `FormalChem.EnvironmentalAndGeochemistry.GasParticlePartitioning.GasParticlePartitioningModel` | `data` | 44 | `ThermalState` | 24 · `pRef`, `gas`, `liq` | ✓ | Tier 2 | `R`、`T`、参考压力与分压、过冷液体蒸气压、活度系数、`tsp` 与摩尔质量为正，`x`、`f` 落在 `(0,1]`，满足纯液平衡、理想气体与颗粒相平衡 | `FormalChem.EnvironmentalAndGeochemistry.GasParticlePartitioning.modified_raoult`, `FormalChem.EnvironmentalAndGeochemistry.GasParticlePartitioning.partitionCoefficient_eq_pankow`, `FormalChem.EnvironmentalAndGeochemistry.GasParticlePartitioning.partitionCoefficient_eq_density_form` (+20 more) | 若活度系数明显偏离 1，吸收分配不再理想，`Kp` 依赖组成；`x → 0` 时对数发散 | 向理想有机相的吸收分配；稀薄、理想气体 |
| 3 | `FormalChem.EnvironmentalAndGeochemistry.GaussianPlume.GaussianPlumeModel` | `prop` | 37 | — | 4 · `rate_pos`, `wind_pos`, `crosswind_diffusivity_pos` | ✓ | Tier 2 | 排放速率、风速与横风／垂直扩散系数为正 | `FormalChem.EnvironmentalAndGeochemistry.GaussianPlume.spread_sqrt_distance`, `FormalChem.EnvironmentalAndGeochemistry.GaussianPlume.freePlume_pde`, `FormalChem.EnvironmentalAndGeochemistry.GaussianPlume.reflectedPlume_pde` (+11 more) | 若风速为零，羽流不输运，Gaussian 形式无定义；各向异性扩散会改变羽流扩散主轴 | 定常均匀湍流、连续点源、平坦地形 |
| 4 | `FormalChem.EnvironmentalAndGeochemistry.KohlerActivation.KohlerActivationModel` | `data` | 95 | `ThermalState` | 22 · `γ`, `M`, `ρ` | ✓ | Tier 2 | 表面张力、摩尔质量、密度、`R`、`T`、van't Hoff 因子、溶质摩尔数、半径与水汽压差为正，满足驻定条件、Kelvin 定律、稀 Raoult 定律与平衡饱和度 | `FormalChem.EnvironmentalAndGeochemistry.KohlerActivation.raoultLog_firstOrder`, `FormalChem.EnvironmentalAndGeochemistry.KohlerActivation.kohlerCurve`, `FormalChem.EnvironmentalAndGeochemistry.KohlerActivation.excessSaturation_firstOrder` (+16 more) | 若溶液非稀，Raoult 项不等于 `exp(−i·n/n_water)`，临界过饱和度偏移；能量非驻定则活化势垒消失 | Köhler 理论：稀溶液液滴，曲率与溶质项取一阶修正 |
| 5 | `FormalChem.EnvironmentalAndGeochemistry.MineralDissolution.MineralDissolutionModel` | `prop` | 75 | — | 4 · `forward_pos`, `reverse_pos`, `equilibrium_pos` | ✓ | Tier 2 | 正向与逆向速率常数、平衡常数均为正，并由 `kf = kr·K` 相联系 | `FormalChem.EnvironmentalAndGeochemistry.MineralDissolution.affinity_eq_log`, `FormalChem.EnvironmentalAndGeochemistry.MineralDissolution.saturationRatio_eq_exp`, `FormalChem.EnvironmentalAndGeochemistry.MineralDissolution.eyring_balance` (+24 more) | 若两方向不满足细致平衡，平衡时净速率不为零，矿物将持续溶解或生长 | 过渡态理论溶解模型，平衡处满足细致平衡 |
<!-- generated:ledger-table:EnvironmentalAndGeochemistry:end -->

### 4.9 Foundations — 基础


<!-- generated:ledger-table:Foundations:begin -->
| # | 结构体（全名） | 类型 | 行号 | 继承 | 字段 | 见证 | 档位 | 适用范围 | 登记模块声明 | 被违反时 | 适用范围窗口 |
|---:|---|---|---:|---|---|---|---|---|---|---|---|
| 1 | `FormalChem.Foundations.KKTDuality.KKTDualityModel` | `prop` | 411 | — | 3 · `convex`, `differentiable`, `slater` | ✓ | Tier 1 | 原问题目标函数在 ℝⁿ 上凸且可微，并满足 Slater 约束品性 | `FormalChem.Foundations.KKTDuality.feasible_convex`, `FormalChem.Foundations.KKTDuality.lagrangian_convex`, `FormalChem.Foundations.KKTDuality.lagrangian_le_objective` (+13 more) | 缺少凸性或可微性时 KKT 条件仅为必要条件而非充分条件；违反 Slater 条件可能出现对偶间隙 | 无；正则性与约束品性条件 |
<!-- generated:ledger-table:Foundations:end -->

### 4.10 Kinetics — 动力学


<!-- generated:ledger-table:Kinetics:begin -->
| # | 结构体（全名） | 类型 | 行号 | 继承 | 字段 | 见证 | 档位 | 适用范围 | 登记模块声明 | 被违反时 | 适用范围窗口 |
|---:|---|---|---:|---|---|---|---|---|---|---|---|
| 1 | `FormalChem.Kinetics.SurfaceCatalysis.SurfaceCatalysisModel` | `data` | 341 | — | 12 · `forward`, `ratio`, `b` | ✓ | Tier 2 | 各步正向电导、平衡比、细致平衡权重、约化活度与周转率为正，且每一步满足定常串联平衡 | `FormalChem.Kinetics.SurfaceCatalysis.logStep_reverse`, `FormalChem.Kinetics.SurfaceCatalysis.logStep_ratio`, `FormalChem.Kinetics.SurfaceCatalysis.logRate_hasDerivAt` (+20 more) | 若电导、比值或活度非正，串联电导形式不再成立；施加总位点守恒 `Σθ = 1` 会改变固定端点活度的前提 | 固定端点约化活度下的开链串联电导动力学 |
<!-- generated:ledger-table:Kinetics:end -->

### 4.11 MaterialsAndSolidState — 材料与固体物理


<!-- generated:ledger-table:MaterialsAndSolidState:begin -->
| # | 结构体（全名） | 类型 | 行号 | 继承 | 字段 | 见证 | 档位 | 适用范围 | 登记模块声明 | 被违反时 | 适用范围窗口 |
|---:|---|---|---:|---|---|---|---|---|---|---|---|
| 1 | `FormalChem.MaterialsAndSolidState.VoigtReussBounds.VoigtReussBoundsModel` | `prop` | 55 | — | 4 · `fraction_nonneg`, `fraction_le_one`, `first_pos` | ✓ | Tier 1 | 体积分数落在 `[0,1]`，两相模量为正 | `FormalChem.MaterialsAndSolidState.VoigtReussBounds.uniform_strain_response`, `FormalChem.MaterialsAndSolidState.VoigtReussBounds.uniform_stress_response`, `FormalChem.MaterialsAndSolidState.VoigtReussBounds.voigt_eq_arithmetic` (+14 more) | 若模量为负，上下界交叉，变分夹逼为空 | 无；两相复合材料的变分界 |
<!-- generated:ledger-table:MaterialsAndSolidState:end -->

### 4.12 NuclearAndRadiochemistry — 核与放射化学


<!-- generated:ledger-table:NuclearAndRadiochemistry:begin -->
| # | 结构体（全名） | 类型 | 行号 | 继承 | 字段 | 见证 | 档位 | 适用范围 | 登记模块声明 | 被违反时 | 适用范围窗口 |
|---:|---|---|---:|---|---|---|---|---|---|---|---|
| 1 | `FormalChem.NuclearAndRadiochemistry.BetaDecayEnergetics.BetaDecayEnergeticsModel` | `data` | 217 | — | 2 · `c`, `c_pos` | ✓ | Tier 1 | 以正速度量表示的 SI 光速 c | `FormalChem.NuclearAndRadiochemistry.BetaDecayEnergetics.betaMinus_atomic`, `FormalChem.NuclearAndRadiochemistry.BetaDecayEnergetics.betaPlus_atomic`, `FormalChem.NuclearAndRadiochemistry.BetaDecayEnergetics.capture_atomic` (+17 more) | 非正光速会使质能换算与 SI c 比值失效 | SI 单位下的狭义相对论质能换算，中微子无质量 |
| 2 | `FormalChem.NuclearAndRadiochemistry.BetheWeizsackerMassFormula.BetheWeizsackerMassModel` | `prop` | 72 | — | 5 · `volume_pos`, `surface_pos`, `coulomb_pos` | ✓ | Tier 2 | 体积、表面、Coulomb、不对称与配对系数均为正 | `FormalChem.NuclearAndRadiochemistry.BetheWeizsackerMassFormula.BetheWeizsackerMassModel_satisfiable`, `FormalChem.NuclearAndRadiochemistry.BetheWeizsackerMassFormula.massDefect_five_terms`, `FormalChem.NuclearAndRadiochemistry.BetheWeizsackerMassFormula.smoothBinding_strictConcave` (+24 more) | 若系数偏离经验符号，质量曲面曲率错误，滴线位置移动；公式本身是液滴模型拟合 | 液滴模型与标准系数符号；适用于中重核 |
| 3 | `FormalChem.NuclearAndRadiochemistry.DecayHeat.DecayHeatModel` | `prop` | 64 | — | 5 · `depletion`, `rate_pos`, `energy_nonneg` | ✓ | Tier 2 | 衰变体系各速率率为正，能量非负，初始存量非负，且至少有一种核素活跃 | `FormalChem.NuclearAndRadiochemistry.DecayHeat.inventory_after_shutdown`, `FormalChem.NuclearAndRadiochemistry.DecayHeat.heatPower_exponential_sum`, `FormalChem.NuclearAndRadiochemistry.DecayHeat.finite_inventory_scaled_limit` (+14 more) | 若能量或存量全部为零，热源为空；衰变率为零则该核素稳定，不贡献衰变热 | 常衰变率的 Bateman 衰变链，热量瞬时释放 |
| 4 | `FormalChem.NuclearAndRadiochemistry.NuclearShellModel.NuclearShellModel` | `data` | 258 | — | 6 · `scale`, `origin`, `resolution` | ✓ | Tier 2 | 壳层尺度为正，能级间距分辨率落在 `24·scale` 与 `28·scale` 之间 | `FormalChem.NuclearAndRadiochemistry.NuclearShellModel.oscillator_degeneracy`, `FormalChem.NuclearAndRadiochemistry.NuclearShellModel.oscillator_closures`, `FormalChem.NuclearAndRadiochemistry.NuclearShellModel.subshell_capacity` (+20 more) | 若分辨率越出该窗口，幻数能隙无法分辨，壳闭合无法识别 | 壳模型能级方案，分辨率窗口覆盖自旋–轨道能隙 |
| 5 | `FormalChem.NuclearAndRadiochemistry.RadiationDoseShielding.RadiationDoseModel` | `data` | 199 | — | 20 · `source`, `flux`, `conversion` | ✓ | Tier 2 | 源强、剂量转换因子与两个半径均为正；移除系数、屏蔽路径长度、散射份额与暴露时间非负，并满足球面平衡与均匀移除 | `FormalChem.NuclearAndRadiochemistry.RadiationDoseShielding.absorbedDose_of_energy_derivative`, `FormalChem.NuclearAndRadiochemistry.RadiationDoseShielding.absorbedDose_uniform`, `FormalChem.NuclearAndRadiochemistry.RadiationDoseShielding.equivalentDose_single` (+22 more) | 在源点处平方反比律奇异；空间变化的衰减或时变输出需要不同的暴露积分 | 均匀平板屏蔽下的稳态各向同性点源，几何固定，散射相对于透射初级束给定 |
| 6 | `FormalChem.NuclearAndRadiochemistry.RadiationDoseShielding.DoseWeightingAssumptions` | `data` | 277 | — | 13 · `tissue`, `radiation`, `mass` | ✓ | Tier 2 | 非负归一化组织权重、非负辐射权重、正组织质量、非负沉积能量，以及具齐次束流衰减的正衰减系数 | `FormalChem.NuclearAndRadiochemistry.RadiationDoseShielding.absorbedDose_of_energy_derivative`, `FormalChem.NuclearAndRadiochemistry.RadiationDoseShielding.absorbedDose_uniform`, `FormalChem.NuclearAndRadiochemistry.RadiationDoseShielding.equivalentDose_single` (+22 more) | 未归一化或负权重、非正质量、或非正衰减会使加权剂量界与屏蔽衰减失效 | 按组织与辐射类型均匀沉积且屏蔽层均匀；吸收剂量、当量剂量与有效剂量定义 |
| 7 | `FormalChem.NuclearAndRadiochemistry.RadioactiveCountingStatistics.DetectorCountingAssumptions` | `data` | 290 | — | 10 · `source`, `background`, `duration` | ✓ | Tier 2 | 有限的非负源与背景计数率、由槽极限得到的有限计数测度、非负死时间，以及非扩展活时间读数平衡 | `FormalChem.NuclearAndRadiochemistry.RadioactiveCountingStatistics.binomialSlotLimit`, `FormalChem.NuclearAndRadiochemistry.RadioactiveCountingStatistics.intervalCountLaw`, `FormalChem.NuclearAndRadiochemistry.RadioactiveCountingStatistics.intervalCountMean` (+16 more) | 负计数率、无限计数测度或非正死时间会破坏槽极限、背景修正与活时间平衡 | 探测器损失之前的常定 Poisson 源与背景；有限计数区间上的非扩展死时间 |
| 8 | `FormalChem.NuclearAndRadiochemistry.RadiochemicalYield.RadiochemicalYieldModel` | `data` | 217 | — | 16 · `rate`, `avogadro`, `molarMass` | ✓ | Tier 2 | 衰变率、Avogadro 常数、摩尔质量与放射性质量均为正；载体质量与经历时间非负；回收率落在 `[0, 1]`；探测器效率落在 `(0, 1]` | `FormalChem.NuclearAndRadiochemistry.RadiochemicalYield.trueActivity_of_measured`, `FormalChem.NuclearAndRadiochemistry.RadiochemicalYield.uncorrectedYield_eq`, `FormalChem.NuclearAndRadiochemistry.RadiochemicalYield.decayCorrectedYield_eq` (+23 more) | 效率为零则失去回收信号；子体活度或同位素选择性回收使计数模型失效 | 单母体指数衰变，化学回收与同位素无关且为均匀混合，探测器线性响应 |
| 9 | `FormalChem.NuclearAndRadiochemistry.RadiochemicalYield.IsotopeDilutionAssumptions` | `data` | 283 | `RadiochemicalYieldModel` | 7 · `recovery_pos`, `carrier_pos`, `aliquot` | ✓ | Tier 2 | 在基础放射化学模型之上，回收率与载体质量为正，分取比例落在 `(0, 1]`，半衰期为正且与衰变率一致 | `FormalChem.NuclearAndRadiochemistry.RadiochemicalYield.trueActivity_of_measured`, `FormalChem.NuclearAndRadiochemistry.RadiochemicalYield.uncorrectedYield_eq`, `FormalChem.NuclearAndRadiochemistry.RadiochemicalYield.decayCorrectedYield_eq` (+23 more) | 若回收率为零，稀释反演出现除以零；同位素选择性回收或不具代表性的分取会破坏载体质量反演 | 单一母体指数衰变，线性探测，回收均匀且无同位素选择性 |
<!-- generated:ledger-table:NuclearAndRadiochemistry:end -->

### 4.13 OrganicAndInorganic — 有机与无机化学


<!-- generated:ledger-table:OrganicAndInorganic:begin -->
| # | 结构体（全名） | 类型 | 行号 | 继承 | 字段 | 见证 | 档位 | 适用范围 | 登记模块声明 | 被违反时 | 适用范围窗口 |
|---:|---|---|---:|---|---|---|---|---|---|---|---|
| 1 | `FormalChem.OrganicAndInorganic.GrunwaldWinsteinSolventScale.GrunwaldWinsteinModel` | `data` | 82 | — | 5 · `thermalEnergy`, `thermalEnergy_pos`, `reference` | ✓ | Tier 2 | 热能为正，参考反应电荷分离非零，且其特异（非静电）响应为零 | `FormalChem.OrganicAndInorganic.GrunwaldWinsteinSolventScale.rate_pos`, `FormalChem.OrganicAndInorganic.GrunwaldWinsteinSolventScale.logRateRatio_of_state_energies`, `FormalChem.OrganicAndInorganic.GrunwaldWinsteinSolventScale.ionisingPower_at_standard` (+19 more) | 若参考反应无电荷分离，溶剂标度不度量任何量；特异响应不为零会污染静电标度 | 线性溶剂化能关系，采用静电型参考反应 |
| 2 | `FormalChem.OrganicAndInorganic.HundsRulesTermSymbols.HundsRulesModel` | `prop` | 265 | — | 3 · `below`, `above`, `spectrum` | ✓ | Tier 2 | 占据数相对 `2l+1` 的填充条件，以及允许的 `J` 谱 | `FormalChem.OrganicAndInorganic.HundsRulesTermSymbols.microstate_count`, `FormalChem.OrganicAndInorganic.HundsRulesTermSymbols.shell_generating_function`, `FormalChem.OrganicAndInorganic.HundsRulesTermSymbols.term_dimension` (+14 more) | 若壳层恰好半充满，两个不等式均不严格，基项须由其余规则判定 | Russell–Saunders 耦合，`L`、`S` 良定义且自旋–轨道混合可忽略 |
| 3 | `FormalChem.OrganicAndInorganic.IrvingWilliamsSeries.IrvingWilliamsModel` | `prop` | 86 | — | 8 · `positiveRadius`, `contraction`, `attractive` | ✓ | Tier 2 | 3d 系列离子半径递减，电荷因子为吸引型，水合场与配体场强度中配体高于水，畸变项为正，并满足镍／锌边界条件 | `FormalChem.OrganicAndInorganic.IrvingWilliamsSeries.lfse_double_hump`, `FormalChem.OrganicAndInorganic.IrvingWilliamsSeries.corrected_residual`, `FormalChem.OrganicAndInorganic.IrvingWilliamsSeries.endpoint_residuals` (+13 more) | 若半径不收缩，双峰稳定性序列变平；边界条件正是使 Ni 与 Zn 成为极值的原因 | 3d 过渡系，配体场稳定化加单调半径收缩 |
| 4 | `FormalChem.OrganicAndInorganic.ProchiralityAndStereotopicFaces.ProchiralityModel` | `prop` | 173 | — | 2 · `parentMirror`, `resolved` | ✓ | Tier 1 | 母体结构与其镜像可叠合，两个面的标记为单射 | `FormalChem.OrganicAndInorganic.ProchiralityAndStereotopicFaces.marked_match_iff`, `FormalChem.OrganicAndInorganic.ProchiralityAndStereotopicFaces.homotopic_iff_proper`, `FormalChem.OrganicAndInorganic.ProchiralityAndStereotopicFaces.mirror_superposition_iff_improper` (+13 more) | 若母体手性，两面不是对映异位的，标记不再刻画前手性 | 无；对称性与单射条件 |
| 5 | `FormalChem.OrganicAndInorganic.VSEPRGeometryPrediction.VSEPRGeometryModel` | `prop` | 307 | — | 2 · `bond_pos`, `bond_lt_lone` | ✓ | Tier 2 | 成键电子对排斥为正，孤对电子排斥严格更大 | `FormalChem.OrganicAndInorganic.VSEPRGeometryPrediction.centered_simplex_minimizes`, `FormalChem.OrganicAndInorganic.VSEPRGeometryPrediction.linear_minimum_angle`, `FormalChem.OrganicAndInorganic.VSEPRGeometryPrediction.trigonal_minimum_angle` (+14 more) | 若孤对与成键电子对排斥相同，几何预测退化为理想 VSEPR 形状，孤对压缩效应消失 | VSEPR：电子对排斥序，孤对占据更大空间 |
<!-- generated:ledger-table:OrganicAndInorganic:end -->

### 4.14 PolymerAndSoftMatter — 高分子与软物质


<!-- generated:ledger-table:PolymerAndSoftMatter:begin -->
| # | 结构体（全名） | 类型 | 行号 | 继承 | 字段 | 见证 | 档位 | 适用范围 | 登记模块声明 | 被违反时 | 适用范围窗口 |
|---:|---|---|---:|---|---|---|---|---|---|---|---|
| 1 | `FormalChem.PolymerAndSoftMatter.FloryRehnerSwelling.FloryRehnerModel` | `data` | 59 | `RubberElasticity.RubberElasticityModel` | 6 · `dryVolume`, `solventMolarVolume`, `temperature` | ✓ | Tier 2 | 在橡胶弹性网络模型之上，干体积、溶剂摩尔体积与温度为正 | `FormalChem.PolymerAndSoftMatter.FloryRehnerSwelling.FloryRehnerModel_nonempty`, `FormalChem.PolymerAndSoftMatter.FloryRehnerSwelling.coupling_monomer_count`, `FormalChem.PolymerAndSoftMatter.FloryRehnerSwelling.affine_energy_from_network` (+28 more) | 若溶剂摩尔体积为零，混合项消失，不发生溶胀；高交联密度下仿射网络假设失效 | Flory–Rehner 仿射网络：Gaussian 链加 Flory–Huggins 混合项 |
| 2 | `FormalChem.PolymerAndSoftMatter.FloryRehnerSwelling.SwellingAssumptions` | `data` | 674 | `FloryRehnerModel` | 1 · `chi` | ✓ | Tier 2 | 具有正弹性网络标度与温度无关相互作用参数 χ 的各向同性凝胶 | `FormalChem.PolymerAndSoftMatter.FloryRehnerSwelling.FloryRehnerModel_nonempty`, `FormalChem.PolymerAndSoftMatter.FloryRehnerSwelling.coupling_monomer_count`, `FormalChem.PolymerAndSoftMatter.FloryRehnerSwelling.affine_energy_from_network` (+28 more) | 多分散性或离子效应违反中性均匀模型；唯一性要求 χ ≤ 1/2 | 纯溶剂中的均匀中性网络，聚合物与溶剂体积可加 |
| 3 | `FormalChem.PolymerAndSoftMatter.MaierSaupeNematic.MaierSaupeNematicModel` | `data` | 502 | `ThermalState`, `BoltzmannConstant` | 3 · `U`, `coupling_pos`, `S` | ✓ | Tier 2 | 正热状态与 Boltzmann 常数、正取向耦合 U，以及实取向序参量 S | `FormalChem.PolymerAndSoftMatter.MaierSaupeNematic.finite_grid_weights`, `FormalChem.PolymerAndSoftMatter.MaierSaupeNematic.exponential_self_consistency`, `FormalChem.PolymerAndSoftMatter.MaierSaupeNematic.isotropic_stationary` (+17 more) | 零或负耦合不存在具唯一各向同性高温相的相变；非正温度破坏场 | 平均场 Maier–Saupe 势，物理范围 U > 0 且具热能标度；否则采用无量纲约化变量 |
| 4 | `FormalChem.PolymerAndSoftMatter.PersistenceLength.PersistenceLengthModel` | `data` | 47 | — | 6 · `cosine_mem`, `tangent`, `turn` | ✓ | Tier 2 | 余弦值落在 `(0,1)`，切向量为单位向量，转角固定，转向满足对径对称 | `FormalChem.PolymerAndSoftMatter.PersistenceLength.discrete_tangent_correlation`, `FormalChem.PolymerAndSoftMatter.PersistenceLength.uniform_mesh_correlation`, `FormalChem.PolymerAndSoftMatter.PersistenceLength.discrete_continuum_limit` (+15 more) | 若余弦为 1，链为刚性棒，持续长度发散；若为 0，相邻切向量不相关 | 蠕虫状链离散为定角转向；各向同性环境 |
| 5 | `FormalChem.PolymerAndSoftMatter.RubberElasticity.RubberElasticityModel` | `data` | 45 | `GaussianChainSpring.GaussianChainModel` | 6 · `massDensity`, `strandMolarMass`, `avogadro` | ✓ | Tier 2 | 在高斯链模型之上，质量密度、链段摩尔质量与 Avogadro 数为正 | `FormalChem.PolymerAndSoftMatter.RubberElasticity.RubberElasticityModel_nonempty`, `FormalChem.PolymerAndSoftMatter.RubberElasticity.shearModulus_pos`, `FormalChem.PolymerAndSoftMatter.RubberElasticity.shearModulus_eq_molar` (+25 more) | 若链段摩尔质量无穷大，无网络链，剪切模量为零；大应变下仿射形变假设失效 | 高斯链仿射网络，小至中等应变 |
| 6 | `FormalChem.PolymerAndSoftMatter.SedimentationEquilibrium.SedimentationEquilibriumModel` | `data` | 374 | `ThermalState`, `BoltzmannConstant` | 4 · `C`, `nref`, `amplitude_pos` | ✓ | Tier 2 | 正温度、Boltzmann 常数、剖面幅度与参考浓度 | `FormalChem.PolymerAndSoftMatter.SedimentationEquilibrium.profile_pos`, `FormalChem.PolymerAndSoftMatter.SedimentationEquilibrium.profile_zero`, `FormalChem.PolymerAndSoftMatter.SedimentationEquilibrium.profile_ratio` (+27 more) | 非正幅度或参考浓度会破坏正剖面与 Gibbs 比较；边界占据位于正密度定理之外 | 有限沉降柱，热能 kT 与标量重力及 Stokes–Einstein 输入；闭单纯形边界另行处理 |
| 7 | `FormalChem.PolymerAndSoftMatter.ZimmDynamics.ZimmDynamicsModel` | `data` | 302 | `GaussianChainSpring.GaussianChainModel`, `Chemlib.Foundations.Premises.PositiveTemperature` | 4 · `eta`, `viscosity_pos`, `dragFactor` | ✓ | Tier 2 | 在高斯链模型之上，温度、溶剂黏度与阻力因子为正 | `FormalChem.PolymerAndSoftMatter.ZimmDynamics.center_of_mass_variance`, `FormalChem.PolymerAndSoftMatter.ZimmDynamics.kirkwood_formula`, `FormalChem.PolymerAndSoftMatter.ZimmDynamics.kirkwood_radius_decomposition` (+35 more) | 若阻力因子为零，无流体力学摩擦，弛豫时间消失；Zimm 模型要求良溶剂中的流体力学屏蔽 | Zimm 动力学：稀溶液中的流体力学相互作用，含排除体积的链 |
| 8 | `FormalChem.PolymerAndSoftMatter.ZimmDynamics.ZimmModeAssumptions` | `data` | 359 | — | 14 · `mobilityFactor`, `mobilityFactor_pos`, `springFactor` | ✓ | Tier 2 | 迁移率与弹簧因子为正，并满足迁移率 `L^{1-ν}`、刚度 `L^{-(1+2ν)}`、弛豫速率与寿命的标度律 | `FormalChem.PolymerAndSoftMatter.ZimmDynamics.center_of_mass_variance`, `FormalChem.PolymerAndSoftMatter.ZimmDynamics.kirkwood_formula`, `FormalChem.PolymerAndSoftMatter.ZimmDynamics.kirkwood_radius_decomposition` (+35 more) | 若标度指数改变，模式谱不再是 Zimm 谱，黏弹预测偏移；连续模式展开要求模式数足够多 | Zimm 模式分析：多模式连续极限，含流体力学屏蔽 |
| 9 | `FormalChem.PolymerAndSoftMatter.ZimmDynamics.ZimmViscoelasticAssumptions` | `data` | 627 | — | 4 · `modulus`, `viscosity`, `maxwell_stress` | ✓ | Tier 2 | 模量与黏度由 Maxwell 应力与黏度积分定义，适用于正模式数与正时间 | `FormalChem.PolymerAndSoftMatter.ZimmDynamics.center_of_mass_variance`, `FormalChem.PolymerAndSoftMatter.ZimmDynamics.kirkwood_formula`, `FormalChem.PolymerAndSoftMatter.ZimmDynamics.kirkwood_radius_decomposition` (+35 more) | 若模式求和截断过早，短时模量错误；Maxwell 形式要求单一弛豫谱 | Zimm 黏弹性：对各模式求和，每模式取 Maxwell 弛豫 |
<!-- generated:ledger-table:PolymerAndSoftMatter:end -->

### 4.15 QuantumChemistry — 量子化学


<!-- generated:ledger-table:QuantumChemistry:begin -->
| # | 结构体（全名） | 类型 | 行号 | 继承 | 字段 | 见证 | 档位 | 适用范围 | 登记模块声明 | 被违反时 | 适用范围窗口 |
|---:|---|---|---:|---|---|---|---|---|---|---|---|
| 1 | `FormalChem.QuantumChemistry.CoupledCluster.CoupledClusterAmplitudeModel` | `data` | 129 | — | 5 · `ref`, `H`, `T` | ✓ | Tier 2 | 占据空间上的 Hamiltonian 为 Hermitian，簇算符由参考占据的纯激发构成 | `FormalChem.QuantumChemistry.CoupledCluster.nilpotent_cluster`, `FormalChem.QuantumChemistry.CoupledCluster.finite_exponential`, `FormalChem.QuantumChemistry.CoupledCluster.exponential_inverse` (+22 more) | 若簇算符含参考态的去激发，指数参数化不再是标准 CC 拟设，大小广延性丢失 | 指数参数化簇算符，按激发阶数截断 |
| 2 | `FormalChem.QuantumChemistry.CoupledCluster.CoupledClusterPerturbationModel` | `data` | 507 | — | 9 · `model`, `gap`, `leftSeries` | ✓ | Tier 2 | MP 参考态的轨道能隙为正，幂级数可逆且常数项为 1，参考对角项的一阶与二阶系数为零 | `FormalChem.QuantumChemistry.CoupledCluster.nilpotent_cluster`, `FormalChem.QuantumChemistry.CoupledCluster.finite_exponential`, `FormalChem.QuantumChemistry.CoupledCluster.exponential_inverse` (+22 more) | 若能隙非正，微扰级数出现小分母而发散；若级数乘积不是单位元，逆预解式错误 | 非简并 Møller–Plesset 参考态，HOMO–LUMO 能隙非零 |
| 3 | `FormalChem.QuantumChemistry.CoupledCluster.FragmentSolutionAssumptions` | `prop` | 634 | — | 2 · `clusterDegrees`, `amplitudes` | ✓ | Tier 2 | 片段秩上的截断簇展开，振幅满足片段方程 | `FormalChem.QuantumChemistry.CoupledCluster.nilpotent_cluster`, `FormalChem.QuantumChemistry.CoupledCluster.finite_exponential`, `FormalChem.QuantumChemistry.CoupledCluster.exponential_inverse` (+22 more) | 若截断过于激进，片段能量不是完整簇解的限制，组装结果继承该误差 | 基于片段的 CC，截断秩固定；定域性是关键前提 |
| 4 | `FormalChem.QuantumChemistry.CoupledCluster.CoupledClusterPairModel` | `data` | 45 | — | 4 · `gap`, `v`, `positive` | ✓ | Tier 2 | 对能隙为正，耦合非零 | `FormalChem.QuantumChemistry.CoupledCluster.pair_root_properties`, `FormalChem.QuantumChemistry.CoupledCluster.pair_ci_ground`, `FormalChem.QuantumChemistry.CoupledCluster.cid_is_compression` (+7 more) | 若耦合为零，对解耦、相关能为零；能隙非正则对振幅发散 | 非零能隙的两能级对模型 |
| 5 | `FormalChem.QuantumChemistry.JahnTeller.JahnTellerModel` | `data` | 84 | — | 22 · `degenerate`, `orbital`, `real_orbitals` | ✓ | Tier 2 | 电子简并度至少为 2，实正交轨道矩阵构成不可约表示，振动模式非全对称，到对称平方的包含映射单射，共轭等变，活动方向为实，耦合 Hermitian 且刚度为正 | `FormalChem.QuantumChemistry.JahnTeller.jahn_teller_instability`, `FormalChem.QuantumChemistry.JahnTeller.orbital_block_properties`, `FormalChem.QuantumChemistry.JahnTeller.real_displacement_ray` (+19 more) | 若电子态非简并，无需畸变；全对称模式不能降低对称性（`nontotal` 字段已排除） | 真实简并电子态中的线性振动电子耦合，活动模式非全对称 |
| 6 | `FormalChem.QuantumChemistry.MollerPlesset.MollerPlessetReferenceModel` | `data` | 214 | `Chemlib.QuantumChemistry.BrillouinTheorem.HartreeFockSystem` | 6 · `ε`, `canonical`, `one` | ✓ | Tier 2 | 在轨道基下 Fock 矩阵为对角（正则），给定单、双电子积分数组并满足局域行与对项恒等式 | `FormalChem.QuantumChemistry.MollerPlesset.determinant_normalized`, `FormalChem.QuantumChemistry.MollerPlesset.reference_single_orthogonal`, `FormalChem.QuantumChemistry.MollerPlesset.fock_additive` (+22 more) | 若 Fock 矩阵非对角，MP 分母混入非对角元，二阶能量错误；非正则参考态破坏 Brillouin 条件 | 正则 Hartree–Fock 参考态，能隙非零 |
<!-- generated:ledger-table:QuantumChemistry:end -->

### 4.16 SpectroscopyAndPhotochemistry — 光谱与光化学


<!-- generated:ledger-table:SpectroscopyAndPhotochemistry:begin -->
| # | 结构体（全名） | 类型 | 行号 | 继承 | 字段 | 见证 | 档位 | 适用范围 | 登记模块声明 | 被违反时 | 适用范围窗口 |
|---:|---|---|---:|---|---|---|---|---|---|---|---|
| 1 | `FormalChem.SpectroscopyAndPhotochemistry.HyperfineStructure.HyperfineStructureModel` | `data` | 42 | — | 5 · `twoJ`, `twoI`, `A` | ✓ | Tier 2 | 整数化 `2J`、`2I` 数据，各向同性／各向异性超精细参数与 Landé 因子给定 | `FormalChem.SpectroscopyAndPhotochemistry.HyperfineStructure.mem_allowedTwoF`, `FormalChem.SpectroscopyAndPhotochemistry.HyperfineStructure.card_allowedTwoF`, `FormalChem.SpectroscopyAndPhotochemistry.HyperfineStructure.allowed_iff_channel` (+24 more) | 若核自旋为零，超精细分裂消失，多重峰坍缩为单线 | 弱场（Zeeman）极限下的一阶超精细 Hamiltonian |
| 2 | `FormalChem.SpectroscopyAndPhotochemistry.RamanScattering.RamanScatteringModel` | `data` | 200 | `Chemlib.Foundations.Premises.BoltzmannConstant` | 4 · `ℏ`, `ω`, `hbar_pos` | ✓ | Tier 2 | 约化 Planck 常数、模式频率与 Boltzmann 常数为正 | `FormalChem.SpectroscopyAndPhotochemistry.RamanScattering.stokes_frequency`, `FormalChem.SpectroscopyAndPhotochemistry.RamanScattering.antiStokes_frequency`, `FormalChem.SpectroscopyAndPhotochemistry.RamanScattering.rayleigh_frequency` (+25 more) | 若频率为零，Stokes 与反 Stokes 比发散；模型假定谐振模式与热布居 | 谐振模式、Boltzmann 布居；非共振 Raman |
| 3 | `FormalChem.SpectroscopyAndPhotochemistry.TwoPhotonAbsorption.TwoPhotonAbsorptionModel` | `data` | 89 | — | 9 · `hbar`, `hbar_pos`, `initial` | ✓ | Tier 2 | 约化 Planck 常数为正，两个场频率给定，所有中间态与单光子共振失谐 | `FormalChem.SpectroscopyAndPhotochemistry.TwoPhotonAbsorption.kernel_off_resonance`, `FormalChem.SpectroscopyAndPhotochemistry.TwoPhotonAbsorption.kernel_resonance`, `FormalChem.SpectroscopyAndPhotochemistry.TwoPhotonAbsorption.ordered_integral` (+33 more) | 若某虚能级共振，双光子振幅出现极点，微扰双光子公式失效 | 二阶微扰理论，虚能级远离单光子共振 |
| 4 | `FormalChem.SpectroscopyAndPhotochemistry.TwoPhotonAbsorption.BandAssumptions` | `data` | 168 | — | 10 · `density`, `nonneg`, `measurable_density` | ✓ | Tier 2 | 态密度可测、可积、有界非负，在带中心连续，且存在正能隙把带内态与虚流形分开 | `FormalChem.SpectroscopyAndPhotochemistry.TwoPhotonAbsorption.kernel_off_resonance`, `FormalChem.SpectroscopyAndPhotochemistry.TwoPhotonAbsorption.kernel_resonance`, `FormalChem.SpectroscopyAndPhotochemistry.TwoPhotonAbsorption.ordered_integral` (+33 more) | 若态密度在能隙内非零，分离假设失效，带积分混合共振与非共振贡献 | 与虚流形之间存在能隙的连续态带 |
| 5 | `FormalChem.SpectroscopyAndPhotochemistry.TwoPhotonAbsorption.SecondColorAssumptions` | `data` | 383 | — | 3 · `enterSecond`, `leaveFirst`, `virtualSecond` | ✓ | Tier 2 | 第二色进入与第一色离开的振幅给定，第二色的虚能级失谐 | `FormalChem.SpectroscopyAndPhotochemistry.TwoPhotonAbsorption.kernel_off_resonance`, `FormalChem.SpectroscopyAndPhotochemistry.TwoPhotonAbsorption.kernel_resonance`, `FormalChem.SpectroscopyAndPhotochemistry.TwoPhotonAbsorption.ordered_integral` (+33 more) | 若第二色虚能级共振，微扰双色振幅发散 | 双色微扰展开，中间态远离共振 |
| 6 | `FormalChem.SpectroscopyAndPhotochemistry.TwoPhotonAbsorption.TwoColorBandAssumptions` | `data` | 418 | `BandAssumptions` | 3 · `reverseGap`, `reverseGap_pos`, `reverseSeparated` | ✓ | Tier 2 | 在带假设之上，存在正的反序能隙把反序态分开 | `FormalChem.SpectroscopyAndPhotochemistry.TwoPhotonAbsorption.kernel_off_resonance`, `FormalChem.SpectroscopyAndPhotochemistry.TwoPhotonAbsorption.kernel_resonance`, `FormalChem.SpectroscopyAndPhotochemistry.TwoPhotonAbsorption.ordered_integral` (+33 more) | 若反序能隙为零，反序带积分与虚流形重叠，双色因子化失效 | 双色带模型，两种次序均被能隙分离 |
| 7 | `FormalChem.SpectroscopyAndPhotochemistry.TwoPhotonAbsorption.BeamAssumptions` | `data` | 457 | — | 4 · `c`, `epsilon`, `c_pos` | ✓ | Tier 2 | 光速为正，双光子吸收系数为正 | `FormalChem.SpectroscopyAndPhotochemistry.TwoPhotonAbsorption.kernel_off_resonance`, `FormalChem.SpectroscopyAndPhotochemistry.TwoPhotonAbsorption.kernel_resonance`, `FormalChem.SpectroscopyAndPhotochemistry.TwoPhotonAbsorption.ordered_integral` (+33 more) | 若系数为零，无双光子吸收，强度规律退化为线性传播 | 弱非线性区间：光束传播，双光子系数为微扰量 |
| 8 | `FormalChem.SpectroscopyAndPhotochemistry.TwoPhotonAbsorption.ParityAssumptions` | `data` | 577 | — | 3 · `even`, `dipole`, `odd` | ✓ | Tier 2 | 存在宇称分级，偶极算符在其下为奇 | `FormalChem.SpectroscopyAndPhotochemistry.TwoPhotonAbsorption.kernel_off_resonance`, `FormalChem.SpectroscopyAndPhotochemistry.TwoPhotonAbsorption.kernel_resonance`, `FormalChem.SpectroscopyAndPhotochemistry.TwoPhotonAbsorption.ordered_integral` (+33 more) | 若偶极在宇称下为偶，双光子选律将与单光子相同，g↔g 跃迁由允许变为禁阻 | 具有反演对称性（中心对称发色团）且宇称良定的体系 |
| 9 | `FormalChem.SpectroscopyAndPhotochemistry.TwoPhotonAbsorption.ThreeLevelAssumptions` | `data` | 620 | — | 10 · `hbar`, `omega`, `middleEnergy` | ✓ | Tier 2 | 约化 Planck 常数与场频率为正，中间能级失谐，下／上偶极非零 | `FormalChem.SpectroscopyAndPhotochemistry.TwoPhotonAbsorption.kernel_off_resonance`, `FormalChem.SpectroscopyAndPhotochemistry.TwoPhotonAbsorption.kernel_resonance`, `FormalChem.SpectroscopyAndPhotochemistry.TwoPhotonAbsorption.ordered_integral` (+33 more) | 若中间能级共振，有效三能级模型出现极点；偶极为零则该支路解耦 | 三能级模型，中间态远离共振 |
<!-- generated:ledger-table:SpectroscopyAndPhotochemistry:end -->

### 4.17 StatisticalMechanics — 统计力学


<!-- generated:ledger-table:StatisticalMechanics:begin -->
| # | 结构体（全名） | 类型 | 行号 | 继承 | 字段 | 见证 | 档位 | 适用范围 | 登记模块声明 | 被违反时 | 适用范围窗口 |
|---:|---|---|---:|---|---|---|---|---|---|---|---|
| 1 | `FormalChem.StatisticalMechanics.LatticeGas.LatticeGasModel` | `prop` | 308 | — | 5 · `coordination_pos`, `attraction_pos`, `boltzmann_pos` | ✓ | Tier 2 | 配位数、吸引相互作用、Boltzmann 常数、温度与参考压力为正 | `FormalChem.StatisticalMechanics.LatticeGas.spin_eq`, `FormalChem.StatisticalMechanics.LatticeGas.hamiltonian_correspondence`, `FormalChem.StatisticalMechanics.LatticeGas.regular_hamiltonian` (+26 more) | 若吸引为零，格点气为理想气，共存穹顶消失；平均场处理忽略涨落 | 平均场格点气，配位数 `z`，均匀相互作用 `ε` |
| 2 | `FormalChem.StatisticalMechanics.NonequilibriumWork.NonequilibriumWorkModel` | `data` | 106 | — | 12 · `volume`, `beta`, `beta_pos` | ✓ | Tier 2 | 逆温度为正，初末系综为规范系综，流保持测度，时间反演为对合且保测度、保持两个能量函数 | `FormalChem.StatisticalMechanics.NonequilibriumWork.Canonical.measurable_density`, `FormalChem.StatisticalMechanics.NonequilibriumWork.Canonical.density_pos`, `FormalChem.StatisticalMechanics.NonequilibriumWork.Canonical.density_integral` (+45 more) | `liouville` 字段要求流保持**相空间体积测度 `volume`**，而 Jarzynski 期望所用的正则初始概率测度 `initial.law` 是在同一 `volume` 上按 Boltzmann 密度加权得到的；若流不保持相空间体积 `volume`，源码证明中依赖 `liouville` 的保测度换元步骤即失去依据；缺少反演下的偶性则逆过程识别失效 | 具良定时间反演与规范端点的 Hamilton／恒温驱动过程 |
| 3 | `FormalChem.StatisticalMechanics.NonequilibriumWork.FiniteProtocol.FiniteProtocolModel` | `data` | 381 | — | 8 · `beta`, `beta_pos`, `initial` | ✓ | Tier 2 | 逆温度为正，初末能量定义在有限状态空间上，转移核双随机 | `FormalChem.StatisticalMechanics.NonequilibriumWork.Canonical.measurable_density`, `FormalChem.StatisticalMechanics.NonequilibriumWork.Canonical.density_pos`, `FormalChem.StatisticalMechanics.NonequilibriumWork.Canonical.density_integral` (+45 more) | 若转移核非双随机，逆核不归一，涨落定理出现边界项 | 有限状态随机驱动，转移核双随机（保测度） |
| 4 | `FormalChem.StatisticalMechanics.NonequilibriumWork.TranslatingTrap.TranslatingTrapModel` | `data` | 525 | — | 7 · `beta`, `mass`, `stiffness` | ✓ | Tier 2 | 逆温度、质量与刚度为正，谐振驱动体系，控制参数存在平移 | `FormalChem.StatisticalMechanics.NonequilibriumWork.Canonical.measurable_density`, `FormalChem.StatisticalMechanics.NonequilibriumWork.Canonical.density_pos`, `FormalChem.StatisticalMechanics.NonequilibriumWork.Canonical.density_integral` (+45 more) | 若刚度为零，势能平坦，功统计退化；谐振形式正是功分布为 Gaussian 的原因 | 控制参数随时间变化的驱动谐振子 |
| 5 | `FormalChem.StatisticalMechanics.StructureFactor.StructureFactorModel` | `data` | 347 | `PositiveTemperature`, `BoltzmannConstant` | 17 · `Z`, `β`, `μ` | ✓ | Tier 2 | 巨正则定义域内 `μ < upper`，逆温度关系 `kB·T·β = 1`，密度与体积为正，总相关函数可积，并满足均值、Gibbs–Duhem 与对计数恒等式 | `FormalChem.StatisticalMechanics.StructureFactor.structureFactor_eq_integral`, `FormalChem.StatisticalMechanics.StructureFactor.structureFactor_fourier`, `FormalChem.StatisticalMechanics.StructureFactor.structureFactor_even` (+27 more) | 若 `kB·T·β ≠ 1`，热力学温度与统计温度标度不一致，涨落恒等式标度错误；相关函数不可积则结构因子无定义 | 巨正则系综中的均匀流体，相关函数可积 |
<!-- generated:ledger-table:StatisticalMechanics:end -->

### 4.18 Structure — 结构


<!-- generated:ledger-table:Structure:begin -->
| # | 结构体（全名） | 类型 | 行号 | 继承 | 字段 | 见证 | 档位 | 适用范围 | 登记模块声明 | 被违反时 | 适用范围窗口 |
|---:|---|---|---:|---|---|---|---|---|---|---|---|
| 1 | `FormalChem.Structure.StereoisomerCounting.StereoisomerCountingModel` | `prop` | 48 | — | 1 · `index_two` | ✓ | Tier 1 | 子群指数恰为 2，用以区分非手性（保向）部分 | `FormalChem.Structure.StereoisomerCounting.mirror_fibre`, `FormalChem.Structure.StereoisomerCounting.mirror_eq_iff`, `FormalChem.Structure.StereoisomerCounting.mirror_multiplicity` (+25 more) | 若子群指数不为 2，手性／非手性划分不对应二层陪集空间，立体异构体计数重复 | 无；指数为 2 的对称结构 |
| 2 | `FormalChem.Structure.TreeIsomorphism.TreeIsomorphismModel` | `data` | 67 | — | 3 · `graph`, `tree`, `label` | ✓ | Tier 1 | 图为树且顶点标记有限 | `FormalChem.Structure.TreeIsomorphism.avoid_iff_reachable_induce`, `FormalChem.Structure.TreeIsomorphism.isCentroid_iff`, `FormalChem.Structure.TreeIsomorphism.centroid_exists` (+15 more) | 若图含环，树同构算法不构成规范形式，不同树可能共享同一编码 | 无；树结构 |
| 3 | `FormalChem.Structure.ValenceConstraints.ValenceConstraintModel` | `prop` | 40 | — | 1 · `degree_le` | ✓ | Tier 2 | 每个顶点的图度数不超过给定价数 | `FormalChem.Structure.ValenceConstraints.handshaking`, `FormalChem.Structure.ValenceConstraints.carbon_maxDegree_le_four`, `FormalChem.Structure.ValenceConstraints.valence_balance` (+20 more) | 若某顶点超过价数，分子在化学上不可实现，可接受结构计数将高估 | 价键规则区间：配位数 1–4 |
| 4 | `FormalChem.Structure.ValenceConstraints.OrganicValenceConstraintModel` | `prop` | 195 | — | 1 · `bondOrder_le` | ✓ | Tier 2 | 每个顶点的度数加相邻键级超出量不超过原子价数 | `FormalChem.Structure.ValenceConstraints.handshaking`, `FormalChem.Structure.ValenceConstraints.carbon_maxDegree_le_four`, `FormalChem.Structure.ValenceConstraints.valence_balance` (+20 more) | 若忽略键级超出量，不饱和原子会被当作饱和处理，枚举计数不再满足价键约束 | 分子图上键级取 1–3（单键／双键／三键） |
<!-- generated:ledger-table:Structure:end -->

### 4.19 SurfaceAndCatalysis — 表面与催化


<!-- generated:ledger-table:SurfaceAndCatalysis:begin -->
| # | 结构体（全名） | 类型 | 行号 | 继承 | 字段 | 见证 | 档位 | 适用范围 | 登记模块声明 | 被违反时 | 适用范围窗口 |
|---:|---|---|---:|---|---|---|---|---|---|---|---|
| 1 | `FormalChem.SurfaceAndCatalysis.BETIsotherm.BETIsothermModel` | `data` | 67 | — | 11 · `c`, `x`, `capacity` | ✓ | Tier 2 | BET 常数 `c` 为正，单层容量为正，压力比 `x ∈ (0,1)`，层平衡为 `occupied 0 = c·x·vacant`、`occupied (n+1) = x·occupied n`，且归一化 `∑ occupied = 1 − vacant` | `FormalChem.SurfaceAndCatalysis.BETIsotherm.betIsothermModel_nonempty`, `FormalChem.SurfaceAndCatalysis.BETIsotherm.layerFractions_of_balance`, `FormalChem.SurfaceAndCatalysis.BETIsotherm.coverage_of_layer_balance` (+18 more) | 当 `x ≥ 1` 时几何级数发散，不存在有限多层覆盖；`c` 非正会反转首层偏好 | 多层 BET 吸附，各层凝结比 `x` 相同，无毛细凝聚 |
| 2 | `FormalChem.SurfaceAndCatalysis.BellEvansPolanyi.BellEvansPolanyiModel` | `data` | 83 | `ThermalState` | 6 · `ΔS`, `Af`, `Ar` | ✓ | Tier 2 | `R`、`T` 与正逆指前因子为正，且指前因子比由熵变固定 | `FormalChem.SurfaceAndCatalysis.BellEvansPolanyi.reverseBarrier_eq`, `FormalChem.SurfaceAndCatalysis.BellEvansPolanyi.reverseBarrier_pos_iff`, `FormalChem.SurfaceAndCatalysis.BellEvansPolanyi.barriers_under_reversal` (+22 more) | 若指前因子比不等于 `ΔS/R` 的指数，B–E–P 关系失去热力学自洽性，势垒偏移 | 线性 B–E–P 关系，指前因子比与熵自洽 |
| 3 | `FormalChem.SurfaceAndCatalysis.Deactivation.DeactivationModel` | `prop` | 50 | — | 2 · `fresh`, `loss` | ✓ | Tier 2 | 初始活性为 1，活性按一级规律衰减 | `FormalChem.SurfaceAndCatalysis.Deactivation.firstOrder_exp_solution`, `FormalChem.SurfaceAndCatalysis.Deactivation.firstOrder_unique`, `FormalChem.SurfaceAndCatalysis.Deactivation.firstOrder_forwardSolution` (+14 more) | 若衰减非一级，活性衰减不是指数型；速率常数为零则不失活 | 一级催化剂失活（积炭或烧结），单一衰减常数 |
| 4 | `FormalChem.SurfaceAndCatalysis.SabatierOptimum.SabatierOptimumModel` | `data` | 61 | `ThermalState` | 12 · `a`, `b`, `A₁` | ✓ | Tier 2 | 标度参数 `a`、`b` 与指前因子 `A₁`、`A₂` 为正，`R`、`T` 为正 | `FormalChem.SurfaceAndCatalysis.SabatierOptimum.tof_eq_series`, `FormalChem.SurfaceAndCatalysis.SabatierOptimum.tof_eq_inv_wait`, `FormalChem.SurfaceAndCatalysis.SabatierOptimum.balance_iff_optimum` (+19 more) | 若标度参数为零，火山曲线变平，不存在最优；线性标度关系本身即模型假设 | Sabatier 火山曲线：关键中间体吸附能之间的线性标度关系 |
<!-- generated:ledger-table:SurfaceAndCatalysis:end -->

### 4.20 Thermodynamics — 热力学


<!-- generated:ledger-table:Thermodynamics:begin -->
| # | 结构体（全名） | 类型 | 行号 | 继承 | 字段 | 见证 | 档位 | 适用范围 | 登记模块声明 | 被违反时 | 适用范围窗口 |
|---:|---|---|---:|---|---|---|---|---|---|---|---|
| 1 | `FormalChem.Thermodynamics.JouleThomson.JouleThomsonModel` | `prop` | 215 | — | 5 · `continuous`, `enthalpy_eq`, `smooth` | ✓ | Tier 2 | 等焓曲线 `θ` 在 `[lo,hi]` 上连续，内部点处 Gibbs 焓光滑、`θ` 可微，且内部热容非零 | `FormalChem.Thermodynamics.JouleThomson.entropy_pressure_partial`, `FormalChem.Thermodynamics.JouleThomson.enthalpy_pressure_partial`, `FormalChem.Thermodynamics.JouleThomson.gibbsChart_enthalpy_response` (+20 more) | 若热容为零，Joule–Thomson 系数 `(T ∂V/∂T − V)/Cp` 发散，符号改变（转化曲线）失去意义 | 近理想气体极限：转化温度即偏离理想性变号之处 |
<!-- generated:ledger-table:Thermodynamics:end -->

## 5. 保真度审查

审查对每个模块回答三个问题：每条物理前提是否显式、前提集合是否可满足、每条结论的强度是否与其前提匹配。

### 5.1 前提是否显式

全部 **308** 个库模块均带有 `## Physical Scope` 文档串小节（100.0%），且全部 **82 个含前提模块**均满足由 `scripts/check_repo.py` 强制校验的五点式 `## Physical Scope` 规范（`formalchem.toml` 中 `require_five_point_physical_scope_for_core = true`）。

### 5.2 前提集合是否可满足

> 说明：以下数字由对当前源码的只读扫描逐条目核对得出，口径在每段开头标明。

可满足性由同文件内零前置参数的公开声明作见证：该声明的陈述构造、定义或断言存在前提结构体的居民。按三种口径分别报告，三项均已达到 **100.0%**。

**（1）领域特定前提结构体口径。** `v0.12.0` 改名之后，82 个含前提模块中共有 82 个领域特定前提结构体，分布于 78 个模块（`StatisticalMechanics/NonequilibriumWork` 一个模块即声明 3 个——`NonequilibriumWorkModel`、`FiniteProtocolModel` 与 `TranslatingTrapModel`——`QuantumChemistry/CoupledCluster` 与 `Structure/ValenceConstraints` 两个模块各声明 2 个；且 `Dynamics`、`Electrochemistry`、`NuclearAndRadiochemistry`、`PolymerAndSoftMatter`、`QuantumChemistry`、`SpectroscopyAndPhotochemistry`、`StatisticalMechanics`、`Structure` 等域存在同一模块多个前提结构体的情形），另有 4 个模块（`ChemicalEngineering/PinchAnalysis`、`Composition/MultiPointFalsification`、`ComputationalChemistry/MolecularDynamics`、`NuclearAndRadiochemistry/RadioactiveCountingStatistics`）仅声明后缀命名前提结构体。**全部 82 个（100.0%）具备同文件公开见证，无一缺证。**

- 全部 82 个均由零前置参数声明的直接构造给出：`Nonempty` 定理、存在见证定理（`∃ ..., <Structure> ...`）、结论本身为前提结构体项的定理，或具体模型 `def`。代表性实例包括 `def binaryModel (a z : ℝ) (ha : 1 < a) (hz : z ∈ Ioo 0 1) : UnderwoodRefluxModel Bool`（`ChemicalEngineering/UnderwoodReflux:382`）；`def unitChain : FreelyJointedChainModel`（`Chemlib/PolymerAndSoftMatter/FreelyJointedChain:339`）；`theorem AdiabaticReactorModel_nonempty : Nonempty AdiabaticReactorModel`（`ChemicalEngineering/AdiabaticReactor:430`）；`theorem model_witness : GaussianIntegralModel 1 1 1`（`ComputationalChemistry/GaussianIntegrals:774`）；`theorem IrvingWilliamsModel_satisfiable : ∃ p, IrvingWilliamsModel p`（`OrganicAndInorganic/IrvingWilliamsSeries:222`）；以及结论包含前提结构体项的合取式定理（`AnalyticalChemistry/PolyproticSpeciationAndTitration.separated_diprotic_counterexample:505`）。`ComputationalChemistry/KernelMachineLearningPotentials` 则在零前置参数的 `theorem covariance_only_counterexample`（`:444`）中给出该结构体的见证。
- `Dynamics/HopfBifurcation.HopfBifurcationModel` 由零前置参数的公开定理 `HopfBifurcationModel_nonempty : ∃ F, Nonempty (HopfBifurcationModel F)`（`Dynamics/HopfBifurcation/Model.lean:498`）直接见证；公开构造子 `def radialFamily_model (d a b w c : ℝ) (hd : d ≠ 0) (ha : a ≠ 0) (hw : 0 < w) : HopfBifurcationModel (radialFamily d a b w c)`（`:473`）为具体数据构造居民，零前置参数的公开定理 `supercritical_quintic`（`Dynamics/HopfBifurcation/OrbitalStability.lean:164`）、`subcritical_quintic`（`:169`）与 `spatial_suspension_attracting`（`Dynamics/HopfBifurcation.lean:647`）以显式实参实例化该构造子。

**（2）全部前提结构体口径。** **102** 个前提结构体中，**全部 102 个（100.0%）具备同文件公开见证**（含 82 个领域特定前提结构体的直接零参数见证——即 `v0.12.0` 中取代通用 `ModelAssumptions` 结构体的前提结构体——以及其余后缀命名前提结构体的 20 个直接零参数见证）。除 82 个领域特定结构体与此前已有见证的 3 个后缀命名结构体（`Dynamics/CenterManifold.ODEAssumptions`、`Dynamics/CenterManifold.RateAssumptions`、`SpectroscopyAndPhotochemistry/TwoPhotonAbsorption.ThreeLevelAssumptions`）外，其余 **17** 个后缀命名结构体均已补充零参数公开见证定理并在 `formalization.yaml` 中登记：

- `Composition/MultiPointFalsification.TwoPointObservationAssumptions` —— `twoPointObservationAssumptions_nonempty`；
- `Electrochemistry/DonnanEquilibrium.MembraneAssumptions` —— `membraneAssumptions_witness`；
- `ComputationalChemistry/MolecularDynamics.MassAssumptions` —— `massAssumptions_nonempty`；
- `NuclearAndRadiochemistry/RadiochemicalYield.IsotopeDilutionAssumptions` —— `isotopeDilutionAssumptions_nonempty`；
- `Dynamics/HopfBifurcation.FlowAssumptions` —— `flowAssumptions_nonempty`；
- `PolymerAndSoftMatter/ZimmDynamics.ZimmModeAssumptions`、`ZimmViscoelasticAssumptions` —— `zimmModeAssumptions_nonempty`、`zimmViscoelasticAssumptions_nonempty`；
- `QuantumChemistry/CoupledCluster.FragmentSolutionAssumptions` —— `fragmentSolutionAssumptions_nonempty`；
- `SpectroscopyAndPhotochemistry/TwoPhotonAbsorption.BandAssumptions`、`SecondColorAssumptions`、`TwoColorBandAssumptions`、`BeamAssumptions`、`ParityAssumptions` —— `bandAssumptions_nonempty`、`secondColorAssumptions_nonempty`、`twoColorBandAssumptions_nonempty`、`beamAssumptions_nonempty`、`parityAssumptions_nonempty`；
- `ChemicalEngineering/PinchAnalysis.PinchNetworkAssumptions` —— `pinchNetwork_nonempty`；
- `NuclearAndRadiochemistry/RadiationDoseShielding.DoseWeightingAssumptions` —— `doseWeighting_nonempty`；
- `NuclearAndRadiochemistry/RadioactiveCountingStatistics.DetectorCountingAssumptions` —— `detectorCounting_nonempty`；
- `PolymerAndSoftMatter/FloryRehnerSwelling.SwellingAssumptions` —— `swellingAssumptions_nonempty`。

全库剩余缺少同文件公开零参数见证的前提结构体数为 **0**。

**（3）模块口径。** **全部 82 个含前提模块（100.0%）** 中的每一个前提结构体均具备同文件公开零参数见证。

### 5.3 结论强度是否与前提匹配

审计寻找那种表述为无条件、实际依赖第 2 层前提的结论。抽查对象是名称中直接声明某条定律的模块：`Chemlib/Kinetics/ArrheniusLaw`（陈述以 `0 < A`、`0 < R`、`0 < T` 为条件，单调性与曲率结论分别陈述，模块文档串明确排除弯曲的 Arrhenius 图）、`Chemlib/Electrochemistry/NernstEquation`（对数要求 `0 < Q`，斜率要求 `0 < n` 与 `0 < F`）、`Chemlib/ChemicalEngineering/HenryLaw`（已晋升至上游 `chemlib`：平衡结论在 `pressure_eq_henry_mul_activity` 的签名中逐条列出 `0 < R`、`0 < T`、`0 < pRef`、`0 < p`、`0 < a` 与显式的 `Equilibrium` 假设，而 `henryEquilibrium_bridge` 以 `m : HenryEquilibriumModel` 为参数，由 `m` 所带的局部极小条件推出 `Equilibrium`，再调用 `pressure_eq_henry_mul_activity` 得到压力等式）、`SurfaceAndCatalysis/BETIsotherm`（`coverage_of_layer_balance` 对 `M : BETIsothermModel` 量化，因而继承 `0 < x < 1`）、`Chemlib/MaterialsAndSolidState/DulongPetit`（定值热容以 `0 < T` 陈述，经典极限在模块文档串中说明）。

**没有任何条目被标记为 `downgrade_required`。** 成因是结构性的，而非措辞上的克制：一条定理的前提由其 Lean 签名直接判定。模型级结论引入前提的方式有两种，或以显式参数接收该模块的前提结构体（如 `HenryEquilibriumModel`），或直接把正性与平衡假设逐条列在签名里——`HenryLaw.pressure_eq_henry_mul_activity` 接收 `hR`、`hT`、`hpRef`、`hp`、`ha` 与显式的 `Equilibrium` 假设，而 `HenryLaw.henryEquilibrium_bridge` 接收 `m : HenryEquilibriumModel`，把局部极小条件化为驻点条件，经 `stationary_iff_equal_potentials` 从驻点条件推出两相化学势相等，再结合结构体中记录的两相模型式 `m.gas_model` 与 `m.liquid_model` 得到 `Equilibrium`，随后应用 `pressure_eq_henry_mul_activity`。两种形式下第 2 层的前提都在定理类型中显式出现而非隐含在定义内，因此必然进入每条模型级定理的结论类型。同模块的基础定义与工具恒等式可以不依赖该结构体陈述——`同模块登记声明` 一列列出的是该模块登记的全部声明，而非筛选后的依赖集合——但它们本身不承载第 2 层结论。残余风险在于某条前提在陈述中的有效区间宽于其物理上成立的区间——`适用条件` 与 `有效区间` 两列的存在正是为了让这种错配可见。今后若发现此类错配，必须标记 `downgrade_required` 并交由专门修订处理。

## 6. 共享前提迁移登记

本表列出当前 `FormalChem` 中直接或传递继承上游共享底座 `Chemlib/Foundations/Premises.lean` 的 18 个活跃结构体（共继承 82 个底座字段，与 §2 汇总表一致）。此前上移至上游的共享底座模块（`v0.5.0`、`v0.9.0`、`v0.13.0`）现由 `FormalChem/chemlib` 维护，另有 5 个仅做标量正性包装的孤立样板壳（`EnzymeTemperatureOptimum`、`CyclohexaneConformersAndAValues`、`RadicalHalogenationSelectivity`、`KineticTheory`、`RigidRotor`）已退场并改由定理签名直接承载前提；其中 `EnzymeTemperatureOptimum` 后续上移至上游 `Chemlib` 并采用了捆绑且带见证的前提结构体（`EnzymeThermalModel`）。PR #157 退场了其余未被消费的 `ModelAssumptions` 样板外壳，其中包括 5 个继承共享底座的结构体（`Biochemistry/NucleicAcidMelting`、`NuclearAndRadiochemistry/MossbauerRecoilFreeFraction`、`PolymerAndSoftMatter/SmoluchowskiCoagulation`、`StatisticalMechanics/PlanckRadiation`、`SurfaceAndCatalysis/AdsorptionVanHoff`）；其余保留的通用 `ModelAssumptions` 名称已在 `v0.12.0` 中改名为领域特定前提结构体，下表列出当前生效名称，因此本地追踪的结构体数为 18 条，序号重新连续编为 1–18。

| # | 域／模块 | 结构体 | 继承方式 | 保留本地字段 | 继承底座字段 | 父结构体 | 字段对账 | 状态 |
|---:|---|---|---|---:|---:|---|---|---|
| 1 | `AnalyticalChemistry/RedoxIndicatorTransition` | `RedoxIndicatorTransitionModel` | 直接继承 | `1` | `6` | `ThermalState` + `FaradayConstant` | 1 + 6 = 7 | 已启用 |
| 2 | `Biochemistry/OsmoticVirial` | `OsmoticVirialEquationModel` | 直接继承 | `20` | `2` | `PositiveTemperature` | 20 + 2 = 22 | 已启用 |
| 3 | `ChemicalEngineering/AdiabaticReactor` | `AdiabaticReactorModel` | 直接继承 | `11` | `4` | `ThermalState` | 11 + 4 = 15 | 已启用 |
| 4 | `ChemicalEngineering/ReactionEnthalpy` | `ReactionEnthalpyModel` | 直接继承 | `5` | `2` | `PositiveAmount` | 5 + 2 = 7 | 已启用 |
| 5 | `ComputationalChemistry/NormalModesThermochemistry` | `NormalModesThermochemistryModel` | 直接继承 | `2` | `8` | `ThermalState` + `PlanckConstant` + `BoltzmannConstant` | 2 + 8 = 10 | 已启用 |
| 6 | `Electrochemistry/DonnanEquilibrium` | `DonnanEquilibriumModel` | 直接继承 | `0` | `6` | `ThermalState` + `FaradayConstant` | 0 + 6 = 6 | 已启用 |
| 7 | `Electrochemistry/RandlesSevcik` | `RandlesSevcikModel` | 直接继承 | `8` | `6` | `ThermalState` + `FaradayConstant` | 8 + 6 = 14 | 已启用 |
| 8 | `Electrochemistry/WarburgImpedance` | `WarburgImpedanceModel` | 传递继承 | `4` | `6` | `RandlesSevcik.RandlesSevcikModel` | 4 + 6 = 10 | 已启用 |
| 9 | `Electrochemistry/DonnanEquilibrium` | `MembraneAssumptions` | 传递继承 | `14` | `6` | `DonnanEquilibriumModel`（`ThermalState` + `FaradayConstant`） | 14 + 6 = 20 | 已启用 |
| 10 | `EnvironmentalAndGeochemistry/GasParticlePartitioning` | `GasParticlePartitioningModel` | 直接继承 | `24` | `4` | `ThermalState` | 24 + 4 = 28 | 已启用 |
| 11 | `EnvironmentalAndGeochemistry/KohlerActivation` | `KohlerActivationModel` | 直接继承 | `22` | `4` | `ThermalState` | 22 + 4 = 26 | 已启用 |
| 12 | `PolymerAndSoftMatter/MaierSaupeNematic` | `MaierSaupeNematicModel` | 直接继承 | `3` | `6` | `ThermalState` + `BoltzmannConstant` | 3 + 6 = 9 | 已启用 |
| 13 | `PolymerAndSoftMatter/SedimentationEquilibrium` | `SedimentationEquilibriumModel` | 直接继承 | `4` | `6` | `ThermalState` + `BoltzmannConstant` | 4 + 6 = 10 | 已启用 |
| 14 | `PolymerAndSoftMatter/ZimmDynamics` | `ZimmDynamicsModel` | 直接继承 | `4` | `2` | `PositiveTemperature`（另含上游 `GaussianChainSpring.GaussianChainModel`） | 4 + 2 = 6 | 已启用 |
| 15 | `SpectroscopyAndPhotochemistry/RamanScattering` | `RamanScatteringModel` | 直接继承 | `4` | `2` | `BoltzmannConstant` | 4 + 2 = 6 | 已启用 |
| 16 | `StatisticalMechanics/StructureFactor` | `StructureFactorModel` | 直接继承 | `17` | `4` | `PositiveTemperature` + `BoltzmannConstant` | 17 + 4 = 21 | 已启用 |
| 17 | `SurfaceAndCatalysis/BellEvansPolanyi` | `BellEvansPolanyiModel` | 直接继承 | `6` | `4` | `ThermalState` | 6 + 4 = 10 | 已启用 |
| 18 | `SurfaceAndCatalysis/SabatierOptimum` | `SabatierOptimumModel` | 直接继承 | `12` | `4` | `ThermalState` | 12 + 4 = 16 | 已启用 |

## 7. 维护

- `formalization.yaml` 仍是声明的唯一机器可读来源；本账目引用它，不把它的数据复制成第二来源。
- 重新生成各表是只读操作：重跑 §1.5 的抽取协议，比对结构体数、各域字段合计与模块集合。任何差异都意味着前提面发生变化，须按此审查。
- 新增结构体须先在本账目登记，再在域目录中登记；未命名或未记录的前提无法审计。仅当实质性定理直接消费该结构体、下游模块依赖它，或它打包了耦合的物理/正则性约束时才新建前提结构体；对于简单的标量正性条件（`0 < x`），直接写在定理签名中或复用 `Chemlib.Foundations.Premises`，不再补写仅作转发的 `modelAssumptions_bridge` 样板包装。
- 修改第 2 层前提须在同一次改动中更新三列：`适用条件`、`同模块登记声明`、`失效后果`。
- 缺口已被补上的第 3 层条目移入第 2 层，并在审计表中记录新的推导。
