# FormalChem 路线图

> 中文译本，对应英文 [`ROADMAP.md`](ROADMAP.md)，以英文版为准。
> 同步标记：与英文页同提交维护。

FormalChem 为整个理论、计算与数学化学构建机器校验的 Lean 4 基础。本页记录项目当前所在位置、下一步计划，以及采纳外部工作时遵循的规则。已验证内容与逐域细节见 [`README.zh-CN.md`](README.zh-CN.md) 与 [`docs/zh-CN/domains.md`](docs/zh-CN/domains.md)；本页不复述定理计数。

科学范围是 **19 个域**，对齐 IUPAC 分部与 ACS 技术分类，另加 `Composition` 接口域与 `Megatheorems`、`Meta` 两个基础设施命名空间——共 22 个域，登记于 [`formalization.yaml`](formalization.yaml)，并在 [`ChemPaperLib/Meta/Status.lean`](ChemPaperLib/Meta/Status.lean) 中镜像。

### 域分层

22 个命名空间与目录枚举保持不变。为便于导航，仓库把它们分为四层，[README 覆盖表](README.zh-CN.md)与[域目录](docs/zh-CN/domains.md)使用同一分组。

| 层 | 域 |
|---|---|
| **1. 数学与系统底座**（4） | `Foundations`、`Dynamics`、`Megatheorems`、`Meta`；二期规划的 `Composition` 接口属于本层 |
| **2. 核心物理与理论化学**（6） | `Structure`、`QuantumChemistry`、`Thermodynamics`、`StatisticalMechanics`、`Kinetics`、`SpectroscopyAndPhotochemistry` |
| **3. 化学分支与计算**（5） | `OrganicAndInorganic`、`AnalyticalChemistry`、`Biochemistry`、`NuclearAndRadiochemistry`、`ComputationalChemistry` |
| **4. 材料、界面与应用化学**（6） | `SurfaceAndCatalysis`、`Electrochemistry`、`MaterialsAndSolidState`、`PolymerAndSoftMatter`、`ChemicalEngineering`、`EnvironmentalAndGeochemistry` |

`Dynamics` 刻意归入第 1 层：前向轨迹词汇、不变性结论与 Lyapunov 工具被动力学、催化与箱室模型复用，归到某个化学分支会误述它的作用。

---

## 生态定位与上游评估

FormalChem 旨在与 Lean 4 科学生态互操作，而不是把它切碎；同时要对"究竟检查过什么"保持诚实。二者存在张力，解法是固定的评估流程，并把结论记在读者能查到的位置。

### 上游评估与独立复现政策

以下条件适用于新增依赖和上游验证声明。当前依赖表记录本仓使用的代码与已有记录支持的检查范围。

1. **许可与溯源。** 上游仓库中存在明确的 Apache-2.0 或 MIT `LICENSE`，并在 `ATTRIBUTION.md` 或 `NOTICE` 中记录固定的 commit SHA。许可未声明、非商业或限制 AI 使用的条款一律排除；许可排除是技术兼容性判断，不是对工作本身的评价。
2. **独立语义审查。** 与上游项目无渊源史的审查者核对其定义与定理陈述是否忠实于背后的化学与数学，排查隐藏假设、退化定义、未声明前提与概念漂移。
3. **本地复现与内核审计。** FormalChem 在本地构建该固定提交并重新核验：定理种类、定义模块、`standard_only` 公理集，以及不存在 `sorry`、`admit`、`unsafe`、`implemented_by`、`native_decide`、`import all`、`@[csimp]`、`@[extern]`。合法含 `sorry` 的 challenge 文件被排除，而不是被豁免。
4. **体量可审计。** 大到无法有意义审查的证书不予合并，无论其规模多可观。仓库要保持为一个读者能审阅的库。
5. **诚实标注。** 未通过第 1–3 步的项目，只能描述为其上游报告的内容，不得暗示已验证。已通过但未经同行评议的工作，另标为预印本。

### 当前依赖

| 上游 | 许可 | 状态 |
|---|---|---|
| [`leanprover-community/mathlib4`](https://github.com/leanprover-community/mathlib4) `v4.36.0` | Apache-2.0 | 固定基础；commit SHA 见 `lake-manifest.json`，预编译 oleans 经 `lake exe cache get` 获取 |
| `openai/math` 与 `BitMiracle-AI/detailed-balance-gac` 的持久性（persistence）模块 | Apache-2.0 | 在 [`vendor/openai-math-persistence/`](vendor/openai-math-persistence/ATTRIBUTION.md) 中按固定 commit SHA vendored；作为 `GACPersistence` 独立编译并被 CI 扫描；内核审计经由 `M1-B2` 登记的声明到达它 |

除此之外没有依赖。下文提到的其他项目均为**待评估**，描述依据其自身公开仓库。

### 评估候选

这些项目使用宽松许可、可能可复用。其覆盖范围引自各自公开仓库；目前均未在本仓独立复现或内核审计。

- **物理 —— [`leanprover-community/physlib`](https://github.com/leanprover-community/physlib)**（Apache-2.0）。报告提供 `Physlib/Units`（七维 `ISQDimensionBase`）、晶体与 Bravais 格模块、量子信息熵，以及 `PhyslibAlpha/` 中的暂存凝聚态模块。`Physlib/Thermodynamics` 据报告较为精简，这也是化学热力学在 FormalChem 中作为优先方向、而非桥接对象的原因。
- **量子化学 —— [`hyllios/lean_dft`](https://github.com/hyllios/lean_dft)**（Apache-2.0）。报告形式化了格点与连续 Hohenberg–Kohn 定理、Kohn–Sham 理论、Lieb 泛函、TDDFT、分子 Schrödinger Hamilton 量、HVZ/Zhislin 谱理论、Hartree–Fock 与格林函数。
- **量子化学 —— [`the-matter-lab/fqchem`](https://github.com/the-matter-lab/fqchem)**（Apache-2.0）。报告形式化了 Rayleigh–Ritz 变分界、1-RDM $N$-可表示性、分子 Hohenberg–Kohn、VMC、AFQMC、MPS、VQE、ONIOM 与 qubitization。基础 DFT 有意不在本仓重做：FormalChem 自身量子化学工作聚焦界面电子结构、可表示性边界与近似边界审计，且只在上述政策满足后才桥接这些库。
- **化学反应网络 —— [`marpaia/crnt-lean`](https://github.com/marpaia/crnt-lean)**（MIT）。报告形式化了复平衡全局吸引子猜想，其中既有一般结论的声明，也有列出尚未完成证明路线的文档。FormalChem 未复现、未审计其任何声明，也不对其覆盖范围作超出其自身说明的刻画。`M1-B2`、`M1-GAC-Conjecture`、`M1-GAC-Comparator` 是基于 `ChemPaperLib` 抽象的独立工作；`crnt-lean` 作为先行工作致谢。
- **数学基础 —— [`google-deepmind/formal-papers`](https://github.com/google-deepmind/formal-papers)**（Apache-2.0）。报告包含凸对偶、二部图谱与 Gibbs–Boltzmann 熵，与 `Thermodynamics`、`StatisticalMechanics`、`Structure`、`MaterialsAndSolidState` 相关。
- **持久性（persistence）之外的 `openai/math`**（Apache-2.0）。其他产出（如关于 Kohn–Sham 系综可表示性的反例分析）作为动机性文献追踪，不是 Lean 依赖，也不在本仓验证。
- **专门库**（Apache-2.0/MIT）。[`ATOMSLab/LeanLJ`](https://github.com/ATOMSLab/LeanLJ)、[`ATOMSLab/LeanDimensionalAnalysis`](https://github.com/ATOMSLab/LeanDimensionalAnalysis)、[`Oscario0/RealLike`](https://github.com/Oscario0/RealLike)、[`fractastical/leanbio`](https://github.com/fractastical/leanbio)、[`lean-dojo/PDEAtlas`](https://github.com/lean-dojo/PDEAtlas)、[`lean-dojo/SymLean`](https://github.com/lean-dojo/SymLean) 分别覆盖 Lennard-Jones 势、量纲分析、符号到 `Float` 求值、生物形式化，以及 PDE 与符号计算。`PDEAtlas` 是上述许可概括的部分例外：其 `NOTICE` 记录了部分分析模块系依作者单独许可随库分发、并不适用仓库许可，复用须遵循该文件。FormalChem 不重复实现独立的单题库，除非确有必要并入 `ChemPaperLib`。

### 仅作参考与历史项目

作为文献与启发而有价值，但不作为代码来源或已验证依赖：

- [`ATOMSLab/LeanBET`](https://github.com/ATOMSLab/LeanBET)——Lean 4，许可未声明；报告形式化了 BET 等温式推导。
- [`ATOMSLab/LeanChemicalTheories`](https://github.com/ATOMSLab/LeanChemicalTheories)——Lean 3 `v3.51.1`，许可未声明；早期化学物理的 Lean 3 形式化，作为历史背景引用。
- 随 `Lean4PHYS` 分发的 `LeanPhysBench` 数据集带 CC BY-NC 4.0 与限制 AI 训练的条款，予以排除。

### 许可卫生

新增直接代码复用或 Lake 依赖时，须确认许可宽松且兼容，并完成上述评估。仅作参考的作品只引用不复制。被排除的数据集不进树。每种情形都记入相应表格，因此仓库中任一文件的许可状态都能追溯到明确表述。

### FormalChem 不做什么

FormalChem 不是公式卡片集、不是数值引擎，也不是对他人结果的包装。它构建被其他域真正复用的跨域定义——化学计量喂给动力学与热力学，单纯形几何喂给微动力学，Legendre 对偶喂给相稳定性——并让每个物理近似都显式成为类型化假设。仅重述某条教科书恒等式、却不承载可复用接口的结果，只有在确实起到锚点作用时才被接受。

---

## 当前进度

| 里程碑 | 范围 | 状态 |
|---|---|---|
| `v0.1` —— 基础设施与基础 | Lean 4.34.1 / Mathlib `v4.34.1` 构建、内核公理 CI、`Meta.Status`、`Foundations.Units`、megatheorem 注册表 | 已完成 |
| **Milestone 1**（`v0.2`）—— CRNT、开放热力学、电催化 | 工具链升至 Lean 4.36.0 / Mathlib `v4.36.0`；CRNT 核心、亏度理论、复平衡 GAC、HER/OER 微动力学、Frumkin 多稳态、开放系统热力学、动力学基础设施；CI 加固含编译器信任防线、自动化属性防火墙与导入边界 | **`proved`** |
| **Milestone 2 Core** —— 纯 Mathlib 化学计量、生物化学、热力学 | 化学计量矩阵、Farkas/Gordan/Stiemke 择一、反应配平、通量锥、FBA、动力学与热力学桥、Lieb–Yngvason 熵、Legendre 稳定性、Gibbs–Duhem、反应相律 | **`proved`** |
| **Milestone 3 Wave 1** —— 首批多域 | ComputationalChemistry（等变性、辛积分器）、AnalyticalChemistry（酸碱、Beer–Lambert、色谱）、PolymerAndSoftMatter（逐步增长、Flory–Huggins）、Biochemistry QSSA、Electrochemistry Marcus | **`proved`** |
| **Milestone 3 Wave 2** —— 四个新顶层域 | ChemicalEngineering（反应器、输运、分离）、SpectroscopyAndPhotochemistry（选择定则、光物理）、NuclearAndRadiochemistry（衰变链、同位素与稳定性）、EnvironmentalAndGeochemistry（Pourbaix 与碳酸盐、大气与箱室模型） | **`proved`** |
| **Milestone 3 Wave 3** —— 最后五域 | 10 个模块、124 条定理，覆盖 Structure、QuantumChemistry、StatisticalMechanics、MaterialsAndSolidState、OrganicAndInorganic；实现 19/19 科学域 | **`proved`** |
| **Track B1** —— 前沿论文套件 | `M4-A4` 四电子 OER/ORR 标度墙（21 条定理）与 `M4-A5` 非理想复平衡 CRNT（24 条）；共 45 条定理，仓库达 55 条目 / 707 定理 | **`proved`** |
| **Milestone 4 Wave 1** —— 从地基目录毕业的十个模块 | 理想溶液混合、Arrhenius 定律、自旋半代数、能量均分、Langmuir 等温线、Nernst 方程、溶度积沉淀、Stokes–Einstein、换热器 LMTD 与 Haldane 关系；10 个既有域共 150 条定理，且在同一次 PR 内从各域目录文件中删除 | **`proved`** |
| **Milestone 4 Wave 2** —— 从地基目录再毕业的十个模块 | Jensen 凸性、logistic 增长、Burnside 轨道计数、刚性转子转动谱、放射性碳定年、构象 Boltzmann 平均、Hammett 关系、立方堆积分数、沉降平衡与两端元同位素混合；10 个既有域共 150 条定理，且在同一次 PR 内从各域目录文件中删除 | **`proved`** |
| **Milestone 4 Wave 3** —— 再毕业十个模块并启用 `Composition` 域 | 碰撞理论、杠杆规则、刚性转子配分函数、Slater 行列式与余子式恒等式、不确定度传播、两态蛋白折叠、Tafel 动力学、Hagen–Poiseuille 流动、竞争 Langmuir 选择性与化学计量幺半群；150 条定理，均在同一次 PR 内从各域目录文件中删除，且首个 `Composition` 模块由此把该接口域纳入登记簿 | **`proved`** |
| **猜想路线** —— 方晶格自回避行走 | `CONJ-SquareLatticeSAW`：方晶格自回避行走的 Nienhuis 标度猜想，以实指数与强渐近形式陈述，并附首批行走计数的健全性引理；4 个已审声明 | **`statement_audited`** |
| **Comparator 挑战** —— 七份 `statement_audited` 接口 | 以最小形式陈述、供独立重新证明的经典结论：Coulson–Rushbrooke 配对、Onsager 倒易关系、Brillouin 驻值性、一维 Ising 关联、Flory–Huggins 旋节线、Nernst–Planck 平衡与 Gale–Nikaido 单射性；14 个已审声明，包括七个尚未证明的一般命题和七个已证见证 | **`statement_audited`** |
| **开放问题线** —— CRNT 全局吸引子 | 登记的复平衡全局吸引子猜想经 `Papers/ComplexBalancedGAC/ComparatorAdapter.lean` 证出；其假设之外的推广是独立的候选问题，不是已登记目标 | **`proved`** |

逐模块结果与假设见 [`docs/zh-CN/domains.md`](docs/zh-CN/domains.md)，定理级记录见 [`PROOFS.md`](PROOFS.md)。

---

## Milestone 3 Wave 3：最后五个域（已完成）

该波次闭合了分类：随着 `Structure`、`QuantumChemistry`、`StatisticalMechanics`、`MaterialsAndSolidState`、`OrganicAndInorganic` 就位，**19 个科学域全部**拥有内核验证模块。共新增 10 个模块、124 条定理，全部为纯 Mathlib `v4.36.0`、零 `sorry`、`standard_only` 公理与显式假设。

| 域 | 条目 | 模块 | 定理 |
|---|---|---|---|
| `Structure` | `M3-MolecularGraph` | `Structure/MolecularGraph.lean` | 11 |
| `Structure` | `M3-Stereochemistry` | `Structure/Stereochemistry.lean` | 12 |
| `QuantumChemistry` | `M3-VariationalPrinciple` | `QuantumChemistry/VariationalPrinciple.lean` | 8 |
| `QuantumChemistry` | `M3-HohenbergKohnAndHuckel` | `QuantumChemistry/HohenbergKohnAndHuckel.lean` | 16 |
| `StatisticalMechanics` | `M3-BoltzmannGibbs` | `StatisticalMechanics/BoltzmannGibbs.lean` | 18 |
| `StatisticalMechanics` | `M3-IdealGasAndEnsembles` | `StatisticalMechanics/IdealGasAndEnsembles.lean` | 10 |
| `MaterialsAndSolidState` | `M3-Crystallography` | `MaterialsAndSolidState/Crystallography.lean` | 9 |
| `MaterialsAndSolidState` | `M3-BandTheory` | `MaterialsAndSolidState/BandTheory.lean` | 16 |
| `OrganicAndInorganic` | `M3-AromaticityAndPericyclic` | `OrganicAndInorganic/AromaticityAndPericyclic.lean` | 10 |
| `OrganicAndInorganic` | `M3-CoordinationChemistry` | `OrganicAndInorganic/CoordinationChemistry.lean` | 14 |

覆盖从广度转为深度。各域仍未覆盖的部分——`Structure` 的连续点群与特征标表、`QuantumChemistry` 的 Kohn–Sham 可表示性边界、`StatisticalMechanics` 的 Fermi–Dirac 与 Bose–Einstein 占据及 Eyring 理论、`MaterialsAndSolidState` 的凸包相稳定性与输运、`OrganicAndInorganic` 的 Wade–Mingos 计数与超出 Hammett 的线性自由能关系——逐域记录在 [`docs/zh-CN/domains.md`](docs/zh-CN/domains.md)，连同每条结论所依赖的假设。

## 开放问题线

复平衡全局吸引子猜想针对三个已陈述的假设集在本仓完成验证：单连接类情形（Anderson 2011）、Wiuf（2026）假设集，以及只假设正速率、正复平衡见证与正初态的一般复平衡陈述。

猜想本身是关于有限质量作用网络、正速率、存在复平衡稳态，并对任意正初态量化的；结论中的相容类由该初态决定，用于证明的复平衡见证不必与它同类。该设定之外的问题——非弱可逆或非质量作用速率律、非复平衡网络、其他持久性概念——是**各自独立的推广问题**，不是同一陈述的未证情形；每一个都需要先给出精确命题，才谈得上任何状态断言。

已登记的猜想由 [`Papers/ComplexBalancedGAC/ComparatorAdapter.lean`](Papers/ComplexBalancedGAC/ComparatorAdapter.lean) 证明，该适配器消解的是 [`Conjectures/ComplexBalancedGAC.lean`](Conjectures/ComplexBalancedGAC.lean) 中的陈述。超出其假设的推广各自属于候选问题：其中没有任何一项是已登记目标，此处也不对它们作任何主张。

其他域的候选开放问题见 [`Conjectures/README.zh-CN.md`](Conjectures/README.zh-CN.md)，并明确说明：清单条目是构想，不是关于文献的已验证判断。

---

## 长期覆盖目标

分类层面的覆盖已完成，剩下的工作是深度。[`catalog/`](catalog/README.md) 把这份深度逐条列出：20 个域共 **428 个地基模块目标**、**1,284 条核心定理陈述**——20 个域即 19 个化学域加上第一层的 `Composition` 接口域——难度分为 `Starter`（78）、`Intermediate`（212）、`Hard`（138）。每条给出目标路径、Lean 前置、三条目标陈述、一条一手参考文献，以及这些陈述成立所依据的假设。格式规范见 [`catalog/schema.yaml`](catalog/schema.yaml)。

| 档 | 模块数 | 核心定理目标（每模块 3 条） | 预计内核验证声明数 |
|---|---|---|---|
| **第一档 —— 经典教材主干** | 600–800 | 1,800–2,400 | 8,000–12,000 |
| **第二档 —— 研究级可形式化化学** | 1,500–2,500 | 4,500–7,500 | 20,000–40,000 |
| **第三档 —— 真正未决问题** | 50–150 条经审查的猜想 | 每条一个陈述 | 由 `Conjectures/` 跟踪 |

两个定理数测的不是同一件事，不可互换。`key_theorems` 是目录自身的枚举：每模块固定三条目标陈述，因此该档数字是模块数的三倍。较大的那个数估计的是完成后的模块在 `formalization.yaml` 中登记的 `verified_declarations`——每模块约十二条至十六条，因为模块还会带支撑引理与辅助构造。大数是对完成后的库的估计，不是现有清单。目录今天的实际枚举是 428 个模块、1,284 条目标——仍低于第一档，该档下限为 600 个模块。

### 存储分层

在该规模下登记簿必须保持可用，因此按"主张什么"分层：

- **`formalization.yaml`** 是登记簿：当前 95 个条目中 87 条为 `proved`、8 条为 `statement_audited`，校验器接受文档列出的四种状态；政策把成批的地基路线图放在地基目录，而不是作为 `planned` 行写在这里。它仍是仓库的机器校验核心。
- **[`catalog/domains/<Domain>.yaml`](catalog/domains/)** 保存地基模块目标，每域一个文件，使不同域的两个认领者不会改到同一文件。这些是"可以建什么"的登记，不是带证明的条目。
- **`ComparatorChallenges/`** 保存以最小形式陈述的经典硬定理，供外部独立重新证明。
- **`Conjectures/`** 保存猜想路线的陈述，也可保存其证明；另置的证明文件由条目的 `proof_path` 登记。准入须经一手文献核查。

同一个模块不得同时出现在目录与登记簿中。毕业意味着在与登记已证模块同一次 PR 内删除该目录条目——因此随着工作落地，428 与 1,460 这两个数朝相反方向移动。

`check_repo.py` 校验登记簿并按其核对两份索引表，并对 `catalog/` 做与其他受跟踪文件相同的敏感信息扫描；但没有任何自动检查按 schema 校验目录条目，那是审查的工作。地基目录不属于内核验证记录的一部分。见 [`CONTRIBUTING.zh-CN.md`](CONTRIBUTING.zh-CN.md) 的两条参与路径。

## 交叉子命名空间

下表列出六个交叉领域拟在现有顶层域下采用的子命名空间，以保持分类稳定。这些命名空间目前在 Lean 源码与两类登记数据中都不存在：

| 子领域 | 子命名空间 | 代表范围 |
|---|---|---|
| 溶液与电解质 | `Thermodynamics.SolutionsAndElectrolytes` | 活度系数、Debye–Hückel 与 Pitzer 模型、渗透压、Donnan 平衡 |
| 胶体与界面 | `SurfaceAndCatalysis.ColloidAndInterface` | DLVO 稳定性、Young–Laplace 与 Kelvin 关系、双电层、CMC |
| 药物化学与 PK/PD | `Biochemistry.MedicinalAndPKPD` | 受体-配体平衡、Hill 与 Cheng–Prusoff 关系、隔室 PK/PD ODE |
| 化学拓扑与超分子 | `Structure.ChemicalTopology` 与 `OrganicAndInorganic.Supramolecular` | 分子结、索烃、轮烷；主客体等温式 |
| 天体化学与等离子体 | `Kinetics.AstroAndPlasma` 与 `StatisticalMechanics.IonizationEquilibria` | 极端区制网络、隧穿动力学、Saha 电离 |
| 过程安全与绿色化学 | `ChemicalEngineering.ProcessSafetyAndGreen` | 失控边界、原子经济性、E-因子界 |

---

## 基础设施演进

**已完成。** Lean 4.36.0 / Mathlib `v4.36.0` 收敛，此前全部结果在新版本线上重新验证。CI 执行编译器信任防线、megatheorem 自动化属性防火墙、核心层导入边界，以及 [`docs/zh-CN/verification.md`](docs/zh-CN/verification.md) 所述的目录与索引精确同步。

- **陈述哈希锁（`scripts/statement_hashes.json`）。** 十六份陈述文件——六份论文 `Statement.lean`、两份顶层猜想文件、已证的 comparator 挑战，以及七份 `statement_audited` 挑战——以 SHA-256 固定，每次运行都校验。锁按三条路径模式界定（`Conjectures/*.lean`、`ComparatorChallenges/*.lean`、`Papers/*/Statement.lean`），且不递归，因此 `Conjectures/Mohar/` 这类嵌套陈述不在其内。锁按整文件计算：在这些文件内部改动证明体同样会改变摘要，被导入的定义文件不在锁内，因此"只改证明体"仍是审查规则而非机器保证；把锁扩展到定义仍在计划中。
- **故障注入自测（`scripts/self_test_ci.py`）。** 在临时目录搭建微型项目，用故意有缺陷的输入——被篡改的陈述、假证明、未授权公理、未登记陈述——跑检查器，使"检查器能拦住什么"是被演示出来的，而不是假设出来的。

**计划中。**
- **`ChemPaperLibAlpha` 暂存命名空间。** 实验模块受保护，稳定模块不得导入，并配以旁注文献 `annotations/`。
- **陈述签名检查与 `VacuityAudit`。** 对 `ComparatorChallenges/` 做 comparator 式的定义性签名比较，并检查 `ModelAssumptions` 假设可满足、非空泛。
- **目录 schema `v0.4`。** 显式 `premise_gaps` 元数据，把剩余的建模或数学缺口写进目录，而不是留在审稿人的记忆里。
- **域内自动化。** `chem_stoich`、`chem_thermo`、`chem_kinetics` 等 simp 集合，使重写可预测，不污染全局战术搜索。

---

## 未来生态

库之外有两个方向已规划。二者都不是关于时间的承诺。

**`ChemPaperLib/Composition/` —— 化学机理态射层。** 一层 Lean 接口，用于组合反应机理，携带量纲、化学计量守恒与表面覆盖度单纯形约束，并沿机理态射输运轨迹。它给下游生成式与数值工具一个被检查过的接口，而不是临时约定，并遵守与其他上游复用相同的署名与复现规则。

**`FormalChemGen` —— 配套仓。** [FormalChem/FormalChemGen](https://github.com/FormalChem/FormalChemGen) 已在本组织下以同许可建立，当前为 **v0.0 骨架**；它不属于证明基座，本仓也不依赖它。FormalChem 保持纯净 Lean 4 证明基座，不混入 Python、SMT 或仿真引擎：机理枚举、变异与数值仿真属于那个配套仓，消费 `ChemPaperLib` 而不是扩展它。这个切分是刻意的——证明基座要能一次坐下读完。

**社区门户。** 将基于本套信息架构构建文档站点——域矩阵、验证指南、结果索引——让读者按化学而不是按文件浏览。

---

## 提出或认领工作

1. 先确定你走哪条路：**地基**（已知但尚未在本仓形式化的定理，或待建的核心模块）还是**问题**（经一手文献核验的真正开放问题）。两者对应不同的目录类型与完成标准，见 [`CONTRIBUTING.zh-CN.md`](CONTRIBUTING.zh-CN.md) 的两条路径表。
2. 阅读 [`CONTRIBUTING.md`](CONTRIBUTING.zh-CN.md)、[`AI-POLICY.md`](AI-POLICY.zh-CN.md) 与 [`docs/zh-CN/architecture.md`](docs/zh-CN/architecture.md)。
3. 在 [`docs/zh-CN/domains.md`](docs/zh-CN/domains.md) 中确认所属域，以及它已覆盖什么、哪些缺口被列为开放。
4. 对开放问题，先查 [`Conjectures/README.zh-CN.md`](Conjectures/README.zh-CN.md)；可能已有经审查的陈述覆盖它。
5. 对核心模块，先开提案，写明目标域与 `ModelAssumptions` 边界，再开始证明。先议定陈述，比事后返工一个证明便宜。
