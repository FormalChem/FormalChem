# 新手与贡献者任务指南

> 中文译本，对应英文 [`docs/GETTING_STARTED_TASKS.md`](../GETTING_STARTED_TASKS.md)，以英文版为准。
> 同步标记：与英文页同提交维护。

FormalChem 第一版地基目录现已结项（原始 **458** 个模块中 **455** 个已毕业入库 `ChemPaperLib/`、**3** 个标为范围之外，剩余 **0** 个活跃目标），当前共有 **525 个已证条目**（**11,026** 条处于 `standard_only` 公理配置且零 `sorry` 的内核验证定理，[`formalization.yaml`](../../formalization.yaml) 总计登记 **533** 个条目）。下一阶段杠杆最高的工作转向**语义审查、假设文档补齐、物理深度推导、Mathlib 上游贡献、前沿套件以及构建性能优化**。

本指南按背景与 Lean 熟练度将当前可立即认领的工作分为 **6 条清晰赛道**，方便化学研究者、Lean 用户与工具维护者在 5 分钟内选定一项具体任务并开始贡献。

## 5 分钟速选赛道

| 赛道 | 最适合谁 | 是否需要 Lean？ | 典型首个 PR | 入口 |
|---|---|---|---|---|
| **[1. 语义保真审计](#赛道-1--语义保真审计零-lean-门槛)** | 化学/物理研究者、审稿人 | **不需要** | 向 [`SEMANTIC_AUDIT.md`](SEMANTIC_AUDIT.md) 追加 `SA-<entry_id>-v1` | 从下方 18 个待审 Tier-0 条目中任选一条 |
| **[2. `## ModelAssumptions` 文档与蓝图提案](#赛道-2---modelassumptions-模块文档与蓝图提案)** | 化学研究者、学生、Lean 新手 | 极低（文档串 / Markdown） | 为 1–3 个模块补齐五点式 `## ModelAssumptions` 或提交蓝图 issue | 浏览 [`ASSUMPTION_LEDGER.md`](ASSUMPTION_LEDGER.md) §4 |
| **[3. Lean 4 模块与跨层桥接](#赛道-3--入门至进阶-lean-4-模块与跨层桥接)** | Lean 4 / Mathlib 使用者 | 入门至进阶 | 迁移前提记录至 `Foundations/Premises.lean`、新增证伪区间或证明更深层物理约化 | [`ASSUMPTION_LEDGER.md`](ASSUMPTION_LEDGER.md) §3.4 与 §6 |
| **[4. 向 Mathlib 上游贡献通用数学引理](#赛道-4--向-mathlib-上游贡献通用数学引理)** | Mathlib 贡献者 | 中等 | 从 5 项纯数学缺口中抽取 1 项提 Mathlib PR（或先在 Zulip 评估 2 项量纲分析封装） | [`ChemPaperLib/Foundations/`](../../ChemPaperLib/Foundations/) |
| **[5. 前沿论文、猜想与 Comparator 挑战](#赛道-5--前沿论文猜想与-comparator-挑战)** | 研究者与进阶 Lean 用户 | 中等至进阶 | 独立重证 comparator 目标、审计开放猜想或孵化 `Papers/<Slug>/` 套件 | [`ComparatorChallenges/`](../../ComparatorChallenges/README.zh-CN.md) 与 [`Conjectures/`](../../Conjectures/README.zh-CN.md) |
| **[6. 维护、构建性能与工具链](#赛道-6--维护构建性能与工具链)** | Lean 性能工程师、Python/文档维护者 | 可选（视子任务而定） | 优化 Top-20 慢模块、完善 `scripts/` 检查或维护双语文档同步 | [`verification.md`](verification.md#构建性能画像ef2fd1a0-基线) |

## 统一贡献流程声明

无论贡献者是核心维护者、外部学科专家、社区 Lean 开发者，还是自动化或 AI 辅助贡献者，**所有人都严格遵循同一套公开的 issue、PR、独立审查与 CI 校验流程**（见 [`CONTRIBUTING.zh-CN.md`](../../CONTRIBUTING.zh-CN.md) 与 [`AI-POLICY.zh-CN.md`](../../AI-POLICY.zh-CN.md)）。公开仓库规则之外不存在任何特权捷径：

1. **先开 issue 或 discussion 认领或界定范围**（与 [`CONTRIBUTING.zh-CN.md`](../../CONTRIBUTING.zh-CN.md#流程) 一致），避免重复劳动，并在投入重证明前先对齐假设边界。
2. **保持改动聚焦且可复现校验**——零 `sorry`、零未授权 `axiom`、`ChemPaperLib/` 内仅使用精确的 `import Mathlib.*`，并同步维护对应双语文档。
3. **提 PR 前在本地运行完整检查**：
   ```bash
   bash scripts/build_all.sh
   python3 -B scripts/check_repo.py
   ```
   本地迭代时可使用 `python3 -B scripts/check_repo.py --skip-axioms` 做快速静态检查，提交审查前务必运行完整的公理审计。

---

## 赛道 1 — 语义保真审计（零 Lean 门槛）

**Lean 要求：无。** Lean 内核只验证证明栖居于某个类型，并不验证该类型是否忠实表达了预期的化学或物理规律。独立语义审查用于补齐这一环节，也是化学与物理研究者最直接的高价值切入点。

### 待审目标

- **Tier-0 队列（18 个从未审计的 `pending` 条目 + 4 个 `stale` 复核条目）。** [`SEMANTIC_AUDIT.md`](SEMANTIC_AUDIT.md) 在 `cd20baed` 快照中记录了 **20 / 39** 条通过双模型独立语义审计（另 1 条 `M4-W1-SpinHalf` 标为 `needs_revision`）。按登记簿的 `watched_files` 规则在当前 `HEAD` 重算：**16 / 39** 保持 `current` 通过、**4** 条（`M2-GibbsPhaseRule`、`M4-W2-HammettEquation`、`M3-Chromatography`、`M4-W5-HenryLaw`）仅因受监视的 `docs/domains.md` 发生更新而转为 `stale`（四者 `verified_declarations` 零漂移，可直接快速追加 `v2` 复核）、**1** 条（`M4-W1-SpinHalf`）在修正目录标题后等待 `v2` 复审；下方 **18 个 `pending`（待核定）** Tier-0 条目尚未审计，均可直接认领：

| # | 条目 ID | 分组 | 学科域 | 路径 | 声明数 |
|---:|---|---|---|---|---:|
| 1 | `M2-GibbsDuhem` | Group A（高复用枢纽） | `Thermodynamics` | [`ChemPaperLib/Thermodynamics/GibbsDuhem.lean`](../../ChemPaperLib/Thermodynamics/GibbsDuhem.lean) | 7 |
| 2 | `M2-Stoichiometry` | Group A（高复用枢纽） | `Foundations` | [`ChemPaperLib/Foundations/Stoichiometry.lean`](../../ChemPaperLib/Foundations/Stoichiometry.lean) | 15 |
| 3 | `M4-W5-MicrocanonicalEnsemble` | Group A（高复用枢纽） | `StatisticalMechanics` | [`ChemPaperLib/StatisticalMechanics/MicrocanonicalEnsemble.lean`](../../ChemPaperLib/StatisticalMechanics/MicrocanonicalEnsemble.lean) | 16 |
| 4 | `Conjecture-LJ8-GlobalOptimality` | Group B（伴随论文） | `Structure` | [`Conjectures/LJ8GlobalMin`](../../Conjectures/LJ8GlobalMin/) | 78 |
| 5 | `Conjecture-Be-IonizationBound` | Group B（伴随论文） | `QuantumChemistry` | [`Conjectures/BeIonization`](../../Conjectures/BeIonization/) | 23 |
| 6 | `Conjecture-Muller-AtomicQ2-PowerThreshold` | Group B（伴随论文） | `QuantumChemistry` | [`Conjectures/MullerQ2Atomic`](../../Conjectures/MullerQ2Atomic/) | 149 |
| 7 | `Conjecture-2DLJ5to7-GlobalOptimality` | Group B（伴随论文） | `Structure` | [`Conjectures/MorseAnd2DLJ`](../../Conjectures/MorseAnd2DLJ/) | 106 |
| 8 | `Conjecture-CatalysisHopf-ERK` | Group B（伴随论文） | `Kinetics` | [`Conjectures/CatalysisHopfERK`](../../Conjectures/CatalysisHopfERK/) | 102 |
| 9 | `Conjecture-PhaseEq-NRTL-Wilson` | Group B（伴随论文） | `Thermodynamics` | [`Conjectures/PhaseEqThermo`](../../Conjectures/PhaseEqThermo/) | 106 |
| 10 | `Conjecture-FancherHorowitz-TUR` | Group B（伴随论文） | `StatisticalMechanics` | [`Conjectures/FancherHorowitz`](../../Conjectures/FancherHorowitz/) | 63 |
| 11 | `Conjecture-Mohar-MedianEigenvalues` | Group B（伴随论文） | `Structure` | [`Conjectures/Mohar`](../../Conjectures/Mohar/) | 64 |
| 12 | `M5-W34-ClapeyronEquation` | Group C（代表物理定律） | `Thermodynamics` | [`ChemPaperLib/Thermodynamics/ClapeyronEquation.lean`](../../ChemPaperLib/Thermodynamics/ClapeyronEquation.lean) | 15 |
| 13 | `M5-W34-VanTHoffEquation` | Group C（代表物理定律） | `Thermodynamics` | [`ChemPaperLib/Thermodynamics/VanTHoffEquation.lean`](../../ChemPaperLib/Thermodynamics/VanTHoffEquation.lean) | 13 |
| 14 | `M4-W5-DulongPetit` | Group C（代表物理定律） | `MaterialsAndSolidState` | [`ChemPaperLib/MaterialsAndSolidState/DulongPetit.lean`](../../ChemPaperLib/MaterialsAndSolidState/DulongPetit.lean) | 16 |
| 15 | `M4-W10-OsmoticVirial` | Group C（代表物理定律） | `PolymerAndSoftMatter` | [`ChemPaperLib/PolymerAndSoftMatter/OsmoticVirial.lean`](../../ChemPaperLib/PolymerAndSoftMatter/OsmoticVirial.lean) | 16 |
| 16 | `M3-FloryHuggins` | Group C（代表物理定律） | `PolymerAndSoftMatter` | [`ChemPaperLib/PolymerAndSoftMatter/FloryHuggins.lean`](../../ChemPaperLib/PolymerAndSoftMatter/FloryHuggins.lean) | 24 |
| 17 | `M4-W16-TransitionStateTheory` | Group C（代表物理定律） | `Kinetics` | [`ChemPaperLib/Kinetics/TransitionStateTheory.lean`](../../ChemPaperLib/Kinetics/TransitionStateTheory.lean) | 15 |
| 18 | `M5-W33-DetailedBalance` | Group C（代表物理定律） | `Kinetics` | [`ChemPaperLib/Kinetics/DetailedBalance.lean`](../../ChemPaperLib/Kinetics/DetailedBalance.lean) | 19 |

- **Tier-1 队列。** 全部 **7 套 `Papers/` 套件**（`DeficiencyTheory`、`ComplexBalancedGAC`、`ElectrocatalysisHER_OER`、`FrumkinMultistationarity`、`ElectrocatalysisScalingWall`、`NonIdealCRNT`、`NH3SynthesisMechanisms`），以及 [`domains.md`](domains.md) 中其余尚未审计的核心库模块。

### 四项语义审计清单

针对目标条目在 [`formalization.yaml`](../../formalization.yaml) 中登记的每一条 `verified_declarations`，对照一手文献逐项核查：

1. **`checks.symbol`** —— Lean 定义、符号、前因子、单位、指标与定理陈述是否与标准化学/物理表述逐项一致？
2. **`checks.premises`** —— 所有物理假设是否显式、可满足（非空真）且确有必要？给出丢弃关键前提时的具体反例。
3. **`checks.strength`** —— 所证结论的强度是否与前提及目录/散文摘要匹配（无静默夸大，例如把满射写成双射，或仅定义谓词却宣称已证收敛）？
4. **`boundaries`** —— 明示所编码的理想化、排除的物理效应、单位约定（如 $k_B = 1$ 或 $\hbar = 1$），以及 Lean 全函数化边界行为（如 `Real.log 0 = 0` 或 `x / 0 = 0`）。

### 如何提交审计记录

1. 先开 issue 或 discussion 说明准备审计的条目 ID（与上方统一贡献流程一致）。
2. 严格按照 [`docs/SEMANTIC_AUDIT.md`](../SEMANTIC_AUDIT.md) 的记录格式在末尾**追加**新节 `### SA-<entry_id>-v1`（复核/复审则追加 `v2`；审计日志严格只追加，禁止原地修改已有记录）。要计入 Tier-0 `current` 通过分子，必须具备**两份独立盲审评阅**（原样记录双方独立结论，并按较严者取联合 `verdict`）、`scope: full_registered_decls`、`watched_files`、`audited_commit`、与 `formalization.yaml` 完全一致的 `audited_declarations` 列表、四项检查段落、一手参考文献、可复现的 `scripts/verify_axioms.sh` 命令，并在同一次 PR 中同步更新页首覆盖率摘要快照。（单人独立审稿人也可先开 issue 或草稿 PR，由第二位独立审稿人接力补全。）
3. 在同一次提交中同步更新 [`docs/zh-CN/SEMANTIC_AUDIT.md`](SEMANTIC_AUDIT.md)（若需翻译协助可在 PR 中注明）。
4. 若发现陈述或摘要不准确，请开 issue 附上具体偏差，并在审计记录中将结论标为 `needs_revision`。

---

## 赛道 2 — `## ModelAssumptions` 模块文档与蓝图提案

**Lean 要求：低。** 补充模块文档串（`/-! ... -/`）不涉及证明工程，起草新模块蓝图只需清晰的化学与数学界定。

### 补齐剩余的 `## ModelAssumptions` 文档小节（剩余 220 个模块）

`ChemPaperLib/` 全库共有 **320 个含前提模块**（**337 个前提结构体**）。目前 **337 / 337（100%）** 均已具备同文件公开零参数可满足性见证，其中 **100 / 320（31.3%）** 已配备结构化的 `## ModelAssumptions` 文档串小节，仍有 **220 个含前提模块**（遍布全部 20 个域）等待补齐。

从 [`ASSUMPTION_LEDGER.md`](ASSUMPTION_LEDGER.md) §4 任选一个域，核对模块中的前提结构体与已登记定理，在模块顶部 `/-! ... -/` 文档串中添加 `## ModelAssumptions` 小节，覆盖全部**五点要求**（见 [`CONTRIBUTING.zh-CN.md`](../../CONTRIBUTING.zh-CN.md#约定)）：

1. **前提结构体名称与字段概要**（含本地字段与继承自共享底座的字段）。
2. **编码的物理理想化**（如理想气体、平均场侧向相互作用、零电子耦合、稳态平衡等）。
3. **适用区间与无量纲有效窗口**（若存在独立无量纲参数则明示；否则说明为何不存在）。
4. **失效情形**——每项关键前提被违反时哪些结论失效。
5. **区制外仍成立的结论**——模块中哪些代数或结构定理不依赖该物理区制仍保持成立。

改动后用 `lake build <Module>` 重新编译，并运行 `python3 -B scripts/check_repo.py --skip-axioms` 后再提 PR。

### 提出新化学模块或区制扩展蓝图

由于第一版地基目录已结项（活跃目标为 **0**），新的地基扩展从蓝图提案开始：

- 开 GitHub issue 提出新模块、更高保真度的区制扩展（如非理想活度模型、量子修正、输运耦合），或开放问题蓝图。
- 在写 Lean 证明**之前**，先写明所属域、一手教材或期刊文献、3–5 条具体目标定理以及精确的 `ModelAssumptions` 边界。目录格式见 [`catalog/README.md`](../../catalog/README.md)，已知定理（**地基**）与真正未决问题（**问题**）的划分见 [`CONTRIBUTING.zh-CN.md`](../../CONTRIBUTING.zh-CN.md#两条参与路径地基与问题)。

---

## 赛道 3 — 入门至进阶 Lean 4 模块与跨层桥接

**Lean 要求：入门至进阶。**

### 入门级 Lean 4 任务

1. **下一批共享前提 `extends` 迁移至 [`ChemPaperLib/Foundations/Premises.lean`](../../ChemPaperLib/Foundations/Premises.lean)。**
   - `Foundations/Premises.lean` 提供 `PositiveTemperature`、`GasConstant`、`BoltzmannConstant`、`FaradayConstant`、`PlanckConstant` 与 `ThermalState`，目前已有 **37** 个模型结构体继承该底座。
   - 可从 [`ASSUMPTION_LEDGER.md`](ASSUMPTION_LEDGER.md) §6 中尚未激活迁移的条目（例如当前标为 `registered` 的 `Electrochemistry/DonnanEquilibrium`）以及 §4 中仍在本地声明 `T`、`R`、`kB`、`F`、`h` 及其正性的 `ModelAssumptions` 结构体入手。
   - **约束：** 保持全部公开定理的类型与名称完全不变（若既有代码使用 `temperature_pos`、`gas_pos` 等字段名，则保留兼容投影别名），同步更新 [`ASSUMPTION_LEDGER.md`](ASSUMPTION_LEDGER.md) 的本地/继承字段统计，并确保 `standard_only` 下零 `sorry`。
2. **具体反例与区制边界见证。**
   - 形式化具体的有限反例，展示当某条 Tier-2 模型前提（例如理想溶液活度假设、稀薄气体极限、平均场近似或细致平衡条件等）被移除时，对应模块主结论确实不成立。
3. **扩展 [`ChemPaperLib/Composition/ExperimentalFalsification.lean`](../../ChemPaperLib/Composition/ExperimentalFalsification.lean)。**
   - 该模块提供通用的 `DeviationBound`、`MonotoneWindow` 与 `AntitoneWindow` 及其前向包络、证伪与连续可实现性定理，目前已实例化到 **Arrhenius、Nernst、Langmuir 与 Henry** 四类定律。
   - 可在不硬编码外部实验数据的前提下，为 `ChemPaperLib/` 中更多单调或反单调定律（如 van 't Hoff、Clausius–Clapeyron、Michaelis–Menten 饱和曲线、Debye–Hückel 极限斜率或 BET 低压区间）补充前向包络与证伪实例化定理。

### 进阶级 Lean 4 任务：更深层的物理约化

[`ASSUMPTION_LEDGER.md`](ASSUMPTION_LEDGER.md) §3.4 逐项列出了跨层推导的已证起点、已证终点与剩余深层缺口，重点方向包括：

- **离散格点渗透压差**（扩展 `PolymerAndSoftMatter/OsmoticVirial.lean` 与 `Composition/MicroMacroBridges.lean`）：直接从有限粒子离散巨正则格点配分和导出渗透压差，而不经过连续导数或热力学极限自由能。
- **有限格点 Bogoliubov 变分界**（扩展 `StatisticalMechanics/MeanFieldMagnetization.lean`）：证明连接精确相互作用 Hamilton 量与试探平均场自由能的有限格点 Bogoliubov 自由能上界。
- **多维 RRKM 鞍点积分**（扩展 `Kinetics/RRKMRate.lean`）：将微正则态和到热速率的密度消去推广至多于一维反应坐标的情形。
- **超越平均场 $\theta^2$ 的表面脱附**（扩展 `SurfaceAndCatalysis/ThermalDesorption.lean` 与 `PolanyiWigner.lean`）：刻画超越平均场 $\theta^2$ 的关联对占据及覆盖度依赖的脱附活化能。
- **PDE 层级的色谱弥散推导**（扩展 `AnalyticalChemistry/VanDeemterDerivation.lean`）：从一维对流–扩散–吸附偏微分方程（Giddings / Aris–Taylor）导出纵向扩散与传质方差项。
- **电子结构 / 超越第一配位壳层基础**（扩展 `OrganicAndInorganic/HammettMicroscopic.lean` 或 `GraphGroupAdditivity.lean`）：将取代基参数或基团增量连接到显式多电子或空间位阻/环张力模型。

---

## 赛道 4 — 向 Mathlib 上游贡献通用数学引理

**Lean 要求：中等（熟悉 Mathlib 规范）。**

[`ChemPaperLib/Foundations/`](../../ChemPaperLib/Foundations/) 中有多条零化学依赖的纯数学定理。下方候选 #1–#5 填补当前锁定 Mathlib `v4.36.0`（`fc4f59e5`）中的明确空白；候选 #6–#7 则是建立在 Mathlib 秩–零度定理与张成空间接口之上的量纲分析封装，建议在提 PR 前先在 Zulip 评估上游 API 需求：

| # | FormalChem 文件 | 已核验声明 | 范围与上游化建议 |
|---:|---|---|---|
| 1 | [`ChemPaperLib/Foundations/CauchyBinet.lean`](../../ChemPaperLib/Foundations/CauchyBinet.lean) | `CauchyBinet.cauchyBinet` | 矩形矩阵 Cauchy–Binet 行列式公式（核心约 35 行，含 Gram 行列式推论约 65 行）；零库内依赖。 |
| 2 | [`ChemPaperLib/Foundations/HoffmanWielandt.lean`](../../ChemPaperLib/Foundations/HoffmanWielandt.lean) | `HoffmanWielandt.doublyStochastic_maximum`（及 `doublyStochastic_rearrangement`） | 精简增量（约 35 行）：结合 Mathlib 既有的 Birkhoff–von Neumann 定理与置换重排不等式推广至双随机矩阵凸组合；该切片不依赖 `WeylInequalities`。 |
| 3 | [`ChemPaperLib/Foundations/Gershgorin.lean`](../../ChemPaperLib/Foundations/Gershgorin.lean) | `Gershgorin.separated_row_discs_count`、`Gershgorin.separated_col_discs_count`、`Gershgorin.real_symm_posDef_of_strict_dominant` | 基于非对角线同伦的第二 Gershgorin 特征值计数定理，以及**对角元为正**的严格对角占优实对称矩阵正定性（条件为 `∑_{j≠i} \|Aᵢⱼ\| < Aᵢᵢ`，因 `[-1]` 严格对角占优但不正定；适合拆为 2 个 PR；抽取时剥离隔室动力学段落）。 |
| 4 | [`ChemPaperLib/Foundations/Majorization.lean`](../../ChemPaperLib/Foundations/Majorization.lean) | `Majorization.reachable_of_majorizes` | Hardy–Littlewood–Pólya T-变换可达性、Schur 凸性与 Karamata 不等式（约 280 行）；可直接推进 Mathlib `Analysis/Convex/Birkhoff.lean` 中的 `## TODO`。 |
| 5 | [`ChemPaperLib/Foundations/MotzkinTransposition.lean`](../../ChemPaperLib/Foundations/MotzkinTransposition.lean) | `MotzkinTransposition.motzkin_transposition` | 矩阵形式 Motzkin 转置定理（配套 `Farkas.farkas_le` 及 Gordan/Tucker/Stiemke 推论，约 250–350 行；Mathlib 目前仅有几何锥分离版本）。 |
| 6 | [`ChemPaperLib/Foundations/DimensionalAnalysis.lean`](../../ChemPaperLib/Foundations/DimensionalAnalysis.lean) | `DimensionalAnalysis.piGroupCount_eq` | *待评估上游 API 需求*：Buckingham $\pi$ 群个数 `n - D.rank`（直接由 Mathlib 的 `LinearMap.finrank_range_add_finrank_ker` 推出）；可泛化 `ℚ` 为 `[Field K]`，视上游对通用量纲核空间 API 的需求决定是否与候选 #7 打包提交。 |
| 7 | [`ChemPaperLib/Foundations/DimensionalAnalysis.lean`](../../ChemPaperLib/Foundations/DimensionalAnalysis.lean) | `DimensionalAnalysis.isDimensionless_iff_mem_span` | *待评估上游 API 需求*：无量纲子空间张成刻画（直接调用 `Submodule.mem_span_range_iff_exists_fun`）；与候选 #6 一并评估作为精简的矩阵核空间重参数化接口（约 150–200 行）。 |

> **Mathlib `v4.36.0` 中已存在（已剔除）：** `SchurComplement.block_ldu`（与 Mathlib `LinearAlgebra/Matrix/SchurComplement.lean` 中的 `Matrix.fromBlocks_eq_of_invertible₁₁` / `fromBlocks_eq_of_invertible₂₂` 重叠）与 `Gershgorin.eigenvalue_mem_col_disc`（仅为 Mathlib `LinearAlgebra/Matrix/Gershgorin.lean` 中 `eigenvalue_mem_ball` 对转置的一行推论）。

### 上游化检查清单

- 提交 Mathlib PR 前剥离 `ModelAssumptions`、`modelAssumptions_nonempty` 与化学应用示例。
- 按 Mathlib 惯例泛化具体类型（如将 `Fin m`、`ℚ`、`ℝ` 泛化为 `[Fintype n] [DecidableEq n]`、`[CommRing R]`、`[Field K] [LinearOrder K] [IsStrictOrderedRing K]`）并收敛最小导入集合。
- 在上游 PR 合入且 FormalChem 显式升级锁定 Mathlib 版本之前，**不要**改动本地 `ChemPaperLib.Foundations.*` 的公开类型签名。

---

## 赛道 5 — 前沿论文、猜想与 Comparator 挑战

**Lean 要求：中等至进阶。**

1. **论文或标准模型套件（`Papers/<Slug>/`）。**
   - 提交单篇已发表论文或单个标准化学模型的自包含零 `sorry` 形式化（可参考近期合入的 [`Papers/NH3SynthesisMechanisms/README.md`](../../Papers/NH3SynthesisMechanisms/README.md)）。
   - 提供独立的 `Papers/<Slug>/Statement.lean`（并在 [`scripts/statement_hashes.json`](../../scripts/statement_hashes.json) 中登记 SHA-256 哈希锁）以及 `README.md`，逐条映射来源定理与 Lean 声明，并直说**未**形式化的部分。
2. **前沿猜想（`Conjectures/`）。**
   - 提交文献中确实未解决的开放问题（`status: statement_audited`，附一手文献与独立语义审查记录），或证明/反驳已有开放目标，例如 [`Conjectures/SquareLatticeSAW.lean`](../../Conjectures/SquareLatticeSAW.lean)（`CONJ-SquareLatticeSAW`）。
3. **Comparator 挑战（`ComparatorChallenges/`）。**
   - 在不改动哈希锁定陈述文件的前提下，为 [`ComparatorChallenges/`](../../ComparatorChallenges/README.zh-CN.md) 中 **7 个开放 `statement_audited` 目标**（Brillouin 驻值性、Coulson–Rushbrooke 配对、Flory–Huggins 旋节线、Gale–Nikaido 单射性、Nernst–Planck 平衡、一维 Ising 关联、Onsager 倒易性）任一目标提供独立的最小导入重新证明。

### 两阶段探索模式

面向较大型或探索性的研究课题，FormalChem 推荐采用**两阶段模式**：

1. **先在下游独立探索。** 将探索性或生成式研究仓库建成下游 Lake 消费者，按需导入领域聚合入口模块（例如 `import ChemPaperLib.Kinetics` 或 `import ChemPaperLib.SurfaceAndCatalysis`，见 [`architecture.md`](architecture.md)），让实验脚本、猜想试探与数值/符号搜索自由迭代，不与主仓 CI 强耦合。
2. **成熟后再回流与毕业。** 将可复用的通用引理上移至 `ChemPaperLib/<Domain>/`，待陈述通过独立语义审查且证明达到零 `sorry`、`standard_only` 标准后，将整套结果毕业进入 `Conjectures/` 或 `Papers/`。

---

## 赛道 6 — 维护、构建性能与工具链

**Lean 要求：可选（视具体子任务而定）。**

1. **构建性能优化。**
   - [`verification.md`](verification.md#构建性能画像ef2fd1a0-基线) 公布了基线 `ef2fd1a0` 上全部 513 个叶模块的单进程耗时与峰值内存画像（累计顺序耗时 3,451.50 s）。最慢的 Top-20 模块占总顺序构建耗时的 **18.7%**（645.54 s），榜首热点包括：
     - [`ChemPaperLib/QuantumChemistry/JahnTeller.lean`](../../ChemPaperLib/QuantumChemistry/JahnTeller.lean) —— **80.58 s**、5,425.6 MiB（`decide` 策略热点 26.7 s）；
     - [`ChemPaperLib/Structure/StereoisomerCounting.lean`](../../ChemPaperLib/Structure/StereoisomerCounting.lean) —— **79.03 s**、5,922.7 MiB（`type checking` 热点 57.9 s）；
     - [`ChemPaperLib/Dynamics/HopfBifurcation.lean`](../../ChemPaperLib/Dynamics/HopfBifurcation.lean) —— **43.33 s**（`tactic execution` / `funPropTac`）；
     - [`ChemPaperLib/Dynamics/CenterManifold.lean`](../../ChemPaperLib/Dynamics/CenterManifold.lean) —— **42.19 s**（`refine` 策略 11 s）；
     - [`ChemPaperLib/Composition/PassiveNetworks.lean`](../../ChemPaperLib/Composition/PassiveNetworks.lean) —— **37.42 s**（`simp` 15.4 s）；
     - [`ChemPaperLib/StatisticalMechanics/HardSphereFluid.lean`](../../ChemPaperLib/StatisticalMechanics/HardSphereFluid.lean) —— **37.02 s**（`funPropTac` 13.9 s）。
   - 可在本地用 `lake env lean -Dprofiler=true <file>` 定位耗时语句，在保持**每条已登记声明签名与 `standard_only` 公理配置完全不变**的前提下改写慢策略，并在 PR 中附上优化前后实测耗时。
2. **校验脚本与仓库卫生（`scripts/`）。**
   - 新增或修改校验规则前请先开 issue 讨论；保持 [`scripts/check_repo.py`](../../scripts/check_repo.py) 可复现且失败即报错，新增拦截规则时须同步在 [`scripts/self_test_ci.py`](../../scripts/self_test_ci.py) 中补充对应故障注入用例。
3. **中英双语文档同步。**
   - 英文页为准，`docs/zh-CN/` 与 `*.zh-CN.md` 在同一次提交内维护。修正死链、提升表述清晰度或同步新增域条目均欢迎直接提 PR。
