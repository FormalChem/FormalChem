# 语义审计登记簿

> 中文译本，对应英文 [`docs/SEMANTIC_AUDIT.md`](../SEMANTIC_AUDIT.md)，以英文版为准。
> 同步标记：与英文页同提交维护。

Lean 内核验证证明是否栖居目标类型，但无法判断该类型是否忠实表达预期的化学或物理含义。本登记簿是 FormalChem 面向 [`formalization.yaml`](../../formalization.yaml) 中 Tier-0 `proved` 条目的公开、只追加式独立双模型语义审计记录，与 [`verification.md`](verification.md) 中的内核验证以及 [`AI-POLICY.zh-CN.md`](../../AI-POLICY.zh-CN.md) 中的完整性政策形成互补。

## 架构原则、版本追加与失效规则

1. **两类记录严格区分（`audit_kind`）**：
   - `catalog_entry`：审计已在 [`formalization.yaml`](../../formalization.yaml) 中登记且为 `status: proved` 的条目；仅该类记录计入 Tier-0 `proved` 覆盖率的分子与分母。
   - `infrastructure_module`：审计未登记为目录条目的基础依赖模块（`entry_id: null`，如 `ChemPaperLib/Foundations/Premises.lean`）；此类记录在文末单独成节，**绝不计入** `proved` 覆盖率的分子或分母。
2. **只追加版本编号（`record_id`）**：
   - 目录条目使用 `SA-<entry_id>-v<n>`，基础设施模块使用 `SA-INFRA-<Module>-v<n>`；**既有记录永不原地修改**。
   - 每条记录的 `derived_status`（`current`、`stale` 或 `superseded`）是按目标提交 `HEAD` 与追加日志定义的派生视图：存在更高版本 `v<n>` 时旧版本 `v<k>`（`k < n`）派生为 `superseded`；最新版本 `v<n>` 触发下方任一失效条件即派生为 `stale`，否则为 `current`。下方的 `derived_status` 列与覆盖率摘要是在提交 **`d3ab711339b6e37f6b96b70b94b4a8cf55a583b0`** 处计算的**静态 Markdown 快照**（现有 `scripts/check_repo.py` 尚未读取本文件或在 CI 中自动重算）；凡 PR 修改了任意 `watched_files` 路径、改动了已审条目在 `formalization.yaml` 中的 `verified_declarations`，或追加了新版本 `v<n>` 记录，均须同步重算并更新快照。
3. **双条件失效规则**：
   - 按上述规则，只要满足以下**任一**条件，最新记录即转为 `stale`，并在重算时移出 `current` 通过分子：
     1. **监听文件变动**：`git diff --name-only <audited_commit>..HEAD -- <watched_files>` 非空；**或**
     2. **声明集合漂移**（`catalog_entry` 强制）：该条目在目标 `HEAD` 的 `formalization.yaml` 中完整 `verified_declarations` 全名（FQN）集合与记录冻结的 `audited_declarations` 存在任意增、删或改名。
   - **当前快照非失效核验（`d3ab7113`）**：对全部 29 条未变动的最新目录记录（12 条锚定于 `9708f5725fdf3bb79ce22c5a1eb7e00e973fd4da` 的 `v1` 记录、5 条锚定于 `77c4469cf3285981e6071408a87be529886de6ec` 的 `v2` 记录以及 12 条锚定于 `620b4b4ba67f82766f1aef1448e9a852e3248c7c` 的 `v1` 记录）与 `SA-INFRA-Premises-v1`（锚定于 `9708f572`），`git diff --name-only <audited_commit>..d3ab711339b6e37f6b96b70b94b4a8cf55a583b0 -- <watched_files>` 均为空，且其在 `d3ab7113` 的 `formalization.yaml` 中 `verified_declarations` 集合与 `audited_declarations` 完全一致。其余 10 条 Tier-0 目录条目（5 条在 PR #70 与 PR #72 修正后完成 `v1` 伴随论文措辞复审、4 条在剔除全局 `PAPERS.md` 后刷新未变动的 `9708f572` 伴随论文套件、1 条在 PR #69 保持行为不变的 `CollisionTheory.ModelAssumptions` 重构后刷新 `M4-W16-TransitionStateTheory`）均已在 `d3ab711339b6e37f6b96b70b94b4a8cf55a583b0` 上追加独立双盲 `v2` 记录（监听文件零变动、声明集合零漂移）。因此全部 39 条最新 Tier-0 目录记录（24 条 `v1` + 15 条 `v2`）与 `SA-INFRA-Premises-v1` 在 `d3ab7113` 处的 `derived_status` 均为 `current`（**0 条 `stale`**），15 条保留的历史 `v1` 记录派生为 `superseded`。
4. **双盲汇总口径与只读审计边界**：
   - 每个被审对象均在其记录的 `audited_commit` 上（首批 `v1` 记录为 `9708f5725fdf3bb79ce22c5a1eb7e00e973fd4da`，首批 5 条 `v2` 复审/刷新记录为 `77c4469cf3285981e6071408a87be529886de6ec`，18 条 Tier-0 补全 `v1` 记录为 `620b4b4ba67f82766f1aef1448e9a852e3248c7c`，本批 10 条 `v2` 复审/刷新记录为 `d3ab711339b6e37f6b96b70b94b4a8cf55a583b0`）由两个异构模型（**Claude Opus 5.5** 与 **GPT-6.2-Astra**）在互不阅读彼此结论的前提下独立完成语义审查。
   - 每条记录原样保留双方独立结论（`auditors.claude_opus_5_5`、`auditors.gpt_6_2_astra`），联合结论 `verdict` 按保守原则取较严者（`needs_revision` > `verified_with_caveats` > `verified_faithful`）。
   - 对全部 39 条已登记的 `catalog_entry` 记录，其 `standard_only` 公理档位来自仓库 CI 在 `audited_commit` 上的校验结果（`scripts/check_repo.py` → `scripts/verify_axioms.sh`）。各双盲语义审稿会话均未触发项目重构建，也未重跑 `scripts/verify_axioms.sh`；此外，在首批试点（5 条目录条目 + `Foundations/Premises.lean`）中，GPT-6.2-Astra 会话额外执行了只读 `lean --stdin` `#print axioms` 查询以及针对 `ChemPaperLib.Foundations.Premises` 命名空间全部 108 个常量的 `Lean.collectAxioms` 扫描（6 次调用均退出 `0`，观测公理并集均为 `{propext, Classical.choice, Quot.sound}`）。
5. **常设 `watched_files` 与新套件准入政策**：
   - **套件局部 `watched_files` 边界**：`watched_files` 仅跟踪模块或套件自身的 Lean 源码、直接内部 Lean 依赖、套件本地文档与手稿（`.md`、`.tex`、本地清单/脚本）以及锁定工具链清单（`lake-manifest.json`、`lean-toolchain`），明确排除全仓生成的聚合索引文件（`PAPERS.md`、`PAPERS.zh-CN.md`、`README.md`、`docs/domains.md`），避免无关目录新增触发误报失效；声明集合漂移仍通过比对 `formalization.yaml`（`verified_declarations`）强制约束。
   - **新套件与重点条目准入预期**：后续新合入的前沿套件与重点目录条目在准入时应附带独立双盲语义审计记录，防止语义审计覆盖率随目录增长而回退。

## 覆盖率摘要

Tier-0 核心审计名单共包含 **39 条去重 `proved` 目录条目**：**14** 条 A 组高引用枢纽、**12** 条 B 组伴随论文猜想套件（对应 [`PAPERS.zh-CN.md`](../../PAPERS.zh-CN.md) 第一节）以及 **13** 条 C 组代表性物理定律模块。仅 `scope: full_registered_decls`、`verdict ∈ {verified_faithful, verified_with_caveats}` 且 `derived_status: current` 的最新记录计入通过分子。

| 指标 | 数量 | 占 Tier-0（39）比例 | 说明 |
|---|---:|---:|---|
| Tier-0 去重 `proved` 分母 | **39** | 100.0% | A 组 14 + B 组 12 + C 组 13 |
| Tier-0 已审（`full_registered_decls`，`d3ab7113` 未失效） | **39** | **100.0%** | **39** 条通过 + **0** 条 `needs_revision`（**0** 条 `pending`、**0** 条 `stale`） |
| `current` 通过（`full_registered_decls`，`d3ab7113` 未失效） | **39** | **100.0%** | **11** 条 `verified_faithful` + **28** 条 `verified_with_caveats` |
| `needs_revision`（当前有效，不计入通过分子） | **0** | **0.0%** | 历史上全部 6 项 `v1` `needs_revision`（`M4-W1-SpinHalf` + 5 项伴随论文措辞问题）均已修正并通过 `v2` 复审 |
| `pending`（Tier-0 待审余额） | **0** | 0.0% | Tier-0 名单 100% 审完并通过（其余 486 条非 Tier-0 `proved` 条目待核定） |
| `partial_scope`（局部审查） | **0** | 0.0% | 无 |
| `stale`（已失效） | **0** | 0.0% | 在 `d3ab7113` 处全部 40 条当前记录（39 条目录 + 1 条基础设施）零文件漂移、零声明漂移 |
| `superseded`（历史替代） | **15** | — | 保留的历史 `v1` 记录（`77c4469c` 替代 5 条 + `d3ab7113` 替代 10 条） |
| 已审目录条目覆盖已登记声明总数（39 个不同条目） | **1,314** | — | 与 `d3ab7113` 的 `formalization.yaml` 100% FQN 精确一致 |
| 基础设施模块记录（不计入 `proved` 比例） | **1** | — | `SA-INFRA-Premises-v1`（`verified_faithful`、`current`，12 条顶层声明） |
| 登记簿累计追加记录总数 | **55** | — | 21 条首批 `v1` + 5 条 `v2`（`77c4469c`）+ 18 条补全 `v1`（`620b4b4b`）+ 10 条 `v2`（`d3ab7113`）+ 1 条基础设施 `v1` |

> **里程碑（`d3ab7113`）**：全部 **39 / 39（100.0%）** 条 Tier-0 `proved` 目录条目（共 1,314 条已登记声明）现已持有当前有效且通过的独立双模型盲审记录（**11** 条 `verified_faithful` + **28** 条 `verified_with_caveats`，**0** 条 `needs_revision`、**0** 条 `stale`、**0** 条 `pending`）。此前全部历史 `v1` `needs_revision` 项均已解决并通过复核（`M4-W1-SpinHalf` 已在 `77c4469c` 完成语义复审并在 `d3ab7113` 确认非失效；PR #70 与 PR #72 修正的 5 项伴随论文措辞、复现与内核归属问题均已在 `d3ab7113` 完成语义复审）。

## 已审 Tier-0 目录条目总表（39 条）

| 记录 ID | 条目 ID | 分组 | 模块 / 路径 | 声明数 | Claude Opus 5.5 | GPT-6.2-Astra | 联合结论 | 派生状态 |
|---|---|---|---|---:|---|---|---|---|
| [`SA-M1-Network-v1`](#sa-m1-network-v1) | `M1-Network` | A 组（枢纽） | `ChemPaperLib/Kinetics/Network.lean` | 8 | `verified_faithful` | `verified_with_caveats` | **`verified_with_caveats`** | `current` |
| [`SA-M1-MassAction-v1`](#sa-m1-massaction-v1) | `M1-MassAction` | A 组（枢纽） | `ChemPaperLib/Kinetics/MassAction.lean` | 4 | `verified_faithful` | `verified_with_caveats` | **`verified_with_caveats`** | `current` |
| [`SA-M1-Flow-v1`](#sa-m1-flow-v1) | `M1-Flow` | A 组（枢纽） | `ChemPaperLib/Dynamics/Flow.lean` | 2 | `verified_with_caveats` | `verified_with_caveats` | **`verified_with_caveats`** | `current` |
| [`SA-M4-W1-Equipartition-v1`](#sa-m4-w1-equipartition-v1) | `M4-W1-Equipartition` | A 组（枢纽） | `ChemPaperLib/StatisticalMechanics/Equipartition.lean` | 16 | `verified_faithful` | `verified_faithful` | **`verified_faithful`** | `current` |
| [`SA-M3-BoltzmannGibbs-v1`](#sa-m3-boltzmanngibbs-v1) | `M3-BoltzmannGibbs` | A 组（枢纽） | `ChemPaperLib/StatisticalMechanics/BoltzmannGibbs.lean` | 18 | `verified_faithful` | `verified_with_caveats` | **`verified_with_caveats`** | `current` |
| [`SA-M4-W1-ArrheniusLaw-v1`](#sa-m4-w1-arrheniuslaw-v1) | `M4-W1-ArrheniusLaw` | A 组（枢纽） | `ChemPaperLib/Kinetics/ArrheniusLaw.lean` | 24 | `verified_with_caveats` | `verified_with_caveats` | **`verified_with_caveats`** | `current` |
| [`SA-M1-A3-v1`](#sa-m1-a3-v1) | `M1-A3` | A 组（枢纽） | `ChemPaperLib/Thermodynamics/OpenThermodynamics.lean` | 8 | `verified_faithful` | `verified_faithful` | **`verified_faithful`** | `current` |
| [`SA-M4-W5-ScalarFlows-v1`](#sa-m4-w5-scalarflows-v1) | `M4-W5-ScalarFlows` | A 组（枢纽） | `ChemPaperLib/Dynamics/ScalarFlows.lean` | 16 | `verified_faithful` | `verified_with_caveats` | **`verified_with_caveats`** | `current` |
| [`SA-M4-W1-SpinHalf-v2`](#sa-m4-w1-spinhalf-v2) | `M4-W1-SpinHalf` | A 组（枢纽） | `ChemPaperLib/QuantumChemistry/SpinHalf.lean` | 16 | `verified_faithful` | `verified_faithful` | **`verified_faithful`** | `current` |
| [`SA-M4-W1-LangmuirIsotherm-v1`](#sa-m4-w1-langmuirisotherm-v1) | `M4-W1-LangmuirIsotherm` | A 组（枢纽） | `ChemPaperLib/SurfaceAndCatalysis/LangmuirIsotherm.lean` | 25 | `verified_with_caveats` | `verified_with_caveats` | **`verified_with_caveats`** | `current` |
| [`SA-M3-MolecularGraph-v1`](#sa-m3-moleculargraph-v1) | `M3-MolecularGraph` | A 组（枢纽） | `ChemPaperLib/Structure/MolecularGraph.lean` | 11 | `verified_with_caveats` | `verified_with_caveats` | **`verified_with_caveats`** | `current` |
| [`SA-M2-GibbsDuhem-v1`](#sa-m2-gibbsduhem-v1) | `M2-GibbsDuhem` | A 组（枢纽） | `ChemPaperLib/Thermodynamics/GibbsDuhem.lean` | 7 | `verified_faithful` | `verified_faithful` | **`verified_faithful`** | `current` |
| [`SA-M2-Stoichiometry-v1`](#sa-m2-stoichiometry-v1) | `M2-Stoichiometry` | A 组（枢纽） | `ChemPaperLib/Foundations/Stoichiometry.lean` | 15 | `verified_faithful` | `verified_faithful` | **`verified_faithful`** | `current` |
| [`SA-M4-W5-MicrocanonicalEnsemble-v1`](#sa-m4-w5-microcanonicalensemble-v1) | `M4-W5-MicrocanonicalEnsemble` | A 组（枢纽） | `ChemPaperLib/StatisticalMechanics/MicrocanonicalEnsemble.lean` | 16 | `verified_with_caveats` | `verified_with_caveats` | **`verified_with_caveats`** | `current` |
| [`SA-Conjecture-UniversalIonization-v2`](#sa-conjecture-universalionization-v2) | `Conjecture-UniversalIonization` | B 组（伴随论文） | `Conjectures/UniversalIonization` | 62 | `verified_with_caveats` | `verified_with_caveats` | **`verified_with_caveats`** | `current` |
| [`SA-Conjecture-ElectrocatalysisGlobalLimits-v2`](#sa-conjecture-electrocatalysisgloballimits-v2) | `Conjecture-ElectrocatalysisGlobalLimits` | B 组（伴随论文） | `Conjectures/ElectrocatalysisGlobalLimits` | 51 | `verified_with_caveats` | `verified_with_caveats` | **`verified_with_caveats`** | `current` |
| [`SA-Conjecture-LowerEndotacticPersistence-v2`](#sa-conjecture-lowerendotacticpersistence-v2) | `Conjecture-LowerEndotacticPersistence` | B 组（伴随论文） | `Conjectures/LowerEndotacticPersistence` | 14 | `verified_faithful` | `verified_faithful` | **`verified_faithful`** | `current` |
| [`SA-Conjecture-PerdewSun-ExactExchangeBound-v2`](#sa-conjecture-perdewsun-exactexchangebound-v2) | `Conjecture-PerdewSun-ExactExchangeBound` | B 组（伴随论文） | `Conjectures/PerdewSunFx` | 61 | `verified_with_caveats` | `verified_with_caveats` | **`verified_with_caveats`** | `current` |
| [`SA-Conjecture-LJ8-GlobalOptimality-v1`](#sa-conjecture-lj8-globaloptimality-v1) | `Conjecture-LJ8-GlobalOptimality` | B 组（伴随论文） | `Conjectures/LJ8GlobalMin` | 78 | `verified_with_caveats` | `verified_with_caveats` | **`verified_with_caveats`** | `current` |
| [`SA-Conjecture-Be-IonizationBound-v1`](#sa-conjecture-be-ionizationbound-v1) | `Conjecture-Be-IonizationBound` | B 组（伴随论文） | `Conjectures/BeIonization` | 23 | `verified_with_caveats` | `verified_with_caveats` | **`verified_with_caveats`** | `current` |
| [`SA-Conjecture-Muller-AtomicQ2-PowerThreshold-v2`](#sa-conjecture-muller-atomicq2-powerthreshold-v2) | `Conjecture-Muller-AtomicQ2-PowerThreshold` | B 组（伴随论文） | `Conjectures/MullerQ2Atomic` | 149 | `verified_with_caveats` | `verified_with_caveats` | **`verified_with_caveats`** | `current` |
| [`SA-Conjecture-2DLJ5to7-GlobalOptimality-v2`](#sa-conjecture-2dlj5to7-globaloptimality-v2) | `Conjecture-2DLJ5to7-GlobalOptimality` | B 组（伴随论文） | `Conjectures/MorseAnd2DLJ` | 106 | `verified_with_caveats` | `verified_with_caveats` | **`verified_with_caveats`** | `current` |
| [`SA-Conjecture-CatalysisHopf-ERK-v2`](#sa-conjecture-catalysishopf-erk-v2) | `Conjecture-CatalysisHopf-ERK` | B 组（伴随论文） | `Conjectures/CatalysisHopfERK` | 102 | `verified_with_caveats` | `verified_with_caveats` | **`verified_with_caveats`** | `current` |
| [`SA-Conjecture-PhaseEq-NRTL-Wilson-v1`](#sa-conjecture-phaseeq-nrtl-wilson-v1) | `Conjecture-PhaseEq-NRTL-Wilson` | B 组（伴随论文） | `Conjectures/PhaseEqThermo` | 106 | `verified_with_caveats` | `verified_with_caveats` | **`verified_with_caveats`** | `current` |
| [`SA-Conjecture-FancherHorowitz-TUR-v2`](#sa-conjecture-fancherhorowitz-tur-v2) | `Conjecture-FancherHorowitz-TUR` | B 组（伴随论文） | `Conjectures/FancherHorowitz` | 63 | `verified_with_caveats` | `verified_with_caveats` | **`verified_with_caveats`** | `current` |
| [`SA-Conjecture-Mohar-MedianEigenvalues-v2`](#sa-conjecture-mohar-medianeigenvalues-v2) | `Conjecture-Mohar-MedianEigenvalues` | B 组（伴随论文） | `Conjectures/Mohar` | 64 | `verified_with_caveats` | `verified_with_caveats` | **`verified_with_caveats`** | `current` |
| [`SA-M4-W1-NernstEquation-v1`](#sa-m4-w1-nernstequation-v1) | `M4-W1-NernstEquation` | C 组（物理定律） | `ChemPaperLib/Electrochemistry/NernstEquation.lean` | 23 | `verified_with_caveats` | `verified_with_caveats` | **`verified_with_caveats`** | `current` |
| [`SA-M5-W25-ThermalDesorption-v1`](#sa-m5-w25-thermaldesorption-v1) | `M5-W25-ThermalDesorption` | C 组（物理定律） | `ChemPaperLib/SurfaceAndCatalysis/ThermalDesorption.lean` | 40 | `verified_with_caveats` | `verified_with_caveats` | **`verified_with_caveats`** | `current` |
| [`SA-M2-GibbsPhaseRule-v2`](#sa-m2-gibbsphaserule-v2) | `M2-GibbsPhaseRule` | C 组（物理定律） | `ChemPaperLib/Thermodynamics/GibbsPhaseRule.lean` | 17 | `verified_faithful` | `verified_faithful` | **`verified_faithful`** | `current` |
| [`SA-M4-W2-HammettEquation-v2`](#sa-m4-w2-hammettequation-v2) | `M4-W2-HammettEquation` | C 组（物理定律） | `ChemPaperLib/OrganicAndInorganic/HammettEquation.lean` | 16 | `verified_with_caveats` | `verified_with_caveats` | **`verified_with_caveats`** | `current` |
| [`SA-M3-Chromatography-v2`](#sa-m3-chromatography-v2) | `M3-Chromatography` | C 组（物理定律） | `ChemPaperLib/AnalyticalChemistry/Chromatography.lean` | 19 | `verified_faithful` | `verified_faithful` | **`verified_faithful`** | `current` |
| [`SA-M4-W5-HenryLaw-v2`](#sa-m4-w5-henrylaw-v2) | `M4-W5-HenryLaw` | C 组（物理定律） | `ChemPaperLib/ChemicalEngineering/HenryLaw.lean` | 16 | `verified_with_caveats` | `verified_with_caveats` | **`verified_with_caveats`** | `current` |
| [`SA-M5-W34-ClapeyronEquation-v1`](#sa-m5-w34-clapeyronequation-v1) | `M5-W34-ClapeyronEquation` | C 组（物理定律） | `ChemPaperLib/Thermodynamics/ClapeyronEquation.lean` | 15 | `verified_faithful` | `verified_faithful` | **`verified_faithful`** | `current` |
| [`SA-M5-W34-VanTHoffEquation-v1`](#sa-m5-w34-vanthoffequation-v1) | `M5-W34-VanTHoffEquation` | C 组（物理定律） | `ChemPaperLib/Thermodynamics/VanTHoffEquation.lean` | 13 | `verified_faithful` | `verified_faithful` | **`verified_faithful`** | `current` |
| [`SA-M4-W5-DulongPetit-v1`](#sa-m4-w5-dulongpetit-v1) | `M4-W5-DulongPetit` | C 组（物理定律） | `ChemPaperLib/MaterialsAndSolidState/DulongPetit.lean` | 16 | `verified_with_caveats` | `verified_faithful` | **`verified_with_caveats`** | `current` |
| [`SA-M4-W10-OsmoticVirial-v1`](#sa-m4-w10-osmoticvirial-v1) | `M4-W10-OsmoticVirial` | C 组（物理定律） | `ChemPaperLib/PolymerAndSoftMatter/OsmoticVirial.lean` | 16 | `verified_with_caveats` | `verified_with_caveats` | **`verified_with_caveats`** | `current` |
| [`SA-M3-FloryHuggins-v1`](#sa-m3-floryhuggins-v1) | `M3-FloryHuggins` | C 组（物理定律） | `ChemPaperLib/PolymerAndSoftMatter/FloryHuggins.lean` | 24 | `verified_with_caveats` | `verified_with_caveats` | **`verified_with_caveats`** | `current` |
| [`SA-M4-W16-TransitionStateTheory-v2`](#sa-m4-w16-transitionstatetheory-v2) | `M4-W16-TransitionStateTheory` | C 组（物理定律） | `ChemPaperLib/Kinetics/TransitionStateTheory.lean` | 15 | `verified_with_caveats` | `verified_with_caveats` | **`verified_with_caveats`** | `current` |
| [`SA-M5-W33-DetailedBalance-v1`](#sa-m5-w33-detailedbalance-v1) | `M5-W33-DetailedBalance` | C 组（物理定律） | `ChemPaperLib/Kinetics/DetailedBalance.lean` | 19 | `verified_faithful` | `verified_faithful` | **`verified_faithful`** | `current` |

### 保留的历史 `superseded` 记录（15 条）

遵循只追加不改写原则，以下 15 条 `v1` 记录在日志中逐字节保留（保留其原始 `9708f572` 或 `620b4b4b` 快照 YAML），在 `d3ab7113` 处的派生状态为 `superseded`：

| 历史记录 | 条目 ID | `v1` 结论 | 替代记录 | 原因 |
|---|---|---|---|---|
| [`SA-M4-W1-SpinHalf-v1`](#sa-m4-w1-spinhalf-v1) | `M4-W1-SpinHalf` | `needs_revision` | [`SA-M4-W1-SpinHalf-v2`](#sa-m4-w1-spinhalf-v2) | PR #66 修正目录标题与域摘要后在 `77c4469c` 复审 |
| [`SA-M2-GibbsPhaseRule-v1`](#sa-m2-gibbsphaserule-v1) | `M2-GibbsPhaseRule` | `verified_faithful` | [`SA-M2-GibbsPhaseRule-v2`](#sa-m2-gibbsphaserule-v2) | `v1` 监听全局 `docs/domains.md`；在 `77c4469c` 刷新 |
| [`SA-M4-W2-HammettEquation-v1`](#sa-m4-w2-hammettequation-v1) | `M4-W2-HammettEquation` | `verified_with_caveats` | [`SA-M4-W2-HammettEquation-v2`](#sa-m4-w2-hammettequation-v2) | `v1` 监听全局 `docs/domains.md`；在 `77c4469c` 刷新 |
| [`SA-M3-Chromatography-v1`](#sa-m3-chromatography-v1) | `M3-Chromatography` | `verified_faithful` | [`SA-M3-Chromatography-v2`](#sa-m3-chromatography-v2) | `v1` 监听全局 `docs/domains.md`；在 `77c4469c` 刷新 |
| [`SA-M4-W5-HenryLaw-v1`](#sa-m4-w5-henrylaw-v1) | `M4-W5-HenryLaw` | `verified_with_caveats` | [`SA-M4-W5-HenryLaw-v2`](#sa-m4-w5-henrylaw-v2) | `v1` 监听全局 `docs/domains.md`；在 `77c4469c` 刷新 |
| [`SA-Conjecture-Muller-AtomicQ2-PowerThreshold-v1`](#sa-conjecture-muller-atomicq2-powerthreshold-v1) | `Conjecture-Muller-AtomicQ2-PowerThreshold` | `needs_revision` | [`SA-Conjecture-Muller-AtomicQ2-PowerThreshold-v2`](#sa-conjecture-muller-atomicq2-powerthreshold-v2) | PR #70 与 PR #72 修正伴随论文措辞与复现口径后在 `d3ab7113` 复审 |
| [`SA-Conjecture-2DLJ5to7-GlobalOptimality-v1`](#sa-conjecture-2dlj5to7-globaloptimality-v1) | `Conjecture-2DLJ5to7-GlobalOptimality` | `needs_revision` | [`SA-Conjecture-2DLJ5to7-GlobalOptimality-v2`](#sa-conjecture-2dlj5to7-globaloptimality-v2) | PR #70 与 PR #72 修正伴随论文措辞与证书分布说明后在 `d3ab7113` 复审 |
| [`SA-Conjecture-CatalysisHopf-ERK-v1`](#sa-conjecture-catalysishopf-erk-v1) | `Conjecture-CatalysisHopf-ERK` | `needs_revision` | [`SA-Conjecture-CatalysisHopf-ERK-v2`](#sa-conjecture-catalysishopf-erk-v2) | PR #70 与 PR #72 修正根数、复现命令与内核归属口径后在 `d3ab7113` 复审 |
| [`SA-Conjecture-FancherHorowitz-TUR-v1`](#sa-conjecture-fancherhorowitz-tur-v1) | `Conjecture-FancherHorowitz-TUR` | `needs_revision` | [`SA-Conjecture-FancherHorowitz-TUR-v2`](#sa-conjecture-fancherhorowitz-tur-v2) | PR #70 与 PR #72 修正逼近措辞、外部枚举分层与清单统计后在 `d3ab7113` 复审 |
| [`SA-Conjecture-Mohar-MedianEigenvalues-v1`](#sa-conjecture-mohar-medianeigenvalues-v1) | `Conjecture-Mohar-MedianEigenvalues` | `needs_revision` | [`SA-Conjecture-Mohar-MedianEigenvalues-v2`](#sa-conjecture-mohar-medianeigenvalues-v2) | PR #70 与 PR #72 修正证据归属、命名空间/脚本名与尾测度口径后在 `d3ab7113` 复审 |
| [`SA-Conjecture-UniversalIonization-v1`](#sa-conjecture-universalionization-v1) | `Conjecture-UniversalIonization` | `verified_with_caveats` | [`SA-Conjecture-UniversalIonization-v2`](#sa-conjecture-universalionization-v2) | `v1` 监听全局 `PAPERS.md`；套件源码未改动，在 `d3ab7113` 刷新 |
| [`SA-Conjecture-ElectrocatalysisGlobalLimits-v1`](#sa-conjecture-electrocatalysisgloballimits-v1) | `Conjecture-ElectrocatalysisGlobalLimits` | `verified_with_caveats` | [`SA-Conjecture-ElectrocatalysisGlobalLimits-v2`](#sa-conjecture-electrocatalysisgloballimits-v2) | `v1` 监听全局 `PAPERS.md`；套件源码未改动，在 `d3ab7113` 刷新 |
| [`SA-Conjecture-LowerEndotacticPersistence-v1`](#sa-conjecture-lowerendotacticpersistence-v1) | `Conjecture-LowerEndotacticPersistence` | `verified_faithful` | [`SA-Conjecture-LowerEndotacticPersistence-v2`](#sa-conjecture-lowerendotacticpersistence-v2) | `v1` 监听全局 `PAPERS.md`；套件源码未改动，在 `d3ab7113` 刷新 |
| [`SA-Conjecture-PerdewSun-ExactExchangeBound-v1`](#sa-conjecture-perdewsun-exactexchangebound-v1) | `Conjecture-PerdewSun-ExactExchangeBound` | `verified_with_caveats` | [`SA-Conjecture-PerdewSun-ExactExchangeBound-v2`](#sa-conjecture-perdewsun-exactexchangebound-v2) | `v1` 监听全局 `PAPERS.md`；套件源码未改动，在 `d3ab7113` 刷新 |
| [`SA-M4-W16-TransitionStateTheory-v1`](#sa-m4-w16-transitionstatetheory-v1) | `M4-W16-TransitionStateTheory` | `verified_with_caveats` | [`SA-M4-W16-TransitionStateTheory-v2`](#sa-m4-w16-transitionstatetheory-v2) | 监听依赖 `CollisionTheory.lean` 在 PR #69 完成保持行为不变的重构；在 `d3ab7113` 刷新 |

## 待审 Tier-0 目录条目（0 条）

全部 **39 / 39（100.0%）** 条 Tier-0 `proved` 目录条目均已在 `d3ab7113` 通过独立双模型盲审（Tier-0 `pending` 为 **0**）。[`formalization.yaml`](../../formalization.yaml) 中其余 **486** 条非 Tier-0 `proved` 条目（`525 - 39`，涵盖全部 7 套 `Papers/` 套件、其余未审猜想/comparator 条目及 `core_library` 核心库模块）仍处于 `pending`（待核定），留待 Tier-1 审计扩展。

## 可执行的 `needs_revision` 修正队列（0 条）

在 `d3ab7113` 处当前开放的 `needs_revision` 项为 **0**。此前全部 5 项伴随论文措辞、复现与内核归属问题（`Conjecture-Muller-AtomicQ2-PowerThreshold`、`Conjecture-2DLJ5to7-GlobalOptimality`、`Conjecture-CatalysisHopf-ERK`、`Conjecture-FancherHorowitz-TUR` 与 `Conjecture-Mohar-MedianEigenvalues`）均已在 PR #70 与 PR #72 中修正，并由下方追加的 `v2` 记录复审通过。下一阶段面向未审 `Papers/` 套件与 `core_library` 模块的开放审计任务见 [`GETTING_STARTED_TASKS.md`](GETTING_STARTED_TASKS.md#赛道-1--语义保真审计零-lean-门槛)。

## 目录条目审计记录（`audit_kind: catalog_entry`）

### SA-M1-Network-v1

```yaml
record_id: SA-M1-Network-v1
audit_kind: catalog_entry
entry_id: M1-Network
module: ChemPaperLib/Kinetics/Network.lean
watched_files:
  - ChemPaperLib/Kinetics/Network.lean
audited_commit: 9708f5725fdf3bb79ce22c5a1eb7e00e973fd4da
scope: full_registered_decls
derived_status: current
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_2_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 8
audited_declarations:
  - ChemPaperLib.Kinetics.ReactionNetwork.columnMap_single
  - ChemPaperLib.Kinetics.ReactionNetwork.incidenceMap_single
  - ChemPaperLib.Kinetics.ReactionNetwork.complexMap_incidenceColumn
  - ChemPaperLib.Kinetics.ReactionNetwork.sum_incidenceColumn
  - ChemPaperLib.Kinetics.ReactionNetwork.sum_incidenceMap
  - ChemPaperLib.Kinetics.ReactionNetwork.isSiphon_iff
  - ChemPaperLib.Kinetics.ReactionNetwork.SblindSubspace_le_S0Subspace
  - ChemPaperLib.Kinetics.ReactionNetwork.embeddedNetwork_hasNoIsolatedComplexes
```

- **`checks.symbol`**：与化学反应网络标准线性代数及虹吸（siphon）定义逐条吻合：`columnMap_single` 与 `incidenceMap_single` 刻画基向量在列映射与关联列 `e_target - e_source` 上的作用；`complexMap_incidenceColumn` 给出 `Y A_r = y_target - y_source`；`sum_incidenceColumn` 与 `sum_incidenceMap` 给出复合物层面的关联矩阵零和性质；`isSiphon_iff` 给出虹吸的逆否等价刻画；`SblindSubspace_le_S0Subspace` 证明 `σ`-盲反应张成空间包含于 `S ∩ {x : x|_σ = 0}`；`embeddedNetwork_hasNoIsolatedComplexes` 证明嵌入投影网络中每个复合物均关联于至少一条反应。
- **`checks.premises`**：仅依赖有限可判定指标类型（`S`、`C`、`R`）与自然数化学计量向量；8 条已登记声明均为无条件恒等式或等价命题（本模块无 `ModelAssumptions` 结构体）。`IsSiphon ∅` 在非空网络上也空真成立（非空性由 `RealisableSiphon` 另行施加）；`SblindSubspace_le_S0Subspace` 无需虹吸前提即可对任意 `σ` 成立；含孤立复合物的网络反例说明 `embeddedNetwork_hasNoIsolatedComplexes` 仅针对由反应端点构造的嵌入投影成立。
- **`checks.strength`**：为精确的有限维骨架恒等式，无动力学或温度有效窗口限制。关联零和成立在复合物层面，不意味着物种浓度之和守恒。模块虽定义了亏格 `dim(ker Y ∩ im I)`、连通类与化学计量相容类，但已登记的 8 条定理不包含 `δ = n - ℓ - s` 计数恒等式、亏格定理或持久性定理。
- **`boundaries`**：允许平行反应、投影自环、孤立复合物及多个标签对应同一复合物向量；`S0Subspace` 定义为 `stoichSubspace ∩ {x : x|_σ = 0}`；`HasNoIsolatedComplexes` 仅表示无孤立端点，不蕴含连通性或弱可逆性；遵循非空虹吸文献约定时需显式附加 `σ.Nonempty`。
- **`evidence`**：一手文献：Horn & Jackson (1972)；Feinberg (1979, 1995)；Shiu & Sturmfels, *Bull. Math. Biol.* 72 (2010) 1448–1450；Angeli, De Leenheer & Sontag (2011)；Müller, *J. Nonlinear Sci.* 33 (2023), §2.1 与 Eq. (4)。 `standard_only` 公理档位由仓库 CI 在 `audited_commit`（`9708f5725fdf3bb79ce22c5a1eb7e00e973fd4da`）上认证；双盲语义审稿会话本身为严格只读源码审查，未触发项目重构建。可复现公理复查命令：

```bash
scripts/verify_axioms.sh --profile standard_only ChemPaperLib.Kinetics.Network \
  ChemPaperLib.Kinetics.ReactionNetwork.columnMap_single ChemPaperLib.Kinetics.ReactionNetwork.incidenceMap_single ChemPaperLib.Kinetics.ReactionNetwork.complexMap_incidenceColumn \
  ChemPaperLib.Kinetics.ReactionNetwork.sum_incidenceColumn ChemPaperLib.Kinetics.ReactionNetwork.sum_incidenceMap ChemPaperLib.Kinetics.ReactionNetwork.isSiphon_iff \
  ChemPaperLib.Kinetics.ReactionNetwork.SblindSubspace_le_S0Subspace ChemPaperLib.Kinetics.ReactionNetwork.embeddedNetwork_hasNoIsolatedComplexes
```

### SA-M1-MassAction-v1

```yaml
record_id: SA-M1-MassAction-v1
audit_kind: catalog_entry
entry_id: M1-MassAction
module: ChemPaperLib/Kinetics/MassAction.lean
watched_files:
  - ChemPaperLib/Kinetics/MassAction.lean
  - ChemPaperLib/Kinetics/Network.lean
audited_commit: 9708f5725fdf3bb79ce22c5a1eb7e00e973fd4da
scope: full_registered_decls
derived_status: current
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_2_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 4
audited_declarations:
  - ChemPaperLib.Kinetics.ReactionNetwork.sum_laplacian
  - ChemPaperLib.Kinetics.ReactionNetwork.massActionVF_eq_sum
  - ChemPaperLib.Kinetics.ReactionNetwork.massActionVF_apply
  - ChemPaperLib.Kinetics.ReactionNetwork.IsComplexBalanced.isPosEquilibrium
```

- **`checks.symbol`**：与 Horn–Jackson / Feinberg 质量作用动力学表述一致：`sum_laplacian` 证明 `∑_c (A_k z)_c = 0`；`massActionVF_eq_sum` 与 `massActionVF_apply` 分别以向量和物种分量形式展开 `V(x) = ∑_r k_r x^{y_source(r)} (y_target(r) - y_source(r))`；`IsComplexBalanced.isPosEquilibrium` 证明复合物平衡正态 `x > 0 ∧ A_k x^y = 0` 蕴含正平衡态 `Y A_k x^y = 0`。
- **`checks.premises`**：基于有限标号反应网络。三条代数恒等式对任意实数速率 `k` 与浓度 `x` 均成立（`PosRates` 另行定义，未作为这三条恒等式的前提）。在 `IsComplexBalanced.isPosEquilibrium` 中去掉复合物平衡前提，单反应 `A → B`（`x_A = x_B = k = 1`）即给出非零向量场反例；去掉 `PosRates` 时，`0 → A`（`k = -1`）在 `x = 0` 处向量场指向非负象限外。本模块无 `ModelAssumptions` 结构体。
- **`checks.strength`**：作为多项式恒等式精确成立，在正速率与非负浓度域内对应化学质量作用律。`IsComplexBalanced.isPosEquilibrium` 通过 `Y` 的线性性一步展开；本条目未登记相容类不变性、正平衡存在性、细致平衡或全局稳定性定理。
- **`boundaries`**：复合物计量系数取自然数（空支撑单项式为 `1`）；复合物平衡仅单向蕴含正定态；细致平衡与嵌入速率仅为定义；零和守恒发生在复合物空间而非物种空间。
- **`evidence`**：一手文献：Horn & Jackson (1972)；Feinberg (1987, 1995)；Müller, *J. Nonlinear Sci.* 33 (2023), §2.1 与 Eq. (4)。 `standard_only` 公理档位由仓库 CI 在 `audited_commit`（`9708f5725fdf3bb79ce22c5a1eb7e00e973fd4da`）上认证；双盲语义审稿会话本身为严格只读源码审查，未触发项目重构建。可复现公理复查命令：

```bash
scripts/verify_axioms.sh --profile standard_only ChemPaperLib.Kinetics.MassAction ChemPaperLib.Kinetics.ReactionNetwork.sum_laplacian ChemPaperLib.Kinetics.ReactionNetwork.massActionVF_eq_sum ChemPaperLib.Kinetics.ReactionNetwork.massActionVF_apply ChemPaperLib.Kinetics.ReactionNetwork.IsComplexBalanced.isPosEquilibrium
```

### SA-M1-Flow-v1

```yaml
record_id: SA-M1-Flow-v1
audit_kind: catalog_entry
entry_id: M1-Flow
module: ChemPaperLib/Dynamics/Flow.lean
watched_files:
  - ChemPaperLib/Dynamics/Flow.lean
  - ChemPaperLib/Kinetics/Network.lean
  - ChemPaperLib/Kinetics/MassAction.lean
audited_commit: 9708f5725fdf3bb79ce22c5a1eb7e00e973fd4da
scope: full_registered_decls
derived_status: current
auditors:
  claude_opus_5_5: verified_with_caveats
  gpt_6_2_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 2
audited_declarations:
  - ChemPaperLib.Dynamics.isGlobalForwardSolution_iff_ici
  - ChemPaperLib.Dynamics.hornJacksonEnergy_nonneg
```

- **`checks.symbol`**：`isGlobalForwardSolution_iff_ici` 给出半直线 `[0, ∞)` 上的前向解谓词与附加 `t > 0` 处通常可微条件的等价性；`hornJacksonEnergy_nonneg` 对 `x* > 0` 与 `x ≥ 0` 证明 Horn–Jackson 相对熵函数 `∑_i [x_i (log(x_i / x*_i) - 1) + x*_i] ≥ 0`，并显式处理边界分量 `x_i = 0`。
- **`checks.premises`**：`isGlobalForwardSolution_iff_ici` 无额外数学前提（`t = 0` 仅要求在 `[0, ∞)` 内的右导数；零向量场配常值轨线即可见证）。`hornJacksonEnergy_nonneg` 依赖有限维坐标、`IsPos xStar` 与 `∀ i, 0 ≤ x i`。去掉 `IsPos xStar` 时，单分量 `x = 1, x* = 0` 在 Lean 全域化除法与 `Real.log 0 = 0` 下给出 `-1 < 0` 的明确反例；去掉 `0 ≤ x` 则超出对数解析定义域。
- **`checks.strength`**：`isGlobalForwardSolution_iff_ici` 为定义层面的等价化简（`t > 0` 时 `[0, ∞)` 为邻域），`hornJacksonEnergy_nonneg` 给出 Horn–Jackson Lyapunov 函数的逐点非负性。**范围说明**：目录标题包含“convergence（收敛）”，但 `GloballyConvergesTo`、`LocallyAsymptoticallyStableWithin` 与 `ComplexBalancedGACAt` 仅为定义，两条已登记定理均未证明轨线收敛（例如 `x(t) = t` 满足 `x' = 1` 的全局前向解却无有限极限）。
- **`boundaries`**：`IsGlobalForwardSolution` 仅为对给定轨线的谓词，不证明解的全局存在性；`hornJacksonEnergy_nonneg` 既不刻画取等条件（`x = x*`），也不给出沿轨线的下降率，且不含复合物平衡或温度标度。
- **`evidence`**：一手文献：Horn & Jackson (1972)；Feinberg (1995)；Müller, *J. Nonlinear Sci.* 33 (2023), Eq. (11)。 `standard_only` 公理档位由仓库 CI 在 `audited_commit`（`9708f5725fdf3bb79ce22c5a1eb7e00e973fd4da`）上认证；双盲语义审稿会话本身为严格只读源码审查，未触发项目重构建。可复现公理复查命令：

```bash
scripts/verify_axioms.sh --profile standard_only ChemPaperLib.Dynamics.Flow ChemPaperLib.Dynamics.isGlobalForwardSolution_iff_ici ChemPaperLib.Dynamics.hornJacksonEnergy_nonneg
```

### SA-M4-W1-Equipartition-v1

```yaml
record_id: SA-M4-W1-Equipartition-v1
audit_kind: catalog_entry
entry_id: M4-W1-Equipartition
module: ChemPaperLib/StatisticalMechanics/Equipartition.lean
watched_files:
  - ChemPaperLib/StatisticalMechanics/Equipartition.lean
  - ChemPaperLib/Foundations/Premises.lean
audited_commit: 9708f5725fdf3bb79ce22c5a1eb7e00e973fd4da
scope: full_registered_decls
derived_status: current
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_2_astra: verified_faithful
verdict: verified_faithful
audited_declarations_count: 16
audited_declarations:
  - ChemPaperLib.StatisticalMechanics.Equipartition.gaussZ_eq
  - ChemPaperLib.StatisticalMechanics.Equipartition.gaussMoment2_eq
  - ChemPaperLib.StatisticalMechanics.Equipartition.gaussZ_pos
  - ChemPaperLib.StatisticalMechanics.Equipartition.gaussMoment2_pos
  - ChemPaperLib.StatisticalMechanics.Equipartition.equipartition_per_degree
  - ChemPaperLib.StatisticalMechanics.Equipartition.equipartition_dofSum
  - ChemPaperLib.StatisticalMechanics.Equipartition.equipartition_ratio_independent_of_T
  - ChemPaperLib.StatisticalMechanics.Equipartition.equipartition_strictMono_in_T
  - ChemPaperLib.StatisticalMechanics.Equipartition.idealGasMeanEnergy_eq
  - ChemPaperLib.StatisticalMechanics.Equipartition.idealGasHeatCapacity
  - ChemPaperLib.StatisticalMechanics.Equipartition.harmonic_kinetic_eq_potential
  - ChemPaperLib.StatisticalMechanics.Equipartition.harmonicMeanEnergy_eq
  - ChemPaperLib.StatisticalMechanics.Equipartition.harmonicHeatCapacity
  - ChemPaperLib.StatisticalMechanics.Equipartition.dulongPetit
  - ChemPaperLib.StatisticalMechanics.Equipartition.dofSumEnergy_nonneg
  - ChemPaperLib.StatisticalMechanics.Equipartition.modelAssumptions_nonempty
```

- **`checks.symbol`**：与经典高斯能量均分定理及定容热容教材表述精确吻合：`gaussZ_eq`（`√(π/b)`）、`gaussMoment2_eq`（`1/(2b)`）、`gaussZ_pos`、`gaussMoment2_pos`；`equipartition_per_degree`（`c⟨x²⟩ = kT/2`）、`equipartition_dofSum`（`n kT/2`）、`equipartition_ratio_independent_of_T`（`c₂/c₁`）、`equipartition_strictMono_in_T`；`idealGasMeanEnergy_eq`（`3NkT/2`）与 `idealGasHeatCapacity`（`3Nk/2`）；`harmonic_kinetic_eq_potential`、`harmonicMeanEnergy_eq`（`kT`）、`harmonicHeatCapacity`（`k`）、`dulongPetit`（`6N` 个二次自由度得 `3Nk`）、`dofSumEnergy_nonneg` 及 `modelAssumptions_nonempty`。
- **`checks.premises`**：高斯积分部分消耗 `0 < b`，均分与热容部分消耗 `0 < k, 0 < T, 0 < c`（及逐模态正性 `0 < c_i`）。`modelAssumptions_nonempty` 以 `T = k = c = 1` 显式见证 `ModelAssumptions`（继承 `PositiveTemperature`）非空。反例：去掉 `0 < c` 取 `c = 0, k = T = 1`，则 `dofEnergy = 0 ≠ kT/2`；去掉 `0 < b` 会使物理积分发散（Lean 全域化积分返回 `0` 掩盖了发散）。
- **`checks.strength`**：在全部正参数域内精确成立；物理上对应经典高温极限 `ℏω/(kT) ≪ 1`。热容均在固定粒子数 `N` 与二次系数下对温度 `T` 求导（定容热容 `C_V` 口径）。
- **`boundaries`**：仅涵盖独立二次自由度（不含耦合相互作用哈密顿量、一般 `⟨x ∂H/∂x⟩` 均分式、量子冻结、非谐修正、有限空间截断或温变系数）；理想气体按单原子每粒子 3 个平动自由度计；`equipartition_ratio_independent_of_T` 比较的是二阶矩（方差）之比而非能量之比。
- **`evidence`**：一手文献：NIST DLMF Eq. 5.9.1；Tong, *Statistical Physics*, §2.2.1 Eq. (2.57)；Dulong & Petit (1819)；Tolman (1938)；Arovas, *Thermodynamics and Statistical Mechanics*, §4.7。 `standard_only` 公理档位由仓库 CI 在 `audited_commit`（`9708f5725fdf3bb79ce22c5a1eb7e00e973fd4da`）上认证；双盲语义审稿会话本身为严格只读源码审查，未触发项目重构建。可复现公理复查命令：

```bash
scripts/verify_axioms.sh --profile standard_only ChemPaperLib.StatisticalMechanics.Equipartition \
  ChemPaperLib.StatisticalMechanics.Equipartition.gaussZ_eq ChemPaperLib.StatisticalMechanics.Equipartition.gaussMoment2_eq ChemPaperLib.StatisticalMechanics.Equipartition.gaussZ_pos \
  ChemPaperLib.StatisticalMechanics.Equipartition.gaussMoment2_pos ChemPaperLib.StatisticalMechanics.Equipartition.equipartition_per_degree ChemPaperLib.StatisticalMechanics.Equipartition.equipartition_dofSum \
  ChemPaperLib.StatisticalMechanics.Equipartition.equipartition_ratio_independent_of_T ChemPaperLib.StatisticalMechanics.Equipartition.equipartition_strictMono_in_T ChemPaperLib.StatisticalMechanics.Equipartition.idealGasMeanEnergy_eq \
  ChemPaperLib.StatisticalMechanics.Equipartition.idealGasHeatCapacity ChemPaperLib.StatisticalMechanics.Equipartition.harmonic_kinetic_eq_potential ChemPaperLib.StatisticalMechanics.Equipartition.harmonicMeanEnergy_eq \
  ChemPaperLib.StatisticalMechanics.Equipartition.harmonicHeatCapacity ChemPaperLib.StatisticalMechanics.Equipartition.dulongPetit ChemPaperLib.StatisticalMechanics.Equipartition.dofSumEnergy_nonneg \
  ChemPaperLib.StatisticalMechanics.Equipartition.modelAssumptions_nonempty
```

### SA-M3-BoltzmannGibbs-v1

```yaml
record_id: SA-M3-BoltzmannGibbs-v1
audit_kind: catalog_entry
entry_id: M3-BoltzmannGibbs
module: ChemPaperLib/StatisticalMechanics/BoltzmannGibbs.lean
watched_files:
  - ChemPaperLib/StatisticalMechanics/BoltzmannGibbs.lean
audited_commit: 9708f5725fdf3bb79ce22c5a1eb7e00e973fd4da
scope: full_registered_decls
derived_status: current
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_2_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 18
audited_declarations:
  - ChemPaperLib.StatisticalMechanics.BoltzmannGibbs.Z_pos
  - ChemPaperLib.StatisticalMechanics.BoltzmannGibbs.boltz_pos
  - ChemPaperLib.StatisticalMechanics.BoltzmannGibbs.boltz_sum_one
  - ChemPaperLib.StatisticalMechanics.BoltzmannGibbs.boltz_ratio
  - ChemPaperLib.StatisticalMechanics.BoltzmannGibbs.boltz_ratio_strictAnti
  - ChemPaperLib.StatisticalMechanics.BoltzmannGibbs.gibbs_inequality
  - ChemPaperLib.StatisticalMechanics.BoltzmannGibbs.gibbs_inequality_eq_iff
  - ChemPaperLib.StatisticalMechanics.BoltzmannGibbs.entropy_eq_beta_energy_sub_logZ
  - ChemPaperLib.StatisticalMechanics.BoltzmannGibbs.entropy_le_boltz
  - ChemPaperLib.StatisticalMechanics.BoltzmannGibbs.meanE_hasDerivAt
  - ChemPaperLib.StatisticalMechanics.BoltzmannGibbs.varE_nonneg
  - ChemPaperLib.StatisticalMechanics.BoltzmannGibbs.varE_eq_zero_iff
  - ChemPaperLib.StatisticalMechanics.BoltzmannGibbs.heatCapacity_nonneg
  - ChemPaperLib.StatisticalMechanics.BoltzmannGibbs.heatCapacity_eq_zero_iff
  - ChemPaperLib.StatisticalMechanics.BoltzmannGibbs.logZ_hasDerivAt
  - ChemPaperLib.StatisticalMechanics.BoltzmannGibbs.logZ_second_deriv
  - ChemPaperLib.StatisticalMechanics.BoltzmannGibbs.freeEnergy_eq_energy_sub_entropy
  - ChemPaperLib.StatisticalMechanics.BoltzmannGibbs.heatCapacity_eq_derivT
```

- **`checks.symbol`**：与有限态正则系综统计力学标准恒等式精确对应：`Z_pos`、`boltz_pos`、`boltz_sum_one`、`boltz_ratio`、`boltz_ratio_strictAnti`；`gibbs_inequality` 与 `gibbs_inequality_eq_iff`（`D(p‖q) ≥ 0` 且取等当且仅当 `p = q`，允许 `p` 含零权重）；`entropy_eq_beta_energy_sub_logZ`（`S = β⟨E⟩ + ln Z`）、`entropy_le_boltz`（定均能最大熵原理）；`meanE_hasDerivAt`（`-Var(E)`）、`varE_nonneg`、`varE_eq_zero_iff`、`heatCapacity_nonneg`、`heatCapacity_eq_zero_iff`、`logZ_hasDerivAt`、`logZ_second_deriv`、`freeEnergy_eq_energy_sub_entropy` 与 `heatCapacity_eq_derivT`。
- **`checks.premises`**：依赖 `[Fintype ι] [Nonempty ι]`、`0 < β`（`heatCapacity_eq_derivT` 中为 `0 < t`）、Gibbs 不等式中的归一化与正性前提 `hp, hq, hp1, hq1`，以及最大熵定理中的定均能前提 `hU`。本模块无 `ModelAssumptions` 结构体（`Bool` 配能级 `0, 1` 与 `β = 1` 即构成正方差非退化实例）。反例：去掉 `[Nonempty ι]` 则 `Z = 0` 且概率和为 `0 ≠ 1`；去掉 `hq` 时 `p = (1, 0), q = (0, 1)` 在 Lean 全域化下使 KL 散度为 `0` 却 `p ≠ q`；去掉 `hU` 时均匀分布熵可高于 Boltzmann 分布；`β = 0` 时非常数谱也出现 `C = 0`。另注：`0 < β` 为物理正温度限制（`Z_pos` 证明未实际使用），且 `boltz_ratio_strictAnti` 中显式参数 `_β` 未使用。
- **`checks.strength`**：对任意有限能谱与 `β > 0` 精确成立，由无量纲能级差 `β(E_i - E_j)` 控制，无小能隙近似。在 `β = 0` 处有限和正性与归一化按定义仍成立，但 `C = 0` 不再等价于常数能谱。
- **`boundaries`**：采用 `k_B = 1`、`β = 1/T` 与固定有限能谱约定（仅定容热容 `C_V`，不含连续谱、热力学极限或相变）；`entropy_le_boltz` 要求竞争分布具有精确相等的平均能量；**命名提示**：标识符 `entropy_eq_beta_energy_sub_logZ` 含 `sub_logZ`，但其实际定理类型与下游自由能推导均正确写为加号 `S = β⟨E⟩ + ln Z`。
- **`evidence`**：一手文献：Gibbs (1902)；Pathria & Beale, *Statistical Mechanics*, 第 3 版 (2011), §3.1–3.3；Cover & Thomas, 第 2 版 (2006), 定理 2.6.3；Chandler (1987), 第 3 章；Tong, *Statistical Physics*, §1.3 Eq. (1.30)。 `standard_only` 公理档位由仓库 CI 在 `audited_commit`（`9708f5725fdf3bb79ce22c5a1eb7e00e973fd4da`）上认证；双盲语义审稿会话本身为严格只读源码审查，未触发项目重构建。可复现公理复查命令：

```bash
scripts/verify_axioms.sh --profile standard_only ChemPaperLib.StatisticalMechanics.BoltzmannGibbs \
  ChemPaperLib.StatisticalMechanics.BoltzmannGibbs.Z_pos ChemPaperLib.StatisticalMechanics.BoltzmannGibbs.boltz_pos ChemPaperLib.StatisticalMechanics.BoltzmannGibbs.boltz_sum_one \
  ChemPaperLib.StatisticalMechanics.BoltzmannGibbs.boltz_ratio ChemPaperLib.StatisticalMechanics.BoltzmannGibbs.boltz_ratio_strictAnti ChemPaperLib.StatisticalMechanics.BoltzmannGibbs.gibbs_inequality \
  ChemPaperLib.StatisticalMechanics.BoltzmannGibbs.gibbs_inequality_eq_iff ChemPaperLib.StatisticalMechanics.BoltzmannGibbs.entropy_eq_beta_energy_sub_logZ ChemPaperLib.StatisticalMechanics.BoltzmannGibbs.entropy_le_boltz \
  ChemPaperLib.StatisticalMechanics.BoltzmannGibbs.meanE_hasDerivAt ChemPaperLib.StatisticalMechanics.BoltzmannGibbs.varE_nonneg ChemPaperLib.StatisticalMechanics.BoltzmannGibbs.varE_eq_zero_iff \
  ChemPaperLib.StatisticalMechanics.BoltzmannGibbs.heatCapacity_nonneg ChemPaperLib.StatisticalMechanics.BoltzmannGibbs.heatCapacity_eq_zero_iff ChemPaperLib.StatisticalMechanics.BoltzmannGibbs.logZ_hasDerivAt \
  ChemPaperLib.StatisticalMechanics.BoltzmannGibbs.logZ_second_deriv ChemPaperLib.StatisticalMechanics.BoltzmannGibbs.freeEnergy_eq_energy_sub_entropy ChemPaperLib.StatisticalMechanics.BoltzmannGibbs.heatCapacity_eq_derivT
```

### SA-M4-W1-ArrheniusLaw-v1

```yaml
record_id: SA-M4-W1-ArrheniusLaw-v1
audit_kind: catalog_entry
entry_id: M4-W1-ArrheniusLaw
module: ChemPaperLib/Kinetics/ArrheniusLaw.lean
watched_files:
  - ChemPaperLib/Kinetics/ArrheniusLaw.lean
  - ChemPaperLib/Foundations/Premises.lean
  - ChemPaperLib/StatisticalMechanics/Equipartition.lean
audited_commit: 9708f5725fdf3bb79ce22c5a1eb7e00e973fd4da
scope: full_registered_decls
derived_status: current
auditors:
  claude_opus_5_5: verified_with_caveats
  gpt_6_2_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 24
audited_declarations:
  - ChemPaperLib.Kinetics.ArrheniusLaw.arrhenius_pos
  - ChemPaperLib.Kinetics.ArrheniusLaw.arrhenius_eq_preExp_mul_exp
  - ChemPaperLib.Kinetics.ArrheniusLaw.log_arrhenius
  - ChemPaperLib.Kinetics.ArrheniusLaw.arrhenius_hasDerivAt
  - ChemPaperLib.Kinetics.ArrheniusLaw.arrhenius_deriv_hasDerivAt
  - ChemPaperLib.Kinetics.ArrheniusLaw.arrhenius_deriv_pos
  - ChemPaperLib.Kinetics.ArrheniusLaw.arrhenius_strictMonoOn_of_pos
  - ChemPaperLib.Kinetics.ArrheniusLaw.arrhenius_strictAntiOn_of_neg
  - ChemPaperLib.Kinetics.ArrheniusLaw.arrhenius_lt_preExp
  - ChemPaperLib.Kinetics.ArrheniusLaw.arrhenius_two_temperatures
  - ChemPaperLib.Kinetics.ArrheniusLaw.activationEnergy_recovered
  - ChemPaperLib.Kinetics.ArrheniusLaw.arrhenius_strictConvexOn_below_inflection
  - ChemPaperLib.Kinetics.ArrheniusLaw.arrhenius_strictConcaveOn_above_inflection
  - ChemPaperLib.Kinetics.ArrheniusLaw.arrhenius_tendsto_atTop
  - ChemPaperLib.Kinetics.ArrheniusLaw.arrhenius_tendsto_zero
  - ChemPaperLib.Kinetics.ArrheniusLaw.boltzmannEnergyDensity_normalized
  - ChemPaperLib.Kinetics.ArrheniusLaw.arrhenius_of_boltzmann_threshold_integral
  - ChemPaperLib.Kinetics.ArrheniusLaw.arrhenius_unique_of_differential_law
  - ChemPaperLib.Kinetics.ArrheniusLaw.arrhenius_of_differential_law_of_tendsto
  - ChemPaperLib.Kinetics.ArrheniusLaw.kramers_steady_flux_integral
  - ChemPaperLib.Kinetics.ArrheniusLaw.kramers_harmonic_escape_eq_arrhenius
  - ChemPaperLib.Kinetics.ArrheniusLaw.kramers_barrier_activation_energy
  - ChemPaperLib.Kinetics.ArrheniusLaw.firstPrinciples_arrhenius_witness
  - ChemPaperLib.Kinetics.ArrheniusLaw.modelAssumptions_nonempty
```

- **`checks.symbol`**：与 Arrhenius 速率定律 `k(T) = A exp(-E_a/(RT))`、对数/导数/双温反演形式、`k(T)` 在 `T = E_a/(2R)` 处的拐点、微分方程唯一性（`arrhenius_unique_of_differential_law`、`arrhenius_of_differential_law_of_tendsto`）、指数能量尾概率（`boltzmannEnergyDensity_normalized`、`arrhenius_of_boltzmann_threshold_integral`）以及过阻尼 Kramers 逃逸公式 `k = (ω₀ ω_b / (2πγ)) exp(-E_a/(RT))`（`kramers_steady_flux_integral`、`kramers_harmonic_escape_eq_arrhenius`、`kramers_barrier_activation_energy`）及见证精确吻合。
- **`checks.premises`**：消耗 `0 < A`、`0 < R`、`0 < T` 及正活化能条件 `0 < E_a`；Kramers 系列定理额外以 `0 < γ, ω₀, ω_b, C₀`、`HasSmoluchowskiFlux` 与 `ρ exp(βU)` 的边界渐近为显式前提（以稳态密度存在为条件）。见证：`modelAssumptions_nonempty` 给出 `(T, R, A, E_a) = (1, 1, 1, 3)`，`firstPrinciples_arrhenius_witness` 构造真实非零高斯尾 Smoluchowski 通量并验证 `exp(-3)`。反例：`E_a = 0` 或 `-1` 破坏严格递增、`k < A` 与零温极限；`A = 0` 破坏 `arrhenius_pos`；`T = 0` 不可微；`T₁ = T₂` 使双温反演分母为零。
- **`checks.strength`**：对所有 `T > 0` 精确成立。曲率分界由无量纲数 `x = E_a/(RT)` 决定：`x > 2` 严格凸，`0 < x < 2` 严格凹。单模阈值尾概率需要 `x ≥ 0`（`E_a < 0` 时真实尾概率为 `1` 而 `exp(-x) > 1`）。在 `E_a > 0` 之外，正性、对数式、导数、双温反演与微分方程唯一性对任意实数 `E_a` 依然成立；在 `E_a = 0` 处对所有 `T > 0` 恒有 `k(T) = A`，严格单调递减仅在 `E_a < 0` 时成立（`arrhenius_strictAntiOn_of_neg`）。
- **`boundaries`**：假设前因子 `A` 与活化能 `E_a` 与温度无关（不含隧穿效应、温变前因子或弯曲 Arrhenius 图）；采用摩尔口径 `R`、`E_a` 与逸度型 `C₀`；指数能量密度仅确定指数因子而不推导 `A`（一般态密度会改变尾部形式）；Kramers 逃逸公式在全实轴过阻尼谐振 Smoluchowski 模型内精确成立（不含一般势能误差界、能量扩散极限或 Grote–Hynes 记忆摩擦）；Lean 全域化在 `T = 0` 给出 `k(0) = A` 而非右极限 `0`；“拐点”指 `k(T)` 而非 `ln k(1/T)`；源码中另有公开定理 `modelAssumptions_bridge`（复述已审结论），未列入 24 条已登记声明。
- **`evidence`**：一手文献：Arrhenius, *Z. Phys. Chem.* 4 (1889) 226–248；IUPAC Gold Book A00446；Kramers, *Physica* 7 (1940) 284–304；Hänggi, Talkner & Borkovec, *Rev. Mod. Phys.* 62 (1990) 251–341, §IV；Risken, 第 2 版 (1996), 第 5 章；Atkins & de Paula, 第 11 版, 第 18 章。 `standard_only` 公理档位由仓库 CI 在 `audited_commit`（`9708f5725fdf3bb79ce22c5a1eb7e00e973fd4da`）上认证；双盲语义审稿会话本身为严格只读源码审查，未触发项目重构建。可复现公理复查命令：

```bash
scripts/verify_axioms.sh --profile standard_only ChemPaperLib.Kinetics.ArrheniusLaw \
  ChemPaperLib.Kinetics.ArrheniusLaw.arrhenius_pos ChemPaperLib.Kinetics.ArrheniusLaw.arrhenius_eq_preExp_mul_exp ChemPaperLib.Kinetics.ArrheniusLaw.log_arrhenius \
  ChemPaperLib.Kinetics.ArrheniusLaw.arrhenius_hasDerivAt ChemPaperLib.Kinetics.ArrheniusLaw.arrhenius_deriv_hasDerivAt ChemPaperLib.Kinetics.ArrheniusLaw.arrhenius_deriv_pos \
  ChemPaperLib.Kinetics.ArrheniusLaw.arrhenius_strictMonoOn_of_pos ChemPaperLib.Kinetics.ArrheniusLaw.arrhenius_strictAntiOn_of_neg ChemPaperLib.Kinetics.ArrheniusLaw.arrhenius_lt_preExp \
  ChemPaperLib.Kinetics.ArrheniusLaw.arrhenius_two_temperatures ChemPaperLib.Kinetics.ArrheniusLaw.activationEnergy_recovered ChemPaperLib.Kinetics.ArrheniusLaw.arrhenius_strictConvexOn_below_inflection \
  ChemPaperLib.Kinetics.ArrheniusLaw.arrhenius_strictConcaveOn_above_inflection ChemPaperLib.Kinetics.ArrheniusLaw.arrhenius_tendsto_atTop ChemPaperLib.Kinetics.ArrheniusLaw.arrhenius_tendsto_zero \
  ChemPaperLib.Kinetics.ArrheniusLaw.boltzmannEnergyDensity_normalized ChemPaperLib.Kinetics.ArrheniusLaw.arrhenius_of_boltzmann_threshold_integral ChemPaperLib.Kinetics.ArrheniusLaw.arrhenius_unique_of_differential_law \
  ChemPaperLib.Kinetics.ArrheniusLaw.arrhenius_of_differential_law_of_tendsto ChemPaperLib.Kinetics.ArrheniusLaw.kramers_steady_flux_integral ChemPaperLib.Kinetics.ArrheniusLaw.kramers_harmonic_escape_eq_arrhenius \
  ChemPaperLib.Kinetics.ArrheniusLaw.kramers_barrier_activation_energy ChemPaperLib.Kinetics.ArrheniusLaw.firstPrinciples_arrhenius_witness ChemPaperLib.Kinetics.ArrheniusLaw.modelAssumptions_nonempty
```

### SA-M1-A3-v1

```yaml
record_id: SA-M1-A3-v1
audit_kind: catalog_entry
entry_id: M1-A3
module: ChemPaperLib/Thermodynamics/OpenThermodynamics.lean
watched_files:
  - ChemPaperLib/Thermodynamics/OpenThermodynamics.lean
audited_commit: 9708f5725fdf3bb79ce22c5a1eb7e00e973fd4da
scope: full_registered_decls
derived_status: current
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_2_astra: verified_faithful
verdict: verified_faithful
audited_declarations_count: 8
audited_declarations:
  - ChemPaperLib.Thermodynamics.entropyProduction_nonneg
  - ChemPaperLib.Thermodynamics.entropyProduction_eq_zero_iff
  - ChemPaperLib.Thermodynamics.cycle_affinity_eq_external
  - ChemPaperLib.Thermodynamics.wegscheider_closed_loop
  - ChemPaperLib.Thermodynamics.wegscheider_closed_loop_zpow
  - ChemPaperLib.Thermodynamics.entropyProduction_balance
  - ChemPaperLib.Thermodynamics.free_energy_balance
  - ChemPaperLib.Thermodynamics.free_energy_balance_equilibrium
```

- **`checks.symbol`**：与 Schnakenberg / Rao–Esposito 开放化学反应网络热力学精确一致：`entropyProduction_nonneg`（`σ = ∑ (f_r - r_r) log(f_r/r_r) ≥ 0`）、`entropyProduction_eq_zero_iff`（`σ = 0 ↔ ∀ r, f_r = r_r`）、`cycle_affinity_eq_external`、`wegscheider_closed_loop`（`∑ c_r log(k⁺_r/k⁻_r) = 0`）、`wegscheider_closed_loop_zpow`（`∏ (k⁺_r/k⁻_r)^{c_r} = 1`）、`entropyProduction_balance`（`σ = -⟨μ_X, V(x)⟩ + P_ext`）、`free_energy_balance`（`dΦ/dt = P_ext - σ`）与 `free_energy_balance_equilibrium`（`d(Φ - ⟨μ_ref, x⟩)/dt = -σ` 且 `σ ≥ 0`）。
- **`checks.premises`**：依赖 `K.domain` 上正的正反向速率与 `hx : x ∈ K.domain`、`LocalDetailedBalance.balance`、`ActivityKinetics`、`FreeEnergyPotential.gradient`、`EquilibriumReservoirs.exactAffinity`，以及两条 Wegscheider 定理中的 `hd : K.domain.Nonempty`。结构体可构造非空（例如非空域上取常单位速率与零化学计量/零势；未单独登记 `Nonempty` 定理）。反例：去掉正性时 `f = 1, r = 0` 在 Lean 全域化对数下给出零熵产；去掉 `hc`（`blockFlux ν_X c = 0`）会残留非零内部势项；去掉 `hd` 时空域使条件空真但 `∑ c_r log(k⁺/k⁻) ≠ 0`；去掉 `hode` 在非零向量场的常值轨线上破坏自由能平衡。
- **`checks.strength`**：在无量纲标度能量约定下精确成立（不含显式 `R, T` 因子）。仅凭速率正性即可推出 `σ ≥ 0` 与细致平衡零熵产判据；其余更强的平衡方程逐项消耗上述显式结构体字段。
- **`boundaries`**：局域细致平衡作为显式前提（`LocalDetailedBalance`）引入，而非由微观可逆性推导；化学计量系数为整数（`ℤ`），电子块单列且外部热/化学库势固定；抽象化学势场仅在提供 `FreeEnergyPotential` 梯度见证时才对应自由能函数；沿给定轨线的平移自由能衰减不蕴含轨线存在性、平衡态存在性或收敛性。
- **`evidence`**：一手文献：Wegscheider (1901)；Onsager (1931)；Schnakenberg (1976)；Rao & Esposito, *Phys. Rev. X* 6 (2016) 041064, Eqs. (17, 19, 28, 50, 59, 78)；Rao & Esposito (2018)。 `standard_only` 公理档位由仓库 CI 在 `audited_commit`（`9708f5725fdf3bb79ce22c5a1eb7e00e973fd4da`）上认证；双盲语义审稿会话本身为严格只读源码审查，未触发项目重构建。可复现公理复查命令：

```bash
scripts/verify_axioms.sh --profile standard_only ChemPaperLib.Thermodynamics.OpenThermodynamics \
  ChemPaperLib.Thermodynamics.entropyProduction_nonneg ChemPaperLib.Thermodynamics.entropyProduction_eq_zero_iff ChemPaperLib.Thermodynamics.cycle_affinity_eq_external \
  ChemPaperLib.Thermodynamics.wegscheider_closed_loop ChemPaperLib.Thermodynamics.wegscheider_closed_loop_zpow ChemPaperLib.Thermodynamics.entropyProduction_balance \
  ChemPaperLib.Thermodynamics.free_energy_balance ChemPaperLib.Thermodynamics.free_energy_balance_equilibrium
```

### SA-M4-W5-ScalarFlows-v1

```yaml
record_id: SA-M4-W5-ScalarFlows-v1
audit_kind: catalog_entry
entry_id: M4-W5-ScalarFlows
module: ChemPaperLib/Dynamics/ScalarFlows.lean
watched_files:
  - ChemPaperLib/Dynamics/ScalarFlows.lean
  - ChemPaperLib/Dynamics/Flow.lean
audited_commit: 9708f5725fdf3bb79ce22c5a1eb7e00e973fd4da
scope: full_registered_decls
derived_status: current
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_2_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 16
audited_declarations:
  - ChemPaperLib.Dynamics.ScalarFlows.forwardSegment_iff
  - ChemPaperLib.Dynamics.ScalarFlows.trajectories_eqOn_of_meet
  - ChemPaperLib.Dynamics.ScalarFlows.trajectories_preserve_order
  - ChemPaperLib.Dynamics.ScalarFlows.stationary_of_reaches_zero
  - ChemPaperLib.Dynamics.ScalarFlows.orbit_trichotomy
  - ChemPaperLib.Dynamics.ScalarFlows.orbit_monotone_or_antitone
  - ChemPaperLib.Dynamics.ScalarFlows.stationary_of_return
  - ChemPaperLib.Dynamics.ScalarFlows.periodic_trajectory_constant
  - ChemPaperLib.Dynamics.ScalarFlows.simple_zero_isolated
  - ChemPaperLib.Dynamics.ScalarFlows.local_exponential_estimate
  - ChemPaperLib.Dynamics.ScalarFlows.lyapunovStable_of_deriv_neg
  - ChemPaperLib.Dynamics.ScalarFlows.nearby_forward_existence
  - ChemPaperLib.Dynamics.ScalarFlows.asymptoticallyStable_of_deriv_neg
  - ChemPaperLib.Dynamics.ScalarFlows.unstable_of_deriv_pos
  - ChemPaperLib.Dynamics.ScalarFlows.asymptoticallyStable_iff_deriv_neg
  - ChemPaperLib.Dynamics.ScalarFlows.modelAssumptions_nonempty
```

- **`checks.symbol`**：与经典一维自治常微分方程相线理论及双曲平衡点分类精确一致：`forwardSegment_iff`、`trajectories_eqOn_of_meet`、`trajectories_preserve_order`、`stationary_of_reaches_zero`、`orbit_trichotomy`、`orbit_monotone_or_antitone`、`stationary_of_return`、`periodic_trajectory_constant`、`simple_zero_isolated`、`local_exponential_estimate`（`|x(t) - a| ≤ b exp(dt/2)`）、`lyapunovStable_of_deriv_neg`、`nearby_forward_existence`、`asymptoticallyStable_of_deriv_neg`、`unstable_of_deriv_pos`、`asymptoticallyStable_iff_deriv_neg` 与 `modelAssumptions_nonempty`。
- **`checks.premises`**：相线定理要求凸域 `D, J` 与 `ContDiffOn ℝ 1 f D`；线性化稳定性判据仅需较弱局部正则性（邻域 `D ∈ 𝓝 a` 上连续、平衡点处导数 `d ≠ 0`）。`modelAssumptions_nonempty` 以 `D = ℝ, f = id, a = 0, d = 1` 见证模型非空。反例：去掉 `C¹` 后 `f(x) = 2√|x|` 破坏唯一性；去掉 `d ≠ 0` 后 `f(x) = x² sin(1/x)` 零点不孤立，`f(x) = ±x³` 在 `d = 0` 处呈现相反稳定性；在 `nearby_forward_existence` 中去掉 `d < 0`，`f(x) = x²` 从 `z > 0` 出发在有限时间爆破。
- **`checks.strength`**：证明了单零点内平衡的局部双曲分类（无量纲衰减指数 `dt/2`）及吸引平衡点附近的全局前向解存在性（`nearby_forward_existence`）。在 `C¹` 条件下，保序性与轨线三分法也适用于非单零点。
- **`boundaries`**：为纯数学一维自治系统；不含非双曲平衡点（`d = 0`）、边界平衡点、非自治强迫或高维相空间。`LyapunovStable` 按有限前向时间段 `[0, T]` 量化而非极大解；`local_exponential_estimate` 本身不构造解的存在性；当时间区间 `J` 为单点集时，`orbit_trichotomy` 中的严格单调谓词为空真。
- **`evidence`**：一手文献：Hirsch, Smale & Devaney, 第 3 版 (2013), 第 1 章；Teschl, *Ordinary Differential Equations and Dynamical Systems*, Eq. (1.61)、引理 1.1 与定理 1.3；Lyapunov (1892)。 `standard_only` 公理档位由仓库 CI 在 `audited_commit`（`9708f5725fdf3bb79ce22c5a1eb7e00e973fd4da`）上认证；双盲语义审稿会话本身为严格只读源码审查，未触发项目重构建。可复现公理复查命令：

```bash
scripts/verify_axioms.sh --profile standard_only ChemPaperLib.Dynamics.ScalarFlows \
  ChemPaperLib.Dynamics.ScalarFlows.forwardSegment_iff ChemPaperLib.Dynamics.ScalarFlows.trajectories_eqOn_of_meet ChemPaperLib.Dynamics.ScalarFlows.trajectories_preserve_order \
  ChemPaperLib.Dynamics.ScalarFlows.stationary_of_reaches_zero ChemPaperLib.Dynamics.ScalarFlows.orbit_trichotomy ChemPaperLib.Dynamics.ScalarFlows.orbit_monotone_or_antitone \
  ChemPaperLib.Dynamics.ScalarFlows.stationary_of_return ChemPaperLib.Dynamics.ScalarFlows.periodic_trajectory_constant ChemPaperLib.Dynamics.ScalarFlows.simple_zero_isolated \
  ChemPaperLib.Dynamics.ScalarFlows.local_exponential_estimate ChemPaperLib.Dynamics.ScalarFlows.lyapunovStable_of_deriv_neg ChemPaperLib.Dynamics.ScalarFlows.nearby_forward_existence \
  ChemPaperLib.Dynamics.ScalarFlows.asymptoticallyStable_of_deriv_neg ChemPaperLib.Dynamics.ScalarFlows.unstable_of_deriv_pos ChemPaperLib.Dynamics.ScalarFlows.asymptoticallyStable_iff_deriv_neg \
  ChemPaperLib.Dynamics.ScalarFlows.modelAssumptions_nonempty
```

### SA-M4-W1-SpinHalf-v1

```yaml
record_id: SA-M4-W1-SpinHalf-v1
audit_kind: catalog_entry
entry_id: M4-W1-SpinHalf
module: ChemPaperLib/QuantumChemistry/SpinHalf.lean
watched_files:
  - ChemPaperLib/QuantumChemistry/SpinHalf.lean
audited_commit: 9708f5725fdf3bb79ce22c5a1eb7e00e973fd4da
scope: full_registered_decls
derived_status: current
auditors:
  claude_opus_5_5: verified_with_caveats
  gpt_6_2_astra: needs_revision
verdict: needs_revision
audited_declarations_count: 16
audited_declarations:
  - ChemPaperLib.QuantumChemistry.SpinHalf.pauli_isHermitian
  - ChemPaperLib.QuantumChemistry.SpinHalf.pauli_trace_zero
  - ChemPaperLib.QuantumChemistry.SpinHalf.pauli_sq
  - ChemPaperLib.QuantumChemistry.SpinHalf.pauli_anticommute
  - ChemPaperLib.QuantumChemistry.SpinHalf.pauli_cyclic_commutator
  - ChemPaperLib.QuantumChemistry.SpinHalf.spin_state_dimension
  - ChemPaperLib.QuantumChemistry.SpinHalf.sigma1_eigen_pair
  - ChemPaperLib.QuantumChemistry.SpinHalf.sigma2_eigen_pair
  - ChemPaperLib.QuantumChemistry.SpinHalf.sigma3_eigen_pair
  - ChemPaperLib.QuantumChemistry.SpinHalf.pauli_eigenvalue_sq
  - ChemPaperLib.QuantumChemistry.SpinHalf.spin_half_spectrum
  - ChemPaperLib.QuantumChemistry.SpinHalf.blochVector_dot_self
  - ChemPaperLib.QuantumChemistry.SpinHalf.bloch_sphere_surjective
  - ChemPaperLib.QuantumChemistry.SpinHalf.blochVector_third_eq_population_difference
  - ChemPaperLib.QuantumChemistry.SpinHalf.bloch_orthogonal_iff_antipodal
  - ChemPaperLib.QuantumChemistry.SpinHalf.modelAssumptions_nonempty
```

- **`checks.symbol`**：16 条 Lean 定理忠实证明了 Pauli 代数（`pauli_isHermitian`、`pauli_trace_zero`、`pauli_sq`、`pauli_anticommute`、`pauli_cyclic_commutator`）、二维复状态空间（`spin_state_dimension`）、三坐标轴本征对与 `±1/2` 谱（`sigma1/2/3_eigen_pair`、`pauli_eigenvalue_sq`、`spin_half_spectrum`）、Bloch 向量单位模长（`blochVector_dot_self`）、球面满射（`bloch_sphere_surjective`）、布居差（`blochVector_third_eq_population_difference`）、正交等价于对径（`bloch_orthogonal_iff_antipodal`）及 `modelAssumptions_nonempty`。**目录表述不符（`needs_revision`）**：`formalization.yaml` 将 Bloch 球面映射描述为“双射（bijection）”并提及“方向谱（directional spectra）”，而 Lean 源码实际仅证明未对全局相位作商时的球面满射，且谱定理仅对三个坐标轴 `k : Fin 3` 成立。
- **`checks.premises`**：`IsPureState ψ` 要求原始归一化旋量 `Fin 2 → ℂ` 满足 `∑ |ψ_i|² = 1`，未引入 `U(1)` 全局相位等价关系。`modelAssumptions_nonempty` 以 `ψ = (1, 0)` 见证非空。反例：在 `pauli_anticommute` 中去掉 `k ≠ l` 得 `2σ_k² = 2 ≠ 0`；去掉纯态归一化时 `ψ = (1, 1)` 或 `0` 破坏单位 Bloch 模长，`ψ = (1, 0), φ = (0, 2)` 破坏正交-对径等价；去掉 `u₀² + u₁² + u₂² = 1` 时 `u = 0` 无纯态原像。
- **`checks.strength`**：**因 `needs_revision` 排除在通过分子之外。**两位独立审计方均指出，从归一化旋量到单位球面 `S²` 的映射并非单射——例如 `(1, 0)` 与 `(-1, 0)` 均映射到 `(0, 0, 1)`；真正的 Bloch 球双射须对全局相位 `U(1)` 作商（或采用秩一投影算符表述），而任意方向谱须对一般单位向量 `n̂ ∈ S²` 的 `n̂ · σ` 建立定理。解除 `needs_revision` 需二选一：修订目录与领域文档措辞以如实反映已证内容（坐标轴谱 + Bloch 球满射），或补充相位商空间双射与任意方向谱定理，随后追加 `v2` 复审记录。
- **`boundaries`**：仅限二维归一化纯态旋量（不含混合密度矩阵 `‖b‖ < 1`、退相干或开放系统动力学）；采用 `ℏ = 1` 约定；仅覆盖三个笛卡尔坐标轴算符（不含任意单位方向 `n̂`）；未形式化全局相位商空间。
- **`evidence`**：一手文献：Pauli (1927)；Bloch (1946)；Preskill, *Lecture Notes for Ph219*, 第 2 章 §§2.2–2.3 Eqs. (2.28)–(2.30), (2.70)；Nielsen & Chuang。 `standard_only` 公理档位由仓库 CI 在 `audited_commit`（`9708f5725fdf3bb79ce22c5a1eb7e00e973fd4da`）上认证；双盲语义审稿会话本身为严格只读源码审查，未触发项目重构建。可复现公理复查命令：

```bash
scripts/verify_axioms.sh --profile standard_only ChemPaperLib.QuantumChemistry.SpinHalf \
  ChemPaperLib.QuantumChemistry.SpinHalf.pauli_isHermitian ChemPaperLib.QuantumChemistry.SpinHalf.pauli_trace_zero ChemPaperLib.QuantumChemistry.SpinHalf.pauli_sq \
  ChemPaperLib.QuantumChemistry.SpinHalf.pauli_anticommute ChemPaperLib.QuantumChemistry.SpinHalf.pauli_cyclic_commutator ChemPaperLib.QuantumChemistry.SpinHalf.spin_state_dimension \
  ChemPaperLib.QuantumChemistry.SpinHalf.sigma1_eigen_pair ChemPaperLib.QuantumChemistry.SpinHalf.sigma2_eigen_pair ChemPaperLib.QuantumChemistry.SpinHalf.sigma3_eigen_pair \
  ChemPaperLib.QuantumChemistry.SpinHalf.pauli_eigenvalue_sq ChemPaperLib.QuantumChemistry.SpinHalf.spin_half_spectrum ChemPaperLib.QuantumChemistry.SpinHalf.blochVector_dot_self \
  ChemPaperLib.QuantumChemistry.SpinHalf.bloch_sphere_surjective ChemPaperLib.QuantumChemistry.SpinHalf.blochVector_third_eq_population_difference ChemPaperLib.QuantumChemistry.SpinHalf.bloch_orthogonal_iff_antipodal \
  ChemPaperLib.QuantumChemistry.SpinHalf.modelAssumptions_nonempty
```

### SA-M4-W1-LangmuirIsotherm-v1

```yaml
record_id: SA-M4-W1-LangmuirIsotherm-v1
audit_kind: catalog_entry
entry_id: M4-W1-LangmuirIsotherm
module: ChemPaperLib/SurfaceAndCatalysis/LangmuirIsotherm.lean
watched_files:
  - ChemPaperLib/SurfaceAndCatalysis/LangmuirIsotherm.lean
  - ChemPaperLib/StatisticalMechanics/BoltzmannGibbs.lean
  - ChemPaperLib/Dynamics/ScalarFlows.lean
  - ChemPaperLib/Dynamics/Flow.lean
audited_commit: 9708f5725fdf3bb79ce22c5a1eb7e00e973fd4da
scope: full_registered_decls
derived_status: current
auditors:
  claude_opus_5_5: verified_with_caveats
  gpt_6_2_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 25
audited_declarations:
  - ChemPaperLib.SurfaceAndCatalysis.LangmuirIsotherm.coverage_eq_of_site_balance
  - ChemPaperLib.SurfaceAndCatalysis.LangmuirIsotherm.coverage_pos
  - ChemPaperLib.SurfaceAndCatalysis.LangmuirIsotherm.coverage_lt_one
  - ChemPaperLib.SurfaceAndCatalysis.LangmuirIsotherm.coverage_half_saturation_unique
  - ChemPaperLib.SurfaceAndCatalysis.LangmuirIsotherm.coverage_strictMonoOn
  - ChemPaperLib.SurfaceAndCatalysis.LangmuirIsotherm.coverage_tendsto_zero
  - ChemPaperLib.SurfaceAndCatalysis.LangmuirIsotherm.coverage_tendsto_one
  - ChemPaperLib.SurfaceAndCatalysis.LangmuirIsotherm.coverage_strictConcaveOn
  - ChemPaperLib.SurfaceAndCatalysis.LangmuirIsotherm.inv_coverage_eq
  - ChemPaperLib.SurfaceAndCatalysis.LangmuirIsotherm.coverage_over_vacancy
  - ChemPaperLib.SurfaceAndCatalysis.LangmuirIsotherm.adsorbedAmount_lineweaverBurk
  - ChemPaperLib.SurfaceAndCatalysis.LangmuirIsotherm.lineweaverBurk_identifies_capacity
  - ChemPaperLib.SurfaceAndCatalysis.LangmuirIsotherm.competitive_coverage_eq_of_site_balance
  - ChemPaperLib.SurfaceAndCatalysis.LangmuirIsotherm.competitiveCoverage_sum_lt_one
  - ChemPaperLib.SurfaceAndCatalysis.LangmuirIsotherm.tendsto_inv_adsorbedAmount_eq_intercept
  - ChemPaperLib.SurfaceAndCatalysis.LangmuirIsotherm.adsorptionField_eq_zero_iff
  - ChemPaperLib.SurfaceAndCatalysis.LangmuirIsotherm.adsorptionODE_solution_formula
  - ChemPaperLib.SurfaceAndCatalysis.LangmuirIsotherm.adsorptionODE_existsUnique
  - ChemPaperLib.SurfaceAndCatalysis.LangmuirIsotherm.adsorptionODE_tendsto_coverage
  - ChemPaperLib.SurfaceAndCatalysis.LangmuirIsotherm.adsorptionODE_asymptoticallyStable
  - ChemPaperLib.SurfaceAndCatalysis.LangmuirIsotherm.singleSite_boltzmann_eq_coverage
  - ChemPaperLib.SurfaceAndCatalysis.LangmuirIsotherm.grandPotential_hasDerivAt_coverage
  - ChemPaperLib.SurfaceAndCatalysis.LangmuirIsotherm.competitiveCoverage_eq_boltzmann_site
  - ChemPaperLib.SurfaceAndCatalysis.LangmuirIsotherm.firstPrinciples_langmuir_witness
  - ChemPaperLib.SurfaceAndCatalysis.LangmuirIsotherm.modelAssumptions_nonempty
```

- **`checks.symbol`**：代数等温线、动力学弛豫微分方程与巨正则统计推导三路结果精确一致：单位点与竞争吸附位点平衡（`coverage_eq_of_site_balance`、`competitive_coverage_eq_of_site_balance`、`competitiveCoverage_sum_lt_one`）、界与单调/严格凹性/极限（`coverage_pos`、`coverage_lt_one`、`coverage_half_saturation_unique`、`coverage_strictMonoOn`、`coverage_strictConcaveOn`、`coverage_tendsto_zero/one`）、Lineweaver–Burk 线性化与容量辨识（`inv_coverage_eq`、`coverage_over_vacancy`、`adsorbedAmount_lineweaverBurk`、`lineweaverBurk_identifies_capacity`、`tendsto_inv_adsorbedAmount_eq_intercept`）、弛豫 ODE 解与渐近稳定性（`adsorptionField_eq_zero_iff`、`adsorptionODE_*`）、巨正则单位点与竞争吸附推导（`singleSite_boltzmann_eq_coverage`、`grandPotential_hasDerivAt_coverage`、`competitiveCoverage_eq_boltzmann_site`）及见证。
- **`checks.premises`**：消耗 `0 < k_a, k_d, n_max, p`（或 `0 < K, p`），巨正则推导另需 `β > 0, p₀ > 0` 及理想气体化学势 `μ = μ₀ + (1/β) ln(p/p₀)`。见证：`modelAssumptions_nonempty` 给出 `(1, 1, 1, 1)`，`firstPrinciples_langmuir_witness` 验证动力学、巨正则与闭式三路均给出 `θ = 2/3`。反例：去掉 `k_d ≠ 0` 取 `k_a = p = 1, k_d = 0, θ = 1, θ_V = 0` 满足位点平衡，但全域化 `k_a/k_d = 0` 给出 `θ = 0`；`K = -2, p = 1` 给出 `θ = 2 > 1`；`K = -1, p = 1` 触发全域化 `(-1)/0 = 0`；`K = 0` 或 `p = 0` 破坏严格正性与严格递增。
- **`checks.strength`**：由无量纲载荷 `x = Kp > 0`（`x ≪ 1` 线性 Henry 区、`x = 1` 半饱和点、`x ≫ 1` 饱和极限）及无量纲弛豫指数 `(k_a p + k_d) t` 控制。倒数代数恒等式对所有 `K, p > 0` 成立；带符号位点平衡在 `k_d ≠ 0` 时即成立。
- **`boundaries`**：限于理想均匀独立单分子层位点（不含 BET 多层吸附、解离吸附、表面非均匀性或侧向相互作用）；恒压等温 ODE 允许任意实初值，渐近稳定性在全实轴 `Set.univ` 内证明；`grandPotential_hasDerivAt_coverage` 对 `+(ln Z)/β = -Ω` 求导（与常规巨势 `Ω` 符号相反）；`lineweaverBurk_identifies_capacity` 仅辨识容量 `n_max` 而不辨识 `K`；模块文档对非正 `n_max` 的失效描述略偏强（倒数等式在代数/全域化下仍成立但丧失物理意义）；源码中另有公开定理 `modelAssumptions_bridge`，未列入 25 条已登记声明。
- **`evidence`**：一手文献：Langmuir, *J. Am. Chem. Soc.* 40 (1918) 1361–1403；Lineweaver & Burk, *J. Am. Chem. Soc.* 56 (1934) 658–666；Fowler & Guggenheim (1939)；Pathria & Beale, 第 3 版, §3.4 与 §4.4；Atkins & de Paula, 第 11 版, 第 25 章。 `standard_only` 公理档位由仓库 CI 在 `audited_commit`（`9708f5725fdf3bb79ce22c5a1eb7e00e973fd4da`）上认证；双盲语义审稿会话本身为严格只读源码审查，未触发项目重构建。可复现公理复查命令：

```bash
scripts/verify_axioms.sh --profile standard_only ChemPaperLib.SurfaceAndCatalysis.LangmuirIsotherm \
  ChemPaperLib.SurfaceAndCatalysis.LangmuirIsotherm.coverage_eq_of_site_balance ChemPaperLib.SurfaceAndCatalysis.LangmuirIsotherm.coverage_pos ChemPaperLib.SurfaceAndCatalysis.LangmuirIsotherm.coverage_lt_one \
  ChemPaperLib.SurfaceAndCatalysis.LangmuirIsotherm.coverage_half_saturation_unique ChemPaperLib.SurfaceAndCatalysis.LangmuirIsotherm.coverage_strictMonoOn ChemPaperLib.SurfaceAndCatalysis.LangmuirIsotherm.coverage_tendsto_zero \
  ChemPaperLib.SurfaceAndCatalysis.LangmuirIsotherm.coverage_tendsto_one ChemPaperLib.SurfaceAndCatalysis.LangmuirIsotherm.coverage_strictConcaveOn ChemPaperLib.SurfaceAndCatalysis.LangmuirIsotherm.inv_coverage_eq \
  ChemPaperLib.SurfaceAndCatalysis.LangmuirIsotherm.coverage_over_vacancy ChemPaperLib.SurfaceAndCatalysis.LangmuirIsotherm.adsorbedAmount_lineweaverBurk ChemPaperLib.SurfaceAndCatalysis.LangmuirIsotherm.lineweaverBurk_identifies_capacity \
  ChemPaperLib.SurfaceAndCatalysis.LangmuirIsotherm.competitive_coverage_eq_of_site_balance ChemPaperLib.SurfaceAndCatalysis.LangmuirIsotherm.competitiveCoverage_sum_lt_one ChemPaperLib.SurfaceAndCatalysis.LangmuirIsotherm.tendsto_inv_adsorbedAmount_eq_intercept \
  ChemPaperLib.SurfaceAndCatalysis.LangmuirIsotherm.adsorptionField_eq_zero_iff ChemPaperLib.SurfaceAndCatalysis.LangmuirIsotherm.adsorptionODE_solution_formula ChemPaperLib.SurfaceAndCatalysis.LangmuirIsotherm.adsorptionODE_existsUnique \
  ChemPaperLib.SurfaceAndCatalysis.LangmuirIsotherm.adsorptionODE_tendsto_coverage ChemPaperLib.SurfaceAndCatalysis.LangmuirIsotherm.adsorptionODE_asymptoticallyStable ChemPaperLib.SurfaceAndCatalysis.LangmuirIsotherm.singleSite_boltzmann_eq_coverage \
  ChemPaperLib.SurfaceAndCatalysis.LangmuirIsotherm.grandPotential_hasDerivAt_coverage ChemPaperLib.SurfaceAndCatalysis.LangmuirIsotherm.competitiveCoverage_eq_boltzmann_site ChemPaperLib.SurfaceAndCatalysis.LangmuirIsotherm.firstPrinciples_langmuir_witness \
  ChemPaperLib.SurfaceAndCatalysis.LangmuirIsotherm.modelAssumptions_nonempty
```

### SA-M3-MolecularGraph-v1

```yaml
record_id: SA-M3-MolecularGraph-v1
audit_kind: catalog_entry
entry_id: M3-MolecularGraph
module: ChemPaperLib/Structure/MolecularGraph.lean
watched_files:
  - ChemPaperLib/Structure/MolecularGraph.lean
audited_commit: 9708f5725fdf3bb79ce22c5a1eb7e00e973fd4da
scope: full_registered_decls
derived_status: current
auditors:
  claude_opus_5_5: verified_with_caveats
  gpt_6_2_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 11
audited_declarations:
  - ChemPaperLib.Structure.MolecularGraph.cycleRank_nonneg
  - ChemPaperLib.Structure.MolecularGraph.cycleRank_eq_zero_of_isAcyclic
  - ChemPaperLib.Structure.MolecularGraph.alkane_hydrogenCount
  - ChemPaperLib.Structure.MolecularGraph.tree_leaves_bound
  - ChemPaperLib.Structure.MolecularGraph.nat_truncation_single_vertex
  - ChemPaperLib.Structure.MolecularGraph.isTree_of_connected_and_card
  - ChemPaperLib.Structure.MolecularGraph.isTree_of_connected_and_hydrogenCount
  - ChemPaperLib.Structure.MolecularGraph.walk_parity
  - ChemPaperLib.Structure.MolecularGraph.even_closed_walk
  - ChemPaperLib.Structure.MolecularGraph.C5_not_twoColorable
  - ChemPaperLib.Structure.MolecularGraph.C6_twoColorable
```

- **`checks.symbol`**：与分子 σ-骨架的基础图论性质一致：`cycleRank_nonneg`（`ℤ` 上 `|E| - |V| + c ≥ 0`）、`cycleRank_eq_zero_of_isAcyclic`、`alkane_hydrogenCount`（树的 `∑_v (4 - deg v) = 2|V| + 2`）、`tree_leaves_bound`、`nat_truncation_single_vertex`（`(0:ℕ)-1+1 = 1` 与 `(0:ℤ)-1+1 = 0` 对照）、`isTree_of_connected_and_card`、`isTree_of_connected_and_hydrogenCount`、`walk_parity`、`even_closed_walk`、`C5_not_twoColorable` 与 `C6_twoColorable`。
- **`checks.premises`**：依赖有限简单图实例及相应无圈、树、`2 ≤ |V|`、连通性或合法二染色前提（无 `ModelAssumptions` 结构体）。反例：`C₃` 圈秩为 `1 ≠ 0`；`C₆` 形式氢数为 `12 ≠ 14`；单点树叶数为 `0`；`C₃` 加一孤立点满足 `|E| + 1 = |V|` 与 `H = 2|V| + 2` 却非树（连通性不可或缺）；星图 `K_{1,5}` 是合法的树但中心顶点贡献 `4 - 5 = -1`，说明碳四价约束（`deg v ≤ 4`）并非定理形式化前提。
- **`checks.strength`**：图论计数与游走奇偶性结论精确成立。由于 `deg v ≤ 4` 仅写在文档注释而非定理假设中，形式烷烃公式的代数范围宽于可实现饱和烃。`cycleRank` 按整数 `|E| - |V| + c` 定义（未登记与圈空间维数的等价性）；`nat_truncation_single_vertex` 为不含图参数的算术注记。
- **`boundaries`**：仅涵盖无标号简单图（不含原子种类、键级分配、电子能谱或芳香性判据）；多重键超额仅见于未登记定义 `totalIHD`；`C₅` 与 `C₆` 为具体环例，不构成一般奇圈二分图判据。
- **`evidence`**：一手文献：Diestel, *Graph Theory*, §§1.5–1.6；IUPAC Gold Book A00222（烷烃 `C_n H_{2n+2}`）；Trinajstić, *Chemical Graph Theory*。 `standard_only` 公理档位由仓库 CI 在 `audited_commit`（`9708f5725fdf3bb79ce22c5a1eb7e00e973fd4da`）上认证；双盲语义审稿会话本身为严格只读源码审查，未触发项目重构建。可复现公理复查命令：

```bash
scripts/verify_axioms.sh --profile standard_only ChemPaperLib.Structure.MolecularGraph \
  ChemPaperLib.Structure.MolecularGraph.cycleRank_nonneg ChemPaperLib.Structure.MolecularGraph.cycleRank_eq_zero_of_isAcyclic ChemPaperLib.Structure.MolecularGraph.alkane_hydrogenCount \
  ChemPaperLib.Structure.MolecularGraph.tree_leaves_bound ChemPaperLib.Structure.MolecularGraph.nat_truncation_single_vertex ChemPaperLib.Structure.MolecularGraph.isTree_of_connected_and_card \
  ChemPaperLib.Structure.MolecularGraph.isTree_of_connected_and_hydrogenCount ChemPaperLib.Structure.MolecularGraph.walk_parity ChemPaperLib.Structure.MolecularGraph.even_closed_walk \
  ChemPaperLib.Structure.MolecularGraph.C5_not_twoColorable ChemPaperLib.Structure.MolecularGraph.C6_twoColorable
```

### SA-Conjecture-UniversalIonization-v1

```yaml
record_id: SA-Conjecture-UniversalIonization-v1
audit_kind: catalog_entry
entry_id: Conjecture-UniversalIonization
module: Conjectures/UniversalIonization
watched_files:
  - Conjectures/UniversalIonization/IntervalArith.lean
  - Conjectures/UniversalIonization/SecantConcavity.lean
  - Conjectures/UniversalIonization/CosineSOSCore.lean
  - Conjectures/UniversalIonization/CertC1.lean
  - Conjectures/UniversalIonization/CertC2.lean
  - Conjectures/UniversalIonization/CertC3.lean
  - Conjectures/UniversalIonization/HPSAlgebraS3.lean
  - Conjectures/UniversalIonization/HPSAlgebraOther.lean
  - Conjectures/UniversalIonization/MainTheorems.lean
  - PAPERS.md
  - Conjectures/UniversalIonization/paper/main.tex
  - lake-manifest.json
  - lean-toolchain
audited_commit: 9708f5725fdf3bb79ce22c5a1eb7e00e973fd4da
scope: full_registered_decls
derived_status: current
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_2_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 62
audited_declarations:
  - Conjectures.UniversalIonization.IntervalArith.fdiv_sound
  - Conjectures.UniversalIonization.IntervalArith.cdiv_sound
  - Conjectures.UniversalIonization.IntervalArith.expFixed_sound
  - Conjectures.UniversalIonization.IntervalArith.cosFixed_sound
  - Conjectures.UniversalIonization.IntervalArith.exp_three_gt_twenty
  - Conjectures.UniversalIonization.IntervalArith.exp_three_lt_twentyone
  - Conjectures.UniversalIonization.SecantConcavity.secant_concavity_lower_bound
  - Conjectures.UniversalIonization.SecantConcavity.checkLeaves_sound
  - Conjectures.UniversalIonization.SecantConcavity.certH_nonneg_of_checkLeaves
  - Conjectures.UniversalIonization.CosineSOSCore.pointwise_cosine_sos_s3
  - Conjectures.UniversalIonization.CosineSOSCore.pointwise_cosine_sos_s2
  - Conjectures.UniversalIonization.CosineSOSCore.discrete_sum_full_s3
  - Conjectures.UniversalIonization.CosineSOSCore.discrete_sum_offdiag_s3
  - Conjectures.UniversalIonization.CosineSOSCore.discrete_sum_full_s2
  - Conjectures.UniversalIonization.CosineSOSCore.discrete_sum_offdiag_s2
  - Conjectures.UniversalIonization.CosineSOSCore.betaRad_le_one
  - Conjectures.UniversalIonization.CosineSOSCore.betaRad_ge_of_cert_s3
  - Conjectures.UniversalIonization.CosineSOSCore.betaRad_ge_of_cert_s2
  - Conjectures.UniversalIonization.CertC1.check_C1_s3_m1
  - Conjectures.UniversalIonization.CertC1.cert_c1_nonneg
  - Conjectures.UniversalIonization.CertC1.betaRad_s3_ge_c1
  - Conjectures.UniversalIonization.CertC2.check_C2_s3_m6
  - Conjectures.UniversalIonization.CertC2.cert_c2_nonneg
  - Conjectures.UniversalIonization.CertC2.betaRad_s3_ge_c2
  - Conjectures.UniversalIonization.CertC3.check_C3_s2_m4
  - Conjectures.UniversalIonization.CertC3.cert_c3_nonneg
  - Conjectures.UniversalIonization.CertC3.betaRad_s2_ge_c3
  - Conjectures.UniversalIonization.HPSAlgebraS3.c_kin_s3_lt
  - Conjectures.UniversalIonization.HPSAlgebraS3.HPSAtomInputS3.nonempty_witness
  - Conjectures.UniversalIonization.HPSAlgebraS3.hps_s3_bound_of_beta_ge
  - Conjectures.UniversalIonization.HPSAlgebraS3.hps_s3_endpoint_bound
  - Conjectures.UniversalIonization.HPSAlgebraS3.hps_s3_compact_Z4
  - Conjectures.UniversalIonization.HPSAlgebraS3.hps_s3_compact_Z2
  - Conjectures.UniversalIonization.HPSAlgebraS3.hps_s3_compact_Z1
  - Conjectures.UniversalIonization.HPSAlgebraS3.hps_s3_compact_m1_Z4
  - Conjectures.UniversalIonization.HPSAlgebraOther.c_kin_s2_lt
  - Conjectures.UniversalIonization.HPSAlgebraOther.s2_discrete_lower_bound
  - Conjectures.UniversalIonization.HPSAlgebraOther.hartree_s2_bound_of_beta_ge
  - Conjectures.UniversalIonization.HPSAlgebraOther.hps_s2_fermion_bound_of_beta_ge
  - Conjectures.UniversalIonization.HPSAlgebraOther.HPSAtomInputS2.nonempty_witness
  - Conjectures.UniversalIonization.HPSAlgebraOther.BGBBosonInputS2.nonempty_witness
  - Conjectures.UniversalIonization.HPSAlgebraOther.bgb_s2_boson_general_bound
  - Conjectures.UniversalIonization.HPSAlgebraOther.bgb_s2_boson_conditional_Z10
  - Conjectures.UniversalIonization.HPSAlgebraOther.bgb_s2_boson_conditional_Z12
  - Conjectures.UniversalIonization.MainTheorems.fermion_ionization_s3_m1_Z4
  - Conjectures.UniversalIonization.MainTheorems.fermion_ionization_s3_m6_Z4
  - Conjectures.UniversalIonization.MainTheorems.fermion_ionization_s3_m6_Z2
  - Conjectures.UniversalIonization.MainTheorems.fermion_ionization_s3_m6_Z1
  - Conjectures.UniversalIonization.MainTheorems.fermion_ionization_s2_m4_Z2
  - Conjectures.UniversalIonization.MainTheorems.boson_ionization_s2_m4_conditional_Z10
  - Conjectures.UniversalIonization.MainTheorems.boson_ionization_s2_m4_conditional_Z12
  - Conjectures.UniversalIonization.MainTheorems.hartree_ionization_s2_m4
  - Conjectures.UniversalIonization.MainTheorems.fermion_s3_interface_nonempty
  - Conjectures.UniversalIonization.MainTheorems.fermion_s2_interface_nonempty
  - Conjectures.UniversalIonization.MainTheorems.boson_s2_interface_nonempty
  - Conjectures.UniversalIonization.MainTheorems.fermion_ionization_s3_m1_Z4_allN
  - Conjectures.UniversalIonization.MainTheorems.fermion_ionization_s3_m6_Z4_allN
  - Conjectures.UniversalIonization.MainTheorems.fermion_ionization_s3_m6_Z2_allN
  - Conjectures.UniversalIonization.MainTheorems.fermion_ionization_s3_m6_Z1_allN
  - Conjectures.UniversalIonization.MainTheorems.fermion_ionization_s2_m4_Z2_allN
  - Conjectures.UniversalIonization.MainTheorems.boson_ionization_s2_m4_conditional_Z10_allN
  - Conjectures.UniversalIonization.MainTheorems.boson_ionization_s2_m4_conditional_Z12_allN
```

- **`checks.symbol`**：跨 9 个模块的 62 条已登记声明与伴随论文逐层对应：定点区间算术（`fdiv_sound`、`cdiv_sound`、`expFixed_sound`、`cosFixed_sound`、`20 < e³ < 21`）、弦凹叶节点检验器（`secant_concavity_lower_bound`、`checkLeaves_sound`、`certH_nonneg_of_checkLeaves`）、余弦平方和核心与径向核商下确界 `β_s^rad`（`pointwise_cosine_sos_s3/s2`、离散全和与去对角和、`betaRad_le_one`、`betaRad_ge_of_cert_s3/s2`）、三组内核检验有理证书 `C1`（`β_3^rad ≥ 91/100`）、`C2`（`β_3^rad ≥ 2297/2500`）、`C3`（`β_2^rad ≥ 4327/5000`），以及全部 HPS/BGB/Hartree 电离界（费米子 `s = 3` 在 `Z ≥ 4, 2, 1` 下 `c = 3.91, 3.96, 4.11`；`s = 2` 在 `Z ≥ 2` 下 `c = 2.87`；Hartree `N_h ≤ (6250/4327) Z`；玻色子 `Z ≥ 10, 12` 及 7 条 `*_allN` 全 `N` 形式）。
- **`checks.premises`**：`checkLeaves_sound` 仅覆盖 `[0, 3]`，延拓至全部 `u ≥ 0` 须满足尾部预算条件。原子电离界消耗具名输入结构体（`HPSAtomInputS3`、`HPSAtomInputS2`、`BGBBosonInputS2`、`HartreeInputS2`）：其中 HPS 与 BGB 接口包含 `2 ≤ N`、`0 ≤ α`、`β_rad ≤ β`、平均场与动能/BGB 能量不等式、Lieb 界 `N < 2Z + 1`，以及 `BGBBosonInputS2` 中的符号条件 `0 < C_IE`、`0 ≤ D`（数值上界 `C_IE ≤ 1242/10000` 与 `D ≤ 4433118/10000000` 则以 `hCIE`、`hD` 单独传入具体玻色子电离定理）；`HartreeInputS2` 包含 `0 < Z`、`β_rad ≤ β` 与 Benguria–Tubino（2022, Theorem 3.1）不等式 `hbt : N_h ≤ (5 / (4 * β)) * Z`（`β > 0` 由 `C3` 证书 `4327/5000 ≤ β_rad` 与 `β_rad ≤ β` 推出），从而推得 `N_h ≤ (6250/4327) Z`。两个 HPS 接口与一个 BGB 接口（`HPSAtomInputS3`、`HPSAtomInputS2`、`BGBBosonInputS2`）附有内核验证的非空见证（`nonempty_witness`、`fermion_s3_interface_nonempty`、`fermion_s2_interface_nonempty`、`boson_s2_interface_nonempty`，如 `s = 3` 取 `(Z, N) = (10, 10)`，`s = 2` 取 `(12, 2)`）；`HartreeInputS2` 无单独登记的非空见证。去掉 `β_rad ≤ β` 将切断径向证书向平均场或 Hartree 不等式的传递；去掉 `hlieb`、`hkinetic` 或 `hbt` 会失去 `Z` 阈值与 `N`–`Z` 约束；固定 `Z` 而取任意大 `N` 表明无输入接口时不存在一般上界。
- **`checks.strength`**：径向常数下界为无条件内核验证证书（`decide +kernel`），配以与伴随论文有理常数和 `Z` 阈值完全一致的条件非渐近电离上界。`*_allN` 自动处理 `N ≤ 1` 分支，而 `N ≥ 2` 仍需输入前提。
- **`boundaries`**：**已明示的条件归约**：电离定理量化满足 HPS/BGB/Hartree 输入不等式的抽象实数组，未在 Lean 中直接形式化 `N` 电子 Schrödinger 算符或 `N_c(Z)`（非空见证仅证明接口代数可满足）。已登记声明不包含 `β_rad` 无理性证明（伴随文稿相关评述超出 Lean 登记范围），亦未单独登记对文献 `m_3 = 0.8941` / `m_2 = 0.8284` 的严格改进不等式。
- **`evidence`**：一手文献：伴随论文 `Conjectures/UniversalIonization/paper/main.tex`（Zenodo DOI `10.5281/zenodo.25106392`，`tab:modules`、`def:radialdomain`、`rem:assumptions`）。 `standard_only` 公理档位由仓库 CI 在 `audited_commit`（`9708f5725fdf3bb79ce22c5a1eb7e00e973fd4da`）上认证；双盲语义审稿会话本身为严格只读源码审查，未触发项目重构建。可复现公理复查命令：

```bash
scripts/verify_axioms.sh --profile standard_only Conjectures.UniversalIonization.IntervalArith \
  Conjectures.UniversalIonization.IntervalArith.fdiv_sound Conjectures.UniversalIonization.IntervalArith.cdiv_sound Conjectures.UniversalIonization.IntervalArith.expFixed_sound \
  Conjectures.UniversalIonization.IntervalArith.cosFixed_sound Conjectures.UniversalIonization.IntervalArith.exp_three_gt_twenty Conjectures.UniversalIonization.IntervalArith.exp_three_lt_twentyone
scripts/verify_axioms.sh --profile standard_only Conjectures.UniversalIonization.SecantConcavity Conjectures.UniversalIonization.SecantConcavity.secant_concavity_lower_bound Conjectures.UniversalIonization.SecantConcavity.checkLeaves_sound Conjectures.UniversalIonization.SecantConcavity.certH_nonneg_of_checkLeaves
scripts/verify_axioms.sh --profile standard_only Conjectures.UniversalIonization.CosineSOSCore \
  Conjectures.UniversalIonization.CosineSOSCore.pointwise_cosine_sos_s3 Conjectures.UniversalIonization.CosineSOSCore.pointwise_cosine_sos_s2 Conjectures.UniversalIonization.CosineSOSCore.discrete_sum_full_s3 \
  Conjectures.UniversalIonization.CosineSOSCore.discrete_sum_offdiag_s3 Conjectures.UniversalIonization.CosineSOSCore.discrete_sum_full_s2 Conjectures.UniversalIonization.CosineSOSCore.discrete_sum_offdiag_s2 \
  Conjectures.UniversalIonization.CosineSOSCore.betaRad_le_one Conjectures.UniversalIonization.CosineSOSCore.betaRad_ge_of_cert_s3 Conjectures.UniversalIonization.CosineSOSCore.betaRad_ge_of_cert_s2
scripts/verify_axioms.sh --profile standard_only Conjectures.UniversalIonization.CertC1 Conjectures.UniversalIonization.CertC1.check_C1_s3_m1 Conjectures.UniversalIonization.CertC1.cert_c1_nonneg Conjectures.UniversalIonization.CertC1.betaRad_s3_ge_c1
scripts/verify_axioms.sh --profile standard_only Conjectures.UniversalIonization.CertC2 Conjectures.UniversalIonization.CertC2.check_C2_s3_m6 Conjectures.UniversalIonization.CertC2.cert_c2_nonneg Conjectures.UniversalIonization.CertC2.betaRad_s3_ge_c2
scripts/verify_axioms.sh --profile standard_only Conjectures.UniversalIonization.CertC3 Conjectures.UniversalIonization.CertC3.check_C3_s2_m4 Conjectures.UniversalIonization.CertC3.cert_c3_nonneg Conjectures.UniversalIonization.CertC3.betaRad_s2_ge_c3
scripts/verify_axioms.sh --profile standard_only Conjectures.UniversalIonization.HPSAlgebraS3 \
  Conjectures.UniversalIonization.HPSAlgebraS3.c_kin_s3_lt Conjectures.UniversalIonization.HPSAlgebraS3.HPSAtomInputS3.nonempty_witness Conjectures.UniversalIonization.HPSAlgebraS3.hps_s3_bound_of_beta_ge \
  Conjectures.UniversalIonization.HPSAlgebraS3.hps_s3_endpoint_bound Conjectures.UniversalIonization.HPSAlgebraS3.hps_s3_compact_Z4 Conjectures.UniversalIonization.HPSAlgebraS3.hps_s3_compact_Z2 \
  Conjectures.UniversalIonization.HPSAlgebraS3.hps_s3_compact_Z1 Conjectures.UniversalIonization.HPSAlgebraS3.hps_s3_compact_m1_Z4
scripts/verify_axioms.sh --profile standard_only Conjectures.UniversalIonization.HPSAlgebraOther \
  Conjectures.UniversalIonization.HPSAlgebraOther.c_kin_s2_lt Conjectures.UniversalIonization.HPSAlgebraOther.s2_discrete_lower_bound Conjectures.UniversalIonization.HPSAlgebraOther.hartree_s2_bound_of_beta_ge \
  Conjectures.UniversalIonization.HPSAlgebraOther.hps_s2_fermion_bound_of_beta_ge Conjectures.UniversalIonization.HPSAlgebraOther.HPSAtomInputS2.nonempty_witness Conjectures.UniversalIonization.HPSAlgebraOther.BGBBosonInputS2.nonempty_witness \
  Conjectures.UniversalIonization.HPSAlgebraOther.bgb_s2_boson_general_bound Conjectures.UniversalIonization.HPSAlgebraOther.bgb_s2_boson_conditional_Z10 Conjectures.UniversalIonization.HPSAlgebraOther.bgb_s2_boson_conditional_Z12
scripts/verify_axioms.sh --profile standard_only Conjectures.UniversalIonization.MainTheorems \
  Conjectures.UniversalIonization.MainTheorems.fermion_ionization_s3_m1_Z4 Conjectures.UniversalIonization.MainTheorems.fermion_ionization_s3_m6_Z4 Conjectures.UniversalIonization.MainTheorems.fermion_ionization_s3_m6_Z2 \
  Conjectures.UniversalIonization.MainTheorems.fermion_ionization_s3_m6_Z1 Conjectures.UniversalIonization.MainTheorems.fermion_ionization_s2_m4_Z2 Conjectures.UniversalIonization.MainTheorems.boson_ionization_s2_m4_conditional_Z10 \
  Conjectures.UniversalIonization.MainTheorems.boson_ionization_s2_m4_conditional_Z12 Conjectures.UniversalIonization.MainTheorems.hartree_ionization_s2_m4 Conjectures.UniversalIonization.MainTheorems.fermion_s3_interface_nonempty \
  Conjectures.UniversalIonization.MainTheorems.fermion_s2_interface_nonempty Conjectures.UniversalIonization.MainTheorems.boson_s2_interface_nonempty Conjectures.UniversalIonization.MainTheorems.fermion_ionization_s3_m1_Z4_allN \
  Conjectures.UniversalIonization.MainTheorems.fermion_ionization_s3_m6_Z4_allN Conjectures.UniversalIonization.MainTheorems.fermion_ionization_s3_m6_Z2_allN Conjectures.UniversalIonization.MainTheorems.fermion_ionization_s3_m6_Z1_allN \
  Conjectures.UniversalIonization.MainTheorems.fermion_ionization_s2_m4_Z2_allN Conjectures.UniversalIonization.MainTheorems.boson_ionization_s2_m4_conditional_Z10_allN Conjectures.UniversalIonization.MainTheorems.boson_ionization_s2_m4_conditional_Z12_allN
```

### SA-Conjecture-ElectrocatalysisGlobalLimits-v1

```yaml
record_id: SA-Conjecture-ElectrocatalysisGlobalLimits-v1
audit_kind: catalog_entry
entry_id: Conjecture-ElectrocatalysisGlobalLimits
module: Conjectures/ElectrocatalysisGlobalLimits
watched_files:
  - Conjectures/ElectrocatalysisGlobalLimits/Statement.lean
  - Conjectures/ElectrocatalysisGlobalLimits/Core.lean
  - Conjectures/ElectrocatalysisGlobalLimits/CompatOER.lean
  - Conjectures/ElectrocatalysisGlobalLimits/SabatierLSR.lean
  - Conjectures/ElectrocatalysisGlobalLimits/TafelNoGo.lean
  - Conjectures/ElectrocatalysisGlobalLimits/NonlinearCO2RR.lean
  - Papers/ElectrocatalysisHER_OER/Defs.lean
  - ChemPaperLib/Electrochemistry/ButlerVolmer.lean
  - PAPERS.md
  - Conjectures/ElectrocatalysisGlobalLimits/paper/main.tex
  - Conjectures/ElectrocatalysisGlobalLimits/paper/appendix.tex
  - Conjectures/ElectrocatalysisGlobalLimits/paper/sec_framework.tex
  - Conjectures/ElectrocatalysisGlobalLimits/paper/sec_suite1.tex
  - Conjectures/ElectrocatalysisGlobalLimits/paper/sec_suite2.tex
  - Conjectures/ElectrocatalysisGlobalLimits/paper/sec_suite3.tex
  - lake-manifest.json
  - lean-toolchain
audited_commit: 9708f5725fdf3bb79ce22c5a1eb7e00e973fd4da
scope: full_registered_decls
derived_status: current
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_2_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 51
audited_declarations:
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.c0_exp_weighted_jensen
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.c0_exp_weighted_jensen_eq_iff
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.c1_unicyclic_steady_exists_unique
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.c2_christiansenTerm_eq_exp
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.c2_flux_eq_exp_ratio
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.c3_compat_oer_denom
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.c3_compat_oer_netFlux
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.c3_compat_oer_flux
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1a_sabatier_global_ceiling
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1a_sabatier_ceiling_eq_m1
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1a_sabatier_ceiling_eq_iff
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1a_sabatier_single_term_ratio
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1a_sabatier_single_term_ratio_bounds
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1a_het_denom_lower
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1a_het_global_ceiling
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1a_het_fwd_ceiling_strict
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1b_oer_lsr_high_ceiling
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1b_oer_lsr_low_ceiling
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1b_oer_lsr_crossover_iff
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1b_oer_lsr_crossover_half_iff
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1b_oer_lsr_half_ceiling
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1b_oer_lsr_half_ceiling_ratio
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1b_oer_lsr_half_ceiling_ratio_tendsto
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1b_oer_lsr_three_term_doubling
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1b_oer_lsr_single_term_gt_two_iff
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1b_oer_lsr_centered_single_term_gt_two
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2a_hasDerivAt_neg_log_denom
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2a_hasDerivAt_log_flux
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2a_alphaTilde_mem_Icc_of_bounds
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2a_alphaTilde_envelope_unit_n
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2a_log_flux_deriv_pos_of_nonneg
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2b_hasDerivAt_alphaTilde
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2b_slopeVar_eq_zero_iff
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2b_slopeVar_pos_iff
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2b_log_flux_second_deriv_eq
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2b_log_flux_second_deriv_neg
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2b_tafelSlope_lt_of_alphaApp_pos
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2b_tafelSlope_strictMonoOn
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2b_alphaTilde_deriv_popoviciu_bounds
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2b_alphaTilde_deriv_popoviciu_unit_n
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2c_parallel_log_sum_second_deriv_identity
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2c_parallel_two_cycle_positive_curvature_witness
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm3a_co2rrVF_sum_eq_zero
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm3a_co2rr_unique_positive_steady_state
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm3b_co2rr_selectivity_upper_bound
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm3b_co2rr_carbon_selectivity_bound
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm3b_co2rr_selectivity_eps_tight
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm3c_co2rr_gammaNL_mem
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm3c_co2rr_her_log_deriv_bounds
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm3c_co2rr_elasticity_identity
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm3c_co2rr_selectivity_sensitivity_envelope
```

- **`checks.symbol`**：`Statement.lean` 中的 51 条包装声明与 `appendix.tex` #1–#51 及 `Core`、`CompatOER`、`SabatierLSR`、`TafelNoGo`、`NonlinearCO2RR` 源码证明一一对应：`C0`–`C3`（加权指数 Jensen 及取等充要条件、单环正归一化稳态存在唯一性、Christiansen 指数通量比、四步 OER 兼容性）；`1A`–`1B`（`m` 步 Sabatier 全局上界、`m = 1` 恒等、`m ≥ 2` 取等充要条件、`(m, m²)` 单项比界、异质调和界、四步 OER 线性标度关系高低过电位上界、交叉点、`α = 1/2` 比值极限 `2 exp(-βδ/4)`、三项倍增）；`2A`–`2C`（`-log Z` 与 `log J` 精确导数、`α̃` 包络、`dα̃/dη = -f Var`、`m ≥ 2` 时 `log J` 严格凹性、单调 Tafel 斜率、Popoviciu `-(b-a)²/4` 界、双并联环正曲率见证 `1/16 - 64/63²`）；`3A`–`3C`（五变量 CO₂RR/HER 单纯形唯一正稳态、二次选择性上界及 `ε`-紧性、弹性恒等式与灵敏度包络）。
- **`checks.premises`**：`UnicyclicECatParams m` 包含 `NeZero m`、正的 `ν_i, β, f, ∑ n_i` 与规范固定 `∑ dG0 = 0`；齐次 `1A` 另需 `n_i = 1`、相同 `α` 与 `η > 0`；异质与 LSR 界需 `m ≥ 2` 与 `0 < α_i < 1`；`CO2RRHERRates` 含 10 个严格正速率常数。`thm2c_parallel_two_cycle_positive_curvature_witness` 与 `thm3b_co2rr_selectivity_eps_tight` 提供显式实例见证。反例：去掉速率正性会使 Christiansen 分母退化；去掉 `n_i = 1` 破坏 Sabatier 因子 `m`；去掉 `0 < α < 1` 破坏 `α^α (1-α)^{1-α}`；去掉二阶支路 `k₂` 则 CO₂RR 二次选择性上界退化为线性。
- **`checks.strength`**：在无量纲过电位 `u = fη > 0` 下精确成立；全部常数（`(m, m²)`、`1/4`、`1/16 - 64/63²` 与二次求根式）与伴随论文逐字吻合。`2B` 证明 `m ≥ 2` 单环在 `η > 0` 处 `log J` 严格凹，`2C` 给出两条各自严格凹的并联通量叠加后产生正曲率的显式见证。
- **`boundaries`**：结论严格限于给定的 Butler–Volmer 质量作用单环与七步 CO₂RR/HER 模型（不含传质或双电层效应）；`thm1b_oer_lsr_half_ceiling_ratio_tendsto` 作用于上界比值表达式，不蕴含实测通量比达到该极限；Tafel 斜率严格单调另需 `n_i, α_i` 非负；`thm3a` 仅证单纯形内正稳态唯一性，不含动力学收敛；`thm3b` 证 `ε`-紧性而非上界可达；`thm2b_log_flux_second_deriv_eq` 在 `η > 0` 处以嵌套 `deriv` 表达二阶导数。
- **`evidence`**：一手文献：伴随论文 `Conjectures/ElectrocatalysisGlobalLimits/paper/`（`main.tex`、`appendix.tex`、`sec_framework.tex`、`sec_suite1–3.tex`；Zenodo DOI `10.5281/zenodo.25106397`）。 `standard_only` 公理档位由仓库 CI 在 `audited_commit`（`9708f5725fdf3bb79ce22c5a1eb7e00e973fd4da`）上认证；双盲语义审稿会话本身为严格只读源码审查，未触发项目重构建。可复现公理复查命令：

```bash
scripts/verify_axioms.sh --profile standard_only Conjectures.ElectrocatalysisGlobalLimits.Statement \
  Conjectures.ElectrocatalysisGlobalLimits.Statement.c0_exp_weighted_jensen Conjectures.ElectrocatalysisGlobalLimits.Statement.c0_exp_weighted_jensen_eq_iff Conjectures.ElectrocatalysisGlobalLimits.Statement.c1_unicyclic_steady_exists_unique \
  Conjectures.ElectrocatalysisGlobalLimits.Statement.c2_christiansenTerm_eq_exp Conjectures.ElectrocatalysisGlobalLimits.Statement.c2_flux_eq_exp_ratio Conjectures.ElectrocatalysisGlobalLimits.Statement.c3_compat_oer_denom \
  Conjectures.ElectrocatalysisGlobalLimits.Statement.c3_compat_oer_netFlux Conjectures.ElectrocatalysisGlobalLimits.Statement.c3_compat_oer_flux Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1a_sabatier_global_ceiling \
  Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1a_sabatier_ceiling_eq_m1 Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1a_sabatier_ceiling_eq_iff Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1a_sabatier_single_term_ratio \
  Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1a_sabatier_single_term_ratio_bounds Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1a_het_denom_lower Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1a_het_global_ceiling \
  Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1a_het_fwd_ceiling_strict Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1b_oer_lsr_high_ceiling Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1b_oer_lsr_low_ceiling \
  Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1b_oer_lsr_crossover_iff Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1b_oer_lsr_crossover_half_iff Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1b_oer_lsr_half_ceiling \
  Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1b_oer_lsr_half_ceiling_ratio Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1b_oer_lsr_half_ceiling_ratio_tendsto Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1b_oer_lsr_three_term_doubling \
  Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1b_oer_lsr_single_term_gt_two_iff Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1b_oer_lsr_centered_single_term_gt_two Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2a_hasDerivAt_neg_log_denom \
  Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2a_hasDerivAt_log_flux Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2a_alphaTilde_mem_Icc_of_bounds Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2a_alphaTilde_envelope_unit_n \
  Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2a_log_flux_deriv_pos_of_nonneg Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2b_hasDerivAt_alphaTilde Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2b_slopeVar_eq_zero_iff \
  Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2b_slopeVar_pos_iff Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2b_log_flux_second_deriv_eq Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2b_log_flux_second_deriv_neg \
  Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2b_tafelSlope_lt_of_alphaApp_pos Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2b_tafelSlope_strictMonoOn Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2b_alphaTilde_deriv_popoviciu_bounds \
  Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2b_alphaTilde_deriv_popoviciu_unit_n Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2c_parallel_log_sum_second_deriv_identity Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2c_parallel_two_cycle_positive_curvature_witness \
  Conjectures.ElectrocatalysisGlobalLimits.Statement.thm3a_co2rrVF_sum_eq_zero Conjectures.ElectrocatalysisGlobalLimits.Statement.thm3a_co2rr_unique_positive_steady_state Conjectures.ElectrocatalysisGlobalLimits.Statement.thm3b_co2rr_selectivity_upper_bound \
  Conjectures.ElectrocatalysisGlobalLimits.Statement.thm3b_co2rr_carbon_selectivity_bound Conjectures.ElectrocatalysisGlobalLimits.Statement.thm3b_co2rr_selectivity_eps_tight Conjectures.ElectrocatalysisGlobalLimits.Statement.thm3c_co2rr_gammaNL_mem \
  Conjectures.ElectrocatalysisGlobalLimits.Statement.thm3c_co2rr_her_log_deriv_bounds Conjectures.ElectrocatalysisGlobalLimits.Statement.thm3c_co2rr_elasticity_identity Conjectures.ElectrocatalysisGlobalLimits.Statement.thm3c_co2rr_selectivity_sensitivity_envelope
```

### SA-Conjecture-LowerEndotacticPersistence-v1

```yaml
record_id: SA-Conjecture-LowerEndotacticPersistence-v1
audit_kind: catalog_entry
entry_id: Conjecture-LowerEndotacticPersistence
module: Conjectures/LowerEndotacticPersistence
watched_files:
  - Conjectures/LowerEndotacticPersistence/Defs.lean
  - Conjectures/LowerEndotacticPersistence/LowerEndotactic.lean
  - Conjectures/LowerEndotacticPersistence/CaratheodoryMono.lean
  - Conjectures/LowerEndotacticPersistence/Main.lean
  - Conjectures/LowerEndotacticPersistence/OneSidedBarrier.lean
  - Conjectures/LowerEndotacticPersistence/GMASRegime2A.lean
  - Conjectures/LowerEndotacticPersistence/Examples/BlowUp3D.lean
  - vendor/openai-math-persistence/lean/GAC/Persistence/Model/Network.lean
  - PAPERS.md
  - Conjectures/LowerEndotacticPersistence/paper/main.tex
  - lake-manifest.json
  - lean-toolchain
audited_commit: 9708f5725fdf3bb79ce22c5a1eb7e00e973fd4da
scope: full_registered_decls
derived_status: current
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_2_astra: verified_faithful
verdict: verified_faithful
audited_declarations_count: 14
audited_declarations:
  - LowerEndotacticPersistence.isLowerEndotactic_iff_witness
  - LowerEndotacticPersistence.exists_single_strict_witness_of_lowerEndotactic
  - LowerEndotacticPersistence.caratheodory_affineMinimum_monotoneOn
  - LowerEndotacticPersistence.uniform_persistence_of_lowerEndotactic_caratheodory
  - LowerEndotacticPersistence.liminf_pos_of_lowerEndotactic_caratheodory
  - LowerEndotacticPersistence.bounded_persistent_of_lowerEndotactic
  - LowerEndotacticPersistence.blowup3D_isLowerEndotactic
  - LowerEndotacticPersistence.blowup3D_not_ordinaryEndotactic
  - LowerEndotacticPersistence.blowup3D_not_weaklyReversible
  - LowerEndotacticPersistence.blowup3D_no_global_positive_solution_from_blowup_seed
  - LowerEndotacticPersistence.blowup3D_has_bounded_solution_and_persistent
  - LowerEndotacticPersistence.gmas_regime2A_linkage_persistence
  - LowerEndotacticPersistence.gmas_regime2A_global_persistence
  - LowerEndotacticPersistence.gmas_regime2A_3D_example
```

- **`checks.symbol`**：全部 14 条已登记声明与伴随论文逐条一致：下端向性见证刻画（`isLowerEndotactic_iff_witness`、`exists_single_strict_witness_of_lowerEndotactic`）、Carathéodory 轨线上的仿射最小值单调性（`caratheodory_affineMinimum_monotoneOn`）、任意正维数一致持久性主定理（`uniform_persistence_of_lowerEndotactic_caratheodory`，`ε` 先于 `κ, x₀, x` 量化）、正下极限与经典整数复合物推论（`liminf_pos_of_lowerEndotactic_caratheodory`、`bounded_persistent_of_lowerEndotactic`）、5 条 `BlowUp3D` 二分性定理（下端向、非通常端向、非弱可逆、从 `(1, 1, 4)` 无全局正解、从 `(1, 1, 1)` 存在有界持久解），以及 3 条 `GMASRegime2A` 定理（按类一致持久性、全局仿射对角推论与三维抑制示例）。
- **`checks.premises`**：依赖 `0 < d`、`IsLowerEndotactic N`（仅量化非负方向 `r ∈ ℝ^d_{≥ 0}`）、`0 < kmin ≤ kmax`、`0 < δ₀ ≤ M`、几乎处处落于 `[kmin, kmax]` 的可测速率历程 `κ`、正 Carathéodory 解，以及先验上界 `x_i(t) ≤ M`（`∀ t ≥ 0`）。`blowup3DNetwork` 与三维抑制 GMAS 网络显式见证了有界性二分两侧均非空。去掉先验上界 `x_i(t) ≤ M` 的反例见伴随论文无界二维网络（`0 → X, 0 → Y, X+Y → Y`，本身未登记），其 `x(t) → 0`；去掉 `0 < d` 则 `Fin d` 为空；去掉正性或 `0 < kmin` 破坏 Carathéodory 积分估计。
- **`checks.strength`**：量词次序与论文逐项吻合（`ε` 仅依赖 `(N, kmin, kmax, M, δ₀)`），通过构造性单侧壁垒而非紧性论证完成；当上界 `M` 随轨线变化时正 `liminf` 推论依然成立。
- **`boundaries`**：正性、全局前向存在性与上界 `M` 均为输入前提而非推导结论；`blowup3D_no_global_positive_solution_from_blowup_seed` 证明全局正解不存在，未在登记定理中给出具体有限爆破时刻；GMAS Regime 2A 覆盖严格子类（具正对角缩放 `D` 与按类仿射动力学阶数的按类下端向网络）；`r = 0` 按预期空真满足；实复合物网络推广整数复合物情形（通过 `ofNatNetwork` 嵌入）。
- **`evidence`**：一手文献：伴随论文 `Conjectures/LowerEndotacticPersistence/paper/main.tex`（`tab:correspondence`、`thm:main`、`rem:quantifiers`、`thm:3dblowup`、`thm:gmas`；Zenodo DOI `10.5281/zenodo.25106402`）。 `standard_only` 公理档位由仓库 CI 在 `audited_commit`（`9708f5725fdf3bb79ce22c5a1eb7e00e973fd4da`）上认证；双盲语义审稿会话本身为严格只读源码审查，未触发项目重构建。可复现公理复查命令：

```bash
scripts/verify_axioms.sh --profile standard_only Conjectures.LowerEndotacticPersistence.LowerEndotactic LowerEndotacticPersistence.isLowerEndotactic_iff_witness LowerEndotacticPersistence.exists_single_strict_witness_of_lowerEndotactic
scripts/verify_axioms.sh --profile standard_only Conjectures.LowerEndotacticPersistence.CaratheodoryMono LowerEndotacticPersistence.caratheodory_affineMinimum_monotoneOn
scripts/verify_axioms.sh --profile standard_only Conjectures.LowerEndotacticPersistence.Main LowerEndotacticPersistence.uniform_persistence_of_lowerEndotactic_caratheodory LowerEndotacticPersistence.liminf_pos_of_lowerEndotactic_caratheodory LowerEndotacticPersistence.bounded_persistent_of_lowerEndotactic
scripts/verify_axioms.sh --profile standard_only Conjectures.LowerEndotacticPersistence.Examples.BlowUp3D \
  LowerEndotacticPersistence.blowup3D_isLowerEndotactic LowerEndotacticPersistence.blowup3D_not_ordinaryEndotactic LowerEndotacticPersistence.blowup3D_not_weaklyReversible \
  LowerEndotacticPersistence.blowup3D_no_global_positive_solution_from_blowup_seed LowerEndotacticPersistence.blowup3D_has_bounded_solution_and_persistent
scripts/verify_axioms.sh --profile standard_only Conjectures.LowerEndotacticPersistence.GMASRegime2A LowerEndotacticPersistence.gmas_regime2A_linkage_persistence LowerEndotacticPersistence.gmas_regime2A_global_persistence LowerEndotacticPersistence.gmas_regime2A_3D_example
```

### SA-Conjecture-PerdewSun-ExactExchangeBound-v1

```yaml
record_id: SA-Conjecture-PerdewSun-ExactExchangeBound-v1
audit_kind: catalog_entry
entry_id: Conjecture-PerdewSun-ExactExchangeBound
module: Conjectures/PerdewSunFx
watched_files:
  - Conjectures/PerdewSunFx/Sub120/Sub120MainBound.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120Envelope.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120Exchange.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120Model.lean
  - Conjectures/PerdewSunFx/Core/SlaterExchange.lean
  - Conjectures/PerdewSunFx/Core/ScaleLocalizedBochner.lean
  - Conjectures/PerdewSunFx/N2/RadialN2Bound.lean
  - Conjectures/PerdewSunFx/N2/MonopoleTransfer.lean
  - Conjectures/PerdewSunFx/N2/Newton.lean
  - Conjectures/PerdewSunFx/N2/AngularConstants.lean
  - Conjectures/PerdewSunFx/N2Bridge/SphereMeasure.lean
  - Conjectures/PerdewSunFx/N2Bridge/PolarTransport.lean
  - Conjectures/PerdewSunFx/N2Bridge/RadialVolume.lean
  - Conjectures/PerdewSunFx/N2Bridge/SphereProjection.lean
  - Conjectures/PerdewSunFx/N2Bridge/DipoleProjection.lean
  - Conjectures/PerdewSunFx/N2Bridge/AngularMoments.lean
  - Conjectures/PerdewSunFx/N2Bridge/PairCoordinates.lean
  - Conjectures/PerdewSunFx/N2Bridge/NewtonShell.lean
  - Conjectures/PerdewSunFx/N2Bridge/RadialCoulomb.lean
  - Conjectures/PerdewSunFx/N2Bridge/ShellForm.lean
  - Conjectures/PerdewSunFx/N2Bridge/ShellL2.lean
  - Conjectures/PerdewSunFx/N2Bridge/DipoleOperator.lean
  - Conjectures/PerdewSunFx/N2Bridge/AffineResidual.lean
  - Conjectures/PerdewSunFx/N2Bridge/VectorShell.lean
  - Conjectures/PerdewSunFx/N2Bridge/LogRadius.lean
  - Conjectures/PerdewSunFx/N2Bridge/SlaterShellData.lean
  - Conjectures/PerdewSunFx/N2Bridge/SlaterShellEnergy.lean
  - Conjectures/PerdewSunFx/N2Bridge/RadialSlaterN2.lean
  - PAPERS.md
  - Conjectures/PerdewSunFx/paper/main.tex
  - lake-manifest.json
  - lean-toolchain
audited_commit: 9708f5725fdf3bb79ce22c5a1eb7e00e973fd4da
scope: full_registered_decls
derived_status: current
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_2_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 61
audited_declarations:
  - PerdewSunFx.Sub120.slater_exchange_bound_polarized_11159
  - PerdewSunFx.Sub120.slater_exchange_bound_unpolarized_08857
  - PerdewSunFx.Sub120.slater_exchange_enhancement_factor_11992
  - PerdewSunFx.Sub120.sub120_enhancement_factor_lt_six_fifths
  - PerdewSunFx.Sub120.slater_exchange_enhancement_factor_lt_120
  - PerdewSunFx.Sub120.sub120_bound_lt_prev_signed_bound
  - PerdewSunFx.Sub120.sub120_bound_lt_classical_neg_corr_barrier
  - PerdewSunFx.N2.sphereArea_real_univ
  - PerdewSunFx.N2.polar_preserves
  - PerdewSunFx.N2.integral_spherical_coordinates
  - PerdewSunFx.N2.integral_ball_hasDerivAt_sphere
  - PerdewSunFx.N2.measurePreserving_sphereRadius
  - PerdewSunFx.N2.measurePreserving_radius
  - PerdewSunFx.N2.radialVolume_ae_pos
  - PerdewSunFx.N2.integral_radialVolume
  - PerdewSunFx.N2.integral_norm_eq_radialVolume
  - PerdewSunFx.N2.integrable_norm_iff_radialVolume
  - PerdewSunFx.N2.integral_sphereProbability
  - PerdewSunFx.N2.integral_radialVolume_sphereProbability
  - PerdewSunFx.N2.sphereArea_integral_inner
  - PerdewSunFx.N2.sphereArea_map_inner
  - PerdewSunFx.N2.sphereProbability_integral_zonal
  - PerdewSunFx.N2.sphereLinear_mean
  - PerdewSunFx.N2.sphereLinear_second_moment
  - PerdewSunFx.N2.shellLinear_memLp_top
  - PerdewSunFx.N2.dipoleProjection_orthogonal
  - PerdewSunFx.N2.sphere_zonal_linear_moment
  - PerdewSunFx.N2.measurePreserving_shellPairPoint
  - PerdewSunFx.N2.integral_shellPairPoint
  - PerdewSunFx.N2.sphere_shell_distance
  - PerdewSunFx.N2.sphereArea_newton_shell
  - PerdewSunFx.N2.sphereArea_dipole_shell
  - PerdewSunFx.N2.sphereProbability_newton_shell
  - PerdewSunFx.N2.lintegral_radial_coulomb
  - PerdewSunFx.N2.coulombSelf_radial_eq_newtonSelf
  - PerdewSunFx.N2.finiteCoulomb_radial_iff
  - PerdewSunFx.N2.shellForm_integrable
  - PerdewSunFx.N2.shellForm_symmetric
  - PerdewSunFx.N2.shellForm_schur_add
  - PerdewSunFx.N2.unitShellKernel_L2_bound
  - PerdewSunFx.N2.sphereArea_coulomb_L2_dipole
  - PerdewSunFx.N2.unitShellKernel_continuous
  - PerdewSunFx.N2.shellForm_mean_zero_dipole_add
  - PerdewSunFx.N2.shellForm_mean_zero_dipole
  - PerdewSunFx.N2.shellForm_covariance_dipole
  - PerdewSunFx.N2.shell_affine_residual_bound
  - PerdewSunFx.N2.shellSpinIntegral_le_monopole_dipole
  - PerdewSunFx.N2.radialDipoleTerm_aestronglyMeasurable
  - PerdewSunFx.N2.radialDipoleTerm_ae_nonneg
  - PerdewSunFx.N2.radial_dipole_mass_two
  - PerdewSunFx.N2.norm_blochPoint_le_one
  - PerdewSunFx.N2.blochPoint_aestronglyMeasurable
  - PerdewSunFx.N2.norm_shellMeanBloch_le_one
  - PerdewSunFx.N2.shellMeanBloch_aestronglyMeasurable
  - PerdewSunFx.N2.radialNonradialDeficit_nonneg
  - PerdewSunFx.N2.radial_spin_balance
  - PerdewSunFx.N2.spin_radial_bound
  - PerdewSunFx.N2.oneElectronRadialCoulombBound_iff_newton
  - PerdewSunFx.N2.n2_radial_exchange_monopole_split
  - PerdewSunFx.N2.radialSlaterN2_deficit
  - PerdewSunFx.N2.radialSlaterN2_bound
```

- **`checks.symbol`**：跨 19 个模块的 61 条已登记声明与伴随论文一致：7 条 `Sub120` 定理确立自旋极化 Slater 交换界 `C_pol ≤ 2789639/2500000 = 1.1158556`、闭壳层非极化界 `1107069/1250000 = 0.8856552`、增强因子 `F_x ≤ 2997917/2500000 = 1.1991668 < 6/5 = 1.20`，以及严格优于前人带符号界（`5698489/5000000`）与经典负相关势垒 `(3/2)(π/6)^{1/3}` 的严格不等式；54 条 `N2Bridge` 定理依次连接球面积（`4π`）、极坐标输运、径向体积、带状/偶极投影、Newton 壳层核（`4π / max r s`）、壳层 `L²`/偶极估计、Bloch 矢量壳层界、精确 `N = 2` 径向单极-自旋分解（`n2_radial_exchange_monopole_split`）、`OneElectronRadialCoulombBound C ↔ OneElectronNewtonBound C` 及带 `1/1000` 非径向亏项的条件径向转移（`radialSlaterN2_deficit`、`radialSlaterN2_bound`）。
- **`checks.premises`**：`SlaterOrbitals N` 为 `ℝ³` 上有限正交归一可测平方可积复轨道族；`Sub120` 包络表通过 `decide +kernel` 核验；`N2` 定理另需总密度径向对称 `density φ x = ρRad ‖x‖`、`FiniteCoulomb (density φ)`、`Integrable (ρ^{4/3})`、`27/25 ≤ C` 与 `OneElectronRadialCoulombBound C`；中间偶极协方差引理要求球面零均值与严格半径比 `t < 1`。对全部 `N` 非空（含 `N = 0, 1` 与均匀球刺猬实例）。去掉 `FiniteCoulomb` 可致交换能发散；去掉径向对称性破坏单极分解；去掉 `C ≥ 27/25` 超出已证壳层偶极估计区。
- **`checks.strength`**：与内核检验的 `1.1158556`、`0.8856552`、`1.1991668 < 1.20` 常数精确一致。能量不等式在 `ℝ≥0∞` 中以 `≤` 表述（严格性落在 `2997917/2500000 < 6/5`，当 `0 < ∫ ρ^{4/3} < ∞` 时给出严格 `F_x < 1.20`；`N = 0` 时两侧为零，密度积分发散时右端为 `⊤`）。`radialSlaterN2_deficit` 仅在非径向亏项 `J > 0` 时对系数 `C` 给出严格改进。
- **`boundaries`**：未证明 Perdew–Sun 最优常数猜想（`C_pol = C_1`），亦未在猜想最优常数处提供 `OneElectronRadialCoulombBound C`；伴随文稿中更紧的非 Lean 数值证书（`1.1094715`）及论文级亏项常数（`0.01260856`，对比 Lean 中的 `1/1000`）不在已登记 Lean 声明范围内；`N = 2` 转移定理仅对 `C ≥ 27/25` 下的径向对称总密度成立。
- **`evidence`**：一手文献：伴随论文 `Conjectures/PerdewSunFx/paper/main.tex`（`eq:exdef`、`eq:fxdef`、`eq:ltonefive`、`eq:n2monopole`、`eq:n2transfer`、`sec:tier3`；Zenodo DOI `10.5281/zenodo.25106406`）。 `standard_only` 公理档位由仓库 CI 在 `audited_commit`（`9708f5725fdf3bb79ce22c5a1eb7e00e973fd4da`）上认证；双盲语义审稿会话本身为严格只读源码审查，未触发项目重构建。可复现公理复查命令：

```bash
scripts/verify_axioms.sh --profile standard_only Conjectures.PerdewSunFx.Sub120.Sub120MainBound \
  PerdewSunFx.Sub120.slater_exchange_bound_polarized_11159 PerdewSunFx.Sub120.slater_exchange_bound_unpolarized_08857 PerdewSunFx.Sub120.slater_exchange_enhancement_factor_11992 \
  PerdewSunFx.Sub120.sub120_enhancement_factor_lt_six_fifths PerdewSunFx.Sub120.slater_exchange_enhancement_factor_lt_120 PerdewSunFx.Sub120.sub120_bound_lt_prev_signed_bound \
  PerdewSunFx.Sub120.sub120_bound_lt_classical_neg_corr_barrier
scripts/verify_axioms.sh --profile standard_only Conjectures.PerdewSunFx.N2Bridge.SphereMeasure PerdewSunFx.N2.sphereArea_real_univ PerdewSunFx.N2.polar_preserves PerdewSunFx.N2.integral_spherical_coordinates PerdewSunFx.N2.integral_ball_hasDerivAt_sphere
scripts/verify_axioms.sh --profile standard_only Conjectures.PerdewSunFx.N2Bridge.PolarTransport PerdewSunFx.N2.measurePreserving_sphereRadius PerdewSunFx.N2.measurePreserving_radius
scripts/verify_axioms.sh --profile standard_only Conjectures.PerdewSunFx.N2Bridge.RadialVolume \
  PerdewSunFx.N2.radialVolume_ae_pos PerdewSunFx.N2.integral_radialVolume PerdewSunFx.N2.integral_norm_eq_radialVolume \
  PerdewSunFx.N2.integrable_norm_iff_radialVolume PerdewSunFx.N2.integral_sphereProbability PerdewSunFx.N2.integral_radialVolume_sphereProbability
scripts/verify_axioms.sh --profile standard_only Conjectures.PerdewSunFx.N2Bridge.SphereProjection PerdewSunFx.N2.sphereArea_integral_inner PerdewSunFx.N2.sphereArea_map_inner
scripts/verify_axioms.sh --profile standard_only Conjectures.PerdewSunFx.N2Bridge.DipoleProjection \
  PerdewSunFx.N2.sphereProbability_integral_zonal PerdewSunFx.N2.sphereLinear_mean PerdewSunFx.N2.sphereLinear_second_moment \
  PerdewSunFx.N2.shellLinear_memLp_top PerdewSunFx.N2.dipoleProjection_orthogonal
scripts/verify_axioms.sh --profile standard_only Conjectures.PerdewSunFx.N2Bridge.AngularMoments PerdewSunFx.N2.sphere_zonal_linear_moment
scripts/verify_axioms.sh --profile standard_only Conjectures.PerdewSunFx.N2Bridge.PairCoordinates PerdewSunFx.N2.measurePreserving_shellPairPoint PerdewSunFx.N2.integral_shellPairPoint
scripts/verify_axioms.sh --profile standard_only Conjectures.PerdewSunFx.N2Bridge.NewtonShell PerdewSunFx.N2.sphere_shell_distance PerdewSunFx.N2.sphereArea_newton_shell PerdewSunFx.N2.sphereArea_dipole_shell
scripts/verify_axioms.sh --profile standard_only Conjectures.PerdewSunFx.N2Bridge.RadialCoulomb PerdewSunFx.N2.sphereProbability_newton_shell PerdewSunFx.N2.lintegral_radial_coulomb PerdewSunFx.N2.coulombSelf_radial_eq_newtonSelf PerdewSunFx.N2.finiteCoulomb_radial_iff
scripts/verify_axioms.sh --profile standard_only Conjectures.PerdewSunFx.N2Bridge.ShellForm PerdewSunFx.N2.shellForm_integrable PerdewSunFx.N2.shellForm_symmetric PerdewSunFx.N2.shellForm_schur_add
scripts/verify_axioms.sh --profile standard_only Conjectures.PerdewSunFx.N2Bridge.ShellL2 PerdewSunFx.N2.unitShellKernel_L2_bound PerdewSunFx.N2.sphereArea_coulomb_L2_dipole
scripts/verify_axioms.sh --profile standard_only Conjectures.PerdewSunFx.N2Bridge.DipoleOperator PerdewSunFx.N2.unitShellKernel_continuous PerdewSunFx.N2.shellForm_mean_zero_dipole_add PerdewSunFx.N2.shellForm_mean_zero_dipole PerdewSunFx.N2.shellForm_covariance_dipole
scripts/verify_axioms.sh --profile standard_only Conjectures.PerdewSunFx.N2Bridge.AffineResidual PerdewSunFx.N2.shell_affine_residual_bound
scripts/verify_axioms.sh --profile standard_only Conjectures.PerdewSunFx.N2Bridge.VectorShell PerdewSunFx.N2.shellSpinIntegral_le_monopole_dipole
scripts/verify_axioms.sh --profile standard_only Conjectures.PerdewSunFx.N2Bridge.LogRadius PerdewSunFx.N2.radialDipoleTerm_aestronglyMeasurable PerdewSunFx.N2.radialDipoleTerm_ae_nonneg PerdewSunFx.N2.radial_dipole_mass_two
scripts/verify_axioms.sh --profile standard_only Conjectures.PerdewSunFx.N2Bridge.SlaterShellData \
  PerdewSunFx.N2.norm_blochPoint_le_one PerdewSunFx.N2.blochPoint_aestronglyMeasurable PerdewSunFx.N2.norm_shellMeanBloch_le_one \
  PerdewSunFx.N2.shellMeanBloch_aestronglyMeasurable PerdewSunFx.N2.radialNonradialDeficit_nonneg PerdewSunFx.N2.radial_spin_balance
scripts/verify_axioms.sh --profile standard_only Conjectures.PerdewSunFx.N2Bridge.SlaterShellEnergy PerdewSunFx.N2.spin_radial_bound
scripts/verify_axioms.sh --profile standard_only Conjectures.PerdewSunFx.N2Bridge.RadialSlaterN2 PerdewSunFx.N2.oneElectronRadialCoulombBound_iff_newton PerdewSunFx.N2.n2_radial_exchange_monopole_split PerdewSunFx.N2.radialSlaterN2_deficit PerdewSunFx.N2.radialSlaterN2_bound
```

### SA-M4-W1-NernstEquation-v1

```yaml
record_id: SA-M4-W1-NernstEquation-v1
audit_kind: catalog_entry
entry_id: M4-W1-NernstEquation
module: ChemPaperLib/Electrochemistry/NernstEquation.lean
watched_files:
  - ChemPaperLib/Electrochemistry/NernstEquation.lean
  - ChemPaperLib/Foundations/Premises.lean
  - ChemPaperLib/Electrochemistry/ElectrochemicalPotential.lean
  - ChemPaperLib/Thermodynamics/OpenThermodynamics.lean
audited_commit: 9708f5725fdf3bb79ce22c5a1eb7e00e973fd4da
scope: full_registered_decls
derived_status: current
auditors:
  claude_opus_5_5: verified_with_caveats
  gpt_6_2_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 23
audited_declarations:
  - ChemPaperLib.Electrochemistry.NernstEquation.nernst_eq_standard_add_log_inv
  - ChemPaperLib.Electrochemistry.NernstEquation.nernst_at_unit_quotient
  - ChemPaperLib.Electrochemistry.NernstEquation.nernst_strictAntiOn
  - ChemPaperLib.Electrochemistry.NernstEquation.nernst_hasDerivAt_log
  - ChemPaperLib.Electrochemistry.NernstEquation.nernst_slope_pos
  - ChemPaperLib.Electrochemistry.NernstEquation.equilibrium_constant_from_E0
  - ChemPaperLib.Electrochemistry.NernstEquation.nernst_eq_zero_iff
  - ChemPaperLib.Electrochemistry.NernstEquation.nernst_conc_cell
  - ChemPaperLib.Electrochemistry.NernstEquation.nernst_temperature_slope
  - ChemPaperLib.Electrochemistry.NernstEquation.nernst_eq_gibbs
  - ChemPaperLib.Electrochemistry.NernstEquation.nernst_temperatureCoefficient_of_gibbs
  - ChemPaperLib.Electrochemistry.NernstEquation.nernst_pressureCoefficient_of_gibbs
  - ChemPaperLib.Electrochemistry.NernstEquation.nernst_strictMono_in_E0
  - ChemPaperLib.Electrochemistry.NernstEquation.nernst_additive_in_log
  - ChemPaperLib.Electrochemistry.NernstEquation.nernst_le_standard_of_quotient_ge_one
  - ChemPaperLib.Electrochemistry.NernstEquation.cellEMF_of_electrochem_balance
  - ChemPaperLib.Electrochemistry.NernstEquation.nernst_of_ideal_electrochem_balance
  - ChemPaperLib.Electrochemistry.NernstEquation.nernst_gauge_invariant
  - ChemPaperLib.Electrochemistry.NernstEquation.nernst_of_openThermodynamics_zeroCurrent
  - ChemPaperLib.Electrochemistry.NernstEquation.equilibriumConstant_of_zeroPotential
  - ChemPaperLib.Electrochemistry.NernstEquation.gibbsHelmholtz_enthalpy_of_cellPotential
  - ChemPaperLib.Electrochemistry.NernstEquation.firstPrinciples_nernst_witness
  - ChemPaperLib.Electrochemistry.NernstEquation.modelAssumptions_nonempty
```

- **`checks.symbol`**：忠实形式化 Nernst 方程 `E = E⁰ - (RT/(nF)) ln Q` 及可逆电池热力学关系：倒数/单位反应商/浓差电池/单调性/对数可加性形式（`nernst_eq_standard_add_log_inv`、`nernst_at_unit_quotient`、`nernst_strictAntiOn`、`nernst_hasDerivAt_log`、`nernst_slope_pos`、`nernst_conc_cell`、`nernst_strictMono_in_E0`、`nernst_additive_in_log`、`nernst_le_standard_of_quotient_ge_one`）、平衡常数与零电势条件（`equilibrium_constant_from_E0`、`nernst_eq_zero_iff`、`equilibriumConstant_of_zeroPotential`）、Gibbs 自由能/温压系数/Gibbs–Helmholtz 关系（`nernst_temperature_slope`、`nernst_eq_gibbs`、`nernst_temperatureCoefficient_of_gibbs`、`nernst_pressureCoefficient_of_gibbs`、`gibbsHelmholtz_enthalpy_of_cellPotential`）、电化学势平衡、规范不变性与开放热力学零电流等价性（`cellEMF_of_electrochem_balance`、`nernst_of_ideal_electrochem_balance`、`nernst_gauge_invariant`、`nernst_of_openThermodynamics_zeroCurrent`）及见证。
- **`checks.premises`**：消耗 `0 < R, T, n, F, Q`、`nF ≠ 0`、`0 < a_i`，以及开放热力学等价定理中的 `LocalDetailedBalance`、`x ∈ K.domain`、`0 < N.nuElectron ()` 与无量纲势恒等条件（`hmuX`、`hmuE`）。见证：`modelAssumptions_nonempty` 给出 `(1, 1, 1, 1, 1, 2)`，`firstPrinciples_nernst_witness` 构造两物种 `n = 2`、`E = E_eq = 1/2`、`σ = 0` 的完整模型。反例：`n = 0` 使 `nernst` 退化为常数 `E⁰`（破坏严格递减与正斜率），并在 `ΔG = 0` 时允许任意电极势差；去掉 `LocalDetailedBalance` 则任意 `E` 均可取 `forward = reverse = 1`。
- **`checks.strength`**：对全部 `Q > 0` 精确成立，无量纲偏移为 `nF(E - E⁰)/(RT) = -ln Q`；`E = 0` 对应 `Q = K`，而零电流对应 `E = E_eq(Q)`（可非零），单通道局域细致平衡下 `E ⋚ E_eq` 决定净通量方向。超出理想可逆零电流极限后，`nernst_eq_gibbs` 作为代数式仍成立，但不再预测实测端电压。
- **`boundaries`**：限于理想单位活度溶液（不含 Debye–Hückel 活度系数、欧姆压降、液接电势或电极动力学）；采用自然对数 `ln`（非 `log₁₀`）；化学计量为整数（`ν : ι → ℤ`）；开放系统定理限于单反应且无物质化学恒定库（`Empty`）。**命名与文档提示**：`nernst_hasDerivAt_log` 实际对 `Q` 求导而非对 `ln Q` 求导；`nernst_temperature_slope` 为固定 `E⁰, Q` 的偏导（不同于定压 Gibbs 系数 `ΔS/(nF)`）；`equilibrium_constant_from_E0` 与 `nernst_eq_gibbs` 无正性前提，在退化参数处因 Lean 全域化（`Real.log |x|` 与 `x/0 = 0`）仍字面成立，故模块文档对 `Q ≤ 0` 的逻辑失效表述略偏强（物理意义与 `Q = 0` 处可微性失效，但 `nernst_eq_standard_add_log_inv` 在全域化下仍成立）；源码中另有公开定理 `modelAssumptions_bridge`，未列入 23 条已登记声明。
- **`evidence`**：一手文献：Nernst, *Z. Phys. Chem.* 4 (1889) 129–181；IUPAC Gold Book 09068 与 09064；NBS *J. Res.* 76A (1972) 185；Bard & Faulkner, 第 2 版 (2001), 第 1–2 章；Atkins & de Paula, 第 11 版, 第 6 章；BIPM *SI Brochure*, 第 9 版 (2019)。 `standard_only` 公理档位由仓库 CI 在 `audited_commit`（`9708f5725fdf3bb79ce22c5a1eb7e00e973fd4da`）上认证；双盲语义审稿会话本身为严格只读源码审查，未触发项目重构建。可复现公理复查命令：

```bash
scripts/verify_axioms.sh --profile standard_only ChemPaperLib.Electrochemistry.NernstEquation \
  ChemPaperLib.Electrochemistry.NernstEquation.nernst_eq_standard_add_log_inv ChemPaperLib.Electrochemistry.NernstEquation.nernst_at_unit_quotient ChemPaperLib.Electrochemistry.NernstEquation.nernst_strictAntiOn \
  ChemPaperLib.Electrochemistry.NernstEquation.nernst_hasDerivAt_log ChemPaperLib.Electrochemistry.NernstEquation.nernst_slope_pos ChemPaperLib.Electrochemistry.NernstEquation.equilibrium_constant_from_E0 \
  ChemPaperLib.Electrochemistry.NernstEquation.nernst_eq_zero_iff ChemPaperLib.Electrochemistry.NernstEquation.nernst_conc_cell ChemPaperLib.Electrochemistry.NernstEquation.nernst_temperature_slope \
  ChemPaperLib.Electrochemistry.NernstEquation.nernst_eq_gibbs ChemPaperLib.Electrochemistry.NernstEquation.nernst_temperatureCoefficient_of_gibbs ChemPaperLib.Electrochemistry.NernstEquation.nernst_pressureCoefficient_of_gibbs \
  ChemPaperLib.Electrochemistry.NernstEquation.nernst_strictMono_in_E0 ChemPaperLib.Electrochemistry.NernstEquation.nernst_additive_in_log ChemPaperLib.Electrochemistry.NernstEquation.nernst_le_standard_of_quotient_ge_one \
  ChemPaperLib.Electrochemistry.NernstEquation.cellEMF_of_electrochem_balance ChemPaperLib.Electrochemistry.NernstEquation.nernst_of_ideal_electrochem_balance ChemPaperLib.Electrochemistry.NernstEquation.nernst_gauge_invariant \
  ChemPaperLib.Electrochemistry.NernstEquation.nernst_of_openThermodynamics_zeroCurrent ChemPaperLib.Electrochemistry.NernstEquation.equilibriumConstant_of_zeroPotential ChemPaperLib.Electrochemistry.NernstEquation.gibbsHelmholtz_enthalpy_of_cellPotential \
  ChemPaperLib.Electrochemistry.NernstEquation.firstPrinciples_nernst_witness ChemPaperLib.Electrochemistry.NernstEquation.modelAssumptions_nonempty
```

### SA-M5-W25-ThermalDesorption-v1

```yaml
record_id: SA-M5-W25-ThermalDesorption-v1
audit_kind: catalog_entry
entry_id: M5-W25-ThermalDesorption
module: ChemPaperLib/SurfaceAndCatalysis/ThermalDesorption.lean
watched_files:
  - ChemPaperLib/SurfaceAndCatalysis/ThermalDesorption.lean
  - ChemPaperLib/SurfaceAndCatalysis/ArrheniusLaw.lean
  - ChemPaperLib/Kinetics/ArrheniusLaw.lean
  - ChemPaperLib/Dynamics/Flow.lean
audited_commit: 9708f5725fdf3bb79ce22c5a1eb7e00e973fd4da
scope: full_registered_decls
derived_status: current
auditors:
  claude_opus_5_5: verified_with_caveats
  gpt_6_2_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 40
audited_declarations:
  - ChemPaperLib.SurfaceAndCatalysis.ThermalDesorption.arrhenius_continuousOn_Ioi
  - ChemPaperLib.SurfaceAndCatalysis.ThermalDesorption.desorptionIntegral_hasDerivAt
  - ChemPaperLib.SurfaceAndCatalysis.ThermalDesorption.coverage_eq_redhead_form
  - ChemPaperLib.SurfaceAndCatalysis.ThermalDesorption.coverage_pos
  - ChemPaperLib.SurfaceAndCatalysis.ThermalDesorption.coverage_linear_in_initial
  - ChemPaperLib.SurfaceAndCatalysis.ThermalDesorption.coverage_initial
  - ChemPaperLib.SurfaceAndCatalysis.ThermalDesorption.coverage_hasDerivAt
  - ChemPaperLib.SurfaceAndCatalysis.ThermalDesorption.coverage_strictAntiOn
  - ChemPaperLib.SurfaceAndCatalysis.ThermalDesorption.tpd_ode
  - ChemPaperLib.SurfaceAndCatalysis.ThermalDesorption.tpdTraj_hasDerivAt
  - ChemPaperLib.SurfaceAndCatalysis.ThermalDesorption.tpd_isGlobalForwardSolution
  - ChemPaperLib.SurfaceAndCatalysis.ThermalDesorption.desorptionRate_pos
  - ChemPaperLib.SurfaceAndCatalysis.ThermalDesorption.desorptionRate_proportional
  - ChemPaperLib.SurfaceAndCatalysis.ThermalDesorption.desorptionRate_hasDerivAt
  - ChemPaperLib.SurfaceAndCatalysis.ThermalDesorption.isPeak_iff_slope_zero
  - ChemPaperLib.SurfaceAndCatalysis.ThermalDesorption.peak_condition
  - ChemPaperLib.SurfaceAndCatalysis.ThermalDesorption.peak_condition_independent_of_initialCoverage
  - ChemPaperLib.SurfaceAndCatalysis.ThermalDesorption.peakSlopeFactor_strictAntiOn
  - ChemPaperLib.SurfaceAndCatalysis.ThermalDesorption.peakSlopeFactor_continuousOn
  - ChemPaperLib.SurfaceAndCatalysis.ThermalDesorption.peak_exists
  - ChemPaperLib.SurfaceAndCatalysis.ThermalDesorption.peak_exists_unique
  - ChemPaperLib.SurfaceAndCatalysis.ThermalDesorption.isPeak_iff_peakFn
  - ChemPaperLib.SurfaceAndCatalysis.ThermalDesorption.peakFn_strictAntiOn
  - ChemPaperLib.SurfaceAndCatalysis.ThermalDesorption.peakFn_strictMonoOn_energy
  - ChemPaperLib.SurfaceAndCatalysis.ThermalDesorption.peakTemp_strictMono_heatingRate
  - ChemPaperLib.SurfaceAndCatalysis.ThermalDesorption.peakTemp_strictMono_energy
  - ChemPaperLib.SurfaceAndCatalysis.ThermalDesorption.peakTemp_strictAnti_preExp
  - ChemPaperLib.SurfaceAndCatalysis.ThermalDesorption.desorptionRate_bellShaped
  - ChemPaperLib.SurfaceAndCatalysis.ThermalDesorption.peak_isStrictMax
  - ChemPaperLib.SurfaceAndCatalysis.ThermalDesorption.firstOrder_inflection_iff
  - ChemPaperLib.SurfaceAndCatalysis.ThermalDesorption.kissinger_line
  - ChemPaperLib.SurfaceAndCatalysis.ThermalDesorption.redhead_error_bound
  - ChemPaperLib.SurfaceAndCatalysis.ThermalDesorption.secondCoverage_initial
  - ChemPaperLib.SurfaceAndCatalysis.ThermalDesorption.secondOrder_tpd_ode
  - ChemPaperLib.SurfaceAndCatalysis.ThermalDesorption.secondOrder_peak_condition
  - ChemPaperLib.SurfaceAndCatalysis.ThermalDesorption.secondOrder_peak_strictAnti_initialCoverage
  - ChemPaperLib.SurfaceAndCatalysis.ThermalDesorption.secondOrder_peak_strictMax
  - ChemPaperLib.SurfaceAndCatalysis.ThermalDesorption.secondOrder_peak_exists_unique
  - ChemPaperLib.SurfaceAndCatalysis.ThermalDesorption.modelAssumptions_bridge
  - ChemPaperLib.SurfaceAndCatalysis.ThermalDesorption.modelAssumptions_nonempty
```

- **`checks.symbol`**：全部 40 条已登记声明（含 `modelAssumptions_bridge`）精确形式化一阶与二阶 Polanyi–Wigner 程序升温脱附（TPD）：一阶覆盖度 ODE 与积分（`tpd_ode`、`tpd_isGlobalForwardSolution`、`coverage_eq_redhead_form`、`coverage_strictAntiOn`）、Redhead 峰条件 `E/(RT_p²) = (ν/β) exp(-E/(RT_p))`、唯一存在性、与初覆盖度无关性、钟形严格全局极大值、拐点等价性及参数单调趋势（`peakTemp_strictMono_heatingRate`、`peakTemp_strictMono_energy`、`peakTemp_strictAnti_preExp`）、精确 `kissinger_line`（`ln(β/T_p²) = ln(νR/E) - (E/R)(1/T_p)`）、`25 ≤ E/(RT_p) ≤ 40` 窗口内已证 `≤ 2%` 相对误差的 `redhead_error_bound`，以及二阶 ODE、峰条件、峰温随初覆盖度递减及严格极大/唯一性。
- **`checks.premises`**：消耗 `0 < E, ν, β, R, T₀, θ₀`（`ModelAssumptions` 记有 `θ₀ ∈ (0, 1]`，但数学证明仅使用 `0 < θ₀`），二阶内峰唯一存在性另需正初始斜率前提 `0 < deriv (secondRate ...) T₀`。见证：`modelAssumptions_nonempty` 取 `E = ν = β = R = T₀ = 1, θ₀ = 1/2`，同时满足二阶正初斜率 `1 - e^{-1} > 0`。反例：`E = -1` 使 `peakSlopeFactor` 恒负而无峰；`ν = 0` 或 `c = 0` 使速率恒零；`β = 0` 触发全域化除零退化；二阶取 `E = ν = β = R = c = 1, T₀ = 2` 时初斜率因子 `1/4 - 2 e^{-1/2} < 0`，从而在 `T₀` 之上不存在驻点峰。
- **`checks.strength`**：一阶精确峰方程与 Kissinger 直线对全部正参数成立。Redhead 3.64 近似反演在无量纲窗口 `25 ≤ x = E/(RT_p) ≤ 40` 上已证明相对误差 `≤ 2%`（在窗口外如 `x = 1` 取 `E = R = T_p = β = 1, ν = e` 时相对误差高达 `364%`，但精确 `IsPeak` 与 `kissinger_line` 依然成立）。二阶内峰存在的无量纲初斜率判据为 `2 c k(T₀) R T₀² / (β E) < 1`。
- **`boundaries`**：限于均匀表面、无再吸附、无侧向相互作用、无表面扩散、恒定 `E, ν` 与恒定正线性升温速率 `T = T₀ + βt`（本模块 `β` 为升温速率而非逆热能）。向 `0 < T < T₀` 反向延拓可使一阶覆盖度超过 `1`，且正峰温可能落在 `T₀` 之下（高于峰温起扫时实测最大速率位于初端 `T₀`）；`θ₀ ≤ 1` 仅为物理域护栏；`tpd_ode` 文档注释将 `arrhenius` 间接归属到重导出模块 `SurfaceAndCatalysis.ArrheniusLaw` 而非定义模块 `Kinetics.ArrheniusLaw`。
- **`evidence`**：一手文献：Redhead, *Vacuum* 12 (1962) 203–211, eqs. (4)–(6)；Kissinger, *Anal. Chem.* 29 (1957) 1702–1706；King, *Surf. Sci.* 47 (1975) 384–402；Atkins & de Paula, 第 11 版, 第 25 章。 `standard_only` 公理档位由仓库 CI 在 `audited_commit`（`9708f5725fdf3bb79ce22c5a1eb7e00e973fd4da`）上认证；双盲语义审稿会话本身为严格只读源码审查，未触发项目重构建。可复现公理复查命令：

```bash
scripts/verify_axioms.sh --profile standard_only ChemPaperLib.SurfaceAndCatalysis.ThermalDesorption \
  ChemPaperLib.SurfaceAndCatalysis.ThermalDesorption.arrhenius_continuousOn_Ioi ChemPaperLib.SurfaceAndCatalysis.ThermalDesorption.desorptionIntegral_hasDerivAt ChemPaperLib.SurfaceAndCatalysis.ThermalDesorption.coverage_eq_redhead_form \
  ChemPaperLib.SurfaceAndCatalysis.ThermalDesorption.coverage_pos ChemPaperLib.SurfaceAndCatalysis.ThermalDesorption.coverage_linear_in_initial ChemPaperLib.SurfaceAndCatalysis.ThermalDesorption.coverage_initial \
  ChemPaperLib.SurfaceAndCatalysis.ThermalDesorption.coverage_hasDerivAt ChemPaperLib.SurfaceAndCatalysis.ThermalDesorption.coverage_strictAntiOn ChemPaperLib.SurfaceAndCatalysis.ThermalDesorption.tpd_ode \
  ChemPaperLib.SurfaceAndCatalysis.ThermalDesorption.tpdTraj_hasDerivAt ChemPaperLib.SurfaceAndCatalysis.ThermalDesorption.tpd_isGlobalForwardSolution ChemPaperLib.SurfaceAndCatalysis.ThermalDesorption.desorptionRate_pos \
  ChemPaperLib.SurfaceAndCatalysis.ThermalDesorption.desorptionRate_proportional ChemPaperLib.SurfaceAndCatalysis.ThermalDesorption.desorptionRate_hasDerivAt ChemPaperLib.SurfaceAndCatalysis.ThermalDesorption.isPeak_iff_slope_zero \
  ChemPaperLib.SurfaceAndCatalysis.ThermalDesorption.peak_condition ChemPaperLib.SurfaceAndCatalysis.ThermalDesorption.peak_condition_independent_of_initialCoverage ChemPaperLib.SurfaceAndCatalysis.ThermalDesorption.peakSlopeFactor_strictAntiOn \
  ChemPaperLib.SurfaceAndCatalysis.ThermalDesorption.peakSlopeFactor_continuousOn ChemPaperLib.SurfaceAndCatalysis.ThermalDesorption.peak_exists ChemPaperLib.SurfaceAndCatalysis.ThermalDesorption.peak_exists_unique \
  ChemPaperLib.SurfaceAndCatalysis.ThermalDesorption.isPeak_iff_peakFn ChemPaperLib.SurfaceAndCatalysis.ThermalDesorption.peakFn_strictAntiOn ChemPaperLib.SurfaceAndCatalysis.ThermalDesorption.peakFn_strictMonoOn_energy \
  ChemPaperLib.SurfaceAndCatalysis.ThermalDesorption.peakTemp_strictMono_heatingRate ChemPaperLib.SurfaceAndCatalysis.ThermalDesorption.peakTemp_strictMono_energy ChemPaperLib.SurfaceAndCatalysis.ThermalDesorption.peakTemp_strictAnti_preExp \
  ChemPaperLib.SurfaceAndCatalysis.ThermalDesorption.desorptionRate_bellShaped ChemPaperLib.SurfaceAndCatalysis.ThermalDesorption.peak_isStrictMax ChemPaperLib.SurfaceAndCatalysis.ThermalDesorption.firstOrder_inflection_iff \
  ChemPaperLib.SurfaceAndCatalysis.ThermalDesorption.kissinger_line ChemPaperLib.SurfaceAndCatalysis.ThermalDesorption.redhead_error_bound ChemPaperLib.SurfaceAndCatalysis.ThermalDesorption.secondCoverage_initial \
  ChemPaperLib.SurfaceAndCatalysis.ThermalDesorption.secondOrder_tpd_ode ChemPaperLib.SurfaceAndCatalysis.ThermalDesorption.secondOrder_peak_condition ChemPaperLib.SurfaceAndCatalysis.ThermalDesorption.secondOrder_peak_strictAnti_initialCoverage \
  ChemPaperLib.SurfaceAndCatalysis.ThermalDesorption.secondOrder_peak_strictMax ChemPaperLib.SurfaceAndCatalysis.ThermalDesorption.secondOrder_peak_exists_unique ChemPaperLib.SurfaceAndCatalysis.ThermalDesorption.modelAssumptions_bridge \
  ChemPaperLib.SurfaceAndCatalysis.ThermalDesorption.modelAssumptions_nonempty
```

### SA-M2-GibbsPhaseRule-v1

```yaml
record_id: SA-M2-GibbsPhaseRule-v1
audit_kind: catalog_entry
entry_id: M2-GibbsPhaseRule
module: ChemPaperLib/Thermodynamics/GibbsPhaseRule.lean
watched_files:
  - ChemPaperLib/Thermodynamics/GibbsPhaseRule.lean
  - ChemPaperLib/Thermodynamics/GibbsDuhem.lean
  - ChemPaperLib/Foundations/Stoichiometry.lean
  - docs/domains.md
  - lake-manifest.json
  - lean-toolchain
audited_commit: 9708f5725fdf3bb79ce22c5a1eb7e00e973fd4da
scope: full_registered_decls
derived_status: current
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_2_astra: verified_faithful
verdict: verified_faithful
audited_declarations_count: 17
audited_declarations:
  - ChemPaperLib.Thermodynamics.GibbsPhaseRule.finrank_state
  - ChemPaperLib.Thermodynamics.GibbsPhaseRule.affinityResidual_apply
  - ChemPaperLib.Thermodynamics.GibbsPhaseRule.jointResidual_eq_zero_iff
  - ChemPaperLib.Thermodynamics.GibbsPhaseRule.gibbsDuhemPhaseDeriv_apply
  - ChemPaperLib.Thermodynamics.GibbsPhaseRule.finrank_affinitySpace
  - ChemPaperLib.Thermodynamics.GibbsPhaseRule.jointResidual_hasStrictFDerivAt
  - ChemPaperLib.Thermodynamics.GibbsPhaseRule.finrank_jointResidual_codomain
  - ChemPaperLib.Thermodynamics.GibbsPhaseRule.exists_local_coexistence_parametrization
  - ChemPaperLib.Thermodynamics.GibbsPhaseRule.gibbs_phase_rule_add
  - ChemPaperLib.Thermodynamics.GibbsPhaseRule.gibbs_phase_rule_components
  - ChemPaperLib.Thermodynamics.GibbsPhaseRule.gibbs_phase_rule_nonreactive
  - ChemPaperLib.Thermodynamics.GibbsPhaseRule.gibbs_phase_rule_triple_point
  - ChemPaperLib.Thermodynamics.GibbsPhaseRule.gibbs_phase_rule_add_int
  - ChemPaperLib.Thermodynamics.GibbsPhaseRule.gibbs_phase_rule_components_int
  - ChemPaperLib.Thermodynamics.GibbsPhaseRule.gibbs_phase_rule_nonreactive_int
  - ChemPaperLib.Thermodynamics.GibbsPhaseRule.gibbs_phase_rule_triple_point_int
  - ChemPaperLib.Thermodynamics.GibbsPhaseRule.gibbs_phase_rule_gibbsDuhem_int
```

- **`checks.symbol`**：与含化学反应的 Gibbs 相律 `F = C - P + 2`（`C = |ι| - rank S`）及局部共存流形参数化精确吻合：维数核算（`finrank_state`、`finrank_affinitySpace`、`finrank_jointResidual_codomain`）、残差与 Gibbs–Duhem 映射（`affinityResidual_apply`、`jointResidual_eq_zero_iff`、`gibbsDuhemPhaseDeriv_apply`、`jointResidual_hasStrictFDerivAt`）、局部隐函数参数化（`exists_local_coexistence_parametrization`）、加法/组分/无反应/三相点形式（`gibbs_phase_rule_add`、`gibbs_phase_rule_components`、`gibbs_phase_rule_nonreactive`、`gibbs_phase_rule_triple_point`），以及 5 条整数化学计量版本（`*_int` 与 `gibbs_phase_rule_gibbsDuhem_int`）。
- **`checks.premises`**：依赖有限物种 `ι` 与相集 `Phase`、化学计量矩阵 `S`、`jointDeriv DΦ S` 满射（正则共存点 `hsurj`），局部参数化另需 `HasStrictFDerivAt Φ DΦ z₀` 与 `jointResidual Φ S z₀ = 0`。可实现（如无反应单物种单相、以温度坐标作残差；本模块无 `ModelAssumptions` 结构体）。反例：去掉 `hsurj`（例如无反应且相残差恒零）得核维数 `|ι| + 2`，反驳 `F = C - P + 2`（临界点情形）；去掉严格 Fréchet 可微性则无法导出隐函数局部双射。
- **`checks.strength`**：由秩-零度定理与严格隐函数定理推导得出，而非公理假设。同时登记了无截断加法形式（`F + P + rank S = |ι| + 2`）与自然数减法形式（`F = (C + 2) - P`）。
- **`boundaries`**：仅限于正则局部共存点（不含临界点、相态存在性与全局相图）；`Phase` 为抽象有限指标类型；`gibbs_phase_rule_components` 采用自然数减法，建议在关注符号时不截断地引用 `gibbs_phase_rule_add`；Gibbs–Duhem 行表示固定广延相态 `x` 处的强度量增量。
- **`evidence`**：一手文献：IUPAC Gold Book，*phase rule* P04533（`F = C - P + 2`）。 `standard_only` 公理档位由仓库 CI 在 `audited_commit`（`9708f5725fdf3bb79ce22c5a1eb7e00e973fd4da`）上认证；双盲语义审稿会话本身为严格只读源码审查，未触发项目重构建。可复现公理复查命令：

```bash
scripts/verify_axioms.sh --profile standard_only ChemPaperLib.Thermodynamics.GibbsPhaseRule \
  ChemPaperLib.Thermodynamics.GibbsPhaseRule.finrank_state ChemPaperLib.Thermodynamics.GibbsPhaseRule.affinityResidual_apply ChemPaperLib.Thermodynamics.GibbsPhaseRule.jointResidual_eq_zero_iff \
  ChemPaperLib.Thermodynamics.GibbsPhaseRule.gibbsDuhemPhaseDeriv_apply ChemPaperLib.Thermodynamics.GibbsPhaseRule.finrank_affinitySpace ChemPaperLib.Thermodynamics.GibbsPhaseRule.jointResidual_hasStrictFDerivAt \
  ChemPaperLib.Thermodynamics.GibbsPhaseRule.finrank_jointResidual_codomain ChemPaperLib.Thermodynamics.GibbsPhaseRule.exists_local_coexistence_parametrization ChemPaperLib.Thermodynamics.GibbsPhaseRule.gibbs_phase_rule_add \
  ChemPaperLib.Thermodynamics.GibbsPhaseRule.gibbs_phase_rule_components ChemPaperLib.Thermodynamics.GibbsPhaseRule.gibbs_phase_rule_nonreactive ChemPaperLib.Thermodynamics.GibbsPhaseRule.gibbs_phase_rule_triple_point \
  ChemPaperLib.Thermodynamics.GibbsPhaseRule.gibbs_phase_rule_add_int ChemPaperLib.Thermodynamics.GibbsPhaseRule.gibbs_phase_rule_components_int ChemPaperLib.Thermodynamics.GibbsPhaseRule.gibbs_phase_rule_nonreactive_int \
  ChemPaperLib.Thermodynamics.GibbsPhaseRule.gibbs_phase_rule_triple_point_int ChemPaperLib.Thermodynamics.GibbsPhaseRule.gibbs_phase_rule_gibbsDuhem_int
```

### SA-M4-W2-HammettEquation-v1

```yaml
record_id: SA-M4-W2-HammettEquation-v1
audit_kind: catalog_entry
entry_id: M4-W2-HammettEquation
module: ChemPaperLib/OrganicAndInorganic/HammettEquation.lean
watched_files:
  - ChemPaperLib/OrganicAndInorganic/HammettEquation.lean
  - ChemPaperLib/Foundations/Premises.lean
  - docs/domains.md
  - lake-manifest.json
  - lean-toolchain
audited_commit: 9708f5725fdf3bb79ce22c5a1eb7e00e973fd4da
scope: full_registered_decls
derived_status: current
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_2_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 16
audited_declarations:
  - ChemPaperLib.OrganicAndInorganic.HammettEquation.log10_exp
  - ChemPaperLib.OrganicAndInorganic.HammettEquation.rateRatio_pos
  - ChemPaperLib.OrganicAndInorganic.HammettEquation.rateRatio_zero
  - ChemPaperLib.OrganicAndInorganic.HammettEquation.hammett_relation
  - ChemPaperLib.OrganicAndInorganic.HammettEquation.hammett_relation_of_rates
  - ChemPaperLib.OrganicAndInorganic.HammettEquation.hammett_iff_freeEnergy
  - ChemPaperLib.OrganicAndInorganic.HammettEquation.barrier_lowered_iff
  - ChemPaperLib.OrganicAndInorganic.HammettEquation.sigmaFromRatio_mul
  - ChemPaperLib.OrganicAndInorganic.HammettEquation.sigmaFromRatio_one
  - ChemPaperLib.OrganicAndInorganic.HammettEquation.sigmaFromRatio_pos_iff
  - ChemPaperLib.OrganicAndInorganic.HammettEquation.sigmaFromRatio_swap
  - ChemPaperLib.OrganicAndInorganic.HammettEquation.sigmaFromRatio_neg_iff
  - ChemPaperLib.OrganicAndInorganic.HammettEquation.rateRatio_strictMono
  - ChemPaperLib.OrganicAndInorganic.HammettEquation.rateRatio_strictAnti
  - ChemPaperLib.OrganicAndInorganic.HammettEquation.rateRatio_add
  - ChemPaperLib.OrganicAndInorganic.HammettEquation.modelAssumptions_nonempty
```

- **`checks.symbol`**：与 Hammett 线性自由能关系 `log₁₀(k_X/k_H) = ρ σ` 精确一致：以 10 为底的对数与速率比恒等式（`log10_exp`、`rateRatio_pos`、`rateRatio_zero`、`hammett_relation`、`hammett_relation_of_rates`）、自由能差等价式 `ΔΔG‡ = -(ln 10) R T ρ σ` 与能垒降低判据（`hammett_iff_freeEnergy`、`barrier_lowered_iff`）、参考电离平衡取代基常数 `σ` 代数性质（`sigmaFromRatio_mul/one/pos_iff/swap/neg_iff`）、单调性与乘法性（`rateRatio_strictMono`、`rateRatio_strictAnti`、`rateRatio_add`）及 `modelAssumptions_nonempty`。
- **`checks.premises`**：速率定理要求 `0 < k_X, k_H` 及 `hxr : k_X = k_H * rateRatio ρ σ`；自由能等价与能垒判据要求 `0 < R, T`；`sigmaFromRatio` 系列要求 `0 < K_X, K_H`；`ModelAssumptions` 继承 `ThermalState` 并含 `Kref > 0`。见证：`modelAssumptions_nonempty` 取 `ρ = 1, σ = 0, R = T = Kref = 1`。反例：`ρ = σ = 1, k_X = k_H = 1` 满足正速率但不满足经验关系（说明 `hxr` 实质起作用）；去掉 `0 < k_X, k_H` 破坏 `hammett_iff_freeEnergy`；去掉 `0 < R, T` 破坏 `barrier_lowered_iff`。
- **`checks.strength`**：指数式 `rateRatio ρ σ = exp(ln 10 · ρ σ)` 为已明示的经验本构选择，实质内容在于自由能等价变换、能垒降低判据、参考平衡 `σ` 运算律与单调性。数学恒等式对任意实数 `ρ, σ` 成立，未施加 `|ρσ|` 数值截断。
- **`boundaries`**：限于同一机理、同一溶剂与同一温度下的单一反应系列；`rateRatio_add` 为模型内指数乘法恒等式，未证明多取代实测数据的经验可加性；`ρ, σ` 为自由实参数（非由电子结构推导）；`deltaG` 作为活化自由能差属于建模解释；源码中另有公开定理 `modelAssumptions_bridge`，未列入 16 条已登记声明。
- **`evidence`**：一手文献：Hammett, *J. Am. Chem. Soc.* 59 (1937) 96–103；IUPAC Gold Book H02732。 `standard_only` 公理档位由仓库 CI 在 `audited_commit`（`9708f5725fdf3bb79ce22c5a1eb7e00e973fd4da`）上认证；双盲语义审稿会话本身为严格只读源码审查，未触发项目重构建。可复现公理复查命令：

```bash
scripts/verify_axioms.sh --profile standard_only ChemPaperLib.OrganicAndInorganic.HammettEquation \
  ChemPaperLib.OrganicAndInorganic.HammettEquation.log10_exp ChemPaperLib.OrganicAndInorganic.HammettEquation.rateRatio_pos ChemPaperLib.OrganicAndInorganic.HammettEquation.rateRatio_zero \
  ChemPaperLib.OrganicAndInorganic.HammettEquation.hammett_relation ChemPaperLib.OrganicAndInorganic.HammettEquation.hammett_relation_of_rates ChemPaperLib.OrganicAndInorganic.HammettEquation.hammett_iff_freeEnergy \
  ChemPaperLib.OrganicAndInorganic.HammettEquation.barrier_lowered_iff ChemPaperLib.OrganicAndInorganic.HammettEquation.sigmaFromRatio_mul ChemPaperLib.OrganicAndInorganic.HammettEquation.sigmaFromRatio_one \
  ChemPaperLib.OrganicAndInorganic.HammettEquation.sigmaFromRatio_pos_iff ChemPaperLib.OrganicAndInorganic.HammettEquation.sigmaFromRatio_swap ChemPaperLib.OrganicAndInorganic.HammettEquation.sigmaFromRatio_neg_iff \
  ChemPaperLib.OrganicAndInorganic.HammettEquation.rateRatio_strictMono ChemPaperLib.OrganicAndInorganic.HammettEquation.rateRatio_strictAnti ChemPaperLib.OrganicAndInorganic.HammettEquation.rateRatio_add \
  ChemPaperLib.OrganicAndInorganic.HammettEquation.modelAssumptions_nonempty
```

### SA-M3-Chromatography-v1

```yaml
record_id: SA-M3-Chromatography-v1
audit_kind: catalog_entry
entry_id: M3-Chromatography
module: ChemPaperLib/AnalyticalChemistry/Chromatography.lean
watched_files:
  - ChemPaperLib/AnalyticalChemistry/Chromatography.lean
  - docs/domains.md
  - lake-manifest.json
  - lean-toolchain
audited_commit: 9708f5725fdf3bb79ce22c5a1eb7e00e973fd4da
scope: full_registered_decls
derived_status: current
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_2_astra: verified_faithful
verdict: verified_faithful
audited_declarations_count: 19
audited_declarations:
  - ChemPaperLib.AnalyticalChemistry.Chromatography.vanDeemter_sub_hMin
  - ChemPaperLib.AnalyticalChemistry.Chromatography.hMin_le_vanDeemter
  - ChemPaperLib.AnalyticalChemistry.Chromatography.vanDeemter_ge_hMin
  - ChemPaperLib.AnalyticalChemistry.Chromatography.vanDeemter_eq_hMin_iff
  - ChemPaperLib.AnalyticalChemistry.Chromatography.hMin_pos
  - ChemPaperLib.AnalyticalChemistry.Chromatography.vanDeemter_pos
  - ChemPaperLib.AnalyticalChemistry.Chromatography.hasDerivAt_vanDeemter
  - ChemPaperLib.AnalyticalChemistry.Chromatography.deriv_vanDeemter_uOpt
  - ChemPaperLib.AnalyticalChemistry.Chromatography.hasDerivAt_vanDeemter_deriv
  - ChemPaperLib.AnalyticalChemistry.Chromatography.deriv2_vanDeemter_pos
  - ChemPaperLib.AnalyticalChemistry.Chromatography.strictConvexOn_vanDeemter
  - ChemPaperLib.AnalyticalChemistry.Chromatography.strictAntiOn_vanDeemter_left
  - ChemPaperLib.AnalyticalChemistry.Chromatography.strictMonoOn_vanDeemter_right
  - ChemPaperLib.AnalyticalChemistry.Chromatography.purnellResolution_strictMono_N
  - ChemPaperLib.AnalyticalChemistry.Chromatography.purnellResolution_strictMono_alpha
  - ChemPaperLib.AnalyticalChemistry.Chromatography.purnellResolution_strictMono_k
  - ChemPaperLib.AnalyticalChemistry.Chromatography.resolutionOfVelocity_le_opt
  - ChemPaperLib.AnalyticalChemistry.Chromatography.resolutionOfVelocity_eq_opt_iff
  - ChemPaperLib.AnalyticalChemistry.Chromatography.modelAssumptions_nonempty
```

- **`checks.symbol`**：与 van Deemter 塔板高度方程 `H(u) = A + B/u + C u`（`u_opt = √(B/C)`、`H_min = A + 2√(BC)`）及 Purnell 分离度方程 `R_s = (√N/4)((α - 1)/α)(k/(1 + k))`（`N = L/H`）精确一致：配方法极小值及取等充要条件（`vanDeemter_sub_hMin`、`hMin_le_vanDeemter`、`vanDeemter_ge_hMin`、`vanDeemter_eq_hMin_iff`）、正性、一/二阶导数、严格凸性与左右单调支（`hMin_pos`、`vanDeemter_pos`、`hasDerivAt_vanDeemter`、`deriv_vanDeemter_uOpt`、`hasDerivAt_vanDeemter_deriv`、`deriv2_vanDeemter_pos`、`strictConvexOn_vanDeemter`、`strictAntiOn_vanDeemter_left`、`strictMonoOn_vanDeemter_right`）、Purnell 分离度对 `N, α, k` 的严格单调性、`u_opt` 处唯一最大分离度（`resolutionOfVelocity_le_opt`、`resolutionOfVelocity_eq_opt_iff`）及 `modelAssumptions_nonempty`。
- **`checks.premises`**：极小值与唯一取等需要 `0 < B, C, u`（`A` 任意）；正性另需 `0 ≤ A`；严格凸性仅需 `0 < B, u`；流速分离度最优化消耗 `ModelAssumptions L A B C α k`（`L, B, C, k > 0`、`A ≥ 0`、`α > 1`）。见证：`modelAssumptions_nonempty` 取 `(1, 1, 1, 1, 2, 1)`。反例：`C = 0, B > 0` 在 `u > 0` 上无极小点；`B ≤ 0` 破坏严格凸性；`α = 1` 使分离度恒零；`k ≤ 0` 破坏对 `k` 的单调性。
- **`checks.strength`**：按无量纲流速比 `u/u_opt` 划分，`H(u)` 在 `(0, u_opt]` 严格递减、在 `[u_opt, ∞)` 严格递增，从而在 `u_opt` 处达到唯一全局最大分离度。只要 `B > 0`，导数与严格凸性定理对任意实 `A, C` 均成立。
- **`boundaries`**：限于正流速域 `u > 0`；采用固定系数经验本构式（线性等温线、紧邻高斯峰形、`k` 为后出峰保留因子，不含传质推导或柱过载阈值）；`vanDeemter_ge_hMin` 是 `hMin_le_vanDeemter` 的别名（19 个登记名对应 18 个不同数学命题）。
- **`evidence`**：一手文献：van Deemter, Zuiderweg & Klinkenberg, *Chem. Eng. Sci.* 5 (1956) 271–289；Purnell, *J. Chem. Soc.* (1960) 1268。 `standard_only` 公理档位由仓库 CI 在 `audited_commit`（`9708f5725fdf3bb79ce22c5a1eb7e00e973fd4da`）上认证；双盲语义审稿会话本身为严格只读源码审查，未触发项目重构建。可复现公理复查命令：

```bash
scripts/verify_axioms.sh --profile standard_only ChemPaperLib.AnalyticalChemistry.Chromatography \
  ChemPaperLib.AnalyticalChemistry.Chromatography.vanDeemter_sub_hMin ChemPaperLib.AnalyticalChemistry.Chromatography.hMin_le_vanDeemter ChemPaperLib.AnalyticalChemistry.Chromatography.vanDeemter_ge_hMin \
  ChemPaperLib.AnalyticalChemistry.Chromatography.vanDeemter_eq_hMin_iff ChemPaperLib.AnalyticalChemistry.Chromatography.hMin_pos ChemPaperLib.AnalyticalChemistry.Chromatography.vanDeemter_pos \
  ChemPaperLib.AnalyticalChemistry.Chromatography.hasDerivAt_vanDeemter ChemPaperLib.AnalyticalChemistry.Chromatography.deriv_vanDeemter_uOpt ChemPaperLib.AnalyticalChemistry.Chromatography.hasDerivAt_vanDeemter_deriv \
  ChemPaperLib.AnalyticalChemistry.Chromatography.deriv2_vanDeemter_pos ChemPaperLib.AnalyticalChemistry.Chromatography.strictConvexOn_vanDeemter ChemPaperLib.AnalyticalChemistry.Chromatography.strictAntiOn_vanDeemter_left \
  ChemPaperLib.AnalyticalChemistry.Chromatography.strictMonoOn_vanDeemter_right ChemPaperLib.AnalyticalChemistry.Chromatography.purnellResolution_strictMono_N ChemPaperLib.AnalyticalChemistry.Chromatography.purnellResolution_strictMono_alpha \
  ChemPaperLib.AnalyticalChemistry.Chromatography.purnellResolution_strictMono_k ChemPaperLib.AnalyticalChemistry.Chromatography.resolutionOfVelocity_le_opt ChemPaperLib.AnalyticalChemistry.Chromatography.resolutionOfVelocity_eq_opt_iff \
  ChemPaperLib.AnalyticalChemistry.Chromatography.modelAssumptions_nonempty
```

### SA-M4-W5-HenryLaw-v1

```yaml
record_id: SA-M4-W5-HenryLaw-v1
audit_kind: catalog_entry
entry_id: M4-W5-HenryLaw
module: ChemPaperLib/ChemicalEngineering/HenryLaw.lean
watched_files:
  - ChemPaperLib/ChemicalEngineering/HenryLaw.lean
  - ChemPaperLib/Foundations/Premises.lean
  - ChemPaperLib/Thermodynamics/GibbsDuhem.lean
  - docs/domains.md
  - lake-manifest.json
  - lean-toolchain
audited_commit: 9708f5725fdf3bb79ce22c5a1eb7e00e973fd4da
scope: full_registered_decls
derived_status: current
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_2_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 16
audited_declarations:
  - ChemPaperLib.ChemicalEngineering.HenryLaw.stationary_iff_equal_potentials
  - ChemPaperLib.ChemicalEngineering.HenryLaw.henryConstant_pos
  - ChemPaperLib.ChemicalEngineering.HenryLaw.log_henryConstant
  - ChemPaperLib.ChemicalEngineering.HenryLaw.equilibrium_log_activity_gap
  - ChemPaperLib.ChemicalEngineering.HenryLaw.pressure_eq_henry_mul_activity
  - ChemPaperLib.ChemicalEngineering.HenryLaw.dilute_pressure
  - ChemPaperLib.ChemicalEngineering.HenryLaw.henry_ratio_independent
  - ChemPaperLib.ChemicalEngineering.HenryLaw.dilute_pressure_increasing
  - ChemPaperLib.ChemicalEngineering.HenryLaw.infinite_dilution_limit
  - ChemPaperLib.ChemicalEngineering.HenryLaw.log_henryConstant_hasDerivAt
  - ChemPaperLib.ChemicalEngineering.HenryLaw.log_henryConstant_deriv_of_solution_enthalpy
  - ChemPaperLib.ChemicalEngineering.HenryLaw.distribution_eq_henry_ratio
  - ChemPaperLib.ChemicalEngineering.HenryLaw.distribution_independent
  - ChemPaperLib.ChemicalEngineering.HenryLaw.distribution_eq_exp_transfer
  - ChemPaperLib.ChemicalEngineering.HenryLaw.log_henryConstant_deriv_of_heat_released
  - ChemPaperLib.ChemicalEngineering.HenryLaw.modelAssumptions_nonempty
```

- **`checks.symbol`**：与压强型约定 Henry 定律 `p = H a`（`H = p_ref exp((μ°_liq - μ°_gas)/(RT))`）及两相分配系数精确一致：相间转移变分驻点等价于化学势相等（`stationary_iff_equal_potentials`）、Henry 常数性质（`henryConstant_pos`、`log_henryConstant`、`equilibrium_log_activity_gap`）、活度与理想稀溶液定律（`pressure_eq_henry_mul_activity`、`dilute_pressure`、`henry_ratio_independent`、`dilute_pressure_increasing`、`infinite_dilution_limit`）、两种符号约定的温度导数（`log_henryConstant_hasDerivAt`、溶解焓形式 `-ΔH_sol/(RT²)` 与释放热形式 `+q_rel/(RT²)`）、两液相分配定律（`distribution_eq_henry_ratio`、`distribution_independent`、`distribution_eq_exp_transfer`）及 `modelAssumptions_nonempty`。
- **`checks.premises`**：消耗 `0 < R, T, p_ref, p, a`（或 `x`）与 `Equilibrium`；`infinite_dilution_limit` 要求沿 `0⁺` 有 `γ → 1` 及最终正性与平衡；温度导数要求固定 `p_ref` 下 `G(T), L(T)` 可微及焓定义；`ModelAssumptions` 继承 `ThermalState` 并含 `U` 的可微局部极小与理想气/稀溶液活度恒等式。见证：`modelAssumptions_nonempty` 在 `R = T = p_ref = p = 1, x = 1/2` 处构造带二次项的 `U` 并证其严格局部极小。反例：取常活度系数 `γ = 2` 得 `p/x = 2H ≠ H`（破坏无限稀释极限）；去掉局部极小驻点则切断由 `U` 出发的变分推导；去掉 `p, a, x` 正性破坏 `exp(log u) = u`。
- **`checks.strength`**：由化学势平衡推导 Henry 定律而非直接假设，并显式区分相反符号约定的溶解焓与释放热温度导数。在理想稀溶液（`γ = 1`）之外，`pressure_eq_henry_mul_activity`、`infinite_dilution_limit`、`stationary_iff_equal_potentials` 与 `log_henryConstant_hasDerivAt` 依然成立。
- **`boundaries`**：限于单一非反应溶质在单一理想气体与理想稀溶液间的分配（不含电解质盐析或有限浓度非理想性，未编码浓度/压强阈值）；分配比须两液相共用气相参考态、压强与温度；`p_ref` 为任意正参考压，故 `H` 依赖参考态；`stationary_iff_equal_potentials` 仅为导数坐标等价（从可微局部极小推导出 `p = H x` 的完整桥梁位于源码中未登记的 `modelAssumptions_bridge`）。
- **`evidence`**：一手文献：Seader, Henley & Roper, *Separation Process Principles*, 第 3 版, 第 2 章；IUPAC Gold Book H02783。 `standard_only` 公理档位由仓库 CI 在 `audited_commit`（`9708f5725fdf3bb79ce22c5a1eb7e00e973fd4da`）上认证；双盲语义审稿会话本身为严格只读源码审查，未触发项目重构建。可复现公理复查命令：

```bash
scripts/verify_axioms.sh --profile standard_only ChemPaperLib.ChemicalEngineering.HenryLaw \
  ChemPaperLib.ChemicalEngineering.HenryLaw.stationary_iff_equal_potentials ChemPaperLib.ChemicalEngineering.HenryLaw.henryConstant_pos ChemPaperLib.ChemicalEngineering.HenryLaw.log_henryConstant \
  ChemPaperLib.ChemicalEngineering.HenryLaw.equilibrium_log_activity_gap ChemPaperLib.ChemicalEngineering.HenryLaw.pressure_eq_henry_mul_activity ChemPaperLib.ChemicalEngineering.HenryLaw.dilute_pressure \
  ChemPaperLib.ChemicalEngineering.HenryLaw.henry_ratio_independent ChemPaperLib.ChemicalEngineering.HenryLaw.dilute_pressure_increasing ChemPaperLib.ChemicalEngineering.HenryLaw.infinite_dilution_limit \
  ChemPaperLib.ChemicalEngineering.HenryLaw.log_henryConstant_hasDerivAt ChemPaperLib.ChemicalEngineering.HenryLaw.log_henryConstant_deriv_of_solution_enthalpy ChemPaperLib.ChemicalEngineering.HenryLaw.distribution_eq_henry_ratio \
  ChemPaperLib.ChemicalEngineering.HenryLaw.distribution_independent ChemPaperLib.ChemicalEngineering.HenryLaw.distribution_eq_exp_transfer ChemPaperLib.ChemicalEngineering.HenryLaw.log_henryConstant_deriv_of_heat_released \
  ChemPaperLib.ChemicalEngineering.HenryLaw.modelAssumptions_nonempty
```

## 追加的 v2 复审与刷新记录（77c4469c）

以下 5 条独立双盲 `v2` 记录均锚定于 `audited_commit: 77c4469cf3285981e6071408a87be529886de6ec`（差异基准 `9708f5725fdf3bb79ce22c5a1eb7e00e973fd4da`）。五条目的 Lean 源码及其仓内直接导入的定义文件在 `9708f572` 与 `77c4469c` 之间逐字节一致；全部 84 条已登记声明（83 条定理 + 1 条别名 `vanDeemter_ge_hMin`）与 `formalization.yaml` 精确一致且零 `sorry`、`axiom`、`native_decide`、`unsafe`、`opaque` 或 `implemented_by`；五条目在目录与域文档中的唯一改动为 PR #66 对 `M4-W1-SpinHalf` 标题与中英文域摘要行的更正。

> **`v2` 记录的 `watched_files` 策略说明**：本批 `v2` 记录刻意不再将全局 `docs/domains.md` 列入 `watched_files`（正是英文 `docs/domains.md` 触发了四条 `v1` 记录失效；`docs/zh-CN/domains.md` 本未列入 `v1` 监听清单）。`docs/domains.md` 作为全仓汇总表，其他无关条目的增改曾导致未改动的 `v1` 记录产生误报失效；声明集合漂移仍由 `audited_declarations` 与 `formalization.yaml`（`verified_declarations`）的逐项比对把关，标题、摘要与域表计数准确性由 PR 审查核验——同时明示剩余取舍：仅修改本条目的标题、摘要或域表计数不会触发当前两条 `stale` 判定规则。

### SA-M4-W1-SpinHalf-v2

```yaml
record_id: SA-M4-W1-SpinHalf-v2
audit_kind: catalog_entry
entry_id: M4-W1-SpinHalf
module: ChemPaperLib/QuantumChemistry/SpinHalf.lean
watched_files:
  - ChemPaperLib/QuantumChemistry/SpinHalf.lean
  - lake-manifest.json
  - lean-toolchain
audited_commit: 77c4469cf3285981e6071408a87be529886de6ec
scope: full_registered_decls
derived_status: current
supersedes: SA-M4-W1-SpinHalf-v1
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_2_astra: verified_faithful
verdict: verified_faithful
audited_declarations_count: 16
audited_declarations:
  - ChemPaperLib.QuantumChemistry.SpinHalf.pauli_isHermitian
  - ChemPaperLib.QuantumChemistry.SpinHalf.pauli_trace_zero
  - ChemPaperLib.QuantumChemistry.SpinHalf.pauli_sq
  - ChemPaperLib.QuantumChemistry.SpinHalf.pauli_anticommute
  - ChemPaperLib.QuantumChemistry.SpinHalf.pauli_cyclic_commutator
  - ChemPaperLib.QuantumChemistry.SpinHalf.spin_state_dimension
  - ChemPaperLib.QuantumChemistry.SpinHalf.sigma1_eigen_pair
  - ChemPaperLib.QuantumChemistry.SpinHalf.sigma2_eigen_pair
  - ChemPaperLib.QuantumChemistry.SpinHalf.sigma3_eigen_pair
  - ChemPaperLib.QuantumChemistry.SpinHalf.pauli_eigenvalue_sq
  - ChemPaperLib.QuantumChemistry.SpinHalf.spin_half_spectrum
  - ChemPaperLib.QuantumChemistry.SpinHalf.blochVector_dot_self
  - ChemPaperLib.QuantumChemistry.SpinHalf.bloch_sphere_surjective
  - ChemPaperLib.QuantumChemistry.SpinHalf.blochVector_third_eq_population_difference
  - ChemPaperLib.QuantumChemistry.SpinHalf.bloch_orthogonal_iff_antipodal
  - ChemPaperLib.QuantumChemistry.SpinHalf.modelAssumptions_nonempty
```

- **`checks.symbol`**：16 条已登记 FQN 均在 `ChemPaperLib.QuantumChemistry.SpinHalf` 中唯一定位，零 `sorry`/`axiom`/`native_decide`。修订后的目录标题（`Pauli spin-half algebra, coordinate-axis spectra, and Bloch sphere surjection`）与中英文 `docs/domains.md` / `docs/zh-CN/domains.md` 摘要行现已准确反映 Lean 实际证明内容：`pauli_isHermitian`、`pauli_trace_zero`、`pauli_sq`、`pauli_anticommute`、`pauli_cyclic_commutator`（结构常数 `2i`）与 `spin_state_dimension` 刻画 Pauli 自旋半代数；`spin_half_spectrum`（对 `k : Fin 3` 量化，`spinOp k = ½ • pauli k`）结合 `sigma1/2/3_eigen_pair` 与 `pauli_eigenvalue_sq`（`μ² = 1`）给出三坐标轴上的 `±1/2` 特征谱；`blochVector_dot_self`、`bloch_sphere_surjective`（对单位球面 `S²` 含南北极的任意点构造归一化原像）、`blochVector_third_eq_population_difference` 与 `bloch_orthogonal_iff_antipodal` 给出 Bloch 球面满射与几何关系。源码中另有两条未列入 16 项登记表的公开辅助定理：`overlap_normSq_eq_bloch`（支撑 `blochVector_dot_self` 与 `bloch_orthogonal_iff_antipodal` 的解析核心）与 `modelAssumptions_bridge`。
- **`checks.premises`**：三组 Pauli 矩阵定义在 `ℂ²` 上，`k : Fin 3`、`S_k = σ_k / 2`（`ℏ = 1`）；Pauli 代数与坐标轴谱结论不要求态归一化。Bloch 球面结论消费原始归一化旋量上的纯态谓词 `IsPureState ψ := ∑ |ψ_i|² = 1`（未按全局相位取商）。`modelAssumptions_nonempty` 以 `ψ = (1, 0)` 见证非空。实质前提：`pauli_anticommute` 依赖 `k ≠ l`；`bloch_sphere_surjective` 依赖 `u₀² + u₁² + u₂² = 1`（`u = 0` 无纯态原像）；`bloch_orthogonal_iff_antipodal` 要求两个参数均为纯态（`(1, 0)` 与 `(0, 2)` 破坏等价性）。
- **`checks.strength`**：精确的有限维代数与几何恒等式，无数值参数窗口。`v1` 的两处目录措辞问题均已在 `77c4469c` 消除：目录标题与双语域表均止步于三坐标轴谱（`Fin 3`）和 Bloch 球面满射（`bloch_sphere_surjective`），从而解除 `v1` 的 `needs_revision` 标记。
- **`boundaries`**：仅限二维归一化纯态旋量（不含混态 `‖b‖ < 1`、退相干、轨道或相对论自由度）；采用 `ℏ = 1`；量化范围仅限三个笛卡尔坐标轴 `Fin 3`（不含任意单位方向 `n̂ ∈ S²` 的 `n̂ · σ`）；未对 `U(1)` 全局相位取商——例如 `(1, 0)` 与 `(-1, 0)` 均映至北极 `(0, 0, 1)`——亦不宣称双射；`overlap_normSq_eq_bloch` 与 `modelAssumptions_bridge` 在源码中公开但未登记。
- **`evidence`**：一手文献：Pauli (1927)；Bloch (1946)；Preskill, *Ph219 Lecture Notes*, 第 2 章 §§2.2–2.3；Nielsen & Chuang。Lean 源码在 `9708f572` 与 `77c4469c` 间逐字节一致；`standard_only` 公理档位由仓库 CI 在 `audited_commit`（`77c4469cf3285981e6071408a87be529886de6ec`）上认证，双盲 `v2` 复审会话为严格只读审查、未触发重构建。可复现公理复查命令：

```bash
scripts/verify_axioms.sh --profile standard_only ChemPaperLib.QuantumChemistry.SpinHalf \
  ChemPaperLib.QuantumChemistry.SpinHalf.pauli_isHermitian ChemPaperLib.QuantumChemistry.SpinHalf.pauli_trace_zero ChemPaperLib.QuantumChemistry.SpinHalf.pauli_sq \
  ChemPaperLib.QuantumChemistry.SpinHalf.pauli_anticommute ChemPaperLib.QuantumChemistry.SpinHalf.pauli_cyclic_commutator ChemPaperLib.QuantumChemistry.SpinHalf.spin_state_dimension \
  ChemPaperLib.QuantumChemistry.SpinHalf.sigma1_eigen_pair ChemPaperLib.QuantumChemistry.SpinHalf.sigma2_eigen_pair ChemPaperLib.QuantumChemistry.SpinHalf.sigma3_eigen_pair \
  ChemPaperLib.QuantumChemistry.SpinHalf.pauli_eigenvalue_sq ChemPaperLib.QuantumChemistry.SpinHalf.spin_half_spectrum ChemPaperLib.QuantumChemistry.SpinHalf.blochVector_dot_self \
  ChemPaperLib.QuantumChemistry.SpinHalf.bloch_sphere_surjective ChemPaperLib.QuantumChemistry.SpinHalf.blochVector_third_eq_population_difference ChemPaperLib.QuantumChemistry.SpinHalf.bloch_orthogonal_iff_antipodal \
  ChemPaperLib.QuantumChemistry.SpinHalf.modelAssumptions_nonempty
```

### SA-M2-GibbsPhaseRule-v2

```yaml
record_id: SA-M2-GibbsPhaseRule-v2
audit_kind: catalog_entry
entry_id: M2-GibbsPhaseRule
module: ChemPaperLib/Thermodynamics/GibbsPhaseRule.lean
watched_files:
  - ChemPaperLib/Thermodynamics/GibbsPhaseRule.lean
  - ChemPaperLib/Thermodynamics/GibbsDuhem.lean
  - ChemPaperLib/Foundations/Stoichiometry.lean
  - lake-manifest.json
  - lean-toolchain
audited_commit: 77c4469cf3285981e6071408a87be529886de6ec
scope: full_registered_decls
derived_status: current
supersedes: SA-M2-GibbsPhaseRule-v1
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_2_astra: verified_faithful
verdict: verified_faithful
audited_declarations_count: 17
audited_declarations:
  - ChemPaperLib.Thermodynamics.GibbsPhaseRule.finrank_state
  - ChemPaperLib.Thermodynamics.GibbsPhaseRule.affinityResidual_apply
  - ChemPaperLib.Thermodynamics.GibbsPhaseRule.jointResidual_eq_zero_iff
  - ChemPaperLib.Thermodynamics.GibbsPhaseRule.gibbsDuhemPhaseDeriv_apply
  - ChemPaperLib.Thermodynamics.GibbsPhaseRule.finrank_affinitySpace
  - ChemPaperLib.Thermodynamics.GibbsPhaseRule.jointResidual_hasStrictFDerivAt
  - ChemPaperLib.Thermodynamics.GibbsPhaseRule.finrank_jointResidual_codomain
  - ChemPaperLib.Thermodynamics.GibbsPhaseRule.exists_local_coexistence_parametrization
  - ChemPaperLib.Thermodynamics.GibbsPhaseRule.gibbs_phase_rule_add
  - ChemPaperLib.Thermodynamics.GibbsPhaseRule.gibbs_phase_rule_components
  - ChemPaperLib.Thermodynamics.GibbsPhaseRule.gibbs_phase_rule_nonreactive
  - ChemPaperLib.Thermodynamics.GibbsPhaseRule.gibbs_phase_rule_triple_point
  - ChemPaperLib.Thermodynamics.GibbsPhaseRule.gibbs_phase_rule_add_int
  - ChemPaperLib.Thermodynamics.GibbsPhaseRule.gibbs_phase_rule_components_int
  - ChemPaperLib.Thermodynamics.GibbsPhaseRule.gibbs_phase_rule_nonreactive_int
  - ChemPaperLib.Thermodynamics.GibbsPhaseRule.gibbs_phase_rule_triple_point_int
  - ChemPaperLib.Thermodynamics.GibbsPhaseRule.gibbs_phase_rule_gibbsDuhem_int
```

- **`checks.symbol`**：17 条已登记 FQN 均在 `ChemPaperLib.Thermodynamics.GibbsPhaseRule` 中唯一定位（源码无登记表外的公开定理），零 `sorry`/`axiom`/`native_decide`。`finrank_state` 给出 `State ι = ℝ × ℝ × (ι → ℝ)` 的维数 `|ι| + 2`；`AffinitySpace S := range Sᵀ.mulVecLin` 给出 `finrank_affinitySpace = S.rank`（`r`），`finrank_jointResidual_codomain = P + rank S`。由秩–零化度定理得到无截断反应相律 `F + P + r = N + 2`（`gibbs_phase_rule_add`）、组分形式 `F = (C + 2) - P`（`C = |ι| - rank S`，`gibbs_phase_rule_components`）、无反应形式 `F = N - P + 2`（`gibbs_phase_rule_nonreactive`）及单独立组分三相点 `F = 0`（`gibbs_phase_rule_triple_point`）。`exists_local_coexistence_parametrization` 应用严格隐函数定理，在切核开邻域与附近共存零集间建立 `BijOn` 且零点严格导数为切核包含映射，并配以 `jointResidual_hasStrictFDerivAt`、`jointResidual_eq_zero_iff`、`affinityResidual_apply`、`gibbsDuhemPhaseDeriv_apply` 及 5 条整数化学计量 `*_int` 特化。
- **`checks.premises`**：有限指标 `ι`、`Phase`、`R`；代数计数依赖联合导数满射 `hsurj : Surjective (jointDeriv DΦ S)`（正则性前提实质起作用：无反应且相残差恒零时核维数为 `|ι| + 2`，临界点处 `F = C - P + 2` 失效）；局部参数化另需 `HasStrictFDerivAt Φ DΦ z₀` 与 `jointResidual Φ S z₀ = 0`。直接导入定义语义匹配：`GibbsDuhem.lean` 提供 `State` 与 `intensiveResidual`（`S dT - V dp + ∑ n_i dμ_i`），`Stoichiometry.lean` 提供 `StoichMatrix` 与 `castReal`。
- **`checks.strength`**：由秩–零化度定理与严格隐函数定理（Mathlib `implicitToOpenPartialHomeomorph`）推导而非假设。无截断加法形式与 `ℕ` 减法组分形式均已登记，目录标题及中英文域摘要中的各项均有对应已登记定理。
- **`boundaries`**：仅限于正则局部共存点，不含全局相存在性、全局相图、全局唯一性或奇异/临界点维数分析；三相点不变性指自由度 `F = 0`，不包含具体物质存在三相点的证明；`Phase` 与 `R` 为抽象有限指标类型、`S` 为抽象矩阵；`gibbs_phase_rule_components` 采用自然数减法（若 `P > C + 2` 会截断至 `0`，避免截断应引用 `gibbs_phase_rule_add`）；Gibbs–Duhem 行编码固定广延相态 `x` 处的强度量增量，而非特定物态方程。
- **`evidence`**：一手文献：IUPAC Gold Book，*phase rule*（P04533），`F = C - P + 2`；标准秩–零化度与隐函数定理。本模块、直接依赖（`GibbsDuhem.lean`、`Stoichiometry.lean`）、目录条目及双语域行在 `9708f572` 与 `77c4469c` 间均无变动；`standard_only` 公理档位由仓库 CI 在 `audited_commit`（`77c4469cf3285981e6071408a87be529886de6ec`）上认证，双盲 `v2` 复审会话为严格只读审查、未触发重构建。可复现公理复查命令：

```bash
scripts/verify_axioms.sh --profile standard_only ChemPaperLib.Thermodynamics.GibbsPhaseRule \
  ChemPaperLib.Thermodynamics.GibbsPhaseRule.finrank_state ChemPaperLib.Thermodynamics.GibbsPhaseRule.affinityResidual_apply ChemPaperLib.Thermodynamics.GibbsPhaseRule.jointResidual_eq_zero_iff \
  ChemPaperLib.Thermodynamics.GibbsPhaseRule.gibbsDuhemPhaseDeriv_apply ChemPaperLib.Thermodynamics.GibbsPhaseRule.finrank_affinitySpace ChemPaperLib.Thermodynamics.GibbsPhaseRule.jointResidual_hasStrictFDerivAt \
  ChemPaperLib.Thermodynamics.GibbsPhaseRule.finrank_jointResidual_codomain ChemPaperLib.Thermodynamics.GibbsPhaseRule.exists_local_coexistence_parametrization ChemPaperLib.Thermodynamics.GibbsPhaseRule.gibbs_phase_rule_add \
  ChemPaperLib.Thermodynamics.GibbsPhaseRule.gibbs_phase_rule_components ChemPaperLib.Thermodynamics.GibbsPhaseRule.gibbs_phase_rule_nonreactive ChemPaperLib.Thermodynamics.GibbsPhaseRule.gibbs_phase_rule_triple_point \
  ChemPaperLib.Thermodynamics.GibbsPhaseRule.gibbs_phase_rule_add_int ChemPaperLib.Thermodynamics.GibbsPhaseRule.gibbs_phase_rule_components_int ChemPaperLib.Thermodynamics.GibbsPhaseRule.gibbs_phase_rule_nonreactive_int \
  ChemPaperLib.Thermodynamics.GibbsPhaseRule.gibbs_phase_rule_triple_point_int ChemPaperLib.Thermodynamics.GibbsPhaseRule.gibbs_phase_rule_gibbsDuhem_int
```

### SA-M4-W2-HammettEquation-v2

```yaml
record_id: SA-M4-W2-HammettEquation-v2
audit_kind: catalog_entry
entry_id: M4-W2-HammettEquation
module: ChemPaperLib/OrganicAndInorganic/HammettEquation.lean
watched_files:
  - ChemPaperLib/OrganicAndInorganic/HammettEquation.lean
  - ChemPaperLib/Foundations/Premises.lean
  - lake-manifest.json
  - lean-toolchain
audited_commit: 77c4469cf3285981e6071408a87be529886de6ec
scope: full_registered_decls
derived_status: current
supersedes: SA-M4-W2-HammettEquation-v1
auditors:
  claude_opus_5_5: verified_with_caveats
  gpt_6_2_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 16
audited_declarations:
  - ChemPaperLib.OrganicAndInorganic.HammettEquation.log10_exp
  - ChemPaperLib.OrganicAndInorganic.HammettEquation.rateRatio_pos
  - ChemPaperLib.OrganicAndInorganic.HammettEquation.rateRatio_zero
  - ChemPaperLib.OrganicAndInorganic.HammettEquation.hammett_relation
  - ChemPaperLib.OrganicAndInorganic.HammettEquation.hammett_relation_of_rates
  - ChemPaperLib.OrganicAndInorganic.HammettEquation.hammett_iff_freeEnergy
  - ChemPaperLib.OrganicAndInorganic.HammettEquation.barrier_lowered_iff
  - ChemPaperLib.OrganicAndInorganic.HammettEquation.sigmaFromRatio_mul
  - ChemPaperLib.OrganicAndInorganic.HammettEquation.sigmaFromRatio_one
  - ChemPaperLib.OrganicAndInorganic.HammettEquation.sigmaFromRatio_pos_iff
  - ChemPaperLib.OrganicAndInorganic.HammettEquation.sigmaFromRatio_swap
  - ChemPaperLib.OrganicAndInorganic.HammettEquation.sigmaFromRatio_neg_iff
  - ChemPaperLib.OrganicAndInorganic.HammettEquation.rateRatio_strictMono
  - ChemPaperLib.OrganicAndInorganic.HammettEquation.rateRatio_strictAnti
  - ChemPaperLib.OrganicAndInorganic.HammettEquation.rateRatio_add
  - ChemPaperLib.OrganicAndInorganic.HammettEquation.modelAssumptions_nonempty
```

- **`checks.symbol`**：16 条已登记 FQN 均在 `ChemPaperLib.OrganicAndInorganic.HammettEquation` 中唯一定位，零 `sorry`/`axiom`/`native_decide`。`rateRatio ρ σ := exp(ln 10 · ρ σ)` 编码本构关联；`log10_exp` 与 `hammett_relation` 给出 `log₁₀(rateRatio ρ σ) = ρ σ`，`hammett_relation_of_rates` 在显式前提 `k_X = k_H · rateRatio ρ σ` 下将其转移至正速率。`hammett_iff_freeEnergy` 对正 `R, T, k_X, k_H` 证明 `log₁₀(k_X/k_H) = ρ σ` 与 `freeEnergyDifference R T k_X k_H = -(ln 10) R T ρ σ` 的等价性，`barrier_lowered_iff` 给出 `ΔG‡ < 0 ↔ 0 < ρ σ`。`sigmaFromRatio_*`（`mul`、`one`、`pos_iff`、`swap`、`neg_iff`）及 `rateRatio_strictMono`/`_strictAnti`/`_add` 均准确成立。源码中另有公开定理 `modelAssumptions_bridge`，未列入 16 条已登记声明。
- **`checks.premises`**：定理签名中显式列出正性前提 `0 < R, T`（经由 `Premises.lean` 的 `ThermalState`）与 `0 < k_X, k_H, K_X, K_H`（`hammett_iff_freeEnergy` 将 `0 < R, T, k_X, k_H` 作为定义域正性前提，并直接围绕两侧共用的 `Real.log (k_X / k_H)` 做代数等价变换）；`ModelAssumptions` 继承 `ThermalState` 并补充 `ρ, σ, Kref, Kref_pos`，由 `modelAssumptions_nonempty` 在 `(ρ, σ, R, T, Kref) = (1, 0, 1, 1, 1)` 见证非空。在 `hammett_relation_of_rates` 中去掉 `hxr` 会允许不服从该定律的正速率。
- **`checks.strength`**（附注）：`log₁₀ k` 对 `σ` 的线性关系是**本构定义而非机理推导**（`rateRatio` 定义为 `exp(ln 10 · ρ σ)`），故将其用于实测速率须显式引入模型假设 `hxr`。实质数学内容在于自由能差等价式（其本身不推出任一侧在实测数据上成立）、能垒降低符号判据、参考平衡 `σ` 代数性质及单调性。两位独立审计方一致给出 `verified_with_caveats`，与已披露的 `ModelAssumptions` 及标题相符。
- **`boundaries`**：限于同一机理、同一溶剂与同一温度下的单一反应系列；`ρ` 与 `σ` 为输入实数，未从电子结构或苯甲酸电离表推导；不含空间位阻或穿空间效应，亦无 `|ρσ|` 截断；`rateRatio_add` 为模型内指数乘法恒等式而非多取代实测可加性；`deltaG` 作为活化能垒差属建模解释，`ρ' = -(ln 10) R T ρ` 仅见于注释散文；`modelAssumptions_bridge` 公开但未登记。
- **`evidence`**：一手文献：Hammett, *J. Am. Chem. Soc.* 59 (1937) 96–103；IUPAC Gold Book H02732。本模块、`Premises.lean`、目录条目及双语域行在 `9708f572` 与 `77c4469c` 间均无变动；`standard_only` 公理档位由仓库 CI 在 `audited_commit`（`77c4469cf3285981e6071408a87be529886de6ec`）上认证，双盲 `v2` 复审会话为严格只读审查、未触发重构建。可复现公理复查命令：

```bash
scripts/verify_axioms.sh --profile standard_only ChemPaperLib.OrganicAndInorganic.HammettEquation \
  ChemPaperLib.OrganicAndInorganic.HammettEquation.log10_exp ChemPaperLib.OrganicAndInorganic.HammettEquation.rateRatio_pos ChemPaperLib.OrganicAndInorganic.HammettEquation.rateRatio_zero \
  ChemPaperLib.OrganicAndInorganic.HammettEquation.hammett_relation ChemPaperLib.OrganicAndInorganic.HammettEquation.hammett_relation_of_rates ChemPaperLib.OrganicAndInorganic.HammettEquation.hammett_iff_freeEnergy \
  ChemPaperLib.OrganicAndInorganic.HammettEquation.barrier_lowered_iff ChemPaperLib.OrganicAndInorganic.HammettEquation.sigmaFromRatio_mul ChemPaperLib.OrganicAndInorganic.HammettEquation.sigmaFromRatio_one \
  ChemPaperLib.OrganicAndInorganic.HammettEquation.sigmaFromRatio_pos_iff ChemPaperLib.OrganicAndInorganic.HammettEquation.sigmaFromRatio_swap ChemPaperLib.OrganicAndInorganic.HammettEquation.sigmaFromRatio_neg_iff \
  ChemPaperLib.OrganicAndInorganic.HammettEquation.rateRatio_strictMono ChemPaperLib.OrganicAndInorganic.HammettEquation.rateRatio_strictAnti ChemPaperLib.OrganicAndInorganic.HammettEquation.rateRatio_add \
  ChemPaperLib.OrganicAndInorganic.HammettEquation.modelAssumptions_nonempty
```

### SA-M3-Chromatography-v2

```yaml
record_id: SA-M3-Chromatography-v2
audit_kind: catalog_entry
entry_id: M3-Chromatography
module: ChemPaperLib/AnalyticalChemistry/Chromatography.lean
watched_files:
  - ChemPaperLib/AnalyticalChemistry/Chromatography.lean
  - lake-manifest.json
  - lean-toolchain
audited_commit: 77c4469cf3285981e6071408a87be529886de6ec
scope: full_registered_decls
derived_status: current
supersedes: SA-M3-Chromatography-v1
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_2_astra: verified_faithful
verdict: verified_faithful
audited_declarations_count: 19
audited_declarations:
  - ChemPaperLib.AnalyticalChemistry.Chromatography.vanDeemter_sub_hMin
  - ChemPaperLib.AnalyticalChemistry.Chromatography.hMin_le_vanDeemter
  - ChemPaperLib.AnalyticalChemistry.Chromatography.vanDeemter_ge_hMin
  - ChemPaperLib.AnalyticalChemistry.Chromatography.vanDeemter_eq_hMin_iff
  - ChemPaperLib.AnalyticalChemistry.Chromatography.hMin_pos
  - ChemPaperLib.AnalyticalChemistry.Chromatography.vanDeemter_pos
  - ChemPaperLib.AnalyticalChemistry.Chromatography.hasDerivAt_vanDeemter
  - ChemPaperLib.AnalyticalChemistry.Chromatography.deriv_vanDeemter_uOpt
  - ChemPaperLib.AnalyticalChemistry.Chromatography.hasDerivAt_vanDeemter_deriv
  - ChemPaperLib.AnalyticalChemistry.Chromatography.deriv2_vanDeemter_pos
  - ChemPaperLib.AnalyticalChemistry.Chromatography.strictConvexOn_vanDeemter
  - ChemPaperLib.AnalyticalChemistry.Chromatography.strictAntiOn_vanDeemter_left
  - ChemPaperLib.AnalyticalChemistry.Chromatography.strictMonoOn_vanDeemter_right
  - ChemPaperLib.AnalyticalChemistry.Chromatography.purnellResolution_strictMono_N
  - ChemPaperLib.AnalyticalChemistry.Chromatography.purnellResolution_strictMono_alpha
  - ChemPaperLib.AnalyticalChemistry.Chromatography.purnellResolution_strictMono_k
  - ChemPaperLib.AnalyticalChemistry.Chromatography.resolutionOfVelocity_le_opt
  - ChemPaperLib.AnalyticalChemistry.Chromatography.resolutionOfVelocity_eq_opt_iff
  - ChemPaperLib.AnalyticalChemistry.Chromatography.modelAssumptions_nonempty
```

- **`checks.symbol`**：19 条已登记 FQN 均在 `ChemPaperLib.AnalyticalChemistry.Chromatography` 中唯一定位，零 `sorry`/`axiom`/`native_decide`。`vanDeemter A B C u = A + B/u + C u`、`uOpt = √(B/C)`、`hMin = A + 2√(BC)`、`plateNumber L H = L/H` 与 `purnellResolution N α k = (√N/4)((α - 1)/α)(k/(1 + k))` 均与文献一致。`vanDeemter_sub_hMin` 配方为 `(√(B/u) - √(Cu))²`，导出 `hMin_le_vanDeemter`、`vanDeemter_ge_hMin`（`hMin_le_vanDeemter` 的 `alias`）、`vanDeemter_eq_hMin_iff`（`↔ u = uOpt`）、正性、一/二阶导数（`2B/u³ > 0`）、严格凸性与左右单调支；`purnellResolution_strictMono_*` 与 `resolutionOfVelocity_le_opt`/`_eq_opt_iff` 将唯一最小塔板高度转化为 `uOpt` 处的唯一最大分离度。
- **`checks.premises`**：极小值与取等需要 `0 < B, C, u`（`A` 自由）；`hMin_pos` 与 `vanDeemter_pos` 另需 `0 ≤ A`；`strictConvexOn_vanDeemter` 仅需 `0 < B`；流速分离度优化定理消耗 `ModelAssumptions L A B C α k`（`L, B, C, k > 0`、`A ≥ 0`、`α > 1`），由 `modelAssumptions_nonempty` 见证非空。反例：`C = 0` 使正域极小点消失；`B ≤ 0` 破坏严格凸性；`α = 1` 使分离度恒零。
- **`checks.strength`**：正速度域 `u > 0` 上的精确实分析命题，无数值流速截断；在 `B > 0`、`u > 0` 下二阶导数 `2B/u³` 处处严格为正（全正速度域严格凸），无量纲比值 `u / uOpt` 划分塔板高度的严格递减区间（`0 < u < uOpt`）与严格递增区间（`u > uOpt`）。
- **`boundaries`**：固定柱长、常量本构系数 `A, B, C`、选择性 `α` 与后出峰保留因子 `k`（线性等温线、紧邻高斯峰形，不含传质推导、系数随速度变化或柱过载）；`vanDeemter_ge_hMin` 为 `hMin_le_vanDeemter` 的 `alias`，因此 19 个已登记名称对应 18 个不同命题，计数时不应将别名视为独立定理。
- **`evidence`**：一手文献：van Deemter, Zuiderweg & Klinkenberg, *Chem. Eng. Sci.* 5 (1956) 271–289；Purnell, *J. Chem. Soc.* (1960) 1268。本模块、目录条目及双语域行在 `9708f572` 与 `77c4469c` 间均无变动；`standard_only` 公理档位由仓库 CI 在 `audited_commit`（`77c4469cf3285981e6071408a87be529886de6ec`）上认证，双盲 `v2` 复审会话为严格只读审查、未触发重构建。可复现公理复查命令：

```bash
scripts/verify_axioms.sh --profile standard_only ChemPaperLib.AnalyticalChemistry.Chromatography \
  ChemPaperLib.AnalyticalChemistry.Chromatography.vanDeemter_sub_hMin ChemPaperLib.AnalyticalChemistry.Chromatography.hMin_le_vanDeemter ChemPaperLib.AnalyticalChemistry.Chromatography.vanDeemter_ge_hMin \
  ChemPaperLib.AnalyticalChemistry.Chromatography.vanDeemter_eq_hMin_iff ChemPaperLib.AnalyticalChemistry.Chromatography.hMin_pos ChemPaperLib.AnalyticalChemistry.Chromatography.vanDeemter_pos \
  ChemPaperLib.AnalyticalChemistry.Chromatography.hasDerivAt_vanDeemter ChemPaperLib.AnalyticalChemistry.Chromatography.deriv_vanDeemter_uOpt ChemPaperLib.AnalyticalChemistry.Chromatography.hasDerivAt_vanDeemter_deriv \
  ChemPaperLib.AnalyticalChemistry.Chromatography.deriv2_vanDeemter_pos ChemPaperLib.AnalyticalChemistry.Chromatography.strictConvexOn_vanDeemter ChemPaperLib.AnalyticalChemistry.Chromatography.strictAntiOn_vanDeemter_left \
  ChemPaperLib.AnalyticalChemistry.Chromatography.strictMonoOn_vanDeemter_right ChemPaperLib.AnalyticalChemistry.Chromatography.purnellResolution_strictMono_N ChemPaperLib.AnalyticalChemistry.Chromatography.purnellResolution_strictMono_alpha \
  ChemPaperLib.AnalyticalChemistry.Chromatography.purnellResolution_strictMono_k ChemPaperLib.AnalyticalChemistry.Chromatography.resolutionOfVelocity_le_opt ChemPaperLib.AnalyticalChemistry.Chromatography.resolutionOfVelocity_eq_opt_iff \
  ChemPaperLib.AnalyticalChemistry.Chromatography.modelAssumptions_nonempty
```

### SA-M4-W5-HenryLaw-v2

```yaml
record_id: SA-M4-W5-HenryLaw-v2
audit_kind: catalog_entry
entry_id: M4-W5-HenryLaw
module: ChemPaperLib/ChemicalEngineering/HenryLaw.lean
watched_files:
  - ChemPaperLib/ChemicalEngineering/HenryLaw.lean
  - ChemPaperLib/Foundations/Premises.lean
  - ChemPaperLib/Thermodynamics/GibbsDuhem.lean
  - lake-manifest.json
  - lean-toolchain
audited_commit: 77c4469cf3285981e6071408a87be529886de6ec
scope: full_registered_decls
derived_status: current
supersedes: SA-M4-W5-HenryLaw-v1
auditors:
  claude_opus_5_5: verified_with_caveats
  gpt_6_2_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 16
audited_declarations:
  - ChemPaperLib.ChemicalEngineering.HenryLaw.stationary_iff_equal_potentials
  - ChemPaperLib.ChemicalEngineering.HenryLaw.henryConstant_pos
  - ChemPaperLib.ChemicalEngineering.HenryLaw.log_henryConstant
  - ChemPaperLib.ChemicalEngineering.HenryLaw.equilibrium_log_activity_gap
  - ChemPaperLib.ChemicalEngineering.HenryLaw.pressure_eq_henry_mul_activity
  - ChemPaperLib.ChemicalEngineering.HenryLaw.dilute_pressure
  - ChemPaperLib.ChemicalEngineering.HenryLaw.henry_ratio_independent
  - ChemPaperLib.ChemicalEngineering.HenryLaw.dilute_pressure_increasing
  - ChemPaperLib.ChemicalEngineering.HenryLaw.infinite_dilution_limit
  - ChemPaperLib.ChemicalEngineering.HenryLaw.log_henryConstant_hasDerivAt
  - ChemPaperLib.ChemicalEngineering.HenryLaw.log_henryConstant_deriv_of_solution_enthalpy
  - ChemPaperLib.ChemicalEngineering.HenryLaw.distribution_eq_henry_ratio
  - ChemPaperLib.ChemicalEngineering.HenryLaw.distribution_independent
  - ChemPaperLib.ChemicalEngineering.HenryLaw.distribution_eq_exp_transfer
  - ChemPaperLib.ChemicalEngineering.HenryLaw.log_henryConstant_deriv_of_heat_released
  - ChemPaperLib.ChemicalEngineering.HenryLaw.modelAssumptions_nonempty
```

- **`checks.symbol`**：16 条已登记 FQN 均在 `ChemPaperLib.ChemicalEngineering.HenryLaw` 中唯一定位，零 `sorry`/`axiom`/`native_decide`。化学势 `μ° + RT ln a` 与理想气体活度 `p/pRef` 导出 `henryConstant R T pRef μ°_gas μ°_liq = pRef · exp((μ°_liq - μ°_gas)/(RT))`；`pressure_eq_henry_mul_activity` 推出 `p = H · a`，`dilute_pressure` 特化 `a = x`。`henryConstant_pos`、`log_henryConstant`、`equilibrium_log_activity_gap`、`henry_ratio_independent`、`dilute_pressure_increasing`、`infinite_dilution_limit`（`x → 0⁺` 时 `γ(x) → 1`［允许从 `1` 的任一侧趋近］⟹ `p(x)/x → H`）及两液相分配（`distribution_eq_henry_ratio`、`distribution_independent`、指数 `(μ°_A - μ°_B)/(RT)` 的 `distribution_eq_exp_transfer`）均与标准定义一致。温度导数显式区分相反符号约定（`standardEnthalpy μ μ' T = μ - T μ'` 在 `log_henryConstant_deriv_of_solution_enthalpy` 给出 `-ΔH_sol/(RT²)`，在 `log_henryConstant_deriv_of_heat_released` 给出 `+q/(RT²)`）。`stationary_iff_equal_potentials` 将 `fderiv U z transferDirection = 0` 化归为 `μ_gas = μ_liq`。源码中另有公开定理 `modelAssumptions_bridge`，未列入 16 条已登记声明。
- **`checks.premises`**：正性前提按定理分别给出：`log_henryConstant` 与 `henryConstant_pos` 仅要求 `0 < pRef`；`equilibrium_log_activity_gap` 要求 `0 < R, T` 与 `Equilibrium`；`pressure_eq_henry_mul_activity` 及其推论要求 `0 < R, T, pRef, p, a`（或 `x`）与 `Equilibrium`。`GibbsDuhem.lean` 提供状态坐标、化学势偏导定义与能量全导数；温度定律要求 `HasDerivAt G g' T`、`HasDerivAt L l' T` 与焓定义；`infinite_dilution_limit` 要求 `Tendsto γ (𝓝[>] 0) (𝓝 1)` 及最终正性与平衡。`ModelAssumptions` 继承 `ThermalState` 并包含 14 个本地字段（`U` 沿 `transferDirection` 的可微性与局部极小性、正 `pRef, p, x` 及两相本构活度恒等式），由 `modelAssumptions_nonempty` 经显式二次平移 `U` 见证非空。去掉局部极小性会切断从 `U` 到 `p = H x` 的变分路径；常活度系数 `γ = 2` 破坏无限稀释极限。
- **`checks.strength`**（附注）：已登记定理从化学势相等真正推导了 Henry 定律并区分了两种焓符号约定；但从 `U` 的局部极小点直达 `p = H x` 的完整变分衔接定理 `modelAssumptions_bridge` 仅存在于源码公开声明中而未登记，已登记的 `stationary_iff_equal_potentials` 仅为导数坐标等价。在已登记的 `dilute_pressure` 中不含超出 `γ ≡ 1` 的有限浓度活度系数模型。两位独立审计方一致给出 `verified_with_caveats`。
- **`boundaries`**：限于单一非反应溶质在单一理想气体与理想稀溶液间的分配；除 `γ → 1` 极限外不含盐析、电解质或有限浓度非理想性；`pRef` 为任意正参考压，故 `H` 依赖参考标度；两液相分配比要求共用气相参考态、压强与温度；模型未对 `x` 施加物理单位或 `x ≤ 1` 类型约束。
- **`evidence`**：一手文献：Seader, Henley & Roper, *Separation Process Principles*, 第 3 版, 第 2 章；IUPAC Gold Book H02783。本模块、直接依赖（`Premises.lean`、`GibbsDuhem.lean`）、目录条目及双语域行在 `9708f572` 与 `77c4469c` 间均无变动；`standard_only` 公理档位由仓库 CI 在 `audited_commit`（`77c4469cf3285981e6071408a87be529886de6ec`）上认证，双盲 `v2` 复审会话为严格只读审查、未触发重构建。可复现公理复查命令：

```bash
scripts/verify_axioms.sh --profile standard_only ChemPaperLib.ChemicalEngineering.HenryLaw \
  ChemPaperLib.ChemicalEngineering.HenryLaw.stationary_iff_equal_potentials ChemPaperLib.ChemicalEngineering.HenryLaw.henryConstant_pos ChemPaperLib.ChemicalEngineering.HenryLaw.log_henryConstant \
  ChemPaperLib.ChemicalEngineering.HenryLaw.equilibrium_log_activity_gap ChemPaperLib.ChemicalEngineering.HenryLaw.pressure_eq_henry_mul_activity ChemPaperLib.ChemicalEngineering.HenryLaw.dilute_pressure \
  ChemPaperLib.ChemicalEngineering.HenryLaw.henry_ratio_independent ChemPaperLib.ChemicalEngineering.HenryLaw.dilute_pressure_increasing ChemPaperLib.ChemicalEngineering.HenryLaw.infinite_dilution_limit \
  ChemPaperLib.ChemicalEngineering.HenryLaw.log_henryConstant_hasDerivAt ChemPaperLib.ChemicalEngineering.HenryLaw.log_henryConstant_deriv_of_solution_enthalpy ChemPaperLib.ChemicalEngineering.HenryLaw.distribution_eq_henry_ratio \
  ChemPaperLib.ChemicalEngineering.HenryLaw.distribution_independent ChemPaperLib.ChemicalEngineering.HenryLaw.distribution_eq_exp_transfer ChemPaperLib.ChemicalEngineering.HenryLaw.log_henryConstant_deriv_of_heat_released \
  ChemPaperLib.ChemicalEngineering.HenryLaw.modelAssumptions_nonempty
```

## 追加的 v1 Tier-0 补全审计记录（620b4b4b）

以下 18 条独立双盲 `v1` 记录均锚定于 `audited_commit: 620b4b4ba67f82766f1aef1448e9a852e3248c7c`，将 39 条 Tier-0 核心名单的双模型语义审计覆盖率补齐至 100%（新增 **847** 条已登记声明，覆盖剩余 3 条 A 组高引用枢纽、7 条 C 组物理定律与 8 套 B 组伴随论文猜想套件；零 `sorry`、`admit`、`axiom`、`native_decide`、`unsafe`、`opaque`、`implemented_by` 或 `@[extern]`）。沿用 `v2` 记录确立的 `watched_files` 策略，全局汇总表（`docs/domains.md`、`docs/zh-CN/domains.md`、`formalization.yaml`、`PAPERS.md`、`PROOFS.md`）不列入 `watched_files`（声明集合漂移仍由规则 2 与 `formalization.yaml` 逐项比对把关），每条记录监听自身 Lean 模块、仓内直接导入依赖、条目专属文档与证书文件以及 `lake-manifest.json` 和 `lean-toolchain`。

### SA-M2-GibbsDuhem-v1

```yaml
record_id: SA-M2-GibbsDuhem-v1
audit_kind: catalog_entry
entry_id: M2-GibbsDuhem
module: ChemPaperLib/Thermodynamics/GibbsDuhem.lean
watched_files:
  - ChemPaperLib/Thermodynamics/GibbsDuhem.lean
  - ChemPaperLib/Thermodynamics/OpenThermodynamics.lean
  - lake-manifest.json
  - lean-toolchain
audited_commit: 620b4b4ba67f82766f1aef1448e9a852e3248c7c
scope: full_registered_decls
derived_status: current
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_2_astra: verified_faithful
verdict: verified_faithful
audited_declarations_count: 7
audited_declarations:
  - ChemPaperLib.Thermodynamics.GibbsDuhem.euler_homogeneous_one
  - ChemPaperLib.Thermodynamics.GibbsDuhem.intensiveResidual_apply
  - ChemPaperLib.Thermodynamics.GibbsDuhem.internalEnergy_fderiv_apply
  - ChemPaperLib.Thermodynamics.GibbsDuhem.euler_internalEnergy
  - ChemPaperLib.Thermodynamics.GibbsDuhem.gibbsDuhem_intensiveResidual
  - ChemPaperLib.Thermodynamics.GibbsDuhem.gibbsDuhem_differential
  - ChemPaperLib.Thermodynamics.GibbsDuhem.freeEnergy_hasFDerivAt
```

- **`checks.symbol`**：7 条已登记 FQN 均在 `ChemPaperLib.Thermodynamics.GibbsDuhem` 中唯一对应公开定理（源码无未登记公开定理），零 `sorry`/`axiom`/`native_decide`。`State ι := ℝ × ℝ × (ι → ℝ)` 编码 `(S, V, n)`；`intensiveVariables U x = (∂U/∂S, -∂U/∂V, ∂U/∂n_i)` 遵循力学符号约定 `p = -∂U/∂V`，`intensiveResidual z q = z_S q_T - z_V q_p + ∑ z_{n_i} q_{μ_i}` 还原 Gibbs 配对。`euler_homogeneous_one` 与 `euler_internalEnergy` 证明 `U = TS - pV + ∑ μ_i n_i`；`gibbsDuhem_intensiveResidual` 与 `gibbsDuhem_differential` 沿可微状态与强度路径导出 `S dT - V dp + ∑ n_i dμ_i = 0`；`freeEnergy_hasFDerivAt` 将 `OpenThermodynamics.LocalDetailedBalance` 的化学势适配为全 Fréchet 导数。
- **`checks.premises`**：`euler_homogeneous_one` 与 `euler_internalEnergy` 要求 `ExtensiveOn U D`（`D` 开、对正缩放封闭且 `U(a • x) = a · U x`）、`DifferentiableOn ℝ U D` 与 `x ∈ D`（可微性与一次齐次性均实质起作用：`U(x, y) = x + |y|` 沿正射线一次齐次，但在 `(1, 0)` 处 Lean `fderiv` 取默认值 `0`；`U(s) = s²` 在 `s = 1` 处 `1 ≠ 2`；注：`ExtensiveOn.smul_mem` 在 `euler_homogeneous_one` 中未被单独调用）。`intensiveResidual_apply` 与 `internalEnergy_fderiv_apply` 无可微前提。`gibbsDuhem_*` 另要求 `HasDerivAt x v t`、`HasDerivAt (intensiveVariables U ∘ x) dq t` 与 `x t ∈ D`（随意指定非真导数 `dq` 会破坏等式）。`freeEnergy_hasFDerivAt` 接受 `LocalDetailedBalance L`、`Φ` 在 `x` 处可微以及显式偏导匹配前提 `hμ : ∂Φ/∂x_i = L.muX x i`（去掉 `hμ`，取 `Φ = 0, muX = 1` 即反例）。线性模型 `U(S, V, n) = S - 2V + ∑ n_i` 见证非空。
- **`checks.strength`**：任意赋范实向量空间上的无维数一阶分析（不依赖基选取、凸性或维数上界），在广延开锥内每一点（含开域内的 `V = 0, n_i = 0` 点）均精确成立；`internalEnergy_fderiv_apply` 无需广延性即可对 `fderiv ℝ U x` 做坐标展开。
- **`boundaries`**：仅限一阶微分恒等式，不含二阶热力学稳定性、内能凸性或相律（见 `M2-GibbsPhaseRule`）。`internalEnergy_fderiv_apply` 展开 Lean 全函数化 `fderiv`（不可微点默认 `0`，如 `|S|` 在原点），本身不断言可微性。`freeEnergy_hasFDerivAt` 将 `hμ` 作为显式输入，既未从动力学构造 `Φ`，也未由局部细致平衡证明梯度场可积。
- **`evidence`**：一手文献：Gibbs, *On the Equilibrium of Heterogeneous Substances* (1876–1878)；Callen, *Thermodynamics and an Introduction to Thermostatistics*, 第 2 版 (1985), 第 1–3 章；Euler 齐次函数定理。`standard_only` 公理档位由仓库 CI 在 `audited_commit`（`620b4b4ba67f82766f1aef1448e9a852e3248c7c`）上认证；双盲语义审稿会话为严格只读源码审查，未触发项目重构建。可复现公理复查命令：

```bash
scripts/verify_axioms.sh --profile standard_only ChemPaperLib.Thermodynamics.GibbsDuhem \
  ChemPaperLib.Thermodynamics.GibbsDuhem.euler_homogeneous_one ChemPaperLib.Thermodynamics.GibbsDuhem.intensiveResidual_apply ChemPaperLib.Thermodynamics.GibbsDuhem.internalEnergy_fderiv_apply \
  ChemPaperLib.Thermodynamics.GibbsDuhem.euler_internalEnergy ChemPaperLib.Thermodynamics.GibbsDuhem.gibbsDuhem_intensiveResidual ChemPaperLib.Thermodynamics.GibbsDuhem.gibbsDuhem_differential \
  ChemPaperLib.Thermodynamics.GibbsDuhem.freeEnergy_hasFDerivAt
```

### SA-M2-Stoichiometry-v1

```yaml
record_id: SA-M2-Stoichiometry-v1
audit_kind: catalog_entry
entry_id: M2-Stoichiometry
module: ChemPaperLib/Foundations/Stoichiometry.lean
watched_files:
  - ChemPaperLib/Foundations/Stoichiometry.lean
  - lake-manifest.json
  - lean-toolchain
audited_commit: 620b4b4ba67f82766f1aef1448e9a852e3248c7c
scope: full_registered_decls
derived_status: current
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_2_astra: verified_faithful
verdict: verified_faithful
audited_declarations_count: 15
audited_declarations:
  - ChemPaperLib.Foundations.Stoichiometry.castRat_apply
  - ChemPaperLib.Foundations.Stoichiometry.castReal_apply
  - ChemPaperLib.Foundations.Stoichiometry.ratCastReal_castRat
  - ChemPaperLib.Foundations.Stoichiometry.stoichSubspace_eq_span_cols
  - ChemPaperLib.Foundations.Stoichiometry.mem_conservationSubspace_iff
  - ChemPaperLib.Foundations.Stoichiometry.dotProduct_eq_zero_of_mem_conservationSubspace
  - ChemPaperLib.Foundations.Stoichiometry.elementBalanced_iff_mul_eq_zero
  - ChemPaperLib.Foundations.Stoichiometry.mul_eq_zero_iff_range_le_ker
  - ChemPaperLib.Foundations.Stoichiometry.elementBalanced_iff_range_le_ker
  - ChemPaperLib.Foundations.Stoichiometry.finrank_conservationSubspace_add_rank
  - ChemPaperLib.Foundations.Stoichiometry.conservation_on_compatClass
  - ChemPaperLib.Foundations.Stoichiometry.element_conservation_on_compatClass
  - ChemPaperLib.Foundations.Stoichiometry.fullStoichMatrix_internal_flux
  - ChemPaperLib.Foundations.Stoichiometry.fullStoichMatrix_balance_blocks
  - ChemPaperLib.Foundations.Stoichiometry.openSystem_full_conservation
```

- **`checks.symbol`**：15 条已登记 FQN 均在 `ChemPaperLib.Foundations.Stoichiometry` 中唯一对应公开定理（源码无未登记公开定理），零 `sorry`/`axiom`/`native_decide`。`StoichMatrix`、`ElementMatrix` 与 `stoichLinMap` 为公开 `abbrev`。`castRat_apply`、`castReal_apply` 与 `ratCastReal_castRat` 验证 `ℤ → ℚ → ℝ` 嵌入一致；`stoichSubspace S = range S.mulVecLin` 等于列张成空间（`stoichSubspace_eq_span_cols`）；`conservationSubspace S = ker (Sᵀ.mulVecLin)` 刻画左零空间守恒不变量（`mem_conservationSubspace_iff`、`dotProduct_eq_zero_of_mem_conservationSubspace`）；`ElementBalanced E S ↔ E * S = 0`（`elementBalanced_iff_mul_eq_zero`）与像核包含等价（`mul_eq_zero_iff_range_le_ker`、`elementBalanced_iff_range_le_ker`）符合标准计量代数；`finrank_conservationSubspace_add_rank` 给出 `dim(ker Sᵀ) + rank S = |species|`；`conservation_on_compatClass`、`element_conservation_on_compatClass`、`fullStoichMatrix_internal_flux`、`fullStoichMatrix_balance_blocks` 与 `openSystem_full_conservation` 确立封闭与开放系统（内部物种 `X`、外部库 `Y`、电子行 `Unit`）的元素/电荷守恒。
- **`checks.premises`**：要求有限物种与反应指标类型（`Fintype`；元素指标 `ε` 逐元素量化，不要求 `[Fintype ε]`），秩–零化度定理要求底域 `K`（不要求 `S` 满秩）。整数矩阵向实数嵌入经 `exact_mod_cast` 保持并反映零值。反例：去掉 `ElementBalanced`（`E = [1, 1]`、`S = (2, -1)ᵀ`、`c = 0`、`x = S`）得 `E·x = 1 ≠ 0 = E·c`；去掉 `x - c ∈ stoichSubspace`（`S = 0, E = 1, x - c = 1`）破坏守恒；开放系统中 `fullStoichMatrix_balance_blocks` 表明需整体拼接平衡 `E_X S_X + E_Y S_Y + E_e s_e = 0`，而不要求各分块单独为零。非空见证含 `S = (-1, 1)ᵀ, E = (1, 1)` 及 `E_X = E_Y = 1, E_e = 0, S_X = 1, S_Y = -1`。
- **`checks.strength`**：精确的线性代数与整数算术守恒律，无需速率律、可逆性、热力学或满秩假设；秩–零化度对任意域 `K` 成立，电荷守恒以带符号电子行（`sElectron`）统一处理。
- **`boundaries`**：限于有限物种与反应集合（元素指标 `ε` 无需有限）。相容类仅为仿射线性条件，守恒定理不要求浓度非负（`x, c ≥ 0`），也不证明存在动力学轨线连接 `c` 与 `x`。元素/电荷矩阵 `E` 由调用者给定，模块不从化学式自动构造 `E`，电子块亦为通用行向量而非具体电荷表。
- **`evidence`**：一手文献：Aris, *Prolegomena to the Rational Analysis of Systems of Chemical Reactions* (1965)；Smith & Missen, *Chemical Reaction Equilibrium Analysis* (1982)；Famili & Palsson, *Biophys. J.* 85 (2003) 16–26。`standard_only` 公理档位由仓库 CI 在 `audited_commit`（`620b4b4ba67f82766f1aef1448e9a852e3248c7c`）上认证；双盲语义审稿会话为严格只读源码审查，未触发项目重构建。可复现公理复查命令：

```bash
scripts/verify_axioms.sh --profile standard_only ChemPaperLib.Foundations.Stoichiometry \
  ChemPaperLib.Foundations.Stoichiometry.castRat_apply ChemPaperLib.Foundations.Stoichiometry.castReal_apply ChemPaperLib.Foundations.Stoichiometry.ratCastReal_castRat \
  ChemPaperLib.Foundations.Stoichiometry.stoichSubspace_eq_span_cols ChemPaperLib.Foundations.Stoichiometry.mem_conservationSubspace_iff ChemPaperLib.Foundations.Stoichiometry.dotProduct_eq_zero_of_mem_conservationSubspace \
  ChemPaperLib.Foundations.Stoichiometry.elementBalanced_iff_mul_eq_zero ChemPaperLib.Foundations.Stoichiometry.mul_eq_zero_iff_range_le_ker ChemPaperLib.Foundations.Stoichiometry.elementBalanced_iff_range_le_ker \
  ChemPaperLib.Foundations.Stoichiometry.finrank_conservationSubspace_add_rank ChemPaperLib.Foundations.Stoichiometry.conservation_on_compatClass ChemPaperLib.Foundations.Stoichiometry.element_conservation_on_compatClass \
  ChemPaperLib.Foundations.Stoichiometry.fullStoichMatrix_internal_flux ChemPaperLib.Foundations.Stoichiometry.fullStoichMatrix_balance_blocks ChemPaperLib.Foundations.Stoichiometry.openSystem_full_conservation
```

### SA-M4-W5-MicrocanonicalEnsemble-v1

```yaml
record_id: SA-M4-W5-MicrocanonicalEnsemble-v1
audit_kind: catalog_entry
entry_id: M4-W5-MicrocanonicalEnsemble
module: ChemPaperLib/StatisticalMechanics/MicrocanonicalEnsemble.lean
watched_files:
  - ChemPaperLib/StatisticalMechanics/MicrocanonicalEnsemble.lean
  - lake-manifest.json
  - lean-toolchain
audited_commit: 620b4b4ba67f82766f1aef1448e9a852e3248c7c
scope: full_registered_decls
derived_status: current
auditors:
  claude_opus_5_5: verified_with_caveats
  gpt_6_2_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 16
audited_declarations:
  - ChemPaperLib.StatisticalMechanics.MicrocanonicalEnsemble.mem_energyShell
  - ChemPaperLib.StatisticalMechanics.MicrocanonicalEnsemble.singleton_probability
  - ChemPaperLib.StatisticalMechanics.MicrocanonicalEnsemble.probability_outside_shell
  - ChemPaperLib.StatisticalMechanics.MicrocanonicalEnsemble.equal_a_priori
  - ChemPaperLib.StatisticalMechanics.MicrocanonicalEnsemble.shell_probability_normalized
  - ChemPaperLib.StatisticalMechanics.MicrocanonicalEnsemble.boltzmann_entropy
  - ChemPaperLib.StatisticalMechanics.MicrocanonicalEnsemble.independent_probability_mul
  - ChemPaperLib.StatisticalMechanics.MicrocanonicalEnsemble.independent_entropy_add
  - ChemPaperLib.StatisticalMechanics.MicrocanonicalEnsemble.entropyProfile_hasDerivAt
  - ChemPaperLib.StatisticalMechanics.MicrocanonicalEnsemble.temperature_eq_inv_entropy_deriv
  - ChemPaperLib.StatisticalMechanics.MicrocanonicalEnsemble.temperature_pos_of_count_growth
  - ChemPaperLib.StatisticalMechanics.MicrocanonicalEnsemble.oscillator_spectrum_unbounded
  - ChemPaperLib.StatisticalMechanics.MicrocanonicalEnsemble.oscillator_shell_card
  - ChemPaperLib.StatisticalMechanics.MicrocanonicalEnsemble.oscillator_entropy_interpolation
  - ChemPaperLib.StatisticalMechanics.MicrocanonicalEnsemble.oscillator_temperature
  - ChemPaperLib.StatisticalMechanics.MicrocanonicalEnsemble.modelAssumptions_nonempty
```

- **`checks.symbol`**：16 条已登记 FQN 均在 `ChemPaperLib.StatisticalMechanics.MicrocanonicalEnsemble` 中唯一对应公开定理，零 `sorry`/`axiom`/`native_decide`。`energyShell` 按等能条件筛选有限态集，`shellProbability` 定义归一化计数测度 `|event ∩ shell| / |shell|`，导出 `equal_a_priori`、`shell_probability_normalized`、`boltzmann_entropy`（`-k ∑ p log p = k log |shell|`）及直积能壳的乘积概率与熵可加性（`independent_probability_mul`、`independent_entropy_add`）。`entropyProfile k count E = k log(count E)` 与 `temperature = dU/dS` 满足 `entropyProfile_hasDerivAt`、`temperature_eq_inv_entropy_deriv` 及 `temperature_pos_of_count_growth`，并在双振子反对角能壳上实例化（`oscillator_shell_card` 为 `n + 1`，`oscillator_entropy_interpolation` 与 `oscillator_temperature` 得 `(E + 1)/k`）。源码中另有 1 条已证公开定理 `modelAssumptions_bridge` 未列入 16 条已登记声明。
- **`checks.premises`**：离散成员与单点概率引理（`mem_energyShell`、`singleton_probability`、`probability_outside_shell`、`equal_a_priori`）仅需成员关系；`shell_probability_normalized`、`boltzmann_entropy` 与 `independent_entropy_add` 要求能壳非空（空壳因 Lean `0 / 0 = 0` 破坏归一化，一空壳配二态壳破坏熵可加性 `0 ≠ log 2`；`boltzmann_entropy` 在空壳处仅因 `Real.log 0 = 0` 偶然成立）。`entropyProfile_hasDerivAt` 需 `HasDerivAt count slope E` 与 `0 < count E`（`count(x) = x` 在 `0` 处不可微）；`temperature_eq_inv_entropy_deriv` 需可微性与局部反函数 `U ∘ S =ᶠ id`（仅单点复合相等对 `S(x) = x, U = 0` 失效）；`temperature_pos_of_count_growth` 另需 `0 < k` 与 `0 < slope`（`count = exp(-E)` 得 `T = -1`）。`modelAssumptions_nonempty` 在双振子 `level = 1, k = 1` 处见证非空。
- **`checks.strength`**（附注）：**附注**：离散能壳的概率归一化、Boltzmann 熵与直积熵加性在任意有限非空能壳上无条件成立（不依赖热力学极限）；但等先验概率来自计数测度定义而非遍历性/Liouville 动力学推导，温度依赖所选连续插值，且连接壳熵、插值熵与正温度的公开定理 `modelAssumptions_bridge` 未在 `formalization.yaml` 中登记。
- **`boundaries`**：仅限离散计数测度（非相空间 Liouville 测度，不含系综等价或 `N → ∞` 热力学极限）。负温度区制由 `growth : 0 < slope` 排除。离散态计数本身不能唯一决定温度：例如 `count(E) = E + 1` 与 `E + 1 + sin(2πE)/(4π)` 在所有自然数能级上相等，但在 `E = 1` 处导数分别为 `1` 与 `3/2`（`k = 1` 时对应温度 `2` 与 `4/3`）。`modelAssumptions_bridge` 在源码公开但未登记。
- **`evidence`**：一手文献：Gibbs, *Elementary Principles in Statistical Mechanics* (1902), 第 X 章；Pathria & Beale, *Statistical Mechanics*, 第 3 版, 第 1–2 章。`standard_only` 公理档位由仓库 CI 在 `audited_commit` （`620b4b4ba67f82766f1aef1448e9a852e3248c7c`）上认证；双盲语义审稿会话为严格只读源码审查，未触发项目重构建。可复现公理复查命令：

```bash
scripts/verify_axioms.sh --profile standard_only ChemPaperLib.StatisticalMechanics.MicrocanonicalEnsemble \
  ChemPaperLib.StatisticalMechanics.MicrocanonicalEnsemble.mem_energyShell ChemPaperLib.StatisticalMechanics.MicrocanonicalEnsemble.singleton_probability ChemPaperLib.StatisticalMechanics.MicrocanonicalEnsemble.probability_outside_shell \
  ChemPaperLib.StatisticalMechanics.MicrocanonicalEnsemble.equal_a_priori ChemPaperLib.StatisticalMechanics.MicrocanonicalEnsemble.shell_probability_normalized ChemPaperLib.StatisticalMechanics.MicrocanonicalEnsemble.boltzmann_entropy \
  ChemPaperLib.StatisticalMechanics.MicrocanonicalEnsemble.independent_probability_mul ChemPaperLib.StatisticalMechanics.MicrocanonicalEnsemble.independent_entropy_add ChemPaperLib.StatisticalMechanics.MicrocanonicalEnsemble.entropyProfile_hasDerivAt \
  ChemPaperLib.StatisticalMechanics.MicrocanonicalEnsemble.temperature_eq_inv_entropy_deriv ChemPaperLib.StatisticalMechanics.MicrocanonicalEnsemble.temperature_pos_of_count_growth ChemPaperLib.StatisticalMechanics.MicrocanonicalEnsemble.oscillator_spectrum_unbounded \
  ChemPaperLib.StatisticalMechanics.MicrocanonicalEnsemble.oscillator_shell_card ChemPaperLib.StatisticalMechanics.MicrocanonicalEnsemble.oscillator_entropy_interpolation ChemPaperLib.StatisticalMechanics.MicrocanonicalEnsemble.oscillator_temperature \
  ChemPaperLib.StatisticalMechanics.MicrocanonicalEnsemble.modelAssumptions_nonempty
```

### SA-M5-W34-ClapeyronEquation-v1

```yaml
record_id: SA-M5-W34-ClapeyronEquation-v1
audit_kind: catalog_entry
entry_id: M5-W34-ClapeyronEquation
module: ChemPaperLib/Thermodynamics/ClapeyronEquation.lean
watched_files:
  - ChemPaperLib/Thermodynamics/ClapeyronEquation.lean
  - ChemPaperLib/EnvironmentalAndGeochemistry/PhaseBoundaryClapeyron.lean
  - ChemPaperLib/Thermodynamics/ChemicalEquilibrium.lean
  - lake-manifest.json
  - lean-toolchain
audited_commit: 620b4b4ba67f82766f1aef1448e9a852e3248c7c
scope: full_registered_decls
derived_status: current
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_2_astra: verified_faithful
verdict: verified_faithful
audited_declarations_count: 15
audited_declarations:
  - ChemPaperLib.Thermodynamics.ClapeyronEquation.gibbs_molar_properties
  - ChemPaperLib.Thermodynamics.ClapeyronEquation.clapeyron
  - ChemPaperLib.Thermodynamics.ClapeyronEquation.slope_sign_of_entropy_gain
  - ChemPaperLib.Thermodynamics.ClapeyronEquation.clausiusClapeyron
  - ChemPaperLib.Thermodynamics.ClapeyronEquation.finite_volume_correction
  - ChemPaperLib.Thermodynamics.ClapeyronEquation.exact_pressure_strictMonoOn
  - ChemPaperLib.Thermodynamics.ClapeyronEquation.vapour_pressure_strictMonoOn
  - ChemPaperLib.Thermodynamics.ClapeyronEquation.boiling_temperature_order
  - ChemPaperLib.Thermodynamics.ClapeyronEquation.integrated_log_pressure
  - ChemPaperLib.Thermodynamics.ClapeyronEquation.exponential_vapour_pressure
  - ChemPaperLib.Thermodynamics.ClapeyronEquation.inverse_temperature_line
  - ChemPaperLib.Thermodynamics.ClapeyronEquation.boiling_entropy_plot
  - ChemPaperLib.Thermodynamics.ClapeyronEquation.liquid_vapour_example
  - ChemPaperLib.Thermodynamics.ClapeyronEquation.ice_like_melting_example
  - ChemPaperLib.Thermodynamics.ClapeyronEquation.constant_latent_heat_example
```

- **`checks.symbol`**：15 条已登记 FQN 均在 `ChemPaperLib.Thermodynamics.ClapeyronEquation` 中唯一对应公开定理（源码无未登记公开定理），零 `sorry`/`axiom`/`native_decide`。`molarEntropy = -∂g/∂T`、`molarVolume = ∂g/∂p`、`molarEnthalpy = g + T s` 及有向相变跃变 `jump q = q(second) - q(first)` 均符合单组分相共存约定。`gibbs_molar_properties` 从 `GibbsAt` 恢复 `(s, v, h)`；`clapeyron` 证明 `Δh = T Δs` 与 `dp/dT = Δs/Δv = Δh/(T Δv)`；`slope_sign_of_entropy_gain` 区分 `Δv` 正负号；`clausiusClapeyron` 导出 `d(ln p)/dT = Δh/(R T²)` 与 `d(ln p)/d(1/T) = -Δh/R`；`finite_volume_correction` 给出精确有限体积校正因子 `1/(1 - v_cond/v_vap)`；单调性（`exact_pressure_strictMonoOn`、`vapour_pressure_strictMonoOn`、`boiling_temperature_order`）、常潜热积分式（`integrated_log_pressure`、`exponential_vapour_pressure`、`inverse_temperature_line`、`boiling_entropy_plot`）及三条可实现算例（`liquid_vapour_example`、`ice_like_melting_example`、`constant_latent_heat_example`）均准确一致。
- **`checks.premises`**：`clapeyron` 要求 `CoexistenceAt`（`T` 邻域内两相势相等且势函数与 `p` 可微）、`0 < T` 及 `Δv ≠ 0`（临界点 `Δv = 0` 或仅单点相交如 `g_1 = 0, g_2 = p - 1, p(T) = T` 均破坏共存斜率推导）。`clausiusClapeyron` 消费 `IdealVapourAt`（`p, T, R > 0`、`p v_vap = R T`、`v_cond = 0`）；`finite_volume_correction` 放宽为 `0 < v_cond < v_vap`（严格低估另需 `Δh > 0`）。积分式要求凸区间、区间上理想蒸气与常潜热 `L`（变潜热反例：`g_1 = 0, g_2 = -T² + T ln p, p = exp T, R = 1` 有 `Δh = T²`，`[1, 2]` 上真实 `ln(p(2)/p(1)) = 1`，冻结 `L(1) = 1` 仅得 `1/2`）。三条显式算例分别见证 `+1` 斜率、`-1` 冰型熔融斜率（`0 < T < 3`）及 `p = exp(-1/T)`。
- **`checks.strength`**：精确一阶 Clapeyron 方程不依赖理想蒸气近似；Clausius–Clapeyron、有限体积校正、沸点排序与常潜热积分律均显式携带各自附加物理前提。源码准确忽略凝聚相（而非气相）摩尔体积。
- **`boundaries`**：仅限单组分非反应体系的一级相变共存线，临界点由 `Δv ≠ 0` 排除。不假设普适 Trouton 沸腾熵数值（`boiling_entropy_plot` 仅代入 `Δh(a) = a Δs(a)`）。双温指数/倒温线性式仅适用于区间常潜热 `L` 情形。
- **`evidence`**：一手文献：Clausius, *Ann. Phys.* 155 (1850) 368–397 & 500–524；Callen, *Thermodynamics and an Introduction to Thermostatistics*, 第 2 版 (1985), 第 9 章。`standard_only` 公理档位由仓库 CI 在 `audited_commit`（`620b4b4ba67f82766f1aef1448e9a852e3248c7c`）上认证；双盲语义审稿会话为严格只读源码审查，未触发项目重构建。可复现公理复查命令：

```bash
scripts/verify_axioms.sh --profile standard_only ChemPaperLib.Thermodynamics.ClapeyronEquation \
  ChemPaperLib.Thermodynamics.ClapeyronEquation.gibbs_molar_properties ChemPaperLib.Thermodynamics.ClapeyronEquation.clapeyron ChemPaperLib.Thermodynamics.ClapeyronEquation.slope_sign_of_entropy_gain \
  ChemPaperLib.Thermodynamics.ClapeyronEquation.clausiusClapeyron ChemPaperLib.Thermodynamics.ClapeyronEquation.finite_volume_correction ChemPaperLib.Thermodynamics.ClapeyronEquation.exact_pressure_strictMonoOn \
  ChemPaperLib.Thermodynamics.ClapeyronEquation.vapour_pressure_strictMonoOn ChemPaperLib.Thermodynamics.ClapeyronEquation.boiling_temperature_order ChemPaperLib.Thermodynamics.ClapeyronEquation.integrated_log_pressure \
  ChemPaperLib.Thermodynamics.ClapeyronEquation.exponential_vapour_pressure ChemPaperLib.Thermodynamics.ClapeyronEquation.inverse_temperature_line ChemPaperLib.Thermodynamics.ClapeyronEquation.boiling_entropy_plot \
  ChemPaperLib.Thermodynamics.ClapeyronEquation.liquid_vapour_example ChemPaperLib.Thermodynamics.ClapeyronEquation.ice_like_melting_example ChemPaperLib.Thermodynamics.ClapeyronEquation.constant_latent_heat_example
```

### SA-M5-W34-VanTHoffEquation-v1

```yaml
record_id: SA-M5-W34-VanTHoffEquation-v1
audit_kind: catalog_entry
entry_id: M5-W34-VanTHoffEquation
module: ChemPaperLib/Thermodynamics/VanTHoffEquation.lean
watched_files:
  - ChemPaperLib/Thermodynamics/VanTHoffEquation.lean
  - ChemPaperLib/Thermodynamics/ChemicalEquilibrium.lean
  - lake-manifest.json
  - lean-toolchain
audited_commit: 620b4b4ba67f82766f1aef1448e9a852e3248c7c
scope: full_registered_decls
derived_status: current
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_2_astra: verified_faithful
verdict: verified_faithful
audited_declarations_count: 13
audited_declarations:
  - ChemPaperLib.Thermodynamics.VanTHoffEquation.logK_derivatives
  - ChemPaperLib.Thermodynamics.VanTHoffEquation.logK_derivatives_const
  - ChemPaperLib.Thermodynamics.VanTHoffEquation.endothermic_strictMono
  - ChemPaperLib.Thermodynamics.VanTHoffEquation.exothermic_strictAnti
  - ChemPaperLib.Thermodynamics.VanTHoffEquation.kirchhoff_integrated
  - ChemPaperLib.Thermodynamics.VanTHoffEquation.constant_enthalpy_integrated
  - ChemPaperLib.Thermodynamics.VanTHoffEquation.thermoneutral_constant
  - ChemPaperLib.Thermodynamics.VanTHoffEquation.constant_enthalpy_plot
  - ChemPaperLib.Thermodynamics.VanTHoffEquation.extent_quotient_strictMono
  - ChemPaperLib.Thermodynamics.VanTHoffEquation.thermal_equilibrium_extent
  - ChemPaperLib.Thermodynamics.VanTHoffEquation.endothermic_isomerization
  - ChemPaperLib.Thermodynamics.VanTHoffEquation.exothermic_isomerization
  - ChemPaperLib.Thermodynamics.VanTHoffEquation.modelAssumptions_nonempty
```

- **`checks.symbol`**：13 条已登记 FQN 均在 `ChemPaperLib.Thermodynamics.VanTHoffEquation` 中唯一对应公开定理（源码无未登记公开定理），零 `sorry`/`axiom`/`native_decide`。定压标准态路径上的 `K = exp(-(g_p - g_r)/(R T))` 满足 `logK_derivatives`（`d(ln K)/dT = ΔH/(R T²)` 与 `d(ln K)/d(1/T) = -ΔH/R`）、`logK_derivatives_const`、`endothermic_strictMono`、`exothermic_strictAnti`、`kirchhoff_integrated`（仿射焓 `ΔH(t) = ΔH(a) + C(t - a)` 给出附加项 `(C/R) ln(b/a)`）、`constant_enthalpy_integrated`、`thermoneutral_constant`、`constant_enthalpy_plot`（截距 `ΔS(a)/R`）、`extent_quotient_strictMono`、`thermal_equilibrium_extent` 以及解析 `A ⇌ B` 算例 `endothermic_isomerization`、`exothermic_isomerization`（`extent = K/(1 + K)`）与 `modelAssumptions_nonempty`。
- **`checks.premises`**：`ModelAssumptions` 打包 `0 < R`、正温凸域 `D` 及产物/反应物 `GibbsAt`（经 `ChemicalEquilibrium.vanTHoff` 调用；`R = 0` 破坏除法与 `exp(-ΔG/(RT))`）。严格 Le Chatelier 单调性依赖域上严格 `0 < ΔH` 或 `ΔH < 0`（同标准态下 `ΔH = 0` 且 `K ≡ 1`）。`kirchhoff_integrated` 要求 `uIcc a b ⊆ D` 上 `ΔH` 仿射；变焓反例（`ΔH = T²/2`）中 `[1, 2]` 真实 `ln(K(2)/K(1)) = 1/2` 而冻结 `H(1)` 仅得 `1/4`。`extent_quotient_strictMono` 仅要求正负计量系数兼具（`∃ ν > 0` 且 `∃ ν < 0`）及区间 `(lo, hi)` 上摩尔数为正（不含 `hG`），而 `thermal_equilibrium_extent` 要求正负计量系数兼具、正参考库存 `href` 及域 `D` 上标准化学势匹配 `hG`（单符号计量使可行进度退化）。二次内能与正/负焓异构化算例给出非空见证。
- **`checks.strength`**：逐点微分 van 't Hoff 定律在定压下适用于任意光滑变焓 `ΔH(T)`；积分公式显式要求仿射（Kirchhoff）或常焓；`thermal_equilibrium_extent` 证明每个温度下内点严格极小值唯一并给出反应进度的单调热响应。
- **`boundaries`**：固定参考压强，不含 `K` 的压强依赖；反应进度定理假定理想摩尔分数混合物（不含非理想活度系数）。双温积分与 `1/T` 线性图仅在 `uIcc a b` 上 `ΔH` 为常数或仿射时适用。
- **`evidence`**：一手文献：van 't Hoff, *Études de dynamique chimique* (1884)；Atkins & de Paula, *Physical Chemistry*, 第 10 版 (2014), 第 6 章。`standard_only` 公理档位由仓库 CI 在 `audited_commit` （`620b4b4ba67f82766f1aef1448e9a852e3248c7c`）上认证；双盲语义审稿会话为严格只读源码审查，未触发项目重构建。可复现公理复查命令：

```bash
scripts/verify_axioms.sh --profile standard_only ChemPaperLib.Thermodynamics.VanTHoffEquation \
  ChemPaperLib.Thermodynamics.VanTHoffEquation.logK_derivatives ChemPaperLib.Thermodynamics.VanTHoffEquation.logK_derivatives_const ChemPaperLib.Thermodynamics.VanTHoffEquation.endothermic_strictMono \
  ChemPaperLib.Thermodynamics.VanTHoffEquation.exothermic_strictAnti ChemPaperLib.Thermodynamics.VanTHoffEquation.kirchhoff_integrated ChemPaperLib.Thermodynamics.VanTHoffEquation.constant_enthalpy_integrated \
  ChemPaperLib.Thermodynamics.VanTHoffEquation.thermoneutral_constant ChemPaperLib.Thermodynamics.VanTHoffEquation.constant_enthalpy_plot ChemPaperLib.Thermodynamics.VanTHoffEquation.extent_quotient_strictMono \
  ChemPaperLib.Thermodynamics.VanTHoffEquation.thermal_equilibrium_extent ChemPaperLib.Thermodynamics.VanTHoffEquation.endothermic_isomerization ChemPaperLib.Thermodynamics.VanTHoffEquation.exothermic_isomerization \
  ChemPaperLib.Thermodynamics.VanTHoffEquation.modelAssumptions_nonempty
```

### SA-M4-W5-DulongPetit-v1

```yaml
record_id: SA-M4-W5-DulongPetit-v1
audit_kind: catalog_entry
entry_id: M4-W5-DulongPetit
module: ChemPaperLib/MaterialsAndSolidState/DulongPetit.lean
watched_files:
  - ChemPaperLib/MaterialsAndSolidState/DulongPetit.lean
  - ChemPaperLib/Foundations/Premises.lean
  - ChemPaperLib/Foundations/Units.lean
  - ChemPaperLib/StatisticalMechanics/Equipartition.lean
  - lake-manifest.json
  - lean-toolchain
audited_commit: 620b4b4ba67f82766f1aef1448e9a852e3248c7c
scope: full_registered_decls
derived_status: current
auditors:
  claude_opus_5_5: verified_with_caveats
  gpt_6_2_astra: verified_faithful
verdict: verified_with_caveats
audited_declarations_count: 16
audited_declarations:
  - ChemPaperLib.MaterialsAndSolidState.DulongPetit.classicalMolarEnergy_gasConstant
  - ChemPaperLib.MaterialsAndSolidState.DulongPetit.dulongPetit_molar_heat_capacity
  - ChemPaperLib.MaterialsAndSolidState.DulongPetit.modePartition_eq_tsum
  - ChemPaperLib.MaterialsAndSolidState.DulongPetit.modeMeanEnergy_eq_neg_deriv_log_partition
  - ChemPaperLib.MaterialsAndSolidState.DulongPetit.hasDerivAt_modeMeanEnergy
  - ChemPaperLib.MaterialsAndSolidState.DulongPetit.einsteinFactor_lt_one
  - ChemPaperLib.MaterialsAndSolidState.DulongPetit.molarEinstein_lt_dulongPetit
  - ChemPaperLib.MaterialsAndSolidState.DulongPetit.molarEinstein_tendsto_dulongPetit
  - ChemPaperLib.MaterialsAndSolidState.DulongPetit.molarEinstein_tendsto_zero
  - ChemPaperLib.MaterialsAndSolidState.DulongPetit.molarPhonon_lt_dulongPetit
  - ChemPaperLib.MaterialsAndSolidState.DulongPetit.molarPhonon_tendsto_dulongPetit
  - ChemPaperLib.MaterialsAndSolidState.DulongPetit.molarPhonon_tendsto_zero
  - ChemPaperLib.MaterialsAndSolidState.DulongPetit.debyeMolarHeatCapacity_lt_dulongPetit
  - ChemPaperLib.MaterialsAndSolidState.DulongPetit.debyeMolarHeatCapacity_tendsto_dulongPetit
  - ChemPaperLib.MaterialsAndSolidState.DulongPetit.debyeMolarHeatCapacity_tendsto_zero
  - ChemPaperLib.MaterialsAndSolidState.DulongPetit.modelAssumptions_nonempty
```

- **`checks.symbol`**：16 条已登记 FQN 均在 `ChemPaperLib.MaterialsAndSolidState.DulongPetit` 中唯一对应公开定理，零 `sorry`/`axiom`/`native_decide`。六自由度经典谐振子均分（`dofSumEnergy kB T 6 = 3 k_B T`）结合 `gasConstant_value_eq`（`R = N_A k_B`）导出 `classicalMolarEnergy_gasConstant`（`3 R T`）与 `dulongPetit_molar_heat_capacity`（`C_V = 3 R`）。量子单模配分和（`modePartition_eq_tsum`）、`modeMeanEnergy_eq_neg_deriv_log_partition`、`hasDerivAt_modeMeanEnergy` 与 `einsteinFactor_lt_one`（`x > 0` 时严格小于 `1`）进一步支撑 Einstein、三支声子及 Debye 态密度（`[0, θ_D]` 上 `9 n θ²/θ_D³`）摩尔热容的有限温严格低于 `3 R`、`T → +∞` 趋于 `3 R` 与 `T → 0⁺` 趋零定理，以及 `modelAssumptions_nonempty`。源码中另有 1 条已证公开定理 `modelAssumptions_bridge` 未列入 16 条已登记声明。
- **`checks.premises`**：经典定理消费 `0 < T` 与 `Foundations.Units` 的正 SI 常数；`modePartition_eq_tsum` 与 `einsteinFactor_lt_one` 消费 `0 < x`（`x < 0` 时几何级数发散；`x = 0` 处 Lean 点值为 `0` 而右极限为 `1`）；Einstein、声子与 Debye 的界和极限均要求固定正特征温度（`0 < θ`、`0 < θ_i`、`0 < θ_D`；若 `θ = 0` 则实现热容恒 `0`，破坏高温趋于 `3 R`；若令 `θ = T` 则因子恒为 `e/(e - 1)² < 1`）。Debye 极限以 `debyeDensity N_A θ_D θ · k_B` 为支配函数。`modelAssumptions_nonempty` 在 `atoms = kB = θ = T = 1` 处见证非空。
- **`checks.strength`**（附注）：**附注**：经典 `3 R` 从高斯相空间均分真正推导而非假设，且 Einstein、三支声子与 Debye 三类模型均证得严格亚经典性、高温 `3 R` 极限与低温趋零；但（i）已证公开定理 `modelAssumptions_bridge` 未在 `formalization.yaml` 中登记，（ii）模块头部注释引用的 `oscillatorEnergy_eq` 为 `private` 引理，（iii）Debye 低温仅证趋零，未证明或宣称 `T³` 标度律及系数。
- **`boundaries`**：仅限独立固定频率谐振子模，不含非谐性、电子热容、热膨胀（`C_p - C_V`）或 Debye 低温 `T³` 渐近系数。`ModelAssumptions.atoms` 为正实标量，摩尔定理另采用 `Foundations.Units` 的 SI 常数。`modelAssumptions_bridge` 在源码公开但未列入 `verified_declarations`。
- **`evidence`**：一手文献：Petit & Dulong (1819)；Einstein, *Ann. Phys.* 327 (1907) 180–190；Debye, *Ann. Phys.* 344 (1912) 789–839；Kittel & Kroemer, *Thermal Physics*, 第 2 版, 第 2–5 章。`standard_only` 公理档位由仓库 CI 在 `audited_commit`（`620b4b4ba67f82766f1aef1448e9a852e3248c7c`）上认证；双盲语义审稿会话为严格只读源码审查，未触发项目重构建。可复现公理复查命令：

```bash
scripts/verify_axioms.sh --profile standard_only ChemPaperLib.MaterialsAndSolidState.DulongPetit \
  ChemPaperLib.MaterialsAndSolidState.DulongPetit.classicalMolarEnergy_gasConstant ChemPaperLib.MaterialsAndSolidState.DulongPetit.dulongPetit_molar_heat_capacity ChemPaperLib.MaterialsAndSolidState.DulongPetit.modePartition_eq_tsum \
  ChemPaperLib.MaterialsAndSolidState.DulongPetit.modeMeanEnergy_eq_neg_deriv_log_partition ChemPaperLib.MaterialsAndSolidState.DulongPetit.hasDerivAt_modeMeanEnergy ChemPaperLib.MaterialsAndSolidState.DulongPetit.einsteinFactor_lt_one \
  ChemPaperLib.MaterialsAndSolidState.DulongPetit.molarEinstein_lt_dulongPetit ChemPaperLib.MaterialsAndSolidState.DulongPetit.molarEinstein_tendsto_dulongPetit ChemPaperLib.MaterialsAndSolidState.DulongPetit.molarEinstein_tendsto_zero \
  ChemPaperLib.MaterialsAndSolidState.DulongPetit.molarPhonon_lt_dulongPetit ChemPaperLib.MaterialsAndSolidState.DulongPetit.molarPhonon_tendsto_dulongPetit ChemPaperLib.MaterialsAndSolidState.DulongPetit.molarPhonon_tendsto_zero \
  ChemPaperLib.MaterialsAndSolidState.DulongPetit.debyeMolarHeatCapacity_lt_dulongPetit ChemPaperLib.MaterialsAndSolidState.DulongPetit.debyeMolarHeatCapacity_tendsto_dulongPetit ChemPaperLib.MaterialsAndSolidState.DulongPetit.debyeMolarHeatCapacity_tendsto_zero \
  ChemPaperLib.MaterialsAndSolidState.DulongPetit.modelAssumptions_nonempty
```

### SA-M4-W10-OsmoticVirial-v1

```yaml
record_id: SA-M4-W10-OsmoticVirial-v1
audit_kind: catalog_entry
entry_id: M4-W10-OsmoticVirial
module: ChemPaperLib/PolymerAndSoftMatter/OsmoticVirial.lean
watched_files:
  - ChemPaperLib/PolymerAndSoftMatter/OsmoticVirial.lean
  - ChemPaperLib/Foundations/Premises.lean
  - ChemPaperLib/PolymerAndSoftMatter/FloryHuggins.lean
  - lake-manifest.json
  - lean-toolchain
audited_commit: 620b4b4ba67f82766f1aef1448e9a852e3248c7c
scope: full_registered_decls
derived_status: current
auditors:
  claude_opus_5_5: verified_with_caveats
  gpt_6_2_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 16
audited_declarations:
  - ChemPaperLib.PolymerAndSoftMatter.OsmoticVirial.solventPotential_eq_freeEnergy_sub
  - ChemPaperLib.PolymerAndSoftMatter.OsmoticVirial.solventPotential_hasDerivAt_totalFreeEnergy
  - ChemPaperLib.PolymerAndSoftMatter.OsmoticVirial.osmoticPressure_eq_iff_equilibrium
  - ChemPaperLib.PolymerAndSoftMatter.OsmoticVirial.osmoticPressure_zero
  - ChemPaperLib.PolymerAndSoftMatter.OsmoticVirial.logTail_abs_le
  - ChemPaperLib.PolymerAndSoftMatter.OsmoticVirial.osmoticPressure_virial
  - ChemPaperLib.PolymerAndSoftMatter.OsmoticVirial.osmoticPressure_virial_factored
  - ChemPaperLib.PolymerAndSoftMatter.OsmoticVirial.osmoticPressure_remainder_bound
  - ChemPaperLib.PolymerAndSoftMatter.OsmoticVirial.secondVirial_pos_iff
  - ChemPaperLib.PolymerAndSoftMatter.OsmoticVirial.secondVirial_zero_iff
  - ChemPaperLib.PolymerAndSoftMatter.OsmoticVirial.secondVirial_neg_iff
  - ChemPaperLib.PolymerAndSoftMatter.OsmoticVirial.idealPressure_strictMono
  - ChemPaperLib.PolymerAndSoftMatter.OsmoticVirial.osmoticPressure_hasDerivAt_zero
  - ChemPaperLib.PolymerAndSoftMatter.OsmoticVirial.reducedPressure_tendsto_inv_molarMass
  - ChemPaperLib.PolymerAndSoftMatter.OsmoticVirial.osmoticPressure_div_ideal_tendsto_one
  - ChemPaperLib.PolymerAndSoftMatter.OsmoticVirial.modelAssumptions_nonempty
```

- **`checks.symbol`**：16 条已登记 FQN 均在 `ChemPaperLib.PolymerAndSoftMatter.OsmoticVirial` 中唯一对应公开定理，零 `sorry`/`axiom`/`native_decide`。`chainSites = v̄ M_n / V_1`、`solventPotential N χ φ = log(1 - φ) + (1 - 1/N) φ + χ φ²`（经 `solventPotential_eq_freeEnergy_sub` 与 `solventPotential_hasDerivAt_totalFreeEnergy` 与 `FloryHuggins` 的 `f - φ f'` 对齐）、`osmoticPressure = -(R T / V_1) · solventPotential`、`idealPressure = R T c / M_n` 及质量浓度约定下的第二维里系数 `secondVirial = v̄²(1/2 - χ)/V_1` 均符合 Flory 聚合物渗透压标准表述。`osmoticPressure_virial`、`osmoticPressure_virial_factored`、`logTail_abs_le`、`osmoticPressure_remainder_bound`、`secondVirial_{pos,zero,neg}_iff`、`idealPressure_strictMono`、`osmoticPressure_hasDerivAt_zero`、`reducedPressure_tendsto_inv_molarMass`、`osmoticPressure_div_ideal_tendsto_one` 与 `modelAssumptions_nonempty` 均准确成立。源码中另有 1 条已证公开定理 `modelAssumptions_bridge` 未列入 16 条已登记声明。
- **`checks.premises`**：`solventPotential_*` 要求 `0 < N` 且 `φ ∈ (0, 1)`（区间外 `Real.log` 全函数化破坏导数恒等式）；`osmoticPressure_virial` 利用非零 `v̄, M_n, V_1` 对任意实 `c` 给出精确代数分拆；`osmoticPressure_virial_factored` 另需 `0 < c`；`logTail_abs_le` 需 `|φ| < 1`，`osmoticPressure_remainder_bound` 需 `0 ≤ c` 且 `v̄ c < 1`（`φ = 1` 时 `logTail = -3/2` 而右端全函数化为 `0`；`φ = 3/2` 时右端为负）。`secondVirial_*_iff` 仅需 `v̄, V_1 > 0`（`v̄ = 0` 使任意 `χ` 下 `A_2 = 0`）；稀释右极限要求 `0 < R, T, M_n, V_1, v̄`。`modelAssumptions_nonempty` 在 `R = T = M_n = V_1 = v̄ = 1, χ = 0` 处见证继承自 `ThermalState` 的 `ModelAssumptions` 非空。
- **`checks.strength`**（附注）：**附注**：维里展开、`0 ≤ φ < 1` 余项界、`χ = 1/2` 处的 `A_2` 符号三分法以及两条 `c → 0⁺` 理想稀释极限均完整证明；但（i）已证公开定理 `modelAssumptions_bridge` 未在 `formalization.yaml` 中登记，（ii）`osmoticPressure_eq_iff_equilibrium` 仅是定义式的线性重排（仅用 `V_1 ≠ 0`），并非独立热力学平衡推导，（iii）严格单调仅登记于 `idealPressure` 而非实际 `osmoticPressure`（单位参数且 `χ = 3` 时 `Π'(1/2) = -1 < 0`）。
- **`boundaries`**：限于不可压缩二元 Flory–Huggins 晶格、常 `χ` 与固定偏比容 `v̄`（不含三元相互作用、多分散或聚电解质）；`secondVirial` 为质量浓度 `A_2` 而非数浓度 `B_2`。代数分拆对全体实数成立，误差控制限于 `0 ≤ v̄ c < 1`。`modelAssumptions_bridge` 在源码公开但未登记。
- **`evidence`**：一手文献：Huggins, *Ann. N.Y. Acad. Sci.* 43 (1942) 1–32；Flory, *Principles of Polymer Chemistry* (1953), 第 XII 章。`standard_only` 公理档位由仓库 CI 在 `audited_commit` （`620b4b4ba67f82766f1aef1448e9a852e3248c7c`）上认证；双盲语义审稿会话为严格只读源码审查，未触发项目重构建。可复现公理复查命令：

```bash
scripts/verify_axioms.sh --profile standard_only ChemPaperLib.PolymerAndSoftMatter.OsmoticVirial \
  ChemPaperLib.PolymerAndSoftMatter.OsmoticVirial.solventPotential_eq_freeEnergy_sub ChemPaperLib.PolymerAndSoftMatter.OsmoticVirial.solventPotential_hasDerivAt_totalFreeEnergy ChemPaperLib.PolymerAndSoftMatter.OsmoticVirial.osmoticPressure_eq_iff_equilibrium \
  ChemPaperLib.PolymerAndSoftMatter.OsmoticVirial.osmoticPressure_zero ChemPaperLib.PolymerAndSoftMatter.OsmoticVirial.logTail_abs_le ChemPaperLib.PolymerAndSoftMatter.OsmoticVirial.osmoticPressure_virial \
  ChemPaperLib.PolymerAndSoftMatter.OsmoticVirial.osmoticPressure_virial_factored ChemPaperLib.PolymerAndSoftMatter.OsmoticVirial.osmoticPressure_remainder_bound ChemPaperLib.PolymerAndSoftMatter.OsmoticVirial.secondVirial_pos_iff \
  ChemPaperLib.PolymerAndSoftMatter.OsmoticVirial.secondVirial_zero_iff ChemPaperLib.PolymerAndSoftMatter.OsmoticVirial.secondVirial_neg_iff ChemPaperLib.PolymerAndSoftMatter.OsmoticVirial.idealPressure_strictMono \
  ChemPaperLib.PolymerAndSoftMatter.OsmoticVirial.osmoticPressure_hasDerivAt_zero ChemPaperLib.PolymerAndSoftMatter.OsmoticVirial.reducedPressure_tendsto_inv_molarMass ChemPaperLib.PolymerAndSoftMatter.OsmoticVirial.osmoticPressure_div_ideal_tendsto_one \
  ChemPaperLib.PolymerAndSoftMatter.OsmoticVirial.modelAssumptions_nonempty
```

### SA-M3-FloryHuggins-v1

```yaml
record_id: SA-M3-FloryHuggins-v1
audit_kind: catalog_entry
entry_id: M3-FloryHuggins
module: ChemPaperLib/PolymerAndSoftMatter/FloryHuggins.lean
watched_files:
  - ChemPaperLib/PolymerAndSoftMatter/FloryHuggins.lean
  - ChemPaperLib/Foundations/JensenConvexity.lean
  - lake-manifest.json
  - lean-toolchain
audited_commit: 620b4b4ba67f82766f1aef1448e9a852e3248c7c
scope: full_registered_decls
derived_status: current
auditors:
  claude_opus_5_5: verified_with_caveats
  gpt_6_2_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 24
audited_declarations:
  - ChemPaperLib.PolymerAndSoftMatter.FloryHuggins.hasDerivAt_fhFreeEnergy
  - ChemPaperLib.PolymerAndSoftMatter.FloryHuggins.hasDerivAt_fhDeriv1
  - ChemPaperLib.PolymerAndSoftMatter.FloryHuggins.hasDerivAt_fhDeriv2
  - ChemPaperLib.PolymerAndSoftMatter.FloryHuggins.fhDeriv2_nonneg_iff
  - ChemPaperLib.PolymerAndSoftMatter.FloryHuggins.fhDeriv2_pos_iff
  - ChemPaperLib.PolymerAndSoftMatter.FloryHuggins.fhDeriv2_neg_iff
  - ChemPaperLib.PolymerAndSoftMatter.FloryHuggins.phiCrit_mem_Ioo
  - ChemPaperLib.PolymerAndSoftMatter.FloryHuggins.chiSpinodal_sub_chiCrit
  - ChemPaperLib.PolymerAndSoftMatter.FloryHuggins.chiCrit_le_chiSpinodal
  - ChemPaperLib.PolymerAndSoftMatter.FloryHuggins.chiSpinodal_eq_chiCrit_iff
  - ChemPaperLib.PolymerAndSoftMatter.FloryHuggins.fhDeriv3_phiCrit
  - ChemPaperLib.PolymerAndSoftMatter.FloryHuggins.phiCrit_one
  - ChemPaperLib.PolymerAndSoftMatter.FloryHuggins.chiCrit_one
  - ChemPaperLib.PolymerAndSoftMatter.FloryHuggins.convexOn_fhFreeEnergy_of_le_chiCrit
  - ChemPaperLib.PolymerAndSoftMatter.FloryHuggins.strictConvexOn_fhFreeEnergy_of_lt_chiCrit
  - ChemPaperLib.PolymerAndSoftMatter.FloryHuggins.exists_spinodal_interval_of_chiCrit_lt
  - ChemPaperLib.PolymerAndSoftMatter.FloryHuggins.lattice_contact_enthalpy_per_site
  - ChemPaperLib.PolymerAndSoftMatter.FloryHuggins.floryMeanField_ratio_eq
  - ChemPaperLib.PolymerAndSoftMatter.FloryHuggins.stirling_log_choose_per_site_tendsto
  - ChemPaperLib.PolymerAndSoftMatter.FloryHuggins.floryHuggins_combinatorial_entropy_tendsto
  - ChemPaperLib.PolymerAndSoftMatter.FloryHuggins.floryHuggins_freeEnergy_thermodynamic_limit
  - ChemPaperLib.PolymerAndSoftMatter.FloryHuggins.singlePhase_unique_min_of_lt_chiCrit
  - ChemPaperLib.PolymerAndSoftMatter.FloryHuggins.commonTangent_requires_supercritical_chi
  - ChemPaperLib.PolymerAndSoftMatter.FloryHuggins.firstPrinciples_floryHuggins_witness
```

- **`checks.symbol`**：24 条已登记 FQN 均在 `ChemPaperLib.PolymerAndSoftMatter.FloryHuggins` 中唯一对应公开定理（源码无未登记公开定理；`fhFreeEnergy`/`fhDeriv1–3` 为 `mixingFreeEnergy*` 的公开 `abbrev`），零 `sorry`/`axiom`/`native_decide`。每格点（`k_B T` 单位）混合自由能 `mixingFreeEnergy N χ φ = (φ/N) log φ + (1 - φ) log(1 - φ) + χ φ(1 - φ)`、一至三阶导数、旋节线 `chiSpinodal = ½(1/(Nφ) + 1/(1 - φ))` 及唯一临界共溶点 `phiCrit = 1/(1 + √N)`、`chiCrit = ½(1 + 1/√N)²`（`fhDeriv3_phiCrit = 0`、`N = 1` 特化 `(1/2, 2)`）均与标准 Flory–Huggins 理论一致，并涵盖凸性（`χ ≤ χ_c`）、严格凸性（`χ < χ_c`）、超临界旋节负曲率区间（`χ > χ_c`）、Stirling 热力学极限熵与自由能收敛、`singlePhase_unique_min_of_lt_chiCrit`、`commonTangent_requires_supercritical_chi` 与 `firstPrinciples_floryHuggins_witness`。
- **`checks.premises`**：各阶导数定理要求 `0 < N` 与 `φ ∈ (0, 1)`（端点对数奇异）；`fhDeriv2_*_iff` 为无前提代数等价；临界点恒等式要求 `0 < N`（`N = 0` 时 `phiCrit = 1`，`φ = 2` 破坏 `chiCrit_le_chiSpinodal`）；凸性与旋节区间定理取 `N ≥ 1`（用于 `N > 0`）及相应 `χ` 阈值（`N = 1, χ = 3` 在 `1/2` 处曲率 `-2`；`χ = 2` 无负曲率点）。有限格比值 `floryMeanField_ratio_eq` 要求 `0 < N, np, cEff` 且允许 `ns = 0`（`cEff = 0` 破坏等式）；Stirling 热力学极限相关定理则要求正整数 `N, n_s0, n_p0` 及 `cEff > 0`。等斜率前提非空（如 `N = 1, χ = 2 ln 3` 在 `1/4` 与 `3/4` 处均有 `f' = 0`）。
- **`checks.strength`**（附注）：**附注**：连续 Flory–Huggins 泛函、唯一旋节极小点 `(φ_c, χ_c)`、亚临界凸性、超临界旋节不稳及热力学极限收敛均完整证明；但（i）有限格组合权重（`floryMeanField_ratio_eq`）采用已披露的逐节更新空位率变体，在有限格数 `M` 下与 Flory 原文固定空位计数不同（单二聚体加单溶剂格点为 `2` 对 `3/2`，热力学极限一致），（ii）`commonTangent_requires_supercritical_chi` 仅证两互异内点等斜率必推出 `χ_c < χ`，不含双节线存在或等割线共切构造（等斜率本身不蕴含共切线，如 `x³ - x` 在 `±1`），（iii）`singlePhase_unique_min_of_lt_chiCrit` 仅证至多一个极小点，不构造极小点存在性。
- **`boundaries`**：不可压缩二元平均场晶格，随机混合接触频率直接写入 `lattice_contact_enthalpy_per_site` 定义；不含自回避链关联、多分散性、多组分体系或双节线两相共存组成构造。
- **`evidence`**：一手文献：Huggins, *J. Chem. Phys.* 9 (1941) 440；Flory, *J. Chem. Phys.* 10 (1942) 51–61；de Gennes, *Scaling Concepts in Polymer Physics* (1979), 第 III 章。`standard_only` 公理档位由仓库 CI 在 `audited_commit` （`620b4b4ba67f82766f1aef1448e9a852e3248c7c`）上认证；双盲语义审稿会话为严格只读源码审查，未触发项目重构建。可复现公理复查命令：

```bash
scripts/verify_axioms.sh --profile standard_only ChemPaperLib.PolymerAndSoftMatter.FloryHuggins \
  ChemPaperLib.PolymerAndSoftMatter.FloryHuggins.hasDerivAt_fhFreeEnergy ChemPaperLib.PolymerAndSoftMatter.FloryHuggins.hasDerivAt_fhDeriv1 ChemPaperLib.PolymerAndSoftMatter.FloryHuggins.hasDerivAt_fhDeriv2 \
  ChemPaperLib.PolymerAndSoftMatter.FloryHuggins.fhDeriv2_nonneg_iff ChemPaperLib.PolymerAndSoftMatter.FloryHuggins.fhDeriv2_pos_iff ChemPaperLib.PolymerAndSoftMatter.FloryHuggins.fhDeriv2_neg_iff \
  ChemPaperLib.PolymerAndSoftMatter.FloryHuggins.phiCrit_mem_Ioo ChemPaperLib.PolymerAndSoftMatter.FloryHuggins.chiSpinodal_sub_chiCrit ChemPaperLib.PolymerAndSoftMatter.FloryHuggins.chiCrit_le_chiSpinodal \
  ChemPaperLib.PolymerAndSoftMatter.FloryHuggins.chiSpinodal_eq_chiCrit_iff ChemPaperLib.PolymerAndSoftMatter.FloryHuggins.fhDeriv3_phiCrit ChemPaperLib.PolymerAndSoftMatter.FloryHuggins.phiCrit_one \
  ChemPaperLib.PolymerAndSoftMatter.FloryHuggins.chiCrit_one ChemPaperLib.PolymerAndSoftMatter.FloryHuggins.convexOn_fhFreeEnergy_of_le_chiCrit ChemPaperLib.PolymerAndSoftMatter.FloryHuggins.strictConvexOn_fhFreeEnergy_of_lt_chiCrit \
  ChemPaperLib.PolymerAndSoftMatter.FloryHuggins.exists_spinodal_interval_of_chiCrit_lt ChemPaperLib.PolymerAndSoftMatter.FloryHuggins.lattice_contact_enthalpy_per_site ChemPaperLib.PolymerAndSoftMatter.FloryHuggins.floryMeanField_ratio_eq \
  ChemPaperLib.PolymerAndSoftMatter.FloryHuggins.stirling_log_choose_per_site_tendsto ChemPaperLib.PolymerAndSoftMatter.FloryHuggins.floryHuggins_combinatorial_entropy_tendsto ChemPaperLib.PolymerAndSoftMatter.FloryHuggins.floryHuggins_freeEnergy_thermodynamic_limit \
  ChemPaperLib.PolymerAndSoftMatter.FloryHuggins.singlePhase_unique_min_of_lt_chiCrit ChemPaperLib.PolymerAndSoftMatter.FloryHuggins.commonTangent_requires_supercritical_chi ChemPaperLib.PolymerAndSoftMatter.FloryHuggins.firstPrinciples_floryHuggins_witness
```

### SA-M4-W16-TransitionStateTheory-v1

```yaml
record_id: SA-M4-W16-TransitionStateTheory-v1
audit_kind: catalog_entry
entry_id: M4-W16-TransitionStateTheory
module: ChemPaperLib/Kinetics/TransitionStateTheory.lean
watched_files:
  - ChemPaperLib/Kinetics/TransitionStateTheory.lean
  - ChemPaperLib/Foundations/Premises.lean
  - ChemPaperLib/Kinetics/CollisionTheory.lean
  - lake-manifest.json
  - lean-toolchain
audited_commit: 620b4b4ba67f82766f1aef1448e9a852e3248c7c
scope: full_registered_decls
derived_status: current
auditors:
  claude_opus_5_5: verified_with_caveats
  gpt_6_2_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 15
audited_declarations:
  - ChemPaperLib.Kinetics.TransitionStateTheory.normalFlux_eq
  - ChemPaperLib.Kinetics.TransitionStateTheory.surfaceRate_eq_partition
  - ChemPaperLib.Kinetics.TransitionStateTheory.partitionRate_unit_condition
  - ChemPaperLib.Kinetics.TransitionStateTheory.surfaceRate_eq_eyring
  - ChemPaperLib.Kinetics.TransitionStateTheory.activationGibbs_decomposition
  - ChemPaperLib.Kinetics.TransitionStateTheory.eyringPlot_affine_iff
  - ChemPaperLib.Kinetics.TransitionStateTheory.eyringPlot_hasDerivAt
  - ChemPaperLib.Kinetics.TransitionStateTheory.activationEntropy_from_intercept
  - ChemPaperLib.Kinetics.TransitionStateTheory.transmission_entropy_counterexample
  - ChemPaperLib.Kinetics.TransitionStateTheory.variableBarrier_nonaffine
  - ChemPaperLib.Kinetics.TransitionStateTheory.apparentActivationEnergy_eq
  - ChemPaperLib.Kinetics.TransitionStateTheory.collisionRate_eq_iff
  - ChemPaperLib.Kinetics.TransitionStateTheory.microscopicReversibility
  - ChemPaperLib.Kinetics.TransitionStateTheory.detailedBalance_iff
  - ChemPaperLib.Kinetics.TransitionStateTheory.modelAssumptions_nonempty
```

- **`checks.symbol`**：15 条已登记 FQN 均在 `ChemPaperLib.Kinetics.TransitionStateTheory` 中唯一对应公开定理，零 `sorry`/`axiom`/`native_decide`。单向高斯通量 `normalFlux = ∫₀^∞ (p/m) exp(-p²/(2 m k_B T)) dp = k_B T` （`normalFlux_eq`）、准平衡配分速率 `surfaceRate_eq_partition` 与 `partitionRate_unit_condition`、`activationGibbs = -R T log(q‡/q)` 下的 `surfaceRate_eq_eyring`、`activationGibbs_decomposition`、Eyring 图仿射与局部切线定理（`eyringPlot_affine_iff`、`eyringPlot_hasDerivAt`、`activationEntropy_from_intercept`）、不可辨识与非线性反例（`transmission_entropy_counterexample`、`variableBarrier_nonaffine`）、表观活化能 `apparentActivationEnergy_eq`（`E_a = ΔH‡ + R T`）、`collisionRate_eq_iff`、`microscopicReversibility`、`detailedBalance_iff` 与 `modelAssumptions_nonempty` 均符合 Eyring 过渡态理论。源码中另有 1 条已证公开定理 `modelAssumptions_bridge` 未列入 15 条已登记声明。
- **`checks.premises`**：`normalFlux_eq` 要求 `0 < k_B, T, m`（`m = 0` 使 Lean 被积函数退化为 `0`）；`surfaceRate_eq_partition` 消费 `ModelAssumptions` 中的准平衡 `surface · q_R = reactant · q‡`（无准平衡则粒子数比与 `q‡/q` 脱钩）；`partitionRate_unit_condition` 证明 `rate = ideal ↔ κ = 1` 与 `rate < ideal ↔ κ < 1`（用到 `0 < qSurface`）；`activationGibbs_decomposition` 将 `q‡/q = exp(ΔS‡/R) exp(-ΔH‡/(RT))` 作为显式输入；`eyringPlot_affine_iff` 仅要求正前因子 `κ k_B / h` 与 `0 < R, x`（无求导假设），而 `eyringPlot_hasDerivAt` 与 `activationEntropy_from_intercept` 另需 `HasDerivAt G (-S) x⁻¹`；`microscopicReversibility` 要求正共用前因子与 `0 < T`（`κ = 0` 使速率比为 `0`，不含活度参数 `a`），而 `detailedBalance_iff` 另需 `0 < a`（`a = b = 0` 破坏比值等价）；`collisionRate_eq_iff` 在 `R = N k_B, H = N E` 与 `0 < k_B, T, N, m`、`0 ≤ E` 下消去 Boltzmann 因子（未要求 `κ, h, σ, n > 0`）。`modelAssumptions_nonempty` 在 `κ = 1/2` 处见证非空（实际速率 `1/2` 对理想值 `1`）。
- **`checks.strength`**（附注）：**附注**：Eyring 速率从真实半轴高斯通量积分与准平衡导出，且 `transmission_entropy_counterexample`（`(κ, ΔS‡) = (e⁻¹, 1)` 对 `(1, 0)`）给出了仅凭 Eyring 图截距无法分离 `κ` 与 `ΔS‡` 的精确反例；但（i）已证公开定理 `modelAssumptions_bridge`（打包 `0 ≤ rate ≤ ideal`）未在 `formalization.yaml` 中登记，（ii）无校正配分公式仅在单位透射 `κ = 1` 与显式准平衡下精确成立，（iii）`activationGibbs_decomposition` 预设了配分比指数分解。
- **`boundaries`**：经典可分离反应坐标与标量透射系数 `κ ∈ [0, 1]`；不含量子隧穿、超越标量 `κ` 的重穿越以及 `E_a = ΔH‡ + R T` 中的变温标准态体积修正。`microscopicReversibility` 假定正逆共用同一鞍点与尝试前因子（正逆 `κ` 不同即失效）。`κ = 0` 不适用对数 Eyring 图。`modelAssumptions_bridge` 在源码公开但未登记。
- **`evidence`**：一手文献：Eyring, *J. Chem. Phys.* 3 (1935) 107–115；Laidler & King, *J. Phys. Chem.* 87 (1983) 2657–2664。`standard_only` 公理档位由仓库 CI 在 `audited_commit`（`620b4b4ba67f82766f1aef1448e9a852e3248c7c`）上认证；双盲语义审稿会话为严格只读源码审查，未触发项目重构建。可复现公理复查命令：

```bash
scripts/verify_axioms.sh --profile standard_only ChemPaperLib.Kinetics.TransitionStateTheory \
  ChemPaperLib.Kinetics.TransitionStateTheory.normalFlux_eq ChemPaperLib.Kinetics.TransitionStateTheory.surfaceRate_eq_partition ChemPaperLib.Kinetics.TransitionStateTheory.partitionRate_unit_condition \
  ChemPaperLib.Kinetics.TransitionStateTheory.surfaceRate_eq_eyring ChemPaperLib.Kinetics.TransitionStateTheory.activationGibbs_decomposition ChemPaperLib.Kinetics.TransitionStateTheory.eyringPlot_affine_iff \
  ChemPaperLib.Kinetics.TransitionStateTheory.eyringPlot_hasDerivAt ChemPaperLib.Kinetics.TransitionStateTheory.activationEntropy_from_intercept ChemPaperLib.Kinetics.TransitionStateTheory.transmission_entropy_counterexample \
  ChemPaperLib.Kinetics.TransitionStateTheory.variableBarrier_nonaffine ChemPaperLib.Kinetics.TransitionStateTheory.apparentActivationEnergy_eq ChemPaperLib.Kinetics.TransitionStateTheory.collisionRate_eq_iff \
  ChemPaperLib.Kinetics.TransitionStateTheory.microscopicReversibility ChemPaperLib.Kinetics.TransitionStateTheory.detailedBalance_iff ChemPaperLib.Kinetics.TransitionStateTheory.modelAssumptions_nonempty
```

### SA-M5-W33-DetailedBalance-v1

```yaml
record_id: SA-M5-W33-DetailedBalance-v1
audit_kind: catalog_entry
entry_id: M5-W33-DetailedBalance
module: ChemPaperLib/Kinetics/DetailedBalance.lean
watched_files:
  - ChemPaperLib/Kinetics/DetailedBalance.lean
  - ChemPaperLib/Dynamics/DetailedBalance.lean
  - ChemPaperLib/Kinetics/EquilibriumFromKinetics.lean
  - lake-manifest.json
  - lean-toolchain
audited_commit: 620b4b4ba67f82766f1aef1448e9a852e3248c7c
scope: full_registered_decls
derived_status: current
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_2_astra: verified_faithful
verdict: verified_faithful
audited_declarations_count: 19
audited_declarations:
  - ChemPaperLib.Kinetics.DetailedBalance.balanced_iff_directedChannels
  - ChemPaperLib.Kinetics.DetailedBalance.velocity_eq_massActionVF
  - ChemPaperLib.Kinetics.DetailedBalance.balanced_iff_log
  - ChemPaperLib.Kinetics.DetailedBalance.logCycle_iff_potential
  - ChemPaperLib.Kinetics.DetailedBalance.logCycle_iff_productCycle
  - ChemPaperLib.Kinetics.DetailedBalance.exists_balanced_iff_productCycle
  - ChemPaperLib.Kinetics.DetailedBalance.productCycle_iff_chemicalPotential
  - ChemPaperLib.Kinetics.DetailedBalance.freeEnergy_nonneg
  - ChemPaperLib.Kinetics.DetailedBalance.dissipation_nonneg
  - ChemPaperLib.Kinetics.DetailedBalance.dissipation_eq_zero_iff
  - ChemPaperLib.Kinetics.DetailedBalance.freeEnergy_hasDerivAt
  - ChemPaperLib.Kinetics.DetailedBalance.freeEnergy_deriv_neg
  - ChemPaperLib.Kinetics.DetailedBalance.steady_iff_balanced
  - ChemPaperLib.Kinetics.DetailedBalance.balanced_unique
  - ChemPaperLib.Kinetics.DetailedBalance.steady_unique
  - ChemPaperLib.Kinetics.DetailedBalance.triangle_product_iff
  - ChemPaperLib.Kinetics.DetailedBalance.triangle_closed_walks
  - ChemPaperLib.Kinetics.DetailedBalance.triangle_consistent
  - ChemPaperLib.Kinetics.DetailedBalance.triangle_inconsistent
```

- **`checks.symbol`**：19 条已登记 FQN 均在 `ChemPaperLib.Kinetics.DetailedBalance` 中唯一对应公开定理（源码无未登记公开定理；`stoichMap` 为 `ReactionNetwork.columnMap` 的 `abbrev`），零 `sorry`/`axiom`/`native_decide`。`balanced_iff_directedChannels` 与 `velocity_eq_massActionVF` 将成对可逆通道（`R ⊕ R`）对接至 `ReactionNetwork`；`balanced_iff_log`、`logCycle_iff_potential`（Fredholm 对偶）、`logCycle_iff_productCycle`（实核 Wegscheider 乘积条件 `∏ K_r^{v_r} = 1`）、`exists_balanced_iff_productCycle` 与 `productCycle_iff_chemicalPotential` 完整确立循环条件、正细致平衡态存在与标准化学势存在三者等价。Horn–Jackson 自由能与耗散（`freeEnergy_nonneg`、`dissipation_nonneg`、`dissipation_eq_zero_iff`、`freeEnergy_hasDerivAt`、`freeEnergy_deriv_neg`）、`steady_iff_balanced`、相容类唯一性（`balanced_unique`、`steady_unique`）及单分子三角形定理（`triangle_product_iff`、`triangle_closed_walks`、`triangle_consistent`、`triangle_inconsistent`）均与文献严格一致。
- **`checks.premises`**：要求有限物种/反应集与严格正可逆速率 `RatePair`。`balanced_iff_log` 与耗散引理要求 `IsPos x`（`A ⇌ B` 上 `x = (0, 0)` 满足全函数化对数等式却非正态；正通量零而逆通量正时 `Real.log 0 = 0` 使单项变负）。`productCycle_iff_chemicalPotential` 需 `0 < R, T`（`R T = 0` 破坏 `K = 2`）。`freeEnergy_hasDerivAt`、`freeEnergy_deriv_neg`、`steady_iff_balanced` 与 `steady_unique` 需细致平衡参照态 `hr`（无 `hr` 时顺向 `2`、逆向 `1` 的三角形在 `(1, 1, 1)` 速度为零却通道失衡）；唯一性定理需同一 `PosCompatClass`（单位速率 `A ⇌ B` 有 `(1, 1)` 与 `(2, 2)` 两个不同相容类的平衡）。`triangle_consistent`（`(2, 1), (3, 1), (1, 6)`，平衡态 `(1, 2, 6)`）与 `triangle_inconsistent`（`(2, 1), (3, 1), (1, 5)`）分别见证正反两侧。
- **`checks.strength`**：在完整实计量核 `ker stoichMap`（强于简单图圈）上建立 Wegscheider 条件、正细致平衡与标准化学势的双向等价，并在参照态下证明自由能沿正 ODE 解非增且在非平衡态（`¬ Balanced`）严格递减（在正细致平衡态处耗散与自由能导数均为零）、正稳态等价于细致平衡及同相容类唯一性。
- **`boundaries`**：限于严格正浓度与严格正可逆质量作用速率（不含边界定态）。唯一性仅证每类至多一个正平衡/稳态，未证每类存在性或一般渐近收敛。Markov 生成元闭游走联系（`triangle_closed_walks`）仅为单分子三态三角形上的单向蕴涵。
- **`evidence`**：一手文献：Wegscheider, *Z. phys. Chem.* 39 (1901) 257–303 / *Monatsh. Chem.* 22 (1901) 849–906；Horn & Jackson, *Arch. Rational Mech. Anal.* 47 (1972) 81–116。`standard_only` 公理档位由仓库 CI 在 `audited_commit`（`620b4b4ba67f82766f1aef1448e9a852e3248c7c`）上认证；双盲语义审稿会话为严格只读源码审查，未触发项目重构建。可复现公理复查命令：

```bash
scripts/verify_axioms.sh --profile standard_only ChemPaperLib.Kinetics.DetailedBalance \
  ChemPaperLib.Kinetics.DetailedBalance.balanced_iff_directedChannels ChemPaperLib.Kinetics.DetailedBalance.velocity_eq_massActionVF ChemPaperLib.Kinetics.DetailedBalance.balanced_iff_log \
  ChemPaperLib.Kinetics.DetailedBalance.logCycle_iff_potential ChemPaperLib.Kinetics.DetailedBalance.logCycle_iff_productCycle ChemPaperLib.Kinetics.DetailedBalance.exists_balanced_iff_productCycle \
  ChemPaperLib.Kinetics.DetailedBalance.productCycle_iff_chemicalPotential ChemPaperLib.Kinetics.DetailedBalance.freeEnergy_nonneg ChemPaperLib.Kinetics.DetailedBalance.dissipation_nonneg \
  ChemPaperLib.Kinetics.DetailedBalance.dissipation_eq_zero_iff ChemPaperLib.Kinetics.DetailedBalance.freeEnergy_hasDerivAt ChemPaperLib.Kinetics.DetailedBalance.freeEnergy_deriv_neg \
  ChemPaperLib.Kinetics.DetailedBalance.steady_iff_balanced ChemPaperLib.Kinetics.DetailedBalance.balanced_unique ChemPaperLib.Kinetics.DetailedBalance.steady_unique \
  ChemPaperLib.Kinetics.DetailedBalance.triangle_product_iff ChemPaperLib.Kinetics.DetailedBalance.triangle_closed_walks ChemPaperLib.Kinetics.DetailedBalance.triangle_consistent \
  ChemPaperLib.Kinetics.DetailedBalance.triangle_inconsistent
```

### SA-Conjecture-LJ8-GlobalOptimality-v1

```yaml
record_id: SA-Conjecture-LJ8-GlobalOptimality-v1
audit_kind: catalog_entry
entry_id: Conjecture-LJ8-GlobalOptimality
module: Conjectures/LJ8GlobalMin
watched_files:
  - Conjectures/LJ8GlobalMin/LJ8RigidityUniqueness.lean
  - Conjectures/LJ8GlobalMin/LJ8SoundnessKernel.lean
  - Conjectures/LJ8GlobalMin/LJ8SparseGraphExclusion.lean
  - Conjectures/LJ8GlobalMin/LJ8UpperAndSeparation.lean
  - Conjectures/LJ8GlobalMin/Main.lean
  - Conjectures/LJ8GlobalMin/DERIVATION.md
  - Conjectures/LJ8GlobalMin/README.md
  - Conjectures/LJ8GlobalMin/manifest/master_cs_localization_receipt.json
  - Conjectures/LJ8GlobalMin/manifest/master_full_lj8_report.json
  - Conjectures/LJ8GlobalMin/manifest/master_non_cs_manifest.json
  - Conjectures/LJ8GlobalMin/paper/main.tex
  - Conjectures/LJ8GlobalMin/scripts/verify_all_non_cs.py
  - Conjectures/LJ8GlobalMin/scripts/verify_cs_v5.py
  - lake-manifest.json
  - lean-toolchain
audited_commit: 620b4b4ba67f82766f1aef1448e9a852e3248c7c
scope: full_registered_decls
derived_status: current
auditors:
  claude_opus_5_5: verified_with_caveats
  gpt_6_2_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 78
audited_declarations:
  - LJ8SoundnessKernel.ljPair_eq_square
  - LJ8SoundnessKernel.ljPair_ge_neg_one
  - LJ8SoundnessKernel.ljEnergy_dilate
  - LJ8SoundnessKernel.ljEnergy_hasDerivAt_dilate_one
  - LJ8SoundnessKernel.dilation_stationary_of_isLocalExtr
  - LJ8SoundnessKernel.stationary_virial_identity
  - LJ8SoundnessKernel.ljEnergy_virial_shift
  - LJ8SoundnessKernel.edge_inner_eq_sqDist
  - LJ8SoundnessKernel.traceless_tensor_gram_sum_squares
  - LJ8SoundnessKernel.traceless_tensor_gram_psd
  - LJ8SoundnessKernel.collisionFree_iff_pair_positive
  - LJ8SoundnessKernel.lifted_tensor_entry_eq
  - LJ8SoundnessKernel.traceless_tensor_lifted_cut_nonneg
  - LJ8SoundnessKernel.centered_gram_psd
  - LJ8SoundnessKernel.centered_gram_sqDist
  - LJ8SoundnessKernel.centered_gram_trace_sq_le
  - LJ8SoundnessKernel.sum_sqDist
  - LJ8SoundnessKernel.sum_sqDist_sq
  - LJ8SoundnessKernel.rank3_distance_moment_ineq
  - LJ8SoundnessKernel.rank3_distance_moment_ineq_eight
  - LJ8SoundnessKernel.rank3_distance_moment_ineq_seven
  - LJ8SoundnessKernel.lp_dual_certificate_sound
  - LJ8SoundnessKernel.vertex_deletion_sound
  - LJ8SoundnessKernel.ljPair_ge_neg_quarter
  - LJ8SoundnessKernel.vertex_deletion_lower_bound
  - LJ8SoundnessKernel.lj8_zero_long_pair_lower
  - LJ8SoundnessKernel.lj8_zero_long_stationary_energy_gt
  - LJ8SoundnessKernel.lj8_zero_long_stationary_excluded
  - LJ8UpperAndSeparation.lj8_Cs_witness_upper_bound
  - LJ8UpperAndSeparation.lj8_D2d_witness_upper_bound
  - LJ8UpperAndSeparation.ljPair_ge_neg_quarter_iff
  - LJ8UpperAndSeparation.ljPair_ge_neg_quarter_iff_branches
  - LJ8UpperAndSeparation.rmin_9013_eliminates_short_weak
  - LJ8UpperAndSeparation.rmin_9013_weak_sqDist_gt
  - LJ8UpperAndSeparation.ljPair_lt_neg_quarter_of_lt_weak_root
  - LJ8UpperAndSeparation.ljPair_lt_neg_quarter_of_le_qlow
  - LJ8UpperAndSeparation.ljPair_strictMonoOn
  - LJ8UpperAndSeparation.lj8_sublevel_rmin_83647
  - LJ8UpperAndSeparation.lj8_sublevel_rmin_8364
  - LJ8UpperAndSeparation.lj8_sublevel_rmin_5_6
  - LJ8UpperAndSeparation.ljEnergy_hasDerivAt_translateParticle_zero
  - LJ8UpperAndSeparation.stationary_axial_force_balance
  - LJ8SparseGraphExclusion.TracelessCut.sound
  - LJ8SparseGraphExclusion.GramCut.sound
  - LJ8SparseGraphExclusion.RLTCut.sound
  - LJ8SparseGraphExclusion.DualLowerCertificate.sound
  - LJ8SparseGraphExclusion.FarkasCertificate.sound
  - LJ8SparseGraphExclusion.lj8_zero_weak_a_minus_energy_gt
  - LJ8SparseGraphExclusion.lj8_zero_weak_a_minus_excluded
  - LJ8SparseGraphExclusion.lj8_one_weak_a_minus_excluded
  - LJ8RigidityUniqueness.lj8_energy_ge_weak_edge_count
  - LJ8RigidityUniqueness.lj8_at_most_ten_weak_edges
  - LJ8RigidityUniqueness.projector_frobenius_contraction
  - LJ8RigidityUniqueness.gram_from_squared_distances
  - LJ8RigidityUniqueness.gram_frob_le_half_dist_sq
  - LJ8RigidityUniqueness.gram_diff_eq_sym_product
  - LJ8RigidityUniqueness.sym_product_frobenius_lower
  - LJ8RigidityUniqueness.frobNorm_triangle
  - LJ8RigidityUniqueness.procrustes_configuration_gram_lower
  - LJ8RigidityUniqueness.procrustes_cross_gram_square_lower
  - LJ8RigidityUniqueness.procrustes_cross_gram_lower
  - LJ8RigidityUniqueness.procrustes_midpoint_gram_lower
  - LJ8RigidityUniqueness.procrustes_displacement_bound
  - LJ8RigidityUniqueness.procrustes_orthogonal_to_rigid_motions
  - LJ8RigidityUniqueness.taylor_second_order_integral_remainder
  - LJ8RigidityUniqueness.taylor_second_order_integral_coercivity
  - LJ8RigidityUniqueness.gershgorin_posDef
  - LJ8RigidityUniqueness.sliced_hessian_strict_minimum
  - LJ8RigidityUniqueness.certificate_procrustes_constants
  - LJ8RigidityUniqueness.certificate_thirty_two_slice_weights
  - LJ8RigidityUniqueness.certificate_reference_error_margin
  - LJ8RigidityUniqueness.certificate_gram_error_margin
  - LJ8RigidityUniqueness.gram_ref_frob_le
  - LJ8RigidityUniqueness.frobNorm_of_gram_bounds
  - LJ8RigidityUniqueness.distance_error_triangle
  - LJ8RigidityUniqueness.exists_orthogonal_procrustes
  - LJ8RigidityUniqueness.gramReferenceError_eq_double_centering
  - LJ8RigidityUniqueness.lj8_global_uniqueness_assembly
```

- **`checks.symbol`**：78 条已登记 FQN 在 4 个模块中均唯一对应公开 `theorem` 声明（`LJ8SoundnessKernel` 28、`LJ8UpperAndSeparation` 14、`LJ8SparseGraphExclusion` 8［含 5 条独立定理 `TracelessCut.sound`、`GramCut.sound`、`RLTCut.sound`、`DualLowerCertificate.sound`、`FarkasCertificate.sound`］、`LJ8RigidityUniqueness` 28），零 `sorry`/`admit`/`axiom`/`native_decide`，含跨 83 行的 85 处内核求值 `decide +kernel`（`LJ8SparseGraphExclusion.lean:1150, 1534` 两行各含 2 处调用）。涵盖对势代数、virial 与轴向力平衡、强弱边二分、秩-3 距离矩、LP/Farkas/RLT/Gram/无迹张量割可靠性、`C_s`（`E < -396429783843/20000000000`）与 `D_{2d}` 有理上界、弱边至多 10 条、0/1 弱边盒排除、Procrustes 位移界、32 切片 Taylor 积分 Hessian 强制性以及头条组装定理 `lj8_global_uniqueness_assembly`。
- **`checks.premises`**：`lj8_global_uniqueness_assembly` 假设 `hmin : globalMinimizer X`、无碰撞中心化候选 `Y` 满足能量上界、`gramLower (4262231/5000000) (Yᵀ * Y)` 与参考误差界，以及四项外部证书层级前提：`hsep`（分离 `q_ij > (9013/10000)²`）、`hincident`（关联边过滤 `|S| = 1, 2, 3 → ≤ 4, 7, 9`）、`hexclude`（非 `C_s` 弱图排除）、`hleaves`（`C_s` 局部化叶闭）与 32 切片 `SlicedHessianCertificate`（含刚性切片张成、正裕量与平稳性）。仅有理构型 `csConfig`（`ljEnergy csConfig < -19.82148919215 = energyUpper`，`LJ8UpperAndSeparation.lean:47`）见证 `energyUpper` 无碰撞次水平集非空；`d2dConfig` 仅满足自身独立的无碰撞能量上界（`< -19.76529785`，高于 `energyUpper`），且 Lean 源码未同时实例化精确 Krawczyk 平稳点 `Y`、刚性证书与极小元存在性。
- **`checks.strength`**（附注）：**附注**：登记标题已准确限定为“条件全局唯一性组装”。`lj8_global_uniqueness_assembly` 推出 `ljEnergy X = ljEnergy Y ∧ congruent X Y`（模 `S_8 × E(3)`，含反射），Lean 内不含极小元存在量词、点群判定或双侧窄能量区间。`lj8_sublevel_rmin_83647` 另需七粒子能量下界，`0.9013` 分离作为假设进入。
- **`boundaries`**：**已披露的外部信任边界**：无碰撞极小元存在性（论文紧致性论证）、精确平稳点 `Y`、`C_s` 点群、窄能量区间、36 类分离、1,055 张非候选图排除、5,927 节点局部化树及四项外部常数（`L_5, L_6, L_7` 与 `D_8 < 24827/10000`）由论文与精确有理 Python 回放在 Lean 之外完成（有理上界见证 `csConfig` 不同于平稳点 `Y`）。此外，`paper/main.tex` 仍写旧版 `Lean 4.34.1`（当前锁定工具链为 `v4.36.0`）。
- **`evidence`**：一手文献：伴随论文 `Conjectures/LJ8GlobalMin/paper/main.tex`（Zenodo DOI `10.5281/zenodo.25106408`；`DERIVATION.md` §§2、4.2、5；`manifest/master_full_lj8_report.json`）。`standard_only` 公理档位由仓库 CI 在 `audited_commit`（`620b4b4ba67f82766f1aef1448e9a852e3248c7c`）上认证；双盲语义审稿会话为严格只读源码审查，未触发项目重构建或外部 Python 回放。可复现公理复查命令：

```bash
scripts/verify_axioms.sh --profile standard_only Conjectures.LJ8GlobalMin.LJ8SoundnessKernel \
  LJ8SoundnessKernel.ljPair_eq_square LJ8SoundnessKernel.ljPair_ge_neg_one LJ8SoundnessKernel.ljEnergy_dilate \
  LJ8SoundnessKernel.ljEnergy_hasDerivAt_dilate_one LJ8SoundnessKernel.dilation_stationary_of_isLocalExtr LJ8SoundnessKernel.stationary_virial_identity \
  LJ8SoundnessKernel.ljEnergy_virial_shift LJ8SoundnessKernel.edge_inner_eq_sqDist LJ8SoundnessKernel.traceless_tensor_gram_sum_squares \
  LJ8SoundnessKernel.traceless_tensor_gram_psd LJ8SoundnessKernel.collisionFree_iff_pair_positive LJ8SoundnessKernel.lifted_tensor_entry_eq \
  LJ8SoundnessKernel.traceless_tensor_lifted_cut_nonneg LJ8SoundnessKernel.centered_gram_psd LJ8SoundnessKernel.centered_gram_sqDist \
  LJ8SoundnessKernel.centered_gram_trace_sq_le LJ8SoundnessKernel.sum_sqDist LJ8SoundnessKernel.sum_sqDist_sq \
  LJ8SoundnessKernel.rank3_distance_moment_ineq LJ8SoundnessKernel.rank3_distance_moment_ineq_eight LJ8SoundnessKernel.rank3_distance_moment_ineq_seven \
  LJ8SoundnessKernel.lp_dual_certificate_sound LJ8SoundnessKernel.vertex_deletion_sound LJ8SoundnessKernel.ljPair_ge_neg_quarter \
  LJ8SoundnessKernel.vertex_deletion_lower_bound LJ8SoundnessKernel.lj8_zero_long_pair_lower LJ8SoundnessKernel.lj8_zero_long_stationary_energy_gt \
  LJ8SoundnessKernel.lj8_zero_long_stationary_excluded
scripts/verify_axioms.sh --profile standard_only Conjectures.LJ8GlobalMin.LJ8UpperAndSeparation \
  LJ8UpperAndSeparation.lj8_Cs_witness_upper_bound LJ8UpperAndSeparation.lj8_D2d_witness_upper_bound LJ8UpperAndSeparation.ljPair_ge_neg_quarter_iff \
  LJ8UpperAndSeparation.ljPair_ge_neg_quarter_iff_branches LJ8UpperAndSeparation.rmin_9013_eliminates_short_weak LJ8UpperAndSeparation.rmin_9013_weak_sqDist_gt \
  LJ8UpperAndSeparation.ljPair_lt_neg_quarter_of_lt_weak_root LJ8UpperAndSeparation.ljPair_lt_neg_quarter_of_le_qlow LJ8UpperAndSeparation.ljPair_strictMonoOn \
  LJ8UpperAndSeparation.lj8_sublevel_rmin_83647 LJ8UpperAndSeparation.lj8_sublevel_rmin_8364 LJ8UpperAndSeparation.lj8_sublevel_rmin_5_6 \
  LJ8UpperAndSeparation.ljEnergy_hasDerivAt_translateParticle_zero LJ8UpperAndSeparation.stationary_axial_force_balance
scripts/verify_axioms.sh --profile standard_only Conjectures.LJ8GlobalMin.LJ8SparseGraphExclusion \
  LJ8SparseGraphExclusion.TracelessCut.sound LJ8SparseGraphExclusion.GramCut.sound LJ8SparseGraphExclusion.RLTCut.sound \
  LJ8SparseGraphExclusion.DualLowerCertificate.sound LJ8SparseGraphExclusion.FarkasCertificate.sound LJ8SparseGraphExclusion.lj8_zero_weak_a_minus_energy_gt \
  LJ8SparseGraphExclusion.lj8_zero_weak_a_minus_excluded LJ8SparseGraphExclusion.lj8_one_weak_a_minus_excluded
scripts/verify_axioms.sh --profile standard_only Conjectures.LJ8GlobalMin.LJ8RigidityUniqueness \
  LJ8RigidityUniqueness.lj8_energy_ge_weak_edge_count LJ8RigidityUniqueness.lj8_at_most_ten_weak_edges LJ8RigidityUniqueness.projector_frobenius_contraction \
  LJ8RigidityUniqueness.gram_from_squared_distances LJ8RigidityUniqueness.gram_frob_le_half_dist_sq LJ8RigidityUniqueness.gram_diff_eq_sym_product \
  LJ8RigidityUniqueness.sym_product_frobenius_lower LJ8RigidityUniqueness.frobNorm_triangle LJ8RigidityUniqueness.procrustes_configuration_gram_lower \
  LJ8RigidityUniqueness.procrustes_cross_gram_square_lower LJ8RigidityUniqueness.procrustes_cross_gram_lower LJ8RigidityUniqueness.procrustes_midpoint_gram_lower \
  LJ8RigidityUniqueness.procrustes_displacement_bound LJ8RigidityUniqueness.procrustes_orthogonal_to_rigid_motions LJ8RigidityUniqueness.taylor_second_order_integral_remainder \
  LJ8RigidityUniqueness.taylor_second_order_integral_coercivity LJ8RigidityUniqueness.gershgorin_posDef LJ8RigidityUniqueness.sliced_hessian_strict_minimum \
  LJ8RigidityUniqueness.certificate_procrustes_constants LJ8RigidityUniqueness.certificate_thirty_two_slice_weights LJ8RigidityUniqueness.certificate_reference_error_margin \
  LJ8RigidityUniqueness.certificate_gram_error_margin LJ8RigidityUniqueness.gram_ref_frob_le LJ8RigidityUniqueness.frobNorm_of_gram_bounds \
  LJ8RigidityUniqueness.distance_error_triangle LJ8RigidityUniqueness.exists_orthogonal_procrustes LJ8RigidityUniqueness.gramReferenceError_eq_double_centering \
  LJ8RigidityUniqueness.lj8_global_uniqueness_assembly
```

### SA-Conjecture-Be-IonizationBound-v1

```yaml
record_id: SA-Conjecture-Be-IonizationBound-v1
audit_kind: catalog_entry
entry_id: Conjecture-Be-IonizationBound
module: Conjectures/BeIonization
watched_files:
  - Conjectures/BeIonization/Bernstein.lean
  - Conjectures/BeIonization/HomogeneousBe7.lean
  - Conjectures/BeIonization/Main.lean
  - Conjectures/BeIonization/NeutralBeTrial.lean
  - Conjectures/BeIonization/RadialRiccati.lean
  - Conjectures/BeIonization/RiccatiData.lean
  - Conjectures/BeIonization/SpectralFramework.lean
  - Conjectures/BeIonization/DERIVATION.md
  - Conjectures/BeIonization/README.md
  - Conjectures/BeIonization/cert/homogeneous_leaves.json
  - Conjectures/BeIonization/cert/riccati_certs.json
  - Conjectures/BeIonization/paper/main.tex
  - lake-manifest.json
  - lean-toolchain
audited_commit: 620b4b4ba67f82766f1aef1448e9a852e3248c7c
scope: full_registered_decls
derived_status: current
auditors:
  claude_opus_5_5: verified_with_caveats
  gpt_6_2_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 23
audited_declarations:
  - BeIonization.Bernstein.checkBernstein1D_sound
  - BeIonization.Bernstein.shiftPoly_eval
  - BeIonization.Bernstein.shiftPoly_nonneg
  - BeIonization.Bernstein.checkBernstein2D_sound
  - BeIonization.Bernstein.boxes_sound
  - BeIonization.Bernstein.checkSubdivided_sound
  - BeIonization.NeutralBeTrial.orthogonality_moments
  - BeIonization.NeutralBeTrial.orthogonality_1s_2s
  - BeIonization.NeutralBeTrial.slater1s22s2Energy_4_1_eq
  - BeIonization.NeutralBeTrial.neutral_be_upper_bound
  - BeIonization.HomogeneousBe7.minorant_square_nonneg
  - BeIonization.HomogeneousBe7.laplace_legendre_pair_bound
  - BeIonization.HomogeneousBe7.cauchy_pair_bound
  - BeIonization.HomogeneousBe7.constant_screen_ge_seven
  - BeIonization.RadialRiccati.riccatiCertValid_of_check
  - BeIonization.RiccatiData.certS0_valid
  - BeIonization.RiccatiData.certS1_valid
  - BeIonization.RiccatiData.certS2_valid
  - BeIonization.RiccatiData.certP0_valid
  - BeIonization.be_nonbinding_ge_seven
  - BeIonization.be_nonbinding_seven
  - BeIonization.be_nonbinding_eight
  - BeIonization.be_ionization_bound_le_six
```

- **`checks.symbol`**：23 条已登记 FQN 在 6 个模块中均唯一对应公开定理（`Bernstein` 6、`NeutralBeTrial` 4、`HomogeneousBe7` 4、`RadialRiccati` 1、`RiccatiData` 4、`Main` 4；`SpectralFramework.lean` 仅定义接口不含登记定理，`RiccatiData.lean` 另有 12 条未登记数值投影辅助定理），零 `sorry`/`admit`/`axiom`/`native_decide`，含 15 处 `decide +kernel`。其中 19 条为无条件定理（一/二维 Bernstein 检验可靠性、`1s²2s²` Slater–Condon 试探能界 `≤ -289/20`、11 叶双体下界与全部 `N ≥ 7` 的 `4N/7` 常数屏蔽、Riccati 检验器及 4 份 Riccati 超解证书 `certS0/S1/S2/P0_valid`）；`Main.lean` 的 4 条头条定理（`be_nonbinding_ge_seven`、`be_nonbinding_seven`、`be_nonbinding_eight`、`be_ionization_bound_le_six`）组装 `N_c(4) ≤ 6` 上界。
- **`checks.premises`**：`Main.lean` 全部 4 条头条定理均对 `M : AtomicSpectralModel`（`SpectralFramework.lean`，5 个字段：`hvz_mono`、`rayleigh_ritz_1s2_2s2`、承载多体二次移除与 Pauli/Ky Fan 计数的 `quadratic_removal_constant_screen`、`radial_index_mono_ell` 以及将 `RiccatiCertValid c` 映为 `radialNegIndex c.ℓ c.τ ≤ #cuts` 的 `riccati_supersolution`）量化，并代入 `-289/20`、三阈值 `-102/25, -81/100, -2/5` 与裕量 `+49/200`。**`620b4b4b` 源码中不存在 `AtomicSpectralModel` 的 `Nonempty` 见证**。
- **`checks.strength`**（附注）：**附注**：有限维计算层（19 条定理：Bernstein、试探能算术、11 叶屏蔽与 4 份内核验证 Riccati 证书）均为真实无条件证明；但 4 条头条定理以 `AtomicSpectralModel` 为条件，其关键解析字段（`quadratic_removal_constant_screen`、`riccati_supersolution`）仅在论文中证明且 Lean 内无实例见证。`be_ionization_bound_le_six` 精确形式为严格降能 `E N < E (N - 1) → N ≤ 6`（单向上界，不涉及 `N = 5, 6` 是否束缚）。
- **`boundaries`**：**已披露的条件谱接口边界**：多电子 Coulomb 算符 `H_{N,4}`、HVZ 单调性、极小极大/Pauli/Ky Fan 移除与 Sturm 比较未在 Lean 中形式化（登记标题、`README.md` 与 `paper/main.tex` 均已明示）。`DERIVATION.md` 第 16–19 行按负指标结果概括四条 `cert*_valid`，实际需再调用 `M.riccati_supersolution` 才得指标界；`E(0) = 0` 仅见于注释。`paper/main.tex` 仍写旧版 `Lean 4.34.1`（当前锁定 `v4.36.0`）。
- **`evidence`**：一手文献：伴随论文 `Conjectures/BeIonization/paper/main.tex`（Zenodo DOI `10.5281/zenodo.25106414`；`DERIVATION.md` §§2、4.5、5；`README.md`）。`standard_only` 公理档位由仓库 CI 在 `audited_commit` （`620b4b4ba67f82766f1aef1448e9a852e3248c7c`）上认证；双盲语义审稿会话为严格只读源码审查，未触发项目重构建。可复现公理复查命令：

```bash
scripts/verify_axioms.sh --profile standard_only Conjectures.BeIonization.Bernstein \
  BeIonization.Bernstein.checkBernstein1D_sound BeIonization.Bernstein.shiftPoly_eval BeIonization.Bernstein.shiftPoly_nonneg \
  BeIonization.Bernstein.checkBernstein2D_sound BeIonization.Bernstein.boxes_sound BeIonization.Bernstein.checkSubdivided_sound
scripts/verify_axioms.sh --profile standard_only Conjectures.BeIonization.NeutralBeTrial BeIonization.NeutralBeTrial.orthogonality_moments BeIonization.NeutralBeTrial.orthogonality_1s_2s BeIonization.NeutralBeTrial.slater1s22s2Energy_4_1_eq BeIonization.NeutralBeTrial.neutral_be_upper_bound
scripts/verify_axioms.sh --profile standard_only Conjectures.BeIonization.HomogeneousBe7 BeIonization.HomogeneousBe7.minorant_square_nonneg BeIonization.HomogeneousBe7.laplace_legendre_pair_bound BeIonization.HomogeneousBe7.cauchy_pair_bound BeIonization.HomogeneousBe7.constant_screen_ge_seven
scripts/verify_axioms.sh --profile standard_only Conjectures.BeIonization.RadialRiccati BeIonization.RadialRiccati.riccatiCertValid_of_check
scripts/verify_axioms.sh --profile standard_only Conjectures.BeIonization.RiccatiData BeIonization.RiccatiData.certS0_valid BeIonization.RiccatiData.certS1_valid BeIonization.RiccatiData.certS2_valid BeIonization.RiccatiData.certP0_valid
scripts/verify_axioms.sh --profile standard_only Conjectures.BeIonization.Main BeIonization.be_nonbinding_ge_seven BeIonization.be_nonbinding_seven BeIonization.be_nonbinding_eight BeIonization.be_ionization_bound_le_six
```

### SA-Conjecture-Muller-AtomicQ2-PowerThreshold-v1

```yaml
record_id: SA-Conjecture-Muller-AtomicQ2-PowerThreshold-v1
audit_kind: catalog_entry
entry_id: Conjecture-Muller-AtomicQ2-PowerThreshold
module: Conjectures/MullerQ2Atomic
watched_files:
  - Conjectures/MullerQ2Atomic/CHFContinuumDisproof.lean
  - Conjectures/MullerQ2Atomic/Main.lean
  - Conjectures/MullerQ2Atomic/MullerQ2NeonContinuum.lean
  - Conjectures/MullerQ2Atomic/MullerQ2ShellMechanism.lean
  - Conjectures/MullerQ2Atomic/PowerFunctionalSharpThreshold.lean
  - Conjectures/MullerQ2Atomic/DERIVATION.md
  - Conjectures/MullerQ2Atomic/README.md
  - Conjectures/MullerQ2Atomic/paper/main.tex
  - Conjectures/MullerQ2Atomic/paper/sections/01_introduction.tex
  - Conjectures/MullerQ2Atomic/paper/sections/02_setting.tex
  - Conjectures/MullerQ2Atomic/paper/sections/03_mechanism.tex
  - Conjectures/MullerQ2Atomic/paper/sections/04_main_theorem.tex
  - Conjectures/MullerQ2Atomic/paper/sections/05_chf.tex
  - Conjectures/MullerQ2Atomic/paper/sections/06_power.tex
  - Conjectures/MullerQ2Atomic/paper/sections/07_verification.tex
  - Conjectures/MullerQ2Atomic/paper/sections/08_exploratory.tex
  - Conjectures/MullerQ2Atomic/paper/sections/09_discussion.tex
  - Conjectures/MullerQ2Atomic/paper/sections/10_ai_disclosure.tex
  - Conjectures/MullerQ2Atomic/paper/sections/11_data_availability.tex
  - lake-manifest.json
  - lean-toolchain
audited_commit: 620b4b4ba67f82766f1aef1448e9a852e3248c7c
scope: full_registered_decls
derived_status: current
auditors:
  claude_opus_5_5: verified_with_caveats
  gpt_6_2_astra: needs_revision
verdict: needs_revision
audited_declarations_count: 149
audited_declarations:
  - MullerQ2ShellMechanism.mp2Monopole_eq
  - MullerQ2ShellMechanism.mullerMonopole_square
  - MullerQ2ShellMechanism.mullerMonopole_lower
  - MullerQ2ShellMechanism.mullerMonopoleOpt_eq
  - MullerQ2ShellMechanism.mullerMonopole_minimum
  - MullerQ2ShellMechanism.monopole_muller_minus_mp2
  - MullerQ2ShellMechanism.monopole_gap_zero_at_K1
  - MullerQ2ShellMechanism.monopole_gap_pos_of_two_le
  - MullerQ2ShellMechanism.monopole_mp2_ratio
  - MullerQ2ShellMechanism.resolvent_identity
  - MullerQ2ShellMechanism.resolvent_residual_upper
  - MullerQ2ShellMechanism.resolvent_muller_lower
  - MullerQ2ShellMechanism.sylvester_equation
  - MullerQ2ShellMechanism.sylvester_minimum
  - MullerQ2ShellMechanism.sylvester_posSemidef
  - MullerQ2ShellMechanism.centrifugal_comparison
  - MullerQ2ShellMechanism.high_l_telescoping
  - MullerQ2ShellMechanism.high_l_sum_bound
  - MullerQ2ShellMechanism.hydrogenic_slater_condon_table
  - MullerQ2ShellMechanism.mullerN2Core_eq
  - MullerQ2ShellMechanism.neon_closed_shell_agrees
  - MullerQ2ShellMechanism.neon_first_order_energy_exact
  - MullerQ2ShellMechanism.neon_zeroth_order_energy_exact
  - MullerQ2ShellMechanism.li_fci_levels_exact
  - MullerQ2ShellMechanism.li_fci_hamiltonian_diagonal
  - MullerQ2ShellMechanism.li_fci_energy_exact
  - MullerQ2ShellMechanism.li_fci_ground_energy
  - MullerQ2ShellMechanism.li_muller_strictly_below_fci
  - CHFContinuumDisproof.occupation_split
  - CHFContinuumDisproof.occupation_polynomial
  - CHFContinuumDisproof.occupation_le_sqrt
  - CHFContinuumDisproof.finite_rank_functional_ordering
  - CHFContinuumDisproof.single_site_self_interaction
  - CHFContinuumDisproof.single_site_self_interaction_neg
  - CHFContinuumDisproof.ims_gradient_identity
  - CHFContinuumDisproof.ims_differentiated_partition
  - CHFContinuumDisproof.ims_trigonometric_gradient
  - CHFContinuumDisproof.ims_trigonometric_partition_derivatives
  - CHFContinuumDisproof.ims_pointwise_quadratic_form
  - CHFContinuumDisproof.hydrogen_ims_lower
  - CHFContinuumDisproof.ims_integrated_quadratic_form
  - CHFContinuumDisproof.hydrogen_radial_moment
  - CHFContinuumDisproof.hydrogen_1s_direct_radial_integral
  - CHFContinuumDisproof.hydrogen_transition_radial_integral
  - CHFContinuumDisproof.sto_spin_trial_expansion
  - CHFContinuumDisproof.sto_trial_formula
  - CHFContinuumDisproof.sto_trial_strict_upper
  - CHFContinuumDisproof.pi_lt_twenty_two_sevenths
  - CHFContinuumDisproof.ims_rational_lower
  - CHFContinuumDisproof.sto_ims_gap_20
  - CHFContinuumDisproof.sto_ims_gap_24
  - CHFContinuumDisproof.sto_ims_gap_32
  - CHFContinuumDisproof.sto_ims_gap_48
  - CHFContinuumDisproof.sto_ims_gap_64
  - CHFContinuumDisproof.chf_h2plus_continuum_upper_bound_disproof
  - CHFContinuumDisproof.chf_h2plus_continuum_at_twenty
  - CHFContinuumDisproof.hydrogen_trial_expansion
  - CHFContinuumDisproof.neutral_hydrogen_trial_strict_upper
  - CHFContinuumDisproof.neutral_hydrogen_exact_ground
  - CHFContinuumDisproof.chf_neutral_hydrogen_upper_bound_disproof
  - CHFContinuumDisproof.hydrogen_cutoff_1s_radial_integral
  - CHFContinuumDisproof.hydrogen_cutoff_2p_radial_integral
  - CHFContinuumDisproof.exp_neg_nat_upper
  - CHFContinuumDisproof.hydrogen_cutoff_tail_bounds
  - CHFContinuumDisproof.hydrogen_cutoff_errors
  - CHFContinuumDisproof.hydrogen_coupling_gt_one_sixty_fourth
  - CHFContinuumDisproof.hydrogen_cutoff_exchange_lower
  - CHFContinuumDisproof.cutoff_hydrogen_site_upper
  - CHFContinuumDisproof.neutral_h2_intersite_kernel
  - CHFContinuumDisproof.chf_neutral_h2_continuum_upper_bound_disproof
  - CHFContinuumDisproof.neutral_h2_gap_positive
  - PowerFunctionalSharpThreshold.power_young_minimum
  - PowerFunctionalSharpThreshold.power_young_scaled
  - PowerFunctionalSharpThreshold.chf_rounding_strict
  - PowerFunctionalSharpThreshold.chf_rounding_nonneg
  - PowerFunctionalSharpThreshold.low_energy_excess
  - PowerFunctionalSharpThreshold.tail_power_trace
  - PowerFunctionalSharpThreshold.leading_two_trace_bound
  - PowerFunctionalSharpThreshold.chf_correction_trace_weights
  - PowerFunctionalSharpThreshold.power_natural_orbital_rounding
  - PowerFunctionalSharpThreshold.chf_natural_orbital_rounding
  - PowerFunctionalSharpThreshold.pair_coupling_radial_formula
  - PowerFunctionalSharpThreshold.pair_drop_exact
  - PowerFunctionalSharpThreshold.rayleigh_quotient_drop
  - PowerFunctionalSharpThreshold.hf_square_completion
  - PowerFunctionalSharpThreshold.radial_response_slope_upper
  - PowerFunctionalSharpThreshold.hf_reference_lower_scaled
  - PowerFunctionalSharpThreshold.centered_rayleigh_quotient
  - PowerFunctionalSharpThreshold.two_determinant_reference_upper
  - PowerFunctionalSharpThreshold.HeLikeContinuumModel.power_le_hf
  - PowerFunctionalSharpThreshold.HeLikeContinuumModel.power_inf_mono
  - PowerFunctionalSharpThreshold.HeLikeContinuumModel.muller_le_power_and_hf
  - PowerFunctionalSharpThreshold.HeLikeContinuumModel.hf_reference_lower
  - PowerFunctionalSharpThreshold.HeLikeContinuumModel.exact_reference_upper
  - PowerFunctionalSharpThreshold.HeLikeContinuumModel.chf_eq_hf
  - PowerFunctionalSharpThreshold.HeLikeContinuumModel.power_lower_from_rounding
  - PowerFunctionalSharpThreshold.HeLikeContinuumModel.power_one_eq_hf
  - PowerFunctionalSharpThreshold.heLikeContinuumModel_nonempty
  - PowerFunctionalSharpThreshold.chf_he_like_lower_bound_disproof
  - PowerFunctionalSharpThreshold.power_functional_alpha_one
  - PowerFunctionalSharpThreshold.chf_he_like_gap_positive
  - PowerFunctionalSharpThreshold.power_functional_sharp_threshold_general
  - PowerFunctionalSharpThreshold.power_functional_alpha_three_quarters
  - PowerFunctionalSharpThreshold.power_functional_alpha_two_thirds
  - PowerFunctionalSharpThreshold.power_functional_alpha_three_fifths
  - PowerFunctionalSharpThreshold.power_gap_positive
  - MullerQ2NeonContinuum.loss_constants
  - MullerQ2NeonContinuum.offset_constants
  - MullerQ2NeonContinuum.spectral_gap
  - MullerQ2NeonContinuum.shifted_kinetic_form
  - MullerQ2NeonContinuum.localization_norms
  - MullerQ2NeonContinuum.trace_sqrt_bound
  - MullerQ2NeonContinuum.core_coulomb
  - MullerQ2NeonContinuum.prelocalization
  - MullerQ2NeonContinuum.prelocalization_quadratic
  - MullerQ2NeonContinuum.localized_quadratic_loss
  - MullerQ2NeonContinuum.localized_spectral_cut
  - MullerQ2NeonContinuum.rounding
  - MullerQ2NeonContinuum.rounding_angular_multiplicities
  - MullerQ2NeonContinuum.rounding_norms
  - MullerQ2NeonContinuum.exchange_monotonicity
  - MullerQ2NeonContinuum.virtual_projection_identity
  - MullerQ2NeonContinuum.virtual_projection
  - MullerQ2NeonContinuum.virtual_remainder
  - MullerQ2NeonContinuum.virtual_square_completion
  - MullerQ2NeonContinuum.singles_projection_identity
  - MullerQ2NeonContinuum.singles_projection
  - MullerQ2NeonContinuum.singles_remainder
  - MullerQ2NeonContinuum.singles_square_completion
  - MullerQ2NeonContinuum.angular_tail_constant
  - MullerQ2NeonContinuum.angular_tail_sum
  - MullerQ2NeonContinuum.muller_sturmian_offsets
  - MullerQ2NeonContinuum.muller_angular_tail
  - MullerQ2NeonContinuum.muller_lower_scaled
  - MullerQ2NeonContinuum.shifted_ten_electron_form
  - MullerQ2NeonContinuum.exact_trial_interaction_bound
  - MullerQ2NeonContinuum.ten_electron_pair_bound
  - MullerQ2NeonContinuum.trial_receipt_constants
  - MullerQ2NeonContinuum.exact_trial_certificate
  - MullerQ2NeonContinuum.trial_rayleigh_identity
  - MullerQ2NeonContinuum.normalized_offset_upper
  - MullerQ2NeonContinuum.exact_trial_rayleigh_upper
  - MullerQ2NeonContinuum.NeonContinuumModel.muller_lower
  - MullerQ2NeonContinuum.NeonContinuumModel.exact_upper
  - MullerQ2NeonContinuum.finite_charge_cutoff
  - MullerQ2NeonContinuum.muller_q2_neon_continuum_disproof
  - MullerQ2NeonContinuum.muller_q2_neon_continuum_disproof_nat
  - MullerQ2NeonContinuum.muller_q2_neon_continuum_asymptotic
  - MullerQ2NeonContinuum.neon_continuum_model_nonvacuous
```

- **`checks.symbol`**：149 条已登记 FQN 在 4 个模块中均唯一对应公开定理（`MullerQ2ShellMechanism` 28、`CHFContinuumDisproof` 43、`PowerFunctionalSharpThreshold` 35、`MullerQ2NeonContinuum` 43），零 `sorry`/`admit`/`axiom`/`native_decide`，含 1 处 `decide +kernel`。内容覆盖壳层单极子能隙 `K(K - 1) F_0² / Δ`、分子/原子 CHF 上界反驳（`H_2^+`、中性 `H`、`H_2`，离散 `R ∈ {20, 24, 32, 48, 64}` 及 `R = 200000`）、类氦 CHF 下界反驳（`Z ≥ 57397`，能隙 `392/43046721`）、`1/2 < α < 1` 幂泛函在显式 `chargeThreshold α` 之上的违背（含 `α = 1, 3/4, 2/3, 3/5`），以及类氖 `q = 2` Müller 下界在 `Z ≥ 933,035,176,847` 的条件反例（`gap_cert > 6484/10⁶`）。
- **`checks.premises`**：各连续域反驳均依赖抽象模型接口：`NeonContinuumModel`（球平均、低能二次型、Coulomb 界、105 位 Sturmian 端点与精确试探态分解）、`HydrogenIMSData`/`HydrogenSTOData`（配 `BddBelow`）及 `HeLikeContinuumModel`（HF/CHF/幂泛函投影、单调性与 Fock/双电子界）。合成见证（`neon_continuum_model_nonvacuous` 在 `Z ≥ 10⁶` 下的 `Unit/Unit/Bool` 模型［`MullerQ2NeonContinuum.lean:1383`］与 `heLikeContinuumModel_nonempty` 在 `Z ≥ 256` 下的 `Unit/Unit/ℝ` 模型［`PowerFunctionalSharpThreshold.lean:727`］）仅证明接口代数相容，不构成物理十电子/双电子 Coulomb 态或分子 IMS/STO 数据的实现。
- **`checks.strength`**（`needs_revision`）：**`needs_revision`（目录/论文措辞精确度问题，零 Lean 证明缺陷）**：全部 149 条 Lean 定理均准确成立，但有两处公开措辞需修正后方可通过 `v2` 复审：（1）**目录标题与 `PAPERS.md` 遗漏前提与外部端点来源**（`formalization.yaml`、`PAPERS.md:34`）：在限定类氖 Müller 反例的条件性之后，并列写出 “*plus the two-sided CHF disproof and the sharp power-functional exponent `alpha_c = 1/2`*”，未明示后两项同样依赖各自连续域模型接口，且 `α = 1/2` 的“尖锐性”端点（`EPower(1/2) ≤ Eexact`）来自外部文献 Frank–Lieb–Seiringer–Siedentop (2007) Prop. 12 而非 Lean 证明（源码见证 `heLikeContinuumModel_nonempty` 在 `PowerFunctionalSharpThreshold.lean:774–790` 令 `power ≡ ref` 而 `exactEnergy 1 = ref - t · pairCoupling < ref`，直接违反物理端点不等式）；（2）**论文物理表述偏差（`paper/sections/05_chf.tex:58–60`）**：称“*There is no spatial overlap and no off-centre exchange*”，但双中心类氢 `1s` 空间波函数处处为正（空间重叠非零），消除跨中心交换的是**相反自旋**导致的自旋轨道正交。
- **`boundaries`**：**待修正项**：（i）在 `formalization.yaml` 与 `PAPERS.md` 中补齐双侧 CHF 与幂泛函结论的模型条件限定，并标明 `α = 1/2` 端点来自外部 FLSS (2007) Prop. 12；（ii）将 `Conjectures/MullerQ2Atomic/paper/sections/05_chf.tex:58–60` 的“无空间重叠”更正为相反自旋轨道正交；（iii）将 `07_verification.tex` 与 `11_data_availability.tex` 中的旧版 `Lean v4.34.1` 更新为 `v4.36.0`。其他边界：`Z_0 = 933,035,176,847` 属渐近阈值；`H_2^+` 数值证书覆盖离散 `R ∈ {20, 24, 32, 48, 64}`（非全部 `R ≥ 19`）；105 位 Sturmian 端点与有限浮点抽样为外部输入。
- **`evidence`**：一手文献：伴随论文 `Conjectures/MullerQ2Atomic/paper/main.tex` 及 `sections/01–11*.tex`（Zenodo DOI `10.5281/zenodo.25106416`）；Frank, Lieb, Seiringer & Siedentop (2007), Prop. 12。`standard_only` 公理档位由仓库 CI 在 `audited_commit`（`620b4b4ba67f82766f1aef1448e9a852e3248c7c`）上认证；双盲语义审稿会话为严格只读源码审查，未触发项目重构建。可复现公理复查命令：

```bash
scripts/verify_axioms.sh --profile standard_only Conjectures.MullerQ2Atomic.MullerQ2ShellMechanism \
  MullerQ2ShellMechanism.mp2Monopole_eq MullerQ2ShellMechanism.mullerMonopole_square MullerQ2ShellMechanism.mullerMonopole_lower \
  MullerQ2ShellMechanism.mullerMonopoleOpt_eq MullerQ2ShellMechanism.mullerMonopole_minimum MullerQ2ShellMechanism.monopole_muller_minus_mp2 \
  MullerQ2ShellMechanism.monopole_gap_zero_at_K1 MullerQ2ShellMechanism.monopole_gap_pos_of_two_le MullerQ2ShellMechanism.monopole_mp2_ratio \
  MullerQ2ShellMechanism.resolvent_identity MullerQ2ShellMechanism.resolvent_residual_upper MullerQ2ShellMechanism.resolvent_muller_lower \
  MullerQ2ShellMechanism.sylvester_equation MullerQ2ShellMechanism.sylvester_minimum MullerQ2ShellMechanism.sylvester_posSemidef \
  MullerQ2ShellMechanism.centrifugal_comparison MullerQ2ShellMechanism.high_l_telescoping MullerQ2ShellMechanism.high_l_sum_bound \
  MullerQ2ShellMechanism.hydrogenic_slater_condon_table MullerQ2ShellMechanism.mullerN2Core_eq MullerQ2ShellMechanism.neon_closed_shell_agrees \
  MullerQ2ShellMechanism.neon_first_order_energy_exact MullerQ2ShellMechanism.neon_zeroth_order_energy_exact MullerQ2ShellMechanism.li_fci_levels_exact \
  MullerQ2ShellMechanism.li_fci_hamiltonian_diagonal MullerQ2ShellMechanism.li_fci_energy_exact MullerQ2ShellMechanism.li_fci_ground_energy \
  MullerQ2ShellMechanism.li_muller_strictly_below_fci
scripts/verify_axioms.sh --profile standard_only Conjectures.MullerQ2Atomic.CHFContinuumDisproof \
  CHFContinuumDisproof.occupation_split CHFContinuumDisproof.occupation_polynomial CHFContinuumDisproof.occupation_le_sqrt \
  CHFContinuumDisproof.finite_rank_functional_ordering CHFContinuumDisproof.single_site_self_interaction CHFContinuumDisproof.single_site_self_interaction_neg \
  CHFContinuumDisproof.ims_gradient_identity CHFContinuumDisproof.ims_differentiated_partition CHFContinuumDisproof.ims_trigonometric_gradient \
  CHFContinuumDisproof.ims_trigonometric_partition_derivatives CHFContinuumDisproof.ims_pointwise_quadratic_form CHFContinuumDisproof.hydrogen_ims_lower \
  CHFContinuumDisproof.ims_integrated_quadratic_form CHFContinuumDisproof.hydrogen_radial_moment CHFContinuumDisproof.hydrogen_1s_direct_radial_integral \
  CHFContinuumDisproof.hydrogen_transition_radial_integral CHFContinuumDisproof.sto_spin_trial_expansion CHFContinuumDisproof.sto_trial_formula \
  CHFContinuumDisproof.sto_trial_strict_upper CHFContinuumDisproof.pi_lt_twenty_two_sevenths CHFContinuumDisproof.ims_rational_lower \
  CHFContinuumDisproof.sto_ims_gap_20 CHFContinuumDisproof.sto_ims_gap_24 CHFContinuumDisproof.sto_ims_gap_32 \
  CHFContinuumDisproof.sto_ims_gap_48 CHFContinuumDisproof.sto_ims_gap_64 CHFContinuumDisproof.chf_h2plus_continuum_upper_bound_disproof \
  CHFContinuumDisproof.chf_h2plus_continuum_at_twenty CHFContinuumDisproof.hydrogen_trial_expansion CHFContinuumDisproof.neutral_hydrogen_trial_strict_upper \
  CHFContinuumDisproof.neutral_hydrogen_exact_ground CHFContinuumDisproof.chf_neutral_hydrogen_upper_bound_disproof CHFContinuumDisproof.hydrogen_cutoff_1s_radial_integral \
  CHFContinuumDisproof.hydrogen_cutoff_2p_radial_integral CHFContinuumDisproof.exp_neg_nat_upper CHFContinuumDisproof.hydrogen_cutoff_tail_bounds \
  CHFContinuumDisproof.hydrogen_cutoff_errors CHFContinuumDisproof.hydrogen_coupling_gt_one_sixty_fourth CHFContinuumDisproof.hydrogen_cutoff_exchange_lower \
  CHFContinuumDisproof.cutoff_hydrogen_site_upper CHFContinuumDisproof.neutral_h2_intersite_kernel CHFContinuumDisproof.chf_neutral_h2_continuum_upper_bound_disproof \
  CHFContinuumDisproof.neutral_h2_gap_positive
scripts/verify_axioms.sh --profile standard_only Conjectures.MullerQ2Atomic.PowerFunctionalSharpThreshold \
  PowerFunctionalSharpThreshold.power_young_minimum PowerFunctionalSharpThreshold.power_young_scaled PowerFunctionalSharpThreshold.chf_rounding_strict \
  PowerFunctionalSharpThreshold.chf_rounding_nonneg PowerFunctionalSharpThreshold.low_energy_excess PowerFunctionalSharpThreshold.tail_power_trace \
  PowerFunctionalSharpThreshold.leading_two_trace_bound PowerFunctionalSharpThreshold.chf_correction_trace_weights PowerFunctionalSharpThreshold.power_natural_orbital_rounding \
  PowerFunctionalSharpThreshold.chf_natural_orbital_rounding PowerFunctionalSharpThreshold.pair_coupling_radial_formula PowerFunctionalSharpThreshold.pair_drop_exact \
  PowerFunctionalSharpThreshold.rayleigh_quotient_drop PowerFunctionalSharpThreshold.hf_square_completion PowerFunctionalSharpThreshold.radial_response_slope_upper \
  PowerFunctionalSharpThreshold.hf_reference_lower_scaled PowerFunctionalSharpThreshold.centered_rayleigh_quotient PowerFunctionalSharpThreshold.two_determinant_reference_upper \
  PowerFunctionalSharpThreshold.HeLikeContinuumModel.power_le_hf PowerFunctionalSharpThreshold.HeLikeContinuumModel.power_inf_mono PowerFunctionalSharpThreshold.HeLikeContinuumModel.muller_le_power_and_hf \
  PowerFunctionalSharpThreshold.HeLikeContinuumModel.hf_reference_lower PowerFunctionalSharpThreshold.HeLikeContinuumModel.exact_reference_upper PowerFunctionalSharpThreshold.HeLikeContinuumModel.chf_eq_hf \
  PowerFunctionalSharpThreshold.HeLikeContinuumModel.power_lower_from_rounding PowerFunctionalSharpThreshold.HeLikeContinuumModel.power_one_eq_hf PowerFunctionalSharpThreshold.heLikeContinuumModel_nonempty \
  PowerFunctionalSharpThreshold.chf_he_like_lower_bound_disproof PowerFunctionalSharpThreshold.power_functional_alpha_one PowerFunctionalSharpThreshold.chf_he_like_gap_positive \
  PowerFunctionalSharpThreshold.power_functional_sharp_threshold_general PowerFunctionalSharpThreshold.power_functional_alpha_three_quarters PowerFunctionalSharpThreshold.power_functional_alpha_two_thirds \
  PowerFunctionalSharpThreshold.power_functional_alpha_three_fifths PowerFunctionalSharpThreshold.power_gap_positive
scripts/verify_axioms.sh --profile standard_only Conjectures.MullerQ2Atomic.MullerQ2NeonContinuum \
  MullerQ2NeonContinuum.loss_constants MullerQ2NeonContinuum.offset_constants MullerQ2NeonContinuum.spectral_gap \
  MullerQ2NeonContinuum.shifted_kinetic_form MullerQ2NeonContinuum.localization_norms MullerQ2NeonContinuum.trace_sqrt_bound \
  MullerQ2NeonContinuum.core_coulomb MullerQ2NeonContinuum.prelocalization MullerQ2NeonContinuum.prelocalization_quadratic \
  MullerQ2NeonContinuum.localized_quadratic_loss MullerQ2NeonContinuum.localized_spectral_cut MullerQ2NeonContinuum.rounding \
  MullerQ2NeonContinuum.rounding_angular_multiplicities MullerQ2NeonContinuum.rounding_norms MullerQ2NeonContinuum.exchange_monotonicity \
  MullerQ2NeonContinuum.virtual_projection_identity MullerQ2NeonContinuum.virtual_projection MullerQ2NeonContinuum.virtual_remainder \
  MullerQ2NeonContinuum.virtual_square_completion MullerQ2NeonContinuum.singles_projection_identity MullerQ2NeonContinuum.singles_projection \
  MullerQ2NeonContinuum.singles_remainder MullerQ2NeonContinuum.singles_square_completion MullerQ2NeonContinuum.angular_tail_constant \
  MullerQ2NeonContinuum.angular_tail_sum MullerQ2NeonContinuum.muller_sturmian_offsets MullerQ2NeonContinuum.muller_angular_tail \
  MullerQ2NeonContinuum.muller_lower_scaled MullerQ2NeonContinuum.shifted_ten_electron_form MullerQ2NeonContinuum.exact_trial_interaction_bound \
  MullerQ2NeonContinuum.ten_electron_pair_bound MullerQ2NeonContinuum.trial_receipt_constants MullerQ2NeonContinuum.exact_trial_certificate \
  MullerQ2NeonContinuum.trial_rayleigh_identity MullerQ2NeonContinuum.normalized_offset_upper MullerQ2NeonContinuum.exact_trial_rayleigh_upper \
  MullerQ2NeonContinuum.NeonContinuumModel.muller_lower MullerQ2NeonContinuum.NeonContinuumModel.exact_upper MullerQ2NeonContinuum.finite_charge_cutoff \
  MullerQ2NeonContinuum.muller_q2_neon_continuum_disproof MullerQ2NeonContinuum.muller_q2_neon_continuum_disproof_nat MullerQ2NeonContinuum.muller_q2_neon_continuum_asymptotic \
  MullerQ2NeonContinuum.neon_continuum_model_nonvacuous
```

### SA-Conjecture-2DLJ5to7-GlobalOptimality-v1

```yaml
record_id: SA-Conjecture-2DLJ5to7-GlobalOptimality-v1
audit_kind: catalog_entry
entry_id: Conjecture-2DLJ5to7-GlobalOptimality
module: Conjectures/MorseAnd2DLJ
watched_files:
  - Conjectures/MorseAnd2DLJ/GeneralRigidityUniqueness.lean
  - Conjectures/MorseAnd2DLJ/GeneralSoundnessKernel.lean
  - Conjectures/MorseAnd2DLJ/LJ2DSeparationAndWitness.lean
  - Conjectures/MorseAnd2DLJ/Main.lean
  - Conjectures/MorseAnd2DLJ/MorseSeparationAndTransition.lean
  - Conjectures/MorseAnd2DLJ/DERIVATION.md
  - Conjectures/MorseAnd2DLJ/README.md
  - Conjectures/MorseAnd2DLJ/certificates/manifest.json
  - Conjectures/MorseAnd2DLJ/certificates/master_lj2d_4_7_report.json
  - Conjectures/MorseAnd2DLJ/paper/main.tex
  - lake-manifest.json
  - lean-toolchain
audited_commit: 620b4b4ba67f82766f1aef1448e9a852e3248c7c
scope: full_registered_decls
derived_status: current
auditors:
  claude_opus_5_5: verified_with_caveats
  gpt_6_2_astra: needs_revision
verdict: needs_revision
audited_declarations_count: 106
audited_declarations:
  - GeneralSoundnessKernel.edge_inner_eq_sqDist
  - GeneralSoundnessKernel.traceless_tensor_gram_sum_squares
  - GeneralSoundnessKernel.traceless_tensor_gram_psd
  - GeneralSoundnessKernel.traceless_tensor_gram_psd_dim2
  - GeneralSoundnessKernel.traceless_tensor_gram_psd_dim3
  - GeneralSoundnessKernel.lifted_tensor_entry_eq
  - GeneralSoundnessKernel.traceless_tensor_lifted_cut_nonneg
  - GeneralSoundnessKernel.centered_gram_psd
  - GeneralSoundnessKernel.centered_gram_sqDist
  - GeneralSoundnessKernel.centered_gram_eq_double_centered
  - GeneralSoundnessKernel.double_centered_distance_psd
  - GeneralSoundnessKernel.centered_gram_trace_sq_le
  - GeneralSoundnessKernel.sum_sqDist
  - GeneralSoundnessKernel.sum_sqDist_sq
  - GeneralSoundnessKernel.rank_d_distance_moment_ineq
  - GeneralSoundnessKernel.rank_d_distance_moment_ineq_dim2
  - GeneralSoundnessKernel.rank_d_distance_moment_ineq_dim3
  - GeneralSoundnessKernel.rank_d_centered_distance_moment_ineq
  - GeneralSoundnessKernel.rank_d_centered_distance_moment_ineq_dim2
  - GeneralSoundnessKernel.rank_d_centered_distance_moment_ineq_dim3
  - GeneralSoundnessKernel.shor_lift_psd
  - GeneralSoundnessKernel.lp_sdp_dual_certificate_sound
  - GeneralSoundnessKernel.farkas_infeasibility_sound
  - GeneralSoundnessKernel.lp_sdp_dual_certificate_sound_of_zero_residual
  - GeneralSoundnessKernel.farkas_infeasibility_sound_of_zero_residual
  - GeneralSoundnessKernel.unordered_pairs_card
  - GeneralSoundnessKernel.energy_ge_weak_edge_count
  - GeneralSoundnessKernel.weak_edge_count_le
  - GeneralSoundnessKernel.retained_pairs_card
  - GeneralSoundnessKernel.incident_pairs_card
  - GeneralSoundnessKernel.vertex_deletion_energy_lower_bound
  - GeneralRigidityUniqueness.projector_frobenius_contraction
  - GeneralRigidityUniqueness.gram_from_squared_distances
  - GeneralRigidityUniqueness.gram_frob_le_half_dist_sq
  - GeneralRigidityUniqueness.gram_diff_eq_sym_product
  - GeneralRigidityUniqueness.sym_product_frobenius_lower
  - GeneralRigidityUniqueness.procrustes_configuration_gram_lower
  - GeneralRigidityUniqueness.procrustes_cross_gram_square_lower
  - GeneralRigidityUniqueness.procrustes_cross_gram_lower
  - GeneralRigidityUniqueness.procrustes_midpoint_gram_lower
  - GeneralRigidityUniqueness.procrustes_displacement_bound
  - GeneralRigidityUniqueness.orthogonal_group_isCompact
  - GeneralRigidityUniqueness.exists_orthogonal_procrustes
  - GeneralRigidityUniqueness.procrustes_cross_posSemidef
  - GeneralRigidityUniqueness.procrustes_orthogonal_to_rigid_motions
  - GeneralRigidityUniqueness.procrustes_gram_bound
  - GeneralRigidityUniqueness.procrustes_displacement_le_gram_error
  - GeneralRigidityUniqueness.centered_center
  - GeneralRigidityUniqueness.gram_center
  - GeneralRigidityUniqueness.procrustes_glue_of_gram_bound
  - GeneralRigidityUniqueness.congruent_collisionFree
  - GeneralRigidityUniqueness.procrustes_glue_of_distance_bound
  - GeneralRigidityUniqueness.pairEnergy_symmetryInvariant
  - GeneralRigidityUniqueness.taylor_second_order_integral_remainder
  - GeneralRigidityUniqueness.taylor_second_order_integral_coercivity
  - GeneralRigidityUniqueness.gershgorin_lower_bound
  - GeneralRigidityUniqueness.gershgorin_posDef
  - GeneralRigidityUniqueness.sliced_hessian_integral_coercivity
  - GeneralRigidityUniqueness.sliced_hessian_strict_minimum
  - GeneralRigidityUniqueness.isOpen_collisionFree
  - GeneralRigidityUniqueness.congruent_globalMinimizer
  - GeneralRigidityUniqueness.global_minimizer_stationary
  - GeneralRigidityUniqueness.global_optimality_and_uniqueness_assembly
  - GeneralRigidityUniqueness.global_optimality_and_uniqueness_of_stationary_gluing
  - LJ2DSeparationAndWitness.ljPair_ge_neg_one
  - LJ2DSeparationAndWitness.ljPair_strictAntiOn
  - LJ2DSeparationAndWitness.ljPair_strictMonoOn
  - LJ2DSeparationAndWitness.ljPair_eq_neg_one_iff
  - LJ2DSeparationAndWitness.ljPair_ge_neg_tau_iff_branches
  - LJ2DSeparationAndWitness.ljPair_eliminates_short_weak
  - LJ2DSeparationAndWitness.lj2d_3_global_min_and_unique
  - LJ2DSeparationAndWitness.lj2d_3_equilateral_witness
  - LJ2DSeparationAndWitness.lj2d_4_witness_upper_bound
  - LJ2DSeparationAndWitness.lj2d_5_witness_upper_bound
  - LJ2DSeparationAndWitness.lj2d_6_witness_upper_bound
  - LJ2DSeparationAndWitness.lj2d_7_witness_upper_bound
  - LJ2DSeparationAndWitness.lj2d_8_witness_upper_bound
  - LJ2DSeparationAndWitness.lj2d_7_centered_hexagon_upper_bound
  - LJ2DSeparationAndWitness.lj2d_sublevel_star_budget_rmin
  - LJ2DSeparationAndWitness.ljEnergy_hasDerivAt_translateParticle_zero
  - LJ2DSeparationAndWitness.lj2d_stationary_axial_force_balance
  - LJ2DSeparationAndWitness.lj2d_stationary_virial_zero
  - LJ2DSeparationAndWitness.plane_four_points_max_sqDist_ge_two_rmin_sq
  - MorseSeparationAndTransition.morsePair_ge_neg_one
  - MorseSeparationAndTransition.morsePair_eq_neg_one_iff
  - MorseSeparationAndTransition.morsePair_strictAntiOn
  - MorseSeparationAndTransition.morsePair_strictMonoOn
  - MorseSeparationAndTransition.morseU_sq_hasDerivAt
  - MorseSeparationAndTransition.morseU_sq_second_deriv
  - MorseSeparationAndTransition.morseU_sq_second_deriv_pos
  - MorseSeparationAndTransition.morseU_sq_strictConvexOn
  - MorseSeparationAndTransition.exp_taylor_lower_bound
  - MorseSeparationAndTransition.exp_taylor_upper_bound
  - MorseSeparationAndTransition.morse4_global_min_and_unique
  - MorseSeparationAndTransition.morse4_tetrahedron_attains
  - MorseSeparationAndTransition.morse_sublevel_star_budget_rmin
  - MorseSeparationAndTransition.morse_stationary_virial_zero
  - MorseSeparationAndTransition.morse_stationary_axial_force_balance
  - MorseSeparationAndTransition.morse8_witnesses_collisionFree
  - MorseSeparationAndTransition.morse8_rho3_D2d_upper_bound
  - MorseSeparationAndTransition.morse8_rho6_Cs_upper_bound
  - MorseSeparationAndTransition.morse8_rho3_D2d_lt_Cs
  - MorseSeparationAndTransition.morse8_rho6_Cs_lt_D2d
  - MorseSeparationAndTransition.exists_morse8_energy_crossover
  - MorseSeparationAndTransition.morse8_D2d_not_equiv_Cs
  - MorseSeparationAndTransition.morse8_structural_phase_transition
```

- **`checks.symbol`**：106 条已登记 FQN 在 4 个模块中均唯一对应公开定理（`GeneralSoundnessKernel` 31、`GeneralRigidityUniqueness` 33、`LJ2DSeparationAndWitness` 19、`MorseSeparationAndTransition` 23），零 `sorry`/`admit`/`axiom`/`native_decide`，含 10 处 `decide +kernel`。无条件 Lean 结论涵盖二维 `LJ_3` 全局最优与唯一性（`E ≥ -3`）、三维 `Morse_4` 对所有 `ρ > 0` 的全局最优与唯一性（`E ≥ -6`）、二维 `LJ_4..8` 有理试探上界（含中心正六边形 `LJ_7 < -12.5348665`）、秩-`d` 矩/LP-SDP/Farkas 可靠性、Procrustes 与 Taylor 积分强制性及固定构型 `Morse_8` 能量反转与交叉；条件组装定理含 `global_optimality_and_uniqueness_assembly`、`global_optimality_and_uniqueness_of_stationary_gluing` 及 `morse8_structural_phase_transition`。
- **`checks.premises`**：`global_optimality_and_uniqueness_assembly` 接受无碰撞平稳候选 `Y`、同余不变性、`E Y ≤ U`、切片 Hessian 证书、图划分 `hpartition`、排除 `hexclude` 与局部对齐 `hglue`；平稳点拼接版本另需极值达到与可微性。`N = 5, 6, 7` 的具体逐图证书未在 Lean 内实例化，由外部无求解器精确有理 Python 回放（198 份 SHA-256 锁定证书）完成。`morse8_structural_phase_transition` 假设 `ρ = 3` 与 `6` 处全部全局极小元在置换后均位于对应见证构型 `ε < 1/2` 平方距离邻域内。
- **`checks.strength`**（`needs_revision`）：**`needs_revision`（论文散文精确度问题，零 Lean 证明缺陷）**：登记标题已准确限定为条件组装且 106 条 Lean 定理均可靠，但论文有两处过宽表述需修正后方可通过 `v2` 复审：（1）**摘要点群表述过强（`paper/main.tex:78`）**：直接将 `LJ_5`、`LJ_6` 的唯一全局最优结构标为 `C_s`，而正文（`main.tex:268, 282, 304`）已将其限定为参考几何的对称性，且 `certificates/master_lj2d_4_7_report.json` 中 `levels.5.point_group` 与 `levels.6.point_group` 均为 `null`（仅 `levels.7.point_group` 为 `"C6v"`）；（2）**`CollisionFree` 范围表述过宽（`paper/main.tex:605`）**：称三个 Layer A 模块中的*每一条*能量、分离、刚性与唯一性定理均显式限定 `CollisionFree X`，但抽象刚性定理如 `GeneralRigidityUniqueness.sliced_hessian_strict_minimum`（`GeneralRigidityUniqueness.lean:1074`）面向抽象 `E` 与切片陈述，并无 `CollisionFree` 参数。
- **`boundaries`**：**待修正项**：（i）在 `paper/main.tex:78` 中将 `LJ_5`/`LJ_6` 的 `C_s` 限定为参考几何对称性，与正文及 `master_lj2d_4_7_report.json` 对齐；（ii）将 `paper/main.tex:605` 的 `CollisionFree` 声明收窄至构型级全局极值、组装与分离定理；（iii）将 `paper/main.tex` 中旧版 `Lean 4.34.1` 更新为 `v4.36.0`。其他边界：论文所称 “83 条公开定理”指平面相关三模块（`31 + 33 + 19`），不含 23 条 Morse 声明；`N = 5, 6, 7` 全局最优与精确值 `E_7^* = -149827467/11952857` 依赖外部 198 份证书的 Python 回放。
- **`evidence`**：一手文献：伴随论文 `Conjectures/MorseAnd2DLJ/paper/main.tex`（Zenodo DOI `10.5281/zenodo.25106421`；`DERIVATION.md`；`certificates/master_lj2d_4_7_report.json`）。`standard_only` 公理档位由仓库 CI 在 `audited_commit`（`620b4b4ba67f82766f1aef1448e9a852e3248c7c`）上认证；双盲语义审稿会话为严格只读源码审查，未触发项目重构建或外部 Python 回放。可复现公理复查命令：

```bash
scripts/verify_axioms.sh --profile standard_only Conjectures.MorseAnd2DLJ.GeneralSoundnessKernel \
  GeneralSoundnessKernel.edge_inner_eq_sqDist GeneralSoundnessKernel.traceless_tensor_gram_sum_squares GeneralSoundnessKernel.traceless_tensor_gram_psd \
  GeneralSoundnessKernel.traceless_tensor_gram_psd_dim2 GeneralSoundnessKernel.traceless_tensor_gram_psd_dim3 GeneralSoundnessKernel.lifted_tensor_entry_eq \
  GeneralSoundnessKernel.traceless_tensor_lifted_cut_nonneg GeneralSoundnessKernel.centered_gram_psd GeneralSoundnessKernel.centered_gram_sqDist \
  GeneralSoundnessKernel.centered_gram_eq_double_centered GeneralSoundnessKernel.double_centered_distance_psd GeneralSoundnessKernel.centered_gram_trace_sq_le \
  GeneralSoundnessKernel.sum_sqDist GeneralSoundnessKernel.sum_sqDist_sq GeneralSoundnessKernel.rank_d_distance_moment_ineq \
  GeneralSoundnessKernel.rank_d_distance_moment_ineq_dim2 GeneralSoundnessKernel.rank_d_distance_moment_ineq_dim3 GeneralSoundnessKernel.rank_d_centered_distance_moment_ineq \
  GeneralSoundnessKernel.rank_d_centered_distance_moment_ineq_dim2 GeneralSoundnessKernel.rank_d_centered_distance_moment_ineq_dim3 GeneralSoundnessKernel.shor_lift_psd \
  GeneralSoundnessKernel.lp_sdp_dual_certificate_sound GeneralSoundnessKernel.farkas_infeasibility_sound GeneralSoundnessKernel.lp_sdp_dual_certificate_sound_of_zero_residual \
  GeneralSoundnessKernel.farkas_infeasibility_sound_of_zero_residual GeneralSoundnessKernel.unordered_pairs_card GeneralSoundnessKernel.energy_ge_weak_edge_count \
  GeneralSoundnessKernel.weak_edge_count_le GeneralSoundnessKernel.retained_pairs_card GeneralSoundnessKernel.incident_pairs_card \
  GeneralSoundnessKernel.vertex_deletion_energy_lower_bound
scripts/verify_axioms.sh --profile standard_only Conjectures.MorseAnd2DLJ.GeneralRigidityUniqueness \
  GeneralRigidityUniqueness.projector_frobenius_contraction GeneralRigidityUniqueness.gram_from_squared_distances GeneralRigidityUniqueness.gram_frob_le_half_dist_sq \
  GeneralRigidityUniqueness.gram_diff_eq_sym_product GeneralRigidityUniqueness.sym_product_frobenius_lower GeneralRigidityUniqueness.procrustes_configuration_gram_lower \
  GeneralRigidityUniqueness.procrustes_cross_gram_square_lower GeneralRigidityUniqueness.procrustes_cross_gram_lower GeneralRigidityUniqueness.procrustes_midpoint_gram_lower \
  GeneralRigidityUniqueness.procrustes_displacement_bound GeneralRigidityUniqueness.orthogonal_group_isCompact GeneralRigidityUniqueness.exists_orthogonal_procrustes \
  GeneralRigidityUniqueness.procrustes_cross_posSemidef GeneralRigidityUniqueness.procrustes_orthogonal_to_rigid_motions GeneralRigidityUniqueness.procrustes_gram_bound \
  GeneralRigidityUniqueness.procrustes_displacement_le_gram_error GeneralRigidityUniqueness.centered_center GeneralRigidityUniqueness.gram_center \
  GeneralRigidityUniqueness.procrustes_glue_of_gram_bound GeneralRigidityUniqueness.congruent_collisionFree GeneralRigidityUniqueness.procrustes_glue_of_distance_bound \
  GeneralRigidityUniqueness.pairEnergy_symmetryInvariant GeneralRigidityUniqueness.taylor_second_order_integral_remainder GeneralRigidityUniqueness.taylor_second_order_integral_coercivity \
  GeneralRigidityUniqueness.gershgorin_lower_bound GeneralRigidityUniqueness.gershgorin_posDef GeneralRigidityUniqueness.sliced_hessian_integral_coercivity \
  GeneralRigidityUniqueness.sliced_hessian_strict_minimum GeneralRigidityUniqueness.isOpen_collisionFree GeneralRigidityUniqueness.congruent_globalMinimizer \
  GeneralRigidityUniqueness.global_minimizer_stationary GeneralRigidityUniqueness.global_optimality_and_uniqueness_assembly GeneralRigidityUniqueness.global_optimality_and_uniqueness_of_stationary_gluing
scripts/verify_axioms.sh --profile standard_only Conjectures.MorseAnd2DLJ.LJ2DSeparationAndWitness \
  LJ2DSeparationAndWitness.ljPair_ge_neg_one LJ2DSeparationAndWitness.ljPair_strictAntiOn LJ2DSeparationAndWitness.ljPair_strictMonoOn \
  LJ2DSeparationAndWitness.ljPair_eq_neg_one_iff LJ2DSeparationAndWitness.ljPair_ge_neg_tau_iff_branches LJ2DSeparationAndWitness.ljPair_eliminates_short_weak \
  LJ2DSeparationAndWitness.lj2d_3_global_min_and_unique LJ2DSeparationAndWitness.lj2d_3_equilateral_witness LJ2DSeparationAndWitness.lj2d_4_witness_upper_bound \
  LJ2DSeparationAndWitness.lj2d_5_witness_upper_bound LJ2DSeparationAndWitness.lj2d_6_witness_upper_bound LJ2DSeparationAndWitness.lj2d_7_witness_upper_bound \
  LJ2DSeparationAndWitness.lj2d_8_witness_upper_bound LJ2DSeparationAndWitness.lj2d_7_centered_hexagon_upper_bound LJ2DSeparationAndWitness.lj2d_sublevel_star_budget_rmin \
  LJ2DSeparationAndWitness.ljEnergy_hasDerivAt_translateParticle_zero LJ2DSeparationAndWitness.lj2d_stationary_axial_force_balance LJ2DSeparationAndWitness.lj2d_stationary_virial_zero \
  LJ2DSeparationAndWitness.plane_four_points_max_sqDist_ge_two_rmin_sq
scripts/verify_axioms.sh --profile standard_only Conjectures.MorseAnd2DLJ.MorseSeparationAndTransition \
  MorseSeparationAndTransition.morsePair_ge_neg_one MorseSeparationAndTransition.morsePair_eq_neg_one_iff MorseSeparationAndTransition.morsePair_strictAntiOn \
  MorseSeparationAndTransition.morsePair_strictMonoOn MorseSeparationAndTransition.morseU_sq_hasDerivAt MorseSeparationAndTransition.morseU_sq_second_deriv \
  MorseSeparationAndTransition.morseU_sq_second_deriv_pos MorseSeparationAndTransition.morseU_sq_strictConvexOn MorseSeparationAndTransition.exp_taylor_lower_bound \
  MorseSeparationAndTransition.exp_taylor_upper_bound MorseSeparationAndTransition.morse4_global_min_and_unique MorseSeparationAndTransition.morse4_tetrahedron_attains \
  MorseSeparationAndTransition.morse_sublevel_star_budget_rmin MorseSeparationAndTransition.morse_stationary_virial_zero MorseSeparationAndTransition.morse_stationary_axial_force_balance \
  MorseSeparationAndTransition.morse8_witnesses_collisionFree MorseSeparationAndTransition.morse8_rho3_D2d_upper_bound MorseSeparationAndTransition.morse8_rho6_Cs_upper_bound \
  MorseSeparationAndTransition.morse8_rho3_D2d_lt_Cs MorseSeparationAndTransition.morse8_rho6_Cs_lt_D2d MorseSeparationAndTransition.exists_morse8_energy_crossover \
  MorseSeparationAndTransition.morse8_D2d_not_equiv_Cs MorseSeparationAndTransition.morse8_structural_phase_transition
```

### SA-Conjecture-CatalysisHopf-ERK-v1

```yaml
record_id: SA-Conjecture-CatalysisHopf-ERK-v1
audit_kind: catalog_entry
entry_id: Conjecture-CatalysisHopf-ERK
module: Conjectures/CatalysisHopfERK
watched_files:
  - Conjectures/CatalysisHopfERK/ERK/CurveDifferentiation.lean
  - Conjectures/CatalysisHopfERK/ERK/Defs.lean
  - Conjectures/CatalysisHopfERK/ERK/Degree.lean
  - Conjectures/CatalysisHopfERK/ERK/Elimination.lean
  - Conjectures/CatalysisHopfERK/ERK/Frames.lean
  - Conjectures/CatalysisHopfERK/ERK/FullPolynomialMatrix.lean
  - Conjectures/CatalysisHopfERK/ERK/FullStability.lean
  - Conjectures/CatalysisHopfERK/ERK/Gershgorin.lean
  - Conjectures/CatalysisHopfERK/ERK/IntervalMatrix.lean
  - Conjectures/CatalysisHopfERK/ERK/Jacobian.lean
  - Conjectures/CatalysisHopfERK/ERK/JacobianEntries.lean
  - Conjectures/CatalysisHopfERK/ERK/KineticMinor.lean
  - Conjectures/CatalysisHopfERK/ERK/KonZeroPolynomialMatrix.lean
  - Conjectures/CatalysisHopfERK/ERK/KonZeroStability.lean
  - Conjectures/CatalysisHopfERK/ERK/NegativeBranch.lean
  - Conjectures/CatalysisHopfERK/ERK/Nonphysical.lean
  - Conjectures/CatalysisHopfERK/ERK/ODE.lean
  - Conjectures/CatalysisHopfERK/ERK/PhysicalBranch.lean
  - Conjectures/CatalysisHopfERK/ERK/Quadratic.lean
  - Conjectures/CatalysisHopfERK/ERK/Reduction.lean
  - Conjectures/CatalysisHopfERK/ERK/RootIntervals.lean
  - Conjectures/CatalysisHopfERK/ERK/Sharpness.lean
  - Conjectures/CatalysisHopfERK/ERK/Slope.lean
  - Conjectures/CatalysisHopfERK/ERK/StabilitySign.lean
  - Conjectures/CatalysisHopfERK/ERK/StableCount.lean
  - Conjectures/CatalysisHopfERK/ERK/StableWitnesses.lean
  - Conjectures/CatalysisHopfERK/ERK/Statement.lean
  - Conjectures/CatalysisHopfERK/ERK/Stoichiometry.lean
  - Conjectures/CatalysisHopfERK/ERK/Tangents.lean
  - Conjectures/CatalysisHopfERK/ERK/UpperBound.lean
  - Conjectures/CatalysisHopfERK/ERK/WitnessFull.lean
  - Conjectures/CatalysisHopfERK/ERK/WitnessKonZero.lean
  - Conjectures/CatalysisHopfERK/FeliuKaihnsa/Certificates.lean
  - Conjectures/CatalysisHopfERK/FeliuKaihnsa/Counterexamples.lean
  - Conjectures/CatalysisHopfERK/FeliuKaihnsa/Crossing.lean
  - Conjectures/CatalysisHopfERK/FeliuKaihnsa/Defs.lean
  - Conjectures/CatalysisHopfERK/FeliuKaihnsa/Exclusions.lean
  - Conjectures/CatalysisHopfERK/FeliuKaihnsa/Hurwitz.lean
  - Conjectures/CatalysisHopfERK/FeliuKaihnsa/Lyapunov.lean
  - Conjectures/CatalysisHopfERK/FeliuKaihnsa/Minimality.lean
  - Conjectures/CatalysisHopfERK/FeliuKaihnsa/Net4Hopf.lean
  - Conjectures/CatalysisHopfERK/FeliuKaihnsa/Net4Lyapunov.lean
  - Conjectures/CatalysisHopfERK/FeliuKaihnsa/Net4MinimalRank2.lean
  - Conjectures/CatalysisHopfERK/FeliuKaihnsa/Net5Hopf.lean
  - Conjectures/CatalysisHopfERK/FeliuKaihnsa/Net5Lyapunov.lean
  - Conjectures/CatalysisHopfERK/FeliuKaihnsa/Net5Simultaneous.lean
  - Conjectures/CatalysisHopfERK/FeliuKaihnsa/NetLVReverseBimolecular.lean
  - Conjectures/CatalysisHopfERK/FeliuKaihnsa/PlanarNetworks.lean
  - Conjectures/CatalysisHopfERK/FeliuKaihnsa/Spectral.lean
  - Conjectures/CatalysisHopfERK/FeliuKaihnsa/Statement.lean
  - Conjectures/CatalysisHopfERK/FeliuKaihnsa/TwoSpeciesBoundary.lean
  - Conjectures/CatalysisHopfERK/Main.lean
  - Conjectures/CatalysisHopfERK/scripts/feliu_kaihnsa/Exclusions.lean
  - ChemPaperLib/Kinetics/MassAction.lean
  - ChemPaperLib/Kinetics/Network.lean
  - Conjectures/CatalysisHopfERK/DERIVATION.md
  - Conjectures/CatalysisHopfERK/README.md
  - Conjectures/CatalysisHopfERK/paper/fig_kinase_curve.tex
  - Conjectures/CatalysisHopfERK/paper/fig_network.tex
  - Conjectures/CatalysisHopfERK/paper/main.tex
  - Conjectures/CatalysisHopfERK/paper/tab_eigen_left.tex
  - Conjectures/CatalysisHopfERK/paper/tab_eigen_right.tex
  - Conjectures/CatalysisHopfERK/paper/tab_konzero.tex
  - Conjectures/CatalysisHopfERK/paper/tab_konzero_eigen.tex
  - Conjectures/CatalysisHopfERK/paper/tab_steady.tex
  - Conjectures/CatalysisHopfERK/paper/tab_summary.tex
  - lake-manifest.json
  - lean-toolchain
audited_commit: 620b4b4ba67f82766f1aef1448e9a852e3248c7c
scope: full_registered_decls
derived_status: current
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_2_astra: needs_revision
verdict: needs_revision
audited_declarations_count: 102
audited_declarations:
  - CatalysisHopfERK.ERK.erkFull_five_posEquilibria
  - CatalysisHopfERK.ERK.erkKonZero_three_posEquilibria
  - CatalysisHopfERK.ERK.erkFull_atMost_five_posEquilibria
  - CatalysisHopfERK.ERK.erkKonZero_atMost_three_posEquilibria
  - CatalysisHopfERK.ERK.erkFull_atMost_three_stable_posEquilibria
  - CatalysisHopfERK.ERK.erkKonZero_atMost_two_stable_posEquilibria
  - CatalysisHopfERK.ERK.erkFull_disproves_conjecture_5_10
  - CatalysisHopfERK.ERK.erkKonZero_attains_three_posEquilibria_two_stable
  - CatalysisHopfERK.FeliuKaihnsa.Statement.massActionJac_apply
  - CatalysisHopfERK.FeliuKaihnsa.Statement.jac_flux
  - CatalysisHopfERK.FeliuKaihnsa.Statement.root_isStoich
  - CatalysisHopfERK.FeliuKaihnsa.Statement.eigen_charpoly
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net5_motif
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net5_channels
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net5_molecularity
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net5_stoich
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net5_positive
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net5_equilibrium
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net5_jacobian
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net5_witness_on_branch
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net5_charpoly
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net5_pair
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net5_third_eigenvalue
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net5_branch_eq
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net5_branch_charpoly
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net5_eigenvalue_data
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net5_crossing
  - CatalysisHopfERK.FeliuKaihnsa.Statement.translated5_real
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net5Deleted_flux
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net5Deleted_charpoly
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net5Deleted_jac
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net5Deleted_no_crossing
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net5Deleted_no_pair
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net5Deleted_distinct
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net4_motif
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net4_channels
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net4_conservation
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net4_positive
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net4_equilibrium
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net4_reduced_jacobian
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net4_witness_rate
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net4_jacobian
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net4_charpoly
  - CatalysisHopfERK.FeliuKaihnsa.Statement.onLeaf_apply
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net4_pair
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net4_zero_not_stoich
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net4_branch
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net4_eigenvalue_data
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net4_crossing
  - CatalysisHopfERK.FeliuKaihnsa.Statement.translated4_real
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net4Deleted_flux
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net4Deleted_jac
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net4Deleted_charpoly
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net4Deleted_distinct
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net4Deleted_no_crossing
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net4Deleted_reduced
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net4Deleted_no_pair
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net4Deleted_reduced_distinct
  - CatalysisHopfERK.FeliuKaihnsa.Statement.netLV_motif
  - CatalysisHopfERK.FeliuKaihnsa.Statement.netLV_channels
  - CatalysisHopfERK.FeliuKaihnsa.Statement.netLV_stoich
  - CatalysisHopfERK.FeliuKaihnsa.Statement.lvUnit_positive
  - CatalysisHopfERK.FeliuKaihnsa.Statement.lvUnit_equilibrium
  - CatalysisHopfERK.FeliuKaihnsa.Statement.lvUnit_pair
  - CatalysisHopfERK.FeliuKaihnsa.Statement.netLV_positive
  - CatalysisHopfERK.FeliuKaihnsa.Statement.netLV_equilibrium
  - CatalysisHopfERK.FeliuKaihnsa.Statement.netLV_charpoly
  - CatalysisHopfERK.FeliuKaihnsa.Statement.netLV_jacobian
  - CatalysisHopfERK.FeliuKaihnsa.Statement.netLVFull_flux
  - CatalysisHopfERK.FeliuKaihnsa.Statement.netLVFull_jac
  - CatalysisHopfERK.FeliuKaihnsa.Statement.netLVFull_no_crossing
  - CatalysisHopfERK.FeliuKaihnsa.Statement.netLVFull_charpoly
  - CatalysisHopfERK.FeliuKaihnsa.Statement.netLVFull_no_pair
  - CatalysisHopfERK.FeliuKaihnsa.Statement.netLVDeleted_flux
  - CatalysisHopfERK.FeliuKaihnsa.Statement.netLVDeleted_jac
  - CatalysisHopfERK.FeliuKaihnsa.Statement.netLVDeleted_charpoly
  - CatalysisHopfERK.FeliuKaihnsa.Statement.netLVDeleted_distinct
  - CatalysisHopfERK.FeliuKaihnsa.Statement.planar_discriminants
  - CatalysisHopfERK.FeliuKaihnsa.Statement.hasFDerivAt_massActionVF
  - CatalysisHopfERK.FeliuKaihnsa.Statement.four_channels_needed
  - CatalysisHopfERK.FeliuKaihnsa.Statement.removal_preserves_stoich
  - CatalysisHopfERK.FeliuKaihnsa.Statement.five_reaction_counterexamples
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net5_crossing_family
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net5_lyapunov
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net5Deleted_hurwitz
  - CatalysisHopfERK.FeliuKaihnsa.Statement.four_reaction_counterexamples
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net4_stoich
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net4_rank
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net4_reduced_charpoly
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net4_crossing_family
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net4_lyapunov
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net4Deleted_trace_zero
  - CatalysisHopfERK.FeliuKaihnsa.Statement.bimolecular_counterexamples
  - CatalysisHopfERK.FeliuKaihnsa.Statement.netLV_bimolecular
  - CatalysisHopfERK.FeliuKaihnsa.Statement.lvUnit_charpoly
  - CatalysisHopfERK.FeliuKaihnsa.Statement.netLVFull_hurwitz
  - CatalysisHopfERK.FeliuKaihnsa.Statement.netLVDeleted_hurwitz
  - CatalysisHopfERK.FeliuKaihnsa.Statement.two_species_full
  - CatalysisHopfERK.FeliuKaihnsa.Statement.two_species_deleted
  - CatalysisHopfERK.FeliuKaihnsa.Statement.planar_charpoly_containment
  - CatalysisHopfERK.FeliuKaihnsa.Statement.two_species_containment
  - CatalysisHopfERK.FeliuKaihnsa.Statement.planar_reduced_containment
```

- **`checks.symbol`**：102 条已登记 FQN 在 3 个模块中均唯一定位（`ERK.Statement` 8 条定理、`FeliuKaihnsa.Certificates` 70 条别名、`FeliuKaihnsa.Statement` 24 条别名，全部 94 条别名均解析至 `FeliuKaihnsa/*` 内已证定理），零 `sorry`/`admit`/`axiom`/`native_decide`。ERK 定理给出完整 12 物种 18 通道模型的锐界与达到见证 `(5, 3)`（反驳猜想 5.10）及 `k_on = 0` 17 通道子网的 `(3, 2)` 精确刻画；Feliu–Kaihnsa 定理验证三类删除反例（`net5`、`net4`、`netLV`）的 Jacobian、特征多项式、横截速度（`5/202`、`-355/294`）、一阶 Lyapunov 系数（`-6985/34138`、`-448865/132006`）、秩-2 极小性与两物种包含关系。
- **`checks.premises`**：ERK 上界对全部严格正速率向量（18/17 维）及正相容类 `IsPos x_0` 量化；`IsHurwitzStable` 通过内核求值（`decide`，非 `native_decide`）的有理区间矩阵认证 9 维化学计量子空间上 Jacobian 特征值实部严格为负。见证在总量 `(107/25, 37/10, 1)` 与 `(5, 7/5, 1)` 处以变号有理区间构造正平衡。删除反例均显式核验 `IsIsolatedIntermediateMotif`、通道关系、正速率与正平衡（`four_channels_needed` 另要求化学计量秩 `≥ 2`）。
- **`checks.strength`**（`needs_revision`）：**`needs_revision`（导读与复现文档精确度问题，零 Lean 证明缺陷）**：全部 ERK 锐界与 Feliu–Kaihnsa 删除反例定理均准确成立，但存在两处文档偏差需修正后方可通过 `v2` 复审：（1）**正根数误写（`DERIVATION.md:252`）**：将七次消元多项式 `P_7` 写为“五个正根（*five positive roots*）”，而 `P_7` 实际恰有**六个**正实根与一个负实根（`paper/main.tex:767–786` 列出 `(3.69, 3.70)` 内第 6 个非物理正根，精确代入得 `P_7(369/100) = 279036005467509/12500000 > 0`、`P_7(37/10) = -39308123159/625 < 0`），其中**五个**为物理正根；（2）**复现命令失效与旧版本号（`paper/main.tex:1136` 及版本行）**：所印 `verify_axioms.sh` 命令缺失 `--profile standard_only` 且遗漏模块前缀 `Conjectures.`（误写为 `CatalysisHopfERK.ERK.Statement`），且 `paper/main.tex` 仍写旧版 `Lean 4.34.1`（当前锁定 `v4.36.0`）。
- **`boundaries`**：**待修正项**：（i）将 `DERIVATION.md:252` 更正为“五个物理正根（five physical positive roots）”（并说明 `(3.69, 3.70)` 处存在第 6 个非物理正根）；（ii）更新 `paper/main.tex:1136` 的公理复查命令以补齐 `--profile standard_only` 与 `Conjectures.` 前缀，并将 `Lean 4.34.1` 更新为 `v4.36.0`；（iii）明示 `PAPERS.md:36` 的 102 条计数涵盖两个子套件而 `paper/main.tex` 专论 8 条 ERK 定理（94 条 Feliu–Kaihnsa 声明对应 `DERIVATION.md` 与 `README.md`）。其他边界：`HasSimpleHopfCrossing` 为局部谱横截条件（周期轨存在与超临界性依赖经典 Hopf 定理）；`netLV` 仅证纯虚对而非横截分岔；`main.tex` 的 Routh 表鞍点计数不在 8 条登记 ERK 定理内。
- **`evidence`**：一手文献：伴随论文 `Conjectures/CatalysisHopfERK/paper/main.tex`（Zenodo DOI `10.5281/zenodo.25106429`；`DERIVATION.md`；`README.md`）。`standard_only` 公理档位由仓库 CI 在 `audited_commit` （`620b4b4ba67f82766f1aef1448e9a852e3248c7c`）上认证；双盲语义审稿会话为严格只读源码审查，未触发项目重构建。可复现公理复查命令：

```bash
scripts/verify_axioms.sh --profile standard_only Conjectures.CatalysisHopfERK.ERK.Statement \
  CatalysisHopfERK.ERK.erkFull_five_posEquilibria CatalysisHopfERK.ERK.erkKonZero_three_posEquilibria CatalysisHopfERK.ERK.erkFull_atMost_five_posEquilibria \
  CatalysisHopfERK.ERK.erkKonZero_atMost_three_posEquilibria CatalysisHopfERK.ERK.erkFull_atMost_three_stable_posEquilibria CatalysisHopfERK.ERK.erkKonZero_atMost_two_stable_posEquilibria \
  CatalysisHopfERK.ERK.erkFull_disproves_conjecture_5_10 CatalysisHopfERK.ERK.erkKonZero_attains_three_posEquilibria_two_stable
scripts/verify_axioms.sh --profile standard_only Conjectures.CatalysisHopfERK.FeliuKaihnsa.Certificates \
  CatalysisHopfERK.FeliuKaihnsa.Statement.massActionJac_apply CatalysisHopfERK.FeliuKaihnsa.Statement.jac_flux CatalysisHopfERK.FeliuKaihnsa.Statement.root_isStoich \
  CatalysisHopfERK.FeliuKaihnsa.Statement.eigen_charpoly CatalysisHopfERK.FeliuKaihnsa.Statement.net5_motif CatalysisHopfERK.FeliuKaihnsa.Statement.net5_channels \
  CatalysisHopfERK.FeliuKaihnsa.Statement.net5_molecularity CatalysisHopfERK.FeliuKaihnsa.Statement.net5_stoich CatalysisHopfERK.FeliuKaihnsa.Statement.net5_positive \
  CatalysisHopfERK.FeliuKaihnsa.Statement.net5_equilibrium CatalysisHopfERK.FeliuKaihnsa.Statement.net5_jacobian CatalysisHopfERK.FeliuKaihnsa.Statement.net5_witness_on_branch \
  CatalysisHopfERK.FeliuKaihnsa.Statement.net5_charpoly CatalysisHopfERK.FeliuKaihnsa.Statement.net5_pair CatalysisHopfERK.FeliuKaihnsa.Statement.net5_third_eigenvalue \
  CatalysisHopfERK.FeliuKaihnsa.Statement.net5_branch_eq CatalysisHopfERK.FeliuKaihnsa.Statement.net5_branch_charpoly CatalysisHopfERK.FeliuKaihnsa.Statement.net5_eigenvalue_data \
  CatalysisHopfERK.FeliuKaihnsa.Statement.net5_crossing CatalysisHopfERK.FeliuKaihnsa.Statement.translated5_real CatalysisHopfERK.FeliuKaihnsa.Statement.net5Deleted_flux \
  CatalysisHopfERK.FeliuKaihnsa.Statement.net5Deleted_charpoly CatalysisHopfERK.FeliuKaihnsa.Statement.net5Deleted_jac CatalysisHopfERK.FeliuKaihnsa.Statement.net5Deleted_no_crossing \
  CatalysisHopfERK.FeliuKaihnsa.Statement.net5Deleted_no_pair CatalysisHopfERK.FeliuKaihnsa.Statement.net5Deleted_distinct CatalysisHopfERK.FeliuKaihnsa.Statement.net4_motif \
  CatalysisHopfERK.FeliuKaihnsa.Statement.net4_channels CatalysisHopfERK.FeliuKaihnsa.Statement.net4_conservation CatalysisHopfERK.FeliuKaihnsa.Statement.net4_positive \
  CatalysisHopfERK.FeliuKaihnsa.Statement.net4_equilibrium CatalysisHopfERK.FeliuKaihnsa.Statement.net4_reduced_jacobian CatalysisHopfERK.FeliuKaihnsa.Statement.net4_witness_rate \
  CatalysisHopfERK.FeliuKaihnsa.Statement.net4_jacobian CatalysisHopfERK.FeliuKaihnsa.Statement.net4_charpoly CatalysisHopfERK.FeliuKaihnsa.Statement.onLeaf_apply \
  CatalysisHopfERK.FeliuKaihnsa.Statement.net4_pair CatalysisHopfERK.FeliuKaihnsa.Statement.net4_zero_not_stoich CatalysisHopfERK.FeliuKaihnsa.Statement.net4_branch \
  CatalysisHopfERK.FeliuKaihnsa.Statement.net4_eigenvalue_data CatalysisHopfERK.FeliuKaihnsa.Statement.net4_crossing CatalysisHopfERK.FeliuKaihnsa.Statement.translated4_real \
  CatalysisHopfERK.FeliuKaihnsa.Statement.net4Deleted_flux CatalysisHopfERK.FeliuKaihnsa.Statement.net4Deleted_jac CatalysisHopfERK.FeliuKaihnsa.Statement.net4Deleted_charpoly \
  CatalysisHopfERK.FeliuKaihnsa.Statement.net4Deleted_distinct CatalysisHopfERK.FeliuKaihnsa.Statement.net4Deleted_no_crossing CatalysisHopfERK.FeliuKaihnsa.Statement.net4Deleted_reduced \
  CatalysisHopfERK.FeliuKaihnsa.Statement.net4Deleted_no_pair CatalysisHopfERK.FeliuKaihnsa.Statement.net4Deleted_reduced_distinct CatalysisHopfERK.FeliuKaihnsa.Statement.netLV_motif \
  CatalysisHopfERK.FeliuKaihnsa.Statement.netLV_channels CatalysisHopfERK.FeliuKaihnsa.Statement.netLV_stoich CatalysisHopfERK.FeliuKaihnsa.Statement.lvUnit_positive \
  CatalysisHopfERK.FeliuKaihnsa.Statement.lvUnit_equilibrium CatalysisHopfERK.FeliuKaihnsa.Statement.lvUnit_pair CatalysisHopfERK.FeliuKaihnsa.Statement.netLV_positive \
  CatalysisHopfERK.FeliuKaihnsa.Statement.netLV_equilibrium CatalysisHopfERK.FeliuKaihnsa.Statement.netLV_charpoly CatalysisHopfERK.FeliuKaihnsa.Statement.netLV_jacobian \
  CatalysisHopfERK.FeliuKaihnsa.Statement.netLVFull_flux CatalysisHopfERK.FeliuKaihnsa.Statement.netLVFull_jac CatalysisHopfERK.FeliuKaihnsa.Statement.netLVFull_no_crossing \
  CatalysisHopfERK.FeliuKaihnsa.Statement.netLVFull_charpoly CatalysisHopfERK.FeliuKaihnsa.Statement.netLVFull_no_pair CatalysisHopfERK.FeliuKaihnsa.Statement.netLVDeleted_flux \
  CatalysisHopfERK.FeliuKaihnsa.Statement.netLVDeleted_jac CatalysisHopfERK.FeliuKaihnsa.Statement.netLVDeleted_charpoly CatalysisHopfERK.FeliuKaihnsa.Statement.netLVDeleted_distinct \
  CatalysisHopfERK.FeliuKaihnsa.Statement.planar_discriminants
scripts/verify_axioms.sh --profile standard_only Conjectures.CatalysisHopfERK.FeliuKaihnsa.Statement \
  CatalysisHopfERK.FeliuKaihnsa.Statement.hasFDerivAt_massActionVF CatalysisHopfERK.FeliuKaihnsa.Statement.four_channels_needed CatalysisHopfERK.FeliuKaihnsa.Statement.removal_preserves_stoich \
  CatalysisHopfERK.FeliuKaihnsa.Statement.five_reaction_counterexamples CatalysisHopfERK.FeliuKaihnsa.Statement.net5_crossing_family CatalysisHopfERK.FeliuKaihnsa.Statement.net5_lyapunov \
  CatalysisHopfERK.FeliuKaihnsa.Statement.net5Deleted_hurwitz CatalysisHopfERK.FeliuKaihnsa.Statement.four_reaction_counterexamples CatalysisHopfERK.FeliuKaihnsa.Statement.net4_stoich \
  CatalysisHopfERK.FeliuKaihnsa.Statement.net4_rank CatalysisHopfERK.FeliuKaihnsa.Statement.net4_reduced_charpoly CatalysisHopfERK.FeliuKaihnsa.Statement.net4_crossing_family \
  CatalysisHopfERK.FeliuKaihnsa.Statement.net4_lyapunov CatalysisHopfERK.FeliuKaihnsa.Statement.net4Deleted_trace_zero CatalysisHopfERK.FeliuKaihnsa.Statement.bimolecular_counterexamples \
  CatalysisHopfERK.FeliuKaihnsa.Statement.netLV_bimolecular CatalysisHopfERK.FeliuKaihnsa.Statement.lvUnit_charpoly CatalysisHopfERK.FeliuKaihnsa.Statement.netLVFull_hurwitz \
  CatalysisHopfERK.FeliuKaihnsa.Statement.netLVDeleted_hurwitz CatalysisHopfERK.FeliuKaihnsa.Statement.two_species_full CatalysisHopfERK.FeliuKaihnsa.Statement.two_species_deleted \
  CatalysisHopfERK.FeliuKaihnsa.Statement.planar_charpoly_containment CatalysisHopfERK.FeliuKaihnsa.Statement.two_species_containment CatalysisHopfERK.FeliuKaihnsa.Statement.planar_reduced_containment
```

### SA-Conjecture-PhaseEq-NRTL-Wilson-v1

```yaml
record_id: SA-Conjecture-PhaseEq-NRTL-Wilson-v1
audit_kind: catalog_entry
entry_id: Conjecture-PhaseEq-NRTL-Wilson
module: Conjectures/PhaseEqThermo
watched_files:
  - Conjectures/PhaseEqThermo/Defs.lean
  - Conjectures/PhaseEqThermo/Main.lean
  - Conjectures/PhaseEqThermo/NRTL.lean
  - Conjectures/PhaseEqThermo/RegularSolution.lean
  - Conjectures/PhaseEqThermo/TsubokaKatayama.lean
  - Conjectures/PhaseEqThermo/Wilson.lean
  - Conjectures/PhaseEqThermo/DERIVATION.md
  - Conjectures/PhaseEqThermo/README.md
  - Conjectures/PhaseEqThermo/certificates/nrtl_llle_cert.json
  - Conjectures/PhaseEqThermo/certificates/regular_llle_analysis.json
  - Conjectures/PhaseEqThermo/paper/main.tex
  - lake-manifest.json
  - lean-toolchain
audited_commit: 620b4b4ba67f82766f1aef1448e9a852e3248c7c
scope: full_registered_decls
derived_status: current
auditors:
  claude_opus_5_5: verified_with_caveats
  gpt_6_2_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 106
audited_declarations:
  - PhaseEqThermo.convex_posOrthant
  - PhaseEqThermo.convex_openSimplex
  - PhaseEqThermo.tpdFromGrad_eq_tpdFromChemPot
  - PhaseEqThermo.StrictConvexOn_no_phase_split
  - PhaseEqThermo.wilsonDenom_pos
  - PhaseEqThermo.wilsonGmix_eq_ideal_add_excess
  - PhaseEqThermo.perspective_log_convex
  - PhaseEqThermo.perspective_log_eq_iff
  - PhaseEqThermo.coordFunctional_apply
  - PhaseEqThermo.wilsonGmix_convexOn_posOrthant_of_nonneg
  - PhaseEqThermo.wilsonGmix_convexOn_openSimplex_of_nonneg
  - PhaseEqThermo.wilsonGmix_convexOn_posOrthant
  - PhaseEqThermo.wilsonGmix_convexOn_openSimplex
  - PhaseEqThermo.wilsonGmix_eq_iff_ratios
  - PhaseEqThermo.wilsonGmix_eq_iff_ray
  - PhaseEqThermo.wilsonGmix_strictConvexOn_openSimplex
  - PhaseEqThermo.wilsonGmix_strictConvexOn_standard
  - PhaseEqThermo.wilsonGmix_identity
  - PhaseEqThermo.wilson_no_phase_split
  - PhaseEqThermo.wilson_euler
  - PhaseEqThermo.wilson_hasFDerivAt
  - PhaseEqThermo.wilson_tpd_closed
  - PhaseEqThermo.wilson_tpd_nonneg
  - PhaseEqThermo.wilson_tpd_zero_iff
  - PhaseEqThermo.wilson_no_negative_tpd
  - PhaseEqThermo.wilson_chemPot_injective
  - PhaseEqThermo.wilson_no_common_tangent
  - PhaseEqThermo.tkWilsonGmix_simplex
  - PhaseEqThermo.tkWilsonGmix_eq_ideal_add_excess
  - PhaseEqThermo.tkWilsonGmix_homogeneous
  - PhaseEqThermo.tkWilsonGmix_equal_volumes
  - PhaseEqThermo.tkWilsonGmix_strictConvexOn_equal_volumes
  - PhaseEqThermo.tkWilson_no_phase_split_equal_volumes
  - PhaseEqThermo.tkWilsonChemPot_equal_volumes
  - PhaseEqThermo.tkWilson_no_common_tangent_equal_volumes
  - PhaseEqThermo.tkWilson_euler
  - PhaseEqThermo.tkWilson_hasFDerivAt
  - PhaseEqThermo.tkWilson_binary_midpoint_violation
  - PhaseEqThermo.tkWilson_binary_not_convex
  - PhaseEqThermo.tkWilson_binary_negative_tpd
  - PhaseEqThermo.tkWilson_binary_common_tangent
  - PhaseEqThermo.regSolGmix_simplex
  - PhaseEqThermo.regSolGmix_homogeneous
  - PhaseEqThermo.regSol_euler
  - PhaseEqThermo.regSol_hasFDerivAt
  - PhaseEqThermo.regHessDet_spinodal
  - PhaseEqThermo.regSol_directional_second
  - PhaseEqThermo.regSecondDeriv_reduced
  - PhaseEqThermo.regHess_posDef_iff
  - PhaseEqThermo.regGlobal_posDef_iff
  - PhaseEqThermo.regQuadFace_discriminant_iff
  - PhaseEqThermo.regGlobal_posDef_discriminant_iff
  - PhaseEqThermo.regConvex_curvature_nonneg
  - PhaseEqThermo.regStrictConvex_of_faces_nonneg
  - PhaseEqThermo.regNoPhaseSplit_of_faces_nonneg
  - PhaseEqThermo.regNoCommonTangent_of_faces_nonneg
  - PhaseEqThermo.regIsland_spinodal
  - PhaseEqThermo.regIsland_not_convex
  - PhaseEqThermo.regSym_strictConvex
  - PhaseEqThermo.regCenter_spinodal
  - PhaseEqThermo.regCenter_curvature
  - PhaseEqThermo.regCenter_posDef_iff
  - PhaseEqThermo.regFourPhase_contacts
  - PhaseEqThermo.regFourPhase_global
  - PhaseEqThermo.regFourPhase_minimum_value
  - PhaseEqThermo.regFourPhase_support
  - PhaseEqThermo.regFourPhase_LLLE
  - PhaseEqThermo.regIso_restriction
  - PhaseEqThermo.regIso_tcp_iff
  - PhaseEqThermo.regIso_tcp_axis_curvature
  - PhaseEqThermo.regIso_tcp_symmetric_iff
  - PhaseEqThermo.regEntropy_lower
  - PhaseEqThermo.regCentralRegion_positive
  - PhaseEqThermo.regThreePhase_of_large_pairs
  - PhaseEqThermo.regTilted_support_below_center
  - PhaseEqThermo.regIsland_binary_edges
  - PhaseEqThermo.regStrip_no_LLLE
  - PhaseEqThermo.regStrip_no_LLLE_cyclic
  - PhaseEqThermo.regIso_relaxed_path_derivatives
  - PhaseEqThermo.regIso_effective_quartic
  - PhaseEqThermo.regTilted_parameter_interval
  - PhaseEqThermo.nrtlGmix_simplex
  - PhaseEqThermo.nrtlGmix_homogeneous
  - PhaseEqThermo.nrtl_euler
  - PhaseEqThermo.nrtl_hasFDerivAt
  - PhaseEqThermo.nrtl_ideal_curvature_lower
  - PhaseEqThermo.nrtl_line_hasDerivAt
  - PhaseEqThermo.nrtl_ideal_curvature_sharp
  - PhaseEqThermo.nrtl_line_hasDerivAt_deriv
  - PhaseEqThermo.nrtl_second_deriv
  - PhaseEqThermo.nrtl_excess_curvature_bound
  - PhaseEqThermo.nrtl_curvature_pos_of_bound
  - PhaseEqThermo.nrtlGmix_strictConvexOn_of_bound
  - PhaseEqThermo.nrtl_no_phase_split_of_bound
  - PhaseEqThermo.nrtl_no_common_tangent_of_bound
  - PhaseEqThermo.nrtl_symmetric_matrix
  - PhaseEqThermo.nrtl_symmetric_curvature_parameters
  - PhaseEqThermo.nrtl_ternary_three_quarters_bound
  - PhaseEqThermo.nrtl_ternary_three_quarters_strictConvex
  - PhaseEqThermo.nrtl_ternary_three_quarters_no_phase_split
  - PhaseEqThermo.nrtl_ternary_three_quarters_no_common_tangent
  - PhaseEqThermo.nrtl_LLLE_matrix
  - PhaseEqThermo.nrtl_LLLE_simplex_formula
  - PhaseEqThermo.nrtl_symmetric_strict_LLLE
  - PhaseEqThermo.nrtl_LLLE_negative_tpd
  - PhaseEqThermo.nrtl_LLLE_not_convex
```

- **`checks.symbol`**：106 条已登记 FQN 在 5 个模块中均唯一对应公开定理（`Defs` 4、`Wilson` 23、`TsubokaKatayama` 14、`RegularSolution` 40、`NRTL` 25），零 `sorry`/`admit`/`axiom`/`native_decide`。定义（`OpenSimplex`、`IsPhaseSplit`、`IsCommonTangentEquilibrium`、`wilsonGmix`、`tkWilsonGmix`、`regSolGmix`、`nrtlGmix`、`NRTLConvexityBound`）忠实还原标准活度系数模型。定理证明了全正 `Λ` 下 Wilson 在开单纯形上的严格凸性与无分相/无公切平面、Tsuboka–Katayama 等体积退化与二元非凸/负 TPD/公切反例（`t = 1/4`）、正则溶液 Hessian/面判据与 Meijering 旋节孤岛（`(-4, 19/10, 19/10)` 于 `(1/4, 1/4, 1/2)`）、`ω ≤ 2` 严格凸、`ω = 4 ln 2` 四相接触与 LLLE 存在/条带排除、NRTL 精确二阶导与 `L¹` 曲率界（`2(1 + d)b < 1 ⇒` 严格凸/无分相/无公切）、对称三元实例化（`α = 1/5, t = 3/4`）以及解析证明的 `nrtl_symmetric_strict_LLLE`（`α = 1/5, t = 5 ln 2`）。
- **`checks.premises`**：Wilson 严格凸要求 `OpenSimplex n` 上逐项 `0 < Λ i j`（非负且每行至少一项正仅给凸性，正象限同一射线可取等）。NRTL 凸性接受 `0 < G i j`、逐项列振幅谓词 `NRTLConvexityBound τ G d b` 及严格不等式 `2(1 + d)b < 1`（仅充分条件：取等 `2(1 + d)b = 1` 如对称二元 `α = 0, t = 1` 时能量仍严格凸，仅中点曲率为零）。显式三元见证确立严格凸与严格 LLLE 两类参数区制均非空。
- **`checks.strength`**（附注）：**附注**：106 条 Lean 定理均准确且限定得当（开单纯形、严格不等式、充分条件）；附注位于论文与内核的分层边界及旧元数据：（i）一般非对称矩阵由 `O(n²)` 闭式列振幅推出 `NRTLConvexityBound` 属论文推导（Lean 仅实例化对称族）；（ii）`α → 0` 二元紧性（`prop:alpha0`）为解析结论、未形式化（`README.md` 已披露，论文摘要未单标）；（iii）`paper/main.tex`（第 55、82、1552–1578 行）残留 `Lean 4.34.1`、称套件不入主构建并引用不存在的 `scripts/verify_all.sh`（在 `620b4b4b` 实际纳入 `Conjectures.+` 于 `v4.36.0` 构建并由 `scripts/verify_axioms.sh` / `scripts/check_repo.py` 审计）。
- **`boundaries`**：`OpenSimplex n` 上的充分性判据（不满足 `2(1 + d)b < 1` 不推出分相，失败后全局搜索在论文算法层）。`certificates/` 下两份 JSON 数值证书的生成脚本 `nrtl_llle_certify.py` 不在仓内（`README.md` 已明示，Lean 不消费）。`nrtl_symmetric_strict_LLLE` 解析证明三相共存存在性，不含唯一性或坐标包围盒。
- **`evidence`**：一手文献：伴随论文 `Conjectures/PhaseEqThermo/paper/main.tex`（Zenodo DOI `10.5281/zenodo.25106434`；`DERIVATION.md`；`README.md`）。`standard_only` 公理档位由仓库 CI 在 `audited_commit` （`620b4b4ba67f82766f1aef1448e9a852e3248c7c`）上认证；双盲语义审稿会话为严格只读源码审查，未触发项目重构建。可复现公理复查命令：

```bash
scripts/verify_axioms.sh --profile standard_only Conjectures.PhaseEqThermo.Defs PhaseEqThermo.convex_posOrthant PhaseEqThermo.convex_openSimplex PhaseEqThermo.tpdFromGrad_eq_tpdFromChemPot PhaseEqThermo.StrictConvexOn_no_phase_split
scripts/verify_axioms.sh --profile standard_only Conjectures.PhaseEqThermo.Wilson \
  PhaseEqThermo.wilsonDenom_pos PhaseEqThermo.wilsonGmix_eq_ideal_add_excess PhaseEqThermo.perspective_log_convex \
  PhaseEqThermo.perspective_log_eq_iff PhaseEqThermo.coordFunctional_apply PhaseEqThermo.wilsonGmix_convexOn_posOrthant_of_nonneg \
  PhaseEqThermo.wilsonGmix_convexOn_openSimplex_of_nonneg PhaseEqThermo.wilsonGmix_convexOn_posOrthant PhaseEqThermo.wilsonGmix_convexOn_openSimplex \
  PhaseEqThermo.wilsonGmix_eq_iff_ratios PhaseEqThermo.wilsonGmix_eq_iff_ray PhaseEqThermo.wilsonGmix_strictConvexOn_openSimplex \
  PhaseEqThermo.wilsonGmix_strictConvexOn_standard PhaseEqThermo.wilsonGmix_identity PhaseEqThermo.wilson_no_phase_split \
  PhaseEqThermo.wilson_euler PhaseEqThermo.wilson_hasFDerivAt PhaseEqThermo.wilson_tpd_closed \
  PhaseEqThermo.wilson_tpd_nonneg PhaseEqThermo.wilson_tpd_zero_iff PhaseEqThermo.wilson_no_negative_tpd \
  PhaseEqThermo.wilson_chemPot_injective PhaseEqThermo.wilson_no_common_tangent
scripts/verify_axioms.sh --profile standard_only Conjectures.PhaseEqThermo.TsubokaKatayama \
  PhaseEqThermo.tkWilsonGmix_simplex PhaseEqThermo.tkWilsonGmix_eq_ideal_add_excess PhaseEqThermo.tkWilsonGmix_homogeneous \
  PhaseEqThermo.tkWilsonGmix_equal_volumes PhaseEqThermo.tkWilsonGmix_strictConvexOn_equal_volumes PhaseEqThermo.tkWilson_no_phase_split_equal_volumes \
  PhaseEqThermo.tkWilsonChemPot_equal_volumes PhaseEqThermo.tkWilson_no_common_tangent_equal_volumes PhaseEqThermo.tkWilson_euler \
  PhaseEqThermo.tkWilson_hasFDerivAt PhaseEqThermo.tkWilson_binary_midpoint_violation PhaseEqThermo.tkWilson_binary_not_convex \
  PhaseEqThermo.tkWilson_binary_negative_tpd PhaseEqThermo.tkWilson_binary_common_tangent
scripts/verify_axioms.sh --profile standard_only Conjectures.PhaseEqThermo.RegularSolution \
  PhaseEqThermo.regSolGmix_simplex PhaseEqThermo.regSolGmix_homogeneous PhaseEqThermo.regSol_euler \
  PhaseEqThermo.regSol_hasFDerivAt PhaseEqThermo.regHessDet_spinodal PhaseEqThermo.regSol_directional_second \
  PhaseEqThermo.regSecondDeriv_reduced PhaseEqThermo.regHess_posDef_iff PhaseEqThermo.regGlobal_posDef_iff \
  PhaseEqThermo.regQuadFace_discriminant_iff PhaseEqThermo.regGlobal_posDef_discriminant_iff PhaseEqThermo.regConvex_curvature_nonneg \
  PhaseEqThermo.regStrictConvex_of_faces_nonneg PhaseEqThermo.regNoPhaseSplit_of_faces_nonneg PhaseEqThermo.regNoCommonTangent_of_faces_nonneg \
  PhaseEqThermo.regIsland_spinodal PhaseEqThermo.regIsland_not_convex PhaseEqThermo.regSym_strictConvex \
  PhaseEqThermo.regCenter_spinodal PhaseEqThermo.regCenter_curvature PhaseEqThermo.regCenter_posDef_iff \
  PhaseEqThermo.regFourPhase_contacts PhaseEqThermo.regFourPhase_global PhaseEqThermo.regFourPhase_minimum_value \
  PhaseEqThermo.regFourPhase_support PhaseEqThermo.regFourPhase_LLLE PhaseEqThermo.regIso_restriction \
  PhaseEqThermo.regIso_tcp_iff PhaseEqThermo.regIso_tcp_axis_curvature PhaseEqThermo.regIso_tcp_symmetric_iff \
  PhaseEqThermo.regEntropy_lower PhaseEqThermo.regCentralRegion_positive PhaseEqThermo.regThreePhase_of_large_pairs \
  PhaseEqThermo.regTilted_support_below_center PhaseEqThermo.regIsland_binary_edges PhaseEqThermo.regStrip_no_LLLE \
  PhaseEqThermo.regStrip_no_LLLE_cyclic PhaseEqThermo.regIso_relaxed_path_derivatives PhaseEqThermo.regIso_effective_quartic \
  PhaseEqThermo.regTilted_parameter_interval
scripts/verify_axioms.sh --profile standard_only Conjectures.PhaseEqThermo.NRTL \
  PhaseEqThermo.nrtlGmix_simplex PhaseEqThermo.nrtlGmix_homogeneous PhaseEqThermo.nrtl_euler \
  PhaseEqThermo.nrtl_hasFDerivAt PhaseEqThermo.nrtl_ideal_curvature_lower PhaseEqThermo.nrtl_line_hasDerivAt \
  PhaseEqThermo.nrtl_ideal_curvature_sharp PhaseEqThermo.nrtl_line_hasDerivAt_deriv PhaseEqThermo.nrtl_second_deriv \
  PhaseEqThermo.nrtl_excess_curvature_bound PhaseEqThermo.nrtl_curvature_pos_of_bound PhaseEqThermo.nrtlGmix_strictConvexOn_of_bound \
  PhaseEqThermo.nrtl_no_phase_split_of_bound PhaseEqThermo.nrtl_no_common_tangent_of_bound PhaseEqThermo.nrtl_symmetric_matrix \
  PhaseEqThermo.nrtl_symmetric_curvature_parameters PhaseEqThermo.nrtl_ternary_three_quarters_bound PhaseEqThermo.nrtl_ternary_three_quarters_strictConvex \
  PhaseEqThermo.nrtl_ternary_three_quarters_no_phase_split PhaseEqThermo.nrtl_ternary_three_quarters_no_common_tangent PhaseEqThermo.nrtl_LLLE_matrix \
  PhaseEqThermo.nrtl_LLLE_simplex_formula PhaseEqThermo.nrtl_symmetric_strict_LLLE PhaseEqThermo.nrtl_LLLE_negative_tpd \
  PhaseEqThermo.nrtl_LLLE_not_convex
```

### SA-Conjecture-FancherHorowitz-TUR-v1

```yaml
record_id: SA-Conjecture-FancherHorowitz-TUR-v1
audit_kind: catalog_entry
entry_id: Conjecture-FancherHorowitz-TUR
module: Conjectures/FancherHorowitz
watched_files:
  - Conjectures/FancherHorowitz/AdjointDualityC.lean
  - Conjectures/FancherHorowitz/BidirectedCycles.lean
  - Conjectures/FancherHorowitz/BinaryCutConjectureC.lean
  - Conjectures/FancherHorowitz/BipartiteCutC.lean
  - Conjectures/FancherHorowitz/CactusClosure.lean
  - Conjectures/FancherHorowitz/Defs.lean
  - Conjectures/FancherHorowitz/DetailedBalance.lean
  - Conjectures/FancherHorowitz/GeneralTheorems.lean
  - Conjectures/FancherHorowitz/GeneralizedTheta.lean
  - Conjectures/FancherHorowitz/Main.lean
  - Conjectures/FancherHorowitz/MultigraphLifting.lean
  - Conjectures/FancherHorowitz/N3Complete.lean
  - Conjectures/FancherHorowitz/N4Complete.lean
  - Conjectures/FancherHorowitz/OneSidedBinaryCutC.lean
  - Conjectures/FancherHorowitz/Q3Erratum.lean
  - Conjectures/FancherHorowitz/Q3ErratumLimit.lean
  - Conjectures/FancherHorowitz/RefutationAB.lean
  - Conjectures/FancherHorowitz/RefutationAB_N5.lean
  - Conjectures/FancherHorowitz/RefutationCompleteGraphs.lean
  - Conjectures/FancherHorowitz/SingleBranching.lean
  - Conjectures/FancherHorowitz/StrictSeparationN5.lean
  - Conjectures/FancherHorowitz/SubgraphClosure.lean
  - Conjectures/FancherHorowitz/ThetaK23Complete.lean
  - Conjectures/FancherHorowitz/TreewidthTwoComplete.lean
  - Conjectures/FancherHorowitz/DERIVATION.md
  - Conjectures/FancherHorowitz/README.md
  - Conjectures/FancherHorowitz/paper/figures/fig_binary_cut_k22.tex
  - Conjectures/FancherHorowitz/paper/figures/fig_gn5_counterexample.tex
  - Conjectures/FancherHorowitz/paper/figures/fig_hierarchy.tex
  - Conjectures/FancherHorowitz/paper/figures/fig_q3_erratum.tex
  - Conjectures/FancherHorowitz/paper/figures/fig_tw2_induction.tex
  - Conjectures/FancherHorowitz/paper/main.tex
  - lake-manifest.json
  - lean-toolchain
audited_commit: 620b4b4ba67f82766f1aef1448e9a852e3248c7c
scope: full_registered_decls
derived_status: current
auditors:
  claude_opus_5_5: verified_with_caveats
  gpt_6_2_astra: needs_revision
verdict: needs_revision
audited_declarations_count: 63
audited_declarations:
  - FancherHorowitz.adjObs_surjective_zeroSum
  - FancherHorowitz.balLaplacian_strictly_accretive
  - FancherHorowitz.conjectureC_iff_forall_adjObs_bound
  - FancherHorowitz.conjectureC_iff_forall_eq8
  - FancherHorowitz.globalW_potential_implies_adjObs_bound
  - FancherHorowitz.oneSidedBinaryCut_eq8_all_N
  - FancherHorowitz.conjectureA_bidirCycle
  - FancherHorowitz.isUniquelyConstructable_bidirCycle_iff
  - FancherHorowitz.adjoint_edge_identity_all_N
  - FancherHorowitz.adjoint_trilinear_identity_all_N
  - FancherHorowitz.binaryCut_conjectureC_all_N
  - FancherHorowitz.kirchhoff_stationary_all_N
  - FancherHorowitz.bidirected_allCuts_N_le_five
  - FancherHorowitz.bidirected_twoComponent_binaryCut_all_N
  - FancherHorowitz.bipartite_minSideTwo_conjectureC_all_N
  - FancherHorowitz.bipartite_minSideTwo_eq8_all_N
  - FancherHorowitz.bipartite_voronoiSC_conjectureC_all_N
  - FancherHorowitz.multi_bipartite_minSideTwo_conjectureC_all_N
  - FancherHorowitz.conjectureADom_bidirCycle
  - FancherHorowitz.conjectureADom_wedge
  - FancherHorowitz.conjectures_cactus_spanning_subgraph
  - FancherHorowitz.conjectureADom_detailedBalance
  - FancherHorowitz.conjectureA_iff_conjectureB
  - FancherHorowitz.conjectureADom_generalizedTheta
  - FancherHorowitz.conjectures_K2k
  - FancherHorowitz.multiConjectures_K2k_all_multigraphs
  - FancherHorowitz.multiConjectureA_iff_multiConjectureB
  - FancherHorowitz.multiConjectures_at_most_four_states
  - FancherHorowitz.multiConjectures_bidirCycle_all_multigraphs
  - FancherHorowitz.conjectureADom_K4
  - FancherHorowitz.conjectures_four_state_of_strongly_connected
  - FancherHorowitz.sharp_dimension_threshold_AB
  - FancherHorowitz.multi_adjoint_trilinear_gap_all_N
  - FancherHorowitz.multi_oneSidedBinaryCut_conjectureC_all_N
  - FancherHorowitz.not_gcs_K22_all_families
  - FancherHorowitz.oneSidedBinaryCut_conjectureC_all_N
  - FancherHorowitz.singletonCut_conjectureC_all_N
  - FancherHorowitz.q3_erratum_refutation
  - FancherHorowitz.q3_finite_rate_refutes_three_quarters
  - FancherHorowitz.q3_finite_rate_sensitivity_approx_quarter
  - FancherHorowitz.L_n5_separation_gap
  - FancherHorowitz.not_conjectureA_G_n5
  - FancherHorowitz.not_conjectureB_G_n5
  - FancherHorowitz.not_conjectureB_completeGraph_all_ge_five
  - FancherHorowitz.conjectureADom_singleBranching
  - FancherHorowitz.multiConjectures_bicyclic
  - FancherHorowitz.multiConjectures_singleBranching_all_multigraphs
  - FancherHorowitz.pl_first_hit_prob
  - FancherHorowitz.conjectureC_G_n5
  - FancherHorowitz.conjectureC_prime_G_n5
  - FancherHorowitz.strict_separation_AB_vs_C
  - FancherHorowitz.conjectureA_of_spanning_supergraph
  - FancherHorowitz.conjectureADom_K23
  - FancherHorowitz.conjectureADom_Theta123
  - FancherHorowitz.G_n5_hasK4Minor
  - FancherHorowitz.P_mat_balFlux
  - FancherHorowitz.balancedFlux_conjectureADom_noK4Minor
  - FancherHorowitz.conjectureADom_noK4Minor
  - FancherHorowitz.multiConjectures_noK4Minor
  - FancherHorowitz.noK4Minor_exists_deg_le_two
  - FancherHorowitz.noK4Minor_of_contract
  - FancherHorowitz.noK4Minor_of_subgraph
  - FancherHorowitz.sharp_minor_threshold_AB
```

- **`checks.symbol`**：63 条已登记 FQN 在 20 个模块中均唯一对应公开定理，零 `sorry`/`admit`/`axiom`/`native_decide`。谓词与对象（`ConjectureA/B/C`、`MultiConjectureA/B`、`TreeFamily`、`IsUniquelyConstructable`、`treeSum`、`steadyState`、`P_mat`、`G_factor`、`logResponse`、`covariance`）对有限无自环有向（多重）图的生成树有限和编码准确。头条定理证明 `conjectureA_iff_conjectureB`、状态数锐阈值 `sharp_dimension_threshold_AB`（`N ≤ 4` 普遍成立、`N ≥ 5` 在 `K_N` 上反驳，最小 5 点 8 弧反例 `G_n5` 归一化分离量 `13/7125`）、图子式锐阈值 `sharp_minor_threshold_AB`（无 `K_4` 子式对 `G_n5`）、`strict_separation_AB_vs_C`、经伴随三线性坍缩与平衡 Laplacian 严格增生性得到的 `conjectureC_iff_forall_eq8`、全 `N` 二元割猜想 C 谱系以及 `Q_3` 勘误（`q3_erratum_refutation`、`q3_finite_rate_refutes_three_quarters`、`q3_finite_rate_sensitivity_approx_quarter`）。
- **`checks.premises`**：阈值定理要求有限无自环强连通有向（多重）图与严格正边速率（`W > 0`）；`A`/`B` 要求凸权重与扰动 `d` 无关，`C` 允许权重随固定 `(W, d)` 选取。`G_n5`、`K_4`、`K_{2,k}`、双向环、细致平衡图及 `Q_3` Gray 码 Hamilton 圈见证各前提非空。在不可约 `Q_3` 上，严格正有限速率使全部 8 个态的平稳概率严格为正，因此支撑在 `{000, 111}` 上的 `π_two` 仅作为极限出现。
- **`checks.strength`**（`needs_revision`）：**`needs_revision`（导读与摘要措辞精确度问题，零 Lean 证明缺陷）**：63 条 Lean 定理均准确可靠，确立了双锐阈值、`A ⇔ B ⊊ C' ⇒ C` 严格分离及 `Q_3` 对 `3/4` 的反驳，但以下文档夸大需修正后方可通过 `v2` 复审：（1）**精确达到误述（`DERIVATION.md:17`）**：写作“*the value [1/4] is reached by strictly positive finite rates*”，而 `q3_finite_rate_sensitivity_approx_quarter`（`Q3ErratumLimit.lean:309`）证明对任意 `δ, ε_0 > 0` 存在严格正 `W` 使 `|obsResponse - 1/4| < δ` 且 `|steadyState - π_two| < ε_0`（任意逼近，该定理并未确立有限正速率下的精确达到；精确 `1/4` 仅对极限分布 `π_two` 证于 `cov_Q_bound_alphaGray_eq_quarter`）；（2）**摘要信任边界与极小性过强（`paper/main.tex:143`）**：（i）陈述 `N ≤ 5` SI 定理 1（`U(G) = D(G)`）全枚举（`21,589/21,589` 族）时未标注其属仓外计算且仓内无回放脚本（`README.md` 已披露），（ii）称 `1/4` 为“唯一可构造最小灵敏度真值”，未区分 Lean 仅证上界见证（`≤ 1/4` 并反驳 `3/4`，`README.md` 写作 *at most 1/4*）而全族下界来自外部枚举（`main.tex:671–676`）；（3）**未明示登记口径与旧路径/旧工具链（`paper/main.tex:728, 737`）**：所写 `224` 条公共定理确为 24 个 Lean 文件的总数（与 `README.md:75` 一致），但未注明其中 `63` 条登记于 `formalization.yaml`，且残留旧入口 `FancherHorowitz.lean` 与 `Lean v4.34.1`（`620b4b4b` 为 `Conjectures/FancherHorowitz/Main.lean`、`v4.36.0`）。
- **`boundaries`**：**待修正项**：（i）将 `DERIVATION.md:17` 改为由严格正有限速率“任意逼近 `1/4`”；（ii）在 `paper/main.tex:143` 补齐 `N ≤ 5` 外部枚举与 `1/4` 外部下界的证据分层标注；（iii）在 `paper/main.tex:728, 737` 保留双计数并明示口径（24 个 Lean 文件共 `224` 条公共定理 / `formalization.yaml` 登记 `63` 条），并将 `FancherHorowitz.lean` 同步为 `Conjectures/FancherHorowitz/Main.lean`、`Lean v4.34.1` 更新为 `v4.36.0`。其他边界：`N ≤ 3` 猜想 C（`N3Complete.lean`）在源码树内但未登记；Lean 形式化对象为生成树有限和（与物理导数 `∂_λ ln π_r` 的对应属建模步骤，不含熵产生率或方差型 TUR）；`N ≥ 5` 一般猜想 C 与 `N ≥ 6` SI 定理 1 仍开放。
- **`evidence`**：一手文献：伴随论文 `Conjectures/FancherHorowitz/paper/main.tex`（Zenodo DOI `10.5281/zenodo.25106436`；`DERIVATION.md`；`README.md`）。`standard_only` 公理档位由仓库 CI 在 `audited_commit` （`620b4b4ba67f82766f1aef1448e9a852e3248c7c`）上认证；双盲语义审稿会话为严格只读源码审查，未触发项目重构建。可复现公理复查命令：

```bash
scripts/verify_axioms.sh --profile standard_only Conjectures.FancherHorowitz.AdjointDualityC \
  FancherHorowitz.adjObs_surjective_zeroSum FancherHorowitz.balLaplacian_strictly_accretive FancherHorowitz.conjectureC_iff_forall_adjObs_bound \
  FancherHorowitz.conjectureC_iff_forall_eq8 FancherHorowitz.globalW_potential_implies_adjObs_bound FancherHorowitz.oneSidedBinaryCut_eq8_all_N
scripts/verify_axioms.sh --profile standard_only Conjectures.FancherHorowitz.BidirectedCycles FancherHorowitz.conjectureA_bidirCycle FancherHorowitz.isUniquelyConstructable_bidirCycle_iff
scripts/verify_axioms.sh --profile standard_only Conjectures.FancherHorowitz.BinaryCutConjectureC FancherHorowitz.adjoint_edge_identity_all_N FancherHorowitz.adjoint_trilinear_identity_all_N FancherHorowitz.binaryCut_conjectureC_all_N FancherHorowitz.kirchhoff_stationary_all_N
scripts/verify_axioms.sh --profile standard_only Conjectures.FancherHorowitz.BipartiteCutC \
  FancherHorowitz.bidirected_allCuts_N_le_five FancherHorowitz.bidirected_twoComponent_binaryCut_all_N FancherHorowitz.bipartite_minSideTwo_conjectureC_all_N \
  FancherHorowitz.bipartite_minSideTwo_eq8_all_N FancherHorowitz.bipartite_voronoiSC_conjectureC_all_N FancherHorowitz.multi_bipartite_minSideTwo_conjectureC_all_N
scripts/verify_axioms.sh --profile standard_only Conjectures.FancherHorowitz.CactusClosure FancherHorowitz.conjectureADom_bidirCycle FancherHorowitz.conjectureADom_wedge FancherHorowitz.conjectures_cactus_spanning_subgraph
scripts/verify_axioms.sh --profile standard_only Conjectures.FancherHorowitz.DetailedBalance FancherHorowitz.conjectureADom_detailedBalance
scripts/verify_axioms.sh --profile standard_only Conjectures.FancherHorowitz.GeneralTheorems FancherHorowitz.conjectureA_iff_conjectureB
scripts/verify_axioms.sh --profile standard_only Conjectures.FancherHorowitz.GeneralizedTheta FancherHorowitz.conjectureADom_generalizedTheta FancherHorowitz.conjectures_K2k FancherHorowitz.multiConjectures_K2k_all_multigraphs
scripts/verify_axioms.sh --profile standard_only Conjectures.FancherHorowitz.MultigraphLifting FancherHorowitz.multiConjectureA_iff_multiConjectureB FancherHorowitz.multiConjectures_at_most_four_states FancherHorowitz.multiConjectures_bidirCycle_all_multigraphs
scripts/verify_axioms.sh --profile standard_only Conjectures.FancherHorowitz.N4Complete FancherHorowitz.conjectureADom_K4 FancherHorowitz.conjectures_four_state_of_strongly_connected FancherHorowitz.sharp_dimension_threshold_AB
scripts/verify_axioms.sh --profile standard_only Conjectures.FancherHorowitz.OneSidedBinaryCutC \
  FancherHorowitz.multi_adjoint_trilinear_gap_all_N FancherHorowitz.multi_oneSidedBinaryCut_conjectureC_all_N FancherHorowitz.not_gcs_K22_all_families \
  FancherHorowitz.oneSidedBinaryCut_conjectureC_all_N FancherHorowitz.singletonCut_conjectureC_all_N
scripts/verify_axioms.sh --profile standard_only Conjectures.FancherHorowitz.Q3Erratum FancherHorowitz.q3_erratum_refutation
scripts/verify_axioms.sh --profile standard_only Conjectures.FancherHorowitz.Q3ErratumLimit FancherHorowitz.q3_finite_rate_refutes_three_quarters FancherHorowitz.q3_finite_rate_sensitivity_approx_quarter
scripts/verify_axioms.sh --profile standard_only Conjectures.FancherHorowitz.RefutationAB_N5 FancherHorowitz.L_n5_separation_gap FancherHorowitz.not_conjectureA_G_n5 FancherHorowitz.not_conjectureB_G_n5
scripts/verify_axioms.sh --profile standard_only Conjectures.FancherHorowitz.RefutationCompleteGraphs FancherHorowitz.not_conjectureB_completeGraph_all_ge_five
scripts/verify_axioms.sh --profile standard_only Conjectures.FancherHorowitz.SingleBranching FancherHorowitz.conjectureADom_singleBranching FancherHorowitz.multiConjectures_bicyclic FancherHorowitz.multiConjectures_singleBranching_all_multigraphs FancherHorowitz.pl_first_hit_prob
scripts/verify_axioms.sh --profile standard_only Conjectures.FancherHorowitz.StrictSeparationN5 FancherHorowitz.conjectureC_G_n5 FancherHorowitz.conjectureC_prime_G_n5 FancherHorowitz.strict_separation_AB_vs_C
scripts/verify_axioms.sh --profile standard_only Conjectures.FancherHorowitz.SubgraphClosure FancherHorowitz.conjectureA_of_spanning_supergraph
scripts/verify_axioms.sh --profile standard_only Conjectures.FancherHorowitz.ThetaK23Complete FancherHorowitz.conjectureADom_K23 FancherHorowitz.conjectureADom_Theta123
scripts/verify_axioms.sh --profile standard_only Conjectures.FancherHorowitz.TreewidthTwoComplete \
  FancherHorowitz.G_n5_hasK4Minor FancherHorowitz.P_mat_balFlux FancherHorowitz.balancedFlux_conjectureADom_noK4Minor \
  FancherHorowitz.conjectureADom_noK4Minor FancherHorowitz.multiConjectures_noK4Minor FancherHorowitz.noK4Minor_exists_deg_le_two \
  FancherHorowitz.noK4Minor_of_contract FancherHorowitz.noK4Minor_of_subgraph FancherHorowitz.sharp_minor_threshold_AB
```

### SA-Conjecture-Mohar-MedianEigenvalues-v1

```yaml
record_id: SA-Conjecture-Mohar-MedianEigenvalues-v1
audit_kind: catalog_entry
entry_id: Conjecture-Mohar-MedianEigenvalues
module: Conjectures/Mohar
watched_files:
  - Conjectures/Mohar/D4/CertificateBounds.lean
  - Conjectures/Mohar/D4/GraphMoments.lean
  - Conjectures/Mohar/D4/Integrality.lean
  - Conjectures/Mohar/D4/IntervalBounds.lean
  - Conjectures/Mohar/D4/Main.lean
  - Conjectures/Mohar/D4/Polynomials.lean
  - Conjectures/Mohar/Extensions/Conjecture62Extensions.lean
  - Conjectures/Mohar/Extensions/Conjecture62Girth.lean
  - Conjectures/Mohar/Extensions/Conjecture64Connected.lean
  - Conjectures/Mohar/Extensions/Conjecture64Disproof.lean
  - Conjectures/Mohar/Extensions/NonProjectivePlaneGaps.lean
  - Conjectures/Mohar/General/GraphMoments.lean
  - Conjectures/Mohar/General/Integrality.lean
  - Conjectures/Mohar/General/LargeD.lean
  - Conjectures/Mohar/General/MoharAllD.lean
  - Conjectures/Mohar/General/MoharTheorem.lean
  - Conjectures/Mohar/General/Pilot6.lean
  - Conjectures/Mohar/General/Pilot7.lean
  - Conjectures/Mohar/General/ReflectiveArithmetic.lean
  - Conjectures/Mohar/General/ReflectiveChecker.lean
  - Conjectures/Mohar/General/ReflectivePolynomials.lean
  - Conjectures/Mohar/General/SmallDegrees/D11.lean
  - Conjectures/Mohar/General/SmallDegrees/D12.lean
  - Conjectures/Mohar/General/SmallDegrees/D13.lean
  - Conjectures/Mohar/General/SmallDegrees/D14.lean
  - Conjectures/Mohar/General/SmallDegrees/D15.lean
  - Conjectures/Mohar/General/SmallDegrees/D16.lean
  - Conjectures/Mohar/General/SmallDegrees/D18.lean
  - Conjectures/Mohar/General/SmallDegrees/D19.lean
  - Conjectures/Mohar/General/SmallDegrees/D20.lean
  - Conjectures/Mohar/General/SmallDegrees/D21.lean
  - Conjectures/Mohar/General/SmallDegrees/D22.lean
  - Conjectures/Mohar/General/SmallDegrees/D23.lean
  - Conjectures/Mohar/General/SmallDegrees/D24.lean
  - Conjectures/Mohar/General/SmallDegrees/D25.lean
  - Conjectures/Mohar/General/SmallDegrees/D27.lean
  - Conjectures/Mohar/General/SmallDegrees/D28.lean
  - Conjectures/Mohar/General/SmallDegrees/D29.lean
  - Conjectures/Mohar/General/SmallDegrees/D3.lean
  - Conjectures/Mohar/General/SmallDegrees/D30.lean
  - Conjectures/Mohar/General/SmallDegrees/D31.lean
  - Conjectures/Mohar/General/SmallDegrees/D32.lean
  - Conjectures/Mohar/General/SmallDegrees/D33.lean
  - Conjectures/Mohar/General/SmallDegrees/D34.lean
  - Conjectures/Mohar/General/SmallDegrees/D35.lean
  - Conjectures/Mohar/General/SmallDegrees/D36.lean
  - Conjectures/Mohar/General/SmallDegrees/D38.lean
  - Conjectures/Mohar/General/SmallDegrees/D39.lean
  - Conjectures/Mohar/General/SmallDegrees/D8.lean
  - Conjectures/Mohar/General/SmallDegrees/D9.lean
  - Conjectures/Mohar/General/SmallDegreesAll.lean
  - Conjectures/Mohar/General/UpperAndSquare.lean
  - Conjectures/Mohar/DERIVATION.md
  - Conjectures/Mohar/README.md
  - Conjectures/Mohar/README.zh-CN.md
  - Conjectures/Mohar/paper/main.tex
  - lake-manifest.json
  - lean-toolchain
audited_commit: 620b4b4ba67f82766f1aef1448e9a852e3248c7c
scope: full_registered_decls
derived_status: current
auditors:
  claude_opus_5_5: verified_with_caveats
  gpt_6_2_astra: needs_revision
verdict: needs_revision
audited_declarations_count: 64
audited_declarations:
  - MoharD4.mohar_d4_neg_tail_lt_general
  - MoharD4.mohar_d4_neg_tail_lt
  - MoharD4.mohar_d4_lower_median_ge_neg_sqrt_three_general
  - MoharD4.mohar_d4_lower_median_ge_neg_sqrt_three
  - MoharGeneral.mohar_neg_tail_lt
  - MoharGeneral.mohar_lower_bound
  - MoharGeneral.mohar_median_bounds
  - MoharGeneral.mohar_median_abs_bounds
  - MoharGeneral.mohar_median_abs_bounds_fin
  - MoharGeneral.mohar_median_abs_bounds_ge_two
  - MoharGeneral.mohar_median_abs_bounds_ge_two_fin
  - MoharExtensions.petersenRook_degree_sum
  - MoharExtensions.petersenRook_average_degree
  - MoharExtensions.petersenRook_average_degree_range
  - MoharExtensions.petersenRookVector_eigen
  - MoharExtensions.petersenRookVector_independent
  - MoharExtensions.petersenRook_card_eigenvalues_le_neg_two
  - MoharExtensions.petersenRook_lower_median_le_neg_two
  - MoharExtensions.conjecture64_disproved
  - MoharExtensions.not_conjecture64
  - MoharExtensions.connectedWitness_connected
  - MoharExtensions.connectedWitness_degree_sum
  - MoharExtensions.connectedWitness_average_degree
  - MoharExtensions.connectedWitness_card_eigenvalues_le_neg_two
  - MoharExtensions.connectedWitness_lower_median_le_neg_two
  - MoharExtensions.connectedWitness_lower_median_eq_neg_two
  - MoharExtensions.conjecture64_connected_disproved
  - MoharExtensions.not_conjecture64_connected
  - MoharExtensions.mohar_d4_median_abs_le_five_fourths_of_traces
  - MoharExtensions.girth7_adjacency_moments
  - MoharExtensions.mohar_d4_girth7_median_abs_le_five_fourths
  - MoharExtensions.mohar_d4_girth7_median_abs_le_sqrt_two
  - MoharExtensions.mohar_d4_tf_sparse_cycles_le_seven_fifths
  - MoharExtensions.card_eigenvalue_tail_add_finrank_le
  - MoharExtensions.card_eigenvalue_tail_le_compl
  - MoharExtensions.median_abs_le_of_principal_form
  - MoharExtensions.lower_median_of_principal_form
  - MoharExtensions.lower_median_ge_neg_one_of_induced_cliques
  - MoharExtensions.median_abs_le_of_weighted_adjacency
  - MoharExtensions.median_abs_le_sqrt_two_of_induced_paths
  - MoharExtensions.block_tail_le_of_one_vector
  - MoharExtensions.median_abs_le_of_independent_part_vector
  - MoharExtensions.median_abs_le_sqrt_two_of_cross_neighbor_difference
  - MoharExtensions.cubic_adjacency_tail_counts
  - MoharExtensions.edgeIncidence_mul_transpose
  - MoharExtensions.edgeIncidence_transpose_mul
  - MoharExtensions.lineGraph_median_abs_le_seven_fifths
  - MoharExtensions.squareFree_regular_fourth_diag
  - MoharExtensions.cubic_squareFree_fourth_trace
  - MoharExtensions.lineGraph_squareFree_cubic_median_abs_le_seven_fifths
  - MoharExtensions.projectivePlanePolynomial_diagonal_zero
  - MoharExtensions.projectivePlanePolynomial_indefinite
  - MoharExtensions.degreeEight_moment_matching_tail_obstruction
  - MoharExtensions.no_degreeEight_tail_majorant
  - MoharGeneral.bruck_ryser_order_six
  - MoharGeneral.not_hasProjectivePlane_six
  - MoharGeneral.projectivePlane_spectral_defect
  - MoharGeneral.mohar_non_pp_upper_gap
  - MoharGeneral.mohar_non_pp_triangle_free_lower_gap
  - MoharGeneral.mohar_d4_connected_nonbipartite_upper_gap
  - MoharGeneral.mohar_d7_upper_gap
  - MoharGeneral.mohar_d7_triangle_free_lower_gap
  - MoharGeneral.mohar_d11_upper_gap
  - MoharGeneral.mohar_d11_triangle_free_lower_gap
```

- **`checks.symbol`**：64 条已登记 FQN 在 8 个模块中均唯一对应公开定理（`D4.Main` 4、`General.MoharTheorem` 5、`General.MoharAllD` 2、`Extensions.Conjecture64Disproof` 9、`Extensions.Conjecture64Connected` 8、`Extensions.Conjecture62Girth` 5、`Extensions.Conjecture62Extensions` 21、`Extensions.NonProjectivePlaneGaps` 10），零 `sorry`/`admit`/`axiom`/`native_decide`（有限度数反射证书采用内核求值 `decide +kernel`）。降序 `eigenvalues₀` 上的零基中位索引 `⌊(n - 1)/2⌋` 与 `⌊n/2⌋` 符合 Mohar 约定。定理无条件证明全部 `d ≥ 2` 的 Mohar 猜想（`|λ_h|, |λ_ℓ| ≤ √(d - 1)`）、非连通（`Petersen ⊔ (K_4 □ K_4)`，`d̄ = 63/13`）与连通（16 顶点 `E_8` 根图，`d̄ = 39/8`）的猜想 6.4 反例（分别覆盖 `[63/13, 5)` 与 `[39/8, 5)`）、定量间隙（`d = 4` 连通非二分 `1/166723584`、`d = 7` 经 Bruck–Ryser 6 阶无条件 `1/47752317312`、`d = 11` 以 `¬ HasProjectivePlane 10` 为条件 `1/4572158008704`）及猜想 6.2 结构界（围长 `≥ 7` 得 `5/4`、稀疏无三角形与三次线图得 `7/5` 及 8 次矩不可行定理）。
- **`checks.premises`**：有限非空无向简单图、可判定邻接与逐点 `degree v ≤ d`。`d = 2` 单独处理，`d ≥ 3` 综合解析大度（`d ≥ 40`）、完全平方 `d = k² + 1` 与有限反射证书。`HasProjectivePlane q` 定义为 `q² + q + 1` 阶 0/1 矩阵满足 `N Nᵀ = q I + J`（`q = 6` 在内核证不存在；`¬ HasProjectivePlane 10` 作为 `d = 11` 显式前提）。无三角形下侧间隙要求 `tr(A³) = 0`；`7/5` 稀疏圈界要求显式迹预算 `tr(A⁵)/10 + max(0, sixthTraceExcess)/12 ≤ (4/3)|V|`。
- **`checks.strength`**（`needs_revision`）：**`needs_revision`（论文证据归属与脚本引用问题，零 Lean 证明缺陷）**：全 `d ≥ 2` 主定理、两项猜想 6.4 反例、定量间隙及猜想 6.2 结构界均忠实成立，但 `paper/main.tex` 中有三处归属/工具表述需修正后方可通过 `v2` 复审：（1）**等号与不等号归属混淆（`paper/main.tex:118`）**：将含精确等式 `λ_ℓ(G_0) = -2` 的非连通猜想 6.4 整条标为 *Lean 4 verified*，而 `Conjecture64Disproof.lean` 仅登记不等式 `petersenRook_lower_median_le_neg_two`（`≤ -2`，已足以反驳；等号由论文图谱解析补足，不同于连通见证确有 `connectedWitness_lower_median_eq_neg_two`）；（2）**图到矩元组的未形式化桥接（`paper/main.tex:168, 781–795`）**：将 78 顶点围长 6 四正则非二分图的 8 次矩不可行定理整段标为 *Lean 4 verified*，但 `Conjecture62Extensions.lean` 直接硬编码 9 元组 `degreeEightMoment = (78, 0, 312, 0, 2184, 0, 24624, 56, 343880)/78`，未在 Lean 中构造该 78 顶点图或验证其围长、非二分性与邻接迹；（3）**命名空间计数与不存在的脚本名（`paper/main.tex:64, 823`）**：将 64 条记为 `7` 条 `MoharGeneral`、`53` 条 `MoharExtensions`、`4` 条 `MoharD4`（按登记 FQN 命名空间，`Extensions/NonProjectivePlaneGaps.lean` 的 10 条属于 `MoharGeneral`，实际应为 `17 / 43 / 4`，`README.md` 已对此做目录与命名空间区分），并引用了仓内不存在的 `verify_mohar.sh` 与 `verify_extensions.sh`（实际入口为 `scripts/verify_axioms.sh` 与 `scripts/check_repo.py`）。
- **`boundaries`**：**待修正项**：（i）在 `paper/main.tex:118` 区分 Lean 核验的 `λ_ℓ(G_0) ≤ -2` 与解析等号 `= -2`；（ii）在 `paper/main.tex:168, 781–795` 将 78 顶点图到 9 阶矩元组的计算单独标为外部/精确有理证据，保留十点测度障碍与 LP 对偶不可行定理为 Lean 核验；（iii）在 `paper/main.tex:64, 823` 修正 `17 / 43 / 4` 命名空间口径（或显式注明 `7 / 53 / 4` 为目录拆分）并将不存在的脚本名替换为 `scripts/verify_axioms.sh` 与 `scripts/check_repo.py`。注：`paper/main.tex` 已准确标注 `Lean 4 (v4.36.0)`。一般猜想 6.2（`√2`）仍开放；猜想 6.4 正向区制、六阶加权缺陷与 `n ≤ 12` 枚举不在 64 条 Lean 声明内。
- **`evidence`**：一手文献：伴随论文 `Conjectures/Mohar/paper/main.tex`（Zenodo DOI `10.5281/zenodo.25106438`；`DERIVATION.md`；`README.md`）。`standard_only` 公理档位由仓库 CI 在 `audited_commit` （`620b4b4ba67f82766f1aef1448e9a852e3248c7c`）上认证；双盲语义审稿会话为严格只读源码审查，未触发项目重构建。可复现公理复查命令：

```bash
scripts/verify_axioms.sh --profile standard_only Conjectures.Mohar.D4.Main MoharD4.mohar_d4_neg_tail_lt_general MoharD4.mohar_d4_neg_tail_lt MoharD4.mohar_d4_lower_median_ge_neg_sqrt_three_general MoharD4.mohar_d4_lower_median_ge_neg_sqrt_three
scripts/verify_axioms.sh --profile standard_only Conjectures.Mohar.General.MoharTheorem \
  MoharGeneral.mohar_neg_tail_lt MoharGeneral.mohar_lower_bound MoharGeneral.mohar_median_bounds \
  MoharGeneral.mohar_median_abs_bounds MoharGeneral.mohar_median_abs_bounds_fin
scripts/verify_axioms.sh --profile standard_only Conjectures.Mohar.General.MoharAllD MoharGeneral.mohar_median_abs_bounds_ge_two MoharGeneral.mohar_median_abs_bounds_ge_two_fin
scripts/verify_axioms.sh --profile standard_only Conjectures.Mohar.Extensions.Conjecture64Disproof \
  MoharExtensions.petersenRook_degree_sum MoharExtensions.petersenRook_average_degree MoharExtensions.petersenRook_average_degree_range \
  MoharExtensions.petersenRookVector_eigen MoharExtensions.petersenRookVector_independent MoharExtensions.petersenRook_card_eigenvalues_le_neg_two \
  MoharExtensions.petersenRook_lower_median_le_neg_two MoharExtensions.conjecture64_disproved MoharExtensions.not_conjecture64
scripts/verify_axioms.sh --profile standard_only Conjectures.Mohar.Extensions.Conjecture64Connected \
  MoharExtensions.connectedWitness_connected MoharExtensions.connectedWitness_degree_sum MoharExtensions.connectedWitness_average_degree \
  MoharExtensions.connectedWitness_card_eigenvalues_le_neg_two MoharExtensions.connectedWitness_lower_median_le_neg_two MoharExtensions.connectedWitness_lower_median_eq_neg_two \
  MoharExtensions.conjecture64_connected_disproved MoharExtensions.not_conjecture64_connected
scripts/verify_axioms.sh --profile standard_only Conjectures.Mohar.Extensions.Conjecture62Girth \
  MoharExtensions.mohar_d4_median_abs_le_five_fourths_of_traces MoharExtensions.girth7_adjacency_moments MoharExtensions.mohar_d4_girth7_median_abs_le_five_fourths \
  MoharExtensions.mohar_d4_girth7_median_abs_le_sqrt_two MoharExtensions.mohar_d4_tf_sparse_cycles_le_seven_fifths
scripts/verify_axioms.sh --profile standard_only Conjectures.Mohar.Extensions.Conjecture62Extensions \
  MoharExtensions.card_eigenvalue_tail_add_finrank_le MoharExtensions.card_eigenvalue_tail_le_compl MoharExtensions.median_abs_le_of_principal_form \
  MoharExtensions.lower_median_of_principal_form MoharExtensions.lower_median_ge_neg_one_of_induced_cliques MoharExtensions.median_abs_le_of_weighted_adjacency \
  MoharExtensions.median_abs_le_sqrt_two_of_induced_paths MoharExtensions.block_tail_le_of_one_vector MoharExtensions.median_abs_le_of_independent_part_vector \
  MoharExtensions.median_abs_le_sqrt_two_of_cross_neighbor_difference MoharExtensions.cubic_adjacency_tail_counts MoharExtensions.edgeIncidence_mul_transpose \
  MoharExtensions.edgeIncidence_transpose_mul MoharExtensions.lineGraph_median_abs_le_seven_fifths MoharExtensions.squareFree_regular_fourth_diag \
  MoharExtensions.cubic_squareFree_fourth_trace MoharExtensions.lineGraph_squareFree_cubic_median_abs_le_seven_fifths MoharExtensions.projectivePlanePolynomial_diagonal_zero \
  MoharExtensions.projectivePlanePolynomial_indefinite MoharExtensions.degreeEight_moment_matching_tail_obstruction MoharExtensions.no_degreeEight_tail_majorant
scripts/verify_axioms.sh --profile standard_only Conjectures.Mohar.Extensions.NonProjectivePlaneGaps \
  MoharGeneral.bruck_ryser_order_six MoharGeneral.not_hasProjectivePlane_six MoharGeneral.projectivePlane_spectral_defect \
  MoharGeneral.mohar_non_pp_upper_gap MoharGeneral.mohar_non_pp_triangle_free_lower_gap MoharGeneral.mohar_d4_connected_nonbipartite_upper_gap \
  MoharGeneral.mohar_d7_upper_gap MoharGeneral.mohar_d7_triangle_free_lower_gap MoharGeneral.mohar_d11_upper_gap \
  MoharGeneral.mohar_d11_triangle_free_lower_gap
```

## 追加的 v2 复审与刷新记录（d3ab7113）

以下 10 条独立双盲 `v2` 记录均锚定于 `audited_commit: d3ab711339b6e37f6b96b70b94b4a8cf55a583b0`（紧随 PR #69、PR #70、PR #71 之后的 PR #72 提交）。这批记录一并完成此前全部 5 项 `v1` 伴随论文措辞、复现与内核归属问题的复审通过，刷新 4 套源码未变动的 `9708f572` 伴随论文套件并依常设套件局部监听政策从 `watched_files` 移除全局 `PAPERS.md`，并在 PR #69 保持行为不变的 `CollisionTheory.ModelAssumptions` 重构后刷新 `M4-W16-TransitionStateTheory`。全部 10 个条目（共 687 条已登记声明）的每条 FQN 均与 `formalization.yaml` 逐字一致，零 `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`，使 Tier-0 语义审计通过覆盖率达到 **39 / 39（100.0%）**（**0 条 `needs_revision`**、**0 条 `stale`**、**0 条 `pending`**）。

### SA-Conjecture-Muller-AtomicQ2-PowerThreshold-v2

```yaml
record_id: SA-Conjecture-Muller-AtomicQ2-PowerThreshold-v2
audit_kind: catalog_entry
entry_id: Conjecture-Muller-AtomicQ2-PowerThreshold
module: Conjectures/MullerQ2Atomic
watched_files:
  - Conjectures/MullerQ2Atomic/CHFContinuumDisproof.lean
  - Conjectures/MullerQ2Atomic/Main.lean
  - Conjectures/MullerQ2Atomic/MullerQ2NeonContinuum.lean
  - Conjectures/MullerQ2Atomic/MullerQ2ShellMechanism.lean
  - Conjectures/MullerQ2Atomic/PowerFunctionalSharpThreshold.lean
  - Conjectures/MullerQ2Atomic/DERIVATION.md
  - Conjectures/MullerQ2Atomic/README.md
  - Conjectures/MullerQ2Atomic/paper/main.tex
  - Conjectures/MullerQ2Atomic/paper/sections/01_introduction.tex
  - Conjectures/MullerQ2Atomic/paper/sections/02_setting.tex
  - Conjectures/MullerQ2Atomic/paper/sections/03_mechanism.tex
  - Conjectures/MullerQ2Atomic/paper/sections/04_main_theorem.tex
  - Conjectures/MullerQ2Atomic/paper/sections/05_chf.tex
  - Conjectures/MullerQ2Atomic/paper/sections/06_power.tex
  - Conjectures/MullerQ2Atomic/paper/sections/07_verification.tex
  - Conjectures/MullerQ2Atomic/paper/sections/08_exploratory.tex
  - Conjectures/MullerQ2Atomic/paper/sections/09_discussion.tex
  - Conjectures/MullerQ2Atomic/paper/sections/10_ai_disclosure.tex
  - Conjectures/MullerQ2Atomic/paper/sections/11_data_availability.tex
  - lake-manifest.json
  - lean-toolchain
audited_commit: d3ab711339b6e37f6b96b70b94b4a8cf55a583b0
scope: full_registered_decls
derived_status: current
supersedes: SA-Conjecture-Muller-AtomicQ2-PowerThreshold-v1
auditors:
  claude_opus_5_5: verified_with_caveats
  gpt_6_2_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 149
audited_declarations:
  - MullerQ2ShellMechanism.mp2Monopole_eq
  - MullerQ2ShellMechanism.mullerMonopole_square
  - MullerQ2ShellMechanism.mullerMonopole_lower
  - MullerQ2ShellMechanism.mullerMonopoleOpt_eq
  - MullerQ2ShellMechanism.mullerMonopole_minimum
  - MullerQ2ShellMechanism.monopole_muller_minus_mp2
  - MullerQ2ShellMechanism.monopole_gap_zero_at_K1
  - MullerQ2ShellMechanism.monopole_gap_pos_of_two_le
  - MullerQ2ShellMechanism.monopole_mp2_ratio
  - MullerQ2ShellMechanism.resolvent_identity
  - MullerQ2ShellMechanism.resolvent_residual_upper
  - MullerQ2ShellMechanism.resolvent_muller_lower
  - MullerQ2ShellMechanism.sylvester_equation
  - MullerQ2ShellMechanism.sylvester_minimum
  - MullerQ2ShellMechanism.sylvester_posSemidef
  - MullerQ2ShellMechanism.centrifugal_comparison
  - MullerQ2ShellMechanism.high_l_telescoping
  - MullerQ2ShellMechanism.high_l_sum_bound
  - MullerQ2ShellMechanism.hydrogenic_slater_condon_table
  - MullerQ2ShellMechanism.mullerN2Core_eq
  - MullerQ2ShellMechanism.neon_closed_shell_agrees
  - MullerQ2ShellMechanism.neon_first_order_energy_exact
  - MullerQ2ShellMechanism.neon_zeroth_order_energy_exact
  - MullerQ2ShellMechanism.li_fci_levels_exact
  - MullerQ2ShellMechanism.li_fci_hamiltonian_diagonal
  - MullerQ2ShellMechanism.li_fci_energy_exact
  - MullerQ2ShellMechanism.li_fci_ground_energy
  - MullerQ2ShellMechanism.li_muller_strictly_below_fci
  - CHFContinuumDisproof.occupation_split
  - CHFContinuumDisproof.occupation_polynomial
  - CHFContinuumDisproof.occupation_le_sqrt
  - CHFContinuumDisproof.finite_rank_functional_ordering
  - CHFContinuumDisproof.single_site_self_interaction
  - CHFContinuumDisproof.single_site_self_interaction_neg
  - CHFContinuumDisproof.ims_gradient_identity
  - CHFContinuumDisproof.ims_differentiated_partition
  - CHFContinuumDisproof.ims_trigonometric_gradient
  - CHFContinuumDisproof.ims_trigonometric_partition_derivatives
  - CHFContinuumDisproof.ims_pointwise_quadratic_form
  - CHFContinuumDisproof.hydrogen_ims_lower
  - CHFContinuumDisproof.ims_integrated_quadratic_form
  - CHFContinuumDisproof.hydrogen_radial_moment
  - CHFContinuumDisproof.hydrogen_1s_direct_radial_integral
  - CHFContinuumDisproof.hydrogen_transition_radial_integral
  - CHFContinuumDisproof.sto_spin_trial_expansion
  - CHFContinuumDisproof.sto_trial_formula
  - CHFContinuumDisproof.sto_trial_strict_upper
  - CHFContinuumDisproof.pi_lt_twenty_two_sevenths
  - CHFContinuumDisproof.ims_rational_lower
  - CHFContinuumDisproof.sto_ims_gap_20
  - CHFContinuumDisproof.sto_ims_gap_24
  - CHFContinuumDisproof.sto_ims_gap_32
  - CHFContinuumDisproof.sto_ims_gap_48
  - CHFContinuumDisproof.sto_ims_gap_64
  - CHFContinuumDisproof.chf_h2plus_continuum_upper_bound_disproof
  - CHFContinuumDisproof.chf_h2plus_continuum_at_twenty
  - CHFContinuumDisproof.hydrogen_trial_expansion
  - CHFContinuumDisproof.neutral_hydrogen_trial_strict_upper
  - CHFContinuumDisproof.neutral_hydrogen_exact_ground
  - CHFContinuumDisproof.chf_neutral_hydrogen_upper_bound_disproof
  - CHFContinuumDisproof.hydrogen_cutoff_1s_radial_integral
  - CHFContinuumDisproof.hydrogen_cutoff_2p_radial_integral
  - CHFContinuumDisproof.exp_neg_nat_upper
  - CHFContinuumDisproof.hydrogen_cutoff_tail_bounds
  - CHFContinuumDisproof.hydrogen_cutoff_errors
  - CHFContinuumDisproof.hydrogen_coupling_gt_one_sixty_fourth
  - CHFContinuumDisproof.hydrogen_cutoff_exchange_lower
  - CHFContinuumDisproof.cutoff_hydrogen_site_upper
  - CHFContinuumDisproof.neutral_h2_intersite_kernel
  - CHFContinuumDisproof.chf_neutral_h2_continuum_upper_bound_disproof
  - CHFContinuumDisproof.neutral_h2_gap_positive
  - PowerFunctionalSharpThreshold.power_young_minimum
  - PowerFunctionalSharpThreshold.power_young_scaled
  - PowerFunctionalSharpThreshold.chf_rounding_strict
  - PowerFunctionalSharpThreshold.chf_rounding_nonneg
  - PowerFunctionalSharpThreshold.low_energy_excess
  - PowerFunctionalSharpThreshold.tail_power_trace
  - PowerFunctionalSharpThreshold.leading_two_trace_bound
  - PowerFunctionalSharpThreshold.chf_correction_trace_weights
  - PowerFunctionalSharpThreshold.power_natural_orbital_rounding
  - PowerFunctionalSharpThreshold.chf_natural_orbital_rounding
  - PowerFunctionalSharpThreshold.pair_coupling_radial_formula
  - PowerFunctionalSharpThreshold.pair_drop_exact
  - PowerFunctionalSharpThreshold.rayleigh_quotient_drop
  - PowerFunctionalSharpThreshold.hf_square_completion
  - PowerFunctionalSharpThreshold.radial_response_slope_upper
  - PowerFunctionalSharpThreshold.hf_reference_lower_scaled
  - PowerFunctionalSharpThreshold.centered_rayleigh_quotient
  - PowerFunctionalSharpThreshold.two_determinant_reference_upper
  - PowerFunctionalSharpThreshold.HeLikeContinuumModel.power_le_hf
  - PowerFunctionalSharpThreshold.HeLikeContinuumModel.power_inf_mono
  - PowerFunctionalSharpThreshold.HeLikeContinuumModel.muller_le_power_and_hf
  - PowerFunctionalSharpThreshold.HeLikeContinuumModel.hf_reference_lower
  - PowerFunctionalSharpThreshold.HeLikeContinuumModel.exact_reference_upper
  - PowerFunctionalSharpThreshold.HeLikeContinuumModel.chf_eq_hf
  - PowerFunctionalSharpThreshold.HeLikeContinuumModel.power_lower_from_rounding
  - PowerFunctionalSharpThreshold.HeLikeContinuumModel.power_one_eq_hf
  - PowerFunctionalSharpThreshold.heLikeContinuumModel_nonempty
  - PowerFunctionalSharpThreshold.chf_he_like_lower_bound_disproof
  - PowerFunctionalSharpThreshold.power_functional_alpha_one
  - PowerFunctionalSharpThreshold.chf_he_like_gap_positive
  - PowerFunctionalSharpThreshold.power_functional_sharp_threshold_general
  - PowerFunctionalSharpThreshold.power_functional_alpha_three_quarters
  - PowerFunctionalSharpThreshold.power_functional_alpha_two_thirds
  - PowerFunctionalSharpThreshold.power_functional_alpha_three_fifths
  - PowerFunctionalSharpThreshold.power_gap_positive
  - MullerQ2NeonContinuum.loss_constants
  - MullerQ2NeonContinuum.offset_constants
  - MullerQ2NeonContinuum.spectral_gap
  - MullerQ2NeonContinuum.shifted_kinetic_form
  - MullerQ2NeonContinuum.localization_norms
  - MullerQ2NeonContinuum.trace_sqrt_bound
  - MullerQ2NeonContinuum.core_coulomb
  - MullerQ2NeonContinuum.prelocalization
  - MullerQ2NeonContinuum.prelocalization_quadratic
  - MullerQ2NeonContinuum.localized_quadratic_loss
  - MullerQ2NeonContinuum.localized_spectral_cut
  - MullerQ2NeonContinuum.rounding
  - MullerQ2NeonContinuum.rounding_angular_multiplicities
  - MullerQ2NeonContinuum.rounding_norms
  - MullerQ2NeonContinuum.exchange_monotonicity
  - MullerQ2NeonContinuum.virtual_projection_identity
  - MullerQ2NeonContinuum.virtual_projection
  - MullerQ2NeonContinuum.virtual_remainder
  - MullerQ2NeonContinuum.virtual_square_completion
  - MullerQ2NeonContinuum.singles_projection_identity
  - MullerQ2NeonContinuum.singles_projection
  - MullerQ2NeonContinuum.singles_remainder
  - MullerQ2NeonContinuum.singles_square_completion
  - MullerQ2NeonContinuum.angular_tail_constant
  - MullerQ2NeonContinuum.angular_tail_sum
  - MullerQ2NeonContinuum.muller_sturmian_offsets
  - MullerQ2NeonContinuum.muller_angular_tail
  - MullerQ2NeonContinuum.muller_lower_scaled
  - MullerQ2NeonContinuum.shifted_ten_electron_form
  - MullerQ2NeonContinuum.exact_trial_interaction_bound
  - MullerQ2NeonContinuum.ten_electron_pair_bound
  - MullerQ2NeonContinuum.trial_receipt_constants
  - MullerQ2NeonContinuum.exact_trial_certificate
  - MullerQ2NeonContinuum.trial_rayleigh_identity
  - MullerQ2NeonContinuum.normalized_offset_upper
  - MullerQ2NeonContinuum.exact_trial_rayleigh_upper
  - MullerQ2NeonContinuum.NeonContinuumModel.muller_lower
  - MullerQ2NeonContinuum.NeonContinuumModel.exact_upper
  - MullerQ2NeonContinuum.finite_charge_cutoff
  - MullerQ2NeonContinuum.muller_q2_neon_continuum_disproof
  - MullerQ2NeonContinuum.muller_q2_neon_continuum_disproof_nat
  - MullerQ2NeonContinuum.muller_q2_neon_continuum_asymptotic
  - MullerQ2NeonContinuum.neon_continuum_model_nonvacuous
```

- **`checks.symbol`**：四个证明模块中的全部 149 条已登记 FQN（`MullerQ2ShellMechanism` 28、`CHFContinuumDisproof` 43、`PowerFunctionalSharpThreshold` 35、`MullerQ2NeonContinuum` 43）均唯一解析到公开定理，零 `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`。套件全部 5 个 Lean 模块、`lake-manifest.json` 与 `lean-toolchain` 在 `620b4b4b..d3ab7113` 间逐字节不变，`formalization.yaml` 中的 149 条声明清单无变动。
- **`checks.premises`**：与 `v1` 一致：类氖反驳消费 `NeonContinuumModel` 与 `Z ≥ 933035176847`（`MullerQ2NeonContinuum.lean:40, 1006, 1086`）；CHF 连续域上界反驳消费 `HydrogenIMSData`、`HydrogenSTOData` 与严格间隙前提（`CHFContinuumDisproof.lean:331–356`）；双电子下界与幂泛函阈值定理消费 `HeLikeContinuumModel`（`PowerFunctionalSharpThreshold.lean:572, 861, 871, 894`），并配有显式非空见证（`neon_continuum_model_nonvacuous`、`heLikeContinuumModel_nonempty`）。
- **`checks.strength`**：`v1` 提出的全部文档、物理表述与复现问题均已在 `d3ab7113`（PR #70 与 PR #72）妥善修正且未引入新偏差：（1）`formalization.yaml:1725`、`PAPERS.md:44`、`DERIVATION.md:1` 与 `README.md` 均明确限定双侧 CHF 连续域反驳与幂泛函违例阈值（`α ∈ (1/2, 1]`）以连续域模型接口为条件，并标明 `α = 1/2` 端点下界引自 Frank–Lieb–Seiringer–Siedentop (2007) Prop. 12；（2）`paper/sections/05_chf.tex:58–61` 将错误的“无空间重叠”更正为两个 `1s` 空间轨道具有非零空间重叠、而相反自旋使自旋轨道正交从而交叉交换项为零；（3）`07_verification.tex` 与 `11_data_availability.tex` 中全部残留 `Lean v4.34.1` 已更新为 `v4.36.0`（全套件检索 0 命中）；（4）`07_verification.tex` 与 `11_data_availability.tex` 准确描述了 `scripts/verify_axioms.sh` 逐条输出 `[standard_only]` 与 `cmp` 覆盖校验的实际行为（移除虚构的 `PASS` 汇总行），更正四个证明模块直接位于 `Conjectures/MullerQ2Atomic/` 根目录（非 `Lean/` 子目录）且有理端点已内嵌于 `MullerQ2NeonContinuum.lean`，并将仓内可运行的 Lean 验证与未随仓分发的外部 Sturmian/有限 `Z` Python 流程明确分离。
- **`boundaries`**：已披露的范围边界沿用 `v1`：连续域反驳在抽象模型接口上量化，未在 Lean 中形式化 `N` 电子 Schrödinger 算子；非空见证仅证明代数相容性，不实例化物理库仑原子；`α = 1/2` 端点依赖外部 FLSS (2007) Prop. 12；外部 105 位 Sturmian 与有限 `Z` 证书生成脚本（`sturmian.py`、`finite_z.py`、`verify_finite_z_chain.py`）未随本仓分发。
- **`evidence`**：一手文献：伴随论文 `Conjectures/MullerQ2Atomic/paper/main.tex` 及 `sections/01–11*.tex`（Zenodo DOI `10.5281/zenodo.25106416`）；Frank, Lieb, Seiringer & Siedentop (2007), Prop. 12。`620b4b4b..d3ab7113` 差异仅涉及 `DERIVATION.md`、`README.md`、`paper/sections/{05_chf,07_verification,11_data_availability}.tex` 与 `formalization.yaml` 条目标题（0 处 `.lean` 改动）。`standard_only` 公理档位由仓库 CI 在 `audited_commit`（`d3ab711339b6e37f6b96b70b94b4a8cf55a583b0`）上认证；两份 `v2` 盲审均为严格只读源码审查，未触发重构建。可复现公理复查命令：

```bash
scripts/verify_axioms.sh --profile standard_only Conjectures.MullerQ2Atomic.MullerQ2ShellMechanism \
  MullerQ2ShellMechanism.mp2Monopole_eq MullerQ2ShellMechanism.mullerMonopole_square MullerQ2ShellMechanism.mullerMonopole_lower \
  MullerQ2ShellMechanism.mullerMonopoleOpt_eq MullerQ2ShellMechanism.mullerMonopole_minimum MullerQ2ShellMechanism.monopole_muller_minus_mp2 \
  MullerQ2ShellMechanism.monopole_gap_zero_at_K1 MullerQ2ShellMechanism.monopole_gap_pos_of_two_le MullerQ2ShellMechanism.monopole_mp2_ratio \
  MullerQ2ShellMechanism.resolvent_identity MullerQ2ShellMechanism.resolvent_residual_upper MullerQ2ShellMechanism.resolvent_muller_lower \
  MullerQ2ShellMechanism.sylvester_equation MullerQ2ShellMechanism.sylvester_minimum MullerQ2ShellMechanism.sylvester_posSemidef \
  MullerQ2ShellMechanism.centrifugal_comparison MullerQ2ShellMechanism.high_l_telescoping MullerQ2ShellMechanism.high_l_sum_bound \
  MullerQ2ShellMechanism.hydrogenic_slater_condon_table MullerQ2ShellMechanism.mullerN2Core_eq MullerQ2ShellMechanism.neon_closed_shell_agrees \
  MullerQ2ShellMechanism.neon_first_order_energy_exact MullerQ2ShellMechanism.neon_zeroth_order_energy_exact MullerQ2ShellMechanism.li_fci_levels_exact \
  MullerQ2ShellMechanism.li_fci_hamiltonian_diagonal MullerQ2ShellMechanism.li_fci_energy_exact MullerQ2ShellMechanism.li_fci_ground_energy \
  MullerQ2ShellMechanism.li_muller_strictly_below_fci
scripts/verify_axioms.sh --profile standard_only Conjectures.MullerQ2Atomic.CHFContinuumDisproof \
  CHFContinuumDisproof.occupation_split CHFContinuumDisproof.occupation_polynomial CHFContinuumDisproof.occupation_le_sqrt \
  CHFContinuumDisproof.finite_rank_functional_ordering CHFContinuumDisproof.single_site_self_interaction CHFContinuumDisproof.single_site_self_interaction_neg \
  CHFContinuumDisproof.ims_gradient_identity CHFContinuumDisproof.ims_differentiated_partition CHFContinuumDisproof.ims_trigonometric_gradient \
  CHFContinuumDisproof.ims_trigonometric_partition_derivatives CHFContinuumDisproof.ims_pointwise_quadratic_form CHFContinuumDisproof.hydrogen_ims_lower \
  CHFContinuumDisproof.ims_integrated_quadratic_form CHFContinuumDisproof.hydrogen_radial_moment CHFContinuumDisproof.hydrogen_1s_direct_radial_integral \
  CHFContinuumDisproof.hydrogen_transition_radial_integral CHFContinuumDisproof.sto_spin_trial_expansion CHFContinuumDisproof.sto_trial_formula \
  CHFContinuumDisproof.sto_trial_strict_upper CHFContinuumDisproof.pi_lt_twenty_two_sevenths CHFContinuumDisproof.ims_rational_lower \
  CHFContinuumDisproof.sto_ims_gap_20 CHFContinuumDisproof.sto_ims_gap_24 CHFContinuumDisproof.sto_ims_gap_32 \
  CHFContinuumDisproof.sto_ims_gap_48 CHFContinuumDisproof.sto_ims_gap_64 CHFContinuumDisproof.chf_h2plus_continuum_upper_bound_disproof \
  CHFContinuumDisproof.chf_h2plus_continuum_at_twenty CHFContinuumDisproof.hydrogen_trial_expansion CHFContinuumDisproof.neutral_hydrogen_trial_strict_upper \
  CHFContinuumDisproof.neutral_hydrogen_exact_ground CHFContinuumDisproof.chf_neutral_hydrogen_upper_bound_disproof CHFContinuumDisproof.hydrogen_cutoff_1s_radial_integral \
  CHFContinuumDisproof.hydrogen_cutoff_2p_radial_integral CHFContinuumDisproof.exp_neg_nat_upper CHFContinuumDisproof.hydrogen_cutoff_tail_bounds \
  CHFContinuumDisproof.hydrogen_cutoff_errors CHFContinuumDisproof.hydrogen_coupling_gt_one_sixty_fourth CHFContinuumDisproof.hydrogen_cutoff_exchange_lower \
  CHFContinuumDisproof.cutoff_hydrogen_site_upper CHFContinuumDisproof.neutral_h2_intersite_kernel CHFContinuumDisproof.chf_neutral_h2_continuum_upper_bound_disproof \
  CHFContinuumDisproof.neutral_h2_gap_positive
scripts/verify_axioms.sh --profile standard_only Conjectures.MullerQ2Atomic.PowerFunctionalSharpThreshold \
  PowerFunctionalSharpThreshold.power_young_minimum PowerFunctionalSharpThreshold.power_young_scaled PowerFunctionalSharpThreshold.chf_rounding_strict \
  PowerFunctionalSharpThreshold.chf_rounding_nonneg PowerFunctionalSharpThreshold.low_energy_excess PowerFunctionalSharpThreshold.tail_power_trace \
  PowerFunctionalSharpThreshold.leading_two_trace_bound PowerFunctionalSharpThreshold.chf_correction_trace_weights PowerFunctionalSharpThreshold.power_natural_orbital_rounding \
  PowerFunctionalSharpThreshold.chf_natural_orbital_rounding PowerFunctionalSharpThreshold.pair_coupling_radial_formula PowerFunctionalSharpThreshold.pair_drop_exact \
  PowerFunctionalSharpThreshold.rayleigh_quotient_drop PowerFunctionalSharpThreshold.hf_square_completion PowerFunctionalSharpThreshold.radial_response_slope_upper \
  PowerFunctionalSharpThreshold.hf_reference_lower_scaled PowerFunctionalSharpThreshold.centered_rayleigh_quotient PowerFunctionalSharpThreshold.two_determinant_reference_upper \
  PowerFunctionalSharpThreshold.HeLikeContinuumModel.power_le_hf PowerFunctionalSharpThreshold.HeLikeContinuumModel.power_inf_mono PowerFunctionalSharpThreshold.HeLikeContinuumModel.muller_le_power_and_hf \
  PowerFunctionalSharpThreshold.HeLikeContinuumModel.hf_reference_lower PowerFunctionalSharpThreshold.HeLikeContinuumModel.exact_reference_upper PowerFunctionalSharpThreshold.HeLikeContinuumModel.chf_eq_hf \
  PowerFunctionalSharpThreshold.HeLikeContinuumModel.power_lower_from_rounding PowerFunctionalSharpThreshold.HeLikeContinuumModel.power_one_eq_hf PowerFunctionalSharpThreshold.heLikeContinuumModel_nonempty \
  PowerFunctionalSharpThreshold.chf_he_like_lower_bound_disproof PowerFunctionalSharpThreshold.power_functional_alpha_one PowerFunctionalSharpThreshold.chf_he_like_gap_positive \
  PowerFunctionalSharpThreshold.power_functional_sharp_threshold_general PowerFunctionalSharpThreshold.power_functional_alpha_three_quarters PowerFunctionalSharpThreshold.power_functional_alpha_two_thirds \
  PowerFunctionalSharpThreshold.power_functional_alpha_three_fifths PowerFunctionalSharpThreshold.power_gap_positive
scripts/verify_axioms.sh --profile standard_only Conjectures.MullerQ2Atomic.MullerQ2NeonContinuum \
  MullerQ2NeonContinuum.loss_constants MullerQ2NeonContinuum.offset_constants MullerQ2NeonContinuum.spectral_gap \
  MullerQ2NeonContinuum.shifted_kinetic_form MullerQ2NeonContinuum.localization_norms MullerQ2NeonContinuum.trace_sqrt_bound \
  MullerQ2NeonContinuum.core_coulomb MullerQ2NeonContinuum.prelocalization MullerQ2NeonContinuum.prelocalization_quadratic \
  MullerQ2NeonContinuum.localized_quadratic_loss MullerQ2NeonContinuum.localized_spectral_cut MullerQ2NeonContinuum.rounding \
  MullerQ2NeonContinuum.rounding_angular_multiplicities MullerQ2NeonContinuum.rounding_norms MullerQ2NeonContinuum.exchange_monotonicity \
  MullerQ2NeonContinuum.virtual_projection_identity MullerQ2NeonContinuum.virtual_projection MullerQ2NeonContinuum.virtual_remainder \
  MullerQ2NeonContinuum.virtual_square_completion MullerQ2NeonContinuum.singles_projection_identity MullerQ2NeonContinuum.singles_projection \
  MullerQ2NeonContinuum.singles_remainder MullerQ2NeonContinuum.singles_square_completion MullerQ2NeonContinuum.angular_tail_constant \
  MullerQ2NeonContinuum.angular_tail_sum MullerQ2NeonContinuum.muller_sturmian_offsets MullerQ2NeonContinuum.muller_angular_tail \
  MullerQ2NeonContinuum.muller_lower_scaled MullerQ2NeonContinuum.shifted_ten_electron_form MullerQ2NeonContinuum.exact_trial_interaction_bound \
  MullerQ2NeonContinuum.ten_electron_pair_bound MullerQ2NeonContinuum.trial_receipt_constants MullerQ2NeonContinuum.exact_trial_certificate \
  MullerQ2NeonContinuum.trial_rayleigh_identity MullerQ2NeonContinuum.normalized_offset_upper MullerQ2NeonContinuum.exact_trial_rayleigh_upper \
  MullerQ2NeonContinuum.NeonContinuumModel.muller_lower MullerQ2NeonContinuum.NeonContinuumModel.exact_upper MullerQ2NeonContinuum.finite_charge_cutoff \
  MullerQ2NeonContinuum.muller_q2_neon_continuum_disproof MullerQ2NeonContinuum.muller_q2_neon_continuum_disproof_nat MullerQ2NeonContinuum.muller_q2_neon_continuum_asymptotic \
  MullerQ2NeonContinuum.neon_continuum_model_nonvacuous
```

### SA-Conjecture-2DLJ5to7-GlobalOptimality-v2

```yaml
record_id: SA-Conjecture-2DLJ5to7-GlobalOptimality-v2
audit_kind: catalog_entry
entry_id: Conjecture-2DLJ5to7-GlobalOptimality
module: Conjectures/MorseAnd2DLJ
watched_files:
  - Conjectures/MorseAnd2DLJ/GeneralRigidityUniqueness.lean
  - Conjectures/MorseAnd2DLJ/GeneralSoundnessKernel.lean
  - Conjectures/MorseAnd2DLJ/LJ2DSeparationAndWitness.lean
  - Conjectures/MorseAnd2DLJ/Main.lean
  - Conjectures/MorseAnd2DLJ/MorseSeparationAndTransition.lean
  - Conjectures/MorseAnd2DLJ/DERIVATION.md
  - Conjectures/MorseAnd2DLJ/README.md
  - Conjectures/MorseAnd2DLJ/certificates/manifest.json
  - Conjectures/MorseAnd2DLJ/certificates/master_lj2d_4_7_report.json
  - Conjectures/MorseAnd2DLJ/paper/main.tex
  - lake-manifest.json
  - lean-toolchain
audited_commit: d3ab711339b6e37f6b96b70b94b4a8cf55a583b0
scope: full_registered_decls
derived_status: current
supersedes: SA-Conjecture-2DLJ5to7-GlobalOptimality-v1
auditors:
  claude_opus_5_5: verified_with_caveats
  gpt_6_2_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 106
audited_declarations:
  - GeneralSoundnessKernel.edge_inner_eq_sqDist
  - GeneralSoundnessKernel.traceless_tensor_gram_sum_squares
  - GeneralSoundnessKernel.traceless_tensor_gram_psd
  - GeneralSoundnessKernel.traceless_tensor_gram_psd_dim2
  - GeneralSoundnessKernel.traceless_tensor_gram_psd_dim3
  - GeneralSoundnessKernel.lifted_tensor_entry_eq
  - GeneralSoundnessKernel.traceless_tensor_lifted_cut_nonneg
  - GeneralSoundnessKernel.centered_gram_psd
  - GeneralSoundnessKernel.centered_gram_sqDist
  - GeneralSoundnessKernel.centered_gram_eq_double_centered
  - GeneralSoundnessKernel.double_centered_distance_psd
  - GeneralSoundnessKernel.centered_gram_trace_sq_le
  - GeneralSoundnessKernel.sum_sqDist
  - GeneralSoundnessKernel.sum_sqDist_sq
  - GeneralSoundnessKernel.rank_d_distance_moment_ineq
  - GeneralSoundnessKernel.rank_d_distance_moment_ineq_dim2
  - GeneralSoundnessKernel.rank_d_distance_moment_ineq_dim3
  - GeneralSoundnessKernel.rank_d_centered_distance_moment_ineq
  - GeneralSoundnessKernel.rank_d_centered_distance_moment_ineq_dim2
  - GeneralSoundnessKernel.rank_d_centered_distance_moment_ineq_dim3
  - GeneralSoundnessKernel.shor_lift_psd
  - GeneralSoundnessKernel.lp_sdp_dual_certificate_sound
  - GeneralSoundnessKernel.farkas_infeasibility_sound
  - GeneralSoundnessKernel.lp_sdp_dual_certificate_sound_of_zero_residual
  - GeneralSoundnessKernel.farkas_infeasibility_sound_of_zero_residual
  - GeneralSoundnessKernel.unordered_pairs_card
  - GeneralSoundnessKernel.energy_ge_weak_edge_count
  - GeneralSoundnessKernel.weak_edge_count_le
  - GeneralSoundnessKernel.retained_pairs_card
  - GeneralSoundnessKernel.incident_pairs_card
  - GeneralSoundnessKernel.vertex_deletion_energy_lower_bound
  - GeneralRigidityUniqueness.projector_frobenius_contraction
  - GeneralRigidityUniqueness.gram_from_squared_distances
  - GeneralRigidityUniqueness.gram_frob_le_half_dist_sq
  - GeneralRigidityUniqueness.gram_diff_eq_sym_product
  - GeneralRigidityUniqueness.sym_product_frobenius_lower
  - GeneralRigidityUniqueness.procrustes_configuration_gram_lower
  - GeneralRigidityUniqueness.procrustes_cross_gram_square_lower
  - GeneralRigidityUniqueness.procrustes_cross_gram_lower
  - GeneralRigidityUniqueness.procrustes_midpoint_gram_lower
  - GeneralRigidityUniqueness.procrustes_displacement_bound
  - GeneralRigidityUniqueness.orthogonal_group_isCompact
  - GeneralRigidityUniqueness.exists_orthogonal_procrustes
  - GeneralRigidityUniqueness.procrustes_cross_posSemidef
  - GeneralRigidityUniqueness.procrustes_orthogonal_to_rigid_motions
  - GeneralRigidityUniqueness.procrustes_gram_bound
  - GeneralRigidityUniqueness.procrustes_displacement_le_gram_error
  - GeneralRigidityUniqueness.centered_center
  - GeneralRigidityUniqueness.gram_center
  - GeneralRigidityUniqueness.procrustes_glue_of_gram_bound
  - GeneralRigidityUniqueness.congruent_collisionFree
  - GeneralRigidityUniqueness.procrustes_glue_of_distance_bound
  - GeneralRigidityUniqueness.pairEnergy_symmetryInvariant
  - GeneralRigidityUniqueness.taylor_second_order_integral_remainder
  - GeneralRigidityUniqueness.taylor_second_order_integral_coercivity
  - GeneralRigidityUniqueness.gershgorin_lower_bound
  - GeneralRigidityUniqueness.gershgorin_posDef
  - GeneralRigidityUniqueness.sliced_hessian_integral_coercivity
  - GeneralRigidityUniqueness.sliced_hessian_strict_minimum
  - GeneralRigidityUniqueness.isOpen_collisionFree
  - GeneralRigidityUniqueness.congruent_globalMinimizer
  - GeneralRigidityUniqueness.global_minimizer_stationary
  - GeneralRigidityUniqueness.global_optimality_and_uniqueness_assembly
  - GeneralRigidityUniqueness.global_optimality_and_uniqueness_of_stationary_gluing
  - LJ2DSeparationAndWitness.ljPair_ge_neg_one
  - LJ2DSeparationAndWitness.ljPair_strictAntiOn
  - LJ2DSeparationAndWitness.ljPair_strictMonoOn
  - LJ2DSeparationAndWitness.ljPair_eq_neg_one_iff
  - LJ2DSeparationAndWitness.ljPair_ge_neg_tau_iff_branches
  - LJ2DSeparationAndWitness.ljPair_eliminates_short_weak
  - LJ2DSeparationAndWitness.lj2d_3_global_min_and_unique
  - LJ2DSeparationAndWitness.lj2d_3_equilateral_witness
  - LJ2DSeparationAndWitness.lj2d_4_witness_upper_bound
  - LJ2DSeparationAndWitness.lj2d_5_witness_upper_bound
  - LJ2DSeparationAndWitness.lj2d_6_witness_upper_bound
  - LJ2DSeparationAndWitness.lj2d_7_witness_upper_bound
  - LJ2DSeparationAndWitness.lj2d_8_witness_upper_bound
  - LJ2DSeparationAndWitness.lj2d_7_centered_hexagon_upper_bound
  - LJ2DSeparationAndWitness.lj2d_sublevel_star_budget_rmin
  - LJ2DSeparationAndWitness.ljEnergy_hasDerivAt_translateParticle_zero
  - LJ2DSeparationAndWitness.lj2d_stationary_axial_force_balance
  - LJ2DSeparationAndWitness.lj2d_stationary_virial_zero
  - LJ2DSeparationAndWitness.plane_four_points_max_sqDist_ge_two_rmin_sq
  - MorseSeparationAndTransition.morsePair_ge_neg_one
  - MorseSeparationAndTransition.morsePair_eq_neg_one_iff
  - MorseSeparationAndTransition.morsePair_strictAntiOn
  - MorseSeparationAndTransition.morsePair_strictMonoOn
  - MorseSeparationAndTransition.morseU_sq_hasDerivAt
  - MorseSeparationAndTransition.morseU_sq_second_deriv
  - MorseSeparationAndTransition.morseU_sq_second_deriv_pos
  - MorseSeparationAndTransition.morseU_sq_strictConvexOn
  - MorseSeparationAndTransition.exp_taylor_lower_bound
  - MorseSeparationAndTransition.exp_taylor_upper_bound
  - MorseSeparationAndTransition.morse4_global_min_and_unique
  - MorseSeparationAndTransition.morse4_tetrahedron_attains
  - MorseSeparationAndTransition.morse_sublevel_star_budget_rmin
  - MorseSeparationAndTransition.morse_stationary_virial_zero
  - MorseSeparationAndTransition.morse_stationary_axial_force_balance
  - MorseSeparationAndTransition.morse8_witnesses_collisionFree
  - MorseSeparationAndTransition.morse8_rho3_D2d_upper_bound
  - MorseSeparationAndTransition.morse8_rho6_Cs_upper_bound
  - MorseSeparationAndTransition.morse8_rho3_D2d_lt_Cs
  - MorseSeparationAndTransition.morse8_rho6_Cs_lt_D2d
  - MorseSeparationAndTransition.exists_morse8_energy_crossover
  - MorseSeparationAndTransition.morse8_D2d_not_equiv_Cs
  - MorseSeparationAndTransition.morse8_structural_phase_transition
```

- **`checks.symbol`**：四个模块中的全部 106 条已登记 FQN（`GeneralSoundnessKernel` 31、`GeneralRigidityUniqueness` 33、`LJ2DSeparationAndWitness` 19、`MorseSeparationAndTransition` 23，即 83 条平面 + 23 条 Morse）均唯一解析到公开定理，零 `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`。全部 5 个 Lean 文件、2 份证书元数据 JSON、本条目在 `formalization.yaml` 中的登记块、`lake-manifest.json` 与 `lean-toolchain` 在 `620b4b4b..d3ab7113` 间逐字节不变。
- **`checks.premises`**：与 `v1` 一致：`sliced_hessian_strict_minimum`（`GeneralRigidityUniqueness.lean:1074`）在抽象 `{E}`、`{Y}`、`SlicedHessianCertificate`、`Stationary` 与 `rigidSlice` 上陈述，不含 `CollisionFree` 前提；`GlobalMinimizer` 与两条全局唯一性拼装定理（`GeneralRigidityUniqueness.lean:1104, 1135, 1158`）在 `CollisionFree` 域上量化并要求排除/局域化前提；`lj2d_sublevel_star_budget_rmin`（`LJ2DSeparationAndWitness.lean:374`）同样不含 `CollisionFree`。
- **`checks.strength`**：`v1` 提出的全部手稿精确度与复现问题均已在 `d3ab7113`（PR #70 与 PR #72）修正并通过源码核验：（1）`paper/main.tex:78` 与结论段（`main.tex:653`）将 `LJ_5`/`LJ_6` 的 `C_s` 明确限定于参考几何，并说明 Layer B 仅对 `N = 7`（`C_6v`）执行了精确点群认证，与 `certificates/master_lj2d_4_7_report.json`（4–6 级 `point_group: null`、7 级 `"C6v"`）完全一致；（2）`paper/main.tex:605–607` 将 `CollisionFree` 准确收窄至构型级全局最小性、见证、唯一性拼装及碰撞敏感能量/分离定理，同时明示抽象刚性、切片 Hessian 强制性与 `lj2d_sublevel_star_budget_rmin` 不带该前提；（3）全部残留 `Lean 4.34.1` 已更新为 `v4.36.0`（全套件检索 0 命中）；（4）`paper/main.tex:613–646` 清晰区分仓内跟踪的两份元数据文件（`certificates/manifest.json`、`certificates/master_lj2d_4_7_report.json`）与尚待外部 Zenodo 寄存的 198 份证书本体（194 份压缩文件 + 4 份层级文件）及 `lj2d/verify_lj2d_4_7.py`，并给出精确的 Lake 目标与逐模块 `verify_axioms.sh` 参数。
- **`boundaries`**：已披露的范围边界沿用 `v1`：`N = 5, 6, 7` 的全局最优性（以及专属于 `N = 7` 的精确 `E_7^*` 与 `C_6v` 点群认证）由 Layer A 有条件 Lean 拼装定理与外部 198 证书无求解器 Python 回放共同构成（`master_lj2d_4_7_report.json` 记录作者侧 `total_failures: 0`，仅靠本仓检出无法运行完整 Layer B 回放）；论文所述“83 条公开定理”指三个平面模块（`31 + 33 + 19`），不含 23 条已登记 Morse 声明。
- **`evidence`**：一手文献：伴随论文 `Conjectures/MorseAnd2DLJ/paper/main.tex`（Zenodo DOI `10.5281/zenodo.25106421`；`DERIVATION.md`；`certificates/master_lj2d_4_7_report.json`）。`620b4b4b..d3ab7113` 套件差异仅涉及 `paper/main.tex`（0 处 `.lean`/`.json`/`formalization.yaml` 改动）。`standard_only` 公理档位由仓库 CI 在 `audited_commit`（`d3ab711339b6e37f6b96b70b94b4a8cf55a583b0`）上认证；两份 `v2` 盲审均为严格只读源码审查，未触发重构建。可复现公理复查命令：

```bash
scripts/verify_axioms.sh --profile standard_only Conjectures.MorseAnd2DLJ.GeneralSoundnessKernel \
  GeneralSoundnessKernel.edge_inner_eq_sqDist GeneralSoundnessKernel.traceless_tensor_gram_sum_squares GeneralSoundnessKernel.traceless_tensor_gram_psd \
  GeneralSoundnessKernel.traceless_tensor_gram_psd_dim2 GeneralSoundnessKernel.traceless_tensor_gram_psd_dim3 GeneralSoundnessKernel.lifted_tensor_entry_eq \
  GeneralSoundnessKernel.traceless_tensor_lifted_cut_nonneg GeneralSoundnessKernel.centered_gram_psd GeneralSoundnessKernel.centered_gram_sqDist \
  GeneralSoundnessKernel.centered_gram_eq_double_centered GeneralSoundnessKernel.double_centered_distance_psd GeneralSoundnessKernel.centered_gram_trace_sq_le \
  GeneralSoundnessKernel.sum_sqDist GeneralSoundnessKernel.sum_sqDist_sq GeneralSoundnessKernel.rank_d_distance_moment_ineq \
  GeneralSoundnessKernel.rank_d_distance_moment_ineq_dim2 GeneralSoundnessKernel.rank_d_distance_moment_ineq_dim3 GeneralSoundnessKernel.rank_d_centered_distance_moment_ineq \
  GeneralSoundnessKernel.rank_d_centered_distance_moment_ineq_dim2 GeneralSoundnessKernel.rank_d_centered_distance_moment_ineq_dim3 GeneralSoundnessKernel.shor_lift_psd \
  GeneralSoundnessKernel.lp_sdp_dual_certificate_sound GeneralSoundnessKernel.farkas_infeasibility_sound GeneralSoundnessKernel.lp_sdp_dual_certificate_sound_of_zero_residual \
  GeneralSoundnessKernel.farkas_infeasibility_sound_of_zero_residual GeneralSoundnessKernel.unordered_pairs_card GeneralSoundnessKernel.energy_ge_weak_edge_count \
  GeneralSoundnessKernel.weak_edge_count_le GeneralSoundnessKernel.retained_pairs_card GeneralSoundnessKernel.incident_pairs_card \
  GeneralSoundnessKernel.vertex_deletion_energy_lower_bound
scripts/verify_axioms.sh --profile standard_only Conjectures.MorseAnd2DLJ.GeneralRigidityUniqueness \
  GeneralRigidityUniqueness.projector_frobenius_contraction GeneralRigidityUniqueness.gram_from_squared_distances GeneralRigidityUniqueness.gram_frob_le_half_dist_sq \
  GeneralRigidityUniqueness.gram_diff_eq_sym_product GeneralRigidityUniqueness.sym_product_frobenius_lower GeneralRigidityUniqueness.procrustes_configuration_gram_lower \
  GeneralRigidityUniqueness.procrustes_cross_gram_square_lower GeneralRigidityUniqueness.procrustes_cross_gram_lower GeneralRigidityUniqueness.procrustes_midpoint_gram_lower \
  GeneralRigidityUniqueness.procrustes_displacement_bound GeneralRigidityUniqueness.orthogonal_group_isCompact GeneralRigidityUniqueness.exists_orthogonal_procrustes \
  GeneralRigidityUniqueness.procrustes_cross_posSemidef GeneralRigidityUniqueness.procrustes_orthogonal_to_rigid_motions GeneralRigidityUniqueness.procrustes_gram_bound \
  GeneralRigidityUniqueness.procrustes_displacement_le_gram_error GeneralRigidityUniqueness.centered_center GeneralRigidityUniqueness.gram_center \
  GeneralRigidityUniqueness.procrustes_glue_of_gram_bound GeneralRigidityUniqueness.congruent_collisionFree GeneralRigidityUniqueness.procrustes_glue_of_distance_bound \
  GeneralRigidityUniqueness.pairEnergy_symmetryInvariant GeneralRigidityUniqueness.taylor_second_order_integral_remainder GeneralRigidityUniqueness.taylor_second_order_integral_coercivity \
  GeneralRigidityUniqueness.gershgorin_lower_bound GeneralRigidityUniqueness.gershgorin_posDef GeneralRigidityUniqueness.sliced_hessian_integral_coercivity \
  GeneralRigidityUniqueness.sliced_hessian_strict_minimum GeneralRigidityUniqueness.isOpen_collisionFree GeneralRigidityUniqueness.congruent_globalMinimizer \
  GeneralRigidityUniqueness.global_minimizer_stationary GeneralRigidityUniqueness.global_optimality_and_uniqueness_assembly GeneralRigidityUniqueness.global_optimality_and_uniqueness_of_stationary_gluing
scripts/verify_axioms.sh --profile standard_only Conjectures.MorseAnd2DLJ.LJ2DSeparationAndWitness \
  LJ2DSeparationAndWitness.ljPair_ge_neg_one LJ2DSeparationAndWitness.ljPair_strictAntiOn LJ2DSeparationAndWitness.ljPair_strictMonoOn \
  LJ2DSeparationAndWitness.ljPair_eq_neg_one_iff LJ2DSeparationAndWitness.ljPair_ge_neg_tau_iff_branches LJ2DSeparationAndWitness.ljPair_eliminates_short_weak \
  LJ2DSeparationAndWitness.lj2d_3_global_min_and_unique LJ2DSeparationAndWitness.lj2d_3_equilateral_witness LJ2DSeparationAndWitness.lj2d_4_witness_upper_bound \
  LJ2DSeparationAndWitness.lj2d_5_witness_upper_bound LJ2DSeparationAndWitness.lj2d_6_witness_upper_bound LJ2DSeparationAndWitness.lj2d_7_witness_upper_bound \
  LJ2DSeparationAndWitness.lj2d_8_witness_upper_bound LJ2DSeparationAndWitness.lj2d_7_centered_hexagon_upper_bound LJ2DSeparationAndWitness.lj2d_sublevel_star_budget_rmin \
  LJ2DSeparationAndWitness.ljEnergy_hasDerivAt_translateParticle_zero LJ2DSeparationAndWitness.lj2d_stationary_axial_force_balance LJ2DSeparationAndWitness.lj2d_stationary_virial_zero \
  LJ2DSeparationAndWitness.plane_four_points_max_sqDist_ge_two_rmin_sq
scripts/verify_axioms.sh --profile standard_only Conjectures.MorseAnd2DLJ.MorseSeparationAndTransition \
  MorseSeparationAndTransition.morsePair_ge_neg_one MorseSeparationAndTransition.morsePair_eq_neg_one_iff MorseSeparationAndTransition.morsePair_strictAntiOn \
  MorseSeparationAndTransition.morsePair_strictMonoOn MorseSeparationAndTransition.morseU_sq_hasDerivAt MorseSeparationAndTransition.morseU_sq_second_deriv \
  MorseSeparationAndTransition.morseU_sq_second_deriv_pos MorseSeparationAndTransition.morseU_sq_strictConvexOn MorseSeparationAndTransition.exp_taylor_lower_bound \
  MorseSeparationAndTransition.exp_taylor_upper_bound MorseSeparationAndTransition.morse4_global_min_and_unique MorseSeparationAndTransition.morse4_tetrahedron_attains \
  MorseSeparationAndTransition.morse_sublevel_star_budget_rmin MorseSeparationAndTransition.morse_stationary_virial_zero MorseSeparationAndTransition.morse_stationary_axial_force_balance \
  MorseSeparationAndTransition.morse8_witnesses_collisionFree MorseSeparationAndTransition.morse8_rho3_D2d_upper_bound MorseSeparationAndTransition.morse8_rho6_Cs_upper_bound \
  MorseSeparationAndTransition.morse8_rho3_D2d_lt_Cs MorseSeparationAndTransition.morse8_rho6_Cs_lt_D2d MorseSeparationAndTransition.exists_morse8_energy_crossover \
  MorseSeparationAndTransition.morse8_D2d_not_equiv_Cs MorseSeparationAndTransition.morse8_structural_phase_transition
```

### SA-Conjecture-CatalysisHopf-ERK-v2

```yaml
record_id: SA-Conjecture-CatalysisHopf-ERK-v2
audit_kind: catalog_entry
entry_id: Conjecture-CatalysisHopf-ERK
module: Conjectures/CatalysisHopfERK
watched_files:
  - Conjectures/CatalysisHopfERK/ERK/CurveDifferentiation.lean
  - Conjectures/CatalysisHopfERK/ERK/Defs.lean
  - Conjectures/CatalysisHopfERK/ERK/Degree.lean
  - Conjectures/CatalysisHopfERK/ERK/Elimination.lean
  - Conjectures/CatalysisHopfERK/ERK/Frames.lean
  - Conjectures/CatalysisHopfERK/ERK/FullPolynomialMatrix.lean
  - Conjectures/CatalysisHopfERK/ERK/FullStability.lean
  - Conjectures/CatalysisHopfERK/ERK/Gershgorin.lean
  - Conjectures/CatalysisHopfERK/ERK/IntervalMatrix.lean
  - Conjectures/CatalysisHopfERK/ERK/Jacobian.lean
  - Conjectures/CatalysisHopfERK/ERK/JacobianEntries.lean
  - Conjectures/CatalysisHopfERK/ERK/KineticMinor.lean
  - Conjectures/CatalysisHopfERK/ERK/KonZeroPolynomialMatrix.lean
  - Conjectures/CatalysisHopfERK/ERK/KonZeroStability.lean
  - Conjectures/CatalysisHopfERK/ERK/NegativeBranch.lean
  - Conjectures/CatalysisHopfERK/ERK/Nonphysical.lean
  - Conjectures/CatalysisHopfERK/ERK/ODE.lean
  - Conjectures/CatalysisHopfERK/ERK/PhysicalBranch.lean
  - Conjectures/CatalysisHopfERK/ERK/Quadratic.lean
  - Conjectures/CatalysisHopfERK/ERK/Reduction.lean
  - Conjectures/CatalysisHopfERK/ERK/RootIntervals.lean
  - Conjectures/CatalysisHopfERK/ERK/Sharpness.lean
  - Conjectures/CatalysisHopfERK/ERK/Slope.lean
  - Conjectures/CatalysisHopfERK/ERK/StabilitySign.lean
  - Conjectures/CatalysisHopfERK/ERK/StableCount.lean
  - Conjectures/CatalysisHopfERK/ERK/StableWitnesses.lean
  - Conjectures/CatalysisHopfERK/ERK/Statement.lean
  - Conjectures/CatalysisHopfERK/ERK/Stoichiometry.lean
  - Conjectures/CatalysisHopfERK/ERK/Tangents.lean
  - Conjectures/CatalysisHopfERK/ERK/UpperBound.lean
  - Conjectures/CatalysisHopfERK/ERK/WitnessFull.lean
  - Conjectures/CatalysisHopfERK/ERK/WitnessKonZero.lean
  - Conjectures/CatalysisHopfERK/FeliuKaihnsa/Certificates.lean
  - Conjectures/CatalysisHopfERK/FeliuKaihnsa/Counterexamples.lean
  - Conjectures/CatalysisHopfERK/FeliuKaihnsa/Crossing.lean
  - Conjectures/CatalysisHopfERK/FeliuKaihnsa/Defs.lean
  - Conjectures/CatalysisHopfERK/FeliuKaihnsa/Exclusions.lean
  - Conjectures/CatalysisHopfERK/FeliuKaihnsa/Hurwitz.lean
  - Conjectures/CatalysisHopfERK/FeliuKaihnsa/Lyapunov.lean
  - Conjectures/CatalysisHopfERK/FeliuKaihnsa/Minimality.lean
  - Conjectures/CatalysisHopfERK/FeliuKaihnsa/Net4Hopf.lean
  - Conjectures/CatalysisHopfERK/FeliuKaihnsa/Net4Lyapunov.lean
  - Conjectures/CatalysisHopfERK/FeliuKaihnsa/Net4MinimalRank2.lean
  - Conjectures/CatalysisHopfERK/FeliuKaihnsa/Net5Hopf.lean
  - Conjectures/CatalysisHopfERK/FeliuKaihnsa/Net5Lyapunov.lean
  - Conjectures/CatalysisHopfERK/FeliuKaihnsa/Net5Simultaneous.lean
  - Conjectures/CatalysisHopfERK/FeliuKaihnsa/NetLVReverseBimolecular.lean
  - Conjectures/CatalysisHopfERK/FeliuKaihnsa/PlanarNetworks.lean
  - Conjectures/CatalysisHopfERK/FeliuKaihnsa/Spectral.lean
  - Conjectures/CatalysisHopfERK/FeliuKaihnsa/Statement.lean
  - Conjectures/CatalysisHopfERK/FeliuKaihnsa/TwoSpeciesBoundary.lean
  - Conjectures/CatalysisHopfERK/Main.lean
  - Conjectures/CatalysisHopfERK/scripts/feliu_kaihnsa/Exclusions.lean
  - ChemPaperLib/Kinetics/MassAction.lean
  - ChemPaperLib/Kinetics/Network.lean
  - Conjectures/CatalysisHopfERK/DERIVATION.md
  - Conjectures/CatalysisHopfERK/README.md
  - Conjectures/CatalysisHopfERK/paper/fig_kinase_curve.tex
  - Conjectures/CatalysisHopfERK/paper/fig_network.tex
  - Conjectures/CatalysisHopfERK/paper/main.tex
  - Conjectures/CatalysisHopfERK/paper/tab_eigen_left.tex
  - Conjectures/CatalysisHopfERK/paper/tab_eigen_right.tex
  - Conjectures/CatalysisHopfERK/paper/tab_konzero.tex
  - Conjectures/CatalysisHopfERK/paper/tab_konzero_eigen.tex
  - Conjectures/CatalysisHopfERK/paper/tab_steady.tex
  - Conjectures/CatalysisHopfERK/paper/tab_summary.tex
  - lake-manifest.json
  - lean-toolchain
audited_commit: d3ab711339b6e37f6b96b70b94b4a8cf55a583b0
scope: full_registered_decls
derived_status: current
supersedes: SA-Conjecture-CatalysisHopf-ERK-v1
auditors:
  claude_opus_5_5: verified_with_caveats
  gpt_6_2_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 102
audited_declarations:
  - CatalysisHopfERK.ERK.erkFull_five_posEquilibria
  - CatalysisHopfERK.ERK.erkKonZero_three_posEquilibria
  - CatalysisHopfERK.ERK.erkFull_atMost_five_posEquilibria
  - CatalysisHopfERK.ERK.erkKonZero_atMost_three_posEquilibria
  - CatalysisHopfERK.ERK.erkFull_atMost_three_stable_posEquilibria
  - CatalysisHopfERK.ERK.erkKonZero_atMost_two_stable_posEquilibria
  - CatalysisHopfERK.ERK.erkFull_disproves_conjecture_5_10
  - CatalysisHopfERK.ERK.erkKonZero_attains_three_posEquilibria_two_stable
  - CatalysisHopfERK.FeliuKaihnsa.Statement.massActionJac_apply
  - CatalysisHopfERK.FeliuKaihnsa.Statement.jac_flux
  - CatalysisHopfERK.FeliuKaihnsa.Statement.root_isStoich
  - CatalysisHopfERK.FeliuKaihnsa.Statement.eigen_charpoly
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net5_motif
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net5_channels
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net5_molecularity
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net5_stoich
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net5_positive
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net5_equilibrium
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net5_jacobian
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net5_witness_on_branch
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net5_charpoly
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net5_pair
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net5_third_eigenvalue
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net5_branch_eq
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net5_branch_charpoly
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net5_eigenvalue_data
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net5_crossing
  - CatalysisHopfERK.FeliuKaihnsa.Statement.translated5_real
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net5Deleted_flux
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net5Deleted_charpoly
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net5Deleted_jac
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net5Deleted_no_crossing
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net5Deleted_no_pair
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net5Deleted_distinct
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net4_motif
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net4_channels
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net4_conservation
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net4_positive
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net4_equilibrium
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net4_reduced_jacobian
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net4_witness_rate
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net4_jacobian
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net4_charpoly
  - CatalysisHopfERK.FeliuKaihnsa.Statement.onLeaf_apply
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net4_pair
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net4_zero_not_stoich
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net4_branch
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net4_eigenvalue_data
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net4_crossing
  - CatalysisHopfERK.FeliuKaihnsa.Statement.translated4_real
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net4Deleted_flux
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net4Deleted_jac
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net4Deleted_charpoly
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net4Deleted_distinct
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net4Deleted_no_crossing
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net4Deleted_reduced
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net4Deleted_no_pair
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net4Deleted_reduced_distinct
  - CatalysisHopfERK.FeliuKaihnsa.Statement.netLV_motif
  - CatalysisHopfERK.FeliuKaihnsa.Statement.netLV_channels
  - CatalysisHopfERK.FeliuKaihnsa.Statement.netLV_stoich
  - CatalysisHopfERK.FeliuKaihnsa.Statement.lvUnit_positive
  - CatalysisHopfERK.FeliuKaihnsa.Statement.lvUnit_equilibrium
  - CatalysisHopfERK.FeliuKaihnsa.Statement.lvUnit_pair
  - CatalysisHopfERK.FeliuKaihnsa.Statement.netLV_positive
  - CatalysisHopfERK.FeliuKaihnsa.Statement.netLV_equilibrium
  - CatalysisHopfERK.FeliuKaihnsa.Statement.netLV_charpoly
  - CatalysisHopfERK.FeliuKaihnsa.Statement.netLV_jacobian
  - CatalysisHopfERK.FeliuKaihnsa.Statement.netLVFull_flux
  - CatalysisHopfERK.FeliuKaihnsa.Statement.netLVFull_jac
  - CatalysisHopfERK.FeliuKaihnsa.Statement.netLVFull_no_crossing
  - CatalysisHopfERK.FeliuKaihnsa.Statement.netLVFull_charpoly
  - CatalysisHopfERK.FeliuKaihnsa.Statement.netLVFull_no_pair
  - CatalysisHopfERK.FeliuKaihnsa.Statement.netLVDeleted_flux
  - CatalysisHopfERK.FeliuKaihnsa.Statement.netLVDeleted_jac
  - CatalysisHopfERK.FeliuKaihnsa.Statement.netLVDeleted_charpoly
  - CatalysisHopfERK.FeliuKaihnsa.Statement.netLVDeleted_distinct
  - CatalysisHopfERK.FeliuKaihnsa.Statement.planar_discriminants
  - CatalysisHopfERK.FeliuKaihnsa.Statement.hasFDerivAt_massActionVF
  - CatalysisHopfERK.FeliuKaihnsa.Statement.four_channels_needed
  - CatalysisHopfERK.FeliuKaihnsa.Statement.removal_preserves_stoich
  - CatalysisHopfERK.FeliuKaihnsa.Statement.five_reaction_counterexamples
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net5_crossing_family
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net5_lyapunov
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net5Deleted_hurwitz
  - CatalysisHopfERK.FeliuKaihnsa.Statement.four_reaction_counterexamples
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net4_stoich
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net4_rank
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net4_reduced_charpoly
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net4_crossing_family
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net4_lyapunov
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net4Deleted_trace_zero
  - CatalysisHopfERK.FeliuKaihnsa.Statement.bimolecular_counterexamples
  - CatalysisHopfERK.FeliuKaihnsa.Statement.netLV_bimolecular
  - CatalysisHopfERK.FeliuKaihnsa.Statement.lvUnit_charpoly
  - CatalysisHopfERK.FeliuKaihnsa.Statement.netLVFull_hurwitz
  - CatalysisHopfERK.FeliuKaihnsa.Statement.netLVDeleted_hurwitz
  - CatalysisHopfERK.FeliuKaihnsa.Statement.two_species_full
  - CatalysisHopfERK.FeliuKaihnsa.Statement.two_species_deleted
  - CatalysisHopfERK.FeliuKaihnsa.Statement.planar_charpoly_containment
  - CatalysisHopfERK.FeliuKaihnsa.Statement.two_species_containment
  - CatalysisHopfERK.FeliuKaihnsa.Statement.planar_reduced_containment
```

- **`checks.symbol`**：全部 102 条已登记 FQN（`ERK/Statement.lean` 中 8 条 ERK 定理 + `FeliuKaihnsa/Certificates.lean` 与 `FeliuKaihnsa/Statement.lean` 中 94 条沿本地导入图解析至公开定义的 Feliu–Kaihnsa 定理别名）均唯一解析，零 `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`。全部 55 个监听 Lean 文件（含 `ChemPaperLib/Kinetics/{MassAction,Network}.lean`）、本条目在 `formalization.yaml` 中的登记块、`lake-manifest.json` 与 `lean-toolchain` 在 `620b4b4b..d3ab7113` 间逐字节不变。
- **`checks.premises`**：与 `v1` 一致：`ERK/Statement.lean:11–86` 固定 18 反应全 ERK 网络与 17 反应 `k_on = 0` 子网络，在正速率与正化学计量相容类上量化上界，并通过内核求值有理区间矩阵（`decide`，非 `native_decide`）认证指定平衡态的 Hurwitz 稳定性；Feliu–Kaihnsa 分支独立证明谱穿越与逆步删除反例。
- **`checks.strength`**：`v1` 提出的全部文档、复现命令与内核归属问题均已在 `d3ab7113`（PR #70 与 PR #72）修正并独立核验：（1）`DERIVATION.md:252` 明确区分 `P_7` 的 6 个正根（5 个对应正平衡态的物理正根 + `(3.69, 3.70)` 内 1 个非物理正根，另加 1 个负根；已对 `ERK/WitnessFull.lean:10–11` 经精确有理代入验证），并将旧符号 `WitnessFull.roots` 更正为 `FullWitness.roots`（匹配 `ERK/WitnessFull.lean:5` 的 `CatalysisHopfERK.ERK.FullWitness`）；（2）`paper/main.tex:1117–1146` 将构建目标修正为 `lake build Conjectures.CatalysisHopfERK.Main`（已核实存在），修正 `bash scripts/verify_axioms.sh --profile standard_only Conjectures.CatalysisHopfERK.ERK.Statement ...`，全部 `Lean 4.34.1` 更新为 `v4.36.0`（0 命中残留），并在 `PAPERS.md:46`、`README.md` 与 `DERIVATION.md` 协调 8 条 ERK 与 94 条 Feliu–Kaihnsa（`70 + 24` 别名）合计 102 条的对应口径；（3）`paper/main.tex` 将 Lean 内核验证归属准确收窄至所证个数上界及指定 Hurwitz 稳定平衡态（全网络 3 个、`k_on = 0` 2 个），明确将两鞍点各具 1 个右半平面特征值的计数归于外部外向舍入区间 Routh 计算，并如实披露 `scripts/erk_steady_states` 外部数值脚本未随本仓打包分发。
- **`boundaries`**：已披露的范围边界沿用 `v1`：`HasSimpleHopfCrossing` 仅认证局部谱横截性（极限环存在性需援引经典 Hopf 分岔定理）；`netLV` 仅认证纯虚特征值对；两 ERK 鞍点的不稳定特征值个数与数值搜索流程不在 8 条已登记 ERK Lean 定理范围内。
- **`evidence`**：一手文献：伴随论文 `Conjectures/CatalysisHopfERK/paper/main.tex`（Zenodo DOI `10.5281/zenodo.25106429`；`DERIVATION.md`；`README.md`）。`620b4b4b..d3ab7113` 套件差异仅涉及 `DERIVATION.md` 与 `paper/main.tex`（0 处 `.lean`/`formalization.yaml` 改动）。`standard_only` 公理档位由仓库 CI 在 `audited_commit`（`d3ab711339b6e37f6b96b70b94b4a8cf55a583b0`）上认证；两份 `v2` 盲审均为严格只读源码审查，未触发重构建。可复现公理复查命令：

```bash
scripts/verify_axioms.sh --profile standard_only Conjectures.CatalysisHopfERK.ERK.Statement \
  CatalysisHopfERK.ERK.erkFull_five_posEquilibria CatalysisHopfERK.ERK.erkKonZero_three_posEquilibria CatalysisHopfERK.ERK.erkFull_atMost_five_posEquilibria \
  CatalysisHopfERK.ERK.erkKonZero_atMost_three_posEquilibria CatalysisHopfERK.ERK.erkFull_atMost_three_stable_posEquilibria CatalysisHopfERK.ERK.erkKonZero_atMost_two_stable_posEquilibria \
  CatalysisHopfERK.ERK.erkFull_disproves_conjecture_5_10 CatalysisHopfERK.ERK.erkKonZero_attains_three_posEquilibria_two_stable
scripts/verify_axioms.sh --profile standard_only Conjectures.CatalysisHopfERK.FeliuKaihnsa.Certificates \
  CatalysisHopfERK.FeliuKaihnsa.Statement.massActionJac_apply CatalysisHopfERK.FeliuKaihnsa.Statement.jac_flux CatalysisHopfERK.FeliuKaihnsa.Statement.root_isStoich \
  CatalysisHopfERK.FeliuKaihnsa.Statement.eigen_charpoly CatalysisHopfERK.FeliuKaihnsa.Statement.net5_motif CatalysisHopfERK.FeliuKaihnsa.Statement.net5_channels \
  CatalysisHopfERK.FeliuKaihnsa.Statement.net5_molecularity CatalysisHopfERK.FeliuKaihnsa.Statement.net5_stoich CatalysisHopfERK.FeliuKaihnsa.Statement.net5_positive \
  CatalysisHopfERK.FeliuKaihnsa.Statement.net5_equilibrium CatalysisHopfERK.FeliuKaihnsa.Statement.net5_jacobian CatalysisHopfERK.FeliuKaihnsa.Statement.net5_witness_on_branch \
  CatalysisHopfERK.FeliuKaihnsa.Statement.net5_charpoly CatalysisHopfERK.FeliuKaihnsa.Statement.net5_pair CatalysisHopfERK.FeliuKaihnsa.Statement.net5_third_eigenvalue \
  CatalysisHopfERK.FeliuKaihnsa.Statement.net5_branch_eq CatalysisHopfERK.FeliuKaihnsa.Statement.net5_branch_charpoly CatalysisHopfERK.FeliuKaihnsa.Statement.net5_eigenvalue_data \
  CatalysisHopfERK.FeliuKaihnsa.Statement.net5_crossing CatalysisHopfERK.FeliuKaihnsa.Statement.translated5_real CatalysisHopfERK.FeliuKaihnsa.Statement.net5Deleted_flux \
  CatalysisHopfERK.FeliuKaihnsa.Statement.net5Deleted_charpoly CatalysisHopfERK.FeliuKaihnsa.Statement.net5Deleted_jac CatalysisHopfERK.FeliuKaihnsa.Statement.net5Deleted_no_crossing \
  CatalysisHopfERK.FeliuKaihnsa.Statement.net5Deleted_no_pair CatalysisHopfERK.FeliuKaihnsa.Statement.net5Deleted_distinct CatalysisHopfERK.FeliuKaihnsa.Statement.net4_motif \
  CatalysisHopfERK.FeliuKaihnsa.Statement.net4_channels CatalysisHopfERK.FeliuKaihnsa.Statement.net4_conservation CatalysisHopfERK.FeliuKaihnsa.Statement.net4_positive \
  CatalysisHopfERK.FeliuKaihnsa.Statement.net4_equilibrium CatalysisHopfERK.FeliuKaihnsa.Statement.net4_reduced_jacobian CatalysisHopfERK.FeliuKaihnsa.Statement.net4_witness_rate \
  CatalysisHopfERK.FeliuKaihnsa.Statement.net4_jacobian CatalysisHopfERK.FeliuKaihnsa.Statement.net4_charpoly CatalysisHopfERK.FeliuKaihnsa.Statement.onLeaf_apply \
  CatalysisHopfERK.FeliuKaihnsa.Statement.net4_pair CatalysisHopfERK.FeliuKaihnsa.Statement.net4_zero_not_stoich CatalysisHopfERK.FeliuKaihnsa.Statement.net4_branch \
  CatalysisHopfERK.FeliuKaihnsa.Statement.net4_eigenvalue_data CatalysisHopfERK.FeliuKaihnsa.Statement.net4_crossing CatalysisHopfERK.FeliuKaihnsa.Statement.translated4_real \
  CatalysisHopfERK.FeliuKaihnsa.Statement.net4Deleted_flux CatalysisHopfERK.FeliuKaihnsa.Statement.net4Deleted_jac CatalysisHopfERK.FeliuKaihnsa.Statement.net4Deleted_charpoly \
  CatalysisHopfERK.FeliuKaihnsa.Statement.net4Deleted_distinct CatalysisHopfERK.FeliuKaihnsa.Statement.net4Deleted_no_crossing CatalysisHopfERK.FeliuKaihnsa.Statement.net4Deleted_reduced \
  CatalysisHopfERK.FeliuKaihnsa.Statement.net4Deleted_no_pair CatalysisHopfERK.FeliuKaihnsa.Statement.net4Deleted_reduced_distinct CatalysisHopfERK.FeliuKaihnsa.Statement.netLV_motif \
  CatalysisHopfERK.FeliuKaihnsa.Statement.netLV_channels CatalysisHopfERK.FeliuKaihnsa.Statement.netLV_stoich CatalysisHopfERK.FeliuKaihnsa.Statement.lvUnit_positive \
  CatalysisHopfERK.FeliuKaihnsa.Statement.lvUnit_equilibrium CatalysisHopfERK.FeliuKaihnsa.Statement.lvUnit_pair CatalysisHopfERK.FeliuKaihnsa.Statement.netLV_positive \
  CatalysisHopfERK.FeliuKaihnsa.Statement.netLV_equilibrium CatalysisHopfERK.FeliuKaihnsa.Statement.netLV_charpoly CatalysisHopfERK.FeliuKaihnsa.Statement.netLV_jacobian \
  CatalysisHopfERK.FeliuKaihnsa.Statement.netLVFull_flux CatalysisHopfERK.FeliuKaihnsa.Statement.netLVFull_jac CatalysisHopfERK.FeliuKaihnsa.Statement.netLVFull_no_crossing \
  CatalysisHopfERK.FeliuKaihnsa.Statement.netLVFull_charpoly CatalysisHopfERK.FeliuKaihnsa.Statement.netLVFull_no_pair CatalysisHopfERK.FeliuKaihnsa.Statement.netLVDeleted_flux \
  CatalysisHopfERK.FeliuKaihnsa.Statement.netLVDeleted_jac CatalysisHopfERK.FeliuKaihnsa.Statement.netLVDeleted_charpoly CatalysisHopfERK.FeliuKaihnsa.Statement.netLVDeleted_distinct \
  CatalysisHopfERK.FeliuKaihnsa.Statement.planar_discriminants
scripts/verify_axioms.sh --profile standard_only Conjectures.CatalysisHopfERK.FeliuKaihnsa.Statement \
  CatalysisHopfERK.FeliuKaihnsa.Statement.hasFDerivAt_massActionVF CatalysisHopfERK.FeliuKaihnsa.Statement.four_channels_needed CatalysisHopfERK.FeliuKaihnsa.Statement.removal_preserves_stoich \
  CatalysisHopfERK.FeliuKaihnsa.Statement.five_reaction_counterexamples CatalysisHopfERK.FeliuKaihnsa.Statement.net5_crossing_family CatalysisHopfERK.FeliuKaihnsa.Statement.net5_lyapunov \
  CatalysisHopfERK.FeliuKaihnsa.Statement.net5Deleted_hurwitz CatalysisHopfERK.FeliuKaihnsa.Statement.four_reaction_counterexamples CatalysisHopfERK.FeliuKaihnsa.Statement.net4_stoich \
  CatalysisHopfERK.FeliuKaihnsa.Statement.net4_rank CatalysisHopfERK.FeliuKaihnsa.Statement.net4_reduced_charpoly CatalysisHopfERK.FeliuKaihnsa.Statement.net4_crossing_family \
  CatalysisHopfERK.FeliuKaihnsa.Statement.net4_lyapunov CatalysisHopfERK.FeliuKaihnsa.Statement.net4Deleted_trace_zero CatalysisHopfERK.FeliuKaihnsa.Statement.bimolecular_counterexamples \
  CatalysisHopfERK.FeliuKaihnsa.Statement.netLV_bimolecular CatalysisHopfERK.FeliuKaihnsa.Statement.lvUnit_charpoly CatalysisHopfERK.FeliuKaihnsa.Statement.netLVFull_hurwitz \
  CatalysisHopfERK.FeliuKaihnsa.Statement.netLVDeleted_hurwitz CatalysisHopfERK.FeliuKaihnsa.Statement.two_species_full CatalysisHopfERK.FeliuKaihnsa.Statement.two_species_deleted \
  CatalysisHopfERK.FeliuKaihnsa.Statement.planar_charpoly_containment CatalysisHopfERK.FeliuKaihnsa.Statement.two_species_containment CatalysisHopfERK.FeliuKaihnsa.Statement.planar_reduced_containment
```

### SA-Conjecture-FancherHorowitz-TUR-v2

```yaml
record_id: SA-Conjecture-FancherHorowitz-TUR-v2
audit_kind: catalog_entry
entry_id: Conjecture-FancherHorowitz-TUR
module: Conjectures/FancherHorowitz
watched_files:
  - Conjectures/FancherHorowitz/AdjointDualityC.lean
  - Conjectures/FancherHorowitz/BidirectedCycles.lean
  - Conjectures/FancherHorowitz/BinaryCutConjectureC.lean
  - Conjectures/FancherHorowitz/BipartiteCutC.lean
  - Conjectures/FancherHorowitz/CactusClosure.lean
  - Conjectures/FancherHorowitz/Defs.lean
  - Conjectures/FancherHorowitz/DetailedBalance.lean
  - Conjectures/FancherHorowitz/GeneralTheorems.lean
  - Conjectures/FancherHorowitz/GeneralizedTheta.lean
  - Conjectures/FancherHorowitz/Main.lean
  - Conjectures/FancherHorowitz/MultigraphLifting.lean
  - Conjectures/FancherHorowitz/N3Complete.lean
  - Conjectures/FancherHorowitz/N4Complete.lean
  - Conjectures/FancherHorowitz/OneSidedBinaryCutC.lean
  - Conjectures/FancherHorowitz/Q3Erratum.lean
  - Conjectures/FancherHorowitz/Q3ErratumLimit.lean
  - Conjectures/FancherHorowitz/RefutationAB.lean
  - Conjectures/FancherHorowitz/RefutationAB_N5.lean
  - Conjectures/FancherHorowitz/RefutationCompleteGraphs.lean
  - Conjectures/FancherHorowitz/SingleBranching.lean
  - Conjectures/FancherHorowitz/StrictSeparationN5.lean
  - Conjectures/FancherHorowitz/SubgraphClosure.lean
  - Conjectures/FancherHorowitz/ThetaK23Complete.lean
  - Conjectures/FancherHorowitz/TreewidthTwoComplete.lean
  - Conjectures/FancherHorowitz/DERIVATION.md
  - Conjectures/FancherHorowitz/README.md
  - Conjectures/FancherHorowitz/paper/figures/fig_binary_cut_k22.tex
  - Conjectures/FancherHorowitz/paper/figures/fig_gn5_counterexample.tex
  - Conjectures/FancherHorowitz/paper/figures/fig_hierarchy.tex
  - Conjectures/FancherHorowitz/paper/figures/fig_q3_erratum.tex
  - Conjectures/FancherHorowitz/paper/figures/fig_tw2_induction.tex
  - Conjectures/FancherHorowitz/paper/main.tex
  - lake-manifest.json
  - lean-toolchain
audited_commit: d3ab711339b6e37f6b96b70b94b4a8cf55a583b0
scope: full_registered_decls
derived_status: current
supersedes: SA-Conjecture-FancherHorowitz-TUR-v1
auditors:
  claude_opus_5_5: verified_with_caveats
  gpt_6_2_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 63
audited_declarations:
  - FancherHorowitz.adjObs_surjective_zeroSum
  - FancherHorowitz.balLaplacian_strictly_accretive
  - FancherHorowitz.conjectureC_iff_forall_adjObs_bound
  - FancherHorowitz.conjectureC_iff_forall_eq8
  - FancherHorowitz.globalW_potential_implies_adjObs_bound
  - FancherHorowitz.oneSidedBinaryCut_eq8_all_N
  - FancherHorowitz.conjectureA_bidirCycle
  - FancherHorowitz.isUniquelyConstructable_bidirCycle_iff
  - FancherHorowitz.adjoint_edge_identity_all_N
  - FancherHorowitz.adjoint_trilinear_identity_all_N
  - FancherHorowitz.binaryCut_conjectureC_all_N
  - FancherHorowitz.kirchhoff_stationary_all_N
  - FancherHorowitz.bidirected_allCuts_N_le_five
  - FancherHorowitz.bidirected_twoComponent_binaryCut_all_N
  - FancherHorowitz.bipartite_minSideTwo_conjectureC_all_N
  - FancherHorowitz.bipartite_minSideTwo_eq8_all_N
  - FancherHorowitz.bipartite_voronoiSC_conjectureC_all_N
  - FancherHorowitz.multi_bipartite_minSideTwo_conjectureC_all_N
  - FancherHorowitz.conjectureADom_bidirCycle
  - FancherHorowitz.conjectureADom_wedge
  - FancherHorowitz.conjectures_cactus_spanning_subgraph
  - FancherHorowitz.conjectureADom_detailedBalance
  - FancherHorowitz.conjectureA_iff_conjectureB
  - FancherHorowitz.conjectureADom_generalizedTheta
  - FancherHorowitz.conjectures_K2k
  - FancherHorowitz.multiConjectures_K2k_all_multigraphs
  - FancherHorowitz.multiConjectureA_iff_multiConjectureB
  - FancherHorowitz.multiConjectures_at_most_four_states
  - FancherHorowitz.multiConjectures_bidirCycle_all_multigraphs
  - FancherHorowitz.conjectureADom_K4
  - FancherHorowitz.conjectures_four_state_of_strongly_connected
  - FancherHorowitz.sharp_dimension_threshold_AB
  - FancherHorowitz.multi_adjoint_trilinear_gap_all_N
  - FancherHorowitz.multi_oneSidedBinaryCut_conjectureC_all_N
  - FancherHorowitz.not_gcs_K22_all_families
  - FancherHorowitz.oneSidedBinaryCut_conjectureC_all_N
  - FancherHorowitz.singletonCut_conjectureC_all_N
  - FancherHorowitz.q3_erratum_refutation
  - FancherHorowitz.q3_finite_rate_refutes_three_quarters
  - FancherHorowitz.q3_finite_rate_sensitivity_approx_quarter
  - FancherHorowitz.L_n5_separation_gap
  - FancherHorowitz.not_conjectureA_G_n5
  - FancherHorowitz.not_conjectureB_G_n5
  - FancherHorowitz.not_conjectureB_completeGraph_all_ge_five
  - FancherHorowitz.conjectureADom_singleBranching
  - FancherHorowitz.multiConjectures_bicyclic
  - FancherHorowitz.multiConjectures_singleBranching_all_multigraphs
  - FancherHorowitz.pl_first_hit_prob
  - FancherHorowitz.conjectureC_G_n5
  - FancherHorowitz.conjectureC_prime_G_n5
  - FancherHorowitz.strict_separation_AB_vs_C
  - FancherHorowitz.conjectureA_of_spanning_supergraph
  - FancherHorowitz.conjectureADom_K23
  - FancherHorowitz.conjectureADom_Theta123
  - FancherHorowitz.G_n5_hasK4Minor
  - FancherHorowitz.P_mat_balFlux
  - FancherHorowitz.balancedFlux_conjectureADom_noK4Minor
  - FancherHorowitz.conjectureADom_noK4Minor
  - FancherHorowitz.multiConjectures_noK4Minor
  - FancherHorowitz.noK4Minor_exists_deg_le_two
  - FancherHorowitz.noK4Minor_of_contract
  - FancherHorowitz.noK4Minor_of_subgraph
  - FancherHorowitz.sharp_minor_threshold_AB
```

- **`checks.symbol`**：全部 24 个 `Conjectures/FancherHorowitz/*.lean` 模块（共 20,052 行、224 条公开定理与 775 条私有定理，其中 63 条核心主定理入库登记）中的 63 条已登记 FQN 均唯一解析，零 `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`。全部 24 个 Lean 文件、本条目在 `formalization.yaml` 中的登记块、`lake-manifest.json` 与 `lean-toolchain` 在 `620b4b4b..d3ab7113` 间逐字节不变。
- **`checks.premises`**：与 `v1` 一致：在无自环有向（多重）图的有限生成树和上陈述；`q3_finite_rate_sensitivity_approx_quarter`（`Q3ErratumLimit.lean:309–313`）对任意正容差 `δ, ε₀` 构造 `Q_3` 上的严格正有限速率使响应落入 `1/4` 的 `δ`-邻域（并配合第 345 行 `q3_finite_rate_refutes_three_quarters` 在正有限速率下严格反驳 `3/4` 下界）。
- **`checks.strength`**：`v1` 提出的全部文档、外部计算分层与清单统计问题均已在 `d3ab7113`（PR #70 与 PR #72）修正并独立核验：（1）`DERIVATION.md:17, 282`、`README.md:55–56` 与 `paper/main.tex:143, 666` 统一区分精确极限协方差与正有限速率下的任意逼近（`|obsResponse - 1/4| < δ`），同时引用 `q3_finite_rate_sensitivity_approx_quarter` 与 `q3_finite_rate_refutes_three_quarters`；（2）`paper/main.tex` 摘要与正文将 `N ≤ 5` SI 定理 1 普查与 `384²` 端点枚举明确标为外部精确算术计算（非 Lean 4 内核核验），与 Lean 证明的 `3/4` 反驳清晰分层；（3）`paper/main.tex:728, 737` 协调 24 文件共 `224` 条公开 Lean 定理与 `formalization.yaml` 登记 `63` 条的口径，将旧文件名 `FancherHorowitz.lean` 更正为 `Main.lean`（已核实存在），并将 `Lean v4.34.1`/`Mathlib v4.34.1` 更新为 `v4.36.0`；（4）`paper/main.tex` 将全套件行数对齐至实测 `20,052` 行（`N4Complete` 1,099、`BidirectedCycles` 1,428、`ThetaK23Complete` 1,414、`BipartiteCutC` 1,855、`Q3ErratumLimit` 356），并在 Code Availability 中将随仓分发的 Lean 套件与未随仓分发的外部回放脚本 `verify_fraction.py` / `tensor_census.py` 明确分开。
- **`boundaries`**：已披露的范围边界沿用 `v1`：Lean 形式化有限生成树响应比（将其等同于 `∂_λ ln π_r` 属未形式化的物理建模步）；`N ≤ 5` SI 定理 1 普查与 `384²` 下界枚举属外部精确算术结果，独立复现需外部脚本；一般固定 `(W, d)` 下 `N ≥ 5` 的猜想 C 与 `N ≥ 6` 的 SI 定理 1 仍开放。
- **`evidence`**：一手文献：伴随论文 `Conjectures/FancherHorowitz/paper/main.tex`（Zenodo DOI `10.5281/zenodo.25106436`；`DERIVATION.md`；`README.md`）。`620b4b4b..d3ab7113` 套件差异仅涉及 `DERIVATION.md`、`README.md` 与 `paper/main.tex`（0 处 `.lean`/`formalization.yaml` 改动）。`standard_only` 公理档位由仓库 CI 在 `audited_commit`（`d3ab711339b6e37f6b96b70b94b4a8cf55a583b0`）上认证；两份 `v2` 盲审均为严格只读源码审查，未触发重构建。可复现公理复查命令：

```bash
scripts/verify_axioms.sh --profile standard_only Conjectures.FancherHorowitz.AdjointDualityC \
  FancherHorowitz.adjObs_surjective_zeroSum FancherHorowitz.balLaplacian_strictly_accretive FancherHorowitz.conjectureC_iff_forall_adjObs_bound \
  FancherHorowitz.conjectureC_iff_forall_eq8 FancherHorowitz.globalW_potential_implies_adjObs_bound FancherHorowitz.oneSidedBinaryCut_eq8_all_N
scripts/verify_axioms.sh --profile standard_only Conjectures.FancherHorowitz.BidirectedCycles FancherHorowitz.conjectureA_bidirCycle FancherHorowitz.isUniquelyConstructable_bidirCycle_iff
scripts/verify_axioms.sh --profile standard_only Conjectures.FancherHorowitz.BinaryCutConjectureC FancherHorowitz.adjoint_edge_identity_all_N FancherHorowitz.adjoint_trilinear_identity_all_N FancherHorowitz.binaryCut_conjectureC_all_N FancherHorowitz.kirchhoff_stationary_all_N
scripts/verify_axioms.sh --profile standard_only Conjectures.FancherHorowitz.BipartiteCutC \
  FancherHorowitz.bidirected_allCuts_N_le_five FancherHorowitz.bidirected_twoComponent_binaryCut_all_N FancherHorowitz.bipartite_minSideTwo_conjectureC_all_N \
  FancherHorowitz.bipartite_minSideTwo_eq8_all_N FancherHorowitz.bipartite_voronoiSC_conjectureC_all_N FancherHorowitz.multi_bipartite_minSideTwo_conjectureC_all_N
scripts/verify_axioms.sh --profile standard_only Conjectures.FancherHorowitz.CactusClosure FancherHorowitz.conjectureADom_bidirCycle FancherHorowitz.conjectureADom_wedge FancherHorowitz.conjectures_cactus_spanning_subgraph
scripts/verify_axioms.sh --profile standard_only Conjectures.FancherHorowitz.DetailedBalance FancherHorowitz.conjectureADom_detailedBalance
scripts/verify_axioms.sh --profile standard_only Conjectures.FancherHorowitz.GeneralTheorems FancherHorowitz.conjectureA_iff_conjectureB
scripts/verify_axioms.sh --profile standard_only Conjectures.FancherHorowitz.GeneralizedTheta FancherHorowitz.conjectureADom_generalizedTheta FancherHorowitz.conjectures_K2k FancherHorowitz.multiConjectures_K2k_all_multigraphs
scripts/verify_axioms.sh --profile standard_only Conjectures.FancherHorowitz.MultigraphLifting FancherHorowitz.multiConjectureA_iff_multiConjectureB FancherHorowitz.multiConjectures_at_most_four_states FancherHorowitz.multiConjectures_bidirCycle_all_multigraphs
scripts/verify_axioms.sh --profile standard_only Conjectures.FancherHorowitz.N4Complete FancherHorowitz.conjectureADom_K4 FancherHorowitz.conjectures_four_state_of_strongly_connected FancherHorowitz.sharp_dimension_threshold_AB
scripts/verify_axioms.sh --profile standard_only Conjectures.FancherHorowitz.OneSidedBinaryCutC \
  FancherHorowitz.multi_adjoint_trilinear_gap_all_N FancherHorowitz.multi_oneSidedBinaryCut_conjectureC_all_N FancherHorowitz.not_gcs_K22_all_families \
  FancherHorowitz.oneSidedBinaryCut_conjectureC_all_N FancherHorowitz.singletonCut_conjectureC_all_N
scripts/verify_axioms.sh --profile standard_only Conjectures.FancherHorowitz.Q3Erratum FancherHorowitz.q3_erratum_refutation
scripts/verify_axioms.sh --profile standard_only Conjectures.FancherHorowitz.Q3ErratumLimit FancherHorowitz.q3_finite_rate_refutes_three_quarters FancherHorowitz.q3_finite_rate_sensitivity_approx_quarter
scripts/verify_axioms.sh --profile standard_only Conjectures.FancherHorowitz.RefutationAB_N5 FancherHorowitz.L_n5_separation_gap FancherHorowitz.not_conjectureA_G_n5 FancherHorowitz.not_conjectureB_G_n5
scripts/verify_axioms.sh --profile standard_only Conjectures.FancherHorowitz.RefutationCompleteGraphs FancherHorowitz.not_conjectureB_completeGraph_all_ge_five
scripts/verify_axioms.sh --profile standard_only Conjectures.FancherHorowitz.SingleBranching FancherHorowitz.conjectureADom_singleBranching FancherHorowitz.multiConjectures_bicyclic FancherHorowitz.multiConjectures_singleBranching_all_multigraphs FancherHorowitz.pl_first_hit_prob
scripts/verify_axioms.sh --profile standard_only Conjectures.FancherHorowitz.StrictSeparationN5 FancherHorowitz.conjectureC_G_n5 FancherHorowitz.conjectureC_prime_G_n5 FancherHorowitz.strict_separation_AB_vs_C
scripts/verify_axioms.sh --profile standard_only Conjectures.FancherHorowitz.SubgraphClosure FancherHorowitz.conjectureA_of_spanning_supergraph
scripts/verify_axioms.sh --profile standard_only Conjectures.FancherHorowitz.ThetaK23Complete FancherHorowitz.conjectureADom_K23 FancherHorowitz.conjectureADom_Theta123
scripts/verify_axioms.sh --profile standard_only Conjectures.FancherHorowitz.TreewidthTwoComplete \
  FancherHorowitz.G_n5_hasK4Minor FancherHorowitz.P_mat_balFlux FancherHorowitz.balancedFlux_conjectureADom_noK4Minor \
  FancherHorowitz.conjectureADom_noK4Minor FancherHorowitz.multiConjectures_noK4Minor FancherHorowitz.noK4Minor_exists_deg_le_two \
  FancherHorowitz.noK4Minor_of_contract FancherHorowitz.noK4Minor_of_subgraph FancherHorowitz.sharp_minor_threshold_AB
```

### SA-Conjecture-Mohar-MedianEigenvalues-v2

```yaml
record_id: SA-Conjecture-Mohar-MedianEigenvalues-v2
audit_kind: catalog_entry
entry_id: Conjecture-Mohar-MedianEigenvalues
module: Conjectures/Mohar
watched_files:
  - Conjectures/Mohar/D4/CertificateBounds.lean
  - Conjectures/Mohar/D4/GraphMoments.lean
  - Conjectures/Mohar/D4/Integrality.lean
  - Conjectures/Mohar/D4/IntervalBounds.lean
  - Conjectures/Mohar/D4/Main.lean
  - Conjectures/Mohar/D4/Polynomials.lean
  - Conjectures/Mohar/Extensions/Conjecture62Extensions.lean
  - Conjectures/Mohar/Extensions/Conjecture62Girth.lean
  - Conjectures/Mohar/Extensions/Conjecture64Connected.lean
  - Conjectures/Mohar/Extensions/Conjecture64Disproof.lean
  - Conjectures/Mohar/Extensions/NonProjectivePlaneGaps.lean
  - Conjectures/Mohar/General/GraphMoments.lean
  - Conjectures/Mohar/General/Integrality.lean
  - Conjectures/Mohar/General/LargeD.lean
  - Conjectures/Mohar/General/MoharAllD.lean
  - Conjectures/Mohar/General/MoharTheorem.lean
  - Conjectures/Mohar/General/Pilot6.lean
  - Conjectures/Mohar/General/Pilot7.lean
  - Conjectures/Mohar/General/ReflectiveArithmetic.lean
  - Conjectures/Mohar/General/ReflectiveChecker.lean
  - Conjectures/Mohar/General/ReflectivePolynomials.lean
  - Conjectures/Mohar/General/SmallDegrees/D11.lean
  - Conjectures/Mohar/General/SmallDegrees/D12.lean
  - Conjectures/Mohar/General/SmallDegrees/D13.lean
  - Conjectures/Mohar/General/SmallDegrees/D14.lean
  - Conjectures/Mohar/General/SmallDegrees/D15.lean
  - Conjectures/Mohar/General/SmallDegrees/D16.lean
  - Conjectures/Mohar/General/SmallDegrees/D18.lean
  - Conjectures/Mohar/General/SmallDegrees/D19.lean
  - Conjectures/Mohar/General/SmallDegrees/D20.lean
  - Conjectures/Mohar/General/SmallDegrees/D21.lean
  - Conjectures/Mohar/General/SmallDegrees/D22.lean
  - Conjectures/Mohar/General/SmallDegrees/D23.lean
  - Conjectures/Mohar/General/SmallDegrees/D24.lean
  - Conjectures/Mohar/General/SmallDegrees/D25.lean
  - Conjectures/Mohar/General/SmallDegrees/D27.lean
  - Conjectures/Mohar/General/SmallDegrees/D28.lean
  - Conjectures/Mohar/General/SmallDegrees/D29.lean
  - Conjectures/Mohar/General/SmallDegrees/D3.lean
  - Conjectures/Mohar/General/SmallDegrees/D30.lean
  - Conjectures/Mohar/General/SmallDegrees/D31.lean
  - Conjectures/Mohar/General/SmallDegrees/D32.lean
  - Conjectures/Mohar/General/SmallDegrees/D33.lean
  - Conjectures/Mohar/General/SmallDegrees/D34.lean
  - Conjectures/Mohar/General/SmallDegrees/D35.lean
  - Conjectures/Mohar/General/SmallDegrees/D36.lean
  - Conjectures/Mohar/General/SmallDegrees/D38.lean
  - Conjectures/Mohar/General/SmallDegrees/D39.lean
  - Conjectures/Mohar/General/SmallDegrees/D8.lean
  - Conjectures/Mohar/General/SmallDegrees/D9.lean
  - Conjectures/Mohar/General/SmallDegreesAll.lean
  - Conjectures/Mohar/General/UpperAndSquare.lean
  - Conjectures/Mohar/DERIVATION.md
  - Conjectures/Mohar/README.md
  - Conjectures/Mohar/README.zh-CN.md
  - Conjectures/Mohar/paper/main.tex
  - lake-manifest.json
  - lean-toolchain
audited_commit: d3ab711339b6e37f6b96b70b94b4a8cf55a583b0
scope: full_registered_decls
derived_status: current
supersedes: SA-Conjecture-Mohar-MedianEigenvalues-v1
auditors:
  claude_opus_5_5: verified_with_caveats
  gpt_6_2_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 64
audited_declarations:
  - MoharD4.mohar_d4_neg_tail_lt_general
  - MoharD4.mohar_d4_neg_tail_lt
  - MoharD4.mohar_d4_lower_median_ge_neg_sqrt_three_general
  - MoharD4.mohar_d4_lower_median_ge_neg_sqrt_three
  - MoharGeneral.mohar_neg_tail_lt
  - MoharGeneral.mohar_lower_bound
  - MoharGeneral.mohar_median_bounds
  - MoharGeneral.mohar_median_abs_bounds
  - MoharGeneral.mohar_median_abs_bounds_fin
  - MoharGeneral.mohar_median_abs_bounds_ge_two
  - MoharGeneral.mohar_median_abs_bounds_ge_two_fin
  - MoharExtensions.petersenRook_degree_sum
  - MoharExtensions.petersenRook_average_degree
  - MoharExtensions.petersenRook_average_degree_range
  - MoharExtensions.petersenRookVector_eigen
  - MoharExtensions.petersenRookVector_independent
  - MoharExtensions.petersenRook_card_eigenvalues_le_neg_two
  - MoharExtensions.petersenRook_lower_median_le_neg_two
  - MoharExtensions.conjecture64_disproved
  - MoharExtensions.not_conjecture64
  - MoharExtensions.connectedWitness_connected
  - MoharExtensions.connectedWitness_degree_sum
  - MoharExtensions.connectedWitness_average_degree
  - MoharExtensions.connectedWitness_card_eigenvalues_le_neg_two
  - MoharExtensions.connectedWitness_lower_median_le_neg_two
  - MoharExtensions.connectedWitness_lower_median_eq_neg_two
  - MoharExtensions.conjecture64_connected_disproved
  - MoharExtensions.not_conjecture64_connected
  - MoharExtensions.mohar_d4_median_abs_le_five_fourths_of_traces
  - MoharExtensions.girth7_adjacency_moments
  - MoharExtensions.mohar_d4_girth7_median_abs_le_five_fourths
  - MoharExtensions.mohar_d4_girth7_median_abs_le_sqrt_two
  - MoharExtensions.mohar_d4_tf_sparse_cycles_le_seven_fifths
  - MoharExtensions.card_eigenvalue_tail_add_finrank_le
  - MoharExtensions.card_eigenvalue_tail_le_compl
  - MoharExtensions.median_abs_le_of_principal_form
  - MoharExtensions.lower_median_of_principal_form
  - MoharExtensions.lower_median_ge_neg_one_of_induced_cliques
  - MoharExtensions.median_abs_le_of_weighted_adjacency
  - MoharExtensions.median_abs_le_sqrt_two_of_induced_paths
  - MoharExtensions.block_tail_le_of_one_vector
  - MoharExtensions.median_abs_le_of_independent_part_vector
  - MoharExtensions.median_abs_le_sqrt_two_of_cross_neighbor_difference
  - MoharExtensions.cubic_adjacency_tail_counts
  - MoharExtensions.edgeIncidence_mul_transpose
  - MoharExtensions.edgeIncidence_transpose_mul
  - MoharExtensions.lineGraph_median_abs_le_seven_fifths
  - MoharExtensions.squareFree_regular_fourth_diag
  - MoharExtensions.cubic_squareFree_fourth_trace
  - MoharExtensions.lineGraph_squareFree_cubic_median_abs_le_seven_fifths
  - MoharExtensions.projectivePlanePolynomial_diagonal_zero
  - MoharExtensions.projectivePlanePolynomial_indefinite
  - MoharExtensions.degreeEight_moment_matching_tail_obstruction
  - MoharExtensions.no_degreeEight_tail_majorant
  - MoharGeneral.bruck_ryser_order_six
  - MoharGeneral.not_hasProjectivePlane_six
  - MoharGeneral.projectivePlane_spectral_defect
  - MoharGeneral.mohar_non_pp_upper_gap
  - MoharGeneral.mohar_non_pp_triangle_free_lower_gap
  - MoharGeneral.mohar_d4_connected_nonbipartite_upper_gap
  - MoharGeneral.mohar_d7_upper_gap
  - MoharGeneral.mohar_d7_triangle_free_lower_gap
  - MoharGeneral.mohar_d11_upper_gap
  - MoharGeneral.mohar_d11_triangle_free_lower_gap
```

- **`checks.symbol`**：8 个已登记模块中的全部 64 条已登记 FQN（按目录拆分为 `General` 7、`Extensions` 53、`D4` 4；按 FQN 命名空间拆分为 `MoharGeneral` 17——因 `Extensions/NonProjectivePlaneGaps.lean` 在 `namespace MoharGeneral` 下声明 10 条——`MoharExtensions` 43、`MoharD4` 4）均唯一解析到公开定理，零 `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`（有限度数反射证书采用内核求值 `decide +kernel`）。全部 52 个监听 Lean 文件、本条目在 `formalization.yaml` 中的登记块、`lake-manifest.json` 与 `lean-toolchain` 在 `620b4b4b..d3ab7113` 间逐字节不变。
- **`checks.premises`**：与 `v1` 一致：有限非空无向简单图、可判定邻接与逐点 `degree v ≤ d`；非连通猜想 6.4 反例（`Extensions/Conjecture64Disproof.lean:147, 181`）证明 `≤ -2`，连通见证（`Extensions/Conjecture64Connected.lean:268, 276`）证明 `= -2`；8 次矩不可行定理以存储的归一化有理迹元组 `degreeEightMoment`（`Extensions/Conjecture62Extensions.lean:941–942`）为输入。
- **`checks.strength`**：`v1` 提出的全部证据归属、脚本引用与尾测度口径问题均已在 `d3ab7113`（PR #70 与 PR #72）修正并独立核验：（1）`paper/main.tex:118` 与 `DERIVATION.md` 明确区分 Lean 证明的 `λ_ℓ(G_0) ≤ -2`（`petersenRook_lower_median_le_neg_two`，已足以反驳）与解析等号 `λ_ℓ(G_0) = -2`；（2）`paper/main.tex:168, 781–795` 明确标示 78 顶点围长 6 四正则图到邻接迹的计算为外部步骤并存储为 `Conjecture62Extensions.lean` 中的 `degreeEightMoment`，同时将 Lean 内核核验结论准确收窄至两端尾测度严格大于 `1/2`（与第 986 行经 `decide +kernel` 证明的 `degreeEight_moment_matching_tail_obstruction` 一致），而将更紧的 `≈ 50.96%` / `≈ 51.01%`（独立精确有理求和得 `W_+ ≈ 0.509637`、`W_- ≈ 0.510084`）归于见证权重的外部精确有理求值；（3）`paper/main.tex:64, 823` 协调 `7 / 53 / 4` 目录拆分与 `17 / 43 / 4` 命名空间拆分（已核实 `NonProjectivePlaneGaps.lean:12` 位于 `MoharGeneral`），并将不存在的 `verify_mohar.sh`/`verify_extensions.sh` 替换为 `lake build Conjectures`、`bash scripts/verify_axioms.sh --profile standard_only ...` 与 `python3 -B scripts/check_repo.py`；`main.tex:808` 唯一一处 `v4.34.1` 仅为历史迁移溯源说明，当前工具链准确标为 `v4.36.0`。
- **`boundaries`**：已披露的范围边界沿用 `v1`：8 次矩不可行结论针对给定矩元组上的多项式优函数，不解决一般猜想 6.2（`√2`）；猜想 6.4 正向区制、六阶加权缺陷与 `n ≤ 12` 枚举不在 64 条已登记 Lean 声明范围内。
- **`evidence`**：一手文献：伴随论文 `Conjectures/Mohar/paper/main.tex`（Zenodo DOI `10.5281/zenodo.25106438`；`DERIVATION.md`；`README.md`）。`620b4b4b..d3ab7113` 套件差异仅涉及 `DERIVATION.md` 与 `paper/main.tex`（0 处 `.lean`/`formalization.yaml` 改动）。`standard_only` 公理档位由仓库 CI 在 `audited_commit`（`d3ab711339b6e37f6b96b70b94b4a8cf55a583b0`）上认证；两份 `v2` 盲审均为严格只读源码审查，未触发重构建。可复现公理复查命令：

```bash
scripts/verify_axioms.sh --profile standard_only Conjectures.Mohar.D4.Main MoharD4.mohar_d4_neg_tail_lt_general MoharD4.mohar_d4_neg_tail_lt MoharD4.mohar_d4_lower_median_ge_neg_sqrt_three_general MoharD4.mohar_d4_lower_median_ge_neg_sqrt_three
scripts/verify_axioms.sh --profile standard_only Conjectures.Mohar.General.MoharTheorem \
  MoharGeneral.mohar_neg_tail_lt MoharGeneral.mohar_lower_bound MoharGeneral.mohar_median_bounds \
  MoharGeneral.mohar_median_abs_bounds MoharGeneral.mohar_median_abs_bounds_fin
scripts/verify_axioms.sh --profile standard_only Conjectures.Mohar.General.MoharAllD MoharGeneral.mohar_median_abs_bounds_ge_two MoharGeneral.mohar_median_abs_bounds_ge_two_fin
scripts/verify_axioms.sh --profile standard_only Conjectures.Mohar.Extensions.Conjecture64Disproof \
  MoharExtensions.petersenRook_degree_sum MoharExtensions.petersenRook_average_degree MoharExtensions.petersenRook_average_degree_range \
  MoharExtensions.petersenRookVector_eigen MoharExtensions.petersenRookVector_independent MoharExtensions.petersenRook_card_eigenvalues_le_neg_two \
  MoharExtensions.petersenRook_lower_median_le_neg_two MoharExtensions.conjecture64_disproved MoharExtensions.not_conjecture64
scripts/verify_axioms.sh --profile standard_only Conjectures.Mohar.Extensions.Conjecture64Connected \
  MoharExtensions.connectedWitness_connected MoharExtensions.connectedWitness_degree_sum MoharExtensions.connectedWitness_average_degree \
  MoharExtensions.connectedWitness_card_eigenvalues_le_neg_two MoharExtensions.connectedWitness_lower_median_le_neg_two MoharExtensions.connectedWitness_lower_median_eq_neg_two \
  MoharExtensions.conjecture64_connected_disproved MoharExtensions.not_conjecture64_connected
scripts/verify_axioms.sh --profile standard_only Conjectures.Mohar.Extensions.Conjecture62Girth \
  MoharExtensions.mohar_d4_median_abs_le_five_fourths_of_traces MoharExtensions.girth7_adjacency_moments MoharExtensions.mohar_d4_girth7_median_abs_le_five_fourths \
  MoharExtensions.mohar_d4_girth7_median_abs_le_sqrt_two MoharExtensions.mohar_d4_tf_sparse_cycles_le_seven_fifths
scripts/verify_axioms.sh --profile standard_only Conjectures.Mohar.Extensions.Conjecture62Extensions \
  MoharExtensions.card_eigenvalue_tail_add_finrank_le MoharExtensions.card_eigenvalue_tail_le_compl MoharExtensions.median_abs_le_of_principal_form \
  MoharExtensions.lower_median_of_principal_form MoharExtensions.lower_median_ge_neg_one_of_induced_cliques MoharExtensions.median_abs_le_of_weighted_adjacency \
  MoharExtensions.median_abs_le_sqrt_two_of_induced_paths MoharExtensions.block_tail_le_of_one_vector MoharExtensions.median_abs_le_of_independent_part_vector \
  MoharExtensions.median_abs_le_sqrt_two_of_cross_neighbor_difference MoharExtensions.cubic_adjacency_tail_counts MoharExtensions.edgeIncidence_mul_transpose \
  MoharExtensions.edgeIncidence_transpose_mul MoharExtensions.lineGraph_median_abs_le_seven_fifths MoharExtensions.squareFree_regular_fourth_diag \
  MoharExtensions.cubic_squareFree_fourth_trace MoharExtensions.lineGraph_squareFree_cubic_median_abs_le_seven_fifths MoharExtensions.projectivePlanePolynomial_diagonal_zero \
  MoharExtensions.projectivePlanePolynomial_indefinite MoharExtensions.degreeEight_moment_matching_tail_obstruction MoharExtensions.no_degreeEight_tail_majorant
scripts/verify_axioms.sh --profile standard_only Conjectures.Mohar.Extensions.NonProjectivePlaneGaps \
  MoharGeneral.bruck_ryser_order_six MoharGeneral.not_hasProjectivePlane_six MoharGeneral.projectivePlane_spectral_defect \
  MoharGeneral.mohar_non_pp_upper_gap MoharGeneral.mohar_non_pp_triangle_free_lower_gap MoharGeneral.mohar_d4_connected_nonbipartite_upper_gap \
  MoharGeneral.mohar_d7_upper_gap MoharGeneral.mohar_d7_triangle_free_lower_gap MoharGeneral.mohar_d11_upper_gap \
  MoharGeneral.mohar_d11_triangle_free_lower_gap
```

### SA-Conjecture-UniversalIonization-v2

```yaml
record_id: SA-Conjecture-UniversalIonization-v2
audit_kind: catalog_entry
entry_id: Conjecture-UniversalIonization
module: Conjectures/UniversalIonization
watched_files:
  - Conjectures/UniversalIonization/IntervalArith.lean
  - Conjectures/UniversalIonization/SecantConcavity.lean
  - Conjectures/UniversalIonization/CosineSOSCore.lean
  - Conjectures/UniversalIonization/CertC1.lean
  - Conjectures/UniversalIonization/CertC2.lean
  - Conjectures/UniversalIonization/CertC3.lean
  - Conjectures/UniversalIonization/HPSAlgebraS3.lean
  - Conjectures/UniversalIonization/HPSAlgebraOther.lean
  - Conjectures/UniversalIonization/MainTheorems.lean
  - Conjectures/UniversalIonization/DERIVATION.md
  - Conjectures/UniversalIonization/paper/main.tex
  - lake-manifest.json
  - lean-toolchain
audited_commit: d3ab711339b6e37f6b96b70b94b4a8cf55a583b0
scope: full_registered_decls
derived_status: current
supersedes: SA-Conjecture-UniversalIonization-v1
auditors:
  claude_opus_5_5: verified_with_caveats
  gpt_6_2_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 62
audited_declarations:
  - Conjectures.UniversalIonization.IntervalArith.fdiv_sound
  - Conjectures.UniversalIonization.IntervalArith.cdiv_sound
  - Conjectures.UniversalIonization.IntervalArith.expFixed_sound
  - Conjectures.UniversalIonization.IntervalArith.cosFixed_sound
  - Conjectures.UniversalIonization.IntervalArith.exp_three_gt_twenty
  - Conjectures.UniversalIonization.IntervalArith.exp_three_lt_twentyone
  - Conjectures.UniversalIonization.SecantConcavity.secant_concavity_lower_bound
  - Conjectures.UniversalIonization.SecantConcavity.checkLeaves_sound
  - Conjectures.UniversalIonization.SecantConcavity.certH_nonneg_of_checkLeaves
  - Conjectures.UniversalIonization.CosineSOSCore.pointwise_cosine_sos_s3
  - Conjectures.UniversalIonization.CosineSOSCore.pointwise_cosine_sos_s2
  - Conjectures.UniversalIonization.CosineSOSCore.discrete_sum_full_s3
  - Conjectures.UniversalIonization.CosineSOSCore.discrete_sum_offdiag_s3
  - Conjectures.UniversalIonization.CosineSOSCore.discrete_sum_full_s2
  - Conjectures.UniversalIonization.CosineSOSCore.discrete_sum_offdiag_s2
  - Conjectures.UniversalIonization.CosineSOSCore.betaRad_le_one
  - Conjectures.UniversalIonization.CosineSOSCore.betaRad_ge_of_cert_s3
  - Conjectures.UniversalIonization.CosineSOSCore.betaRad_ge_of_cert_s2
  - Conjectures.UniversalIonization.CertC1.check_C1_s3_m1
  - Conjectures.UniversalIonization.CertC1.cert_c1_nonneg
  - Conjectures.UniversalIonization.CertC1.betaRad_s3_ge_c1
  - Conjectures.UniversalIonization.CertC2.check_C2_s3_m6
  - Conjectures.UniversalIonization.CertC2.cert_c2_nonneg
  - Conjectures.UniversalIonization.CertC2.betaRad_s3_ge_c2
  - Conjectures.UniversalIonization.CertC3.check_C3_s2_m4
  - Conjectures.UniversalIonization.CertC3.cert_c3_nonneg
  - Conjectures.UniversalIonization.CertC3.betaRad_s2_ge_c3
  - Conjectures.UniversalIonization.HPSAlgebraS3.c_kin_s3_lt
  - Conjectures.UniversalIonization.HPSAlgebraS3.HPSAtomInputS3.nonempty_witness
  - Conjectures.UniversalIonization.HPSAlgebraS3.hps_s3_bound_of_beta_ge
  - Conjectures.UniversalIonization.HPSAlgebraS3.hps_s3_endpoint_bound
  - Conjectures.UniversalIonization.HPSAlgebraS3.hps_s3_compact_Z4
  - Conjectures.UniversalIonization.HPSAlgebraS3.hps_s3_compact_Z2
  - Conjectures.UniversalIonization.HPSAlgebraS3.hps_s3_compact_Z1
  - Conjectures.UniversalIonization.HPSAlgebraS3.hps_s3_compact_m1_Z4
  - Conjectures.UniversalIonization.HPSAlgebraOther.c_kin_s2_lt
  - Conjectures.UniversalIonization.HPSAlgebraOther.s2_discrete_lower_bound
  - Conjectures.UniversalIonization.HPSAlgebraOther.hartree_s2_bound_of_beta_ge
  - Conjectures.UniversalIonization.HPSAlgebraOther.hps_s2_fermion_bound_of_beta_ge
  - Conjectures.UniversalIonization.HPSAlgebraOther.HPSAtomInputS2.nonempty_witness
  - Conjectures.UniversalIonization.HPSAlgebraOther.BGBBosonInputS2.nonempty_witness
  - Conjectures.UniversalIonization.HPSAlgebraOther.bgb_s2_boson_general_bound
  - Conjectures.UniversalIonization.HPSAlgebraOther.bgb_s2_boson_conditional_Z10
  - Conjectures.UniversalIonization.HPSAlgebraOther.bgb_s2_boson_conditional_Z12
  - Conjectures.UniversalIonization.MainTheorems.fermion_ionization_s3_m1_Z4
  - Conjectures.UniversalIonization.MainTheorems.fermion_ionization_s3_m6_Z4
  - Conjectures.UniversalIonization.MainTheorems.fermion_ionization_s3_m6_Z2
  - Conjectures.UniversalIonization.MainTheorems.fermion_ionization_s3_m6_Z1
  - Conjectures.UniversalIonization.MainTheorems.fermion_ionization_s2_m4_Z2
  - Conjectures.UniversalIonization.MainTheorems.boson_ionization_s2_m4_conditional_Z10
  - Conjectures.UniversalIonization.MainTheorems.boson_ionization_s2_m4_conditional_Z12
  - Conjectures.UniversalIonization.MainTheorems.hartree_ionization_s2_m4
  - Conjectures.UniversalIonization.MainTheorems.fermion_s3_interface_nonempty
  - Conjectures.UniversalIonization.MainTheorems.fermion_s2_interface_nonempty
  - Conjectures.UniversalIonization.MainTheorems.boson_s2_interface_nonempty
  - Conjectures.UniversalIonization.MainTheorems.fermion_ionization_s3_m1_Z4_allN
  - Conjectures.UniversalIonization.MainTheorems.fermion_ionization_s3_m6_Z4_allN
  - Conjectures.UniversalIonization.MainTheorems.fermion_ionization_s3_m6_Z2_allN
  - Conjectures.UniversalIonization.MainTheorems.fermion_ionization_s3_m6_Z1_allN
  - Conjectures.UniversalIonization.MainTheorems.fermion_ionization_s2_m4_Z2_allN
  - Conjectures.UniversalIonization.MainTheorems.boson_ionization_s2_m4_conditional_Z10_allN
  - Conjectures.UniversalIonization.MainTheorems.boson_ionization_s2_m4_conditional_Z12_allN
```

- **`checks.symbol`**：套件 9 个模块（`IntervalArith`、`SecantConcavity`、`CosineSOSCore`、`CertC1`、`CertC2`、`CertC3`、`HPSAlgebraS3`、`HPSAlgebraOther`、`MainTheorems`）中的全部 62 条已登记 FQN 均唯一解析到公开定理，零 `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`。套件全部本地 Lean、TeX、Markdown 文件、`formalization.yaml` 条目块、`lake-manifest.json` 与 `lean-toolchain` 在 `9708f572..d3ab7113` 间逐字节不变。
- **`checks.premises`**：与 `v1` 一致：`checkLeaves_sound` 在 `[0, 3]` 之外要求显式尾项预算；原子电离界消费具名接口记录（`HPSAtomInputS3`、`HPSAtomInputS2`、`BGBBosonInputS2`、`HartreeInputS2`），含 `β_rad ≤ β`、平均场/动能/BGB/Lieb 假设与显式 `Z` 截断，并附非空见证（`fermion_s3_interface_nonempty`、`fermion_s2_interface_nonempty`、`boson_s2_interface_nonempty`）。
- **`checks.strength`**：与 `v1` 一致：无条件内核核验余弦平方和径向证书（`C1`、`C2`、`C3`，经 `decide +kernel`）配合有条件非渐近电离界（`*_allN` 直接处理 `N ≤ 1` 并在 `N ≥ 2` 保留接口前提）。`SA-Conjecture-UniversalIonization-v1` 在 `d3ab7113` 派生 `stale` 的唯一原因是无关目录条目触发全局 `PAPERS.md` 重生成；本套件对应行（`PAPERS.md:38`：62 条声明、`QuantumChemistry`、有条件非渐近电离界）经独立核实准确未变，现依常设套件局部监听政策从 `watched_files` 移除全局 `PAPERS.md` 并纳入 `DERIVATION.md`。
- **`boundaries`**：已披露的有条件约化边界沿用 `v1`：电离定理在满足 HPS/BGB/Hartree 接口的抽象实数元组上量化，未直接形式化 `N` 电子 Schrödinger 算子或物理 `N_c(Z)`；接口见证仅证代数可满足性；`β_rad` 的无理性及与全部文献常数的严格比较不在已登记 Lean 声明范围内。
- **`evidence`**：一手文献：伴随论文 `Conjectures/UniversalIonization/paper/main.tex`（Zenodo DOI `10.5281/zenodo.25106392`，`tab:modules`、`def:radialdomain`、`rem:assumptions`；`DERIVATION.md`）。`9708f572..d3ab7113` 间全部 13 个 `v2` 监听文件与 `formalization.yaml` 条目块差异为空。`standard_only` 公理档位由仓库 CI 在 `audited_commit`（`d3ab711339b6e37f6b96b70b94b4a8cf55a583b0`）上认证；两份 `v2` 盲审均为严格只读源码审查，未触发重构建。可复现公理复查命令：

```bash
scripts/verify_axioms.sh --profile standard_only Conjectures.UniversalIonization.IntervalArith \
  Conjectures.UniversalIonization.IntervalArith.fdiv_sound Conjectures.UniversalIonization.IntervalArith.cdiv_sound Conjectures.UniversalIonization.IntervalArith.expFixed_sound \
  Conjectures.UniversalIonization.IntervalArith.cosFixed_sound Conjectures.UniversalIonization.IntervalArith.exp_three_gt_twenty Conjectures.UniversalIonization.IntervalArith.exp_three_lt_twentyone
scripts/verify_axioms.sh --profile standard_only Conjectures.UniversalIonization.SecantConcavity Conjectures.UniversalIonization.SecantConcavity.secant_concavity_lower_bound Conjectures.UniversalIonization.SecantConcavity.checkLeaves_sound Conjectures.UniversalIonization.SecantConcavity.certH_nonneg_of_checkLeaves
scripts/verify_axioms.sh --profile standard_only Conjectures.UniversalIonization.CosineSOSCore \
  Conjectures.UniversalIonization.CosineSOSCore.pointwise_cosine_sos_s3 Conjectures.UniversalIonization.CosineSOSCore.pointwise_cosine_sos_s2 Conjectures.UniversalIonization.CosineSOSCore.discrete_sum_full_s3 \
  Conjectures.UniversalIonization.CosineSOSCore.discrete_sum_offdiag_s3 Conjectures.UniversalIonization.CosineSOSCore.discrete_sum_full_s2 Conjectures.UniversalIonization.CosineSOSCore.discrete_sum_offdiag_s2 \
  Conjectures.UniversalIonization.CosineSOSCore.betaRad_le_one Conjectures.UniversalIonization.CosineSOSCore.betaRad_ge_of_cert_s3 Conjectures.UniversalIonization.CosineSOSCore.betaRad_ge_of_cert_s2
scripts/verify_axioms.sh --profile standard_only Conjectures.UniversalIonization.CertC1 Conjectures.UniversalIonization.CertC1.check_C1_s3_m1 Conjectures.UniversalIonization.CertC1.cert_c1_nonneg Conjectures.UniversalIonization.CertC1.betaRad_s3_ge_c1
scripts/verify_axioms.sh --profile standard_only Conjectures.UniversalIonization.CertC2 Conjectures.UniversalIonization.CertC2.check_C2_s3_m6 Conjectures.UniversalIonization.CertC2.cert_c2_nonneg Conjectures.UniversalIonization.CertC2.betaRad_s3_ge_c2
scripts/verify_axioms.sh --profile standard_only Conjectures.UniversalIonization.CertC3 Conjectures.UniversalIonization.CertC3.check_C3_s2_m4 Conjectures.UniversalIonization.CertC3.cert_c3_nonneg Conjectures.UniversalIonization.CertC3.betaRad_s2_ge_c3
scripts/verify_axioms.sh --profile standard_only Conjectures.UniversalIonization.HPSAlgebraS3 \
  Conjectures.UniversalIonization.HPSAlgebraS3.c_kin_s3_lt Conjectures.UniversalIonization.HPSAlgebraS3.HPSAtomInputS3.nonempty_witness Conjectures.UniversalIonization.HPSAlgebraS3.hps_s3_bound_of_beta_ge \
  Conjectures.UniversalIonization.HPSAlgebraS3.hps_s3_endpoint_bound Conjectures.UniversalIonization.HPSAlgebraS3.hps_s3_compact_Z4 Conjectures.UniversalIonization.HPSAlgebraS3.hps_s3_compact_Z2 \
  Conjectures.UniversalIonization.HPSAlgebraS3.hps_s3_compact_Z1 Conjectures.UniversalIonization.HPSAlgebraS3.hps_s3_compact_m1_Z4
scripts/verify_axioms.sh --profile standard_only Conjectures.UniversalIonization.HPSAlgebraOther \
  Conjectures.UniversalIonization.HPSAlgebraOther.c_kin_s2_lt Conjectures.UniversalIonization.HPSAlgebraOther.s2_discrete_lower_bound Conjectures.UniversalIonization.HPSAlgebraOther.hartree_s2_bound_of_beta_ge \
  Conjectures.UniversalIonization.HPSAlgebraOther.hps_s2_fermion_bound_of_beta_ge Conjectures.UniversalIonization.HPSAlgebraOther.HPSAtomInputS2.nonempty_witness Conjectures.UniversalIonization.HPSAlgebraOther.BGBBosonInputS2.nonempty_witness \
  Conjectures.UniversalIonization.HPSAlgebraOther.bgb_s2_boson_general_bound Conjectures.UniversalIonization.HPSAlgebraOther.bgb_s2_boson_conditional_Z10 Conjectures.UniversalIonization.HPSAlgebraOther.bgb_s2_boson_conditional_Z12
scripts/verify_axioms.sh --profile standard_only Conjectures.UniversalIonization.MainTheorems \
  Conjectures.UniversalIonization.MainTheorems.fermion_ionization_s3_m1_Z4 Conjectures.UniversalIonization.MainTheorems.fermion_ionization_s3_m6_Z4 Conjectures.UniversalIonization.MainTheorems.fermion_ionization_s3_m6_Z2 \
  Conjectures.UniversalIonization.MainTheorems.fermion_ionization_s3_m6_Z1 Conjectures.UniversalIonization.MainTheorems.fermion_ionization_s2_m4_Z2 Conjectures.UniversalIonization.MainTheorems.boson_ionization_s2_m4_conditional_Z10 \
  Conjectures.UniversalIonization.MainTheorems.boson_ionization_s2_m4_conditional_Z12 Conjectures.UniversalIonization.MainTheorems.hartree_ionization_s2_m4 Conjectures.UniversalIonization.MainTheorems.fermion_s3_interface_nonempty \
  Conjectures.UniversalIonization.MainTheorems.fermion_s2_interface_nonempty Conjectures.UniversalIonization.MainTheorems.boson_s2_interface_nonempty Conjectures.UniversalIonization.MainTheorems.fermion_ionization_s3_m1_Z4_allN \
  Conjectures.UniversalIonization.MainTheorems.fermion_ionization_s3_m6_Z4_allN Conjectures.UniversalIonization.MainTheorems.fermion_ionization_s3_m6_Z2_allN Conjectures.UniversalIonization.MainTheorems.fermion_ionization_s3_m6_Z1_allN \
  Conjectures.UniversalIonization.MainTheorems.fermion_ionization_s2_m4_Z2_allN Conjectures.UniversalIonization.MainTheorems.boson_ionization_s2_m4_conditional_Z10_allN Conjectures.UniversalIonization.MainTheorems.boson_ionization_s2_m4_conditional_Z12_allN
```

### SA-Conjecture-ElectrocatalysisGlobalLimits-v2

```yaml
record_id: SA-Conjecture-ElectrocatalysisGlobalLimits-v2
audit_kind: catalog_entry
entry_id: Conjecture-ElectrocatalysisGlobalLimits
module: Conjectures/ElectrocatalysisGlobalLimits
watched_files:
  - Conjectures/ElectrocatalysisGlobalLimits/Statement.lean
  - Conjectures/ElectrocatalysisGlobalLimits/Core.lean
  - Conjectures/ElectrocatalysisGlobalLimits/CompatOER.lean
  - Conjectures/ElectrocatalysisGlobalLimits/SabatierLSR.lean
  - Conjectures/ElectrocatalysisGlobalLimits/TafelNoGo.lean
  - Conjectures/ElectrocatalysisGlobalLimits/NonlinearCO2RR.lean
  - Papers/ElectrocatalysisHER_OER/Defs.lean
  - ChemPaperLib/Electrochemistry/ButlerVolmer.lean
  - Conjectures/ElectrocatalysisGlobalLimits/DERIVATION.md
  - Conjectures/ElectrocatalysisGlobalLimits/paper/main.tex
  - Conjectures/ElectrocatalysisGlobalLimits/paper/appendix.tex
  - Conjectures/ElectrocatalysisGlobalLimits/paper/sec_intro.tex
  - Conjectures/ElectrocatalysisGlobalLimits/paper/sec_framework.tex
  - Conjectures/ElectrocatalysisGlobalLimits/paper/sec_suite1.tex
  - Conjectures/ElectrocatalysisGlobalLimits/paper/sec_suite2.tex
  - Conjectures/ElectrocatalysisGlobalLimits/paper/sec_suite3.tex
  - Conjectures/ElectrocatalysisGlobalLimits/paper/sec_implications.tex
  - Conjectures/ElectrocatalysisGlobalLimits/paper/sec_conclusion.tex
  - Conjectures/ElectrocatalysisGlobalLimits/paper/figs/fig1.tex
  - Conjectures/ElectrocatalysisGlobalLimits/paper/figs/fig2.tex
  - Conjectures/ElectrocatalysisGlobalLimits/paper/figs/fig3.tex
  - lake-manifest.json
  - lean-toolchain
audited_commit: d3ab711339b6e37f6b96b70b94b4a8cf55a583b0
scope: full_registered_decls
derived_status: current
supersedes: SA-Conjecture-ElectrocatalysisGlobalLimits-v1
auditors:
  claude_opus_5_5: verified_with_caveats
  gpt_6_2_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 51
audited_declarations:
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.c0_exp_weighted_jensen
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.c0_exp_weighted_jensen_eq_iff
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.c1_unicyclic_steady_exists_unique
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.c2_christiansenTerm_eq_exp
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.c2_flux_eq_exp_ratio
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.c3_compat_oer_denom
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.c3_compat_oer_netFlux
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.c3_compat_oer_flux
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1a_sabatier_global_ceiling
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1a_sabatier_ceiling_eq_m1
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1a_sabatier_ceiling_eq_iff
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1a_sabatier_single_term_ratio
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1a_sabatier_single_term_ratio_bounds
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1a_het_denom_lower
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1a_het_global_ceiling
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1a_het_fwd_ceiling_strict
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1b_oer_lsr_high_ceiling
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1b_oer_lsr_low_ceiling
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1b_oer_lsr_crossover_iff
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1b_oer_lsr_crossover_half_iff
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1b_oer_lsr_half_ceiling
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1b_oer_lsr_half_ceiling_ratio
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1b_oer_lsr_half_ceiling_ratio_tendsto
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1b_oer_lsr_three_term_doubling
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1b_oer_lsr_single_term_gt_two_iff
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1b_oer_lsr_centered_single_term_gt_two
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2a_hasDerivAt_neg_log_denom
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2a_hasDerivAt_log_flux
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2a_alphaTilde_mem_Icc_of_bounds
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2a_alphaTilde_envelope_unit_n
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2a_log_flux_deriv_pos_of_nonneg
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2b_hasDerivAt_alphaTilde
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2b_slopeVar_eq_zero_iff
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2b_slopeVar_pos_iff
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2b_log_flux_second_deriv_eq
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2b_log_flux_second_deriv_neg
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2b_tafelSlope_lt_of_alphaApp_pos
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2b_tafelSlope_strictMonoOn
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2b_alphaTilde_deriv_popoviciu_bounds
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2b_alphaTilde_deriv_popoviciu_unit_n
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2c_parallel_log_sum_second_deriv_identity
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2c_parallel_two_cycle_positive_curvature_witness
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm3a_co2rrVF_sum_eq_zero
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm3a_co2rr_unique_positive_steady_state
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm3b_co2rr_selectivity_upper_bound
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm3b_co2rr_carbon_selectivity_bound
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm3b_co2rr_selectivity_eps_tight
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm3c_co2rr_gammaNL_mem
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm3c_co2rr_her_log_deriv_bounds
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm3c_co2rr_elasticity_identity
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm3c_co2rr_selectivity_sensitivity_envelope
```

- **`checks.symbol`**：`Statement.lean` 中的全部 51 条已登记封装 FQN（与 `appendix.tex` #1–#51 及 `Core`、`CompatOER`、`SabatierLSR`、`TafelNoGo`、`NonlinearCO2RR` 证明逐条对应）均唯一解析到公开定理，零可执行 `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`（唯一原始词 `axiom` 仅出现于 `Statement.lean:13` 的模块文档注释中）。全部 23 个 `v2` 监听文件（套件 Lean/TeX/Markdown 源码、`Papers/ElectrocatalysisHER_OER/Defs.lean`、`ChemPaperLib/Electrochemistry/ButlerVolmer.lean`、`lake-manifest.json`、`lean-toolchain`）及 `formalization.yaml` 条目块在 `9708f572..d3ab7113` 间逐字节不变。
- **`checks.premises`**：与 `v1` 一致：`UnicyclicECatParams` 与 `CO2RRHERRates` 正性前提、四步单循环 OER LSR 参数（`Statement.lean:132–186`）、严格对数凹性与单调 Tafel 斜率所需的过电势/循环/符号前提（`Statement.lean:258–279`）以及 CO₂RR/HER 速率数据（`Statement.lean:325–352`）。
- **`checks.strength`**：与 `v1` 一致：精确 Sabatier 上限、OER LSR 交叉与 `α = 1/2` 通量比上界的极限 `2 exp(-βδ/4)`、单循环对数通量严格凹性与单调 Tafel 斜率、双循环正曲率见证，以及 CO₂RR/HER 唯一正稳态、严格选择性上界与 `ε`-紧族。`SA-Conjecture-ElectrocatalysisGlobalLimits-v1` 在 `d3ab7113` 派生 `stale` 的唯一原因是全局 `PAPERS.md` 因无关目录新增而重生成；本套件行（`PAPERS.md:39`：51 条定理、`Electrochemistry`，及第 52 行 `appendix.tex` 链接）经独立核实准确，现从 `watched_files` 移除全局 `PAPERS.md`，并将监听扩展至 `DERIVATION.md` 与套件全部 `.tex` 源文件。
- **`boundaries`**：已披露的范围边界沿用 `v1`：基于冻结的质量作用与 Butler–Volmer 动力学模型，不含传质与双电层效应；`thm3a_co2rr_unique_positive_steady_state` 仅证稳态唯一性，未证动力学全局收敛；`thm3b_co2rr_selectivity_eps_tight` 证明 `ε`-紧性而非有限参数达到。
- **`evidence`**：一手文献：伴随论文 `Conjectures/ElectrocatalysisGlobalLimits/paper/`（`main.tex`、`appendix.tex`、`sec_intro.tex`、`sec_framework.tex`、`sec_suite1–3.tex`、`sec_implications.tex`、`sec_conclusion.tex`、`figs/fig1–3.tex`；`DERIVATION.md`；Zenodo DOI `10.5281/zenodo.25106397`）。`9708f572..d3ab7113` 间全部 23 个 `v2` 监听文件与 `formalization.yaml` 条目块差异为空。`standard_only` 公理档位由仓库 CI 在 `audited_commit`（`d3ab711339b6e37f6b96b70b94b4a8cf55a583b0`）上认证；两份 `v2` 盲审均为严格只读源码审查，未触发重构建。可复现公理复查命令：

```bash
scripts/verify_axioms.sh --profile standard_only Conjectures.ElectrocatalysisGlobalLimits.Statement \
  Conjectures.ElectrocatalysisGlobalLimits.Statement.c0_exp_weighted_jensen Conjectures.ElectrocatalysisGlobalLimits.Statement.c0_exp_weighted_jensen_eq_iff Conjectures.ElectrocatalysisGlobalLimits.Statement.c1_unicyclic_steady_exists_unique \
  Conjectures.ElectrocatalysisGlobalLimits.Statement.c2_christiansenTerm_eq_exp Conjectures.ElectrocatalysisGlobalLimits.Statement.c2_flux_eq_exp_ratio Conjectures.ElectrocatalysisGlobalLimits.Statement.c3_compat_oer_denom \
  Conjectures.ElectrocatalysisGlobalLimits.Statement.c3_compat_oer_netFlux Conjectures.ElectrocatalysisGlobalLimits.Statement.c3_compat_oer_flux Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1a_sabatier_global_ceiling \
  Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1a_sabatier_ceiling_eq_m1 Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1a_sabatier_ceiling_eq_iff Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1a_sabatier_single_term_ratio \
  Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1a_sabatier_single_term_ratio_bounds Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1a_het_denom_lower Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1a_het_global_ceiling \
  Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1a_het_fwd_ceiling_strict Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1b_oer_lsr_high_ceiling Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1b_oer_lsr_low_ceiling \
  Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1b_oer_lsr_crossover_iff Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1b_oer_lsr_crossover_half_iff Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1b_oer_lsr_half_ceiling \
  Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1b_oer_lsr_half_ceiling_ratio Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1b_oer_lsr_half_ceiling_ratio_tendsto Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1b_oer_lsr_three_term_doubling \
  Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1b_oer_lsr_single_term_gt_two_iff Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1b_oer_lsr_centered_single_term_gt_two Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2a_hasDerivAt_neg_log_denom \
  Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2a_hasDerivAt_log_flux Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2a_alphaTilde_mem_Icc_of_bounds Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2a_alphaTilde_envelope_unit_n \
  Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2a_log_flux_deriv_pos_of_nonneg Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2b_hasDerivAt_alphaTilde Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2b_slopeVar_eq_zero_iff \
  Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2b_slopeVar_pos_iff Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2b_log_flux_second_deriv_eq Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2b_log_flux_second_deriv_neg \
  Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2b_tafelSlope_lt_of_alphaApp_pos Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2b_tafelSlope_strictMonoOn Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2b_alphaTilde_deriv_popoviciu_bounds \
  Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2b_alphaTilde_deriv_popoviciu_unit_n Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2c_parallel_log_sum_second_deriv_identity Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2c_parallel_two_cycle_positive_curvature_witness \
  Conjectures.ElectrocatalysisGlobalLimits.Statement.thm3a_co2rrVF_sum_eq_zero Conjectures.ElectrocatalysisGlobalLimits.Statement.thm3a_co2rr_unique_positive_steady_state Conjectures.ElectrocatalysisGlobalLimits.Statement.thm3b_co2rr_selectivity_upper_bound \
  Conjectures.ElectrocatalysisGlobalLimits.Statement.thm3b_co2rr_carbon_selectivity_bound Conjectures.ElectrocatalysisGlobalLimits.Statement.thm3b_co2rr_selectivity_eps_tight Conjectures.ElectrocatalysisGlobalLimits.Statement.thm3c_co2rr_gammaNL_mem \
  Conjectures.ElectrocatalysisGlobalLimits.Statement.thm3c_co2rr_her_log_deriv_bounds Conjectures.ElectrocatalysisGlobalLimits.Statement.thm3c_co2rr_elasticity_identity Conjectures.ElectrocatalysisGlobalLimits.Statement.thm3c_co2rr_selectivity_sensitivity_envelope
```

### SA-Conjecture-LowerEndotacticPersistence-v2

```yaml
record_id: SA-Conjecture-LowerEndotacticPersistence-v2
audit_kind: catalog_entry
entry_id: Conjecture-LowerEndotacticPersistence
module: Conjectures/LowerEndotacticPersistence
watched_files:
  - Conjectures/LowerEndotacticPersistence/Defs.lean
  - Conjectures/LowerEndotacticPersistence/LowerEndotactic.lean
  - Conjectures/LowerEndotacticPersistence/CaratheodoryMono.lean
  - Conjectures/LowerEndotacticPersistence/Main.lean
  - Conjectures/LowerEndotacticPersistence/OneSidedBarrier.lean
  - Conjectures/LowerEndotacticPersistence/GMASRegime2A.lean
  - Conjectures/LowerEndotacticPersistence/Examples/BlowUp3D.lean
  - vendor/openai-math-persistence/lean/GAC/Persistence/Model/Network.lean
  - Conjectures/LowerEndotacticPersistence/DERIVATION.md
  - Conjectures/LowerEndotacticPersistence/paper/main.tex
  - lake-manifest.json
  - lean-toolchain
audited_commit: d3ab711339b6e37f6b96b70b94b4a8cf55a583b0
scope: full_registered_decls
derived_status: current
supersedes: SA-Conjecture-LowerEndotacticPersistence-v1
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_2_astra: verified_faithful
verdict: verified_faithful
audited_declarations_count: 14
audited_declarations:
  - LowerEndotacticPersistence.isLowerEndotactic_iff_witness
  - LowerEndotacticPersistence.exists_single_strict_witness_of_lowerEndotactic
  - LowerEndotacticPersistence.caratheodory_affineMinimum_monotoneOn
  - LowerEndotacticPersistence.uniform_persistence_of_lowerEndotactic_caratheodory
  - LowerEndotacticPersistence.liminf_pos_of_lowerEndotactic_caratheodory
  - LowerEndotacticPersistence.bounded_persistent_of_lowerEndotactic
  - LowerEndotacticPersistence.blowup3D_isLowerEndotactic
  - LowerEndotacticPersistence.blowup3D_not_ordinaryEndotactic
  - LowerEndotacticPersistence.blowup3D_not_weaklyReversible
  - LowerEndotacticPersistence.blowup3D_no_global_positive_solution_from_blowup_seed
  - LowerEndotacticPersistence.blowup3D_has_bounded_solution_and_persistent
  - LowerEndotacticPersistence.gmas_regime2A_linkage_persistence
  - LowerEndotacticPersistence.gmas_regime2A_global_persistence
  - LowerEndotacticPersistence.gmas_regime2A_3D_example
```

- **`checks.symbol`**：`LowerEndotactic`、`CaratheodoryMono`、`Main`、`Examples/BlowUp3D` 与 `GMASRegime2A` 中的全部 14 条已登记 FQN 均唯一解析到公开定理，零 `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`。全部 12 个 `v2` 监听文件（7 个套件 Lean 文件、vendored `vendor/openai-math-persistence/lean/GAC/Persistence/Model/Network.lean`、`DERIVATION.md`、`paper/main.tex`、`lake-manifest.json`、`lean-toolchain`）及 `formalization.yaml` 条目块在 `9708f572..d3ab7113` 间逐字节不变。
- **`checks.premises`**：与 `v1` 一致：`Main.lean:7–23` 在任意正维度 `d > 0`、下内向实复合物网络、有界正速率区间、一致上界 `M` 与初值下界 `δ₀` 上量化，且一致持久性常数 `ε` 严格先于 `(κ, x₀, x)` 选定；`Main.lean:58–66` 在整数复合物网络特化中显式写出全局前向存在性、正性与一致有界性。
- **`checks.strength`**：与 `v1` 一致（双方独立审稿人均维持 `verified_faithful`）：量词顺序、三维爆破二分（`Examples/BlowUp3D.lean` 5 条定理）与 GMAS Regime 2A 持久性（`GMASRegime2A.lean` 3 条定理）与 `paper/main.tex` 及 `PAPERS.md:40`（14 条 `Kinetics` 声明、有界正轨线）完全忠实一致。`SA-Conjecture-LowerEndotacticPersistence-v1` 在 `d3ab7113` 派生 `stale` 的唯一原因是全局 `PAPERS.md` 因无关目录新增而重生成；现依常设套件局部监听政策从 `watched_files` 移除全局 `PAPERS.md` 并纳入 `DERIVATION.md`。
- **`boundaries`**：正性、全局前向存在性与先验轨线上界 `M` 为显式输入前提（由 `Examples/BlowUp3D.lean:138` 的三维爆破反例 `blowup3D_no_global_positive_solution_from_blowup_seed` 与第 195 行有界持久见证共同印证）；GMAS Regime 2A（`GMASRegime2A.lean:266, 294`）是显式限定的连通类与动力学阶子类。
- **`evidence`**：一手文献：伴随论文 `Conjectures/LowerEndotacticPersistence/paper/main.tex`（`tab:correspondence`、`thm:main`、`rem:quantifiers`、`thm:3dblowup`、`thm:gmas`；`DERIVATION.md`；Zenodo DOI `10.5281/zenodo.25106402`）。`9708f572..d3ab7113` 间全部 12 个 `v2` 监听文件与 `formalization.yaml` 条目块差异为空。`standard_only` 公理档位由仓库 CI 在 `audited_commit`（`d3ab711339b6e37f6b96b70b94b4a8cf55a583b0`）上认证；两份 `v2` 盲审均为严格只读源码审查，未触发重构建。可复现公理复查命令：

```bash
scripts/verify_axioms.sh --profile standard_only Conjectures.LowerEndotacticPersistence.LowerEndotactic LowerEndotacticPersistence.isLowerEndotactic_iff_witness LowerEndotacticPersistence.exists_single_strict_witness_of_lowerEndotactic
scripts/verify_axioms.sh --profile standard_only Conjectures.LowerEndotacticPersistence.CaratheodoryMono LowerEndotacticPersistence.caratheodory_affineMinimum_monotoneOn
scripts/verify_axioms.sh --profile standard_only Conjectures.LowerEndotacticPersistence.Main LowerEndotacticPersistence.uniform_persistence_of_lowerEndotactic_caratheodory LowerEndotacticPersistence.liminf_pos_of_lowerEndotactic_caratheodory LowerEndotacticPersistence.bounded_persistent_of_lowerEndotactic
scripts/verify_axioms.sh --profile standard_only Conjectures.LowerEndotacticPersistence.Examples.BlowUp3D \
  LowerEndotacticPersistence.blowup3D_isLowerEndotactic LowerEndotacticPersistence.blowup3D_not_ordinaryEndotactic LowerEndotacticPersistence.blowup3D_not_weaklyReversible \
  LowerEndotacticPersistence.blowup3D_no_global_positive_solution_from_blowup_seed LowerEndotacticPersistence.blowup3D_has_bounded_solution_and_persistent
scripts/verify_axioms.sh --profile standard_only Conjectures.LowerEndotacticPersistence.GMASRegime2A LowerEndotacticPersistence.gmas_regime2A_linkage_persistence LowerEndotacticPersistence.gmas_regime2A_global_persistence LowerEndotacticPersistence.gmas_regime2A_3D_example
```

### SA-Conjecture-PerdewSun-ExactExchangeBound-v2

```yaml
record_id: SA-Conjecture-PerdewSun-ExactExchangeBound-v2
audit_kind: catalog_entry
entry_id: Conjecture-PerdewSun-ExactExchangeBound
module: Conjectures/PerdewSunFx
watched_files:
  - Conjectures/PerdewSunFx/Core/BallFourier.lean
  - Conjectures/PerdewSunFx/Core/BoxWindows.lean
  - Conjectures/PerdewSunFx/Core/CertChecks0.lean
  - Conjectures/PerdewSunFx/Core/CertChecks1.lean
  - Conjectures/PerdewSunFx/Core/CertChecks2.lean
  - Conjectures/PerdewSunFx/Core/CertChecks3.lean
  - Conjectures/PerdewSunFx/Core/CertData.lean
  - Conjectures/PerdewSunFx/Core/CertReflect.lean
  - Conjectures/PerdewSunFx/Core/Certificate.lean
  - Conjectures/PerdewSunFx/Core/Cover.lean
  - Conjectures/PerdewSunFx/Core/CoverRadial.lean
  - Conjectures/PerdewSunFx/Core/ExchangeEnvelope.lean
  - Conjectures/PerdewSunFx/Core/RadialKnots.lean
  - Conjectures/PerdewSunFx/Core/RaySoundness.lean
  - Conjectures/PerdewSunFx/Core/ScaleLocalizedBochner.lean
  - Conjectures/PerdewSunFx/Core/SincSlater.lean
  - Conjectures/PerdewSunFx/Core/SincTaylor.lean
  - Conjectures/PerdewSunFx/Core/SinePolynomial.lean
  - Conjectures/PerdewSunFx/Core/SineSoundness.lean
  - Conjectures/PerdewSunFx/Core/SlaterExchange.lean
  - Conjectures/PerdewSunFx/Core/SlaterSpectral.lean
  - Conjectures/PerdewSunFx/Core/StepWindows.lean
  - Conjectures/PerdewSunFx/Main.lean
  - Conjectures/PerdewSunFx/N2/AngularConstants.lean
  - Conjectures/PerdewSunFx/N2/BallRadialPartition.lean
  - Conjectures/PerdewSunFx/N2/BinaryShell.lean
  - Conjectures/PerdewSunFx/N2/ConvexSlack.lean
  - Conjectures/PerdewSunFx/N2/DipoleEstimate.lean
  - Conjectures/PerdewSunFx/N2/LogKernel.lean
  - Conjectures/PerdewSunFx/N2/LogKernelLp.lean
  - Conjectures/PerdewSunFx/N2/LogMoments.lean
  - Conjectures/PerdewSunFx/N2/Median.lean
  - Conjectures/PerdewSunFx/N2/MonopoleTransfer.lean
  - Conjectures/PerdewSunFx/N2/Multipoles.lean
  - Conjectures/PerdewSunFx/N2/Newton.lean
  - Conjectures/PerdewSunFx/N2/RadialN2Bound.lean
  - Conjectures/PerdewSunFx/N2/ShellKernels.lean
  - Conjectures/PerdewSunFx/N2/SlackCurvature.lean
  - Conjectures/PerdewSunFx/N2Bridge/AffineResidual.lean
  - Conjectures/PerdewSunFx/N2Bridge/AngularMoments.lean
  - Conjectures/PerdewSunFx/N2Bridge/DipoleOperator.lean
  - Conjectures/PerdewSunFx/N2Bridge/DipoleProjection.lean
  - Conjectures/PerdewSunFx/N2Bridge/LogRadius.lean
  - Conjectures/PerdewSunFx/N2Bridge/NewtonShell.lean
  - Conjectures/PerdewSunFx/N2Bridge/PairCoordinates.lean
  - Conjectures/PerdewSunFx/N2Bridge/PolarTransport.lean
  - Conjectures/PerdewSunFx/N2Bridge/RadialCoulomb.lean
  - Conjectures/PerdewSunFx/N2Bridge/RadialSlaterN2.lean
  - Conjectures/PerdewSunFx/N2Bridge/RadialVolume.lean
  - Conjectures/PerdewSunFx/N2Bridge/ShellForm.lean
  - Conjectures/PerdewSunFx/N2Bridge/ShellL2.lean
  - Conjectures/PerdewSunFx/N2Bridge/SlaterShellData.lean
  - Conjectures/PerdewSunFx/N2Bridge/SlaterShellEnergy.lean
  - Conjectures/PerdewSunFx/N2Bridge/SphereMeasure.lean
  - Conjectures/PerdewSunFx/N2Bridge/SphereProjection.lean
  - Conjectures/PerdewSunFx/N2Bridge/VectorShell.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120Axis.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120Collect.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120Cover.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChecks.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk0.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk1.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk10.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk100.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk101.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk102.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk103.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk104.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk105.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk106.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk107.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk108.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk109.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk11.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk110.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk111.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk112.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk113.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk114.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk115.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk116.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk117.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk118.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk119.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk12.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk120.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk121.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk122.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk123.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk124.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk125.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk126.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk127.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk128.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk129.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk13.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk130.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk131.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk132.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk133.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk134.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk135.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk136.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk137.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk138.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk139.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk14.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk140.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk141.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk142.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk143.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk144.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk145.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk146.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk147.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk148.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk149.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk15.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk150.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk151.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk152.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk153.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk154.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk155.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk156.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk157.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk158.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk159.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk16.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk17.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk18.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk19.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk2.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk20.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk21.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk22.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk23.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk24.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk25.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk26.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk27.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk28.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk29.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk3.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk30.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk31.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk32.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk33.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk34.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk35.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk36.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk37.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk38.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk39.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk4.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk40.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk41.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk42.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk43.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk44.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk45.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk46.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk47.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk48.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk49.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk5.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk50.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk51.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk52.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk53.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk54.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk55.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk56.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk57.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk58.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk59.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk6.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk60.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk61.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk62.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk63.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk64.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk65.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk66.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk67.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk68.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk69.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk7.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk70.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk71.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk72.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk73.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk74.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk75.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk76.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk77.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk78.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk79.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk8.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk80.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk81.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk82.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk83.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk84.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk85.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk86.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk87.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk88.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk89.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk9.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk90.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk91.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk92.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk93.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk94.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk95.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk96.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk97.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk98.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk99.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverData0.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverData1.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverData10.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverData11.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverData12.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverData13.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverData14.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverData15.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverData2.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverData3.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverData4.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverData5.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverData6.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverData7.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverData8.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverData9.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverJoin0.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverJoin1.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverJoin10.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverJoin11.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverJoin12.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverJoin13.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverJoin14.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverJoin15.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverJoin2.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverJoin3.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverJoin4.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverJoin5.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverJoin6.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverJoin7.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverJoin8.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverJoin9.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120Curvature.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120Envelope.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120Exchange.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120Inputs.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120Joins.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120Literals.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120MainBound.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120Model.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120Packing.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120Poly190.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120Poly300.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120Poly94.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120Profiles.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120Radial.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120SampleChunk0.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120SampleChunk1.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120SampleChunk10.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120SampleChunk11.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120SampleChunk12.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120SampleChunk13.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120SampleChunk14.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120SampleChunk15.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120SampleChunk16.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120SampleChunk17.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120SampleChunk2.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120SampleChunk3.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120SampleChunk4.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120SampleChunk5.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120SampleChunk6.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120SampleChunk7.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120SampleChunk8.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120SampleChunk9.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120SampleData.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120SampleProof.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120Samples.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120Sectors.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120Tail.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120Taylor.lean
  - Conjectures/PerdewSunFx/DERIVATION.md
  - Conjectures/PerdewSunFx/README.md
  - Conjectures/PerdewSunFx/certificates/lean_sub120_cert.json
  - Conjectures/PerdewSunFx/certificates/record_cert.json
  - Conjectures/PerdewSunFx/paper/data/README.md
  - Conjectures/PerdewSunFx/paper/data/search_gaussian_states.json
  - Conjectures/PerdewSunFx/paper/data/search_spectral_droplets.json
  - Conjectures/PerdewSunFx/paper/main.bbl
  - Conjectures/PerdewSunFx/paper/main.tex
  - Conjectures/PerdewSunFx/paper/make_figures.py
  - Conjectures/PerdewSunFx/paper/refs.bib
  - lake-manifest.json
  - lean-toolchain
audited_commit: d3ab711339b6e37f6b96b70b94b4a8cf55a583b0
scope: full_registered_decls
derived_status: current
supersedes: SA-Conjecture-PerdewSun-ExactExchangeBound-v1
auditors:
  claude_opus_5_5: verified_with_caveats
  gpt_6_2_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 61
audited_declarations:
  - PerdewSunFx.Sub120.slater_exchange_bound_polarized_11159
  - PerdewSunFx.Sub120.slater_exchange_bound_unpolarized_08857
  - PerdewSunFx.Sub120.slater_exchange_enhancement_factor_11992
  - PerdewSunFx.Sub120.sub120_enhancement_factor_lt_six_fifths
  - PerdewSunFx.Sub120.slater_exchange_enhancement_factor_lt_120
  - PerdewSunFx.Sub120.sub120_bound_lt_prev_signed_bound
  - PerdewSunFx.Sub120.sub120_bound_lt_classical_neg_corr_barrier
  - PerdewSunFx.N2.sphereArea_real_univ
  - PerdewSunFx.N2.polar_preserves
  - PerdewSunFx.N2.integral_spherical_coordinates
  - PerdewSunFx.N2.integral_ball_hasDerivAt_sphere
  - PerdewSunFx.N2.measurePreserving_sphereRadius
  - PerdewSunFx.N2.measurePreserving_radius
  - PerdewSunFx.N2.radialVolume_ae_pos
  - PerdewSunFx.N2.integral_radialVolume
  - PerdewSunFx.N2.integral_norm_eq_radialVolume
  - PerdewSunFx.N2.integrable_norm_iff_radialVolume
  - PerdewSunFx.N2.integral_sphereProbability
  - PerdewSunFx.N2.integral_radialVolume_sphereProbability
  - PerdewSunFx.N2.sphereArea_integral_inner
  - PerdewSunFx.N2.sphereArea_map_inner
  - PerdewSunFx.N2.sphereProbability_integral_zonal
  - PerdewSunFx.N2.sphereLinear_mean
  - PerdewSunFx.N2.sphereLinear_second_moment
  - PerdewSunFx.N2.shellLinear_memLp_top
  - PerdewSunFx.N2.dipoleProjection_orthogonal
  - PerdewSunFx.N2.sphere_zonal_linear_moment
  - PerdewSunFx.N2.measurePreserving_shellPairPoint
  - PerdewSunFx.N2.integral_shellPairPoint
  - PerdewSunFx.N2.sphere_shell_distance
  - PerdewSunFx.N2.sphereArea_newton_shell
  - PerdewSunFx.N2.sphereArea_dipole_shell
  - PerdewSunFx.N2.sphereProbability_newton_shell
  - PerdewSunFx.N2.lintegral_radial_coulomb
  - PerdewSunFx.N2.coulombSelf_radial_eq_newtonSelf
  - PerdewSunFx.N2.finiteCoulomb_radial_iff
  - PerdewSunFx.N2.shellForm_integrable
  - PerdewSunFx.N2.shellForm_symmetric
  - PerdewSunFx.N2.shellForm_schur_add
  - PerdewSunFx.N2.unitShellKernel_L2_bound
  - PerdewSunFx.N2.sphereArea_coulomb_L2_dipole
  - PerdewSunFx.N2.unitShellKernel_continuous
  - PerdewSunFx.N2.shellForm_mean_zero_dipole_add
  - PerdewSunFx.N2.shellForm_mean_zero_dipole
  - PerdewSunFx.N2.shellForm_covariance_dipole
  - PerdewSunFx.N2.shell_affine_residual_bound
  - PerdewSunFx.N2.shellSpinIntegral_le_monopole_dipole
  - PerdewSunFx.N2.radialDipoleTerm_aestronglyMeasurable
  - PerdewSunFx.N2.radialDipoleTerm_ae_nonneg
  - PerdewSunFx.N2.radial_dipole_mass_two
  - PerdewSunFx.N2.norm_blochPoint_le_one
  - PerdewSunFx.N2.blochPoint_aestronglyMeasurable
  - PerdewSunFx.N2.norm_shellMeanBloch_le_one
  - PerdewSunFx.N2.shellMeanBloch_aestronglyMeasurable
  - PerdewSunFx.N2.radialNonradialDeficit_nonneg
  - PerdewSunFx.N2.radial_spin_balance
  - PerdewSunFx.N2.spin_radial_bound
  - PerdewSunFx.N2.oneElectronRadialCoulombBound_iff_newton
  - PerdewSunFx.N2.n2_radial_exchange_monopole_split
  - PerdewSunFx.N2.radialSlaterN2_deficit
  - PerdewSunFx.N2.radialSlaterN2_bound
```

- **`checks.symbol`**：19 个已登记模块中的全部 61 条已登记 FQN（`Sub120/Sub120MainBound` 7 条 + 18 个 `N2Bridge/*` 模块 54 条）均唯一解析到公开定理，零 `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`。整个 `Conjectures/PerdewSunFx/` 目录树（全部 290 个 Lean 文件含生成的 `Sub120` 覆盖/采样分块及全部套件 Markdown/TeX 文件）、`formalization.yaml` 条目块、`lake-manifest.json` 与 `lean-toolchain` 在 `9708f572..d3ab7113` 间逐字节不变。
- **`checks.premises`**：与 `v1` 一致：`Sub120/Sub120MainBound.lean:44–63` 以有理系数乘密度积分界定精确交换能（比值形式要求有限正分母）；`N2Bridge/RadialSlaterN2.lean:106–126` 要求径向对称总密度、有限库仑能、可积性、`C ≥ 27/25` 以及给定常数 `C` 下的单电子径向界。
- **`checks.strength`**：与 `v1` 一致：内核核验的 `Sub120` Slater 界（极化 `1.1158556`、非极化 `0.8856552`、增强因子 `2997917/2500000 = 1.1991668 < 6/5`）及经球面测度、Newton 壳层与 Bloch 向量链建立的精确双电子径向转移定理（`1/1000` 亏缺）与 `paper/main.tex` 及 `PAPERS.md:41`（61 条 `QuantumChemistry` 声明）一致。`SA-Conjecture-PerdewSun-ExactExchangeBound-v1` 在 `d3ab7113` 派生 `stale` 的唯一原因是全局 `PAPERS.md` 因无关目录新增而重生成；现从 `watched_files` 移除全局 `PAPERS.md`，并将监听扩展至 `Conjectures/PerdewSunFx/` 下全部 301 个 Git 跟踪文件（全部 290 个套件 `.lean` 文件含生成的 `Sub120` 覆盖/采样证明依赖，以及全部 11 个套件文档、论文、文献、脚本与证书/数据文件）并连同 `lake-manifest.json` 与 `lean-toolchain`（共 303 个监听文件）。
- **`boundaries`**：已披露的范围边界沿用 `v1`：未证明完整最优常数 Perdew–Sun 猜想（`C_pol = C_1`）；论文中更紧的非内核常数（`1.1094715`）与更大亏缺值（`0.01260856` 对比 Lean 的 `1/1000`）不在 61 条已登记声明范围内；`N = 2` 转移定理严格适用于满足 `C ≥ 27/25` 的径向对称总密度。另注：全部生成的 `Sub120` 覆盖/采样分块 `.lean` 文件亦已核验在 `9708f572..d3ab7113` 间逐字节不变。
- **`evidence`**：一手文献：伴随论文 `Conjectures/PerdewSunFx/paper/main.tex`（`eq:exdef`、`eq:fxdef`、`eq:ltonefive`、`eq:n2monopole`、`eq:n2transfer`、`sec:tier3`；`DERIVATION.md`；`README.md`；Zenodo DOI `10.5281/zenodo.25106406`）。`9708f572..d3ab7113` 间 `Conjectures/PerdewSunFx/` 全部 301 个跟踪文件连同 `lake-manifest.json`、`lean-toolchain`（全部 303 个 `v2` 监听文件）与 `formalization.yaml` 条目块差异为空。`standard_only` 公理档位由仓库 CI 在 `audited_commit`（`d3ab711339b6e37f6b96b70b94b4a8cf55a583b0`）上认证；两份 `v2` 盲审均为严格只读源码审查，未触发重构建。可复现公理复查命令：

```bash
scripts/verify_axioms.sh --profile standard_only Conjectures.PerdewSunFx.Sub120.Sub120MainBound \
  PerdewSunFx.Sub120.slater_exchange_bound_polarized_11159 PerdewSunFx.Sub120.slater_exchange_bound_unpolarized_08857 PerdewSunFx.Sub120.slater_exchange_enhancement_factor_11992 \
  PerdewSunFx.Sub120.sub120_enhancement_factor_lt_six_fifths PerdewSunFx.Sub120.slater_exchange_enhancement_factor_lt_120 PerdewSunFx.Sub120.sub120_bound_lt_prev_signed_bound \
  PerdewSunFx.Sub120.sub120_bound_lt_classical_neg_corr_barrier
scripts/verify_axioms.sh --profile standard_only Conjectures.PerdewSunFx.N2Bridge.SphereMeasure PerdewSunFx.N2.sphereArea_real_univ PerdewSunFx.N2.polar_preserves PerdewSunFx.N2.integral_spherical_coordinates PerdewSunFx.N2.integral_ball_hasDerivAt_sphere
scripts/verify_axioms.sh --profile standard_only Conjectures.PerdewSunFx.N2Bridge.PolarTransport PerdewSunFx.N2.measurePreserving_sphereRadius PerdewSunFx.N2.measurePreserving_radius
scripts/verify_axioms.sh --profile standard_only Conjectures.PerdewSunFx.N2Bridge.RadialVolume \
  PerdewSunFx.N2.radialVolume_ae_pos PerdewSunFx.N2.integral_radialVolume PerdewSunFx.N2.integral_norm_eq_radialVolume \
  PerdewSunFx.N2.integrable_norm_iff_radialVolume PerdewSunFx.N2.integral_sphereProbability PerdewSunFx.N2.integral_radialVolume_sphereProbability
scripts/verify_axioms.sh --profile standard_only Conjectures.PerdewSunFx.N2Bridge.SphereProjection PerdewSunFx.N2.sphereArea_integral_inner PerdewSunFx.N2.sphereArea_map_inner
scripts/verify_axioms.sh --profile standard_only Conjectures.PerdewSunFx.N2Bridge.DipoleProjection \
  PerdewSunFx.N2.sphereProbability_integral_zonal PerdewSunFx.N2.sphereLinear_mean PerdewSunFx.N2.sphereLinear_second_moment \
  PerdewSunFx.N2.shellLinear_memLp_top PerdewSunFx.N2.dipoleProjection_orthogonal
scripts/verify_axioms.sh --profile standard_only Conjectures.PerdewSunFx.N2Bridge.AngularMoments PerdewSunFx.N2.sphere_zonal_linear_moment
scripts/verify_axioms.sh --profile standard_only Conjectures.PerdewSunFx.N2Bridge.PairCoordinates PerdewSunFx.N2.measurePreserving_shellPairPoint PerdewSunFx.N2.integral_shellPairPoint
scripts/verify_axioms.sh --profile standard_only Conjectures.PerdewSunFx.N2Bridge.NewtonShell PerdewSunFx.N2.sphere_shell_distance PerdewSunFx.N2.sphereArea_newton_shell PerdewSunFx.N2.sphereArea_dipole_shell
scripts/verify_axioms.sh --profile standard_only Conjectures.PerdewSunFx.N2Bridge.RadialCoulomb PerdewSunFx.N2.sphereProbability_newton_shell PerdewSunFx.N2.lintegral_radial_coulomb PerdewSunFx.N2.coulombSelf_radial_eq_newtonSelf PerdewSunFx.N2.finiteCoulomb_radial_iff
scripts/verify_axioms.sh --profile standard_only Conjectures.PerdewSunFx.N2Bridge.ShellForm PerdewSunFx.N2.shellForm_integrable PerdewSunFx.N2.shellForm_symmetric PerdewSunFx.N2.shellForm_schur_add
scripts/verify_axioms.sh --profile standard_only Conjectures.PerdewSunFx.N2Bridge.ShellL2 PerdewSunFx.N2.unitShellKernel_L2_bound PerdewSunFx.N2.sphereArea_coulomb_L2_dipole
scripts/verify_axioms.sh --profile standard_only Conjectures.PerdewSunFx.N2Bridge.DipoleOperator PerdewSunFx.N2.unitShellKernel_continuous PerdewSunFx.N2.shellForm_mean_zero_dipole_add PerdewSunFx.N2.shellForm_mean_zero_dipole PerdewSunFx.N2.shellForm_covariance_dipole
scripts/verify_axioms.sh --profile standard_only Conjectures.PerdewSunFx.N2Bridge.AffineResidual PerdewSunFx.N2.shell_affine_residual_bound
scripts/verify_axioms.sh --profile standard_only Conjectures.PerdewSunFx.N2Bridge.VectorShell PerdewSunFx.N2.shellSpinIntegral_le_monopole_dipole
scripts/verify_axioms.sh --profile standard_only Conjectures.PerdewSunFx.N2Bridge.LogRadius PerdewSunFx.N2.radialDipoleTerm_aestronglyMeasurable PerdewSunFx.N2.radialDipoleTerm_ae_nonneg PerdewSunFx.N2.radial_dipole_mass_two
scripts/verify_axioms.sh --profile standard_only Conjectures.PerdewSunFx.N2Bridge.SlaterShellData \
  PerdewSunFx.N2.norm_blochPoint_le_one PerdewSunFx.N2.blochPoint_aestronglyMeasurable PerdewSunFx.N2.norm_shellMeanBloch_le_one \
  PerdewSunFx.N2.shellMeanBloch_aestronglyMeasurable PerdewSunFx.N2.radialNonradialDeficit_nonneg PerdewSunFx.N2.radial_spin_balance
scripts/verify_axioms.sh --profile standard_only Conjectures.PerdewSunFx.N2Bridge.SlaterShellEnergy PerdewSunFx.N2.spin_radial_bound
scripts/verify_axioms.sh --profile standard_only Conjectures.PerdewSunFx.N2Bridge.RadialSlaterN2 PerdewSunFx.N2.oneElectronRadialCoulombBound_iff_newton PerdewSunFx.N2.n2_radial_exchange_monopole_split PerdewSunFx.N2.radialSlaterN2_deficit PerdewSunFx.N2.radialSlaterN2_bound
```

### SA-M4-W16-TransitionStateTheory-v2

```yaml
record_id: SA-M4-W16-TransitionStateTheory-v2
audit_kind: catalog_entry
entry_id: M4-W16-TransitionStateTheory
module: ChemPaperLib/Kinetics/TransitionStateTheory.lean
watched_files:
  - ChemPaperLib/Kinetics/TransitionStateTheory.lean
  - ChemPaperLib/Foundations/Premises.lean
  - ChemPaperLib/Kinetics/CollisionTheory.lean
  - lake-manifest.json
  - lean-toolchain
audited_commit: d3ab711339b6e37f6b96b70b94b4a8cf55a583b0
scope: full_registered_decls
derived_status: current
supersedes: SA-M4-W16-TransitionStateTheory-v1
auditors:
  claude_opus_5_5: verified_with_caveats
  gpt_6_2_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 15
audited_declarations:
  - ChemPaperLib.Kinetics.TransitionStateTheory.normalFlux_eq
  - ChemPaperLib.Kinetics.TransitionStateTheory.surfaceRate_eq_partition
  - ChemPaperLib.Kinetics.TransitionStateTheory.partitionRate_unit_condition
  - ChemPaperLib.Kinetics.TransitionStateTheory.surfaceRate_eq_eyring
  - ChemPaperLib.Kinetics.TransitionStateTheory.activationGibbs_decomposition
  - ChemPaperLib.Kinetics.TransitionStateTheory.eyringPlot_affine_iff
  - ChemPaperLib.Kinetics.TransitionStateTheory.eyringPlot_hasDerivAt
  - ChemPaperLib.Kinetics.TransitionStateTheory.activationEntropy_from_intercept
  - ChemPaperLib.Kinetics.TransitionStateTheory.transmission_entropy_counterexample
  - ChemPaperLib.Kinetics.TransitionStateTheory.variableBarrier_nonaffine
  - ChemPaperLib.Kinetics.TransitionStateTheory.apparentActivationEnergy_eq
  - ChemPaperLib.Kinetics.TransitionStateTheory.collisionRate_eq_iff
  - ChemPaperLib.Kinetics.TransitionStateTheory.microscopicReversibility
  - ChemPaperLib.Kinetics.TransitionStateTheory.detailedBalance_iff
  - ChemPaperLib.Kinetics.TransitionStateTheory.modelAssumptions_nonempty
```

- **`checks.symbol`**：`ChemPaperLib.Kinetics.TransitionStateTheory` 中的全部 15 条已登记 FQN（`normalFlux_eq` 至 `modelAssumptions_nonempty`）均唯一解析到公开定理，零 `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`。在 `620b4b4b..d3ab7113` 间，`TransitionStateTheory.lean`、`Foundations/Premises.lean`、`lake-manifest.json`、`lean-toolchain` 及 `formalization.yaml` 中的 `M4-W16-TransitionStateTheory` 条目均逐字节不变。
- **`checks.premises`**：与 `v1` 一致：`TransitionStateTheory.ModelAssumptions`（第 58 行，`extends ThermalState, BoltzmannConstant`）封装热学/配分函数正性与显式 `quasiEquilibrium`；`activationGibbs_decomposition` 以配分函数指数分解为显式前提；Eyring 切线与截距定理需 `HasDerivAt G (-S) x⁻¹`；`detailedBalance_iff` 需共享正前因子、`0 < T` 与 `0 < a`；`modelAssumptions_nonempty` 见证 `κ = 1/2`。
- **`checks.strength`**：复审确认维持 `v1` 结论（`verified_with_caveats`），唯一发生变动的监听依赖文件（`ChemPaperLib/Kinetics/CollisionTheory.lean`，PR #69 中 +13/-5 行）对本条目零语义影响：`CollisionTheory.lean` 新增 `import ChemPaperLib.Foundations.Premises` 与结构化 `## ModelAssumptions` 文档小节，将 `structure CollisionTheory.ModelAssumptions` 重构为 `extends Foundations.Premises.PositiveTemperature`（从 `Premises.lean:15` 继承 `T : ℝ` 与 `T_pos : 0 < T` 替代本地声明），并将 `CollisionTheory.modelAssumptions_nonempty` 更新为具名字段构造。该改动属于未登记依赖结构体的保持行为不变的共享前提重构；`TransitionStateTheory.lean` 保持自身独立的 `ModelAssumptions` 未变，且 `collisionRate_eq_iff`（`TransitionStateTheory.lean:238–249`）仅调用未受改动的标量函数与标量引理（`thresholdRateCoefficient`、`rateCoefficient`、`meanRelativeSpeed_eq_closedForm`、`reactionProbability_eq`）。`v1` 的全部科学结论与限制说明（`modelAssumptions_bridge` 公开但未登记、精确配分速率等式仅在 `κ = 1` 成立、`activationGibbs_decomposition` 预设指数分解）完整沿用。
- **`boundaries`**：已披露的范围边界沿用 `v1`：经典可分离反应坐标配标量透射系数 `κ ∈ [0, 1]`（不含量子隧穿、超越标量 `κ` 的动力学回穿及 `E_a = ΔH‡ + R T` 中的标准态体积修正）；`κ = 0` 不在对数 Eyring 图解释范围内；`modelAssumptions_bridge`（第 293 行）在源码公开但未登记；`CollisionTheory.ModelAssumptions` 构造子布局变化仅影响其自身调用方，不影响 `TransitionStateTheory` 中的标量 `CollisionTheory` 调用。
- **`evidence`**：一手文献：Eyring, *J. Chem. Phys.* 3 (1935) 107–115；Laidler & King, *J. Phys. Chem.* 87 (1983) 2657–2664。`620b4b4b..d3ab7113` 间五个监听文件的差异仅涉及 `ChemPaperLib/Kinetics/CollisionTheory.lean`（PR #69 保持行为不变的 `extends PositiveTemperature` 重构与文档串）。`standard_only` 公理档位由仓库 CI 在 `audited_commit`（`d3ab711339b6e37f6b96b70b94b4a8cf55a583b0`）上认证；两份 `v2` 盲审均为严格只读源码审查，未触发重构建。可复现公理复查命令：

```bash
scripts/verify_axioms.sh --profile standard_only ChemPaperLib.Kinetics.TransitionStateTheory \
  ChemPaperLib.Kinetics.TransitionStateTheory.normalFlux_eq ChemPaperLib.Kinetics.TransitionStateTheory.surfaceRate_eq_partition ChemPaperLib.Kinetics.TransitionStateTheory.partitionRate_unit_condition \
  ChemPaperLib.Kinetics.TransitionStateTheory.surfaceRate_eq_eyring ChemPaperLib.Kinetics.TransitionStateTheory.activationGibbs_decomposition ChemPaperLib.Kinetics.TransitionStateTheory.eyringPlot_affine_iff \
  ChemPaperLib.Kinetics.TransitionStateTheory.eyringPlot_hasDerivAt ChemPaperLib.Kinetics.TransitionStateTheory.activationEntropy_from_intercept ChemPaperLib.Kinetics.TransitionStateTheory.transmission_entropy_counterexample \
  ChemPaperLib.Kinetics.TransitionStateTheory.variableBarrier_nonaffine ChemPaperLib.Kinetics.TransitionStateTheory.apparentActivationEnergy_eq ChemPaperLib.Kinetics.TransitionStateTheory.collisionRate_eq_iff \
  ChemPaperLib.Kinetics.TransitionStateTheory.microscopicReversibility ChemPaperLib.Kinetics.TransitionStateTheory.detailedBalance_iff ChemPaperLib.Kinetics.TransitionStateTheory.modelAssumptions_nonempty
```

## 基础设施模块审计记录（`audit_kind: infrastructure_module`）

基础设施模块为未登记为目录条目的基础依赖（`entry_id: null`）。对其审计用于补齐前提链完整性，**绝不计入** 39 条 `proved` 覆盖率的分子或分母。

### SA-INFRA-Premises-v1

```yaml
record_id: SA-INFRA-Premises-v1
audit_kind: infrastructure_module
entry_id: null
module: ChemPaperLib/Foundations/Premises.lean
watched_files:
  - ChemPaperLib/Foundations/Premises.lean
  - ChemPaperLib/Foundations/Units.lean
audited_commit: 9708f5725fdf3bb79ce22c5a1eb7e00e973fd4da
scope: full_registered_decls
derived_status: current
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_2_astra: verified_faithful
verdict: verified_faithful
audited_declarations_count: 12
audited_declarations:
  - ChemPaperLib.Foundations.Premises.PositiveTemperature
  - ChemPaperLib.Foundations.Premises.GasConstant
  - ChemPaperLib.Foundations.Premises.BoltzmannConstant
  - ChemPaperLib.Foundations.Premises.FaradayConstant
  - ChemPaperLib.Foundations.Premises.PlanckConstant
  - ChemPaperLib.Foundations.Premises.ThermalState
  - ChemPaperLib.Foundations.Premises.positiveTemperature_nonempty
  - ChemPaperLib.Foundations.Premises.gasConstant_nonempty
  - ChemPaperLib.Foundations.Premises.boltzmannConstant_nonempty
  - ChemPaperLib.Foundations.Premises.faradayConstant_nonempty
  - ChemPaperLib.Foundations.Premises.planckConstant_nonempty
  - ChemPaperLib.Foundations.Premises.thermalState_nonempty
```

- **`checks.symbol`**：6 个纯符号正性结构体（`PositiveTemperature`、`GasConstant`、`BoltzmannConstant`、`FaradayConstant`、`PlanckConstant`、`ThermalState`）与 6 条显式 `Nonempty` 见证（以 `1` 与 `zero_lt_one` 构造）。对应具名 SI 物理量而不固化 CODATA 数值。
- **`checks.premises`**：不引入任何 `axiom`、类型类或 `@[simp]` 引理；每个基础记录仅将实数标量与严格正性绑定，并显式见证非空。去掉正性（如 `T_pos` 或 `R_pos`）即允许 `T = 0` 或 `R = 0`，破坏下游逆温与 `RT > 0` 前提。
- **`checks.strength`**：无无量纲有效窗口，仅施加精确正性，使下游定理保持标度无关。不施加 SI 数值或常数间恒等式（`R = N_A k_B`、`F = N_A e`）。
- **`boundaries`**：字段为无量纲实数标量（带量纲常数位于 `ChemPaperLib/Foundations/Units.lean`）；单位值见证仅证可满足性。除上述 12 条源码顶层声明外，Lean 在 `ChemPaperLib.Foundations.Premises` 命名空间下另生成 96 条编译器支持声明（构造子、投影、消去子、单射性与 `sizeOf` 辅助项），不含独立数学内容。本记录严格排除在 39 条 `proved` 覆盖率分子与分母之外。
- **`evidence`**：一手文献：BIPM, *SI Brochure*, 第 9 版 (2019), §2.2 与表 1；IUPAC Green Book, 第 3 版 (2007), 第 2 章。由于 `ChemPaperLib/Foundations/Premises.lean` 为未登记的基础设施模块，`scripts/check_repo.py` 在 CI 中未对其调用独立的 `verify_axioms.sh` 核验组（尽管其声明被多个已登记模块导入）。`audited_commit`（`9708f5725fdf3bb79ce22c5a1eb7e00e973fd4da`）上的直接公理证据来自首批 GPT-6.2-Astra 审计期间执行的只读 `lean --stdin` `#print axioms` 查询（覆盖 6 条见证定理）与 `Lean.collectAxioms` 扫描（覆盖 `ChemPaperLib.Foundations.Premises` 命名空间全部 108 个常量，退出码 `0`，公理并集为 `{propext, Classical.choice, Quot.sound}`）；官方 `scripts/verify_axioms.sh` 未在只读检出中重跑。可复现检查命令：

```bash
scripts/verify_axioms.sh --profile standard_only ChemPaperLib.Foundations.Premises \
  ChemPaperLib.Foundations.Premises.positiveTemperature_nonempty \
  ChemPaperLib.Foundations.Premises.gasConstant_nonempty \
  ChemPaperLib.Foundations.Premises.boltzmannConstant_nonempty \
  ChemPaperLib.Foundations.Premises.faradayConstant_nonempty \
  ChemPaperLib.Foundations.Premises.planckConstant_nonempty \
  ChemPaperLib.Foundations.Premises.thermalState_nonempty
scripts/verify_axioms.sh --check-statement ChemPaperLib.Foundations.Premises \
  ChemPaperLib.Foundations.Premises.PositiveTemperature \
  ChemPaperLib.Foundations.Premises.GasConstant \
  ChemPaperLib.Foundations.Premises.BoltzmannConstant \
  ChemPaperLib.Foundations.Premises.FaradayConstant \
  ChemPaperLib.Foundations.Premises.PlanckConstant \
  ChemPaperLib.Foundations.Premises.ThermalState
```
