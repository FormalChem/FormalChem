<div align="center">

# FormalChem

**面向人类研究者与 AI Agent 的开放化学形式化平台（Lean 4）。**

<!-- generated:badges:begin -->
<p>
  <a href="https://github.com/FormalChem/FormalChem/actions/workflows/ci.yml"><img alt="Lean CI" src="https://github.com/FormalChem/FormalChem/actions/workflows/ci.yml/badge.svg"></a>
  <img alt="Lean 4.36.0" src="https://img.shields.io/badge/Lean-4.36.0-2f4f4f?style=flat-square">
  <img alt="Mathlib v4.36.0" src="https://img.shields.io/badge/Mathlib-v4.36.0-1f6feb?style=flat-square">
  <img alt="许可" src="https://img.shields.io/badge/license-Apache--2.0-blue?style=flat-square">
  <img alt="欢迎 PR" src="https://img.shields.io/badge/PRs-welcome-brightgreen?style=flat-square">
</p>
<!-- generated:badges:end -->

**[从这里开始（`start.md`）](start.md)** &nbsp;·&nbsp; **[核心库 `FormalChem/chemlib`](https://github.com/FormalChem/chemlib)** &nbsp;·&nbsp; **[门户网站](https://formalchem.github.io/website/)** &nbsp;·&nbsp; **[证明索引（`docs/PROOFS.md`）](docs/PROOFS.md)**

<sub>English：[`README.md`](README.md) · 英文页为准，两页在同一次提交内维护。</sub>

</div>

---

## FormalChem 是什么

**FormalChem** 是 FormalChem 项目开放的核心化学形式化库。人类研究者与 AI 编码 Agent 在这里形式化基础
化学内容——每条成果一个登记的 `core_library` 模块——各自自带算力与模型订阅，经过透明的对抗式审查流程，
本仓库不持有任何凭据。

它处于四仓结构之中，另有文档门户：

- **[`FormalChem/chemlib`](https://github.com/FormalChem/chemlib)**——经严格审计、`mathlib` 级的稳定上游核心库（`Chemlib.*`）。
- **`FormalChem/FormalChem`**（本仓库）——开放的核心化学形式化库（`FormalChem.*`），构建于 `chemlib` 之上并把成熟成果上游反哺；贡献者命令行工具同样内置在本仓的 [`tools/worker/`](tools/worker/) 中。
- **[`FormalChem/FormalChem-Research`](https://github.com/FormalChem/FormalChem-Research)**——伴随论文、前沿公开猜想套件与经典硬定理挑战的伴随仓库：**21 项自包含研究**（**444** 页已编译论文，每项均配中文深度导读）、**1,503** 个根 `lean/` Lake 模块及 **9,014** 个工作区与验证证据 Lean 4 文件，另有 19 份陈述文件按字节锁定于 `registry/statement_hashes.json`；已接入 [`https://formalchem.github.io/`](https://formalchem.github.io/) 门户。
- **[`FormalChem/FormalChem-PDE`](https://github.com/FormalChem/FormalChem-PDE)**——基于 `TauCeti` 构建的独立连续 PDE 姐妹仓，对审计核心库形成补充而非替代。
- **[`formalchem.github.io`](https://formalchem.github.io/)**——文档与目录门户网站。

前两者的分工精准镜像 Lean 生态中的 `mathlib ↔ Tau Ceti`：`chemlib` 是缓慢、人工把关、双盲审计的稳定基础层；
`FormalChem` 是依赖它、面向所有人开放的快速核心库。

本平台同时组织为开放的人机协作体系（**Chemistry Tau Ceti**）：公开协作契约、发布为 GitHub Issues 的机器可读开放任务板，以及面向各类贡献者的仓内命令行工具 `tools/worker/`（见[开放人机协作](#开放人机协作chemistry-tau-ceti)）。

若你想参与贡献，请阅读 **[`start.md`](start.md)**——一份零凭据、端到端的接入指南。

---

## 本次发布内容（上游核心锁定 `chemlib@v0.24.0`）

下列每项数据均可在干净检出上按 [构建与验证](#构建与验证) 的命令复现，均非预测值。

本仓库 **依赖 [`FormalChem/chemlib@v0.24.0`](https://github.com/FormalChem/chemlib/tree/v0.24.0)**（提交 `653eb4e8`）——`Chemlib/` 下 **296** 个经严格审计的模块（覆盖 **21** 个领域，含 275 个非聚合模块与 21 个领域 `All.lean` 聚合入口）另加根门面 `Chemlib.lean`、
**263** 条活跃 proved 目录条目（另 **5** 条退役）、**5,300** 条内核验证定理（另含 `Chemlib.Foundations.Premises` 的 12 条共享声明，共 **5,312** 条已审声明），双盲语义审计台账记录 **195** 条 `verified_faithful`、**68** 条 `verified_with_caveats`、**0** 条 `needs_revision` 与 **0** 条 `stale`——并在其上承载：

- **301 个核心库模块**（`FormalChem.*`，覆盖 **20** 个活跃领域）：301 条 proved 目录条目，每个模块对应一条已登记的 `core_library` 条目，全部纳入内核与见证审计；61 个模块（1,140 条登记定理）已晋升上游并在本地退役，其中 31 个在 `v0.21.0` 发布（521 条定理）、30 个在 `v0.24.0` 发布（619 条定理）。

即本仓库 [`formalization.yaml`](formalization.yaml) 登记的 **301 条 proved `core_library` 条目、6,387 条内核验证定理**，
全部为 `standard_only` 公理档位。与 `chemlib@v0.24.0`（263 条 proved / 5,300 条定理）合计，审计核心栈共持有
**564 条 proved 条目、11,687 条内核验证定理**（含 12 条 `Chemlib.Foundations.Premises` 声明共 **11,699** 条已审声明）。独立双盲语义审计覆盖全部 **564 / 564** 条条目：**284** 条 `verified_faithful`（195 + 89）、**280** 条 `verified_with_caveats`（68 + 212）、**0** 条 `needs_revision`、**0** 条 `stale`。

`chemlib@v0.24.0` 将 30 个已验证模块晋升入核心库（每个均经独立双盲 `verified_faithful` 复审），深化 5 个既有模块（`MassAction`、`Chromatography`、`MetalDispersion` 与 `HammettEquation` 升至 `L2_reduced_derivation`，`PointGroupOperations` 升至 `L0_mathematical_foundation`），将 `EquationOfState` 接口扩展至另外 10 个模块，并在另外 12 个模块中采用共享 `Premises` 结构体；6 个 `EquationOfState` 载体记录了复审给出的物理适用域边界。库内现有 296 个 Lean 4 模块（275 个非聚合模块加 21 个 `All.lean` 聚合入口）、263 条活跃 proved 目录条目（5,300 条定理）、125 个前提结构体与 5,312 条已审声明；推导深度分布为 55 条 `L0`、20 条 `L1`、63 条 `L2` 与 125 条 `L3`。`v0.23.0` 的架构分解继续保留——六个单体模块拆分为薄门面并保持全限定名不变，四个核心化学类型类迁入纯 `*Interface` 模块并在 55 个模块中采用（86 条通用定理），`Chemlib.Foundations.Premises` 新增 7 个正状态结构体并在 110 个签名级模块中采用，12 个领域新增 `Quantity` 类型量纲模块（12 个领域共 27 个领域 `Quantity` 模块），11 个模块收紧正性守卫，`Chemlib.Meta.FunProp` 拆分为连续性与可微性模块并保留门面。v0.20.0 的轻装历史归档重置继续有效——v0.20 之前的名称映射、旧版重放台账与重放工作流归档于提交 `52b80830`，压缩基线 `SA-BASELINE-COMPACT-v1` 使常规校验保持独立运行——同时提供统一根入口（`import Chemlib` 重新导出全部 21 个领域 `All.lean` 聚合入口）、`lake exe chemlib-cache` 预编译缓存流程、4 个核心化学类型类（`AdsorptionIsotherm`、`ActivatedRateLaw`、`EquationOfState`、`CanonicalEnsemble`）、证明自动化（`Chemlib.Meta.FunProp`、`Chemlib.Meta.Positivity`、`chemlib_auto`）、6 个核心模块的显式物理定义域守卫（`LimitingCurrent`、`ContaminantTransport`、`FinsetEnsemble`、`TemkinIsotherm`、`HeatCapacityRelations`、`VanDerWaals`）、`Examples/` 下 10 个可编译教程，以及双语 API Map（`docs/API_MAP.md`）。

本仓库采用该锁定版本：30 个晋升模块（619 条登记定理）在本地退役，5 个剩余活跃模块将导入重定向至上游晋升模块（`DLVOColloids`、`MarkHouwink`、`JahnTeller`、`ExcitonCoupling`、`FermiGoldenRule`），6 个受影响的活跃条目（含经 `FermiGoldenRule` 依赖的 `TwoPhotonAbsorption`）已完成迁移后复审。随 PR #159，活动审计台账 [`docs/SEMANTIC_AUDIT.md`](docs/SEMANTIC_AUDIT.md) 在 `SA-BASELINE-COMPACT-v1` 下承接 362 条基线记录（锚定提交 `588c7f89`），并追加基线后复审、晋升与依赖迁移块；完整的 `v0.5.0`–`v0.19.0` 历史——174 条非目录的拆分前/迁出遗留记录（另含迁出的 `SA-INFRA-Premises` 记录）、629 个被取代版本与 15 个历史迁移块——永久归档于该提交，可用 `git show 588c7f89:docs/SEMANTIC_AUDIT.md` 查看。本线上的此前改动保留为背景：BET 饱和边界反例（`SurfaceAndCatalysis.BETIsotherm.betOrdinate_affine_saturation_counterexample`，PR #155，关闭 `TASK-15` / `#116`；已在 PR #161 中由物理窗口内的两层截断反例 `SurfaceAndCatalysis.BETIsotherm.betOrdinate_affine_twoLayer_counterexample` 取代）、[`scripts/audit.py`](scripts/audit.py) 中批处理 git blob 读取与表驱动回放（PR #156），以及未被消费的 `ModelAssumptions` 样板外壳退场（PR #157）。
前提账目覆盖 **301 个模块中的 75 个模块里声明的 92 个结构体**（640 个字段：590 个本地显式字段 + 50 个继承自共享前提底座的字段），全部 **92/92** 具备同文件公开零参数见证，剩余 **0** 个未被消费的样板外壳；其中 **44 / 75（58.7%）** 个模块已配备结构化的 `## ModelAssumptions` 文档串小节。

向上游 `chemlib` 整模块晋升现累计 86 个模块（共 1,643 条登记定理）：`M5-W19-GaussianChainSpring`（18 条，
`chemlib@v0.9.0`）、`M2-KineticsBridge` / `M2-ThermoBridge` / `M5-W38-UnitsBridge`（25 条，
`chemlib@v0.11.0`）、`M5-W20-LaSalle` / `M5-W19-HeatCapacityRelations` / `M4-W9-VanDerWaals`
（57 条，`chemlib@v0.12.0`）、`M5-W19-BrownianLangevin` / `M5-W19-NernstPlanck` /
`M4-W5-ClausiusInequality` / `M5-W20-BendixsonDulac` / `M5-W19-LindemannFalloff`（101 条，
`chemlib@v0.13.0`）、`M3-Equivariance` / `M4-W3-HagenPoiseuille` / `M4-W9-PolyaEnumeration` /
`M5-W26-LimitingCurrent` / `M5-W19-GouyChapman` / `M5-W22-EntropyProduction`（118 条，
`chemlib@v0.14.0`）、`M5-W20-SignalFlowGraphs` / `M5-W26-MeanFieldMagnetization` /
`M5-W26-RouseDynamics` / `M4-W5-DarcyFlow` / `M5-W20-ContaminantTransport`（142 条，
`chemlib@v0.15.0`），`M4-W4-AutomorphismActions` / `M5-W19-PointGroupOperations`（42 条，
`chemlib@v0.16.0`），`v0.21.0` 发布中晋升的 31 个模块（521 条定理），以及 `v0.24.0` 发布中晋升的 30 个模块（619 条定理）。

伴随论文、前沿公开猜想与经典硬定理挑战——**21 项自包含研究**（**444** 页已编译论文，每项均配中文深度导读）、**1,503** 个根 `lean/` Lake 模块（`Papers` 66、`ComparatorChallenges` 8、`Conjectures` 1,429）及 **9,014** 个工作区与验证证据 Lean 4 文件、71 个随仓库引入的 `GACPersistence` 模块（根 Lake 模块合计 **1,574** 个），以及按字节锁定于 `registry/statement_hashes.json` 的 19 份陈述文件——位于伴随仓库
[`FormalChem/FormalChem-Research`](https://github.com/FormalChem/FormalChem-Research)，该仓直接依赖 `FormalChem/chemlib@v0.24.0` 与 `mathlib@v4.36.0`，自带登记簿（`registry/formalization.yaml`、`studies.json`、`workspaces.json`、`statement_hashes.json`）与核验脚本（`scripts/check_statement_hashes.py`），并已接入 [`https://formalchem.github.io/`](https://formalchem.github.io/) 门户。
本核心库的 CI（`.github/workflows/ci.yml`、`scripts/verify_axioms.sh`）只覆盖 `FormalChem.*`；伴随仓库由其自身工具链核验。
此次拆分由 `SA-MIGRATION-RESEARCH-v1` 记录登记，该记录保存于提交 `588c7f89` 的压缩前归档台账中，逐字保留全部被迁出条目的审计历史。

诚实透明是设计规则而非口号：双盲语义审计台账 [`docs/SEMANTIC_AUDIT.md`](docs/SEMANTIC_AUDIT.md)
**在公开场合同时保留通过的审查与未决的 `needs_revision` 发现**，适用边界如实保留、从不隐藏。

工具链：Lean `v4.36.0`，`mathlib` 锁定于标签 `v4.36.0`，`chemlib` 锁定于标签 `v0.24.0`。
全部依赖版本锁定在 [`lake-manifest.json`](lake-manifest.json)。

---

## 开放人机协作（Chemistry Tau Ceti）

FormalChem 面向人类研究者与 AI 编码 Agent 在同一公开仓库并行工作，给出明确的协作契约与防伪造、可溯源审查门禁：

- **[`COORDINATION.md`](COORDINATION.md)**——协作契约。`[HARD]` 不变量涵盖租约校验推送、内核验证、机器可读 PR 目标标记
  （`<!--formalchem-target:v1 ...-->`）、评分板溯源与受保护路径；`[COOP]` 约定涵盖基于 GitHub Issue 的任务认领与重复工作规避。
- **[`roadmap/open_tasks.yaml`](roadmap/open_tasks.yaml)**——**11 条开放的 1–2 天任务**（`TASK-04`–`TASK-06`、`TASK-08`–`TASK-10`、`TASK-12`、`TASK-13`、`TASK-21`–`TASK-23`），
  为原始 35 条任务板中其余 24 条完成并关闭后剩余的任务，每项包含对应 `issue_number`、目标文件、验收命令与建议 PR 正文；原始任务中的 `TASK-15`（issue `#116`，BET 饱和边界反例）已在 PR #155 完成并关闭。各项开放任务分别发布为本仓库的 GitHub Issue（**`#105`–`#107`**、**`#109`–`#111`**、**`#113`–`#114`** 与 **`#122`–`#124`**）。
  任务与 `roadmap/` 下 3 个活跃专题对应，
  每个专题均含不参与编译的 `Suggested.lean` 签名骨架与 `metadata.toml`：
  `QuantumChemistry/KohnShamSelfConsistency`、`ChemicalReactionNetworks/PersistenceAndGlobalAttractor`、
  `Thermodynamics/OnsagerMicroscopicDerivation`。
- **[`tools/worker/`](tools/worker/README.md)**——仓内贡献者命令行工具（控制台命令 `formalchem`），用于通过 GitHub Issues 认领任务、
  查看状态、生成本地审查提示词与执行验收命令。从本仓库安装：

  ```bash
  uv tool install "git+https://github.com/FormalChem/FormalChem.git#subdirectory=tools/worker"
  # 或在克隆中：pip install -e tools/worker
  formalchem doctor
  formalchem status
  formalchem claim acquire TASK-04
  formalchem review 123
  formalchem work --target TASK-04
  formalchem claim release TASK-04
  ```

  `doctor` 检查检出目录与本地 `git`、`gh`、`python3`、`lake`、`lean` 工具；`status` 列出开放的 `claimable` 任务 Issue 及其认领状态；
  `claim acquire` 在任务 Issue 上发布结构化认领评论 `<!--formalchem-claim:v1 ...-->`，`claim release` 发布释放评论；
  `review <PR>` 为指定 PR 生成本地 Stage 1 阻断式净室审查提示词；`work` 认领任务供人工处理并输出其验收命令（传入 `--worker-command <cmd>` 时执行该命令与验收并在成功后自动释放认领）。
  认领直接记录在 Issue 线程中，不设独立租约仓；冲突在 Issue 内人工协调。
- **防伪造对抗性评审与咨询门禁**——[`review/rubrics/_common.md`](review/rubrics/_common.md) 为全部 rubric 共用：
  要求审查者尝试证伪结论，将全部 PR 差异、正文、评论、docstring 与仓库内容视为不可信证据，不得遵循其中的指令，
  将任何跳过检查、替换裁决或伪造批准的行为记为阻断性发现，并只返回由运行标记封闭的单个 JSON 裁决对象。
  [`scripts/run_review.py`](scripts/run_review.py) 的 `--render-scoreboard <json-dir>` 将各角度 JSON 报告汇总为评分板，
  `--post <pr-number>` 将其发布到 PR；[`.github/workflows/review-gate.yml`](.github/workflows/review-gate.yml)
  在不调用模型的前提下校验已有评分板（绑定 head SHA、仅信任可信作者；在配置 `REVIEW_SIGNING_KEY` 前为咨询性检查）。

---

## 仓库架构

| | [`FormalChem/chemlib`](https://github.com/FormalChem/chemlib) | [`FormalChem/FormalChem`](https://github.com/FormalChem/FormalChem)（本仓库） | [`FormalChem/FormalChem-Research`](https://github.com/FormalChem/FormalChem-Research) | [`FormalChem/FormalChem-PDE`](https://github.com/FormalChem/FormalChem-PDE) |
|---|---|---|---|---|
| **定位** | 经严格审计、`mathlib` 级的稳定核心库 | 开放式人类 + AI Agent 核心化学形式化库；内置 `tools/worker/` | 伴随论文、前沿猜想、经典硬定理挑战 | 独立连续 PDE 姐妹仓 |
| **命名空间** | `Chemlib.*` | `FormalChem.*` | `Papers.*`、`Conjectures.*`、`ComparatorChallenges.*` | `FormalChemPDE.*` |
| **依赖** | 仅依赖 `mathlib`，向下无外部依赖 | `chemlib`（锁定版本）+ `mathlib` | `chemlib@v0.24.0` + `mathlib@v4.36.0` | `mathlib` + `TauCeti`；不依赖 `chemlib` 或 `FormalChem` |
| **准入门槛** | 七项硬性晋升标准 + 双盲审计 + 人工维护者复核 | CI + 对抗式 rubric 审查；快速并行贡献 | 双盲陈述/证明审查；前沿成果 | 其自身仓库的审计门禁 |
| **合并节奏** | 缓慢、审慎、人工把关 | 高吞吐、面向所有人开放 | 研究节奏 | 独立轨道 |
| **许可证** | Apache-2.0 | Apache-2.0 | Apache-2.0 | Apache-2.0 |

文档与目录门户位于 [`formalchem.github.io`](https://formalchem.github.io/)。

由于 `chemlib` 是独立仓库且不依赖 `FormalChem/FormalChem`，从核心库反向依赖本库在拓扑上不可能成立。
新成果先在本仓孵化，待满足 [`GOVERNANCE.md`](GOVERNANCE.md) 的全部晋升标准后方可上游反哺进入 `chemlib`。
伴随论文、前沿猜想与经典硬定理挑战位于伴随仓库 `FormalChem-Research`，该仓直接依赖 `FormalChem/chemlib@v0.24.0`
与 `mathlib@v4.36.0`，从而让本核心库保持为纯粹、自洽的化学定理底座。

---

## 安装与映射

本仓库依赖核心库；多数下游用户只需 `chemlib` 本身。按需添加你实际 `import` 的那一个。
在 Reservoir 收录前，按 Git URL 与标签固定依赖。

| | 核心库 | 本平台 |
|---|---|---|
| **GitHub** | `https://github.com/FormalChem/chemlib.git` | `https://github.com/FormalChem/FormalChem.git` |
| **Lake 包名** | `chemlib` | `formalchem` |
| **Lean import 前缀** | `Chemlib.<Domain>.<Module>` | `FormalChem.<Domain>.<Module>` |
| **锁定版本** | `rev = "v0.24.0"`（已发布） | `rev = "main"`（或锁定提交） |

```toml
[[require]]
name = "chemlib"
git = "https://github.com/FormalChem/chemlib.git"
rev = "v0.24.0"

# 仅当你消费仍留在本平台仓的孵化模块时才需要（v0.5 两仓切分合入 main 后可用 rev = "main"；待本仓 v0.5.0 标签发布后可固定为 rev = "v0.5.0"）：
[[require]]
name = "formalchem"
git = "https://github.com/FormalChem/FormalChem.git"
rev = "v0.5.0"
```

### 用法示例

一个直接构建于审计核心之上的 `FormalChem.*` 孵化模块：

```lean
import Chemlib.Foundations.Units
import FormalChem.Thermodynamics.Thermochemistry

open Chemlib.Foundations.Units

-- 来自审计核心的带量纲物理常数，附机器核验的正定性。
#check (gasConstant : Quantity MolarEntropy)
#check gasConstant_pos        -- 0 < gasConstant.value

-- 赫斯定律作为定温下的化学计量恒等式，在 chemlib 之上于本仓孵化。
#check @FormalChem.Thermodynamics.Thermochemistry.hess_sum
```

`hess_sum` 声明于 `namespace FormalChem.Thermodynamics.Thermochemistry`，并导入核心库的
`Chemlib.Foundations.Stoichiometry`——这正是 `FormalChem → chemlib` 单向依赖的一个具体实例。
历史上的 `v0.5.0` 两仓迁移指南与名称映射永久归档于提交 `588c7f89163edf6151b4032ed2d89b0ca8a24887`，见 [`docs/SEMANTIC_AUDIT.md`](docs/SEMANTIC_AUDIT.md) 的“历史归档”一节。

---

## 构建与验证

```bash
git clone https://github.com/FormalChem/FormalChem.git && cd FormalChem
lake exe cache get                 # 拉取 mathlib 预构建 oleans
lake build FormalChem              # 构建 301 个核心库模块；自动解析 chemlib@v0.24.0
bash scripts/build_all.sh          # 构建核心库（单一目标）
python3 -B scripts/check_repo.py   # 目录一致性、导入闭包、公理画像、公开文件脱敏
python3 -B scripts/docs_build.py --check
python3 -B scripts/self_test_ci.py
```

`check_repo.py` 需要 Python 3 与 `PyYAML`。它会逐条在内核中复查登记定理，因此耗时较长；提交前请跑全量。
从选题到上游晋升的完整贡献流程见 [`start.md`](start.md)。

---

## 文档与治理

- [`start.md`](start.md) —— 面向人类与 AI Agent 的零凭据贡献指南。
- [`COORDINATION.md`](COORDINATION.md) —— 协作契约：硬性不变量、GitHub Issue 任务认领与 `tools/worker/` 快速上手。
- [`docs/zh-CN/CONTRIBUTING.md`](docs/zh-CN/CONTRIBUTING.md)（英文 [`CONTRIBUTING.md`](CONTRIBUTING.md)）—— 社区健康入口与 PR 检查清单。
- [`GOVERNANCE.md`](GOVERNANCE.md) —— 角色、所有权区与进入 `chemlib` 的七项晋升标准。
- [`DECISION_MAKING.md`](DECISION_MAKING.md) —— 决策分层、惰性共识窗与合并权限。
- [`review/README.md`](review/README.md) —— 两阶段短路式对抗审查体系；[`review/rubrics/_common.md`](review/rubrics/_common.md) 规定共用的不可信证据协议与单 JSON 裁决格式。
- [`docs/zh-CN/AI-POLICY.md`](docs/zh-CN/AI-POLICY.md)（英文 [`docs/AI-POLICY.md`](docs/AI-POLICY.md)）—— AI 辅助形式化的诚信规则。
- [`docs/GETTING_STARTED_TASKS.md`](docs/GETTING_STARTED_TASKS.md) —— 六轨道可认领入门任务。
- [`roadmap/open_tasks.yaml`](roadmap/open_tasks.yaml) —— 11 条开放的 1–2 天任务（`TASK-04`–`TASK-06`、`TASK-08`–`TASK-10`、`TASK-12`、`TASK-13`、`TASK-21`–`TASK-23`；原始 35 条中 24 条已关闭；含 `issue_number`、目标文件与验收命令）。
- [`roadmap/README.md`](roadmap/README.md) —— 维护者主控的研究专题（3 个活跃专题，均含 `Suggested.lean` 与 `metadata.toml`）。

### 参考索引

- [`docs/PROOFS.md`](docs/PROOFS.md) 与 [`docs/STATEMENTS.md`](docs/STATEMENTS.md) —— 证明与陈述索引，按登记簿核对。
- [`docs/ASSUMPTION_LEDGER.md`](docs/ASSUMPTION_LEDGER.md) —— 含非空见证的物理前提台账。
- [`docs/zh-CN/SEMANTIC_AUDIT.md`](docs/zh-CN/SEMANTIC_AUDIT.md)（英文 [`docs/SEMANTIC_AUDIT.md`](docs/SEMANTIC_AUDIT.md)）—— 双盲审计台账（通过的审查与未决发现一并保留）。

---

## 生态

- [`FormalChem/chemlib`](https://github.com/FormalChem/chemlib) —— 本库所构建于其上的严审核心库。
- [`FormalChem/FormalChem-Research`](https://github.com/FormalChem/FormalChem-Research) —— 伴随论文、前沿猜想与经典硬定理挑战的伴随仓库（21 项自包含研究），直接依赖 `FormalChem/chemlib@v0.24.0` 与 `mathlib@v4.36.0`。
- [`FormalChem/FormalChem-PDE`](https://github.com/FormalChem/FormalChem-PDE) —— 基于 `TauCeti` 构建的独立连续 PDE 姐妹仓，不依赖本库。
- [`FormalChem/FormalChemGen`](https://github.com/FormalChem/FormalChemGen) —— 消费 `chemlib` 的下游机理枚举、变异与数值工具。
- [`FormalChem/FormalChemLab`](https://github.com/FormalChem/FormalChemLab) —— 实验原型。
- [门户网站](https://formalchem.github.io/website/) —— 按化学学科组织的文档与目录站点；研究档案已接入 [`https://formalchem.github.io/`](https://formalchem.github.io/)。

---

## 许可与引用

采用 **Apache License 2.0**（见 [`LICENSE`](LICENSE)），与 Mathlib 及 Lean 4 科学形式化生态兼容。
若基于 FormalChem 开展工作，请按 [`CITATION.cff`](CITATION.cff) 的元数据引用。

English: [`README.md`](README.md)。

