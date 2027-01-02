<div align="center">

# FormalChem

**面向人类研究者与 AI Agent 的开放化学形式化库（Lean 4）。**

<!-- generated:badges:begin -->
<p>
  <a href="https://github.com/FormalChem/FormalChem/actions/workflows/ci.yml"><img alt="Lean CI" src="https://github.com/FormalChem/FormalChem/actions/workflows/ci.yml/badge.svg"></a>
  <img alt="Lean 4.37.1" src="https://img.shields.io/badge/Lean-4.37.1-2f4f4f?style=flat-square">
  <img alt="Mathlib v4.37.1" src="https://img.shields.io/badge/Mathlib-v4.37.1-1f6feb?style=flat-square">
  <img alt="许可" src="https://img.shields.io/badge/license-Apache--2.0-blue?style=flat-square">
  <img alt="欢迎 PR" src="https://img.shields.io/badge/PRs-welcome-brightgreen?style=flat-square">
</p>
<!-- generated:badges:end -->

**[从这里开始（`start.md`）](start.md)** &nbsp;·&nbsp; **[核心库 `FormalChem/chemlib`](https://github.com/FormalChem/chemlib)** &nbsp;·&nbsp; **[门户网站](https://formalchem.github.io/website/)** &nbsp;·&nbsp; **[证明索引（`docs/PROOFS.md`）](docs/PROOFS.md)** &nbsp;·&nbsp; **[变更日志（`CHANGELOG.md`）](CHANGELOG.md)**

<sub>English：[`README.md`](README.md) · 英文页为准，两页在同一次提交内维护。</sub>

</div>

---

## 概述

**FormalChem** 是 FormalChem 体系中的第 2 层领域与应用目录库：一个开放的、机器验证的 Lean 4
化学定义与定理库（`FormalChem.*`），构建于经严格审计的核心库
[`chemlib`](https://github.com/FormalChem/chemlib)（`Chemlib.*`）之上。每条活跃条目都是登记在
[`formalization.yaml`](formalization.yaml) 中的 `proved` `core_library` 模块，经过内核验证，并由独立双盲语义审计覆盖。

本库（`v0.14.0`）依赖 [`FormalChem/chemlib@v0.39.0`](https://github.com/FormalChem/chemlib/tree/v0.39.0)，
使用 Lean `v4.37.1` 与 `mathlib` `v4.37.1`；全部依赖版本锁定在 [`lake-manifest.json`](lake-manifest.json)。

### 三层结构

| 层 | 仓库 | 命名空间 | 定位 |
|---|---|---|---|
| 第 1 层——审计核心 | [`FormalChem/chemlib`](https://github.com/FormalChem/chemlib) | `Chemlib.*` | 经严格审计、`mathlib` 级的稳定基础库；仅依赖 `mathlib` |
| 第 2 层——领域与应用目录 | [`FormalChem/FormalChem`](https://github.com/FormalChem/FormalChem)（本仓库） | `FormalChem.*` | 构建于 `chemlib` 之上的开放领域与应用库；孵化成果并把成熟模块上游反哺 |
| 第 3 层——研究与前沿 | [`FormalChem/FormalChem-Research`](https://github.com/FormalChem/FormalChem-Research) | `Papers.*`、`Conjectures.*`、`ComparatorChallenges.*` | 伴随论文、前沿猜想与经典硬定理挑战 |

伴随仓库 [`FormalChem/FormalChem-PDE`](https://github.com/FormalChem/FormalChem-PDE) 是基于 `mathlib`
与 `TauCeti` 构建的独立连续 PDE 库，不依赖 `chemlib` 或 `FormalChem`。文档与目录门户位于
[`formalchem.github.io`](https://formalchem.github.io/)，并提供 [chemlib Blueprint 门户](https://formalchem.github.io/chemlib/blueprint/)。

由于 `chemlib` 不依赖任何下游仓库，从核心库反向依赖本库在拓扑上不可能成立。满足 [`GOVERNANCE.md`](GOVERNANCE.md) 全部标准的成熟模块会晋升上游；目前已有 **111** 个 `FormalChem` 模块晋升至 `chemlib`（`v0.21.0` **31** 个、`v0.24.0` **30** 个、`v0.25.0` **30** 个、`v0.27.0` **20** 个）。

---

## 一览

| 指标 | `FormalChem`（`v0.14.0`） | `chemlib`（`v0.39.0`） | 核心栈合计 |
|---|---:|---:|---:|
| 活跃目录条目 | **268**（另 **111** 个已晋升） | **462**（另 4 条退役） | **730** |
| 登记定理 | **5,865** | **9,376** | **15,241** |
| 已审声明 | **5,865** | **9,403** | **15,268** |
| `verified_faithful` | **45** | **272** | **317** |
| `verified_with_caveats` | **223** | **190** | **413** |
| `stale` | **0** | **0** | **0** |
| 有见证的前提结构体 | **82** 个模块中 **102** 个（**102/102**） | **121** | **223** |
| 核心接口组 | — | **11** 个内核准入核心类（3 个原接口降级为普通结构体） | — |
| Lean 模块 | **309** 个原生模块（308 个库模块 + 根 `FormalChem.lean`），覆盖 20 个活跃领域（21 个登记命名空间：20 + `Meta`） | **505**（482 个非聚合模块 + 22 个聚合入口 + 根 `Chemlib.lean`） | — |

每条活跃条目都经过独立双盲语义审计，全部登记定理均使用 `standard_only` 公理档位，全部 **308 / 308**
个库模块均配备 `## Physical Scope` 文档串（其中登记在 `catalog/premise_structures.yaml` 的 **102 / 102**
个含前提结构体均配备五点式说明），机器可读任务板在 [`docs/GETTING_STARTED_TASKS.md`](docs/GETTING_STARTED_TASKS.md)
与 [`roadmap/open_tasks.yaml`](roadmap/open_tasks.yaml) 中列出 **11** 条开放可认领社区任务（`TASK-36`–`TASK-47`；`TASK-42` 与 `TASK-43a` 已完成）。

`chemlib@v0.39.0` 核心库共暴露 **18,110** 条公共 API 声明与 **146** 个公共全局 `@[simp]` FQN。
[`catalog/expert_review_queue.yaml`](catalog/expert_review_queue.yaml) 的人工领域专家审查队列为 **0 / 30** 已审（**19** 条本地、**11** 条上游）。

全部 **309 / 309** 个已编译 `.olean` 文件均携带 Lean 4.37 原生 module 数据（`lake exe module-system`），
**0** 项 `maxHeartbeats` 覆盖（`module_overrides: {}`），且 **53 / 308** 个库模块（17%）为导入孤立模块
（既不导入也不被其他本地模块导入）。仓库另含 [`FormalChemTest/`](FormalChemTest/) 下 **7** 个模块与
[`Examples/`](Examples/) 下 **8** 个端到端工作流示例。

---

## 快速开始

```bash
git clone https://github.com/FormalChem/FormalChem.git && cd FormalChem
lake exe cache get                 # 拉取 mathlib 预构建 oleans
lake build FormalChem              # 构建核心库；自动解析 chemlib@v0.39.0
python3 -B scripts/kernel.py --type-index  # 构建后重新生成 catalog/type_index.json.gz
python3 -B scripts/check_repo.py   # 目录一致性、导入闭包、公理画像、公开文件脱敏
python3 -B scripts/docs_build.py --check
python3 -B scripts/build_blueprint.py --check
python3 -B scripts/export_corpus.py --check-only
```

`check_repo.py` 需要 Python 3 与 `PyYAML`，会在 Lean 内核中复查每条登记定理，因此完整运行耗时较长；
仅做静态检查时可加 `--skip-axioms`。

在 Lean 中使用本栈的最小示例：

```lean
import Chemlib.Foundations.Units
import FormalChem.Foundations.DimensionalChains

open Chemlib.Foundations.Units

-- 带量纲的 SI 常数，附机器核验的正定性。
example : 0 < gasConstant.value := gasConstant_pos
```

---

## 仓库结构与关键文档

| 路径 | 内容 |
|---|---|
| [`FormalChem/`](FormalChem/) | **308** 个 Lean 4 库模块加根 `FormalChem.lean` 外观模块（**309** 个原生模块；`FormalChem.*`，**268** 条活跃目录条目；全部 ≤ 800 行，零裸 `import Mathlib.Tactic`），另有 **7** 个 `FormalChemTest/` 模块与 **8** 个 `Examples/` 工作流 |
| [`formalization.yaml`](formalization.yaml) | 条目、声明与公理档位的权威登记簿 |
| [`catalog/`](catalog/) | 领域目录、前提结构登记表、语义元数据、专家审查队列，以及纯 AST 声明类型索引 [`catalog/type_index.json.gz`](catalog/type_index.json.gz)（覆盖 **308** 个模块的 **15,707** 条声明，由 `python3 -B scripts/kernel.py --type-index` 生成） |
| [`docs/`](docs/) | 自动生成的索引与手写指南 |
| [`blueprint/`](blueprint/) | 由 `scripts/build_blueprint.py` 生成的 Lean Blueprint 源码与离线依赖门户 |
| [`scripts/`](scripts/) | 校验、审计、文档构建、Blueprint 与心跳回归监控（`scripts/profile_heartbeats.py`）工具 |
| [`roadmap/`](roadmap/) | 开放任务与维护者主控的研究专题 |
| [`tools/worker/`](tools/worker/) | 用于认领任务与运行验收命令的贡献者命令行工具 |
| [`review/`](review/) | 两阶段对抗式审查 rubric 与评分板工具 |

关键文档：

- [`docs/PROOFS.md`](docs/PROOFS.md) —— 内核验证证明索引。
- [`docs/SEMANTIC_AUDIT.md`](docs/SEMANTIC_AUDIT.md) —— 双盲语义审计台账。
- [`docs/ASSUMPTION_LEDGER.md`](docs/ASSUMPTION_LEDGER.md) —— 前提结构体、档位与见证。
- [`docs/domains/README.md`](docs/domains/README.md) —— 领域目录与覆盖矩阵。
- [`blueprint/blueprint.json`](blueprint/blueprint.json) 与 [`blueprint/src/`](blueprint/src/) —— 全目录的机器可读依赖图与 Lean Blueprint 源码。
- [`docs/GETTING_STARTED_TASKS.md`](docs/GETTING_STARTED_TASKS.md) —— 可直接认领的贡献者任务。
- [`docs/architecture.md`](docs/architecture.md)、[`docs/verification.md`](docs/verification.md)、[`CHANGELOG.md`](CHANGELOG.md) 与 [GitHub Releases](https://github.com/FormalChem/FormalChem/releases) —— 分层边界、校验命令与版本变更历史。

---

## 验证与语义审计标准

- **内核验证。** 每条登记定理均在零 `sorry`、零未授权公理的前提下编译，使用 `standard_only`
  档位（`propext`、`Classical.choice`、`Quot.sound`）。`scripts/check_repo.py` 检查目录一致性、
  导入闭包、公理画像、公开文件脱敏、800 行模块上限与零裸 `import Mathlib.Tactic`。
- **双盲语义审计。** 每条活跃条目由来自不同模型族的两位独立审计员审查，裁决为
  `verified_faithful`、`verified_with_caveats` 或 `needs_revision`。台账记录适用边界、来源与
  监视文件，覆盖 **268 / 268** 条活跃条目（**5,865 / 5,865** 条声明），**0** 条 `stale`。
- **显式前提。** 每个领域语义前提结构体都具备同文件公开零参数见证（**82** 个模块中的 **102 / 102**
  个，登记于 `catalog/premise_structures.yaml`），全部 **308 / 308**（100%）个库模块均配备 `## Physical Scope`
  文档串（含前提模块为五点式），物理假设出现在定理类型或类型化前提结构体中，而不是隐藏在定义内部。`v0.12.0`
  重命名映射见 [`docs/MIGRATION_v0120.md`](docs/MIGRATION_v0120.md)。
- **已发布文档与缓存。** CI 发布 GitHub Pages 文档门户（Blueprint 门户、交互式依赖图与 `doc-gen4` API 文档），
  并针对带标签发布构建 `.olean` 缓存工作流（`.github/workflows/docs-and-cache.yml`）。
- **诚实透明。** [`docs/SEMANTIC_AUDIT.md`](docs/SEMANTIC_AUDIT.md) 在公开场合同时保留通过的审查
  与未决发现，适用边界如实保留、从不隐藏。

---

## 参与贡献与 Agent 协作

FormalChem 面向人类研究者与 AI 编码 Agent 在同一公开仓库并行工作。

- [`CONTRIBUTING.md`](CONTRIBUTING.md) 与 [`start.md`](start.md) —— 社区健康入口、PR 检查清单与零凭据端到端贡献者指南。
- [`docs/GETTING_STARTED_TASKS.md`](docs/GETTING_STARTED_TASKS.md) —— 六条轨道的贡献指南，含 **11** 条开放可认领任务
  （`TASK-36`–`TASK-47`；`TASK-42` 与 `TASK-43a` 已完成）；机器可读任务板为 [`roadmap/open_tasks.yaml`](roadmap/open_tasks.yaml)。
- [`COORDINATION.md`](COORDINATION.md) —— 协作契约：`[HARD]` 不变量与 `[COOP]` 约定，包括通过 GitHub
  Issue 认领任务以及机器可读的 PR 目标标记（`<!--formalchem-target:v1 ...-->`）。
- [`docs/AI-POLICY.md`](docs/AI-POLICY.md) —— AI 辅助形式化的诚信规则。
- [`GOVERNANCE.md`](GOVERNANCE.md)、[`DECISION_MAKING.md`](DECISION_MAKING.md) 与 [`review/README.md`](review/README.md) —— 角色、晋升标准、合并权限与对抗式审查门禁。

---

## 许可与引用

采用 **Apache License 2.0**（见 [`LICENSE`](LICENSE)），与 Mathlib 及 Lean 4 科学形式化生态兼容。
若基于 FormalChem 开展工作，请按 [`CITATION.cff`](CITATION.cff) 的元数据引用。

