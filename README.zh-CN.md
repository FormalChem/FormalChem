<div align="center">

# FormalChem

**化学的理论与数学基础，在 Lean 4 中逐条机器校验。**

<p>
  <a href="https://github.com/FormalChem/FormalChem/actions/workflows/ci.yml"><img alt="Lean CI" src="https://github.com/FormalChem/FormalChem/actions/workflows/ci.yml/badge.svg"></a>
  <img alt="Lean 4.36.0" src="https://img.shields.io/badge/Lean-4.36.0-2f4f4f?style=flat-square">
  <img alt="Mathlib v4.36.0" src="https://img.shields.io/badge/Mathlib-v4.36.0-1f6feb?style=flat-square">
  <img alt="内核验证定理" src="https://img.shields.io/badge/kernel--verified%20theorems-1%2C460-success?style=flat-square">
  <img alt="已证条目" src="https://img.shields.io/badge/proved%20entries-87-informational?style=flat-square">
  <img alt="许可" src="https://img.shields.io/badge/license-Apache--2.0-blue?style=flat-square">
  <img alt="欢迎 PR" src="https://img.shields.io/badge/PRs-welcome-brightgreen?style=flat-square">
</p>

[概览](#概览) &nbsp;·&nbsp; [数字一览](#数字一览) &nbsp;·&nbsp; [设计约定](#设计约定) &nbsp;·&nbsp; [覆盖](#覆盖) &nbsp;·&nbsp; [快速开始](#快速开始) &nbsp;·&nbsp; [参与方式](#两条参与路径) &nbsp;·&nbsp; [文档](#文档入口)

<sub>English：[`README.md`](README.md) · 英文页为准，两页在同一次提交内维护。</sub>

</div>

---

## 概览

化学有成熟的数学传统——热力学恒等式、反应网络理论、微动力学模型、光谱选择定则——但几乎没有被机器校验过。**FormalChem** 提供一套共享、可复用的 Lean 4 基础，使化学结论可以被精确陈述、一次证明、跨子学科复用，而不是各自孤立重推。

它的范围覆盖化学的全部广度：物理、有机、无机、分析、高分子与软物质、放射与核、计算、环境与地球化学，以及化学工程。**当前实际验证的范围比这个范畴更窄，且以下述数字精确给出**——不多说一分。

可复用的核心库为 **`ChemPaperLib`**。

## 数字一览

- **1,460 条内核验证定理**——全部声明均处于 `standard_only` 公理配置（`propext`、`Classical.choice`、`Quot.sound`），零 `sorry`。
- **87 个已证条目**，覆盖**全部 19 个科学域**、`Composition` 接口域，另加 `Meta` 基础设施命名空间。
- **8 个已审陈述条目**（18 个已审声明，均哈希锁定）：八个尚未证明的一般命题与十个见证及健全性引理。
- **95 个登记条目**，见 [`formalization.yaml`](formalization.yaml)；`Megatheorems` 未登记任何公理。
- **428 个地基模块目标**，含 **1,284 条核心定理陈述**。
- **Lean 4.36.0 / Mathlib `v4.36.0`**，由 [`lean-toolchain`](lean-toolchain) 固定。

上述数字均取自 [`formalization.yaml`](formalization.yaml)。两个定理级索引 [`STATEMENTS.md`](STATEMENTS.md)、[`PROOFS.md`](PROOFS.md) 由 [`scripts/check_repo.py`](scripts/check_repo.py) 在条目 ID、域、路径、状态、公理配置与定理集合上与之核对。覆盖表与域目录由人工维护并经审查。

## 设计约定

- **统一分类，全学科覆盖。** 19 个科学域对齐 IUPAC 分部与 ACS 技术分类，加 `Composition` 接口域与 `Megatheorems`、`Meta` 两个基础设施命名空间，共 22 域，登记于 [`formalization.yaml`](formalization.yaml)，并在 [`ChemPaperLib/Meta/Status.lean`](ChemPaperLib/Meta/Status.lean) 中有对应的 Lean 枚举定义。域、条目类型、状态与公理配置都是*类型化的*，不是自由文本标签。
- **假设显式化。** 经验内容——理想溶液、准稳态近似、平均场侧向相互作用、Born–Oppenheimer 近似、恒定相对挥发度——一律作为数据传入：或为类型化的 `ModelAssumptions` 等结构作为前提，或为承载适用范围约束的参数记录。模块若有模块文档字符串或 `## ModelAssumptions` 小节，会以文字复述；域目录按域汇总。
- **公理受控。** 只允许 Lean/Mathlib 的三条基础公理。任何额外公理必须在 [`ChemPaperLib/Megatheorems/`](ChemPaperLib/Megatheorems/README.zh-CN.md) 登记、审计并追踪消解；CI 在 `ChemPaperLib/Megatheorems/` 下的文件中，拦截施加于扫描器所识别公理的名单内全局自动化属性。
- **陈述与证明分离。** 论文套件与自包含验证目标（[`ComparatorChallenges/`](ComparatorChallenges/README.zh-CN.md)）设有专门的陈述文件，与证明实现分开，外部审稿人可以直接读到"究竟断言了什么"，并用同一类型签名重新证明；挑战文件也可以在其一般命题之外带一个已证见证。猜想路线（[`Conjectures/`](Conjectures/README.zh-CN.md)）收录陈述与形式化结果，部分套件在同一模块中陈述并证明定理。

## 覆盖

22 个登记命名空间按四层呈现，分类本身不变。`Dynamics` 归入系统底座：它提供的是前向轨迹词汇、不变性与 Lyapunov 工具，被多个域复用，而不属于某个化学分支。

| 学科域 | 层 | 条目 | 已证定理 | 已审陈述 |
|---|:---:|---:|---:|---:|
| `Foundations` | 1 | 5 | 64 | 0 |
| `Dynamics` | 1 | 2 | 17 | 0 |
| `Composition` | 1 | 1 | 15 | 0 |
| `Meta` | 1 | 1 | 2 | 0 |
| `Megatheorems` | 1 | 0 | 0 | 0 |
| `Structure` | 2 | 5 | 102 | 2 |
| `Thermodynamics` | 2 | 9 | 96 | 2 |
| `Kinetics` | 2 | 11 | 87 | 2 |
| `SpectroscopyAndPhotochemistry` | 2 | 3 | 66 | 0 |
| `StatisticalMechanics` | 2 | 5 | 58 | 2 |
| `QuantumChemistry` | 2 | 5 | 54 | 2 |
| `AnalyticalChemistry` | 3 | 5 | 78 | 0 |
| `Biochemistry` | 3 | 5 | 74 | 0 |
| `NuclearAndRadiochemistry` | 3 | 3 | 56 | 0 |
| `OrganicAndInorganic` | 3 | 3 | 39 | 0 |
| `ComputationalChemistry` | 3 | 3 | 35 | 0 |
| `Electrochemistry` | 4 | 8 | 327 | 2 |
| `ChemicalEngineering` | 4 | 5 | 77 | 0 |
| `PolymerAndSoftMatter` | 4 | 6 | 68 | 6 |
| `EnvironmentalAndGeochemistry` | 4 | 3 | 59 | 0 |
| `SurfaceAndCatalysis` | 4 | 4 | 46 | 0 |
| `MaterialsAndSolidState` | 4 | 3 | 40 | 0 |
**按层：** 1 —— 9 条目 / 98 定理；2 —— 38 条目 / 463 定理 / 10 条已审；3 —— 19 条目 / 282 定理；4 —— 29 条目 / 617 定理 / 8 条已审。

**按条目类型：** core `ChemPaperLib` 模块 78 条（1,318 定理）、论文套件 6 条（76）、猜想 3 条（65 定理，分布于两个已证条目与一个 `statement_audited`）、comparator 挑战 8 条（1 条已证 + 7 条 `statement_audited`）。逐模块范围、假设与剩余缺口见 [`docs/zh-CN/domains.md`](docs/zh-CN/domains.md)；定理级清单见 [`PROOFS.md`](PROOFS.md)。

## 快速开始

```bash
# 1. 安装 elan（自动读取 lean-toolchain 中的固定工具链）
#    https://github.com/leanprover/elan

# 2. 获取预编译的 Mathlib v4.36.0 oleans
lake exe cache get

# 3. 构建全部库目标
bash scripts/build_all.sh

# 4. 校验目录一致性、公开文件敏感信息、源码策略与内核公理
python3 -B scripts/check_repo.py
```

`check_repo.py` 需要 Python 3 与 `PyYAML`。它会逐条在内核中复查登记声明，耗时数分钟；迭代期间可用 `--skip-axioms` 只跑静态检查，但提交前必须跑全量。完整说明见 [`docs/zh-CN/verification.md`](docs/zh-CN/verification.md)。

## 两条参与路径

工作分为**地基**与**问题**，目录里明确区分：

- **地基**——已知但尚未在本仓形式化的定理。包括待建的核心模块（`kind: core_library`，通常 `planned`），以及以最小形式陈述、供外部重新证明的经典定理（`ComparatorChallenges/`，`kind: comparator`，`statement_audited`）。
- **问题**——文献中确实未解决、且在入库前经一手文献核验的问题（`Conjectures/`，`kind: conjecture`，`statement_audited`）。

已知定理绝不标为猜想，开放问题绝不写成"等待形式化"，也不会为了构建通过而被公理化。细节与流程见 [`CONTRIBUTING.zh-CN.md`](CONTRIBUTING.zh-CN.md) 的「两条参与路径」一节。

## 路线与生态

域级覆盖在分类层面已完整，接下来的工作是深度而非广度。[地基目录](catalog/README.md) 把这份深度逐条列出：20 个域共 **428 个模块目标**、**1,284 条核心定理陈述**，每条标注 `Starter`、`Intermediate` 或 `Hard`，其中没有任何一条被声称为已证。下面三档是长期目标，不是对现状的陈述：

| 档 | 模块数 | 核心定理目标 | 预计内核验证声明数 |
|---|---:|---:|---:|
| **第一档 —— 经典教材主干** | 600–800 | 1,800–2,400 | 8,000–12,000 |
| **第二档 —— 研究级可形式化化学** | 1,500–2,500 | 4,500–7,500 | 20,000–40,000 |
| **第三档 —— 真正未决问题** | 50–150 条经审查的猜想 | 每条一个陈述 | 由 `Conjectures/` 跟踪 |

两个定理数测的不是同一件事：`key_theorems` 是目录自身的枚举，每模块固定三条目标陈述；较大的那个数估计的是完成后的库在 `verified_declarations` 中登记的规模，因为每个模块还会带支撑引理与辅助构造。目录今天仍低于第一档：428 个模块对 600 的下限。

目录与登记簿分开存放是刻意的。[`formalization.yaml`](formalization.yaml) 是登记簿——当前 95 个条目中 87 条为 `proved`、8 条为 `statement_audited`——因此保持精小而可机器校验；政策把成批的地基路线图放在 `catalog/` 而非这里。[`catalog/domains/<Domain>.yaml`](catalog/domains/) 保存地基模块目标，每域一个文件，记录的是意图而非证据。同一个模块不得同时出现在两处。二者都与 [`ComparatorChallenges/`](ComparatorChallenges/README.zh-CN.md) 和 [`Conjectures/`](Conjectures/README.zh-CN.md) 严格区分。

与同生态 Lean 4 项目的互操作是欢迎的，但从不预设：见 [`ROADMAP.zh-CN.md`](ROADMAP.zh-CN.md) 中的上游评估与独立复现政策。当前依赖为固定版本的 Mathlib 与作为 `GACPersistence` 编译的 vendored 持久性模块（[`vendor/openai-math-persistence/`](vendor/openai-math-persistence/ATTRIBUTION.md)）；路线图中提到的其他项目均为待评估对象，**不**构成 FormalChem 的验证背书。

## 文档入口

| 文档 | 内容 |
|---|---|
| [`docs/zh-CN/README.md`](docs/zh-CN/README.md) | 文档索引与按角色的阅读路径 |
| [`docs/zh-CN/architecture.md`](docs/zh-CN/architecture.md) | 层次边界、目录结构、状态词汇、CI 校验链 |
| [`docs/zh-CN/verification.md`](docs/zh-CN/verification.md) | 本地复现与全部内核校验 |
| [`docs/zh-CN/domains.md`](docs/zh-CN/domains.md) | 21 域矩阵：已验证模块、假设、待补缺口 |
| [`catalog/README.md`](catalog/README.md) | 地基目录：428 个模块目标及其陈述、前置与难度 |
| [`docs/zh-CN/glossary.md`](docs/zh-CN/glossary.md) | 化学与 Lean 术语 |
| [`docs/zh-CN/faq.md`](docs/zh-CN/faq.md) | 范围、严谨性与贡献常见问题 |
| [`ROADMAP.zh-CN.md`](ROADMAP.zh-CN.md) | 阶段计划、上游政策、生态与远期方向 |
| [`CONTRIBUTING.zh-CN.md`](CONTRIBUTING.zh-CN.md) | 贡献流程与 PR 检查清单 |
| [`AI-POLICY.zh-CN.md`](AI-POLICY.zh-CN.md) | AI 辅助形式化的强制要求 |
| [`STATEMENTS.md`](STATEMENTS.md)、[`PROOFS.md`](PROOFS.md) | 陈述与证明索引（按登记簿核对，保持英文） |

英文原文：[README.md](README.md) 与 [`docs/`](docs/README.md)。

## 仓库结构

```text
FormalChem/
├── README.md                  # 英文首页（为准）
├── README.zh-CN.md            # 本页
├── ROADMAP.md                 # 阶段、上游政策、生态
├── CONTRIBUTING.md            # 如何贡献
├── AI-POLICY.md               # AI 辅助形式化政策
├── STATEMENTS.md              # 陈述索引（按登记簿核对）
├── PROOFS.md                  # 证明索引（按登记簿核对）
├── formalization.yaml         # 条目与声明的权威目录
├── lean-toolchain             # 固定 Lean 4 工具链
├── lakefile.toml              # Lake 构建配置
├── catalog/                   # 地基目录：模块目标，每域一个文件
├── docs/                      # 架构、验证、域目录、术语、FAQ
│   └── zh-CN/                 # 上述五页与索引的中文译本
├── ChemPaperLib/              # 核心可复用库，每域一个目录
│   ├── Meta/                  # 类型化的域、条目类型、状态与公理配置
│   ├── Megatheorems/          # 已登记上游公理及其审计注册表
│   └── <Domain>/              # 按域分组的已验证模块
├── Papers/                    # 逐套件零 sorry 形式化与对齐说明
├── Conjectures/               # 猜想路线的陈述与形式化
├── ComparatorChallenges/      # 最小导入的自包含验证目标
├── vendor/                    # vendored、独立编译的 Apache-2.0 模块
└── scripts/                   # 构建、目录审计与内核验证
```

## 贡献

欢迎按上述两条路径参与。流程与 PR 检查清单见 [`CONTRIBUTING.zh-CN.md`](CONTRIBUTING.zh-CN.md)；若形式化借助 AI，另读 [`AI-POLICY.zh-CN.md`](AI-POLICY.zh-CN.md)。两条规则处处适用：每个已证条目必须在 `standard_only` 公理配置下零 `sorry` 编译通过，且任何结论在 `scripts/check_repo.py` 通过之前不得称为已验证。

## 许可

采用 **Apache-2.0**（见 [LICENSE](LICENSE)），与 Mathlib 及 Lean 4 科学形式化生态兼容。

## 引用

若基于 FormalChem 开展工作，请按 [`CITATION.cff`](CITATION.cff) 引用。
