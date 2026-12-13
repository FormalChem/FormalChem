<div align="center">

# FormalChem

**化学的理论与数学基础，在 Lean 4 中逐条机器校验。**

<!-- generated:badges:begin -->
<p>
  <a href="https://github.com/FormalChem/FormalChem/actions/workflows/ci.yml"><img alt="Lean CI" src="https://github.com/FormalChem/FormalChem/actions/workflows/ci.yml/badge.svg"></a>
  <img alt="Lean 4.36.0" src="https://img.shields.io/badge/Lean-4.36.0-2f4f4f?style=flat-square">
  <img alt="Mathlib v4.36.0" src="https://img.shields.io/badge/Mathlib-v4.36.0-1f6feb?style=flat-square">
  <img alt="内核验证定理" src="https://img.shields.io/badge/kernel--verified%20theorems-11%2C062-success?style=flat-square">
  <img alt="已证条目" src="https://img.shields.io/badge/proved%20entries-526-informational?style=flat-square">
  <img alt="许可" src="https://img.shields.io/badge/license-Apache--2.0-blue?style=flat-square">
  <img alt="欢迎 PR" src="https://img.shields.io/badge/PRs-welcome-brightgreen?style=flat-square">
</p>
<!-- generated:badges:end -->

**[门户网站](https://formalchem.github.io/website/)** &nbsp;·&nbsp; **[伴随论文与 DOI 总表（`PAPERS.zh-CN.md`）](PAPERS.zh-CN.md)** &nbsp;·&nbsp; **[`papers-v0.3` Release PDF](https://github.com/FormalChem/FormalChem/releases/tag/papers-v0.3)** &nbsp;·&nbsp; **[定理索引（`PROOFS.md`）](PROOFS.md)** &nbsp;·&nbsp; **[文档（`docs/README.md`）](docs/README.md)**

[概览](#概览) &nbsp;·&nbsp; [数字一览](#数字一览) &nbsp;·&nbsp; [覆盖](#覆盖) &nbsp;·&nbsp; [论文与推导](#论文与推导) &nbsp;·&nbsp; [快速开始](#快速开始) &nbsp;·&nbsp; [文档](#文档) &nbsp;·&nbsp; [贡献](#贡献) &nbsp;·&nbsp; [相关项目](#相关项目) &nbsp;·&nbsp; [许可](#许可) &nbsp;·&nbsp; [引用](#引用)

<sub>English：[`README.md`](README.md) · 英文页为准，两页在同一次提交内维护。</sub>

</div>

---

## 概览

化学有成熟的数学传统——热力学恒等式、反应网络理论、微动力学模型、光谱选择定则——但几乎没有被机器校验过。**FormalChem** 提供一套共享、可复用的 Lean 4 基础，使化学结论可以被精确陈述、一次证明、跨子学科复用，而不是各自孤立重推。

它的范围覆盖化学的全部广度：物理、有机、无机、分析、高分子与软物质、放射与核、计算、环境与地球化学，以及化学工程。**当前实际验证的范围比这个范畴更窄，并以下述数字精确给出**——不多说一分。

可复用的核心库为 **`ChemPaperLib`**。可前往 **[formalchem.github.io/website](https://formalchem.github.io/website/)** 按化学学科浏览门户站点，或在 **[`PAPERS.zh-CN.md`](PAPERS.zh-CN.md)** 查阅伴随论文与 Zenodo DOI 的完整索引。

## 数字一览

<!-- generated:stats:begin -->
- **11,062** 条内核验证定理
- **526** 个已证条目，共 **534** 条登记
- **8** 个已审陈述条目 (**18** 条哈希锁定的已审声明)
- **22** 个登记命名空间（其中 20 个非基础设施域）
<!-- generated:stats:end -->

本页全部数字均为生成结果。各数据块的正文由文档构建从 [`formalization.yaml`](formalization.yaml) 与逐域目录文件计算得到，不手工编辑，因此数字不会与它所描述的登记簿脱节；正文本身不重复任何数字。

每个已证条目都在 `standard_only` 公理配置（`propext`、`Classical.choice`、`Quot.sound`）下零 `sorry` 编译，除此之外的公理必须连同文献出处、理由、消解状态与审查记录登记在大定理登记表中才会被接受。状态为 `statement_audited` 的条目则携带已编译的 Lean 陈述、语义审查记录与哈希锁定的声明，不对证明作任何主张。

两个定理级索引 [`STATEMENTS.md`](STATEMENTS.md) 与 [`PROOFS.md`](PROOFS.md) 是登记簿的视图而非来源；[`scripts/check_repo.py`](scripts/check_repo.py) 会在条目 ID、域、路径、状态、公理配置与定理集合上把它们与 [`formalization.yaml`](formalization.yaml) 逐项比对，因此两者都不会静默漂移。

## 覆盖

已登记的命名空间按四层组织：数学与系统基础；核心物理与理论化学；化学分支与计算；材料、界面与应用化学。分类对齐 IUPAC 分部与 ACS 技术分类，`Composition` 为接口域，`Megatheorems` 与 `Meta` 为基础设施命名空间。`Dynamics` 归入系统基础层，因为它提供的前向轨迹词汇、不变性与 Lyapunov 工具被多个域复用，而不属于其中任何一个化学分支。

<!-- generated:matrix:begin -->
| 学科域 | 层 | 已证条目 | 已审条目 | 已验证定理 | 已审声明 |
|---|:---:|---:|---:|---:|---:|
| `Foundations` | 1 | 25 | 0 | 376 | 0 |
| `Dynamics` | 1 | 22 | 0 | 440 | 0 |
| `Composition` | 1 | 18 | 0 | 445 | 0 |
| `Megatheorems` | 1 | 0 | 0 | 0 | 0 |
| `Meta` | 1 | 1 | 0 | 2 | 0 |
| `Structure` | 2 | 30 | 1 | 798 | 2 |
| `QuantumChemistry` | 2 | 33 | 1 | 981 | 2 |
| `Thermodynamics` | 2 | 34 | 1 | 720 | 2 |
| `StatisticalMechanics` | 2 | 30 | 1 | 746 | 2 |
| `Kinetics` | 2 | 36 | 1 | 748 | 2 |
| `SpectroscopyAndPhotochemistry` | 2 | 26 | 0 | 625 | 0 |
| `OrganicAndInorganic` | 3 | 27 | 0 | 482 | 0 |
| `Biochemistry` | 3 | 26 | 0 | 417 | 0 |
| `AnalyticalChemistry` | 3 | 25 | 0 | 422 | 0 |
| `NuclearAndRadiochemistry` | 3 | 21 | 0 | 340 | 0 |
| `ComputationalChemistry` | 3 | 27 | 0 | 406 | 0 |
| `SurfaceAndCatalysis` | 4 | 25 | 0 | 464 | 0 |
| `Electrochemistry` | 4 | 27 | 1 | 772 | 2 |
| `MaterialsAndSolidState` | 4 | 23 | 0 | 423 | 0 |
| `PolymerAndSoftMatter` | 4 | 23 | 2 | 530 | 6 |
| `ChemicalEngineering` | 4 | 24 | 0 | 471 | 0 |
| `EnvironmentalAndGeochemistry` | 4 | 23 | 0 | 454 | 0 |
| **合计** | | **526** | **8** | **11,062** | **18** |
<!-- generated:matrix:end -->

<!-- generated:bykind:begin -->
按条目类型（已验证定理）： `core_library` **9,944** (503 条已证)；`paper` **151** (8 条已证)；`conjecture` **966** (14 条已证 + 1 条已审陈述)；`comparator` **1** (1 条已证 + 7 条已审陈述).
<!-- generated:bykind:end -->

<!-- generated:bylayer:begin -->
按层： 第 1 层 —— 66 条已证条目 / 1,263 条定理；第 2 层 —— 189 条已证 + 5 条已审条目 / 4,618 条定理 / 10 条已审声明；第 3 层 —— 126 条已证条目 / 2,067 条定理；第 4 层 —— 145 条已证 + 3 条已审条目 / 3,114 条定理 / 8 条已审声明.
<!-- generated:bylayer:end -->

[`docs/domains/`](docs/domains/README.md) 下的逐域页面记录每个域验证了哪些模块、结论依赖哪些前提，以及前提账目对其前提的记载。定理级清单的权威出处仍是 [`PROOFS.md`](PROOFS.md)。

## 论文与推导

每套前沿猜想配有一篇独立伴随论文：完整叙述命题、证明结构与定理映射，以 PDF 形式发布并分配永久 Zenodo DOI，LaTeX 源码留在仓内。`ZZUnimodality` 一套没有伴随论文，改由其仓库 README 承载说明。每套猜想另配一份 `DERIVATION.md` 推导导读，逐条走通形式化证明，并把源文本中的每一处主张对应到确立它的声明。

`Papers/` 目录收录单篇已发表论文与标准模型的形式化；每套都含一个陈述文件，以及把源文本定理或模型假设映射到 Lean 声明的对齐说明。

### 已形式化论文套件（`Papers/`，8 套 · 151 条定理）

| ID | 套件 | 域 | 定理数 | 说明文档 |
|---|---|---|---:|---|
| `M1-B1` | [`Papers/DeficiencyTheory/`](Papers/DeficiencyTheory/) | `Kinetics` | 8 | [`README.md`](Papers/DeficiencyTheory/README.md) |
| `M1-B2` | [`Papers/ComplexBalancedGAC/`](Papers/ComplexBalancedGAC/) | `Kinetics` | 4 | [`README.md`](Papers/ComplexBalancedGAC/README.md) |
| `M1-A1` | [`Papers/ElectrocatalysisHER_OER/`](Papers/ElectrocatalysisHER_OER/) | `Electrochemistry` | 8 | [`README.md`](Papers/ElectrocatalysisHER_OER/README.md) |
| `M1-A2` | [`Papers/FrumkinMultistationarity/`](Papers/FrumkinMultistationarity/) | `SurfaceAndCatalysis` | 11 | [`README.md`](Papers/FrumkinMultistationarity/README.md) |
| `M4-A4` | [`Papers/ElectrocatalysisScalingWall/`](Papers/ElectrocatalysisScalingWall/) | `Electrochemistry` | 21 | [`README.md`](Papers/ElectrocatalysisScalingWall/README.md) |
| `M4-A5` | [`Papers/NonIdealCRNT/`](Papers/NonIdealCRNT/) | `Kinetics` | 24 | [`README.md`](Papers/NonIdealCRNT/README.md) |
| `M4-A6` | [`Papers/NH3SynthesisMechanisms/`](Papers/NH3SynthesisMechanisms/) | `SurfaceAndCatalysis` | 39 | [`README.md`](Papers/NH3SynthesisMechanisms/README.md) |
| `M4-A7` | [`Papers/NH3SynthesisDeepTheory/`](Papers/NH3SynthesisDeepTheory/) | `SurfaceAndCatalysis` | 36 | [`README.md`](Papers/NH3SynthesisDeepTheory/README.md) |

论文、DOI、页数、逐套定理数、推导导读与 `Papers/` 各套的完整索引见 **[`PAPERS.zh-CN.md`](PAPERS.zh-CN.md)**（English：[`PAPERS.md`](PAPERS.md)）。猜想路线另有自身没有论文的套件级条目 [`Conjectures/ComplexBalancedGAC.lean`](Conjectures/ComplexBalancedGAC.lean) 与 [`Conjectures/SquareLatticeSAW.lean`](Conjectures/SquareLatticeSAW.lean)，两者一并列入该索引。

## 快速开始

```bash
# 1. 安装 elan（自动读取 lean-toolchain 中的固定工具链）
#    https://github.com/leanprover/elan

# 2. 获取预编译的 Mathlib oleans
lake exe cache get

# 3. 构建全部库目标
bash scripts/build_all.sh

# 4. 校验目录一致性、公开文件敏感信息、源码策略与内核公理
python3 -B scripts/check_repo.py
```

`check_repo.py` 需要 Python 3 与 `PyYAML`。它会逐条在内核中复查登记声明，因此耗时较长；迭代期间可用 `--skip-axioms` 只跑静态检查，提交前必须跑全量。各道检查分别拦下什么、失败时如何定位，见 [`docs/zh-CN/verification.md`](docs/zh-CN/verification.md) 的完整说明。

## 文档

文档分三层组织。

- **首页**——本页：项目定位、生成数字与上手方式。
- **任务文档**——每页回答一类问题：[`docs/zh-CN/architecture.md`](docs/zh-CN/architecture.md) 讲层次与各层的保证，[`docs/zh-CN/verification.md`](docs/zh-CN/verification.md) 讲如何复现、以及各道检查证明什么、不证明什么，另有 [`docs/zh-CN/faq.md`](docs/zh-CN/faq.md)、[`docs/zh-CN/glossary.md`](docs/zh-CN/glossary.md)、[`CONTRIBUTING.zh-CN.md`](CONTRIBUTING.zh-CN.md)、[`AI-POLICY.zh-CN.md`](AI-POLICY.zh-CN.md)、[`ROADMAP.zh-CN.md`](ROADMAP.zh-CN.md) 与 [`catalog/README.md`](catalog/README.md)。
- **参考层**——穷举“有什么”：[`docs/domains/`](docs/domains/README.md) 下的逐域页面、前提账目 [`docs/zh-CN/ASSUMPTION_LEDGER.md`](docs/zh-CN/ASSUMPTION_LEDGER.md)、陈述与证明索引 [`STATEMENTS.md`](STATEMENTS.md) 与 [`PROOFS.md`](PROOFS.md)，以及论文索引 [`PAPERS.zh-CN.md`](PAPERS.zh-CN.md)。

**[`docs/zh-CN/README.md`](docs/zh-CN/README.md)** 是这三层的索引：按角色的阅读路径、标明每页回答什么问题的页面索引，以及逐项给出权威出处的对照表。英文原版页面为准，中文页与英文页同提交维护。

## 仓库结构

```text
FormalChem/
├── README.md                  # 英文首页（为准）
├── README.zh-CN.md            # 本页
├── PAPERS.md                  # 伴随论文、Zenodo DOI、推导导读与 Papers/ 各套
├── ROADMAP.md                 # 阶段、上游政策、生态
├── CONTRIBUTING.md            # 如何贡献
├── AI-POLICY.md               # AI 辅助形式化政策
├── STATEMENTS.md              # 陈述索引（按登记簿核对）
├── PROOFS.md                  # 证明索引（按登记簿核对）
├── formalization.yaml         # 条目与声明的权威目录
├── lean-toolchain             # 固定 Lean 4 工具链
├── lakefile.toml              # Lake 构建配置
├── catalog/                   # 地基目录，每域一个文件
├── docs/
│   ├── README.md              # 文档索引：层次、阅读路径、权威出处
│   ├── architecture.md        # 任务文档：层次与保证
│   ├── verification.md        # 任务文档：构建、审计、故障定位
│   ├── faq.md                 # 任务文档：范围、严谨性、许可
│   ├── glossary.md            # 任务文档：术语
│   ├── domains/               # 参考层：逐域页面及其索引
│   ├── ASSUMPTION_LEDGER.md   # 参考层：前提账目
│   └── zh-CN/                 # 首页与核心页面的中文译本
├── ChemPaperLib/              # 核心可复用库，每域一个目录
│   ├── Meta/                  # 类型化的域、条目类型、状态与公理配置
│   ├── Megatheorems/          # 已登记上游公理及其审计注册表
│   └── <Domain>/              # 按域分组的已验证模块
├── Papers/                    # 逐套件零 sorry 形式化与对齐说明
├── Conjectures/               # 前沿猜想套件、LaTeX 伴随论文与 DERIVATION.md 推导导读
├── ComparatorChallenges/      # 最小导入的自包含验证目标
├── vendor/                    # vendored、独立编译的 Apache-2.0 模块
└── scripts/                   # 构建、目录审计与内核验证
```

## 贡献

工作沿两条明确的路径划分。**地基**指已知但尚未在本仓形式化的定理：或为一个核心库模块，或以最小形式陈述、供外部读者独立重证的经典定理（[`ComparatorChallenges/`](ComparatorChallenges/README.zh-CN.md)）。**问题**指文献中确实未解决、且在入库前经一手文献核验的问题（[`Conjectures/`](Conjectures/README.zh-CN.md)）。已知定理绝不标为猜想，开放问题绝不写成“等待形式化”，也不会为了构建通过而被公理化。

第一版地基目录已经结项：其余目标或已毕业进入 `ChemPaperLib/`，或被标记为超出范围，因此这类贡献从登记一个新的目录条目开始，而不是认领已有条目。流程与 PR 检查清单见 [`CONTRIBUTING.zh-CN.md`](CONTRIBUTING.zh-CN.md)；若形式化借助 AI，另需遵守 [`AI-POLICY.zh-CN.md`](AI-POLICY.zh-CN.md)。两条规则处处适用：每个已证条目必须在 `standard_only` 公理配置下零 `sorry` 编译通过，且任何结论在 `scripts/check_repo.py` 通过之前不得称为已验证。

## 相关项目

- [`FormalChemGen`](https://github.com/FormalChem/FormalChemGen)：同组织下的配套仓库（Apache-2.0，v0.0 骨架），承载下游机理枚举、变异与数值仿真工具以消费 `ChemPaperLib`；FormalChem 本身不依赖它。
- [`FormalControl`](https://github.com/FormalControl/FormalControl)（核心库 `ControlPaperLib`）与 [`FormalControlGen`](https://github.com/FormalControl/FormalControlGen)：控制理论姐妹仓，Apache-2.0，对齐同一 Lean 工具链与同套 CI 及审计规范。属相关工作，FormalChem 不对其做验证或背书。

## 许可

采用 **Apache License 2.0**（见 [LICENSE](LICENSE)），与 Mathlib 及 Lean 4 科学形式化生态兼容。

## 引用

若基于 FormalChem 开展工作，请按 [`CITATION.cff`](CITATION.cff) 引用，或使用 [`PAPERS.zh-CN.md`](PAPERS.zh-CN.md) 中各篇伴随论文的永久 Zenodo DOI。

伴随论文与推导文档采用双版本署名约定：

- **GitHub 归档与仓库记录：** `Gemini, Claude, GPT, Keqin Hu` —— 如实记录 AI 辅助形式化工作流及人工统筹与审查。
- **学术署名与责任主体：** `Keqin Hu`（Oasis Era，`hkq@lvzhou.tech`）在 Zenodo 归档及外部学术投稿中承担全部学术责任、内容把关与通信联络。
