# FormalChem 与 ChemPaperLib

> 中文译本，对应英文 [`README.md`](README.md)，以英文版为准。
> 同步标记：与英文页同提交维护。

**FormalChem** 在 **Lean 4**（基于 Mathlib）上形式化化学的理论与数学基础。项目范围覆盖物理化学、有机与无机化学、分析化学、高分子与软物质、放射与核化学、计算化学、环境与地球化学以及化学工程；**当前已验证的覆盖范围更窄**，以下述数字为准。

可复用的核心库为 **`ChemPaperLib`**。

> **当前状态：** **1,071 条内核验证定理**、**76 个已证条目**，构建于 **Lean 4.36.0 / Mathlib `v4.36.0`**。所有已证条目的公理配置为 `standard_only`（`propext`、`Classical.choice`、`Quot.sound`），零 `sorry`。另有 8 个条目处于 `statement_audited`：18 个已审声明，包括八个尚未证明的一般命题与十个见证及健全性引理，均哈希锁定；登记簿共跟踪 **84 个条目**。**19 个科学学科域全部覆盖**，另加 `Meta` 基础设施命名空间；`Megatheorems` 未登记任何公理。下列数字取自 [`formalization.yaml`](formalization.yaml)；`scripts/check_repo.py` 校验 [`STATEMENTS.md`](STATEMENTS.md) 与 [`PROOFS.md`](PROOFS.md) 在条目 ID、域、路径、状态、公理配置与定理集合上与之相符（不比较行序与 `Statement / Target` 文字）；本页覆盖表与域目录由人工维护并经审查。

---

## 这个仓库解决什么问题

化学有成熟的数学传统——热力学恒等式、反应网络理论、微动力学模型、光谱选择定则——但几乎没有被机器校验过。FormalChem 提供一套共享的 Lean 4 基础，使化学结论可以被精确陈述、一次证明、跨子学科复用，而不是各自孤立重推。

四条基本约定：

- **统一分类，全学科覆盖。** 19 个科学域对齐 IUPAC 分部与 ACS 技术分类，加 `Megatheorems`、`Meta` 两个基础设施命名空间，共 21 域，登记于 [`formalization.yaml`](formalization.yaml)，并在 [`ChemPaperLib/Meta/Status.lean`](ChemPaperLib/Meta/Status.lean) 中有对应的 Lean 枚举定义。域、条目类型、状态与公理配置都是类型化的，不是自由文本标签。
- **假设显式化。** 经验内容——理想溶液、准稳态近似、平均场侧向相互作用、Born–Oppenheimer 近似、恒定相对挥发度——一律作为数据传入：或为类型化的 `ModelAssumptions` 等结构作为前提，或为承载适用范围约束的参数记录。模块若有模块文档字符串或 `## ModelAssumptions` 小节，会以文字复述；域目录按域汇总。
- **公理受控。** 只允许 Lean/Mathlib 的三条基础公理。任何额外公理必须在 [`ChemPaperLib/Megatheorems/`](ChemPaperLib/Megatheorems/README.zh-CN.md) 登记、审计并追踪消解；CI 在 `ChemPaperLib/Megatheorems/` 下的文件中，拦截施加于扫描器所识别公理的名单内全局自动化属性。
- **陈述与证明。** 论文套件与自包含验证目标（[`ComparatorChallenges/`](ComparatorChallenges/README.zh-CN.md)）设有专门的陈述文件，与证明实现分开，外部审稿人可以直接读到"究竟断言了什么"，并用同一类型签名重新证明；挑战文件也可以在其一般命题之外带一个已证见证。猜想路线（[`Conjectures/`](Conjectures/README.zh-CN.md)）收录陈述与形式化结果，部分套件在同一模块中陈述并证明定理。

与同生态 Lean 4 项目的互操作是欢迎的，但从不预设：见 [`ROADMAP.zh-CN.md`](ROADMAP.zh-CN.md) 中的上游评估与独立复现政策。当前依赖为固定版本的 Mathlib 与作为 `GACPersistence` 编译的 vendored 持久性模块（[`vendor/openai-math-persistence/`](vendor/openai-math-persistence/ATTRIBUTION.md)）；路线图中提到的其他项目均为待评估对象，**不**构成 FormalChem 的验证背书。

## 两条参与路径

工作分为**地基**与**问题**，目录里明确区分：

- **地基**——已知但尚未在本仓形式化的定理。包括待建的核心模块（`kind: core_library`，通常 `planned`），以及以最小形式陈述、供外部重新证明的经典定理（`ComparatorChallenges/`，`kind: comparator`，`statement_audited`）。
- **问题**——文献中确实未解决、且在入库前经一手文献核验的问题（`Conjectures/`，`kind: conjecture`，`statement_audited`）。

已知定理绝不标为猜想，开放问题绝不写成"等待形式化"，也不会为了构建通过而被公理化。细节与流程见 [`CONTRIBUTING.zh-CN.md`](CONTRIBUTING.zh-CN.md) 的「两条参与路径」一节。

## 项目走向

域级覆盖在分类层面已完整，接下来的工作是深度而非广度。[地基目录](catalog/README.md) 把这份深度逐条列出：20 个域共 **438 个地基模块目标**、**1,314 条核心定理陈述**，每条标注 `Starter`、`Intermediate` 或 `Hard`。其中没有任何一条被声称为已证。下面三档是长期目标，不是对现状的陈述：

| 档 | 模块数 | 核心定理目标（每模块 3 条） | 预计内核验证声明数 |
|---|---|---|---|
| **第一档 —— 经典教材主干** | 600–800 | 1,800–2,400 | 8,000–12,000 |
| **第二档 —— 研究级可形式化化学** | 1,500–2,500 | 4,500–7,500 | 20,000–40,000 |
| **第三档 —— 真正未决问题** | 50–150 条经审查的猜想 | 每条一个陈述 | 由 `Conjectures/` 跟踪 |

两个定理数测的不是同一件事：`key_theorems` 是目录自身的枚举，每模块固定三条目标陈述，因此当前 438 个模块给出 1,314 条；较大的那个数估计的是完成后的库在 `verified_declarations` 中登记的规模，因为每个模块还会带支撑引理与辅助构造。目录今天仍低于第一档：438 个模块对 600 的下限。

目录与登记簿分开存放是刻意的。[`formalization.yaml`](formalization.yaml) 是登记簿——当前 84 个条目中 76 条为 `proved`、8 条为 `statement_audited`，校验器接受文档列出的四种状态；政策把成批的地基路线图放在 `catalog/` 而非这里——因此保持精小而可核验；[`catalog/domains/<Domain>.yaml`](catalog/domains/) 保存地基模块目标，每域一个文件，记录的是意图而非证据。同一个模块不得同时出现在两处。二者都与 [`ComparatorChallenges/`](ComparatorChallenges/README.zh-CN.md)（经典硬定理，供独立重新证明）和 [`Conjectures/`](Conjectures/README.zh-CN.md)（猜想路线陈述与形式化）严格区分。见 [`CONTRIBUTING.zh-CN.md`](CONTRIBUTING.zh-CN.md) 的两条参与路径。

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

## 覆盖概览

21 个登记命名空间按四层呈现，分类本身不变。`Dynamics` 归入系统底座：它提供的是前向轨迹词汇、不变性与 Lyapunov 工具，被多个域复用，而不属于某个化学分支。

**第 1 层 —— 数学与系统底座**（8 条目，83 定理）

| 学科域 | 条目 | 已证定理 | 已审陈述 |
|---|---|---|---|
| `Foundations` | 5 | 64 | 0 |
| `Dynamics` | 2 | 17 | 0 |
| `Meta` | 1 | 2 | 0 |
| `Megatheorems` | 0 | 0 | 0 |

**第 2 层 —— 核心物理与理论化学**（34 条目，403 定理，10 条已审陈述）

| 学科域 | 条目 | 已证定理 | 已审陈述 |
|---|---|---|---|
| `Structure` | 5 | 102 | 2 |
| `Thermodynamics` | 8 | 81 | 2 |
| `Kinetics` | 10 | 72 | 2 |
| `SpectroscopyAndPhotochemistry` | 3 | 66 | 0 |
| `StatisticalMechanics` | 4 | 43 | 2 |
| `QuantumChemistry` | 4 | 39 | 2 |

**第 3 层 —— 化学分支与计算**（17 条目，252 定理）

| 学科域 | 条目 | 已证定理 | 已审陈述 |
|---|---|---|---|
| `AnalyticalChemistry` | 4 | 63 | 0 |
| `Biochemistry` | 4 | 59 | 0 |
| `NuclearAndRadiochemistry` | 3 | 56 | 0 |
| `OrganicAndInorganic` | 3 | 39 | 0 |
| `ComputationalChemistry` | 3 | 35 | 0 |

**第 4 层 —— 材料、界面与应用化学**（25 条目，333 定理，8 条已审陈述）

| 学科域 | 条目 | 已证定理 | 已审陈述 |
|---|---|---|---|
| `Electrochemistry` | 6 | 73 | 2 |
| `PolymerAndSoftMatter` | 6 | 68 | 6 |
| `ChemicalEngineering` | 4 | 62 | 0 |
| `EnvironmentalAndGeochemistry` | 3 | 59 | 0 |
| `MaterialsAndSolidState` | 3 | 40 | 0 |
| `SurfaceAndCatalysis` | 3 | 31 | 0 |

按条目类型：core `ChemPaperLib` 模块 67 条（929 定理）、论文套件 6 条（76）、猜想 3 条（65 条已证：两个已证条目加一个 `statement_audited`）、comparator 挑战 8 条（1 条已证 + 7 条 `statement_audited`）。逐模块范围、假设与剩余缺口见 [`docs/zh-CN/domains.md`](docs/zh-CN/domains.md)；定理级清单见 [`PROOFS.md`](PROOFS.md)。

## 文档入口

中文页与英文页在同一次提交内维护，英文为准。

| 文档 | 内容 |
|---|---|
| [`docs/zh-CN/README.md`](docs/zh-CN/README.md) | 文档索引与按角色的阅读路径 |
| [`docs/zh-CN/architecture.md`](docs/zh-CN/architecture.md) | 层次边界、目录结构、状态词汇、CI 校验链 |
| [`docs/zh-CN/verification.md`](docs/zh-CN/verification.md) | 本地复现与全部内核校验 |
| [`docs/zh-CN/domains.md`](docs/zh-CN/domains.md) | 21 域矩阵：已验证模块、假设、待补缺口 |
| [`catalog/README.md`](catalog/README.md) | 地基目录：438 个模块目标及其陈述、前置与难度 |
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

## 许可

采用 **Apache-2.0**（见 [LICENSE](LICENSE)），与 Mathlib 及 Lean 4 科学形式化生态兼容。
