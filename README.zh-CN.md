# FormalChem 与 ChemPaperLib

> 中文译本，对应英文 [`README.md`](README.md)，以英文版为准。
> 同步标记：与英文页同提交维护。

**FormalChem** 在 **Lean 4**（基于 Mathlib）上形式化化学的理论与数学基础。项目范围覆盖物理化学、有机与无机化学、分析化学、高分子与软物质、放射与核化学、计算化学、环境与地球化学以及化学工程；**当前已验证的覆盖范围更窄**，以下述数字为准。

可复用的核心库为 **`ChemPaperLib`**。

> **当前状态：** **538 条内核验证定理**、**43 个目录条目**，构建于 **Lean 4.36.0 / Mathlib `v4.36.0`**。所有条目状态为 `proved`，公理配置为 `standard_only`（`propext`、`Classical.choice`、`Quot.sound`），零 `sorry`。已点亮 **19 个科学学科域中的 14 个**，另加 `Meta` 基础设施命名空间；剩余 5 个域属于正在推进的 Milestone 3 Wave 3（见 [`ROADMAP.zh-CN.md`](ROADMAP.zh-CN.md)）。下列数字取自 [`formalization.yaml`](formalization.yaml)；`scripts/check_repo.py` 校验 [`STATEMENTS.md`](STATEMENTS.md) 与 [`PROOFS.md`](PROOFS.md) 在条目 ID、域、路径、状态、公理配置与定理集合上与之相符（不比较行序与 `Statement / Target` 文字）；本页覆盖表与域目录由人工维护并经审查。

---

## 这个仓库解决什么问题

化学有成熟的数学传统——热力学恒等式、反应网络理论、微动力学模型、光谱选择定则——但几乎没有被机器校验过。FormalChem 提供一套共享的 Lean 4 基础，使化学结论可以被精确陈述、一次证明、跨子学科复用，而不是各自孤立重推。

四条基本约定：

- **统一分类，全学科覆盖。** 19 个科学域对齐 IUPAC 分部与 ACS 技术分类，加 `Megatheorems`、`Meta` 两个基础设施命名空间，共 21 域，登记于 [`formalization.yaml`](formalization.yaml)，并在 [`ChemPaperLib/Meta/Status.lean`](ChemPaperLib/Meta/Status.lean) 中有对应的 Lean 枚举定义。域、条目类型、状态与公理配置都是类型化的，不是自由文本标签。
- **假设显式化。** 经验内容——理想溶液、准稳态近似、平均场侧向相互作用、Born–Oppenheimer 近似、恒定相对挥发度——一律作为数据传入：或为类型化的 `ModelAssumptions` 等结构作为前提，或为承载适用范围约束的参数记录。模块若有模块文档字符串或 `## ModelAssumptions` 小节，会以文字复述；域目录按域汇总。
- **公理受控。** 只允许 Lean/Mathlib 的三条基础公理。任何额外公理必须在 [`ChemPaperLib/Megatheorems/`](ChemPaperLib/Megatheorems/README.zh-CN.md) 登记、审计并追踪消解；CI 禁止在注册公理上挂全局自动化属性，以降低其借战术搜索静默进入无关证明的风险。
- **陈述与证明分离。** 论文套件、开放猜想（[`Conjectures/`](Conjectures/README.zh-CN.md)）与自包含验证目标（[`ComparatorChallenges/`](ComparatorChallenges/README.zh-CN.md)）各自保留精简的陈述文件与独立的证明实现，外部审稿人可以直接读到"究竟断言了什么"，并用同一类型签名重新证明。

与同生态 Lean 4 项目的互操作是欢迎的，但从不预设：见 [`ROADMAP.zh-CN.md`](ROADMAP.zh-CN.md) 中的上游评估与独立复现政策。目前只有 Mathlib 与 [`vendor/openai-math-persistence/`](vendor/openai-math-persistence/ATTRIBUTION.md) 中经独立编译的持久性（persistence）模块属于已验证依赖；路线图中提到的其他项目均为待评估对象，**不**构成 FormalChem 的验证背书。

## 两条参与路径

工作分为**地基**与**问题**，目录里明确区分：

- **地基**——已知但尚未在本仓形式化的定理。包括待建的核心模块（`kind: core_library`，通常 `planned`），以及以最小形式陈述、供外部重新证明的经典定理（`ComparatorChallenges/`，`kind: comparator`，`statement_audited`）。
- **问题**——文献中确实未解决、且在入库前经一手文献核验的问题（`Conjectures/`，`kind: conjecture`，`statement_audited`）。

已知定理绝不标为猜想，开放问题绝不写成"等待形式化"，也不会为了构建通过而被公理化。细节与流程见 [`CONTRIBUTING.zh-CN.md`](CONTRIBUTING.zh-CN.md) 的「两条参与路径」一节。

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

**第 1 层 —— 数学与系统底座**

| 学科域 | 条目 | 定理 | 状态 |
|---|---|---|---|
| `Foundations` | 4 | 49 | 已验证 |
| `Dynamics` | 1 | 2 | 已验证 |
| `Meta` | 1 | 2 | 已验证 |
| `Megatheorems` | 0 | 0 | 注册表为空 |
| *本层合计* | *6* | *53* | |

**第 2 层 —— 核心物理与理论化学**

| 学科域 | 条目 | 定理 | 状态 |
|---|---|---|---|
| `Thermodynamics` | 6 | 66 | 已验证 |
| `Kinetics` | 7 | 33 | 已验证 |
| `SpectroscopyAndPhotochemistry` | 2 | 51 | 已验证 |
| `Structure` | — | — | Wave 3 |
| `QuantumChemistry` | — | — | Wave 3 |
| `StatisticalMechanics` | — | — | Wave 3 |
| *本层合计* | *15* | *150* | |

**第 3 层 —— 化学分支与计算**

| 学科域 | 条目 | 定理 | 状态 |
|---|---|---|---|
| `AnalyticalChemistry` | 3 | 48 | 已验证 |
| `Biochemistry` | 3 | 44 | 已验证 |
| `NuclearAndRadiochemistry` | 2 | 41 | 已验证 |
| `ComputationalChemistry` | 2 | 20 | 已验证 |
| `OrganicAndInorganic` | — | — | Wave 3 |
| *本层合计* | *10* | *153* | |

**第 4 层 —— 材料、界面与应用化学**

| 学科域 | 条目 | 定理 | 状态 |
|---|---|---|---|
| `ChemicalEngineering` | 3 | 47 | 已验证 |
| `EnvironmentalAndGeochemistry` | 2 | 44 | 已验证 |
| `PolymerAndSoftMatter` | 2 | 38 | 已验证 |
| `Electrochemistry` | 3 | 37 | 已验证 |
| `SurfaceAndCatalysis` | 2 | 16 | 已验证 |
| `MaterialsAndSolidState` | — | — | Wave 3 |
| *本层合计* | *12* | *182* | |

按条目类型：core `ChemPaperLib` 模块 37 条（505 定理）、论文套件 4 条（31）、猜想 1 条（1）、comparator 挑战 1 条（1）。逐模块范围、假设与剩余缺口见 [`docs/zh-CN/domains.md`](docs/zh-CN/domains.md)；定理级清单见 [`PROOFS.md`](PROOFS.md)。

## 文档入口

中文页与英文页在同一次提交内维护，英文为准。

| 文档 | 内容 |
|---|---|
| [`docs/zh-CN/README.md`](docs/zh-CN/README.md) | 文档索引与按角色的阅读路径 |
| [`docs/zh-CN/architecture.md`](docs/zh-CN/architecture.md) | 层次边界、目录结构、状态词汇、CI 校验链 |
| [`docs/zh-CN/verification.md`](docs/zh-CN/verification.md) | 本地复现与全部内核校验 |
| [`docs/zh-CN/domains.md`](docs/zh-CN/domains.md) | 21 域矩阵：已验证模块、假设、待补缺口 |
| [`docs/zh-CN/glossary.md`](docs/zh-CN/glossary.md) | 化学与 Lean 术语 |
| [`docs/zh-CN/faq.md`](docs/zh-CN/faq.md) | 范围、严谨性与贡献常见问题 |
| [`ROADMAP.zh-CN.md`](ROADMAP.zh-CN.md) | 阶段计划、上游政策、生态与远期方向 |
| [`CONTRIBUTING.zh-CN.md`](CONTRIBUTING.zh-CN.md) | 贡献流程与 PR 检查清单 |
| [`AI-POLICY.zh-CN.md`](AI-POLICY.zh-CN.md) | AI 辅助形式化的强制要求 |
| [`STATEMENTS.md`](STATEMENTS.md)、[`PROOFS.md`](PROOFS.md) | 陈述与证明索引（机器同步，保持英文） |

英文原文：[README.md](README.md) 与 [`docs/`](docs/README.md)。

## 仓库结构

```text
FormalChem/
├── README.md                  # 英文首页（为准）
├── README.zh-CN.md            # 本页
├── ROADMAP.md                 # 阶段、上游政策、生态
├── CONTRIBUTING.md            # 如何贡献
├── AI-POLICY.md               # AI 辅助形式化政策
├── STATEMENTS.md              # 陈述索引（机器同步）
├── PROOFS.md                  # 证明索引（机器同步）
├── formalization.yaml         # 条目与声明的权威目录
├── lean-toolchain             # 固定 Lean 4 工具链
├── lakefile.toml              # Lake 构建配置
├── docs/                      # 架构、验证、域目录、术语、FAQ
│   └── zh-CN/                 # 上述五页与索引的中文译本
├── ChemPaperLib/              # 核心可复用库，每域一个目录
│   ├── Meta/                  # 类型化的域、条目类型、状态与公理配置
│   ├── Megatheorems/          # 已登记上游公理及其审计注册表
│   └── <Domain>/              # 按域分组的已验证模块
├── Papers/                    # 逐套件零 sorry 形式化与对齐说明
├── Conjectures/               # 经审查的开放问题陈述
├── ComparatorChallenges/      # 最小导入的自包含验证目标
├── vendor/                    # vendored、独立编译的 Apache-2.0 模块
└── scripts/                   # 构建、目录审计与内核验证
```

## 许可

采用 **Apache-2.0**（见 [LICENSE](LICENSE)），与 Mathlib 及 Lean 4 科学形式化生态兼容。
