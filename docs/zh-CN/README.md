# 文档

> English: [`../README.md`](../README.md)。英文页为准；两页在同一次提交内维护。

FormalChem 的文档分三层，每页只属于其中一层。每页说明自己对什么内容负责，其余内容以链接指向负责它的页面；任何一页都不重复另一页的内容。

| 层 | 用途 | 页面 |
|---|---|---|
| **首页** | 项目定位、生成数字、上手方式 | [`../../README.zh-CN.md`](../../README.zh-CN.md) |
| **任务文档** | 每页回答一类问题 | [`architecture.md`](architecture.md)、[`verification.md`](verification.md)、[`faq.md`](faq.md)、[`glossary.md`](glossary.md)、[`../../CONTRIBUTING.zh-CN.md`](../../CONTRIBUTING.zh-CN.md)、[`../../AI-POLICY.zh-CN.md`](../../AI-POLICY.zh-CN.md)、[`../../ROADMAP.zh-CN.md`](../../ROADMAP.zh-CN.md)、[`../../catalog/README.md`](../../catalog/README.md) |
| **参考层** | 穷举“有什么” | [`domains/README.md`](domains/README.md)、[`ASSUMPTION_LEDGER.md`](ASSUMPTION_LEDGER.md)、[`../../PAPERS.zh-CN.md`](../../PAPERS.zh-CN.md)、[`../../STATEMENTS.md`](../../STATEMENTS.md)、[`../../PROOFS.md`](../../PROOFS.md) |

随登记簿变动的计数一律由生成得出，不手写。文档构建从 [`formalization.yaml`](../../formalization.yaml) 与逐域目录文件计算本页组中的带标记数据块并原地重写，因此这类计数不会与它所描述的来源脱节。数据块承载这些计数与枚举行；块之外的行文由人工维护：它说明一条结果讲的是什么，且不自行给出随登记簿变动的计数。有三类数字仍写在正文里，因为登记簿不会改变它们——已关闭的第一版目录记录（多少模块毕业、多少条标为超出范围）、长期档位固定的覆盖目标，以及前提台账自身对 `ChemPaperLib/**/*.lean` 的提取总量，后者在该页内给出、推导并对平。第四类在本页组之下：`Conjectures/` 与 `Papers/` 下每个套件只陈述该套件自身的数字，随该套件审查时记录，其 README 即是这项记录。

## 语言约定

英文页为准。首页与核心页面提供简体中文译本——[`../../README.zh-CN.md`](../../README.zh-CN.md)、本页、架构、验证、FAQ、术语表与逐域索引——每一对页面在同一次提交内更新，中文正文中的技术术语保留英文。逐域页面与 `Conjectures/` 各套件 README 只有英文，唯一的例外早于本政策：`Conjectures/Mohar` 保留其中文译本。六个 `Papers/` 套件为双语，维持现状。[`../../STATEMENTS.md`](../../STATEMENTS.md) 与 [`../../PROOFS.md`](../../PROOFS.md) 同样只有英文：检查器按固定文件名读取这两份索引，一份权威索引比两份必须互相比对的索引更容易保持正确。

## 按角色的阅读路径

**化学与化工研究者。** [首页的覆盖表](../../README.zh-CN.md#覆盖)显示哪些登记命名空间已有验证内容。逐域页面（[索引](domains/README.md)）逐域记录验证了哪些模块、这些模块确立了哪些结论，以及结论依赖哪些假设；[`ASSUMPTION_LEDGER.md`](ASSUMPTION_LEDGER.md) 按结构体逐条给出同一批前提，并说明前提被违反时哪些声明失效。查找单条结论时，[`../../PROOFS.md`](../../PROOFS.md) 按声明全名列出已验证声明，[`../../PAPERS.zh-CN.md`](../../PAPERS.zh-CN.md) 按论文索引伴随论文及其 DOI。[地基目录](../../catalog/README.md)记录第一版结项状态，[`../../ROADMAP.zh-CN.md`](../../ROADMAP.zh-CN.md) 说明长期计划。

**Lean / Mathlib 使用者。** [`architecture.md`](architecture.md) 说明层次边界、目录结构与检查器强制的导入方向；[`verification.md`](verification.md) 给出确切的构建与审计命令；[`../../PROOFS.md`](../../PROOFS.md) 列出 `proved` 条目的已验证声明，未被任何条目登记的辅助引理不在索引之内。

**审稿人或质疑者。** [`verification.md`](verification.md) 说明内核审计确立了什么、不确立什么；[`../../AI-POLICY.zh-CN.md`](../../AI-POLICY.zh-CN.md) 说明类型检查之外还要求语义审查，以及为什么“类型正确但模型取错”的定理在化学上仍然是错的。[`../../ComparatorChallenges/`](../../ComparatorChallenges/README.zh-CN.md) 的存在是为了让头条结论能从最小陈述被重新证明。

**贡献者。** [`../../CONTRIBUTING.zh-CN.md`](../../CONTRIBUTING.zh-CN.md) 讲流程与 PR 检查清单，[`../../AI-POLICY.zh-CN.md`](../../AI-POLICY.zh-CN.md) 讲完整性规则，[`domains/README.md`](domains/README.md) 告诉你题目归哪个域。[地基目录](../../catalog/README.md) 讲如何新增目录条目或提出新模块；第一版地基目录已经结项，需要认领的工作即由你自己先登记的工作。

**AI Agent。** 动手前先读 [`../../AI-POLICY.zh-CN.md`](../../AI-POLICY.zh-CN.md) 与 [`verification.md`](verification.md)。`formalization.yaml` 是机器可读的权威来源，散文文档由它派生。从[地基目录](../../catalog/README.md)认领的工作与其他贡献适用同一套规则：目录条目描述的是意图，只有条目毕业之后才构成关于本仓的主张。

## 页面索引

**首页**

| 页面 | 回答什么问题 |
|---|---|
| [`../../README.zh-CN.md`](../../README.zh-CN.md) | FormalChem 是什么、验证了什么、如何上手 |

**任务文档**

| 页面 | 回答什么问题 |
|---|---|
| [`architecture.md`](architecture.md) | 仓库如何分层，每层保证什么 |
| [`verification.md`](verification.md) | 如何在本地复现全部结论，检查会拦下什么 |
| [`faq.md`](faq.md) | 范围、严谨性、许可与贡献方面的常见问题 |
| [`glossary.md`](glossary.md) | 这里的化学与 Lean 术语是什么含义 |
| [`../../CONTRIBUTING.zh-CN.md`](../../CONTRIBUTING.zh-CN.md) | 如何贡献，PR 检查清单要求什么 |
| [`../../AI-POLICY.zh-CN.md`](../../AI-POLICY.zh-CN.md) | 类型检查之外，AI 辅助形式化还须满足什么 |
| [`../../ROADMAP.zh-CN.md`](../../ROADMAP.zh-CN.md) | 计划做什么、上游项目如何评估、FormalChem 明确不做什么 |
| [`../../catalog/README.md`](../../catalog/README.md) | 第一版地基目录覆盖了哪些模块、如何毕业，以及第一版之后如何扩展 |

**参考层**

| 页面 | 回答什么问题 |
|---|---|
| [`domains/README.md`](domains/README.md) | 有哪些逐域页面，每页记录什么 |
| [`../domains/<Domain>.md`](../domains/README.md) | 这个域验证了什么，在哪些假设之下 |
| [`ASSUMPTION_LEDGER.md`](ASSUMPTION_LEDGER.md) | 每条结论依赖哪些前提、前提有多强、前提被违反时哪些结论失效 |
| [`../../PAPERS.zh-CN.md`](../../PAPERS.zh-CN.md) | 有哪些伴随论文、推导导读与 `Papers/` 套件，各自的 DOI 是什么 |
| [`../../PROOFS.md`](../../PROOFS.md) | 哪些声明经过内核验证，处于哪种公理配置 |
| [`../../STATEMENTS.md`](../../STATEMENTS.md) | 论文、猜想与 comparator 条目究竟陈述了什么 |

逐域页面本身为英文：计数与条目表由登记簿生成，其下的人工说明不自行给出计数；本页与任何散文页都不复述这些数字，见各页的数据块。

## 单一事实来源

| 事实 | 权威出处 |
|---|---|
| 条目、状态、公理配置、已声明定理 | [`formalization.yaml`](../../formalization.yaml) |
| 页面中引用的全部数字 | 由 `scripts/docs_build.py` 从 `formalization.yaml` 与 `catalog/domains/*.yaml` 写入的 `generated:` 数据块 |
| 单个域内验证了什么、有哪些条目 | [`../domains/<Domain>.md`](../domains/README.md)：计数与条目表由登记簿生成；其下的假设说明由人工撰写 |
| 地基模块目标、其文献与难度 | [`catalog/domains/<Domain>.yaml`](../../catalog/README.md)，格式见 [`catalog/schema.yaml`](../../catalog/schema.yaml) |
| 定理级证明索引（按登记簿核对） | [`../../PROOFS.md`](../../PROOFS.md) |
| 论文、猜想与 comparator 的陈述目标 | [`../../STATEMENTS.md`](../../STATEMENTS.md) |
| 前提面：逐结构体的假设、层级与见证 | [`ASSUMPTION_LEDGER.md`](ASSUMPTION_LEDGER.md)，由 `ChemPaperLib/**/*.lean` 抽取并与 [`formalization.yaml`](../../formalization.yaml) 交叉核对 |
| 已登记公理 | [`../../ChemPaperLib/Megatheorems/registry.yaml`](../../ChemPaperLib/Megatheorems/registry.yaml) |
| 类型化域分类 | [`../../ChemPaperLib/Meta/Status.lean`](../../ChemPaperLib/Meta/Status.lean) |
| 构建与审计行为 | [`../../scripts/`](../../scripts) |

`scripts/check_repo.py` 会在索引行与登记簿在 ID、域、路径、状态、公理配置与定理集合上不一致时报错，因此这些字段不会静默漂移。`catalog/` 与其他受跟踪文件一样接受通用卫生扫描，但其 schema 与条目由审查把关、不由 CI 把关，且对一个还没有证明的目标谈不上内核审计。行序不参与比较，`STATEMENTS.md` 的 `Statement / Target` 文字只检查非空，所以那里的措辞仍需人工审查。
