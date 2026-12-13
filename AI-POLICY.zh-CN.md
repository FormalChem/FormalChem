# AI 辅助形式化与验证政策

> 中文译本，对应英文 [`AI-POLICY.md`](AI-POLICY.md)，以英文版为准。
> 同步标记：与英文页同提交维护。

FormalChem 面向 AI 辅助工作设计，并要求它与人类工作遵守同一标准。本文件说明任何贡献者——人或模型——必须满足什么，写法以可执行而非可解释为准。

## 允许的公理

只有 `propext`、`Classical.choice`、`Quot.sound`。其他任何公理必须登记在 [`ChemPaperLib/Megatheorems/`](ChemPaperLib/Megatheorems/README.zh-CN.md)，附出处、理由、消解状态与审查记录。目标论文的新引理永不可公理化，任何物理近似都不得编码为公理。注册表当前为空。

## 被主张结论的必要性质

1. **零 `sorry`。** 任何列在 [`PROOFS.md`](PROOFS.md) 或 `formalization.yaml` 中标记 `status: proved` 的条目，必须无 `sorry`、无 `admit` 地编译。源码扫描与内核审计各自独立检查这一点。
2. **公理依赖落在声明档位内。** 对 `proved` 条目，其传递公理依赖必须落在 `axioms` 档位允许的集合内——`standard_only` 只允许 `propext`、`Classical.choice`、`Quot.sound`，`megatheorems` 另允许注册表中的活跃条目。`sorryAx`、`Lean.ofReduceBool`、`Lean.trustCompiler` 在任何档位下都被拒绝。
3. **自有定义。** `verified_declarations` 中的每个声明必须作为 `theorem` 存在、定义于目录具名的模块，并位于条目自身的 `path` 内（陈述与证明分开时位于 `proof_path` 内）。引用上游定理不构成贡献。
4. **陈述不可被悄悄改动。** `scripts/statement_hashes.json` 固定匹配 `STATEMENT_GLOBS` 四条非递归模式的文件——`Conjectures/*.lean`、`Conjectures/*/Statement.lean`、`ComparatorChallenges/*.lean`、`Papers/*/Statement.lean`——并由 `scripts/check_repo.py` 逐个校验摘要。不含顶层 `Statement.lean` 的套件（例如 `Conjectures/Mohar/`）不在锁内。自动化证明修复只能改证明体。改动被锁陈述是允许的，但必须在同一提交内更新锁，并作为"陈述变更"而非"证明变更"接受审查。
5. **显式假设。** 经验与范围内容属于作为假设传入的类型化结构，不得进入定义，也不得作为未声明前提。
6. **语义忠实。** 陈述必须表达化学想说的事。这是内核无法检查的要求。

## 语义审查是强制的，且必须独立

类型检查证明的是"证明栖居某类型"，它无法确立"该类型就是预期模型"：空定义、不可满足的假设集、符号错误都能顺利通过类型检查。

因此，每个陈述、每个符合约定的假设结构、每次与文献的对照，都必须在条目到达 `statement_audited` 之前、以及在任何条目被描述为已证之前，通过独立语义审查。审查由未参与生成该陈述的人完成。

对 AI 辅助工作，这有一条直接后果：**生成证明的模型不是该证明陈述的审查者。** 生成与审查必须分离，且不能因为证明编译通过或结果看起来合理就免除审查。

`formalization.yaml` 用 `semantic_audit_record` 记录该审查，`scripts/check_repo.py` 要求 `statement_audited` 条目提供该字段。对 `proved` 条目，检查器不要求该字段；Tier-0 `proved` 条目的公开双模型独立语义审计记录保存在 [`docs/zh-CN/SEMANTIC_AUDIT.md`](docs/zh-CN/SEMANTIC_AUDIT.md)（当前 39 条 Tier-0 条目中 20 条通过、1 条标记 `needs_revision`），其余未审计 `proved` 条目仍为**待核定**。全部八条 `statement_audited` 条目（七条 comparator 挑战与 `CONJ-SquareLatticeSAW`）均带有 `semantic_audit_record` 字段。

## 关于外部工作的主张

[上游政策](ROADMAP.zh-CN.md) 是权威表述：它规定外部 Lean 库、证明或预印本在什么条件下可以被描述为经 FormalChem 验证、或用于把条目提升为 `proved`。在条件满足之前，只能作为"上游报告"引用，不得暗示已验证。

永远不得声称或暗示未验证的外部结论已在本仓复现。永远不得把计划中或仅配置好的检查说成已执行。

## Agent 操作契约

在本仓库工作的 agent 必须：

1. **先读后写。** `formalization.yaml` 是权威来源，散文文档是它的视图。不要从散文推断计数、状态或域归属。
2. **保持索引的机器形态。** `STATEMENTS.md` 与 `PROOFS.md` 各自恰好一张固定表头的表。不要新增第二张表，不要在代码围栏之外放置含 `|` 的行，不要手工编辑定理列表——按 `verified_declarations` 重新生成该行，让检查器确认。
3. **用真实检查器验证。** `bash scripts/build_all.sh` 与带公理审计的 `python3 -B scripts/check_repo.py`，再加上针对所涉声明的 `scripts/verify_axioms.sh`。`--skip-axioms` 仅用于迭代。
4. **遵守层次方向。** 核心 `ChemPaperLib` 模块不得导入 `Papers`、`Conjectures`、`ComparatorChallenges`。
5. **保持树内无私有数据。** 不得有个人绝对路径、凭据、令牌、内部治理文件、内部线程标识或个人姓名。CI 用固定模式扫描每个已跟踪文件——私钥块、令牌格式、个人绝对路径、内部线程标识与少量私有文件名。散文中的个人姓名不在这些模式匹配范围内，因此仍属审查责任，不是机器保证。
6. **如实报告结果。** 某项检查没跑就说明没跑；结论是 `statement_audited` 而非 `proved` 就如实写。不要把部分或计划状态描述为完成。
7. **不提升自己无法辩护的状态。** 状态是别人会去引用的主张。

agent 不得：

- 为了让构建通过而引入 `axiom`、`sorry`、`admit`、`unsafe`、`implemented_by`、`native_decide`、`import all`、`@[csimp]` 或 `@[extern]`；
- 为迁就已有证明而削弱假设、收窄结论或修改定义——除非该修改本身重新经过审查并公开说明；
- 给公理加全局自动化属性；
- 在上游政策尚未满足时采纳外部库；
- 把外部项目描述为已验证，或把预印本描述为已同行评议。

## 署名与许可

贡献以 Apache-2.0 接受。vendored 代码保留其上游许可与署名，附固定 commit SHA 与逐文件源码映射，如 [`vendor/openai-math-persistence/ATTRIBUTION.md`](vendor/openai-math-persistence/ATTRIBUTION.md)。AI 辅助不改变作者身份或许可要求。

## 审查记录

检查器要求每条 `statement_audited` 条目提供非空的 `semantic_audit_record`。当前八份记录写明审查范围与结论，并标明为独立、跨模型审查；审查者身份与日期为待核定，记录中并未保存。对 `proved` 条目，目录不要求 `semantic_audit_record`；Tier-0 `proved` 条目的公开双模型独立语义审计记录保存在 [`docs/zh-CN/SEMANTIC_AUDIT.md`](docs/zh-CN/SEMANTIC_AUDIT.md)（当前 39 条中 20 条通过、1 条标记 `needs_revision`），其余未审计 `proved` 条目仍为**待核定**。
