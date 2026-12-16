# 常见问题

> 中文译本，对应英文 [`docs/faq.md`](../faq.md)，以英文版为准。
> 同步标记：与英文页同提交维护。

## 范围与方法

**这是化学计算引擎吗？** 不是。FormalChem 是证明库：它陈述并证明关于化学模型的数学结论，不做光谱计算、不跑模拟、不预测性质。数值与生成式工作在 [`docs/zh-CN/ROADMAP.md`](ROADMAP.md) 中规划为独立配套仓（`FormalChemGen`），不进本仓。

**为什么是 Lean 4 与 Mathlib？** 内核提供端到端信任：被检查的证明从公理到结论都被检查。Mathlib 提供化学赖以成立的分析、线性代数与凸性，因此精力可以放在建模化学而不是重建实分析。

**为什么要划分这么多域，而不是几篇论文？** 化学无法归约为单一形式体系：化学计量需要整数上的线性代数，微动力学需要 ODE 稳定性，选择定则需表示论，相稳定性需凸分析。域分类让覆盖与缺口都可读，也避免贡献被困在某篇论文的目录里。

**已验证定理意味着化学是对的？** 它意味着证明契合陈述。陈述是否契合化学是另一个问题，由语义审查回答——见 [`verification.md`](verification.md)。这正是假设必须成为公开接口一部分的原因：一个以理想溶液行为为条件的定理，不是对真实溶液的断言。

**我在意的方向为什么还是空的？** 在域这一层已经不再为空：每个科学域与 `Composition` 接口域都有内核验证模块。剩下的是深度：每个域在[域目录](domains/README.md)中写明它覆盖了什么，[地基目录](../../catalog/README.md) 记录第一版结项：范围内模块均已毕业，未毕业的少数模块标为超出范围，目录中不再有待做目标。已毕业模块最初写入单一的 `ChemPaperLib/` 树，v0.5 将其拆分为上游 `Chemlib/` 与本仓 `FormalChem/`；论文、猜想、comparator 挑战与 vendored 持久性基座现位于伴随仓库 `FormalChem/FormalChem-Research`。查找具体结论时，请查阅 [`PROOFS.md`](../PROOFS.md) 和对应的 Lean 模块。

## 严谨性

**公理如何受限？** 只允许 `propext`、`Classical.choice`、`Quot.sound`。其他公理须通过 [`Chemlib/Megatheorems/`](https://github.com/FormalChem/chemlib/blob/v0.5.0/Chemlib/Megatheorems/README.zh-CN.md) 的准入条件；那一页是政策的权威表述，包括 CI 执行哪些检查。注册表当前为空。

**贡献者能为了过关加一条公理吗？** 不能。目标论文的新引理永不可公理化；可准入的 megatheorem 必须是固定 Mathlib 中缺失的既有上游结果，且不得编码任何物理近似。

**`sorry` 如何被挡住？** 两道彼此独立的防线：源码扫描拒绝 `sorry`、`admit`、`unsafe`、`implemented_by`、`native_decide`、`import all`、`@[csimp]`、`@[extern]`；内核审计拒绝定理传递依赖中的 `sorryAx`。其中 `sorry` 与 `admit` 按文件归属适用：只在 core、vendored 以及支撑 `proved` 条目的文件中被拒绝，其他文件（例如独立的 `statement_audited` 目标）不由这一条约束；`unsafe`、`import all`、`@[extern]` 等禁项则对所有项目源码生效。

**如何防止条目冒领不属于它的定理？** 每个已声明定理必须位于条目自身的文件路径内——当陈述与证明分开时位于 `proof_path` 内——并在目录具名的模块中定义。借用 Mathlib 或其他模块的声明会被拒绝。

**散文可信吗？** 状态与定理集合通过 `STATEMENTS.md`、`PROOFS.md` 与目录机器核对，这些字段漂移会让 CI 失败。覆盖表与域目录由人工维护并经审查；已经标记 `proved` 的条目背后的语义审查记录公开发布在 [`SEMANTIC_AUDIT.md`](SEMANTIC_AUDIT.md) 中——该台账逐条记录全部 **385 / 385** 个核心 `proved` 条目的当前审计状态，通过的审查与未决发现并列保留；中文版为 [`docs/zh-CN/SEMANTIC_AUDIT.md`](zh-CN/SEMANTIC_AUDIT.md)。若你发现化学上站不住的表述，那是最严重的一类缺陷，请报告。

## 使用

**在哪里查看伴随论文与人类可读推导？** [`docs/zh-CN/PAPERS.md`](PAPERS.md) 汇总伴随论文，均在 [`papers-v0.3`](https://github.com/FormalChem/FormalChem/releases/tag/papers-v0.3) 提供 PDF、永久 Zenodo DOI 与仓内 LaTeX 源码）以及覆盖前沿猜想的 GitHub 原生 `DERIVATION.md` 推导导读。也可前往[社区门户](https://formalchem.github.io/website/)按学科浏览。

**引用结论时写哪个文件？** 先写目录条目（`formalization.yaml`），再写 Lean 模块，最后写定理名；涉及带伴随论文的前沿猜想套件时，可同时引用 [`docs/zh-CN/PAPERS.md`](PAPERS.md) 中的永久 Zenodo DOI。条目 ID 在重构中稳定，定理名是读者可以去核验的东西。

**能在我自己的 Lean 项目里用吗？** 可以，Apache-2.0。作为 Lake 依赖引入并导入所需模块。核心库不含论文依赖，正是为了让这件事可行。

**不跑全量构建怎么检查单条定理？** `scripts/verify_axioms.sh --profile standard_only <Module> <Declaration>`，详见 [`verification.md`](verification.md)。

**构建很慢。** 瓶颈是 Mathlib，先跑 `lake exe cache get`。迭代期用 `python3 -B scripts/check_repo.py --skip-axioms` 做快速静态检查，但提交前必须跑全量。

**为什么两个索引文件要保持单一表格？** 检查器按结构解析这两个文件：恰好一张固定表头的表，表体各行的 ID、域、路径、状态、公理配置与定理集合必须与目录一致。多余格式可能产生第二张表或畸形行，从而让检查失败。其他内容不要写进这两个文件。

## 贡献

**我是化学背景，不懂 Lean，能贡献吗？** 能。最有价值的贡献往往是一个精确陈述加它的假设，或对既有陈述的语义审查。[`docs/zh-CN/CONTRIBUTING.md`](CONTRIBUTING.md) 把陈述工作与证明工作分开。

**可以用 AI 助手吗？** 可以，遵守 [`docs/zh-CN/AI-POLICY.md`](AI-POLICY.md)。生成的证明要通过同样的内核审计，生成的陈述要通过同样的语义审查；AI 辅助不改变任何一条标准。

**可以引入外部 Lean 库吗？** 只有在满足 [`docs/zh-CN/ROADMAP.md`](ROADMAP.md) 的上游评估与独立复现政策之后。那一页是条件的权威表述；在满足之前，可以把它作为相关工作引用，但不能描述为已在本仓验证。

**新结论放哪里？** 工作分处三个仓库。可复用定义与定理放本仓 `FormalChem/<Domain>/`，只依赖以固定版本引用的上游核心 [`FormalChem/chemlib`](https://github.com/FormalChem/chemlib)（`Chemlib/`）；单篇论文，或作为套件形式化的标准模型，放 `Papers/<Slug>/`；开放问题经语义审查后放 `Conjectures/`；可重新证明的精简陈述放 `ComparatorChallenges/`——这些均在伴随仓库 `FormalChem/FormalChem-Research` 中。并在承载该条目的仓库的 `formalization.yaml` 中登记、更新对应索引。

**接受半成品吗？** 接受，但要用对状态：`planned` 与 `in_progress` 都是合法状态，`statement_audited` 正是为了在证明之前先贡献一个审慎的陈述。处于该状态的条目均已审查并哈希锁定。每个 comparator 挑战各附一条已证见证；方晶格猜想附有已证的行走计数引理。它们都没有一般命题的证明。不接受的是把半成品标成 `proved`。

**我还没有具体题目，怎么开始？** 第一版目录已关闭，没有可领取的目标，因此起点是一项提议：先读 [`catalog/README.md`](../../catalog/README.md) 了解格式，再开一个 issue 写明你要形式化的模块、所属域、三条目标陈述与一条一手参考文献。难度为 `Starter`、前置恰好是 `["Mathlib"]` 的条目适合首次贡献：不需要任何仓内前置，是定义与标准 Mathlib 的直接推论。在 issue 中说明 `scope_notes`——那是假设边界，不是附注。在 issue 中先行声明可避免两人建同一个模块。

**地基目录受检查吗？** 不像登记簿那样。`scripts/check_repo.py` 会像其他受跟踪文件一样对 `catalog/` 做通用卫生扫描，但不会按 [`catalog/schema.yaml`](../../catalog/schema.yaml) 校验其中条目——那是审查的工作——而对一个还没有证明的目标也谈不上内核审计。目录记录的是意图，一条模块真正成立，从它毕业进入 `formalization.yaml` 开始。

## 许可与署名

**为什么是 Apache-2.0？** 与 Mathlib 及更广的 Lean 4 科学生态兼容，对学术与商业复用都不设障碍。

**vendored 代码如何署名？** 本核心库不含任何第三方 vendored 代码。部分伴随论文使用的 vendored 持久性基座已迁至伴随仓库 `FormalChem/FormalChem-Research` 的 `vendor/openai-math-persistence/`，那里的 `ATTRIBUTION.md` 记录了两个上游修订、Apache-2.0 许可证、逐文件源码映射，以及为固定工具链所做的本地改动。

**如何引用 FormalChem？** 使用 [`CITATION.cff`](../../CITATION.cff)，或引用 [`docs/zh-CN/PAPERS.md`](PAPERS.md) 中各篇伴随论文的永久 Zenodo DOI。若某条结论对你的论证关键，请连模块名与定理名一起引用，以便核对。
