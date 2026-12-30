# 参与 FormalChem

> 中文译本，对应英文 [`CONTRIBUTING.md`](../../CONTRIBUTING.md)，以英文版为准。
> 同步标记：与英文页同提交维护。

FormalChem 欢迎化学研究者、Lean 使用者与工具作者参与。门槛是完整性而不是履历：一个精确陈述加上诚实的假设，即使证明尚不存在，也是贡献。

开工前请读：[`docs/zh-CN/GETTING_STARTED_TASKS.md`](GETTING_STARTED_TASKS.md) 选一条立即可认领的任务（涵盖零 Lean 语义审计、假设文档、Lean 模块、Mathlib 上游贡献、前沿套件与构建优化共 6 条赛道），[`AI-POLICY.md`](AI-POLICY.md) 讲完整性规则，[`docs/zh-CN/architecture.md`](architecture.md) 讲东西放哪里，[`docs/zh-CN/verification.md`](verification.md) 讲命令。

## 可以贡献什么

| 类型 | 位置 | 要求 |
|---|---|---|
| 孵化核心模块 | `FormalChem/<Domain>/` | 可复用定义与定理，零 `sorry`，`standard_only` 公理，显式假设（成熟后按 `GOVERNANCE.md` 晋升至上游 `FormalChem/chemlib`） |
| 论文或模型套件 | `Papers/<PaperSlug>/` | 单篇论文**或单个标准模型**的零 `sorry` 形式化，含陈述文件与对齐说明 |
| 猜想陈述 | `Conjectures/` | 可编译、经语义审查、假设显式；可以保持开放 |
| Comparator 挑战 | `ComparatorChallenges/` | 最小导入的自包含陈述，外部可脱离 `Chemlib` / `FormalChem` 重新证明 |
| 语义审查 | 审查 | 独立确认陈述表达了化学想说的事——不需要写 Lean |
| 文档 | `docs/`、根目录 Markdown | 准确、有出处、与 `formalization.yaml` 一致 |
| 工具 | `scripts/`、`.github/` | 可复现、失败即报错的检查；动手前先讨论 |

只在论文目录里存在、却被别处需要的结论，应放进核心库。`FormalChem/` 不得导入 `Papers`、`Conjectures`、`ComparatorChallenges`，CI 会强制这个方向。

## 两条参与路径：地基与问题

FormalChem 把两类工作分开，混在一起会让读者误判"究竟什么还未知"。

| | **地基** | **问题** |
|---|---|---|
| 是什么 | 已知但尚未在本仓形式化的定理 | 文献中确实未解决的问题 |
| 放在哪里 | 登记已证模块之前，条目在 [`catalog/domains/<Domain>.yaml`](../../catalog/README.md)；登记后在 `FormalChem/<Domain>/`（成熟后晋升至上游 `FormalChem/chemlib`）；经典定理以最小形式陈述时放 `ComparatorChallenges/` | `Conjectures/` |
| 目录 `kind` | `core_library` 或 `comparator` | `conjecture` |
| 典型 `status` | `planned`（待建模块）或 `statement_audited`（陈述已定、证明未完成） | `statement_audited` |
| 完成意味着 | 出现零 `sorry` 证明，或外部重新证明该 comparator 陈述 | 猜想被证明或反证，条目转为 `proved` |

由此有两条边界，靠审查而非工具保证：

- **已知定理不是猜想。** 已有发表证明的结果走地基路径。`kind: conjecture` 标识猜想路线，`status` 说明已登记形式化的状态，因此猜想路线上的条目本身也可以是 `proved`。
- **开放问题不是"待形式化的定理"。** 没有证明的，不要写成等待形式化，更不能为了构建通过而公理化。

已证条目是否存在、处于什么状态，由 [`formalization.yaml`](../../formalization.yaml) 记录，它也是这些数量的唯一来源；本页不写，因为在这里预报只会漂移。尚未进入登记簿的地基工作另行登记在[地基目录](../../catalog/README.md)中，列的是目标而非结果。第一版已关闭——范围内模块均已毕业进入 `FormalChem/` 或上游 `Chemlib/`，其余标为超出范围——因此新增条目是一项提议，须给出目标路径、前置、三条目标陈述、一条一手参考文献，以及这些陈述成立的假设。

认领方式：挑一条条目，开 issue 或在其下留言使认领可见，确认它列出的每个 `Chemlib.*` / `FormalChem.*` 前置都已证完，并在动手前读 `scope_notes`——那里写明适用的物理区制，属于约定的一部分，不是附注。登记规则见目录的[认领与毕业一节](../../catalog/README.md#how-to-claim-and-graduate-a-foundation-module)；毕业是在登记已证模块的同一次 PR 内删除该目录条目，因此同一模块永不会同时出现在两处。

## 流程

1. **先开 issue 或讨论**，说明目标与所属域。新核心模块请在此写明前提结构体与 `## Physical Scope` 边界——在证明工作之前。先议定陈述，可避免一个需要重新定向的证明。
2. **起草陈述。** 先定义，再定理签名，再假设结构。注意 `autoImplicit = false`：每个标识符都必须显式绑定。
3. **写证明。** 零 `sorry`，不得引入任何未授权 `axiom`，遵循 `standard_only` 公理。优先复用上游 `Chemlib.*` 与 Mathlib 引理而不是本地重推。
4. **登记条目**到 [`formalization.yaml`](../../formalization.yaml)，填入真正支撑它的声明，并更新相应索引：[`PROOFS.md`](../PROOFS.md)（`proved`）或 [`STATEMENTS.md`](../STATEMENTS.md)（论文、猜想、comparator 目标）。
5. **本地跑检查。**
   ```bash
   bash scripts/build_all.sh
   python3 -B scripts/check_repo.py
   ```
6. **提 PR**，并完成下面的检查清单。

## 陈述与证明分开

FormalChem 刻意把二者分开，因为它们失败的方式不同：类型检查通过的证明可能栖居在错误的陈述上，而陈述得当的定理可能多年无证明。用生命周期说明你处在哪种情形：

- `planned`：已界定，未起草。
- `in_progress`：起草或审查中。
- `statement_audited`：可编译且通过独立语义审查。登记 `audited_declarations` 与 `semantic_audit_record`。
- `proved`：零 `sorry` 证明，经内核审计，列入 `PROOFS.md`。

绝不把半成品标成 `proved`。错误的状态比没有条目更糟，因为读者会引用它。

## 约定

**假设必须显式且克制。** 物理近似不得隐藏在 `def` 中，但仅当满足下列至少一项时才新建领域语义前提结构体（如 `<Topic>Model` 或 `<Topic>Assumptions`，并登记至 `catalog/premise_structures.yaml`）：（1）本模块的多条实质性定理或核心定义直接消费它（显式传参或经 `variable`）；（2）存在下游模块导入、继承或组合它；或（3）它打包了耦合的物理方程、守恒/平衡律或正则性谓词以界定非平凡可行域。若定理仅需少量独立的标量正性条件（`0 < x`），直接写在定理签名中或复用上游 `Chemlib.Foundations.Premises`，不再为台账补写仅由转发型桥接引理使用的样板壳。凡声明的前提结构体，仍须附同文件公开零参数非空见证。

**假设写两遍。** 每个库模块均须在顶部模块文档串中配备 `## Physical Scope` 小节；凡声明了前提结构体的模块，在结构体的类型签名与五点式 `## Physical Scope` 文档小节中分别说明同样的物理限制。文字是化学审稿人读的，结构是 Lean 强制的。

**为可读性命名。** 用 `gibbs_phase_rule_add`，不要 `thm_3_2_b`。条目 ID 沿用里程碑前缀：`CORE-`、`M1-`、`M2-`、`M3-`。

**保持索引的机器形态。** `STATEMENTS.md` 与 `PROOFS.md` 各自恰好一张表、固定表头。不要第二张表，不要在代码围栏外出现含 `|` 的行，不要手工重排定理列表——检查器会与目录逐项比较。

**条目进哪个索引。** `PROOFS.md` 收录所有状态为 `proved` 的条目；`STATEMENTS.md` 收录所有 `paper`、`conjecture`、`comparator` 条目，以及任何处于 `statement_audited` 的条目（不限类型）。

**能复用就不要重复。** 若某量已在 `Foundations` 或 `Thermodynamics` 中定义，就导入它。重复定义正是化学悄悄分叉的地方。

## 论文对齐说明

每个 `Papers/<PaperSlug>/` 目录必须包含 `README.md`，写明：

- 来源属于两类之一：带完整引文的单篇论文，或给出定义性假设并指明其在代码中位置的单个标准模型；
- 一张表，把每个来源定理（模型套件则为每个具名结果）映射到 Lean 声明；
- 该形式化新增或诠释了哪些假设；
- 该套件的确切验证命令；
- 来源中**未**被形式化的部分，直说。

最后一项最重要。只覆盖五个定理中三个却不说，是不可接受的；只形式化某命名模型的某一区制时，也要说明留下了哪些区制。

## PR 检查清单

- [ ] `bash scripts/build_all.sh` 通过，无警告无错误。
- [ ] `python3 -B scripts/check_repo.py` 带公理审计通过（不加 `--skip-axioms`）。
- [ ] 零 `sorry`，零 `admit`，无未授权公理，无 `unsafe`、`implemented_by`、`native_decide`、`import all`、`@[csimp]`、`@[extern]`。
- [ ] `formalization.yaml` 已更新，`verified_declarations` 中的声明位于条目自身 `path` 内（陈述与证明分开时位于 `proof_path` 内）。
- [ ] `PROOFS.md` 或 `STATEMENTS.md` 的行按目录重新生成，而不是手工改定理名。
- [ ] 假设显式，并在模块文档中说明。
- [ ] 新陈述已获独立语义审查，且审查记录已登记。
- [ ] 若改动了已登记陈述（内核类型变化），`scripts/statement_fingerprints.json` 已在同一提交内更新，且改动按“陈述变更”说明。
- [ ] 树内没有私有路径、凭据、内部引用或个人数据。
- [ ] 未引入未经 [`ROADMAP.md`](ROADMAP.md) 上游评估与独立复现政策的外部 Lean 库。

## 如果你是 AI agent

严格照 [`AI-POLICY.md`](AI-POLICY.md) 执行：它是用来执行而不是用来解读的。最常出错的两点：第一，生成证明不等于审计，陈述仍需独立语义审查；第二，绝不要为了让断言成立去改 `PROOFS.md` 中的定理名——改目录，让索引跟着走。
