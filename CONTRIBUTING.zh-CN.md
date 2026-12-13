# 参与 FormalChem

> 中文译本，对应英文 [`CONTRIBUTING.md`](CONTRIBUTING.md)，以英文版为准。
> 同步标记：与英文页同提交维护。

FormalChem 欢迎化学研究者、Lean 使用者与工具作者参与。门槛是完整性而不是履历：一个精确陈述加上诚实的假设，即使证明尚不存在，也是贡献。

开工前请读：[`docs/zh-CN/GETTING_STARTED_TASKS.md`](docs/zh-CN/GETTING_STARTED_TASKS.md) 选一条立即可认领的任务（涵盖零 Lean 语义审计、假设文档、Lean 模块、Mathlib 上游贡献、前沿套件与构建优化共 6 条赛道），[`AI-POLICY.md`](AI-POLICY.zh-CN.md) 讲完整性规则，[`docs/zh-CN/architecture.md`](docs/zh-CN/architecture.md) 讲东西放哪里，[`docs/zh-CN/verification.md`](docs/zh-CN/verification.md) 讲命令。

## 可以贡献什么

| 类型 | 位置 | 要求 |
|---|---|---|
| 核心库模块 | `ChemPaperLib/<Domain>/` | 可复用定义与定理，零 `sorry`，`standard_only` 公理，显式假设 |
| 论文或模型套件 | `Papers/<PaperSlug>/` | 单篇论文**或单个标准模型**的零 `sorry` 形式化，含陈述文件与对齐说明 |
| 猜想陈述 | `Conjectures/` | 可编译、经语义审查、假设显式；可以保持开放 |
| Comparator 挑战 | `ComparatorChallenges/` | 最小导入的自包含陈述，外部可脱离 `ChemPaperLib` 重新证明 |
| 语义审查 | 审查 | 独立确认陈述表达了化学想说的事——不需要写 Lean |
| 文档 | `docs/`、根目录 Markdown | 准确、有出处、与 `formalization.yaml` 一致 |
| 工具 | `scripts/`、`.github/` | 可复现、失败即报错的检查；动手前先讨论 |

只在论文目录里存在、却被别处需要的结论，应放进核心库。核心库不得导入 `Papers`、`Conjectures`、`ComparatorChallenges`，CI 会强制这个方向。

## 两条参与路径：地基与问题

FormalChem 把两类工作分开，混在一起会让读者误判"究竟什么还未知"。

| | **地基** | **问题** |
|---|---|---|
| 是什么 | 已知但尚未在本仓形式化的定理 | 文献中确实未解决的问题 |
| 放在哪里 | 登记已证模块之前，条目在 [`catalog/domains/<Domain>.yaml`](catalog/README.md)；登记后在 `ChemPaperLib/<Domain>/`；经典定理以最小形式陈述时放 `ComparatorChallenges/` | `Conjectures/` |
| 目录 `kind` | `core_library` 或 `comparator` | `conjecture` |
| 典型 `status` | `planned`（待建模块）或 `statement_audited`（陈述已定、证明未完成） | `statement_audited` |
| 完成意味着 | 出现零 `sorry` 证明，或外部重新证明该 comparator 陈述 | 猜想被证明或反证，条目转为 `proved` |

由此有两条边界，靠审查而非工具保证：

- **已知定理不是猜想。** 已有发表证明的结果走地基路径。`kind: conjecture` 标识猜想路线，`status` 说明已登记形式化的状态，因此猜想路线上的条目本身也可以是 `proved`。
- **开放问题不是"待形式化的定理"。** 没有证明的，不要写成等待形式化，更不能为了构建通过而公理化。

已证条目是否存在、处于什么状态，由 [`formalization.yaml`](formalization.yaml) 记录，它也是这些数量的唯一来源；本页不写，因为在这里预报只会漂移。尚未进入登记簿的地基工作另行登记在[地基目录](catalog/README.md)中，其第一版范围现已结项（原始 **458** 个模块中已有 **455** 个毕业进入 `ChemPaperLib/`、**3** 个标为范围之外，20 个目录域剩余 **0** 个活跃待认领目标）。后续新增目录目标时，每条均需给出目标路径、前置、三条目标陈述、一条一手参考文献，以及这些陈述成立的假设。

认领方式：挑一条条目，开 issue 或在其下留言使认领可见，确认它列出的每个 `ChemPaperLib.*` 前置都已证完，并在动手前读 `scope_notes`——那里写明适用的物理区制，属于约定的一部分，不是附注。登记规则见目录的[认领与毕业一节](catalog/README.md#how-to-claim-and-graduate-a-foundation-module)；毕业是在登记已证模块的同一次 PR 内删除该目录条目，因此同一模块永不会同时出现在两处。

## 流程

1. **先开 issue 或讨论**，说明目标与所属域。新核心模块请在此写明 `ModelAssumptions` 边界——在证明工作之前。先议定陈述，可避免一个需要重新定向的证明。
2. **起草陈述。** 先定义，再定理签名，再假设结构。注意 `autoImplicit = false`：每个标识符都必须显式绑定。
3. **写证明。** 零 `sorry`，`ChemPaperLib/Megatheorems/` 之外不得出现 `axiom`，`standard_only` 公理。优先用 Mathlib 引理而不是本地重推。
4. **登记条目**到 [`formalization.yaml`](formalization.yaml)，填入真正支撑它的声明，并更新相应索引：[`PROOFS.md`](PROOFS.md)（`proved`）或 [`STATEMENTS.md`](STATEMENTS.md)（论文、猜想、comparator 目标）。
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

**假设是数据。** 把经验内容编码进结构——`ModelAssumptions` 或域内等价物——字段承载范围约束及其证明义务。写进定义里的物理近似对读者不可见，也无法审计。

**假设写两遍。** 一次在结构里，一次在 `## ModelAssumptions` 文档小节用文字说明同样的限制。凡新增承载前提的结构体，`## ModelAssumptions` 须覆盖五点：（1）前提结构体名与字段概要，（2）编码的物理理想化，（3）适用区间及无量纲有效区间（若适用），（4）各项关键前提被违反时的失效情形，以及（5）在该区制之外模块中仍成立的代数或结构结论。每个新增前提结构体均须附带同文件公开零参数可满足性见证（例如 `theorem modelAssumptions_nonempty : Nonempty ModelAssumptions`）。

**复用共享前提与单位桥接。** 当 `ChemPaperLib/Foundations/Premises.lean` 已提供正温度或定义物理常数（`T`、`R`、`kB`、`F`、`h`）时，请勿重复声明，而应继承 `PositiveTemperature`、`GasConstant`、`BoltzmannConstant`、`FaradayConstant`、`PlanckConstant` 或 `ThermalState`。将符号前提记录连接到 `Foundations/Units.lean` 中的 2019 SI 精确量纲常数时，复用 `ChemPaperLib/Foundations/UnitsBridge.lean`。

**保持 Mathlib 导入精确。** 严禁在 `ChemPaperLib/` 内编写裸 `import Mathlib`（全部 521 个子模块与 21 个域入口保持零处裸 `import Mathlib`）；仅导入文件实际需要的具体 `Mathlib.*` 子模块。

**单向维护域聚合入口。** 在 `ChemPaperLib/<Domain>/` 下新增子模块时，同时将其导入加入对应域聚合入口 `ChemPaperLib/<Domain>.lean` 与根入口 `ChemPaperLib.lean`。严禁在 `ChemPaperLib/` 内部子模块或 `ChemPaperLib.lean` 中导入任何域聚合入口（`ChemPaperLib.<Domain>`）——域入口严格面向下游消费者。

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
- [ ] `ModelAssumptions` 显式声明、在适用处继承 `Foundations/Premises.lean`、附带同文件公开零参数可满足性见证，并在模块文档中写明五点式 `## ModelAssumptions` 小节。
- [ ] 仅使用精确的 `import Mathlib.*` 导入（`ChemPaperLib/` 内零处裸 `import Mathlib`），新增核心库子模块同时加入 `ChemPaperLib/<Domain>.lean` 与 `ChemPaperLib.lean`，且内部不导入任何域聚合入口。
- [ ] 新陈述已获独立语义审查，且审查记录已登记。
- [ ] 若改动了被哈希锁定的陈述，`scripts/statement_hashes.json` 已在同一提交内更新，且改动按"陈述变更"说明。
- [ ] 树内没有私有路径、凭据、内部引用或个人数据。
- [ ] 未引入未经 [`ROADMAP.md`](ROADMAP.zh-CN.md) 上游评估与独立复现政策的外部 Lean 库。

## 如果你是 AI agent

严格照 [`AI-POLICY.md`](AI-POLICY.zh-CN.md) 执行：它是用来执行而不是用来解读的。最常出错的两点：第一，生成证明不等于审计，陈述仍需独立语义审查；第二，绝不要为了让断言成立去改 `PROOFS.md` 中的定理名——改目录，让索引跟着走。
