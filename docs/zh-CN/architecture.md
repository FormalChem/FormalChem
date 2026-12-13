# 架构

> 中文译本，对应英文 [`docs/architecture.md`](../architecture.md)，以英文版为准。
> 同步标记：与英文页同提交维护。

## 层次

FormalChem 把可复用化学与逐篇工作分开，依赖方向单向，并由 CI 强制。

```text
Mathlib v4.36.0（固定版本，外部）
      │
      ├── GACPersistence          vendor/openai-math-persistence/（vendored，独立编译）
      │
ChemPaperLib/                     面向域的核心库（521 个子模块）
      │   ├── <Domain>.lean        21 个域聚合入口模块（仅面向下游导入）
      │   ├── <Domain>/            已验证模块，每个科学域一个目录
      │   ├── Meta/                类型化的域、条目类型、状态、公理配置
      │   └── Megatheorems/        已登记上游公理（注册表默认空）
      │
      ├── Papers/<PaperSlug>/      单篇论文或单个标准模型的形式化
      ├── Conjectures/             猜想路线套件、LaTeX 伴随论文与 DERIVATION.md 推导导读
      │                            （进入 statement_audited 前须语义审查；已证条目的记录待核定）
      └── ComparatorChallenges/    供外部重新证明的最小导入陈述目标
```

**核心不得依赖叶子层。** `scripts/check_repo.py` 拒绝 `ChemPaperLib/` 或 `ChemPaperLib.lean` 对 `Papers`、`Conjectures`、`ComparatorChallenges` 的任何 `import`。论文需要的结论属于核心库；论文不能成为库的承重结构。

**各层保证。**

| 层次 | 保证 |
|---|---|
| `ChemPaperLib/` | 可复用定义与定理，零 `sorry`，`standard_only` 公理，不导入论文/猜想/comparator 层 |
| `Papers/<Slug>/` | 单篇论文或单个标准模型的零 `sorry` 形式化，含陈述文件与对齐说明 |
| `Conjectures/` | 可编译、可保持开放或已证/反证的陈述与套件；进入 `statement_audited` 前须通过独立语义审查，而已证条目的审查公开记录为待核定，`statement_audited` 条目则带有 `semantic_audit_record` |
| `ComparatorChallenges/` | 最小导入的自包含陈述，供独立重新证明 |
| `ChemPaperLib/Megatheorems/` | 唯一允许出现 `axiom` 的位置，须登记并审计 |
| `vendor/` | 按 commit SHA 固定的第三方代码，参与编译与扫描，但不在本仓重新推导 |

## 域聚合入口与导入边界

`ChemPaperLib/` 中全部 **21** 个非空命名空间——19 个科学域、`Composition` 与 `Meta`（`Megatheorems` 不含 Lean 模块）——各自提供顶层聚合入口文件 `ChemPaperLib/<Domain>.lean`，覆盖全部 **521** 个子模块。`ChemPaperLib/` 内凡直接导入 Mathlib 的模块均使用精确的 `import Mathlib.*` 子模块导入语句（零处裸 `import Mathlib`）。

**单向导入规则。** 域聚合入口严格面向下游消费者（例如 `import ChemPaperLib.Foundations` 或 `import ChemPaperLib.Kinetics`）。`ChemPaperLib/` 内部子模块与根入口 `ChemPaperLib.lean` 绝不导入任何 `ChemPaperLib/<Domain>.lean` 聚合入口，避免跨无关域产生环状扇入。

`ChemPaperLib/` 内的实测传递闭包规模对比如下：

| 下游导入集合 | 传递子模块数 | 行数（子模块） | 含域聚合入口文件 |
|---|---:|---:|---:|
| `Foundations` + `Kinetics` + `ChemicalEngineering` | 100 | 35,984 | 103 个文件 / 36,097 行 |
| `+ Dynamics.Flow` + `Dynamics.ScalarFlows` | 100 | 35,984 | 103 个文件 / 36,097 行 |
| `+ 完整 Dynamics` | 112 | 47,946 | 116 个文件 / 48,092 行 |

追加 `Dynamics.Flow` 与 `Dynamics.ScalarFlows` 不增加任何额外模块（二者已被动力学与化工模块传递拉取）；而导入完整 `Dynamics` 域则会多拉入 12 个模块，其中包括 `Dynamics/HopfBifurcation.lean`（3,404 行）。

**共享底座与跨层桥接模块。** 除各学科核心模块外，`ChemPaperLib/` 还提供可复用基础设施与跨层桥接模块：

- `ChemPaperLib/Foundations/Premises.lean`：六个共享符号前提记录（`PositiveTemperature`、`GasConstant`、`BoltzmannConstant`、`FaradayConstant`、`PlanckConstant` 与组合记录 `ThermalState`），各自附带无条件的 `*_nonempty` 非空见证。
- `ChemPaperLib/Foundations/UnitsBridge.lean`：把 `Foundations/Units.lean` 中的 2019 SI 精确量纲常数桥接到 `Foundations/Premises.lean` 的符号前提记录，同时保持既有定理签名不变。
- `ChemPaperLib/Composition/` 跨层桥接模块：`ControlReactionBridge.lean`（放热连续搅拌釜反应器的反应平衡与箱体边界内向证书）、`ExperimentalFalsification.lean`（面向 Arrhenius、Nernst、Langmuir 与 Henry 模型的单调/反单调参数区间偏差包络与证伪定理），以及 `MicroMacroBridges.lean`（由 Arrhenius 速率到单点 Boltzmann 占据的 Langmuir 桥接、基于 Eyring 鞍点的反应网络细致平衡，以及由 Flory–Huggins 格点自由能到渗透压与无限稀释 Henry 常数的桥接）。

## 目录（catalog）

[`formalization.yaml`](../../formalization.yaml) 是仓库的权威机器可读描述。`scripts/check_repo.py` 校验它，并把它与 `STATEMENTS.md`、`PROOFS.md` 交叉核对；这两个 Markdown 是视图，不是来源。

一个条目记录 `id`、`title`、`domain`、`kind`、`path`、`status`、`axioms`，以及支撑其状态的声明：

```yaml
- id: M2-GibbsPhaseRule
  title: "Reacting Gibbs phase rule and coexistence manifolds"
  domain: Thermodynamics
  kind: core_library
  path: ChemPaperLib/Thermodynamics/GibbsPhaseRule.lean
  status: proved
  axioms: standard_only
  verified_declarations:
    - module: ChemPaperLib.Thermodynamics.GibbsPhaseRule
      declarations: [...]
```

`verified_declarations` 中每个声明都必须解析到条目自身 `path` 内的 `.lean` 文件——当陈述与证明分处两个文件时（例如两个 GAC adapter 条目）则解析到 `proof_path`——并由 `scripts/verify_axioms.sh` 在内核中复查。冒用其他模块的上游定理会被拒绝，条目无法为自己不拥有的代码记账。

### 分类取值

| 字段 | 取值 |
|---|---|
| `domain` | 22 个登记域：19 个科学域加 `Composition` 接口域、`Megatheorems` 与 `Meta` |
| `kind` | `core_library`、`paper`、`conjecture`、`comparator` |
| `status` | `planned`、`in_progress`、`statement_audited`、`proved` |
| `axioms` | `standard_only`、`megatheorems`、`pending_proof` |

域清单同时出现在 `scripts/check_repo.py` 的固定列表与 [`ChemPaperLib/Meta/Status.lean`](../../ChemPaperLib/Meta/Status.lean) 的 Lean 枚举中，二者必须与目录一致，因此不存在只写在散文里的域。

[`STATEMENTS.md`](../../STATEMENTS.md) 的 `Statement / Target` 行覆盖 `paper`、`conjecture`、`comparator` 三类条目，以及任何处于 `statement_audited` 的条目（不限类型）。[`PROOFS.md`](../../PROOFS.md) 覆盖全部 `proved` 条目。两个文件各自只允许一张固定表头的表，因为检查器按结构解析它们。

## 地基目录

[`catalog/`](../../catalog/README.md) 是与登记簿并列的另一处存储，分开是刻意的。它曾枚举**拟在所列目标路径上形式化**的经典化学模块：第一版最初覆盖 20 个域共 458 条，现已有 **455 条毕业**进入 `ChemPaperLib/`、**3 条**标记为超出范围，活跃待认领目标剩余 **0 条**（**0** 条 `key_theorems`）。目录条目给出目标路径、Lean 前置、三条目标陈述、一条一手参考文献，以及写明适用区制的范围说明。每域一个文件，使不同域的两个认领者不会改到同一文件。格式见 [`catalog/schema.yaml`](../../catalog/schema.yaml)；20 个目录域是 19 个科学域加上 `Composition`——第一层的接口域，其库目录已建立（`ChemPaperLib/Composition/`）。

```yaml
- id: CAT-THERMO-001
  title: "..."
  target_path: ChemPaperLib/Thermodynamics/FirstLawCycle.lean
  difficulty: Starter            # Starter | Intermediate | Hard
  prerequisites: ["Mathlib", "ChemPaperLib.Thermodynamics.Other"]
  primary_reference: "..."
  key_theorems: ["...", "...", "..."]   # 恰好三条
  scope_notes: "..."
```

**它不是什么。** 目录不声称其中任何一条已被证明；通用卫生扫描会读到它，但不自动校验它是否符合自己的 schema；它不参与索引同步，也不属于内核验证记录，由审查者按 [`catalog/schema.yaml`](../../catalog/schema.yaml) 把关。其中不得重复 `formalization.yaml` 的任何条目：一个模块的毕业方式是证明、登记，并在**同一次 PR 内从目录文件中删除**，因此两处永不会同时列出同一模块。

**为什么分开。** `formalization.yaml` 保持精小而可机器校验，路线图则可以扩展到数千条，而不至于变成一份无法核验的意图登记。目录服务的三档目标——教材主干 600–800 个模块、研究级基础 1,500–2,500 个模块——见 [`ROADMAP.zh-CN.md`](../../ROADMAP.zh-CN.md)，那里把两种不同的定理计数分开写明。

**`Composition` 已作为第一层接口域完成登记。** 首个 `Composition` 模块（`StoichiometricMonoid`）已将 `Composition` 加入 `scripts/check_repo.py` 的 `DOMAINS` 列表与 `formalization.yaml` 的 `domains:` 列表，并建立 `ChemPaperLib/Composition/`。相关登记现已就位，所有 `Composition` 模块均按常规路径管理；详见目录的[毕业一节](../../catalog/README.md#graduating-a-composition-module)。

## 校验链

```text
lean-toolchain            → 固定 Lean 4.36.0
lakefile.toml             → 固定 Mathlib v4.36.0，autoImplicit = false
scripts/build_all.sh      → 构建全部库目标
scripts/check_repo.py     → 卫生、目录、源码扫描、索引同步
scripts/verify_axioms.sh  → 对指定声明做 Lean 内核公理审计
.github/workflows/ci.yml  → 在推送到 main 或 PR 以 main 为目标时运行上述全部
```

`check_repo.py` 与 `verify_axioms.sh` 对它检查的内容采用失败即报错：登记簿不可解析、状态未知、模块无法解析都是错误，绝不跳过。检查器校验每个条目的登记元数据，但只对 `proved` 与 `statement_audited` 条目要求源文件存在、审计所列声明；`planned` 与 `in_progress` 条目无需它们即可登记。各道检查拒绝什么，见 [`verification.md`](verification.md)。

## 假设纪律

物理内容以数据表达，而非散文。依赖近似条件的模块声明一个结构或参数记录——若干域中的 `ModelAssumptions`，以及 `MMParams`、`VHTRates`、`FrumkinAdsorptionNetwork`、`MassAssumptions` 等——其字段承载适用范围约束及其证明义务。定理在该结构上量化，因此结论不会悄悄依赖未声明的物理前提。

`ChemPaperLib/` 现有 **503 个已证核心库条目**（**521 个子模块**），其中 **487 个**已证条目（**496 个**子模块）带 Lean 模块文档字符串（`/-!`），**403 个**已证条目（**404 个**子模块）引用 `ModelAssumptions`，**156 个**子模块带有结构化的 `## ModelAssumptions` 文档串小节（含 320 个含前提模块中的 **100 个，占 31.3%**）。320 个模块中的全部 **337 个**承载前提的结构体均具备同文件公开零参数可满足性见证（**337 / 337 = 100%**），其中 **37 个**继承自 `Foundations/Premises.lean` 共享前提底座。逐结构体的前提审计见 [`ASSUMPTION_LEDGER.md`](ASSUMPTION_LEDGER.md)，逐域汇总见 [`domains.md`](domains.md)。

这一层正是“化学可能错、而 Lean 正确”的地方：一个关于错误模型的、类型正确的定理依然是错的化学。因此陈述、假设结构与文献对照必须在机器检查之外独立审查——见 [`AI-POLICY.zh-CN.md`](../../AI-POLICY.zh-CN.md)。

## 公理控制

允许的公理恰好是 `propext`、`Classical.choice`、`Quot.sound`。其他任何公理必须登记在 [`ChemPaperLib/Megatheorems/registry.yaml`](../../ChemPaperLib/Megatheorems/registry.yaml)，并附出处、理由、消解状态与审查记录；准入规则见[其 README](../../ChemPaperLib/Megatheorems/README.zh-CN.md)。两道防线：

- `scripts/verify_axioms.sh` 在 Lean 环境中计算每个具名定理的传递公理集，并在任何档位下拒绝 `sorryAx`、`Lean.ofReduceBool`、`Lean.trustCompiler`。
- `scripts/check_repo.py` 拒绝在 megatheorem 命名空间的公理上施加全局自动化属性（`simp`、`grind`、`aesop`、`instance`、`default_instance`）。该扫描按目录与名称判定，不解析别名，因此它降低而非消除“注册公理被隐式使用”的风险；人工审查仍然必要。

注册表当前为空，所以目录登记的每个定理都只依赖三条标准公理。内核审计覆盖目录具名的声明，不覆盖树内每一条引理。
