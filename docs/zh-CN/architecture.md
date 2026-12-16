# 架构

> 中文译本，对应英文 [`docs/architecture.md`](../architecture.md)，以英文版为准。
> 同步标记：与英文页同提交维护。

## 层次

FormalChem 把可复用化学与逐篇工作分开，依赖方向单向，并由 CI 强制。

```text
Mathlib v4.36.0（固定版本，外部）
      │
Chemlib/（FormalChem/chemlib@v0.5.0）  严格审计的稳定上游核心库
      │
FormalChem/                       面向域的核心库（本仓，FormalChem.*）
      │   ├── <Domain>/            已验证模块，每个科学域一个目录
      │   ├── Meta/                类型化的域、条目类型、状态、公理配置
      │   └── Megatheorems/        已登记上游公理（注册表默认空）
      │
      └──▶ FormalChem/FormalChem-Research   （下游伴随仓库）
           ├── Papers/<PaperSlug>/      单篇论文或单个标准模型的形式化
           ├── Conjectures/             猜想路线套件、LaTeX 伴随论文与 DERIVATION.md 推导导读
           ├── ComparatorChallenges/    供外部重新证明的最小导入陈述目标
           └── vendor/openai-math-persistence/   按 commit SHA 固定的 `GACPersistence`，独立编译
```

**核心库自足。** 论文、猜想、comparator 挑战与 `vendor/openai-math-persistence/` 中 vendored 的持久性（persistence）包（编译为 `GACPersistence`）均已迁出，存于下游伴随仓库 `FormalChem/FormalChem-Research`；它们依赖本核心库，而非相反。`scripts/check_repo.py` 拒绝本核心库对 `Papers`、`Conjectures`、`ComparatorChallenges` 的任何 `import`。论文需要的结论属于核心库；论文不能成为库的承重结构。

**各层保证。**

| 层次 | 保证 |
|---|---|
| `Chemlib/`（`FormalChem/chemlib@v0.5.0`） | 稳定上游核心，于 v0.5 拆出并以固定版本作为依赖；可复用定义与定理，无 `sorry`，`standard_only` 公理 |
| `FormalChem/` | 可复用定义与定理，零 `sorry`，`standard_only` 公理，不导入论文/猜想/comparator 层 |
| `Chemlib/Megatheorems/` | 唯一允许出现 `axiom` 的位置，须登记并审计；注册表位于上游核心 |
| `FormalChem-Research`（伴随仓库） | 伴随论文、猜想路线套件、comparator 挑战与 vendored 持久性基座，各自带陈述文件、对齐说明与审计记录 |

## 目录（catalog）

[`formalization.yaml`](../../formalization.yaml) 是仓库的权威机器可读描述。`scripts/check_repo.py` 校验它，并把它与 `STATEMENTS.md`、`PROOFS.md` 交叉核对；这两个 Markdown 是视图，不是来源。

一个条目记录 `id`、`title`、`domain`、`kind`、`path`、`status`、`axioms`，以及支撑其状态的声明：

```yaml
- id: M2-ReactionBalancing
  title: "Single-reaction balancing and network steady-state flux criteria"
  domain: Foundations
  kind: core_library
  path: FormalChem/Foundations/ReactionBalancing.lean
  status: proved
  axioms: standard_only
  verified_declarations:
    - module: FormalChem.Foundations.ReactionBalancing
      declarations: [...]
```

`verified_declarations` 中每个声明都必须解析到条目自身 `path` 内的 `.lean` 文件——当陈述与证明分处两个文件时（例如两个 GAC adapter 条目）则解析到 `proof_path`。随后由 `scripts/check_repo.py` 以单次批处理在全仓内核中复查：导入全部 385 个核心模块，遍历其拥有的全部公开常量并核对公理足迹，同时把 245 个前提结构逐一绑定到同文件的、类型正确的公开见证。`scripts/verify_axioms.sh` 继续作为单个声明组的单模块命令行入口。冒用其他模块的上游定理会被拒绝，条目无法为自己不拥有的代码记账。

### 分类取值

| 字段 | 取值 |
|---|---|
| `domain` | 登记域：各科学域加 `Composition` 接口域、`Megatheorems` 与 `Meta` |
| `kind` | `core_library`、`paper`、`conjecture`、`comparator` |
| `status` | `planned`、`in_progress`、`statement_audited`、`proved` |
| `axioms` | `standard_only`、`megatheorems`、`pending_proof` |

域清单同时出现在 `scripts/check_repo.py` 的固定列表与 [`Chemlib/Meta/Status.lean`](https://github.com/FormalChem/chemlib/blob/v0.5.0/Chemlib/Meta/Status.lean) 的 Lean 枚举中，二者必须与目录一致，因此不存在只写在散文里的域。

[`STATEMENTS.md`](../STATEMENTS.md) 的 `Statement / Target` 行覆盖 `paper`、`conjecture`、`comparator` 三类条目，以及任何处于 `statement_audited` 的条目（不限类型）。[`PROOFS.md`](../PROOFS.md) 覆盖全部 `proved` 条目。两个文件各自只允许一张固定表头的表，因为检查器按结构解析它们。

## 地基目录

[`catalog/`](../../catalog/README.md) 是与登记簿并列的另一处存储，分开是刻意的。它枚举**拟在所列目标路径上形式化**的经典化学模块：第一版最初覆盖 20 个域共 458 条，其中 **455 条已毕业**，其余三条标为超出范围，因此目录中**不再有待做目标**；每条原始条目记录目标路径、Lean 前置、三条目标陈述、一条一手参考文献，以及写明适用区制的范围说明。历史上毕业的模块进入单一的 `ChemPaperLib/` 树；v0.5 把该树拆分为上游 `Chemlib/` 与本仓 `FormalChem/`，目录中保留的是毕业当时写下的历史路径。每域一个文件，使不同域的两个认领者不会改到同一文件。格式见 [`catalog/schema.yaml`](../../catalog/schema.yaml)；20 个目录域是 19 个科学域加上 `Composition`——第一层的接口域，其库目录已建立（`Chemlib/Composition/`）。

```yaml
- id: CAT-THERMO-001
  title: "..."
  target_path: ChemPaperLib/Thermodynamics/FirstLawCycle.lean   # 毕业时记录的历史路径
  difficulty: Starter            # Starter | Intermediate | Hard
  prerequisites: ["Mathlib", "ChemPaperLib.Thermodynamics.Other"]
  primary_reference: "..."
  key_theorems: ["...", "...", "..."]   # 恰好三条
  scope_notes: "..."
```

**它不是什么。** 目录不声称其中任何一条已被证明；通用卫生扫描会读到它，但不自动校验它是否符合自己的 schema；它不参与索引同步，也不属于内核验证记录，由审查者按 [`catalog/schema.yaml`](../../catalog/schema.yaml) 把关。其中不得重复 `formalization.yaml` 的任何条目：一个模块的毕业方式是证明、登记，并在**同一次 PR 内从目录文件中删除**，因此两处永不会同时列出同一模块。

**为什么分开。** `formalization.yaml` 保持精小而可机器校验，路线图则可以扩展到数千条，而不至于变成一份无法核验的意图登记。目录服务的三档目标——教材主干 600–800 个模块、研究级基础 1,500–2,500 个模块——见 [`docs/zh-CN/ROADMAP.md`](ROADMAP.md)，那里把两种不同的定理计数分开写明。

**`Composition` 在 Wave 3 之前是特例。** 首个 `Composition` 模块（`StoichiometricMonoid`）当时须把 `Composition` 加入 `scripts/check_repo.py` 的 `DOMAINS` 列表与 `formalization.yaml` 的 `domains:` 列表，并建立 `Composition` 库目录。这些步骤已经就位，后续 `Composition` 模块按常规毕业流程处理。权威表述在目录的[毕业一节](../../catalog/README.md#graduating-a-composition-module)。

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

`FormalChem/` 的已证核心库模块几乎都带 Lean 模块文档字符串（`/-!`），多数显式声明或记录 `ModelAssumptions`；其余文件的假设体现在定理签名与参数记录里。[`domains/README.md`](domains/README.md) 按域汇总。

这一层正是“化学可能错、而 Lean 正确”的地方：一个关于错误模型的、类型正确的定理依然是错的化学。因此陈述、假设结构与文献对照必须在机器检查之外独立审查；这些审查的公开记录就在 [`SEMANTIC_AUDIT.md`](SEMANTIC_AUDIT.md) 中，逐条覆盖全部核心 `proved` 条目——另见 [`docs/zh-CN/AI-POLICY.md`](AI-POLICY.md)。

## 公理控制

允许的公理恰好是 `propext`、`Classical.choice`、`Quot.sound`。其他任何公理必须登记在 [`Chemlib/Megatheorems/registry.yaml`](https://github.com/FormalChem/chemlib/blob/v0.5.0/Chemlib/Megatheorems/registry.yaml)，并附出处、理由、消解状态与审查记录；准入规则见[其 README](https://github.com/FormalChem/chemlib/blob/v0.5.0/Chemlib/Megatheorems/README.zh-CN.md)。两道防线：

- `scripts/verify_axioms.sh` 在 Lean 环境中计算每个具名定理的传递公理集，并在任何档位下拒绝 `sorryAx`、`Lean.ofReduceBool`、`Lean.trustCompiler`。
- `scripts/check_repo.py` 拒绝在 megatheorem 命名空间的公理上施加全局自动化属性（`simp`、`grind`、`aesop`、`instance`、`default_instance`）。该扫描按目录与名称判定，不解析别名，因此它降低而非消除“注册公理被隐式使用”的风险；人工审查仍然必要。

注册表当前为空，所以目录登记的每个定理都只依赖三条标准公理。内核审计覆盖目录具名的声明，不覆盖树内每一条引理。
