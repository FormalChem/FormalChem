# 验证

> 中文译本，对应英文 [`docs/verification.md`](../verification.md)，以英文版为准。
> 同步标记：与英文页同提交维护。

本页描述的构建与全部机器检查都能从干净检出复现；已证条目背后的语义审查是另一回事，其公开记录为**待核定**（见下）。本页说明检查证明了什么、不证明什么，以及失败时如何定位。

## 前置条件

| 要求 | 说明 |
|---|---|
| [`elan`](https://github.com/leanprover/elan) | 读取 `lean-toolchain`，选择 `leanprover/lean4:v4.36.0` |
| Python 3 + `PyYAML` | `pip install pyyaml`，或系统包 `python3-yaml` |
| 磁盘与内存 | Mathlib oleans 体积大；缓存热时一次完整审计才谈得上实用 |

## 命令

```bash
lake exe cache get          # 拉取预编译 Mathlib v4.36.0 oleans
bash scripts/build_all.sh   # 构建 ChemPaperLib、Papers、Conjectures、
                            # ComparatorChallenges 与 GACPersistence
python3 -B scripts/check_repo.py
```

`scripts/build_all.sh` 构建 `lakefile.toml` 中声明的全部库目标，跳过不含 Lean 文件的论文/猜想/comparator 目标。随后 `scripts/check_repo.py` 执行下列审计。迭代期可加 `--skip-axioms` 只跑静态部分；提交前必须去掉。脚本以 `python3 -B scripts/check_repo.py` 方式调用（仓库内未给执行位）。

## `check_repo.py` 检查项

**1. 公开文件敏感信息检查。** 扫描全部已跟踪及未跟踪但未被忽略的文件，匹配私钥块、访问令牌、个人绝对路径与内部线程标识；文件名命中私有治理命名规则时直接失败。这些规则是固定模式，散文里的个人姓名等不在匹配范围内，由人工审查负责。

**2. 工具链与目录。** `lean-toolchain` 必须固定发行版；`formalization.yaml` 必须声明 `schema_version: 1`、项目名、`ChemPaperLib`、Apache-2.0，以及与 `lean-toolchain` 完全一致的 Lean 版本与工具链字符串，并列出完整的 21 域。每个条目须有非空的 `id`、`title`、`domain`、`kind`、`path`、`status`、`axioms`，ID 唯一，域、类型、状态、公理配置取值合法。YAML 重复键被拒绝。

**3. 声明归属。** 对 `proved` 条目，`verified_declarations` 中的每个模块必须解析到条目自身 `path` 内的 `.lean` 文件——若声明了 `proof_path` 则解析到该文件。对 `statement_audited` 条目，`audited_declarations` 同理，且必须存在 `semantic_audit_record`。这道检查阻止条目为自己不定义的定理记账。

**4. Megatheorem 注册表。** `registry.yaml` 必须恰好声明三条标准公理；每个登记项需要 `ChemPaperLib.Megatheorems.` 下唯一完全限定名、匹配模块，以及非空的 `reference`、`justification`、`review_record`，`discharge_status` 取 `open` / `in_progress` / `discharged`。

**5. 源码策略。** 项目源码、vendored 源码以及支撑 `proved` 条目的每个文件都会被去除注释与字符串后做词法扫描，拒绝：`unsafe`、`implemented_by`、`native_decide`、`import all`、`@[csimp]`、`@[extern]`，以及 `ChemPaperLib/Megatheorems/` 之外的任何 `axiom`。`sorry` 与 `admit` 在每个 core、vendored 以及 `proved` 来源中被拒绝；该规则按文件适用，因此不在这些集合内的 Lean 文件（例如独立的 `statement_audited` 目标）不受这一条约束。核心库模块导入 `Papers`、`Conjectures`、`ComparatorChallenges` 是错误。在 `ChemPaperLib/Megatheorems/` 下——即扫描器能解析公理目标的文件——对公理施加全局自动化属性会被拒绝；属性名单固定于扫描器中（`simp`、`grind`、`grind!`、`grind?`、`grind!?`、`aesop`、`instance`、`default_instance`）。

**6. 索引同步。** `STATEMENTS.md` 与 `PROOFS.md` 按表格解析：各自必须恰好包含一张固定表头的表；每行 ID 必须存在于目录且只出现一次；域、路径、状态、公理配置必须与目录一致；`PROOFS.md` 的定理集合必须与 `verified_declarations` 完全一致——同名、不重复、不遗漏。

**7. 陈述哈希锁。** 该检查在敏感信息扫描之前运行，因此即使另有文件违反卫生规则，被篡改的陈述也会被报出。`scripts/statement_hashes.json` 把十六个文件映射到整文件 SHA-256，`scripts/check_repo.py` 逐个重算。范围由三条路径模式界定——`Conjectures/*.lean`、`ComparatorChallenges/*.lean` 与 `Papers/*/Statement.lean`——今天匹配六份论文 `Statement.lean`、两份顶层猜想文件与八份 comparator 挑战文件。这些模式不递归，因此嵌在这些目录之下的陈述（例如 `Conjectures/Mohar/` 下的文件）不在锁内。摘要不符、被锁文件缺失、以及匹配到规则却未登记的文件，都会报错。

锁覆盖的范围比看上去窄。它按整文件计算，因此在被锁陈述文件**内部**改动证明体同样会改变摘要；而被锁陈述导入的文件（例如 `Defs.lean`）完全不在锁内。"只改证明体"因此是一条由审查执行的贡献规则，检查器只回答这十六个文件是否与登记时逐字节一致。

**8. 内核审计。** 对每个 `proved` 与 `statement_audited` 条目，按声明组调用 `scripts/verify_axioms.sh`，分两种模式：

- **证明模式**（`--profile standard_only` 或 `--profile megatheorems`），用于 `proved` 条目：先构建模块，然后在 Lean 环境中确认每个名称是真正的 `theorem`、定义模块与目录一致，且传递公理集中不含 `sorryAx`、`Lean.ofReduceBool`、`Lean.trustCompiler`，也不含该档位允许集合之外的公理。
- **陈述模式**（`--check-statement`），用于 `statement_audited` 条目：只检查存在性与定义模块归属，不查询定理类型与公理，因为陈述文件不一定包含证明。

只有证明模式使用档位，且把它当作允许的超集：`standard_only` 条目可以只用其中两条公理，放宽档位也不会导致失败。陈述模式完全不看公理。审计按条目进行，覆盖目录具名的声明。

## 故障注入自测

`python3 -B scripts/self_test_ci.py` 会在临时目录里搭建一个微型项目——复制检查脚本与工具链固定信息，并生成示例陈述与证明——再针对故意有缺陷的输入逐项运行检查——被篡改的陈述、假证明、未授权公理——并断言每一项都以预期诊断被拒绝。没有这样的自测，"检查器能拦住 X"只是对代码的假设，而不是已演示的性质。

自测只写入临时目录，也不要求预先构建整个仓库；它不校验仓库自身的内容。

## 检查确立的结论

- 具名声明存在、位于目录声明的模块中、可编译。
- 对 `proved` 条目：它们是定理，证明完整，无 `sorry`、无 `admit`、无编译器信任旁路。
- 对 `proved` 条目：公理依赖落在允许集合内。这是上界，不是精确足迹。
- 源码扫描拒绝 megatheorem 命名空间之外的一切 `axiom` 声明，因此未登记的公理不会出现在项目其他地方。该命名空间内的公理由第 4 步的注册表检查治理，而不是逐声明比对。
- 两个散文索引与机器目录在检查器比较的字段上一致：ID、域、路径、状态、公理配置、已声明定理集合。行序与 `Statement / Target` 文字不参与比较。

## 检查不确立的结论

内核验证确认一个证明栖居某个类型，但对类型是否是"想要的那个化学"一无所知：空定义、没有任何物理系统满足的过强假设、符号写反的陈述，都能顺利通过内核。

这个缺口本应由语义审查而非工具补上：每个陈述、每个假设结构、每次与文献的对照都要独立审查，且记录是 `statement_audited` 条目的必需字段。对已经标记 `proved` 的条目，这些审查并未记录在本仓库中；该记录应视为**待核定**，而不是由本页确立。阅读结论时，请把假设结构当作定理的一部分：`M3-Marcus` 中的定理是关于透热（diabatic）零耦合模型的定理，不是关于电子转移的一般结论。

## 失败定位

| 现象 | 原因 |
|---|---|
| `[private-key]`、`[token]`、`[local-path]`、`[thread-link]` | 已跟踪文件里含禁用模式；改文件，不要改规则 |
| `[private-filename]` | 治理类文件被按名提交，它不属于公开树 |
| `invalid lean_version` / `invalid toolchain` | `formalization.yaml` 与 `lean-toolchain` 不一致 |
| `invalid domain` / `invalid status` | 目录取值超出固定词汇表 |
| `declaration module outside entry path` | `verified_declarations` 的模块位于条目并不拥有的文件 |
| `[sorry]`、`[axiom]`、`[import all]`、`[csimp]`、`[extern]` | 源码策略违规，带文件名与行号 |
| `[sync] PROOFS.md: theorem set mismatch` | 索引列出的定理与目录不同；按 `verified_declarations` 重新生成该行 |
| `[sync] expected one table with the ... header` | 出现了第二张表，或表头不再匹配。两个文件除单表外应保持无竖线 |
| `[statement-hash] <file>: expected ..., actual ...` | 被锁定的陈述被改动；还原它，或在同一受审提交内更新 `scripts/statement_hashes.json` |
| `verify_axioms.sh` 中的 `lake build` 失败 | 模块无法编译，或未被任何已构建目标导入 |

检查失败即报错，因此"目录改一半、索引改一半"会以错误形式暴露，而不会静默通过。这是刻意设计：先改事实来源，再改视图。

## CI

`.github/workflows/ci.yml` 在推送到 `main` 以及**目标分支为 `main` 的** PR 上运行同一序列：`lake exe cache get`、`scripts/build_all.sh`，然后带公理审计的 `python3 -B scripts/check_repo.py`。修改 workflow 文件本身的 PR 会被留待维护者审查后合入，因为 workflow 改动不在这套防线覆盖范围内；这条审查规则是项目政策，而不是已提交的 workflow 能自我保证的事实。

## 复现单条结论

```bash
scripts/verify_axioms.sh --profile standard_only \
  ChemPaperLib.Thermodynamics.GibbsPhaseRule \
  ChemPaperLib.Thermodynamics.GibbsPhaseRule.gibbs_phase_rule_add
```

对合法依赖已登记公理的条目使用 `--profile megatheorems`；对证明位于别处的陈述文件使用 `--check-statement`。模块名与声明名必须是合法 Lean 标识符，脚本在插值进 Lean 源码之前先校验，因此畸形名称会被拒绝而不是被编译。
