# 验证

> 中文译本，对应英文 [`docs/verification.md`](../verification.md)，以英文版为准。
> 同步标记：与英文页同提交维护。

本页描述的构建与全部机器检查都能从干净检出复现；已证条目背后的独立语义审查是另一层证据，记录于 [`SEMANTIC_AUDIT.md`](SEMANTIC_AUDIT.md)（本核心仓全部 **385 / 385（100.0%）** 条 `proved` 条目均已完成独立双模型语义审计：**172** 条 `verified_faithful`、**213** 条 `verified_with_caveats`、**0** 条 `needs_revision`、**0** 条待审、**0** 条 `stale`；见下）。本页说明检查证明了什么、不证明什么，以及失败时如何定位。

## 前置条件

| 要求 | 说明 |
|---|---|
| [`elan`](https://github.com/leanprover/elan) | 读取 `lean-toolchain`，选择 `leanprover/lean4:v4.36.0` |
| Python 3 + `PyYAML` | `pip install pyyaml`，或系统包 `python3-yaml` |
| 磁盘与内存 | Mathlib oleans 体积大；缓存热时一次完整审计才谈得上实用 |

## 命令

```bash
lake exe cache get          # 拉取预编译 Mathlib v4.36.0 oleans
bash scripts/build_all.sh   # 构建单一核心库目标（FormalChem）
python3 -B scripts/check_repo.py
```

`scripts/build_all.sh` 构建单一核心库目标（`FormalChem`）。随后 `scripts/check_repo.py` 执行下列审计。迭代期可加 `--skip-axioms` 只跑静态部分；提交前必须去掉。脚本以 `python3 -B scripts/check_repo.py` 方式调用（仓库内未给执行位）。

## `check_repo.py` 检查项

**1. 公开文件敏感信息检查。** 扫描全部已跟踪及未跟踪但未被忽略的文件，匹配私钥块、访问令牌、个人绝对路径与内部线程标识；文件名命中私有治理命名规则时直接失败。这些规则是固定模式，散文里的个人姓名等不在匹配范围内，由人工审查负责。

**2. 工具链与目录。** `lean-toolchain` 必须固定发行版；`formalization.yaml` 必须声明 `schema_version: 1`、项目名、`FormalChem`、Apache-2.0，以及与 `lean-toolchain` 完全一致的 Lean 版本与工具链字符串，并列出完整的 22 域；登记 385 条 `core_library` 条目（全部 `proved`），不含研究轨道条目。每个条目须有非空的 `id`、`title`、`domain`、`kind`、`path`、`status`、`axioms`，ID 唯一，域、类型、状态、公理配置取值合法。YAML 重复键被拒绝。

**3. 声明归属。** 对 `proved` 条目，`verified_declarations` 中的每个模块必须解析到条目自身 `path` 内的 `.lean` 文件——若声明了 `proof_path` 则解析到该文件。对 `statement_audited` 条目，`audited_declarations` 同理，且必须存在 `semantic_audit_record`。这道检查阻止条目为自己不定义的定理记账。

**4. Megatheorem 注册表。** `registry.yaml` 必须恰好声明三条标准公理；每个登记项需要 `Chemlib.Megatheorems.` 下唯一完全限定名、匹配模块，以及非空的 `reference`、`justification`、`review_record`，`discharge_status` 取 `open` / `in_progress` / `discharged`。

**5. 源码策略。** 项目源码、vendored 源码以及支撑 `proved` 条目的每个文件都会被去除注释与字符串后做词法扫描，拒绝：`unsafe`、`implemented_by`、`native_decide`、`import all`、`@[csimp]`、`@[extern]`，以及 `Chemlib/Megatheorems/` 之外的任何 `axiom`。`sorry` 与 `admit` 在每个 core、vendored 以及 `proved` 来源中被拒绝；该规则按文件适用，因此不在这些集合内的 Lean 文件（例如独立的 `statement_audited` 目标）不受这一条约束。核心库模块导入 `Papers`、`Conjectures`、`ComparatorChallenges` 是错误。在 `Chemlib/Megatheorems/` 下——即扫描器能解析公理目标的文件——对公理施加全局自动化属性会被拒绝；属性名单固定于扫描器中（`simp`、`grind`、`grind!`、`grind?`、`grind!?`、`aesop`、`instance`、`default_instance`）。

**6. 索引同步。** `STATEMENTS.md` 与 `PROOFS.md` 按表格解析：各自必须恰好包含一张固定表头的表；每行 ID 必须存在于目录且只出现一次；域、路径、状态、公理配置必须与目录一致；`PROOFS.md` 的定理集合必须与 `verified_declarations` 完全一致——同名、不重复、不遗漏。

**7. 陈述哈希锁。** 该检查在敏感信息扫描之前运行，因此即使另有文件违反卫生规则，被篡改的陈述也会被报出。`scripts/statement_hashes.json` 把被哈希锁定的陈述文件映射到整文件 SHA-256，`scripts/check_repo.py` 逐个重算。本核心库中该锁已随研究内容迁空（`{}`）：原 19 项陈述锁由伴随仓库 `FormalChem/FormalChem-Research` 承接，由 `python3 -B scripts/check_statement_hashes.py` 校验（而非根 `lake build`，因该仓 `defaultTargets = []`），并由 [`SEMANTIC_AUDIT.md`](../../docs/SEMANTIC_AUDIT.md) 中的 `SA-MIGRATION-RESEARCH-v1` 记录绑定拆仓前的 SHA-256。`scripts/verify_axioms.sh` 与 `.github/workflows/ci.yml` 在此仅覆盖 `FormalChem.*`。摘要不符、被锁文件缺失、以及匹配到规则却未登记的文件，都会报错；因此若将来新增被锁陈述，该机制仍然有效。

锁覆盖的范围比看上去窄。它按整文件计算，因此在被锁陈述文件**内部**改动证明体同样会改变摘要；而被锁陈述导入的文件（例如 `Defs.lean`）完全不在锁内。"只改证明体"因此是一条由审查执行的贡献规则，检查器只回答每个已登记的陈述文件是否与登记时逐字节一致。

**8. 内核审计。** `scripts/check_repo.py` 对全仓执行一次批量内核审计；`scripts/verify_axioms.sh` 继续作为单模块命令行入口保留，用于单个声明组。

- **全仓批量。** 单次 `lake env lean --stdin` 导入全部 **385** 个 `FormalChem.*` 模块，并遍历 `env.constants.map₁`，逐个检查各模块所拥有的常量。每个公开声明的公理足迹都必须落在允许集合内（不含 `sorryAx`、`Lean.ofReduceBool`、`Lean.trustCompiler`，也不含该档位之外的公理），任一模块中出现本地 `axiom` 声明即判失败。同一次批处理还核对"定义了自有常量的模块集合"与磁盘上的 **385** 个模块完全一致，因此存在但未登记、或已登记但缺失的模块都会被拒绝。
- **见证语义绑定。** 同一次批处理中，**245** 个前提结构必须各有一个同文件公开声明作为见证，且该声明的类型确实构造、定义或断言了该结构的居留者；检查器把声明的类型与结构名做解析比对，因此"存在见证但证明的是别的事"会被拒绝。
- **逐条目模式。** 在 `scripts/verify_axioms.sh` 下，**证明模式**（`--profile standard_only` 或 `--profile megatheorems`）用于 `proved` 条目：先构建模块，然后在 Lean 环境中确认每个名称是真正的 `theorem`、定义模块与目录一致，且传递公理集中不含 `sorryAx`、`Lean.ofReduceBool`、`Lean.trustCompiler`，也不含该档位允许集合之外的公理。**陈述模式**（`--check-statement`）用于 `statement_audited` 条目：只检查存在性与定义模块归属，不查询定理类型与公理，因为陈述文件不一定包含证明。

只有证明模式使用档位，且把它当作允许的超集：`standard_only` 条目可以只用其中两条公理，放宽档位也不会导致失败。陈述模式完全不看公理。批量审计把同一档位规则施加到每个核心模块的全部公开常量上，而不只限于目录具名的声明。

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

这个缺口本应由语义审查而非工具补上：每个陈述、每个假设结构、每次与文献的对照都要独立审查，且记录是 `statement_audited` 条目的必需字段。对 `proved` 条目，公开独立双模型语义审计记录保存在 [`SEMANTIC_AUDIT.md`](SEMANTIC_AUDIT.md)：拆仓后的当前核心目录中，全部 **385 / 385（100.0%）** 条 `core_library` `proved` 条目（覆盖全部 **7,748** 条已登记声明）均具当前有效的独立双模型语义审计且 **0 条 `stale`**（**172** 条 `verified_faithful`、**213** 条 `verified_with_caveats`、**0** 条 `needs_revision`、**0** 条待审），台账同时保留 **127** 条已迁入 `chemlib` 的记录与 **23** 条已冻结迁入研究仓的记录（作为历史对照，拆仓前的早期 `0bedb18d` 快照覆盖 160 / 525 条，之后已完成全量审计与分仓）。详见 [`docs/zh-CN/AI-POLICY.md`](AI-POLICY.md)。阅读结论时，请把假设结构当作定理的一部分：`M3-Marcus` 中的定理是关于透热（diabatic）零耦合模型的定理，不是关于电子转移的一般结论。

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
  FormalChem.Thermodynamics.Thermochemistry \
  FormalChem.Thermodynamics.Thermochemistry.hess_sum
```

对合法依赖已登记公理的条目使用 `--profile megatheorems`；对证明位于别处的陈述文件使用 `--check-statement`。模块名与声明名必须是合法 Lean 标识符，脚本在插值进 Lean 源码之前先校验，因此畸形名称会被拒绝而不是被编译。

## 构建性能画像（`ef2fd1a0` 基线）

在提交 `ef2fd1a0`（`ef2fd1a081ac87f3bba7801ac2e31f05aa973238`，PR #57 零裸导入之后的 10,126 作业基线）上，我们对全部 **513 / 513** 个叶模块（共 203,420 行）执行了可复现的单进程构建性能画像：

- **测试方法**：在隔离的源码导出环境中按单进程顺序强制重新生成每个模块的 `.olean`，记录全部 513 个模块的单进程耗时（wall time）与峰值常驻内存（Peak RSS）；随后对耗时最高的 Top-20 模块单独运行 `lean -Dprofiler=true`，采集分项与事件级耗时明细。
- **Profiler 口径说明**：下表中的所有 `cumulative.elaboration` 数值以及 `-Dprofiler=true` 类别/事件耗时均来自单独的 `-Dprofiler=true` 运行（而非无 profiler 的单进程耗时基线）。由于 Lean 的累计计时器包含剖析开销及并发/嵌套任务统计，单项累计值可能大于单进程 wall time。对于 Lean profiler 未附带声明名的事件（如 `type checking`、`simp`），仅按 Lean 实际报告的事件类别原样列出。
- **总体统计（513 个模块）**：
  - **累计顺序耗时**：**3,451.50 s**（57.52 分钟）
  - **单模块耗时**：最小 **0.83 s**（`FormalChem.Meta.Status`），中位数 **4.83 s**，p90 **12.15 s**，最大 **80.58 s**（`FormalChem.QuantumChemistry.JahnTeller`）
  - **单模块峰值 RSS**：最小 **492.6 MiB**（504,372 KB），中位数 **3,536.5 MiB**（3,621,416 KB），p90 **3,893.6 MiB**，最大 **5,922.7 MiB**（6,064,888 KB，`FormalChem.Structure.StereoisomerCounting`）

### 耗时最高的 Top-20 模块

| 排名 | 模块 | 行数 | 直接导入数 | 耗时 (s) | 峰值 RSS (MiB) | 主要 Profiler 类别 / 归因热点 |
|---:|---|---:|---:|---:|---:|---|
| 1 | `FormalChem.QuantumChemistry.JahnTeller` | 2,899 | 8 | 80.58 | 5,425.6 | `tactic execution` (63.3s)，`cumulative.elaboration` (5.13s)；最高事件：`tactic execution of Lean.Parser.Tactic.decide` (26.7s) |
| 2 | `FormalChem.Structure.StereoisomerCounting` | 801 | 5 | 79.03 | 5,922.7 | `blocked (unaccounted)` (110s)，`type checking` (57.9s)，`cumulative.elaboration` (988ms)；最高事件：`type checking` (24.2s) |
| 3 | `FormalChem.Dynamics.HopfBifurcation` | 3,404 | 8 | 43.33 | 4,576.3 | `tactic execution` (40.1s)，`cumulative.elaboration` (5.34s)；最高事件：`interpretation of Mathlib.Meta.FunProp.funPropTac._boxed` (5.1s) |
| 4 | `FormalChem.Dynamics.CenterManifold` | 2,025 | 6 | 42.19 | 3,656.2 | `tactic execution` (45.3s)，`cumulative.elaboration` (3.29s)；最高事件：`tactic execution of Lean.Parser.Tactic.refine` (11s) |
| 5 | `FormalChem.Composition.PassiveNetworks` | 2,174 | 5 | 37.42 | 2,948.9 | `tactic execution` (19.4s)，`simp` (15.4s)，`cumulative.elaboration` (3.7s)；最高事件：`simp` (9.06s) |
| 6 | `FormalChem.StatisticalMechanics.HardSphereFluid` | 428 | 3 | 37.02 | 3,862.5 | `interpretation` (40.5s)，`cumulative.elaboration` (553ms)；最高事件：`interpretation of Mathlib.Meta.FunProp.funPropTac._boxed` (13.9s) |
| 7 | `FormalChem.Structure.DegreeBoundedTrees` | 885 | 6 | 32.38 | 4,814.5 | `tactic execution` (33.7s)，`cumulative.elaboration` (859ms)；最高事件：`tactic execution of Lean.Parser.Tactic.exact` (10.5s) |
| 8 | `FormalChem.Dynamics.PoincareBendixson` | 1,334 | 5 | 27.30 | 3,946.0 | `tactic execution` (20.9s)，`cumulative.elaboration` (1.5s)；最高事件：`tactic execution of Lean.Parser.Tactic.simpa` (15.7s) |
| 9 | `FormalChem.EnvironmentalAndGeochemistry.StreeterPhelps` | 544 | 4 | 27.29 | 3,854.6 | `tactic execution` (20.5s)，`cumulative.elaboration` (396ms)；最高事件：`tactic execution of Lean.Parser.Tactic.exact` (8.87s) |
| 10 | `FormalChem.Electrochemistry.TafelIdentifiability.Main` | 638 | 9 | 27.06 | 3,813.1 | `interpretation` (30.7s)，`cumulative.elaboration` (693ms)；最高事件：`interpretation of Mathlib.Meta.FunProp.funPropTac._boxed` (7.13s) |
| 11 | `FormalChem.PolymerAndSoftMatter.ReptationDynamics` | 728 | 3 | 24.07 | 3,951.9 | `tactic execution` (25.2s)，`cumulative.elaboration` (590ms)；最高事件：`tactic execution of Lean.Parser.Tactic.refine` (20.3s) |
| 12 | `FormalChem.Foundations.WeylInequalities` | 379 | 3 | 23.59 | 3,254.2 | `tactic execution` (31.2s)，`cumulative.elaboration` (807ms)；最高事件：`tactic execution of Lean.Parser.Tactic.rewriteSeq` (27.3s) |
| 13 | `FormalChem.Dynamics.StableManifold` | 1,351 | 5 | 22.01 | 3,511.3 | `tactic execution` (13.9s)，`typeclass inference` (13.9s)，`cumulative.elaboration` (1.95s)；最高事件：`tactic execution of Lean.Parser.Tactic.refine` (4.55s) |
| 14 | `FormalChem.Foundations.CourantFischer` | 382 | 9 | 21.88 | 3,306.6 | `tactic execution` (27.6s)，`cumulative.elaboration` (4.29s)；最高事件：`tactic execution of Lean.Parser.Tactic.refine` (23s) |
| 15 | `FormalChem.OrganicAndInorganic.SN2WaldenInversion` | 281 | 3 | 20.46 | 3,565.4 | `tactic execution` (21.6s)，`cumulative.elaboration` (248ms)；最高事件：`tactic execution of Lean.Parser.Tactic.exact` (3.85s) |
| 16 | `FormalChem.Composition.StochasticPetri` | 362 | 8 | 20.35 | 3,421.3 | `tactic execution` (10.4s)，`typeclass inference` (9.04s)，`cumulative.elaboration` (471ms)；最高事件：`tactic execution of Lean.Parser.Tactic.change` (9.57s) |
| 17 | `FormalChem.OrganicAndInorganic.VSEPRGeometryPrediction` | 486 | 7 | 20.28 | 3,688.0 | `interpretation` (15s)，`cumulative.elaboration` (559ms)；最高非导入事件：`simp` (610ms) |
| 18 | `FormalChem.QuantumChemistry.ClebschGordan` | 755 | 7 | 20.19 | 3,972.8 | `interpretation` (12.2s)，`cumulative.elaboration` (2.15s)；最高非导入事件：`interpretation of Mathlib.Tactic._aux_Mathlib_Tactic_NormNum_Core___elabRules_Mathlib_Tactic_normNum_1._boxed` (2.35s) |
| 19 | `FormalChem.Biochemistry.ZeroOrderUltrasensitivity` | 590 | 11 | 19.57 | 2,776.3 | `interpretation` (44.7s)，`cumulative.elaboration` (467ms)；最高事件：`interpretation of Mathlib.Meta.FunProp.funPropTac._boxed` (16.6s) |
| 20 | `FormalChem.ComputationalChemistry.GaussianIntegrals` | 799 | 14 | 19.54 | 3,338.9 | `tactic execution` (23.3s)，`cumulative.elaboration` (671ms)；最高事件：`tactic execution of Lean.Parser.Tactic.congr` (17.4s) |

### 核心结论

- **长尾效应显著**：最慢的 20 个模块合计耗时 **645.54 s**，占全库顺序构建总耗时（**3,451.50 s**）的 **18.7%**；相比之下，模块耗时中位数仅为 **4.83 s**（p90 为 **12.15 s**）。峰值内存的中位数维持在 **3,536.5 MiB**，最高点出现在 `FormalChem.Structure.StereoisomerCounting`（**5,922.7 MiB**）。
- **瓶颈集中在策略执行与内核检查而非导入**：Top-20 模块的 `import` 耗时均处于 **1.76s–3.31s** 区间；主要开销来自策略执行（`decide`、`refine`、`rewriteSeq`、`exact`、`simpa`、`congr`、`change`）、`Mathlib.Meta.FunProp.funPropTac._boxed` 与 `norm_num` 解释执行，以及内核 `type checking`。
- **领域聚合入口的隔离效果**：导入 `Foundations + Kinetics + ChemicalEngineering` 三个领域聚合入口（**99 个模块 / 35,813 行**）可避开 `FormalChem.QuantumChemistry.JahnTeller`（80.58 s）、`FormalChem.Structure.StereoisomerCounting`（79.03 s）及 `FormalChem.Dynamics.HopfBifurcation`（43.33 s）等最重热点——Top-20 中仅有 `WeylInequalities`（#12，23.59 s）与 `CourantFischer`（#14，21.88 s）落在该聚合范围内。反之，导入完整的 `FormalChem.Dynamics` 聚合入口则会引入 `HopfBifurcation`（#3，43.33 s）以及 `CenterManifold`（#4，42.19 s）、`PoincareBendixson`（#8，27.30 s）和 `StableManifold`（#13，22.01 s）。
