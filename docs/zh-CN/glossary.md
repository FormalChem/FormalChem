# 术语表

> 中文译本，对应英文 [`docs/glossary.md`](../glossary.md)，以英文版为准。
> 同步标记：与英文页同提交维护。

FormalChem 中按精确含义使用的术语。一个词同时有化学义与 Lean 义时，两者都给出。

## 仓库与目录

**条目（entry）。** [`formalization.yaml`](../../formalization.yaml) 中登记的一个单位：一个模块、一个论文或模型套件、一个猜想、一个 comparator 挑战。条目带 `id`、`domain`、`kind`、`status` 与公理配置。登记簿的当前总量由登记簿自身生成，见首页与[域目录](domains/README.md)，不在正文中另抄一份。

**类型（kind）。** 条目是什么：`core_library`（可复用的 `ChemPaperLib` 模块）、`paper`（单篇论文或单个标准模型的形式化）、`conjecture`（猜想路线陈述）、`comparator`（最小导入的自包含目标）。

**状态（status）。** 生命周期位置：`planned`（已界定未起草）、`in_progress`（起草或审查中）、`statement_audited`（可编译且通过语义审查）、`proved`（零 `sorry` 证明已合入并通过内核验证）。只有 `proved` 条目出现在 [`PROOFS.md`](../PROOFS.md)。

**登记簿（registry）。** [`formalization.yaml`](../../formalization.yaml)。已证条目、其状态与已声明定理的唯一来源；散文文档是它的视图。

**地基目录（foundation catalog）。** [`catalog/domains/<Domain>.yaml`](../../catalog/README.md)，每域一个文件。列出**拟在所列目标路径上形式化**的经典化学结论，附目标路径、前置、三条目标陈述、一手参考文献与范围说明。它记录意图而非证据：一条条目不是“已证”的主张，也没有自动检查校验它是否符合 schema。第一版目录已关闭：范围内模块均已毕业进入库中，未毕业的少数模块标为超出范围，因此“目录”指这处存储本身，而不是一份待办清单；说“登记簿”才指 `formalization.yaml`——两者口头上都叫 catalog，这里按此区分。

**地基模块。** 地基目录中的一条记录，例如 `CAT-THERMO-001`。难度分为 `Starter`（定义与标准 Mathlib 的直接推论）、`Intermediate`（需要非平凡构造或多步论证）、`Hard`（研究级工具）。模块毕业指它被证明、登记，并在同一次 PR 内从其域文件中删除。

**核心定理目标（key theorem target）。** 一个地基模块据以验收的三条陈述，列在 `key_theorems` 下。每模块固定三条，因此目录给出的“核心定理”档位数字是模块数的三倍；同时引用的更大数字是对完成后的库中 `verified_declarations` 的估计，不是目录的计数。

**声明（declaration）。** 一个具名 Lean 常量——`theorem`、`def`、`structure` 等。`verified_declarations` 列出条目主张的定理，检查器要求每个都位于条目自身的 `path` 内；陈述与证明分处两个文件时位于 `proof_path` 内。

**条目 ID。** 稳定公开标签，如 `M2-GibbsPhaseRule`。里程碑前缀：`CORE-` 基础、`M1-`、`M2-`、`M3-`、`M4-`。

## 验证

**内核（kernel）。** Lean 4 的可信核心。只有内核检查通过证明项，定理才被接受；其余都是围绕它的细化。

**`sorry`。** Lean 中省略证明的占位符。源码扫描在核心库源码、vendored 源码和支撑 `proved` 条目的文件中拒绝 `sorry` 与 `admit`。证明模式的审计还拒绝传递依赖中的 `sorryAx`。

**`admit`。** `sorry` 的战术写法，同样被拒绝。

**`standard_only`。** 只允许 `propext`、`Classical.choice`、`Quot.sound` 的公理配置。全部已证条目使用它；`statement_audited` 条目均声明为 `pending_proof`。

**公理审计。** 查询定理的传递公理依赖。`scripts/verify_axioms.sh` 通过 `Lean.collectAxioms` 执行，并额外确认具名声明是真正的 `theorem` 且位于预期模块。

**编译器信任公理。** `Lean.ofReduceBool` 与 `Lean.trustCompiler`：会让原生求值替代证明，任何档位下都被拒绝，与 `sorryAx` 并列。

**Megatheorem（已退役）。** 历史保留用于登记上游公理的命名空间（`Chemlib/Megatheorems/`），已于 `chemlib@v0.34.0` 与 `FormalChem@v0.12.0` 退役。当前全部活跃核心定理均在 `standard_only` 公理（`propext`、`Classical.choice`、`Quot.sound`）下核验通过。

**传染防火墙。** 禁止在公理上施加全局自动化属性（`simp`、`grind`、`aesop`、`instance`、`default_instance`）的 CI 规则，避免注册公理在无关证明中被隐式消解。

**语义审查。** 独立检查 Lean 陈述是否表达了化学想说的内容。内核给不出这个保证：类型检查证明的是“证明栖居此类型”，而不是“类型是正确模型”。

**空泛（vacuity）。** 仅因假设不可满足、或定义退化而成立的陈述。已知风险类别与审查重点，内核无法识别。

## 假设与模型

**前提结构体与 `## Physical Scope`。** 承载结论经验内容的类型化领域语义结构（登记于 `catalog/premise_structures.yaml`）——理想溶液、稀溶液、平均场相互作用等——作为前提传入，使物理近似不会藏进定义。每个前提结构体均附同文件公开非空见证，每个库模块均配备 `## Physical Scope` 文档小节（含前提模块为五点式），由 [`ASSUMPTION_LEDGER.md`](ASSUMPTION_LEDGER.md) 与 [`domains/README.md`](domains/README.md) 按域汇总。

**理想溶液。** 活度系数为 1，浓度可代替活度的模型。`M3-AcidBase` 与 `M3-BeerLambert` 使用。

**平均场。** 吸附物侧向相互作用取平均，得到相互作用矩阵而非空间场。`M1-A2` 使用；超越平均场的关联仍是开放项。

**QSSA（准稳态近似）。** 令快速中间体导数为零。`M3-QSSA` 不取奇异极限，而是给出近似误差界。

**透热（diabatic）/ 绝热。** 透热自由能面保持电子态固定，并在过渡态处交叉；绝热面对角化电子耦合、避免交叉。`M3-Marcus` 是零电子耦合的透热模型。

**重组能（$\lambda$）。** 在固定电子态下把核从反应物平衡几何移到产物平衡几何的自由能代价。

**NESS（非平衡稳态）。** 由边界条件或外场驱动维持、净通量非零的稳态。`M1-A1` 的核心。

**亏度（$\delta = n - \ell - s$）。** 反应网络理论中复合物数减连接类数减化学计量秩。亏零与亏一定理约束正稳态的个数。

**复平衡。** 每个复合物的总流入等于总流出的稳态，强于化学计量平衡。

**全局吸引子猜想（GAC）。** 对存在正复平衡稳态的质量作用系统，每条正轨迹收敛到自己化学计量相容类内唯一的复平衡稳态。用于证明假设的复平衡见证不必与初态同类。

**基本通量模式（EFM）。** 代谢网络支撑极小的稳态通量向量，等价于尖通量锥的极射线。

**通量平衡分析（FBA）。** 在界约束下对稳态通量做线性优化；这里关心的是对偶与守恒池，而不是数值求解。

**Thiele 模数（$\phi$）。** 多孔颗粒中一阶等温反应的无量纲群 $\phi = L\sqrt{k/D_{\mathrm{eff}}}$，$L$ 为特征长度；其平方 $\phi^2$ 才是反应与扩散特征速率之比，有效因子 $\eta(\phi)$ 衡量速率折扣。

**Semenov 数（$\psi$）。** 集总热失控分析中的无量纲放热参数；临界相切发生在 $\psi_c = 1/e$。

**Birge–Sponer。** 相邻振动间距与振动指标之间的线性关系，给出有限束缚能级数与解离能求和。

**动力学同位素效应（KIE）。** 同位素体之间的速率比，此处用完整单模谐振配分函数计算。

**Pourbaix 图。** $(E_h, \mathrm{pH})$ 平面上的优势区图；FormalChem 把优势域处理为仿射半空间的交，因此是凸多边形区域。

**停留时间。** 守恒量在开放良好混合箱模型中平均停留的时间；恒等式 $\tau = \mathbf{1}^\top M^*/F_{\mathrm{in}}$ 把它与稳态库存联系起来。

## Lean 与 Mathlib

**Mathlib。** `ChemPaperLib` 所依赖的 Lean 4 数学库，固定在 `v4.37.1`。

**Lake。** Lean 的构建系统；`lakefile.toml` 声明 `scripts/build_all.sh` 构建的库。

**`autoImplicit = false`。** 未绑定标识符直接报错，而不是被隐式泛化。在 `lakefile.toml` 中全项目设置，因此拼写错误不会悄悄变成假设。

**命名空间。** 点分名称作用域。`ChemPaperLib.Thermodynamics.GibbsPhaseRule` 既是模块名也是其声明的命名空间。

**导入边界。** 核心库不得导入 `Papers`、`Conjectures`、`ComparatorChallenges` 的规则，保证依赖单向。

**定义模块检查。** 确认声明所属模块与目录声明一致，防止把无关上游定理当作条目自身成果。
