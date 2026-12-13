# 已形式化论文与前沿猜想总表

<sub>English：[`PAPERS.md`](../PAPERS.md) · 英文页为准，两页在同一次提交内维护。</sub>

本页汇总 FormalChem 的全部伴随论文、GitHub 原生推导导读、猜想路线套件与 `Papers/` 已形式化论文模块，包括在 [`papers-v0.3`](https://github.com/FormalChem/FormalChem/releases/tag/papers-v0.3) Release 公开 PDF、分配永久 Zenodo DOI 并附仓内 LaTeX 源码的猜想路线伴随论文，GitHub 原生 `DERIVATION.md` 推导导读，其余猜想条目，`Papers/` 下的已形式化论文模块，以及相关项目。各项计数见下方生成的数据块。

## 基线

- **工具链：** Lean 4.36.0 与 Mathlib `v4.36.0`——Lean 由 [`lean-toolchain`](../../lean-toolchain) 固定，Mathlib 由 [`lake-manifest.json`](../../lake-manifest.json) 固定。
<!-- generated:totals:begin -->
> **当前已验证总量：** 8,762 条内核验证定理，分布于 400 个已证条目（核心库 7,644、论文 151、猜想 966、comparator 1），另有 18 条已审声明，分布于 8 个已审陈述条目。
<!-- generated:totals:end -->

<!-- generated:paper-facts:begin -->
- **14 篇伴随论文**已发布 PDF，合计 **954 条已验证定理**。
- **13 份 `DERIVATION.md` 推导指南**，覆盖全部前沿猜想套件。
- `Papers/` 下 **8 套**已形式化论文，共 **151 条已验证定理**。
<!-- generated:paper-facts:end -->

此处列出的声明全部处于 `standard_only` 公理配置（`propext`、`Classical.choice`、`Quot.sound`），零 `sorry`。
- **索引与门户：** 逐定理索引见 [`PROOFS.md`](../PROOFS.md)，陈述目标见 [`STATEMENTS.md`](../STATEMENTS.md)，按学科浏览的门户站点见 [formalchem.github.io/website](https://formalchem.github.io/website/)。

本页全部条目数与声明数直接取自 [`formalization.yaml`](../../formalization.yaml)；PDF 页数取自 [`papers-v0.3`](https://github.com/FormalChem/FormalChem/releases/tag/papers-v0.3) 已发布文档。

## 如何理解猜想轨道

`kind: conjecture` 且 `status: proved` 的条目，表示登记的 Lean 陈述已有经内核验证的证明或反驳；这并不表示该问题在登记时仍然开放，登记簿不记录这一点。`kind: conjecture` 且 `status: statement_audited` 的条目是已陈述但尚未证明的目标；该类条目为 `CONJ-SquareLatticeSAW`，见[第 2 节](#2-其他前沿猜想套件)。

验证主张只覆盖 Lean 陈述及其证明，不覆盖周边文献；FormalChem 不声称任何外部结果已被验证。部分套件为条件结论：它们在 Lean 源码、伴随手稿与对应 `DERIVATION.md` 中显式列出的假设之下证明装配结果或界。依赖某项结果前，请先查阅 [`STATEMENTS.md`](../STATEMENTS.md) 与对应的 Lean 源码。

## 1. 已发布 PDF 与永久 Zenodo DOI 的伴随论文

前沿猜想配有独立伴随论文，页数与定理数见下表。全部 PDF 均已在 GitHub Release [`papers-v0.3`](https://github.com/FormalChem/FormalChem/releases/tag/papers-v0.3) 公开生效，每篇均配有永久 Zenodo DOI、仓内 LaTeX 源码（`paper/main.tex`）及 GitHub 原生 [`DERIVATION.md`](#1-已发布-pdf-与永久-zenodo-doi-的伴随论文) 推导导读。定理列为 [`formalization.yaml`](../../formalization.yaml) 中登记的内核验证声明数；描述列给出该套件的登记结果描述。

<!-- generated:papers-table:1:begin -->
| # | 套件 | 登记结果描述 | 域 | 定理数 | 页数 | PDF（`papers-v0.3`） | Zenodo DOI | LaTeX 源码 | 推导导读 |
|---:|---|---|---|---:|---:|---|---|---|---|
| 1 | [`Conjectures/UniversalIonization/`](../../Conjectures/UniversalIonization/) | 径向过剩电荷的余弦平方和证书与条件化非渐近电离界 | `QuantumChemistry` | 62 | 22 | [PDF](https://github.com/FormalChem/FormalChem/releases/download/papers-v0.3/UniversalIonization.pdf) | [10.5281/zenodo.25106392](https://doi.org/10.5281/zenodo.25106392) | [`main.tex`](../../Conjectures/UniversalIonization/paper/main.tex) | [`DERIVATION.md`](../../Conjectures/UniversalIonization/DERIVATION.md) |
| 2 | [`Conjectures/ElectrocatalysisGlobalLimits/`](../../Conjectures/ElectrocatalysisGlobalLimits/) | 非平衡多步电催化中的严格全局动力学–热力学极限 | `Electrochemistry` | 51 | 31 | [PDF](https://github.com/FormalChem/FormalChem/releases/download/papers-v0.3/ElectrocatalysisGlobalLimits.pdf) | [10.5281/zenodo.25106397](https://doi.org/10.5281/zenodo.25106397) | [`main.tex`](../../Conjectures/ElectrocatalysisGlobalLimits/paper/main.tex) | [`DERIVATION.md`](../../Conjectures/ElectrocatalysisGlobalLimits/DERIVATION.md) |
| 3 | [`Conjectures/LowerEndotacticPersistence/`](../../Conjectures/LowerEndotacticPersistence/) | 任意正维数下 lower-endotactic 反应网络中有界正轨迹的一致持久性 | `Kinetics` | 14 | 37 | [PDF](https://github.com/FormalChem/FormalChem/releases/download/papers-v0.3/LowerEndotacticPersistence.pdf) | [10.5281/zenodo.25106402](https://doi.org/10.5281/zenodo.25106402) | [`main.tex`](../../Conjectures/LowerEndotacticPersistence/paper/main.tex) | [`DERIVATION.md`](../../Conjectures/LowerEndotacticPersistence/DERIVATION.md) |
| 4 | [`Conjectures/PerdewSunFx/`](../../Conjectures/PerdewSunFx/) | Perdew–Sun 精确交换猜想：经内核核验的 $F_x < 1.20$ 界与两电子径向转移精确定理 | `QuantumChemistry` | 61 | 15 | [PDF](https://github.com/FormalChem/FormalChem/releases/download/papers-v0.3/PerdewSunFx.pdf) | [10.5281/zenodo.25106406](https://doi.org/10.5281/zenodo.25106406) | [`main.tex`](../../Conjectures/PerdewSunFx/paper/main.tex) | [`DERIVATION.md`](../../Conjectures/PerdewSunFx/DERIVATION.md) |
| 5 | [`Conjectures/LJ8GlobalMin/`](../../Conjectures/LJ8GlobalMin/) | 三维未截断八粒子 Lennard-Jones 团簇全局唯一性的条件化组装，附证书可靠性、分离、稀疏图排除与局部刚性引理 | `Structure` | 78 | 30 | [PDF](https://github.com/FormalChem/FormalChem/releases/download/papers-v0.3/LJ8GlobalMin.pdf) | [10.5281/zenodo.25106408](https://doi.org/10.5281/zenodo.25106408) | [`main.tex`](../../Conjectures/LJ8GlobalMin/paper/main.tex) | [`DERIVATION.md`](../../Conjectures/LJ8GlobalMin/DERIVATION.md) |
| 6 | [`Conjectures/BeIonization/`](../../Conjectures/BeIonization/) | 铍电离上界 $N_c(4) \le 6$（以 `AtomicSpectralModel` 为条件），经恒定屏蔽二次移除、11 叶 Bernstein 屏蔽证书与四个有理 Riccati 超解 | `QuantumChemistry` | 23 | 38 | [PDF](https://github.com/FormalChem/FormalChem/releases/download/papers-v0.3/BeIonization.pdf) | [10.5281/zenodo.25106414](https://doi.org/10.5281/zenodo.25106414) | [`main.tex`](../../Conjectures/BeIonization/paper/main.tex) | [`DERIVATION.md`](../../Conjectures/BeIonization/DERIVATION.md) |
| 7 | [`Conjectures/MullerQ2Atomic/`](../../Conjectures/MullerQ2Atomic/) | 物理自旋 $q=2$（类氖原子）下 Müller 下界的条件化反例（显式连续模型接口与区间端点假设），以及在显式连续模型接口下的双侧 CHF 反驳与两电子类氦原子在 $\alpha \in (1/2, 1]$ 上的幂泛函违例阈值（$\alpha = 1/2$ 端点下界引自 Frank–Lieb–Seiringer–Siedentop 2007） | `QuantumChemistry` | 149 | 35 | [PDF](https://github.com/FormalChem/FormalChem/releases/download/papers-v0.3/MullerQ2Atomic.pdf) | [10.5281/zenodo.25106416](https://doi.org/10.5281/zenodo.25106416) | [`main.tex`](../../Conjectures/MullerQ2Atomic/paper/main.tex) | [`DERIVATION.md`](../../Conjectures/MullerQ2Atomic/DERIVATION.md) |
| 8 | [`Conjectures/MorseAnd2DLJ/`](../../Conjectures/MorseAnd2DLJ/) | 平面未截断 Lennard-Jones 团簇（$N = 5, 6, 7$）与 Morse 团簇（$N = 4, 8$）全局最优性的条件化组装及刚性/分离引理 | `Structure` | 106 | 13 | [PDF](https://github.com/FormalChem/FormalChem/releases/download/papers-v0.3/MorseAnd2DLJ.pdf) | [10.5281/zenodo.25106421](https://doi.org/10.5281/zenodo.25106421) | [`main.tex`](../../Conjectures/MorseAnd2DLJ/paper/main.tex) | [`DERIVATION.md`](../../Conjectures/MorseAnd2DLJ/DERIVATION.md) |
| 9 | [`Conjectures/CatalysisHopfERK/`](../../Conjectures/CatalysisHopfERK/) | 对 Feliu–Kaihnsa Hopf 猜想的催化逆步删除反例，以及锐 ERK 稳态界 | `Kinetics` | 102 | 22 | [PDF](https://github.com/FormalChem/FormalChem/releases/download/papers-v0.3/CatalysisHopfERK.pdf) | [10.5281/zenodo.25106429](https://doi.org/10.5281/zenodo.25106429) | [`main.tex`](../../Conjectures/CatalysisHopfERK/paper/main.tex) | [`DERIVATION.md`](../../Conjectures/CatalysisHopfERK/DERIVATION.md) |
| 10 | [`Conjectures/PhaseEqThermo/`](../../Conjectures/PhaseEqThermo/) | 一般 $n$ 组分 NRTL 吉布斯能的严格凸性判据，附 Wilson、Tsuboka–Katayama 与正规溶液配套结论 | `Thermodynamics` | 106 | 23 | [PDF](https://github.com/FormalChem/FormalChem/releases/download/papers-v0.3/PhaseEqThermo.pdf) | [10.5281/zenodo.25106434](https://doi.org/10.5281/zenodo.25106434) | [`main.tex`](../../Conjectures/PhaseEqThermo/paper/main.tex) | [`DERIVATION.md`](../../Conjectures/PhaseEqThermo/DERIVATION.md) |
| 11 | [`Conjectures/FancherHorowitz/`](../../Conjectures/FancherHorowitz/) | Fancher–Horowitz 非平衡响应猜想的锐态数与图子阈值、最小正速率反例、固定 $(W,d)$ 灵敏度界的伴随对偶，以及 $Q_3$ 最小灵敏度勘误 | `StatisticalMechanics` | 63 | 23 | [PDF](https://github.com/FormalChem/FormalChem/releases/download/papers-v0.3/FancherHorowitz_TUR.pdf) | [10.5281/zenodo.25106436](https://doi.org/10.5281/zenodo.25106436) | [`main.tex`](../../Conjectures/FancherHorowitz/paper/main.tex) | [`DERIVATION.md`](../../Conjectures/FancherHorowitz/DERIVATION.md) |
| 12 | [`Conjectures/Mohar/`](../../Conjectures/Mohar/) | 对所有最大度 $d \ge 2$ 的 Mohar 中位特征值猜想、连通平均度松弛反证、非射影平面谱间隙与四次图结构界 | `Structure` | 64 | 25 | [PDF](https://github.com/FormalChem/FormalChem/releases/download/papers-v0.3/Mohar_MedianEigenvalues.pdf) | [10.5281/zenodo.25106438](https://doi.org/10.5281/zenodo.25106438) | [`main.tex`](../../Conjectures/Mohar/paper/main.tex) | [`DERIVATION.md`](../../Conjectures/Mohar/DERIVATION.md) |
<!-- generated:papers-table:1:end -->

`ElectrocatalysisGlobalLimits` 目录下除 [`main.tex`](../../Conjectures/ElectrocatalysisGlobalLimits/paper/main.tex) 外，逐声明对照附录另见 [`appendix.tex`](../../Conjectures/ElectrocatalysisGlobalLimits/paper/appendix.tex)。

## 2. 其他前沿猜想套件

其余猜想路线条目在 `papers-v0.3` 中尚无独立伴随论文 PDF。其中 `ZZUnimodality` 属前沿猜想，配有完整的 GitHub 原生 [`DERIVATION.md`](../../Conjectures/ZZUnimodality/DERIVATION.md) 与 [`README.md`](../../Conjectures/ZZUnimodality/README.md)。连同上述带伴随论文的套件，`ZZUnimodality` 与 `ComplexBalancedGAC.lean` 共同构成 [`formalization.yaml`](../../formalization.yaml) 中全部 `kind: conjecture` 内核验证声明。

<!-- generated:papers-table:2:begin -->
| 套件 | 标题 | 域 | 定理数 | 状态 | 原生文档 |
|---|---|---|---:|---|---|
| [`Conjectures/ZZUnimodality/`](../../Conjectures/ZZUnimodality/) | benzenoid 系统的 Clar（ZZ）多项式：catacondensed 系统的块图恒等式、对数凹性的无界失效、Darroch 众数界，以及无穷 pericondensed 族 | `OrganicAndInorganic` | 86 | `proved` | [`DERIVATION.md`](../../Conjectures/ZZUnimodality/DERIVATION.md) · [`README.md`](../../Conjectures/ZZUnimodality/README.md) |
| [`Conjectures/ComplexBalancedGAC.lean`](../../Conjectures/ComplexBalancedGAC.lean) | 复平衡全局吸引子猜想（登记陈述经 [`Papers/ComplexBalancedGAC/ComparatorAdapter.lean`](../../Papers/ComplexBalancedGAC/ComparatorAdapter.lean) 完成证明） | `Kinetics` | 1 | `proved` | [`Conjectures/README.zh-CN.md`](../../Conjectures/README.zh-CN.md) |
| [`Conjectures/SquareLatticeSAW.lean`](../../Conjectures/SquareLatticeSAW.lean) | 二维方晶格自回避行走的 Nienhuis 强渐近标度猜想 | `PolymerAndSoftMatter` | 0 | `statement_audited` | [`Conjectures/README.zh-CN.md`](../../Conjectures/README.zh-CN.md) |
<!-- generated:papers-table:2:end -->

`CONJ-SquareLatticeSAW` 是开放目标：已通过独立语义审查并在 [`scripts/statement_hashes.json`](../../scripts/statement_hashes.json) 中哈希锁定，含已证的行走计数健全性引理，但尚无一般命题的证明。

## 3. 已形式化的论文套件

`kind` 为 `paper` 的条目位于 `Papers/` 下，其定理数见上表。每个目录均配有哈希锁定的 `Statement.lean` 及将原文结果映射到 Lean 声明的 `README.md`。

<!-- generated:papers-table:3:begin -->
| ID | 套件 | 标题 | 域 | 定理数 |
|---|---|---|---|---:|
| `M1-B1` | [`Papers/DeficiencyTheory/`](../../Papers/DeficiencyTheory/) | Feinberg Deficiency Zero and Deficiency One Theorems | `Kinetics` | 8 |
| `M1-B2` | [`Papers/ComplexBalancedGAC/`](../../Papers/ComplexBalancedGAC/) | Complex-Balanced Global Attractor Conjecture | `Kinetics` | 4 |
| `M1-A1` | [`Papers/ElectrocatalysisHER_OER/`](../../Papers/ElectrocatalysisHER_OER/) | Non-Equilibrium Global Convergence and Monotonicity of HER/OER Electrocatalytic Microkinetics | `Electrochemistry` | 8 |
| `M1-A2` | [`Papers/FrumkinMultistationarity/`](../../Papers/FrumkinMultistationarity/) | Global Stability and Multistationarity Thresholds for Frumkin/Temkin Lateral-Interaction Surface Networks | `SurfaceAndCatalysis` | 11 |
| `M4-A4` | [`Papers/ElectrocatalysisScalingWall/`](../../Papers/ElectrocatalysisScalingWall/) | Universal scaling wall for four-electron OER/ORR and its exact breaking criterion | `Electrochemistry` | 21 |
| `M4-A5` | [`Papers/NonIdealCRNT/`](../../Papers/NonIdealCRNT/) | Generalized Horn–Jackson dissipation and uniqueness for non-ideal complex-balanced networks | `Kinetics` | 24 |
| `M4-A6` | [`Papers/NH3SynthesisMechanisms/`](../../Papers/NH3SynthesisMechanisms/) | Ammonia Synthesis Mechanisms | `SurfaceAndCatalysis` | 39 |
| `M4-A7` | [`Papers/NH3SynthesisDeepTheory/`](../../Papers/NH3SynthesisDeepTheory/) | Ammonia Synthesis Deep Theory | `SurfaceAndCatalysis` | 36 |
<!-- generated:papers-table:3:end -->

## 4. 署名说明与相关项目

### 署名与学术责任说明

- **GitHub 归档与仓库记录：** `Gemini, Claude, GPT, Keqin Hu` —— 如实记录 AI 辅助形式化工作流及人工统筹与审查。
- **学术署名与责任主体：** `Keqin Hu`（Oasis Era，`hkq@lvzhou.tech`）在 Zenodo 归档及外部学术投稿中承担全部学术责任与通信联络。

### 相关项目

以下仓库为配套或姐妹项目。FormalChem 证明基座不依赖它们，也不对姐妹仓做定理计数或验证背书，与[上游评估与独立复现政策](ROADMAP.md#上游评估与独立复现政策)一致。

- [`FormalChemGen`](https://github.com/FormalChem/FormalChemGen)：FormalChem 组织下的配套仓库（Apache-2.0，v0.0 骨架），承载下游机理枚举、变异与数值仿真工具以消费 `ChemPaperLib`。
- [`FormalControl`](https://github.com/FormalControl/FormalControl)：控制理论姐妹仓，核心库为 `ControlPaperLib`（Apache-2.0，对齐 Lean `v4.36.0` 与同套 CI 及审计规范）。
- [`FormalControlGen`](https://github.com/FormalControl/FormalControlGen)：第二个控制理论姐妹仓（Apache-2.0，对齐 Lean `v4.36.0` 与同套 CI 及审计规范）。
