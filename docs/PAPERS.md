# Formalized Papers and Frontier Conjectures

<sub>中文版：[`docs/zh-CN/PAPERS.md`](zh-CN/PAPERS.md) · the English page is canonical, and both pages are maintained in the same commit.</sub>

This page indexes all companion papers, native derivation guides, conjecture-track suites and formalized paper modules in FormalChem. It collects the conjecture-track companion papers released as PDFs in [`papers-v0.3`](https://github.com/FormalChem/FormalChem/releases/tag/papers-v0.3) with permanent Zenodo DOIs and LaTeX sources in-tree, the GitHub-native `DERIVATION.md` guides, the remaining conjecture suites, the formalized paper suites under `Papers/`, and related repositories. The counts are generated below.

## Baseline

- **Toolchain:** Lean 4.36.0 and Mathlib `v4.36.0` — Lean pinned by [`lean-toolchain`](../lean-toolchain), Mathlib by [`lake-manifest.json`](../lake-manifest.json).
<!-- generated:totals:begin -->
> **Current verified totals:** 8,779 kernel-verified theorems across 400 proved entries (7,661 core library, 151 paper, 966 conjecture and 1 comparator), plus 18 audited declarations across 8 statement-audited entries.
<!-- generated:totals:end -->

<!-- generated:paper-facts:begin -->
- **14 companion papers** with released PDFs, together carrying **954 verified theorems**.
- **13 `DERIVATION.md` guides**, one per frontier conjecture suite.
- **8 formalized paper suites** under `Papers/`, holding **151 verified theorems**.
<!-- generated:paper-facts:end -->

Every declaration listed here is in the `standard_only` axiom profile (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`.
- **Indices & portal:** Per-theorem index in [`PROOFS.md`](PROOFS.md), statement targets in [`STATEMENTS.md`](STATEMENTS.md), and chemistry-first portal at [formalchem.github.io/website](https://formalchem.github.io/website/).

The entry and declaration counts on this page are computed directly from [`formalization.yaml`](../formalization.yaml); PDF page counts are from the released documents in [`papers-v0.3`](https://github.com/FormalChem/FormalChem/releases/tag/papers-v0.3).

## How to read the conjecture track

An entry with `kind: conjecture` and `status: proved` holds a kernel-verified proof or disproof of the statement registered for it. It does not assert that the problem was open when the entry was registered; the registry does not record that. A `kind: conjecture` entry with `status: statement_audited` is a stated but unproved target. Such an entry is `CONJ-SquareLatticeSAW`, listed in [Section 2](#2-other-frontier-conjecture-suites).

A verification claim covers the Lean statement and its proof, not the surrounding literature. FormalChem does not claim that any external result has been verified. Several suites are conditional: they prove an assembly or a bound under explicit hypotheses stated in the Lean source, the companion manuscript and the corresponding `DERIVATION.md`. Read the registered statement in [`STATEMENTS.md`](STATEMENTS.md) and the Lean source before relying on a result.

## 1. Companion papers with released PDFs and Zenodo DOIs

Each frontier conjecture suite in this section has a self-contained companion paper, with the page count of the published PDF in its row. Every PDF is publicly released on GitHub Release [`papers-v0.3`](https://github.com/FormalChem/FormalChem/releases/tag/papers-v0.3), each with a permanent Zenodo DOI, in-tree LaTeX source (`paper/main.tex`) and a GitHub-native [`DERIVATION.md`](#1-companion-papers-with-released-pdfs-and-zenodo-dois) walkthrough. The theorem column counts the kernel-verified declarations registered in [`formalization.yaml`](../formalization.yaml); the description column states each suite's registered result description.

<!-- generated:papers-table:1:begin -->
| # | Suite | Registered result description | Domain | Thms | Pages | PDF (`papers-v0.3`) | Zenodo DOI | LaTeX | Derivation |
|---:|---|---|---|---:|---:|---|---|---|---|
| 1 | [`Conjectures/UniversalIonization/`](../Conjectures/UniversalIonization/) | Cosine sum-of-squares certificates for radial excess charge and conditional non-asymptotic ionization bounds | `QuantumChemistry` | 62 | 22 | [PDF](https://github.com/FormalChem/FormalChem/releases/download/papers-v0.3/UniversalIonization.pdf) | [10.5281/zenodo.25106392](https://doi.org/10.5281/zenodo.25106392) | [`main.tex`](../Conjectures/UniversalIonization/paper/main.tex) | [`DERIVATION.md`](../Conjectures/UniversalIonization/DERIVATION.md) |
| 2 | [`Conjectures/ElectrocatalysisGlobalLimits/`](../Conjectures/ElectrocatalysisGlobalLimits/) | Strict global kinetic-thermodynamic limits in nonequilibrium multi-step electrocatalysis | `Electrochemistry` | 51 | 31 | [PDF](https://github.com/FormalChem/FormalChem/releases/download/papers-v0.3/ElectrocatalysisGlobalLimits.pdf) | [10.5281/zenodo.25106397](https://doi.org/10.5281/zenodo.25106397) | [`main.tex`](../Conjectures/ElectrocatalysisGlobalLimits/paper/main.tex) | [`DERIVATION.md`](../Conjectures/ElectrocatalysisGlobalLimits/DERIVATION.md) |
| 3 | [`Conjectures/LowerEndotacticPersistence/`](../Conjectures/LowerEndotacticPersistence/) | Uniform persistence of bounded positive trajectories in lower-endotactic reaction networks of arbitrary positive dimension | `Kinetics` | 14 | 37 | [PDF](https://github.com/FormalChem/FormalChem/releases/download/papers-v0.3/LowerEndotacticPersistence.pdf) | [10.5281/zenodo.25106402](https://doi.org/10.5281/zenodo.25106402) | [`main.tex`](../Conjectures/LowerEndotacticPersistence/paper/main.tex) | [`DERIVATION.md`](../Conjectures/LowerEndotacticPersistence/DERIVATION.md) |
| 4 | [`Conjectures/PerdewSunFx/`](../Conjectures/PerdewSunFx/) | Perdew–Sun exact-exchange conjecture: kernel-checked $F_x < 1.20$ bound and exact two-electron radial transfer theorem | `QuantumChemistry` | 61 | 15 | [PDF](https://github.com/FormalChem/FormalChem/releases/download/papers-v0.3/PerdewSunFx.pdf) | [10.5281/zenodo.25106406](https://doi.org/10.5281/zenodo.25106406) | [`main.tex`](../Conjectures/PerdewSunFx/paper/main.tex) | [`DERIVATION.md`](../Conjectures/PerdewSunFx/DERIVATION.md) |
| 5 | [`Conjectures/LJ8GlobalMin/`](../Conjectures/LJ8GlobalMin/) | Conditional global-uniqueness assembly and certificate-soundness, separation, sparse-graph exclusion and local rigidity lemmas for the 3D untruncated eight-particle Lennard-Jones cluster | `Structure` | 78 | 30 | [PDF](https://github.com/FormalChem/FormalChem/releases/download/papers-v0.3/LJ8GlobalMin.pdf) | [10.5281/zenodo.25106408](https://doi.org/10.5281/zenodo.25106408) | [`main.tex`](../Conjectures/LJ8GlobalMin/paper/main.tex) | [`DERIVATION.md`](../Conjectures/LJ8GlobalMin/DERIVATION.md) |
| 6 | [`Conjectures/BeIonization/`](../Conjectures/BeIonization/) | Beryllium ionization bound $N_c(4) \le 6$, conditional on `AtomicSpectralModel`, via constant-screen quadratic removal, 11-leaf Bernstein screen certificate and four rational Riccati supersolutions | `QuantumChemistry` | 23 | 38 | [PDF](https://github.com/FormalChem/FormalChem/releases/download/papers-v0.3/BeIonization.pdf) | [10.5281/zenodo.25106414](https://doi.org/10.5281/zenodo.25106414) | [`main.tex`](../Conjectures/BeIonization/paper/main.tex) | [`DERIVATION.md`](../Conjectures/BeIonization/DERIVATION.md) |
| 7 | [`Conjectures/MullerQ2Atomic/`](../Conjectures/MullerQ2Atomic/) | Conditional Müller lower-bound counterexample at physical spin $q=2$ (neon-like atom) under explicit continuum-model interfaces and interval-endpoint hypotheses, plus conditional two-sided CHF continuum disproofs and conditional power-functional violation thresholds for $\alpha \in (1/2, 1]$ on two-electron He-like atoms ($\alpha = 1/2$ endpoint lower bound cited from Frank–Lieb–Seiringer–Siedentop 2007) | `QuantumChemistry` | 149 | 35 | [PDF](https://github.com/FormalChem/FormalChem/releases/download/papers-v0.3/MullerQ2Atomic.pdf) | [10.5281/zenodo.25106416](https://doi.org/10.5281/zenodo.25106416) | [`main.tex`](../Conjectures/MullerQ2Atomic/paper/main.tex) | [`DERIVATION.md`](../Conjectures/MullerQ2Atomic/DERIVATION.md) |
| 8 | [`Conjectures/MorseAnd2DLJ/`](../Conjectures/MorseAnd2DLJ/) | Conditional global-optimality assembly and rigidity/separation lemmas for planar untruncated Lennard-Jones ($N = 5, 6, 7$) and Morse clusters ($N = 4, 8$) | `Structure` | 106 | 13 | [PDF](https://github.com/FormalChem/FormalChem/releases/download/papers-v0.3/MorseAnd2DLJ.pdf) | [10.5281/zenodo.25106421](https://doi.org/10.5281/zenodo.25106421) | [`main.tex`](../Conjectures/MorseAnd2DLJ/paper/main.tex) | [`DERIVATION.md`](../Conjectures/MorseAnd2DLJ/DERIVATION.md) |
| 9 | [`Conjectures/CatalysisHopfERK/`](../Conjectures/CatalysisHopfERK/) | Catalytic reverse-step deletion counterexamples to the Feliu–Kaihnsa Hopf conjecture and sharp ERK steady-state bounds | `Kinetics` | 102 | 22 | [PDF](https://github.com/FormalChem/FormalChem/releases/download/papers-v0.3/CatalysisHopfERK.pdf) | [10.5281/zenodo.25106429](https://doi.org/10.5281/zenodo.25106429) | [`main.tex`](../Conjectures/CatalysisHopfERK/paper/main.tex) | [`DERIVATION.md`](../Conjectures/CatalysisHopfERK/DERIVATION.md) |
| 10 | [`Conjectures/PhaseEqThermo/`](../Conjectures/PhaseEqThermo/) | Strict convexity criterion for the general $n$-component NRTL Gibbs energy, with Wilson, Tsuboka–Katayama, and regular-solution companions | `Thermodynamics` | 106 | 23 | [PDF](https://github.com/FormalChem/FormalChem/releases/download/papers-v0.3/PhaseEqThermo.pdf) | [10.5281/zenodo.25106434](https://doi.org/10.5281/zenodo.25106434) | [`main.tex`](../Conjectures/PhaseEqThermo/paper/main.tex) | [`DERIVATION.md`](../Conjectures/PhaseEqThermo/DERIVATION.md) |
| 11 | [`Conjectures/FancherHorowitz/`](../Conjectures/FancherHorowitz/) | Sharp state-count and graph-minor thresholds for the Fancher–Horowitz nonequilibrium response conjectures, minimal positive-rate counterexamples, adjoint duality for the fixed-$(W,d)$ sensitivity bound, and a $Q_3$ minimal-sensitivity erratum | `StatisticalMechanics` | 63 | 23 | [PDF](https://github.com/FormalChem/FormalChem/releases/download/papers-v0.3/FancherHorowitz_TUR.pdf) | [10.5281/zenodo.25106436](https://doi.org/10.5281/zenodo.25106436) | [`main.tex`](../Conjectures/FancherHorowitz/paper/main.tex) | [`DERIVATION.md`](../Conjectures/FancherHorowitz/DERIVATION.md) |
| 12 | [`Conjectures/Mohar/`](../Conjectures/Mohar/) | Mohar median eigenvalue conjecture (all $d \ge 2$), connected average-degree disproof, non-projective-plane gaps, and quartic structural bounds | `Structure` | 64 | 25 | [PDF](https://github.com/FormalChem/FormalChem/releases/download/papers-v0.3/Mohar_MedianEigenvalues.pdf) | [10.5281/zenodo.25106438](https://doi.org/10.5281/zenodo.25106438) | [`main.tex`](../Conjectures/Mohar/paper/main.tex) | [`DERIVATION.md`](../Conjectures/Mohar/DERIVATION.md) |
<!-- generated:papers-table:1:end -->

For `ElectrocatalysisGlobalLimits`, the declaration-by-declaration theorem listing also appears in [`appendix.tex`](../Conjectures/ElectrocatalysisGlobalLimits/paper/appendix.tex) alongside [`main.tex`](../Conjectures/ElectrocatalysisGlobalLimits/paper/main.tex).

## 2. Other frontier conjecture suites

The remaining conjecture-track entries have no standalone companion PDF in `papers-v0.3`. `ZZUnimodality` is one of the frontier conjecture suites and carries a full GitHub-native [`DERIVATION.md`](../Conjectures/ZZUnimodality/DERIVATION.md) and [`README.md`](../Conjectures/ZZUnimodality/README.md). Together with the companion-paper suites above, `ZZUnimodality` and `ComplexBalancedGAC.lean` account for every kernel-verified `kind: conjecture` declaration in [`formalization.yaml`](../formalization.yaml).

<!-- generated:papers-table:2:begin -->
| Suite | Title | Domain | Theorems | Status | Native documentation |
|---|---|---|---:|---|---|
| [`Conjectures/ZZUnimodality/`](../Conjectures/ZZUnimodality/) | Clar (ZZ) polynomial of benzenoid systems: block-graph identity for catacondensed systems, unbounded log-concavity failure, Darroch mode bound, and infinite pericondensed families | `OrganicAndInorganic` | 86 | `proved` | [`DERIVATION.md`](../Conjectures/ZZUnimodality/DERIVATION.md) · [`README.md`](../Conjectures/ZZUnimodality/README.md) |
| [`Conjectures/ComplexBalancedGAC.lean`](../Conjectures/ComplexBalancedGAC.lean) | Complex-balanced global attractor conjecture (registered statement discharged via [`Papers/ComplexBalancedGAC/ComparatorAdapter.lean`](../Papers/ComplexBalancedGAC/ComparatorAdapter.lean)) | `Kinetics` | 1 | `proved` | [`Conjectures/README.md`](../Conjectures/README.md) |
| [`Conjectures/SquareLatticeSAW.lean`](../Conjectures/SquareLatticeSAW.lean) | Nienhuis strong asymptotic scaling conjecture for 2D square-lattice self-avoiding walks | `PolymerAndSoftMatter` | 0 | `statement_audited` | [`Conjectures/README.md`](../Conjectures/README.md) |
<!-- generated:papers-table:2:end -->

`CONJ-SquareLatticeSAW` is an open target: it has passed independent semantic review and is hash-locked in [`scripts/statement_hashes.json`](../scripts/statement_hashes.json), with proved walk-count sanity lemmas and no proof of the general conjecture.

## 3. Formalized paper suites

The entries with `kind: paper` formalize published results and standard kinetic models under `Papers/`; their verified theorem counts are generated in the table below. Each directory carries a `Statement.lean` (hash-locked) and a `README.md` mapping source claims to Lean declarations.

<!-- generated:papers-table:3:begin -->
| ID | Suite | Title | Domain | Theorems |
|---|---|---|---|---:|
| `M1-B1` | [`Papers/DeficiencyTheory/`](../Papers/DeficiencyTheory/) | Feinberg Deficiency Zero and Deficiency One Theorems | `Kinetics` | 8 |
| `M1-B2` | [`Papers/ComplexBalancedGAC/`](../Papers/ComplexBalancedGAC/) | Complex-Balanced Global Attractor Conjecture | `Kinetics` | 4 |
| `M1-A1` | [`Papers/ElectrocatalysisHER_OER/`](../Papers/ElectrocatalysisHER_OER/) | Non-Equilibrium Global Convergence and Monotonicity of HER/OER Electrocatalytic Microkinetics | `Electrochemistry` | 8 |
| `M1-A2` | [`Papers/FrumkinMultistationarity/`](../Papers/FrumkinMultistationarity/) | Global Stability and Multistationarity Thresholds for Frumkin/Temkin Lateral-Interaction Surface Networks | `SurfaceAndCatalysis` | 11 |
| `M4-A4` | [`Papers/ElectrocatalysisScalingWall/`](../Papers/ElectrocatalysisScalingWall/) | Universal scaling wall for four-electron OER/ORR and its exact breaking criterion | `Electrochemistry` | 21 |
| `M4-A5` | [`Papers/NonIdealCRNT/`](../Papers/NonIdealCRNT/) | Generalized Horn–Jackson dissipation and uniqueness for non-ideal complex-balanced networks | `Kinetics` | 24 |
| `M4-A6` | [`Papers/NH3SynthesisMechanisms/`](../Papers/NH3SynthesisMechanisms/) | Ammonia Synthesis Mechanisms | `SurfaceAndCatalysis` | 39 |
| `M4-A7` | [`Papers/NH3SynthesisDeepTheory/`](../Papers/NH3SynthesisDeepTheory/) | Ammonia Synthesis Deep Theory | `SurfaceAndCatalysis` | 36 |
<!-- generated:papers-table:3:end -->

## 4. Authorship, attribution and related projects

### Authorship and academic responsibility

- **GitHub archive & repository record:** `Gemini, Claude, GPT, Keqin Hu` — explicitly crediting the AI-assisted formalization workflow alongside human orchestration and review.
- **Academic & scholarly responsibility:** `Keqin Hu` (Oasis Era, `hkq@lvzhou.tech`) assumes academic responsibility for claims, curation and correspondence on Zenodo records and scholarly submissions.

### Related projects

The repositories below are related or companion projects. FormalChem does not depend on them and states no theorem count or verification claim for sister repositories, in line with the [upstream evaluation and independent reproduction policy](../roadmap/ROADMAP.md#upstream-evaluation-and-independent-reproduction-policy).

- [`FormalChemGen`](https://github.com/FormalChem/FormalChemGen): companion repository under the FormalChem organization (Apache-2.0, v0.0 skeleton) for downstream mechanism enumeration, mutation and numerical simulation consuming `ChemPaperLib`.
- [`FormalControl`](https://github.com/FormalControl/FormalControl): control-theory sister repository with core library `ControlPaperLib` (Apache-2.0, aligned to Lean `v4.36.0` and the same CI and audit conventions).
- [`FormalControlGen`](https://github.com/FormalControl/FormalControlGen): second control-theory sister repository (Apache-2.0, aligned to Lean `v4.36.0` and the same CI and audit conventions).
