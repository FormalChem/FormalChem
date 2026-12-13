<div align="center">

# FormalChem

**The mathematical foundations of chemistry, machine-checked in Lean 4.**

<!-- generated:badges:begin -->
<p>
  <a href="https://github.com/FormalChem/FormalChem/actions/workflows/ci.yml"><img alt="Lean CI" src="https://github.com/FormalChem/FormalChem/actions/workflows/ci.yml/badge.svg"></a>
  <img alt="Lean 4.36.0" src="https://img.shields.io/badge/Lean-4.36.0-2f4f4f?style=flat-square">
  <img alt="Mathlib v4.36.0" src="https://img.shields.io/badge/Mathlib-v4.36.0-1f6feb?style=flat-square">
  <img alt="Kernel-verified theorems" src="https://img.shields.io/badge/kernel--verified%20theorems-11%2C062-success?style=flat-square">
  <img alt="Proved entries" src="https://img.shields.io/badge/proved%20entries-526-informational?style=flat-square">
  <img alt="License" src="https://img.shields.io/badge/license-Apache--2.0-blue?style=flat-square">
  <img alt="PRs welcome" src="https://img.shields.io/badge/PRs-welcome-brightgreen?style=flat-square">
</p>
<!-- generated:badges:end -->

**[Portal](https://formalchem.github.io/website/)** &nbsp;·&nbsp; **[Companion papers and DOIs (`PAPERS.md`)](PAPERS.md)** &nbsp;·&nbsp; **[`papers-v0.3` release PDFs](https://github.com/FormalChem/FormalChem/releases/tag/papers-v0.3)** &nbsp;·&nbsp; **[Proof index (`PROOFS.md`)](PROOFS.md)** &nbsp;·&nbsp; **[Documentation (`docs/README.md`)](docs/README.md)**

[Overview](#overview) &nbsp;·&nbsp; [At a glance](#at-a-glance) &nbsp;·&nbsp; [Coverage](#coverage) &nbsp;·&nbsp; [Papers](#papers-and-derivations) &nbsp;·&nbsp; [Quick start](#quick-start) &nbsp;·&nbsp; [Documentation](#documentation) &nbsp;·&nbsp; [Contributing](#contributing) &nbsp;·&nbsp; [Related projects](#related-projects) &nbsp;·&nbsp; [License](#license) &nbsp;·&nbsp; [Citation](#citation)

<sub>中文版：[`README.zh-CN.md`](README.zh-CN.md) · the English pages are canonical, and both front pages are maintained in the same commit.</sub>

</div>

---

## Overview

Chemistry carries a deep informal mathematical tradition—thermodynamic identities, reaction-network theory, microkinetic models, spectral selection rules—yet almost none of it is machine-checked. **FormalChem** provides a shared, reusable Lean 4 base so that chemical results can be stated precisely, proved once, and reused across subfields instead of being re-derived in isolation.

Its scope is the full breadth of the chemical sciences: physical, organic, inorganic, analytical, polymer, nuclear, computational, environmental and engineering chemistry. What is actually verified is **narrower than that scope, and is stated exactly**—never more.

The reusable core library is **`ChemPaperLib`**. Browse the chemistry-first documentation portal at **[formalchem.github.io/website](https://formalchem.github.io/website/)**, or read the catalog of companion papers and Zenodo DOIs in **[`PAPERS.md`](PAPERS.md)**.

## At a glance

<!-- generated:stats:begin -->
- **11,062** kernel-verified theorems
- **526** proved entries of **534** registry entries
- **8** statement-audited entries (**18** hash-locked audited declarations)
- **22** registered namespaces (20 not counting the two infrastructure ones)
<!-- generated:stats:end -->

Every figure on this page is generated. The block bodies are computed from [`formalization.yaml`](formalization.yaml) and the per-domain catalog files by the documentation build, and are never edited by hand, so a count cannot drift from the registry it describes; the prose states no figure of its own.

Every proved entry compiles with zero `sorry` under the `standard_only` axiom profile—`propext`, `Classical.choice`, `Quot.sound`—and no other axiom is admitted unless it is registered in the megatheorem registry with a reference, a justification, a discharge status and a review record. An entry that is `statement_audited` instead carries a compiled Lean statement with a semantic audit record and hash-locked declarations, and no proof claim.

The two theorem-level indices, [`STATEMENTS.md`](STATEMENTS.md) and [`PROOFS.md`](PROOFS.md), are views of the registry rather than sources. [`scripts/check_repo.py`](scripts/check_repo.py) compares each of them with [`formalization.yaml`](formalization.yaml) on ID, domain, path, status, axiom profile and declared theorem set, so neither index can drift silently.

## Coverage

The registered namespaces are organised into four layers: mathematical and systems foundations; core physical and theoretical chemistry; chemical subdisciplines and computation; and materials, interfaces and applied chemistry. The taxonomy follows IUPAC divisions and ACS technical disciplines, with `Composition` as an interface domain and `Megatheorems` and `Meta` as infrastructure namespaces. `Dynamics` sits with the systems foundation because what it provides—forward-trajectory vocabulary, invariance and Lyapunov tools—is reused across domains rather than belonging to one of them.

<!-- generated:matrix:begin -->
| Domain | Layer | Proved entries | Audited entries | Verified theorems | Audited declarations |
|---|:---:|---:|---:|---:|---:|
| `Foundations` | 1 | 25 | 0 | 376 | 0 |
| `Dynamics` | 1 | 22 | 0 | 440 | 0 |
| `Composition` | 1 | 18 | 0 | 445 | 0 |
| `Megatheorems` | 1 | 0 | 0 | 0 | 0 |
| `Meta` | 1 | 1 | 0 | 2 | 0 |
| `Structure` | 2 | 30 | 1 | 798 | 2 |
| `QuantumChemistry` | 2 | 33 | 1 | 981 | 2 |
| `Thermodynamics` | 2 | 34 | 1 | 720 | 2 |
| `StatisticalMechanics` | 2 | 30 | 1 | 746 | 2 |
| `Kinetics` | 2 | 36 | 1 | 748 | 2 |
| `SpectroscopyAndPhotochemistry` | 2 | 26 | 0 | 625 | 0 |
| `OrganicAndInorganic` | 3 | 27 | 0 | 482 | 0 |
| `Biochemistry` | 3 | 26 | 0 | 417 | 0 |
| `AnalyticalChemistry` | 3 | 25 | 0 | 422 | 0 |
| `NuclearAndRadiochemistry` | 3 | 21 | 0 | 340 | 0 |
| `ComputationalChemistry` | 3 | 27 | 0 | 406 | 0 |
| `SurfaceAndCatalysis` | 4 | 25 | 0 | 464 | 0 |
| `Electrochemistry` | 4 | 27 | 1 | 772 | 2 |
| `MaterialsAndSolidState` | 4 | 23 | 0 | 423 | 0 |
| `PolymerAndSoftMatter` | 4 | 23 | 2 | 530 | 6 |
| `ChemicalEngineering` | 4 | 24 | 0 | 471 | 0 |
| `EnvironmentalAndGeochemistry` | 4 | 23 | 0 | 454 | 0 |
| **Total** | | **526** | **8** | **11,062** | **18** |
<!-- generated:matrix:end -->

<!-- generated:bykind:begin -->
By entry kind (verified theorems): `core_library` **9,944** (503 proved); `paper` **151** (8 proved); `conjecture` **966** (14 proved + 1 statement-audited); `comparator` **1** (1 proved + 7 statement-audited).
<!-- generated:bykind:end -->

<!-- generated:bylayer:begin -->
By layer: Layer 1 — 66 proved entries / 1,263 theorems; Layer 2 — 189 proved + 5 audited entries / 4,618 theorems / 10 audited declarations; Layer 3 — 126 proved entries / 2,067 theorems; Layer 4 — 145 proved + 3 audited entries / 3,114 theorems / 8 audited declarations.
<!-- generated:bylayer:end -->

The per-domain pages in [`docs/domains/`](docs/domains/README.md) record, for each domain, which modules are verified, what the results are conditioned on, and what the assumption ledger says about their premises. The authoritative theorem-level list remains [`PROOFS.md`](PROOFS.md).

## Papers and derivations

A frontier conjecture suite is published as a companion paper: a self-contained narrative of the statement, the proof structure and the theorem map, released as a PDF with a permanent Zenodo DOI and kept with its LaTeX source in-tree. One suite, `ZZUnimodality`, has no companion paper and is documented by its repository README instead. Every suite also carries a `DERIVATION.md` guide that walks through the formal proof and maps each source claim to the declarations that establish it.

The `Papers/` directory holds formalizations of individual published papers and standard models; each carries a statement file and alignment notes that map the source theorems, or the model assumptions, to the Lean declarations.

### Formalized Paper Suites (`Papers/`, 8 suites · 151 theorems)

| ID | Suite | Domain | Thms | Guide |
|---|---|---|---:|---|
| `M1-B1` | [`Papers/DeficiencyTheory/`](Papers/DeficiencyTheory/) | `Kinetics` | 8 | [`README.md`](Papers/DeficiencyTheory/README.md) |
| `M1-B2` | [`Papers/ComplexBalancedGAC/`](Papers/ComplexBalancedGAC/) | `Kinetics` | 4 | [`README.md`](Papers/ComplexBalancedGAC/README.md) |
| `M1-A1` | [`Papers/ElectrocatalysisHER_OER/`](Papers/ElectrocatalysisHER_OER/) | `Electrochemistry` | 8 | [`README.md`](Papers/ElectrocatalysisHER_OER/README.md) |
| `M1-A2` | [`Papers/FrumkinMultistationarity/`](Papers/FrumkinMultistationarity/) | `SurfaceAndCatalysis` | 11 | [`README.md`](Papers/FrumkinMultistationarity/README.md) |
| `M4-A4` | [`Papers/ElectrocatalysisScalingWall/`](Papers/ElectrocatalysisScalingWall/) | `Electrochemistry` | 21 | [`README.md`](Papers/ElectrocatalysisScalingWall/README.md) |
| `M4-A5` | [`Papers/NonIdealCRNT/`](Papers/NonIdealCRNT/) | `Kinetics` | 24 | [`README.md`](Papers/NonIdealCRNT/README.md) |
| `M4-A6` | [`Papers/NH3SynthesisMechanisms/`](Papers/NH3SynthesisMechanisms/) | `SurfaceAndCatalysis` | 39 | [`README.md`](Papers/NH3SynthesisMechanisms/README.md) |
| `M4-A7` | [`Papers/NH3SynthesisDeepTheory/`](Papers/NH3SynthesisDeepTheory/) | `SurfaceAndCatalysis` | 36 | [`README.md`](Papers/NH3SynthesisDeepTheory/README.md) |

The complete index—papers, DOIs, page counts, per-suite theorem counts, derivation guides and the `Papers/` suites—is **[`PAPERS.md`](PAPERS.md)** (中文：[`PAPERS.zh-CN.md`](PAPERS.zh-CN.md)). The conjecture track additionally carries suite-level entries that have no paper of their own, [`Conjectures/ComplexBalancedGAC.lean`](Conjectures/ComplexBalancedGAC.lean) and [`Conjectures/SquareLatticeSAW.lean`](Conjectures/SquareLatticeSAW.lean); both are listed in the same index.

## Quick start

```bash
# 1. Install elan (selects the pinned toolchain from lean-toolchain)
#    https://github.com/leanprover/elan

# 2. Fetch the precompiled Mathlib oleans
lake exe cache get

# 3. Build every library target
bash scripts/build_all.sh

# 4. Verify catalog sync, public hygiene, source policy and kernel axioms
python3 -B scripts/check_repo.py
```

`check_repo.py` requires Python 3 with `PyYAML`. It re-checks every declared theorem in the Lean kernel, so it takes a while; use `--skip-axioms` for a static pass while iterating, and run the full check before proposing a change. The complete walkthrough—what each guard rejects and how to diagnose a failure—is in [`docs/verification.md`](docs/verification.md).

## Documentation

Documentation is organised in three layers.

- **Front door**—this page: what the project is, the generated figures, and how to start.
- **Task documents**—one page per class of question: [`docs/architecture.md`](docs/architecture.md) for the layers and their guarantees, [`docs/verification.md`](docs/verification.md) for reproduction and for what the checks do and do not establish, [`docs/faq.md`](docs/faq.md), [`docs/glossary.md`](docs/glossary.md), [`CONTRIBUTING.md`](CONTRIBUTING.md), [`AI-POLICY.md`](AI-POLICY.md), [`ROADMAP.md`](ROADMAP.md) and [`catalog/README.md`](catalog/README.md).
- **Reference layer**—enumerations of what exists: the per-domain pages under [`docs/domains/`](docs/domains/README.md), the premise ledger [`docs/ASSUMPTION_LEDGER.md`](docs/ASSUMPTION_LEDGER.md), the statement and proof indices [`STATEMENTS.md`](STATEMENTS.md) and [`PROOFS.md`](PROOFS.md), and the papers index [`PAPERS.md`](PAPERS.md).

**[`docs/README.md`](docs/README.md)** is the index of all three layers: reading paths by role, a page index that names the question each page answers, and a table that gives the authoritative source for each fact. Chinese readers can start from [`README.zh-CN.md`](README.zh-CN.md); the English pages are canonical.

## Repository layout

```text
FormalChem/
├── README.md                  # This file
├── README.zh-CN.md            # Chinese front door
├── PAPERS.md                  # Companion papers, Zenodo DOIs, derivation guides, Papers/ suites
├── ROADMAP.md                 # Phases, upstream policy, ecosystem
├── CONTRIBUTING.md            # How to contribute
├── AI-POLICY.md               # AI-assisted formalization policy
├── STATEMENTS.md              # Statement index (checked against the registry)
├── PROOFS.md                  # Proof index (checked against the registry)
├── formalization.yaml         # Authoritative catalog of entries and declarations
├── lean-toolchain             # Pinned Lean 4 toolchain
├── lakefile.toml              # Lake build configuration
├── catalog/                   # Foundation catalog, one file per domain
├── docs/
│   ├── README.md              # Documentation index: layers, reading paths, sources of truth
│   ├── architecture.md        # Task document: layers and guarantees
│   ├── verification.md        # Task document: build, audit, diagnosis
│   ├── faq.md                 # Task document: scope, rigour, licensing
│   ├── glossary.md            # Task document: terminology
│   ├── domains/               # Reference layer: one page per domain, plus its index
│   └── ASSUMPTION_LEDGER.md   # Reference layer: the premise ledger
├── ChemPaperLib/              # Core reusable library, one directory per domain
│   ├── Meta/                  # Typed domain, kind, status and axiom-profile enums
│   ├── Megatheorems/          # Registered upstream axioms and their audit registry
│   └── <Domain>/              # Verified modules, grouped by scientific domain
├── Papers/                    # Per-paper zero-sorry formalizations with alignment notes
├── Conjectures/               # Frontier conjecture suites, LaTeX companion papers & DERIVATION.md guides
├── ComparatorChallenges/      # Minimal-import self-contained verification targets
├── vendor/                    # Vendored, independently compiled Apache-2.0 modules
└── scripts/                   # Build, catalog audit and kernel verification
```

## Contributing

Work is split along two explicit paths. **Foundation** is a theorem that is already known but not yet formalized here: a core-library module, or a classical statement kept in minimal form in [`ComparatorChallenges/`](ComparatorChallenges/README.md) so that an external reader can re-prove it. **Problem** is a question genuinely open in the literature, verified against primary sources before it enters [`Conjectures/`](Conjectures/README.md). A known theorem is never filed as a conjecture, and an open problem is never described as awaiting formalization or axiomatized to make a build pass.

The Version 1 foundation catalog is closed: its remaining targets were either graduated into `ChemPaperLib/` or marked out of scope, so a contribution of that kind begins by recording a new catalog entry rather than by claiming an existing one. The workflow and the pull-request checklist are in [`CONTRIBUTING.md`](CONTRIBUTING.md); if the formalization is AI-assisted, [`AI-POLICY.md`](AI-POLICY.md) applies in addition. Two rules hold everywhere: every proved entry compiles with zero `sorry` under the `standard_only` axiom profile, and no result is described as verified until `scripts/check_repo.py` passes.

## Related projects

- [`FormalChemGen`](https://github.com/FormalChem/FormalChemGen): companion repository under the FormalChem organization (Apache-2.0, v0.0 skeleton) for downstream mechanism enumeration, mutation and numerical tooling consuming `ChemPaperLib`; FormalChem itself does not depend on it.
- [`FormalControl`](https://github.com/FormalControl/FormalControl) (core library `ControlPaperLib`) and [`FormalControlGen`](https://github.com/FormalControl/FormalControlGen): control-theory sister repositories under Apache-2.0, aligned to the same Lean toolchain and the same CI and audit conventions. They are related work that FormalChem does not verify or endorse.

## License

Released under the **Apache License 2.0** (see [LICENSE](LICENSE)), compatible with Mathlib and the wider Lean 4 scientific ecosystem.

## Citation

If you build on FormalChem, cite it using [`CITATION.cff`](CITATION.cff), or cite individual companion papers by the permanent Zenodo DOIs listed in [`PAPERS.md`](PAPERS.md).

Companion papers and derivation guides carry a dual-version attribution convention:

- **GitHub archive and repository record:** `Gemini, Claude, GPT, Keqin Hu`—crediting the AI-assisted formalization workflow alongside human orchestration and review.
- **Academic and scholarly responsibility:** `Keqin Hu` (Oasis Era, `hkq@lvzhou.tech`) assumes full academic responsibility for claims, curation and correspondence on Zenodo and in external scholarly submissions.
