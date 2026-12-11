<div align="center">

# FormalChem

**The mathematical foundations of chemistry, machine-checked in Lean 4.**

<p>
  <a href="https://github.com/FormalChem/FormalChem/actions/workflows/ci.yml"><img alt="Lean CI" src="https://github.com/FormalChem/FormalChem/actions/workflows/ci.yml/badge.svg"></a>
  <img alt="Lean 4.36.0" src="https://img.shields.io/badge/Lean-4.36.0-2f4f4f?style=flat-square">
  <img alt="Mathlib v4.36.0" src="https://img.shields.io/badge/Mathlib-v4.36.0-1f6feb?style=flat-square">
  <img alt="Kernel-verified theorems" src="https://img.shields.io/badge/kernel--verified%20theorems-1%2C460-success?style=flat-square">
  <img alt="Proved entries" src="https://img.shields.io/badge/proved%20entries-87-informational?style=flat-square">
  <img alt="License" src="https://img.shields.io/badge/license-Apache--2.0-blue?style=flat-square">
  <img alt="PRs welcome" src="https://img.shields.io/badge/PRs-welcome-brightgreen?style=flat-square">
</p>

[Overview](#overview) &nbsp;·&nbsp; [At a glance](#at-a-glance) &nbsp;·&nbsp; [Design](#design-principles) &nbsp;·&nbsp; [Coverage](#coverage) &nbsp;·&nbsp; [Quick start](#quick-start) &nbsp;·&nbsp; [Contributing](#two-ways-to-take-part) &nbsp;·&nbsp; [Documentation](#documentation)

<sub>中文版：[`README.zh-CN.md`](README.zh-CN.md) · the English pages are canonical, and both front pages are maintained in the same commit.</sub>

</div>

---

## Overview

Chemistry carries a deep informal mathematical tradition—thermodynamic identities, reaction-network theory, microkinetic models, spectral selection rules—yet almost none of it is machine-checked. **FormalChem** provides a shared, reusable Lean 4 base so chemical results can be stated precisely, proved once, and reused across subfields instead of being re-derived in isolation.

Its scope is the full breadth of the chemical sciences: physical, organic, inorganic, analytical, polymer, nuclear, computational, environmental and engineering chemistry. What is actually verified is **narrower than that scope, and is stated exactly**—never more.

The reusable core library is **`ChemPaperLib`**.

## At a glance

- **1,460 kernel-verified theorems**—distinct declarations, every one in the `standard_only` axiom profile (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`.
- **87 proved entries**, across all **19 scientific domains**, the `Composition` interface domain and the `Meta` infrastructure namespace.
- **8 statement-audited entries** (18 audited declarations, all hash-locked): eight unproved general targets and ten witnesses and sanity lemmas.
- **95 registry entries** in [`formalization.yaml`](formalization.yaml); `Megatheorems` holds no registered axiom.
- **428 foundation module targets** with **1,284 key theorem statements**.
- **Lean 4.36.0 / Mathlib `v4.36.0`**, pinned by [`lean-toolchain`](lean-toolchain).

Every number here is read from [`formalization.yaml`](formalization.yaml). The two theorem-level indices, [`STATEMENTS.md`](STATEMENTS.md) and [`PROOFS.md`](PROOFS.md), are checked against it by [`scripts/check_repo.py`](scripts/check_repo.py) on ID, domain, path, status, axiom profile and the declared theorem set. The coverage table and domain catalogue are maintained by hand and reviewed.

## Design principles

- **Full coverage, one taxonomy.** Nineteen scientific domains aligned with IUPAC divisions and ACS technical disciplines, plus the `Composition` interface domain and the `Megatheorems` and `Meta` infrastructure namespaces—22 domains registered in [`formalization.yaml`](formalization.yaml) and mirrored in [`ChemPaperLib/Meta/Status.lean`](ChemPaperLib/Meta/Status.lean). Domain, entry kind, status and axiom profile are *typed Lean enums*, not free-text labels.
- **Hypotheses are explicit.** Empirical content—ideal-solution behaviour, quasi-steady state, mean-field lateral interactions, Born–Oppenheimer separation, constant relative volatility—enters as data: a typed structure such as `ModelAssumptions` passed as a hypothesis, or a parameter record whose fields carry the regime restrictions. Module docstrings and `## ModelAssumptions` sections restate them in words, and the domain catalogue collects them per domain.
- **Axioms are controlled.** The only permitted axioms are the three Lean/Mathlib foundations. Any additional axiom must be registered, justified and tracked in [`ChemPaperLib/Megatheorems/`](ChemPaperLib/Megatheorems/README.md); CI rejects listed global automation attributes on axioms it identifies in files under `ChemPaperLib/Megatheorems/`.
- **Statements are separable from proofs.** Paper suites and comparator challenges ([`ComparatorChallenges/`](ComparatorChallenges/README.md)) keep dedicated statement files apart from the proof engineering, so an external reviewer can read exactly what is claimed and re-prove it; a challenge file may also carry a proved witness alongside its general target. The conjecture track ([`Conjectures/`](Conjectures/README.md)) holds statements and formalizations, including suites that state and prove their results in the same module.

## Coverage

The 22 registered namespaces are organised into four layers; the taxonomy itself is unchanged. `Dynamics` sits with the systems foundation because what it provides—forward-trajectory vocabulary, invariance and Lyapunov tools—is reused across domains rather than belonging to one.

| Domain | Layer | Entries | Proved theorems | Audited statements |
|---|:---:|---:|---:|---:|
| `Foundations` | 1 | 5 | 64 | 0 |
| `Dynamics` | 1 | 2 | 17 | 0 |
| `Composition` | 1 | 1 | 15 | 0 |
| `Meta` | 1 | 1 | 2 | 0 |
| `Megatheorems` | 1 | 0 | 0 | 0 |
| `Structure` | 2 | 5 | 102 | 2 |
| `Thermodynamics` | 2 | 9 | 96 | 2 |
| `Kinetics` | 2 | 11 | 87 | 2 |
| `SpectroscopyAndPhotochemistry` | 2 | 3 | 66 | 0 |
| `StatisticalMechanics` | 2 | 5 | 58 | 2 |
| `QuantumChemistry` | 2 | 5 | 54 | 2 |
| `AnalyticalChemistry` | 3 | 5 | 78 | 0 |
| `Biochemistry` | 3 | 5 | 74 | 0 |
| `NuclearAndRadiochemistry` | 3 | 3 | 56 | 0 |
| `OrganicAndInorganic` | 3 | 3 | 39 | 0 |
| `ComputationalChemistry` | 3 | 3 | 35 | 0 |
| `Electrochemistry` | 4 | 8 | 327 | 2 |
| `ChemicalEngineering` | 4 | 5 | 77 | 0 |
| `PolymerAndSoftMatter` | 4 | 6 | 68 | 6 |
| `EnvironmentalAndGeochemistry` | 4 | 3 | 59 | 0 |
| `SurfaceAndCatalysis` | 4 | 4 | 46 | 0 |
| `MaterialsAndSolidState` | 4 | 3 | 40 | 0 |
**By layer:** 1 — 9 entries / 98 theorems; 2 — 38 entries / 463 theorems / 10 audited; 3 — 19 entries / 282 theorems; 4 — 29 entries / 617 theorems / 8 audited.

**By entry kind:** 78 core `ChemPaperLib` modules (1,318 theorems), 6 paper suites (76), 3 conjectures (65 theorems across two proved entries and one statement-audited), 8 comparator challenges (1 proved + 7 statement-audited). Per-module scope, assumptions and remaining gaps are in [`docs/domains.md`](docs/domains.md); the authoritative theorem-level list is [`PROOFS.md`](PROOFS.md).

## Quick start

```bash
# 1. Install elan (selects the pinned toolchain from lean-toolchain)
#    https://github.com/leanprover/elan

# 2. Fetch precompiled Mathlib v4.36.0 oleans
lake exe cache get

# 3. Build every library target
bash scripts/build_all.sh

# 4. Verify catalog sync, public hygiene, source policy and kernel axioms
python3 -B scripts/check_repo.py
```

`check_repo.py` requires Python 3 with `PyYAML` and takes several minutes, because it re-checks every declared theorem in the Lean kernel. Use `--skip-axioms` for a fast static-only pass while iterating. The full walkthrough, including what each guard rejects and how to diagnose failures, is in [`docs/verification.md`](docs/verification.md).

## Two ways to take part

The work splits into **foundation** and **problem**, and the distinction is kept explicit in the catalog:

- **Foundation** — a theorem already known but not yet formalized here. This covers core modules still to be built (`kind: core_library`, typically `planned`) and classical theorems stated in minimal form for independent re-proof (`ComparatorChallenges/`, `kind: comparator`, `statement_audited`).
- **Problem** — a question genuinely open in the literature, verified against primary sources before entry (`Conjectures/`, `kind: conjecture`, `statement_audited`).

A known theorem is never filed as a conjecture, and an open problem is never described as awaiting formalization or axiomatized to make a build pass. Details and the contribution workflow are in [`CONTRIBUTING.md`](CONTRIBUTING.md#two-participation-paths-foundation-and-problem).

## Roadmap and ecosystem

Domain coverage is complete at the level of taxonomy, so the next work is depth rather than breadth. The [foundation catalog](catalog/README.md) enumerates that depth: **428 module targets** with **1,284 key theorem statements** across 20 domains, each graded `Starter`, `Intermediate` or `Hard`, and none claimed to be proved. The tiers below are the long-term target, not a description of current content:

| Tier | Modules | Key theorem targets | Projected kernel-verified declarations |
|---|---:|---:|---:|
| **1 — classical textbook core** | 600–800 | 1,800–2,400 | 8,000–12,000 |
| **2 — research-grade formalizable chemistry** | 1,500–2,500 | 4,500–7,500 | 20,000–40,000 |
| **3 — genuinely open problems** | 50–150 audited conjectures | one statement per entry | tracked in `Conjectures/` |

The two theorem counts measure different things: `key_theorems` is what the catalog itself enumerates—exactly three target statements per module—while the projected figure estimates what a finished library registers as `verified_declarations`, since each module also carries supporting lemmas and helper constructions. The catalog sits below the Tier 1 band today: 428 modules against a 600-module floor.

The catalog and the registry are stored apart on purpose. [`formalization.yaml`](formalization.yaml) is the registry—87 of its 95 current entries are `proved` and 8 are `statement_audited`—and stays small and machine-checked; policy keeps bulk foundation roadmaps in `catalog/` instead. [`catalog/domains/<Domain>.yaml`](catalog/domains/) holds the module targets, one file per domain, and records intent rather than evidence. No module may appear in both. Both stay distinct from [`ComparatorChallenges/`](ComparatorChallenges/README.md) and [`Conjectures/`](Conjectures/README.md).

Interoperability with sibling Lean 4 projects is welcome but never assumed: see the [upstream evaluation and independent reproduction policy](ROADMAP.md#upstream-evaluation-and-independent-reproduction-policy). The only dependencies are pinned Mathlib and the vendored persistence modules compiled as `GACPersistence` ([`vendor/openai-math-persistence/`](vendor/openai-math-persistence/ATTRIBUTION.md)). Every other project named in the roadmap is tracked for evaluation and is **not** endorsed as verified by FormalChem.

## Documentation

| Document | Contents |
|---|---|
| [`docs/README.md`](docs/README.md) | Documentation index and reading paths by role |
| [`docs/architecture.md`](docs/architecture.md) | Layer boundaries, catalog schema, status vocabulary, CI checks |
| [`docs/verification.md`](docs/verification.md) | Reproducing the build and every kernel check locally |
| [`docs/domains.md`](docs/domains.md) | The 21-domain matrix: verified modules, assumptions, open gaps |
| [`catalog/README.md`](catalog/README.md) | Foundation catalog: 428 module targets with statements, prerequisites and difficulty |
| [`docs/glossary.md`](docs/glossary.md) | Chemistry and Lean terminology used across the repository |
| [`docs/faq.md`](docs/faq.md) | Common questions about scope, rigour and contribution |
| [`ROADMAP.md`](ROADMAP.md) | Phased plan, upstream policy, ecosystem and future directions |
| [`STATEMENTS.md`](STATEMENTS.md) | Indexed statement targets for papers, conjectures and comparators |
| [`PROOFS.md`](PROOFS.md) | Indexed kernel-verified theorems |
| [`CONTRIBUTING.md`](CONTRIBUTING.md) | Contribution workflow and PR checklist |
| [`AI-POLICY.md`](AI-POLICY.md) | Requirements for AI-assisted formalization |

Chinese readers can start from [`README.zh-CN.md`](README.zh-CN.md); the English documents are canonical.

## Repository layout

```text
FormalChem/
├── README.md                  # This file
├── README.zh-CN.md            # Chinese front door
├── ROADMAP.md                 # Phases, upstream policy, ecosystem
├── CONTRIBUTING.md            # How to contribute
├── AI-POLICY.md               # AI-assisted formalization policy
├── STATEMENTS.md              # Statement index (checked against the registry)
├── PROOFS.md                  # Proof index (checked against the registry)
├── formalization.yaml         # Authoritative catalog of entries and declarations
├── lean-toolchain             # Pinned Lean 4 toolchain
├── lakefile.toml              # Lake build configuration
├── catalog/                   # Foundation catalog: module targets, one file per domain
├── docs/                      # Architecture, verification, domains, glossary, FAQ
├── ChemPaperLib/              # Core reusable library, one directory per domain
│   ├── Meta/                  # Typed domain, kind, status and axiom-profile enums
│   ├── Megatheorems/          # Registered upstream axioms and their audit registry
│   └── <Domain>/              # Verified modules, grouped by scientific domain
├── Papers/                    # Per-paper zero-sorry formalizations with alignment notes
├── Conjectures/               # Conjecture-track statements and formalizations
├── ComparatorChallenges/      # Minimal-import self-contained verification targets
├── vendor/                    # Vendored, independently compiled Apache-2.0 modules
└── scripts/                   # Build, catalog audit and kernel verification
```

## Contributing

Contributions are welcome along the two paths above. Read [`CONTRIBUTING.md`](CONTRIBUTING.md) for the workflow and PR checklist, and [`AI-POLICY.md`](AI-POLICY.md) if formalization is AI-assisted. Two rules hold everywhere: every proved entry must compile with zero `sorry` under the `standard_only` axiom profile, and no result is described as verified until `scripts/check_repo.py` passes.

## License

Released under the **Apache License 2.0** (see [LICENSE](LICENSE)), compatible with Mathlib and the wider Lean 4 scientific ecosystem.

## Citation

If you build on FormalChem, cite it using [`CITATION.cff`](CITATION.cff).
