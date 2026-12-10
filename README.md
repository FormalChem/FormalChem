# FormalChem & ChemPaperLib

> 中文版： [`README.zh-CN.md`](README.zh-CN.md)。英文页为准；两页在同一次提交内维护。

**FormalChem** formalizes the mathematical foundations of chemistry in **Lean 4** on top of Mathlib. Its scope is the full breadth of the chemical sciences—physical, organic, inorganic, analytical, polymer, nuclear, computational, environmental and engineering chemistry. What is verified so far is narrower, and is stated exactly below.

The reusable core library is **`ChemPaperLib`**.

> **Status:** **662 kernel-verified theorems** across **53 catalogued entries**, on **Lean 4.36.0 / Mathlib `v4.36.0`**. Every entry is `proved` under the `standard_only` axiom profile (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`. Coverage spans **all 19 scientific domains** plus the `Meta` infrastructure namespace; `Megatheorems` holds no registered axiom. The figures are taken from [`formalization.yaml`](formalization.yaml). `scripts/check_repo.py` checks [`STATEMENTS.md`](STATEMENTS.md) and [`PROOFS.md`](PROOFS.md) against it on ID, domain, path, status, axiom profile and the declared theorem set; this table and the domain catalogue are maintained by hand and reviewed.

---

## What this repository is for

Chemistry has an active informal mathematical tradition—thermodynamic identities, reaction-network theory, microkinetic models, spectral selection rules—but almost none of it is machine-checked. FormalChem provides a shared, reusable Lean 4 base so that chemical results can be stated precisely, proved once, and reused across subfields instead of being re-derived in isolation.

The library is built on four commitments:

- **Full coverage, one taxonomy.** 19 scientific domains aligned with IUPAC divisions and ACS technical disciplines, plus `Megatheorems` and `Meta` infrastructure namespaces—21 domains registered in [`formalization.yaml`](formalization.yaml) and mirrored in [`ChemPaperLib/Meta/Status.lean`](ChemPaperLib/Meta/Status.lean). Domain, entry kind, status and axiom profile are typed Lean enums, not free-text labels.
- **Hypotheses are explicit.** Empirical content—ideal-solution behaviour, quasi-steady state, mean-field lateral interactions, Born–Oppenheimer separation, constant relative volatility—enters as data: either a typed structure such as `ModelAssumptions` passed as a hypothesis, or a parameter record whose fields carry the regime restrictions. Where a module carries a module docstring or a `## ModelAssumptions` section, it restates them in words; the domain catalogue collects them per domain.
- **Axioms are controlled.** The only permitted axioms are the three Lean/Mathlib foundations. Any additional axiom must be registered, justified and tracked in [`ChemPaperLib/Megatheorems/`](ChemPaperLib/Megatheorems/README.md); a CI firewall blocks global automation attributes on registered axioms so they cannot leak silently into unrelated proofs.
- **Statements are separable from proofs.** Paper suites, open conjectures ([`Conjectures/`](Conjectures/README.md)) and self-contained verification targets ([`ComparatorChallenges/`](ComparatorChallenges/README.md)) keep a compact statement file apart from the proof engineering, so an external reviewer can read exactly what is claimed and re-prove it.

Interoperability with sibling Lean 4 projects is welcome but never assumed: see the [upstream evaluation and independent reproduction policy](ROADMAP.md#upstream-evaluation-and-independent-reproduction-policy). Only Mathlib and the vendored, independently compiled persistence modules in [`vendor/openai-math-persistence/`](vendor/openai-math-persistence/ATTRIBUTION.md) currently count as verified dependencies. Every other project named in the roadmap is tracked for evaluation and is **not** endorsed as verified by FormalChem.

## Two ways to take part

The work splits into **foundation** and **problem**, and the distinction is kept explicit in the catalog:

- **Foundation** — a theorem that is already known but not yet formalized here. This covers core modules still to be built (`kind: core_library`, typically `planned`) and classical theorems stated in minimal form for independent re-proof (`ComparatorChallenges/`, `kind: comparator`, `statement_audited`).
- **Problem** — a question that is genuinely open in the literature, verified against primary sources before entry (`Conjectures/`, `kind: conjecture`, `statement_audited`).

A known theorem is never filed as a conjecture, and an open problem is never described as awaiting formalization or axiomatized to make a build pass. Details and the contribution workflow are in [`CONTRIBUTING.md`](CONTRIBUTING.md#two-participation-paths-foundation-and-problem).

## Where the project is going

Domain coverage is complete at the level of taxonomy, so the next work is depth rather than breadth. Three tiers are the long-term target; none of them is a claim about current content, and the catalog remains the only source of what exists:

| Tier | Target |
|---|---|
| **1 — classical textbook core** | 600–800 modules, 8,000–12,000 kernel-verified public theorems |
| **2 — research-grade formalizable chemistry** | 1,500–2,500 modules, 20,000–40,000 kernel-verified public theorems |
| **3 — genuinely open problems** | 50–150 audited open conjectures in `Conjectures/` |

To keep the catalog usable at that scale, `formalization.yaml` holds only Lean entries that are `proved` or `statement_audited`. Unclaimed foundation targets will be catalogued per domain under `catalog/domains/<Domain>.yaml`—that directory is planned, not created yet—and stay distinct from `ComparatorChallenges/` (classical hard theorems stated for independent re-proof) and `Conjectures/` (genuinely open problems). See the two participation paths in [`CONTRIBUTING.md`](CONTRIBUTING.md#two-participation-paths-foundation-and-problem).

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

## Coverage at a glance

The 21 registered namespaces are presented in four layers; the taxonomy itself is unchanged. `Dynamics` sits with the systems foundation because what it provides—forward-trajectory vocabulary, invariance and Lyapunov tools—is reused across domains rather than belonging to one.

**Layer 1 — Mathematical & Systems Foundations** (6 entries, 53 theorems)

| Domain | Entries | Theorems |
|---|---|---|
| `Foundations` | 4 | 49 |
| `Dynamics` | 1 | 2 |
| `Meta` | 1 | 2 |
| `Megatheorems` | 0 | 0 |

**Layer 2 — Core Physical & Theoretical Chemistry** (21 entries, 225 theorems)

| Domain | Entries | Theorems |
|---|---|---|
| `Thermodynamics` | 6 | 66 |
| `SpectroscopyAndPhotochemistry` | 2 | 51 |
| `Kinetics` | 7 | 33 |
| `StatisticalMechanics` | 2 | 28 |
| `QuantumChemistry` | 2 | 24 |
| `Structure` | 2 | 23 |

**Layer 3 — Chemical Subdisciplines & Computation** (12 entries, 177 theorems)

| Domain | Entries | Theorems |
|---|---|---|
| `AnalyticalChemistry` | 3 | 48 |
| `Biochemistry` | 3 | 44 |
| `NuclearAndRadiochemistry` | 2 | 41 |
| `OrganicAndInorganic` | 2 | 24 |
| `ComputationalChemistry` | 2 | 20 |

**Layer 4 — Materials, Interfaces & Applied Chemistry** (14 entries, 207 theorems)

| Domain | Entries | Theorems |
|---|---|---|
| `ChemicalEngineering` | 3 | 47 |
| `EnvironmentalAndGeochemistry` | 2 | 44 |
| `PolymerAndSoftMatter` | 2 | 38 |
| `Electrochemistry` | 3 | 37 |
| `MaterialsAndSolidState` | 2 | 25 |
| `SurfaceAndCatalysis` | 2 | 16 |

By entry kind: 47 core `ChemPaperLib` modules (629 theorems), 4 paper suites (31), 1 conjecture adapter (1), 1 comparator challenge (1). Per-module scope, assumptions and remaining gaps are in [`docs/domains.md`](docs/domains.md); the authoritative theorem-level list is [`PROOFS.md`](PROOFS.md).

## Documentation

| Document | Contents |
|---|---|
| [`docs/README.md`](docs/README.md) | Documentation index and reading paths by role |
| [`docs/architecture.md`](docs/architecture.md) | Layer boundaries, catalog schema, status vocabulary, CI checks |
| [`docs/verification.md`](docs/verification.md) | Reproducing the build and every kernel check locally |
| [`docs/domains.md`](docs/domains.md) | The 21-domain matrix: verified modules, assumptions, open gaps |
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
├── STATEMENTS.md              # Statement index (machine-synchronized)
├── PROOFS.md                  # Proof index (machine-synchronized)
├── formalization.yaml         # Authoritative catalog of entries and declarations
├── lean-toolchain             # Pinned Lean 4 toolchain
├── lakefile.toml              # Lake build configuration
├── docs/                      # Architecture, verification, domains, glossary, FAQ
├── ChemPaperLib/              # Core reusable library, one directory per domain
│   ├── Meta/                  # Typed domain, kind, status and axiom-profile enums
│   ├── Megatheorems/          # Registered upstream axioms and their audit registry
│   └── <Domain>/              # Verified modules, grouped by scientific domain
├── Papers/                    # Per-paper zero-sorry formalizations with alignment notes
├── Conjectures/               # Audited open-problem statements
├── ComparatorChallenges/      # Minimal-import self-contained verification targets
├── vendor/                    # Vendored, independently compiled Apache-2.0 modules
└── scripts/                   # Build, catalog audit and kernel verification
```

## License

Released under the **Apache License 2.0** (see [LICENSE](LICENSE)), compatible with Mathlib and the wider Lean 4 scientific ecosystem.
