# FormalChem Research Roadmap

This directory houses FormalChem's maintainer-curated research specifications (`roadmap/<Domain>/<Topic>/`). Every document here defines a concrete mathematical and chemical formalization target—its scientific formulation, explicit domain-semantic premise structures (`## Physical Scope`), existing library prerequisites, and acceptance criteria—**before** proof engineering begins.

`roadmap/` is governed as part of Zone 1 in [`GOVERNANCE.md`](../GOVERNANCE.md) and [`formalchem.toml`](../formalchem.toml). Nothing under `roadmap/` is compiled by `lake build`, and nothing here claims to be proved.

---

## 1. Four-Layer Chemistry Formalization Roadmap

FormalChem organizes its forward research agenda into four progressive layers, spanning foundational laws to open scientific conjectures:

| Layer | Focus | Representative Targets |
|---|---|---|
| **Layer 1 — Foundations & Core Laws** | Mathematical infrastructure, dimensional analysis, stoichiometry, statistical mechanics, thermodynamic laws, and dynamical systems | Microscopic-to-macroscopic derivations (Onsager–Casimir reciprocity, fluctuation–dissipation, Bogoliubov variational bounds), pure-math Mathlib upstreaming |
| **Layer 2 — Multi-Scale Physical & Chemical Models** | Electronic structure, non-ideal mixtures, interfacial adsorption, electrochemistry, transport, and coupled phase equilibria | Finite-basis Kohn–Sham density functional theory, non-ideal activity-coefficient stability, correlated surface adsorption beyond mean-field $\theta^2$, PDE-level chromatographic dispersion |
| **Layer 3 — Computational & Catalytic Mechanisms** | Self-consistent field convergence, microkinetic reaction networks, catalytic scaling limits, reactor balances, and falsification envelopes | SCF fixed-point and damped-iteration guarantees, multi-step electrocatalytic overpotential bounds, coupled reaction–diffusion steady states, experimental falsification modules |
| **Layer 4 — Open Conjectures & Frontier Theories** | Genuinely open mathematical chemistry conjectures, persistence and global convergence beyond ideal complex balance, and sharp representability limits | Weakly reversible / endotactic CRNT persistence and global convergence, non-ideal multistationarity thresholds, ensemble $N$- and $v$-representability boundaries, square-lattice self-avoiding walks |

These four research layers cut across the 20 scientific and interface namespaces organized in [`docs/architecture.md`](../docs/architecture.md) and [`docs/domains/README.md`](../docs/domains/README.md).

---

## 2. How `roadmap/` Relates to Other Repository Stores

FormalChem separates **verified facts**, **onboarding tasks**, and **unproved research specifications** so readers never confuse intentions with machine-checked theorems:

| Store | Role | Authoritative For |
|---|---|---|
| [`formalization.yaml`](../formalization.yaml) | Machine-checked registry verified by `scripts/check_repo.py` and the Lean kernel | All `proved` theorems and `statement_audited` targets (the sole source of verified counts) |
| [`docs/GETTING_STARTED_TASKS.md`](../docs/GETTING_STARTED_TASKS.md) | Six-track contributor onboarding guide | Immediate, self-contained starter and intermediate tasks (semantic audits, `## Physical Scope` docstrings, shared-premise migrations, Mathlib upstreaming, build profiling) |
| [`catalog/README.md`](../catalog/README.md) | Closed Version 1 textbook foundation catalog | Historical record of the Version 1 module graduation set (0 active targets remaining) |
| [`ROADMAP.md`](ROADMAP.md) | Repository-level overview and upstream evaluation policy | External library evaluation, licensing policy, and high-level ecosystem positioning |
| **`roadmap/`** (this directory) | Maintainer-curated deep research specifications | Open multi-step formalization topics, explicit assumption boundaries, and non-compiled specification sketches |

---

## 3. How to Claim and Execute a Roadmap Topic

1. **Pick a topic** from the active index below (or propose a new one via a GitHub issue following Tier 2 review in [`DECISION_MAKING.md`](../DECISION_MAKING.md)).
2. **Announce your claim** by opening or commenting on a GitHub issue referencing `roadmap/<Domain>/<Topic>/README.md` so contributors do not duplicate work.
3. **Agree on premise structures and `## Physical Scope` first.** Confirm the exact domain-semantic premise structure, physical applicability window, and target theorem statements before investing in long proofs (see [`CONTRIBUTING.md`](../CONTRIBUTING.md)).
4. **Implement in the appropriate library layer:**
   - Reusable foundational or model modules target `ChemlibAlpha/<Domain>/` (or `ChemPaperLib/<Domain>/` during the `v0.4` transition) and become eligible for Tier 2 promotion into `Chemlib/` once all seven criteria in [`GOVERNANCE.md`](../GOVERNANCE.md) are met.
   - Single-paper suites and genuinely open problems target the companion repository `FormalChem/FormalChem-Research` (paper suites with a hash-locked `Statement.lean` and alignment README; open problems at `status: statement_audited` until proved or disproved).
5. **Pass CI and adversarial review:** Run `bash scripts/build_all.sh` and `python3 -B scripts/check_repo.py` (with axioms enabled), and satisfy the Stage 1 blocking rubrics in [`review/README.md`](../review/README.md).

---

## 4. Specification Directory Layout and `Suggested.lean` Convention

Each topic lives in its own directory `roadmap/<Domain>/<Topic>/`:

```text
roadmap/
├── README.md
└── <Domain>/
    └── <Topic>/
        ├── README.md        # Required: scientific scope, assumptions, dependencies, acceptance criteria
        └── Suggested.lean   # Optional: non-compiled type-signature sketch (excluded from lakefile.toml)
```

### `Suggested.lean` Rules

- **Strictly non-compiled specification sketch:** A `Suggested.lean` file is never included in any `[[lean_lib]]` target in `lakefile.toml` and never registered in `formalization.yaml`.
- **Mandatory header comment:** Any standalone `Suggested.lean` must begin with:
  ```lean
  -- ROADMAP SPECIFICATION ONLY (not compiled by default lake build)
  ```
- **Current demonstration practice:** To avoid false positives in repository-wide source scans during the `v0.4` transition, the initial demonstration topics below embed their Lean 4 type-signature sketches inside fenced `lean` blocks within `README.md`. Standalone `Suggested.lean` files are attached only when explicitly excluded from `lakefile.toml` build targets and repository source scanners.

---

## 5. Active Demonstration Topics

| Layer | Domain | Topic | Status | Target Track |
|---|---|---|---|---|
| Layer 1–2 | `Thermodynamics` | [Onsager–Casimir Microscopic Derivation](Thermodynamics/OnsagerMicroscopicDerivation/README.md) | Open | Core library (`Thermodynamics`) / Comparator bridge |
| Layer 2–3 | `QuantumChemistry` | [Finite-Basis Kohn–Sham Self-Consistency](QuantumChemistry/KohnShamSelfConsistency/README.md) | Open | Core library (`QuantumChemistry`) |
| Layer 4 | `ChemicalReactionNetworks` | [CRNT Persistence and Global Attractor Extensions](ChemicalReactionNetworks/PersistenceAndGlobalAttractor/README.md) | Open | `Conjectures/` & Core library (`Kinetics` / `Dynamics`) |
