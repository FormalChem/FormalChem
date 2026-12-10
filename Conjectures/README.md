# Formalized Open Conjectures in Chemistry

`Conjectures/` collects clean, semantically audited Lean 4 statements of open mathematical problems across all branches of chemistry—inspired by [google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures).

> **Current Status (`v0.2`, `Lean 4.36.0` / `Mathlib v4.36.0`):** **2 verified formalizations** —
> 1. [`Conjectures/ComplexBalancedGAC.lean`](ComplexBalancedGAC.lean) (`M1-GAC-Conjecture`, `Kinetics`, `proved` via [`Papers/ComplexBalancedGAC/ComparatorAdapter.lean`](../Papers/ComplexBalancedGAC/ComparatorAdapter.lean), `standard_only`, building on vendored Apache-2.0 persistence modules from [`openai/math`](https://github.com/openai/math) Family 149 / [`BitMiracle-AI/detailed-balance-gac`](https://github.com/BitMiracle-AI/detailed-balance-gac) compiled in FormalChem and respectfully acknowledging independent prior-art work reported in [`marpaia/crnt-lean`](https://github.com/marpaia/crnt-lean) [MIT]); and
> 2. [`Conjectures/Mohar/`](Mohar/README.md) (`Conjecture-Mohar-MedianEigenvalues`, `Structure`, `proved`, `standard_only`, **64 verified declarations across 52 Lean 4 modules** covering Mohar's median eigenvalue conjecture for all integer $d \ge 2$, disconnected and connected disproofs of Acharya–Jiang–Zhang Conjecture 6.4, quantitative non-projective-plane and $d = 4$ spectral gaps, and structural bounds and moment obstructions toward Conjecture 6.2).
>
> All remaining multi-domain backlog items below remain `candidate` targets ready for drafting and semantic audit.

---

## Statement Standards & Lifecycle

### File & Naming Convention

- Each conjecture lives in `Conjectures/<ProblemSlug>.lean` (or `Conjectures/<ProblemSlug>/Statement.lean` when accompanied by domain-specific helper definitions).
- Statements may import Mathlib and stable definitions from `ChemPaperLib`, keeping dependencies as light as possible so external provers and reviewers can read the claim directly.
- Open conjectures must **never** be declared as `axiom`s in `ChemPaperLib/Megatheorems/`.

### Status Vocabulary & Backlog Labels

FormalChem distinguishes between the **canonical catalog status vocabulary** enforced in [`formalization.yaml`](../formalization.yaml) and the informal backlog label used in this document:

- **Canonical [`formalization.yaml`](../formalization.yaml) statuses**: `planned`, `in_progress`, `statement_audited`, and `proved`.
- **Backlog-only label (`candidate`)**: Used exclusively in the multi-domain backlog below for unformalized open-problem ideas that have not yet been drafted in Lean 4 or registered in [`formalization.yaml`](../formalization.yaml) or [`STATEMENTS.md`](../STATEMENTS.md). Before leaving the `candidate` backlog to enter `formalization.yaml`, an item requires a clean Lean 4 statement with explicit `ModelAssumptions` and verification of its current open-problem status against the literature.

### Semantic Audit & Indexing

Passing the Lean 4 type-checker guarantees syntactic well-formedness, not chemical or mathematical fidelity. Before a conjecture reaches `statement_audited`:

1. **Explicit Hypotheses (`ModelAssumptions`)**: All physical approximations and regularity conditions (e.g., mass-action kinetics, boundedness, smoothness, non-degeneracy) must appear as explicit typed hypotheses.
2. **Non-Vacuity & Sanity Checks**: Where feasible, accompany the statement with lightweight sanity examples (e.g., verifying that a canonical chemical system satisfies the hypotheses, or that known small-dimension special cases are consistent).
3. **Independent Semantic Audit**: A domain reviewer or independent auditor checks that the Lean statement accurately matches the canonical open problem from the literature (see [`AI-POLICY.md`](../AI-POLICY.md)).
4. **Catalog Registration**: Add the entry to [`formalization.yaml`](../formalization.yaml) (`kind: conjecture`, `status: statement_audited`, `audited_declarations`, and `semantic_audit_record`) and index it in [`STATEMENTS.md`](../STATEMENTS.md). If a complete zero-`sorry` proof or disproof is later verified in FormalChem's CI, promote the entry to `status: proved` and list it in [`PROOFS.md`](../PROOFS.md).
5. **External Claims & Independent Reproduction**: Consistent with FormalChem's [Upstream Evaluation & Independent Reproduction Policy](../ROADMAP.md#upstream-evaluation--independent-reproduction-policy), no external Lean library, proof, or preprint is endorsed as verified by FormalChem—or used to promote a catalog entry to `proved`—until it passes explicit Apache-2.0/MIT license and commit-SHA provenance verification, independent semantic review of definitions and theorem statements, and full local reproduction and kernel axiom auditing inside FormalChem's CI.

---

## Multi-Domain Candidate Conjecture Backlog (`candidate`)

All items below carry the backlog-only **`candidate`** label (distinct from the canonical [`formalization.yaml`](../formalization.yaml) statuses `planned` / `in_progress` / `statement_audited` / `proved`): before any item enters `formalization.yaml` and reaches `statement_audited` in [`STATEMENTS.md`](../STATEMENTS.md), it requires both a clean Lean 4 formalization with explicit `ModelAssumptions` and verification of its current open-problem status against the latest literature.

### `Kinetics` — Chemical Reaction Network Theory

> **Note on formalized mass-action landmarks:** Within FormalChem, the complex-balanced mass-action Global Attractor Conjecture (GAC) is independently compiled and kernel-verified under `standard_only` axioms with zero `sorry` (`M1-B2`, [`Conjectures/ComplexBalancedGAC.lean`](ComplexBalancedGAC.lean) [`M1-GAC-Conjecture`], and [`ComparatorChallenges/ComplexBalancedGAC.lean`](../ComparatorChallenges/ComplexBalancedGAC.lean) [`M1-GAC-Comparator`]), building on the vendored Apache-2.0 weakly reversible mass-action persistence modules adapted from [`openai/math`](https://github.com/openai/math) Family 149 and [`BitMiracle-AI/detailed-balance-gac`](https://github.com/BitMiracle-AI/detailed-balance-gac) (`vendor/openai-math-persistence/`, compiled as `GACPersistence` and audited in FormalChem's CI). Independently, [`marpaia/crnt-lean`](https://github.com/marpaia/crnt-lean) (MIT) reports a Lean 4 formalization of the complex-balanced GAC in its public repository (not independently reproduced or kernel-audited by FormalChem). Consequently, weakly reversible mass-action persistence and complex-balanced mass-action GAC are **not** listed below as open `candidate` conjectures; open `Kinetics` targets focus on genuinely open extensions beyond those regimes:

- **Persistence Beyond Weakly Reversible Mass-Action Networks** (`candidate`): General persistence criteria for non-weakly-reversible, non-complex-balanced, or non-mass-action chemical reaction networks (including open inflow/outflow systems and generalized rate laws where weakly reversible mass-action persistence arguments do not directly apply).
- **Global Stability of General Non-Mass-Action & Lateral-Interaction Kinetics** (`candidate`): Global asymptotic stability beyond complex-balanced mass-action kinetics, covering coverage-dependent (Frumkin/Temkin), Michaelis–Menten/Hill, and generalized power-law or non-ideal reaction networks.
- **Multistationarity & Oscillation Thresholds** (`candidate`): Sharp structural and parametric criteria separating monostationarity, multistationarity, and sustained Hopf oscillations in mass-action and generalized kinetic networks.

### `Structure` — Molecular Graphs & Mathematical Chemistry
- **Gutman Molecular Graph Energy Extremals** (`candidate`): Extremal conjectures for Gutman molecular graph energy $E(G) = \sum_i |\lambda_i|$ (and related spectral descriptors such as the Estrada index) over chemically meaningful graph families, including molecular trees, benzenoid hydrocarbons, and fullerene/cubic graphs.
- **Clar Number vs. Fries Number Bounds in Benzenoid Hydrocarbons** (`candidate`): Sharp structural inequalities and extremal characterizations relating the Clar number (maximum number of disjoint resonant sextets) and Fries number (maximum number of alternating benzene rings in a Kekulé structure) across benzenoid systems.
- **Isomer Enumeration & Chirality Invariants** (`candidate`): Asymptotic and extremal bounds on stereoisomer counts under valence and ring-strain constraints.

### `QuantumChemistry` — Electronic Structure & Representability
- **Lieb–Oxford Optimal Exchange-Correlation Constant Bounds** (`candidate`): Tightening the universal lower-bound constant $C_{\mathrm{LO}}$ for the indirect Coulomb interaction energy in $N$-electron systems across density-functional regimes.
- **Generalized Pauli Constraints for Pure-State $N$-Representability** (`candidate`): Structural characterization and pinning/quasipinning boundaries of generalized Pauli inequalities governing natural orbital occupation numbers for pure $N$-fermion quantum states.
- **$N$-Representability Bounds for 2-RDMs** (`candidate`): Tractable algebraic and semidefinite characterizations of the exact set of $N$-representable two-electron reduced density matrices beyond $P, Q, G$ positivity conditions.
- **Density-Functional Representability & Universal Functional Properties** (`candidate`): Characterization of $v$-representable densities and differentiability / derivative-discontinuity properties of the exact Levy–Lieb universal functional $F[\rho]$.

### `Thermodynamics` & `StatisticalMechanics`
- **Sharp Bounds on Thermodynamic Stability & Dissipation** (`candidate`): Tight thermodynamic stability inequalities, non-equilibrium entropy-production bounds, and thermodynamic/kinetic uncertainty relations (TURs/KURs) for driven chemical networks beyond linear-response regimes.
- **Phase-Transition & Uniqueness Thresholds in Lattice Gases** (`candidate`): Sharp critical-activity and interaction bounds separating uniqueness from coexistence of Gibbs measures on chemically relevant adsorption and crystal lattices.

### `MaterialsAndSolidState`
- **Phase-Diagram Hull Complexity & Polymorph Stability Bounds** (`candidate`): Combinatorial complexity bounds on compositional convex-hull facets, phase-coexistence simplices, and energy-above-hull stability margins for multi-component inorganic systems.

### `SurfaceAndCatalysis` & `Electrochemistry`
- **Beyond-Mean-Field Lateral-Interaction Bifurcations** (`candidate`): Sharp conditions for multistationarity, hysteresis, and kinetic oscillations on catalytic surfaces with spatially correlated adsorbate–adsorbate interactions.
- **Multi-Intermediate Electrocatalytic Overpotential Bounds** (`candidate`): Structural lower bounds on theoretical overpotential under constrained adsorption-energy scaling relations.

### `Biochemistry` — Metabolic & Regulatory Networks
- **Multistationarity & Oscillation Thresholds in Biochemical Networks** (`candidate`): Sharp upper and lower bounds on the maximum number of positive steady states in sequential/distributive multisite phosphorylation cascades, together with necessary and sufficient network-motif conditions for sustained oscillations in Michaelis–Menten and allosteric regulatory networks.
