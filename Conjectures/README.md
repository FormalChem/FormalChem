# Formalized Open Conjectures in Chemistry

`Conjectures/` collects clean, semantically audited Lean 4 statements of open mathematical problems across all branches of chemistry—inspired by [google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures).

> **Current Count (`v0.1`):** 0 conjecture files merged into `main`. The backlog below lists curated multi-domain candidates ready for drafting and semantic audit.

---

## Statement Standards & Lifecycle

### File & Naming Convention

- Each conjecture lives in `Conjectures/<ProblemSlug>.lean` (or `Conjectures/<ProblemSlug>/Statement.lean` when accompanied by domain-specific helper definitions).
- Statements may import Mathlib and stable definitions from `ChemPaperLib`, keeping dependencies as light as possible so external provers and reviewers can read the claim directly.
- Open conjectures must **never** be declared as `axiom`s in `ChemPaperLib/Megatheorems/`.

### Semantic Audit & Indexing

Passing the Lean 4 type-checker guarantees syntactic well-formedness, not chemical or mathematical fidelity. Before a conjecture reaches `statement_audited`:

1. **Explicit Hypotheses (`ModelAssumptions`)**: All physical approximations and regularity conditions (e.g., mass-action kinetics, boundedness, smoothness, non-degeneracy) must appear as explicit typed hypotheses.
2. **Non-Vacuity & Sanity Checks**: Where feasible, accompany the statement with lightweight sanity examples (e.g., verifying that a canonical chemical system satisfies the hypotheses, or that known small-dimension special cases are consistent).
3. **Independent Semantic Audit**: A domain reviewer or independent auditor checks that the Lean statement accurately matches the canonical open problem from the literature (see [`AI-POLICY.md`](../AI-POLICY.md)).
4. **Catalog Registration**: Add the entry to [`formalization.yaml`](../formalization.yaml) (`kind: conjecture`, `status: statement_audited`, `audited_declarations`, and `semantic_audit_record`) and index it in [`STATEMENTS.md`](../STATEMENTS.md). If a complete zero-`sorry` proof or disproof is later verified, promote the entry to `status: proved` and list it in [`PROOFS.md`](../PROOFS.md).

---

## Multi-Domain Candidate Conjecture Backlog (`candidate`)

All items below are currently **`candidate`** entries: before any item is promoted to `statement_audited` (and registered in [`formalization.yaml`](../formalization.yaml) and [`STATEMENTS.md`](../STATEMENTS.md)), it requires both a clean Lean 4 formalization with explicit `ModelAssumptions` and verification of its current open-problem status against the latest literature.

### `Kinetics` — Chemical Reaction Network Theory
- **Global Attractor Conjecture (GAC)** (`candidate`): Every complex-balanced mass-action chemical reaction network has a globally attracting positive equilibrium within each positive stoichiometric compatibility class (general multi-linkage case beyond currently settled subclasses).
- **Persistence Conjecture** (`candidate`): Every weakly reversible mass-action reaction network is persistent (no trajectory starting in the positive orthant approaches the boundary $\partial \mathbb{R}_{>0}^n$).
- **Extended Deficiency & Oscillation Thresholds** (`candidate`): Sharp structural criteria separating monostationarity, multistationarity, and sustained Hopf oscillations in mass-action and generalized kinetic networks.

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
