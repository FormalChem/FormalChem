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

## Multi-Domain Candidate Conjecture Backlog (`planned`)

The following open problems illustrate the breadth of chemistry domains welcome in `Conjectures/`:

### Kinetics & Chemical Reaction Network Theory
- **Global Attractor Conjecture (GAC)**: Every complex-balanced mass-action chemical reaction network has a globally attracting positive equilibrium within each positive stoichiometric compatibility class (general multi-linkage case beyond currently settled subclasses).
- **Persistence Conjecture**: Every weakly reversible mass-action reaction network is persistent (no trajectory starting in the positive orthant approaches the boundary $\partial \mathbb{R}_{>0}^n$).
- **Extended Deficiency & Oscillation Thresholds**: Sharp structural criteria separating monostationarity, multistationarity, and sustained Hopf oscillations in mass-action and generalized kinetic networks.

### Structure & Mathematical Chemistry
- **Chemical Graph Energy & Spectral Bounds**: Extremal conjectures for graph energy $E(G) = \sum_i |\lambda_i|$, Estrada index, and topological descriptors over chemically meaningful graph families (molecular trees, benzenoid hydrocarbons, and cubic/fullerene graphs).
- **Isomer Enumeration & Chirality Invariants**: Asymptotic and extremal bounds on stereoisomer counts under valence and ring-strain constraints.

### Thermodynamics & Statistical Mechanics
- **Non-Equilibrium Entropy-Production Bounds**: Sharp thermodynamic uncertainty relations (TURs) and kinetic uncertainty bounds for general driven Markovian chemical networks beyond linear-response regimes.
- **Phase-Transition & Uniqueness Thresholds in Lattice Gases**: Sharp critical-activity / interaction bounds for uniqueness vs. coexistence of Gibbs measures on chemically relevant adsorption and crystal lattices.

### Quantum Chemistry
- **$N$-Representability Bounds for 2-RDMs**: Tractable algebraic and semidefinite characterizations of the exact set of $N$-representable two-electron reduced density matrices beyond $P, Q, G$ positivity conditions.
- **Density-Functional Representability & Universal Functional Properties**: Characterization of $v$-representable densities and differentiability / derivative-discontinuity properties of the exact Levy–Lieb universal functional $F[\rho]$.
- **Lieb–Oxford Exchange-Correlation Constant**: Tightening the universal lower bound constant $C_{\mathrm{LO}}$ for the indirect Coulomb interaction energy in $N$-electron systems.

### Surface Catalysis & Electrochemistry
- **Beyond-Mean-Field Lateral-Interaction Bifurcations**: Sharp conditions for multistationarity, hysteresis, and kinetic oscillations on catalytic surfaces with spatially correlated adsorbate–adsorbate interactions.
- **Multi-Intermediate Electrocatalytic Overpotential Bounds**: Structural lower bounds on theoretical overpotential under constrained adsorption-energy scaling relations.

### Biochemistry & Metabolic Networks
- **Multisite Phosphorylation Multistationarity Bounds**: Sharp upper and lower bounds on the maximum number of positive steady states in sequential and distributive $n$-site phosphorylation cascades.
- **Minimal Enzymatic Oscillators**: Necessary and sufficient network-motif conditions for sustained oscillations in Michaelis–Menten and allosteric regulatory reaction networks.
