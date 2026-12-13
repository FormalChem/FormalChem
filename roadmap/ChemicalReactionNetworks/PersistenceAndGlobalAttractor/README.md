# Roadmap Topic: Persistence and Global Attractor Extensions for Chemical Reaction Networks

- **Roadmap Layer**: Layer 4 (Open Conjectures & Frontier Theories)
- **Target Domain**: `Kinetics` & `Dynamics` (`Conjectures/` and core CRNT library)
- **Topic Kind**: Hybrid — foundational lemmas + genuinely open conjecture boundaries (strictly separated per [`start.md`](../../../start.md#3-choosing-and-claiming-work))
- **Status**: Open for claim

---

## 1. Scientific Motivation and Problem Definition

FormalChem has already verified several landmark results in chemical reaction network theory (CRNT):

- **Ideal Complex-Balanced Global Attractor Conjecture (GAC)**: [`Papers/ComplexBalancedGAC/README.md`](../../../Papers/ComplexBalancedGAC/README.md) and [`Conjectures/ComplexBalancedGAC.lean`](../../../Conjectures/ComplexBalancedGAC.lean) establish the single-linkage-class theorem (Anderson 2011), the siphon/diamond boundary-exclusion theorem, and the general ideal complex-balanced GAC for finite mass-action networks with positive rates and a positive complex-balanced witness.
- **Lower-Endotactic Persistence**: [`Conjectures/LowerEndotacticPersistence/DERIVATION.md`](../../../Conjectures/LowerEndotacticPersistence/DERIVATION.md) verifies one-sided barrier and persistence theorems in specific lower-endotactic regimes.
- **Non-Ideal Complex-Balanced CRNT**: [`Papers/NonIdealCRNT/README.md`](../../../Papers/NonIdealCRNT/README.md) establishes generalized Horn–Jackson free-energy dissipation and uniqueness under symmetric positive semidefinite interaction matrices $G \succeq 0$, alongside an explicit non-weakly-reversible counterexample showing that having a positive equilibrium alone does not imply persistence, and connects to bistability in [`Papers/FrumkinMultistationarity/README.md`](../../../Papers/FrumkinMultistationarity/README.md).

Major mathematical and chemical questions **beyond ideal complex balance** remain open or only partially formalized:

1. **Weakly Reversible Mass-Action Persistence (The Persistence Conjecture)**: Every finite weakly reversible mass-action network with positive rates (without assuming complex balance!) is conjectured to be persistent—no trajectory starting in the positive orthant $\mathbb{R}_{>0}^S$ can have an $\omega$-limit point on the boundary $\partial \mathbb{R}_{\ge 0}^S$. Known proved special cases include 2D networks (Craciun, Nazarov & Pantea 2013), 3D endotactic networks (Pantea 2012), and single-linkage-class / no-critical-siphon regimes (Angeli, De Leenheer & Sontag 2007, 2011), while the general higher-dimensional weakly reversible Persistence Conjecture remains open.
2. **Endotactic and Strongly Endotactic Permanence**: Generalize mass-action persistence to strongly endotactic networks with bounded time-varying rate parameters ($\kappa$-variable mass-action systems, Craciun, Nazarov & Pantea 2013; Gopalkrishnan, Miller & Shiu 2014), proving existence of a compact absorbing global attractor inside each positive stoichiometric compatibility class (connecting directly to [`FormalChem/Dynamics/GlobalAttractor.lean`](../../../FormalChem/Dynamics/GlobalAttractor.lean)).
3. **Non-Ideal Global Convergence vs Multistationarity Boundary**: For non-ideal complex-balanced networks with activity factors $\exp((Gx)_i)$ ([`Papers/NonIdealCRNT/README.md`](../../../Papers/NonIdealCRNT/README.md)), close the gap between Lyapunov descent + equilibrium uniqueness (already proved for $G \succeq 0$) and full global convergence to the unique positive equilibrium inside each positive compatibility class—specifically establishing trajectory boundedness and boundary exclusion under $G \succeq 0$, while sharply demarcating the indefinite-$G$ multistationarity regime ($a > 4$ in Frumkin catalysis).

### Strict Separation of Sub-Tracks

In accordance with [`CONTRIBUTING.md`](../../../CONTRIBUTING.md), work on this topic must separate:

- **Track A (Foundation — known theorems to formalize)**: Known persistence criteria (critical-siphon exclusion, 2D weakly reversible persistence, strongly endotactic permanence in low dimension, and boundedness/compactness lemmas for non-ideal $G \succeq 0$ systems).
- **Track B (Open Problems — `Conjectures/` statements)**: Clean, hash-locked, semantically audited statements (`status: statement_audited`) for genuinely open generalizations (general-dimension weakly reversible persistence; full non-ideal $G \succeq 0$ global attractor conjecture without assuming boundedness a priori). Never label an open conjecture as a routine theorem, and never axiomatize it.

---

## 2. Expected `ModelAssumptions`

1. **Canonical Network & Flow Types**: Reuse `ReactionNetwork S C R`, `Rates R`, `PosRates k`, `massActionVF` from [`Chemlib/Kinetics/Network.lean`](https://github.com/FormalChem/chemlib/blob/v0.5.0/Chemlib/Kinetics/Network.lean) and [`Chemlib/Kinetics/MassAction.lean`](https://github.com/FormalChem/chemlib/blob/v0.5.0/Chemlib/Kinetics/MassAction.lean), and `IsGlobalForwardSolution`, `omegaLimit`, `IsGlobalAttractor` from [`Chemlib/Dynamics/Flow.lean`](https://github.com/FormalChem/chemlib/blob/v0.5.0/Chemlib/Dynamics/Flow.lean) and [`FormalChem/Dynamics/GlobalAttractor.lean`](../../../FormalChem/Dynamics/GlobalAttractor.lean).
2. **Explicit Persistence Definition**: Distinguish clearly between:
   - **Trajectory persistence**: $\liminf_{t \to \infty} x_i(t) > 0$ for every species $i \in S$ (equivalently, $\omega(x_0) \cap \partial\mathbb{R}_{\ge 0}^S = \emptyset$ when trajectories are bounded);
   - **Uniform persistence / permanence**: existence of a compact absorbing set $K \subset (x_0 + \mathcal{S}) \cap \mathbb{R}_{>0}^S$ bounded away from both $\partial\mathbb{R}_{\ge 0}^S$ and $\infty$.
3. **Explicit Rate and Activity Regularity**: For $\kappa$-variable or non-ideal kinetics, state exact uniform bounds $0 < \kappa_{\min} \le \kappa_r(t) \le \kappa_{\max}$ or interaction matrix hypotheses ($G^\top = G$, $G \succeq 0$) explicitly as typed structure fields with concrete satisfiability witnesses.
4. **Failure Modes**: Document why dropping weak reversibility (non-WR positive-equilibrium extinction), dropping endotacticity (escape to boundary or $\infty$), or dropping $G \succeq 0$ (Frumkin bistability with two stable nodes and a saddle) invalidates persistence or global convergence.

---

## 3. Existing Foundational Dependencies

| Existing File | Reusable Definitions / Results |
|---|---|
| [`Chemlib/Kinetics/Network.lean`](https://github.com/FormalChem/chemlib/blob/v0.5.0/Chemlib/Kinetics/Network.lean) | `ReactionNetwork`, stoichiometric subspace, siphons (`isSiphon_iff`, `SblindSubspace_le_S0Subspace`) |
| [`Chemlib/Kinetics/MassAction.lean`](https://github.com/FormalChem/chemlib/blob/v0.5.0/Chemlib/Kinetics/MassAction.lean) | `Rates`, `PosRates`, `massActionVF`, `IsComplexBalanced` |
| [`Chemlib/Dynamics/Flow.lean`](https://github.com/FormalChem/chemlib/blob/v0.5.0/Chemlib/Dynamics/Flow.lean) | `IsGlobalForwardSolution`, `hornJacksonEnergy_nonneg`, `ComplexBalancedGACAt` |
| [`FormalChem/Dynamics/GlobalAttractor.lean`](../../../FormalChem/Dynamics/GlobalAttractor.lean) | `Absorbing`, `AttractsBounded`, `IsGlobalAttractor`, `attractor_nonempty` |
| [`Conjectures/ComplexBalancedGAC.lean`](../../../Conjectures/ComplexBalancedGAC.lean) | Hash-locked ideal complex-balanced GAC target |
| [`Papers/ComplexBalancedGAC/README.md`](../../../Papers/ComplexBalancedGAC/README.md) | Verified ideal GAC suite and siphon/boundary-exclusion lemmas |
| [`Papers/NonIdealCRNT/README.md`](../../../Papers/NonIdealCRNT/README.md) | Verified non-ideal generalized Lyapunov dissipation, uniqueness, and non-WR counterexample |
| [`Conjectures/LowerEndotacticPersistence/DERIVATION.md`](../../../Conjectures/LowerEndotacticPersistence/DERIVATION.md) | One-sided barrier persistence proofs |

---

## 4. Non-Compiled Specification Sketch

> **Note**: This fenced Lean 4 block is a non-compiled specification sketch. A standalone `Suggested.lean` file is only attached under `roadmap/` once explicitly excluded from `lakefile.toml` build targets and repository source scanners.

```lean
-- ROADMAP SPECIFICATION ONLY (not compiled by default lake build)
import Mathlib.Data.Fintype.Basic
import Mathlib.Topology.Order.Basic

namespace Roadmap.ChemicalReactionNetworks.PersistenceAndGlobalAttractor

/-- Coordinatewise trajectory persistence: every species remains eventually bounded
strictly away from zero along a positive forward trajectory `x : ℝ → S → ℝ`. -/
def TrajectoryPersistent {S : Type*} (x : ℝ → S → ℝ) : Prop :=
  ∀ i : S, ∃ ε : ℝ, 0 < ε ∧ ∃ T : ℝ, ∀ t : ℝ, T ≤ t → ε ≤ x t i

/-- Uniform permanence inside a compatibility class: trajectories remain both
bounded above and uniformly bounded away from the boundary for large time. -/
def TrajectoryPermanent {S : Type*} (x : ℝ → S → ℝ) : Prop :=
  ∃ (ε M : ℝ), 0 < ε ∧ 0 < M ∧ ∃ T : ℝ, ∀ t : ℝ, T ≤ t → ∀ i : S, ε ≤ x t i ∧ x t i ≤ M

/-- Sketch of the open Weakly Reversible Persistence Conjecture (Track B):
quantified over finite weakly reversible mass-action networks with strictly
positive rate constants and strictly positive initial state, without assuming
complex balance. (Formal statement should reuse `ReactionNetwork`, `PosRates`,
`IsWeaklyReversible`, and `IsGlobalForwardSolution` from the core library.) -/
structure PersistenceTargetSpec (Net State Rate : Type*) where
  weaklyReversible : Net → Prop
  posRates : Rate → Prop
  posState : State → Prop
  isForwardSolution : Net → Rate → State → (ℝ → State) → Prop
  persistent : (ℝ → State) → Prop

def WeaklyReversiblePersistenceConjecture {Net State Rate : Type*}
    (spec : PersistenceTargetSpec Net State Rate) : Prop :=
  ∀ (N : Net) (k : Rate) (x₀ : State) (x : ℝ → State),
    spec.weaklyReversible N →
    spec.posRates k →
    spec.posState x₀ →
    spec.isForwardSolution N k x₀ x →
    spec.persistent x

end Roadmap.ChemicalReactionNetworks.PersistenceAndGlobalAttractor
```

---

## 5. Acceptance Criteria

1. **Strict foundation vs conjecture separation**: Proved Track A theorems register as `status: proved` with zero `sorry`, `standard_only` axioms, and append-only `catalog_entry` audit records in [`docs/SEMANTIC_AUDIT.md`](../../../docs/SEMANTIC_AUDIT.md); open Track B statements register in `Conjectures/` as `status: statement_audited`, SHA-256 hash-locked in `scripts/statement_hashes.json`, with their independent statement-audit evidence recorded in the entry's `semantic_audit_record` field in [`formalization.yaml`](../../../formalization.yaml) (keeping open statements separate from proved `catalog_entry` counts unless a dedicated statement-audit record kind and counter are introduced).
2. **Reuse of canonical CRNT definitions**: Must import and build directly on `Kinetics.Network`, `Kinetics.MassAction`, and `Dynamics.Flow` (no parallel private redefinition of `ReactionNetwork`).
3. **Sharp boundary witnesses**: Any persistence or global-attractor claim must be accompanied by (a) a concrete non-vacuous network witness satisfying all hypotheses, and (b) explicit discussion or formal counterexamples demarcating why weak reversibility, endotacticity, or $G \succeq 0$ cannot be dropped.
4. **Documentation and review**: Complete five-point `## ModelAssumptions` docstring, exact primary literature citations (Horn & Jackson 1972; Feinberg 1987, 1995; Angeli, De Leenheer & Sontag 2007, 2011; Anderson 2011; Pantea 2012; Craciun, Nazarov & Pantea 2013; Gopalkrishnan, Miller & Shiu 2014), and clean pass of Stage 1 blocking rubrics in [`review/README.md`](../../../review/README.md).
