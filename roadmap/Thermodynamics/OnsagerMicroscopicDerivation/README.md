# Roadmap Topic: Microscopic Derivation of Onsager–Casimir Reciprocal Relations

- **Roadmap Layer**: Layer 1–2 (Foundations & Core Laws → Multi-Scale Physical & Chemical Models)
- **Target Domain**: `Thermodynamics` (bridging `StatisticalMechanics` and `Kinetics`)
- **Topic Kind**: Foundation (known physical theory requiring deeper microscopic-to-macroscopic formalization)
- **Status**: Open for claim

---

## 1. Scientific Motivation and Problem Definition

FormalChem currently captures two complementary slices of Onsager reciprocity:

1. An abstract finite-dimensional propagator derivation in [`FormalChem/Thermodynamics/OnsagerReciprocity.lean`](../../../FormalChem/Thermodynamics/OnsagerReciprocity.lean), where time-reversal symmetry of an abstract semigroup `T s t` and the regression postulate yield reciprocity for observables with equal parity; and
2. A self-contained mass-action linearization statement in [`ComparatorChallenges/OnsagerReciprocity.lean`](../../../ComparatorChallenges/OnsagerReciprocity.lean), asserting symmetry of `L = -J * diag(c)` at a detailed-balanced equilibrium.

What remains unformalized is the **microscopic-to-macroscopic bridge** connecting an explicit stochastic microscopic dynamics (continuous-time finite-state Markov master equation or finite-dimensional Fokker–Planck / Ornstein–Uhlenbeck generator) to the full **Onsager–Casimir reciprocal relations**:

$$L_{ij}(\mathbf{B}) = \varepsilon_i \varepsilon_j L_{ji}(-\mathbf{B})$$

where $\varepsilon_i \in \{+1, -1\}$ is the time-reversal parity of thermodynamic state variable $\alpha_i$ (even for concentrations/energies, odd for momenta/currents) and $\mathbf{B}$ denotes external parity-odd fields (such as a magnetic field or frame rotation rate).

### Concrete Mathematical Objectives

1. **Microscopic Detailed Balance & Time-Reversal Generator Symmetry**: Given a finite-state reversible Markov generator $Q(\mathbf{B})$ with stationary equilibrium distribution $\pi > 0$ satisfying extended detailed balance with respect to an involution $\iota$ on microstates ($\pi_x Q_{xy}(\mathbf{B}) = \pi_{\iota(y)} Q_{\iota(y),\iota(x)}(-\mathbf{B})$), prove the exact equilibrium time-correlation symmetry:
   $$C_{ij}(t; \mathbf{B}) := \langle A_i(0)\, A_j(t) \rangle_{\pi, \mathbf{B}} = \varepsilon_i \varepsilon_j\, C_{ji}(t; -\mathbf{B}) \qquad (t \ge 0).$$
2. **Fluctuation–Dissipation & Regression Bridge**: Connect the static equilibrium covariance matrix $G_{ij} = \langle A_i A_j \rangle_\pi = k_B S^{-1}$ (inverse negative entropy Hessian) and the short-time generator drift $\left.\frac{d}{dt}\right|_{t=0^+} C(t; \mathbf{B}) = -M(\mathbf{B}) G$ to the phenomenological linear-response matrix $L(\mathbf{B}) := M(\mathbf{B}) G$ without assuming macroscopic symmetry as an input.
3. **Onsager–Casimir Symmetry & Second-Law Positivity**: Prove both:
   - **Reciprocity**: $L(\mathbf{B})^\top = \Sigma\, L(-\mathbf{B})\, \Sigma$, where $\Sigma = \mathrm{diag}(\varepsilon_1, \dots, \varepsilon_n)$; and
   - **Non-negative entropy production**: $\mathbf{X}^\top L(\mathbf{B}) \mathbf{X} \ge 0$ for all thermodynamic forces $\mathbf{X}$ (symmetric part $L_S(\mathbf{B}) := \tfrac{1}{2}(L(\mathbf{B}) + L(\mathbf{B})^\top) \succeq 0$), separating dissipative symmetric transport from non-dissipative Hall/gyrotropic antisymmetric coupling.
4. **Concrete Mass-Action Instantiation**: Discharge the microscopic-to-macroscopic bridge for reversible detailed-balanced chemical reaction networks, recovering the linearized mass-action Onsager matrix $L = -J\,\mathrm{diag}(c)$ as a specialization (connecting to [`ComparatorChallenges/OnsagerReciprocity.lean`](../../../ComparatorChallenges/OnsagerReciprocity.lean)).

---

## 2. Expected `ModelAssumptions`

Any formalization targeting this topic must encode the physical regime explicitly in a typed structure (extending `Foundations.Premises.BoltzmannConstant` / `PositiveTemperature` where temperature or $k_B$ enters) with a concrete same-file satisfiability witness:

1. **Finite Microstate Space & Strict Positivity**: Finite microstate space `[Fintype Ω] [Nonempty Ω]`, strictly positive stationary equilibrium measure $\pi : \Omega \to \mathbb{R}$ with $\sum_x \pi_x = 1$ and $\forall x, 0 < \pi_x$.
2. **Microscopic Generator & Extended Detailed Balance**: Markov generator $Q(\mathbf{B})$ with zero row sums ($\sum_y Q_{xy} = 0$), non-negative off-diagonal transition rates ($Q_{xy} \ge 0$ for $x \ne y$), and an involutive state-space time-reversal map $\iota : \Omega \to \Omega$ ($\iota \circ \iota = \mathrm{id}$) preserving $\pi$ and satisfying $\pi_x Q_{xy}(\mathbf{B}) = \pi_{\iota(y)} Q_{\iota(y),\iota(x)}(-\mathbf{B})$.
3. **Centered Observables with Definite Parity**: Macroscopic observables $A_i : \Omega \to \mathbb{R}$ centered at equilibrium ($\sum_x \pi_x A_i(x) = 0$) and satisfying $A_i(\iota(x)) = \varepsilon_i A_i(x)$ with $\varepsilon_i \in \{+1, -1\}$.
4. **Linear-Response / Regression Closure**: Explicit linear-response hypothesis identifying the macroscopic drift matrix $M(\mathbf{B})$ with the right-hand derivative of the equilibrium correlation matrix at $t = 0^+$, together with strict positivity of the static covariance matrix $G$ (invertible entropy curvature).
5. **Validity Regime & Failure Modes**: Linear near-equilibrium regime ($|\mathbf{X}| \ll k_B T$ / small perturbations around $\pi$); fails when non-equilibrium driving breaks detailed balance (non-zero cycle affinities in open chemostatted networks) or when magnetic field reversal $\mathbf{B} \mapsto -\mathbf{B}$ is omitted for mixed-parity observables.

---

## 3. Existing Foundational Dependencies

| Existing File | Reusable Definitions / Results |
|---|---|
| [`FormalChem/Thermodynamics/OnsagerReciprocity.lean`](../../../FormalChem/Thermodynamics/OnsagerReciprocity.lean) | Abstract equilibrium propagator `Equilibrium`, `Channels`, parity reversal `correlation_reversal` |
| [`FormalChem/Thermodynamics/EntropyProduction.lean`](../../../FormalChem/Thermodynamics/EntropyProduction.lean) | `Force`, `System`, bilinear entropy production and quadratic positivity |
| [`Chemlib/Thermodynamics/OpenThermodynamics.lean`](https://github.com/FormalChem/chemlib/blob/v0.5.0/Chemlib/Thermodynamics/OpenThermodynamics.lean) | `OpenStoichiometry`, `PositiveKinetics`, `LocalDetailedBalance`, `entropyProduction_nonneg` |
| [`Chemlib/Foundations/Premises.lean`](https://github.com/FormalChem/chemlib/blob/v0.5.0/Chemlib/Foundations/Premises.lean) | Shared `PositiveTemperature`, `BoltzmannConstant`, `ThermalState` premise records |
| [`ComparatorChallenges/OnsagerReciprocity.lean`](../../../ComparatorChallenges/OnsagerReciprocity.lean) | Hash-locked mass-action `Reciprocity` target statement |

---

## 4. Non-Compiled Specification Sketch

> **Note**: This fenced Lean 4 block is a non-compiled specification sketch. A standalone `Suggested.lean` file is only attached under `roadmap/` once explicitly excluded from `lakefile.toml` build targets and repository source scanners.

```lean
-- ROADMAP SPECIFICATION ONLY (not compiled by default lake build)
import Mathlib.Data.Matrix.Basic
import Mathlib.Analysis.Normed.Algebra.MatrixExponential

namespace Roadmap.Thermodynamics.OnsagerMicroscopicDerivation

open Matrix
open scoped BigOperators

/-- Finite-state microscopic Markov model with time-reversal involution `rev`
and external parity-odd field parameter `B`. -/
structure MicroscopicModel (Ω : Type*) [Fintype Ω] [DecidableEq Ω] (Field : Type*) [Neg Field] where
  pi : Ω → ℝ
  pi_pos : ∀ x, 0 < pi x
  pi_sum : ∑ x, pi x = 1
  rev : Ω → Ω
  rev_involutive : Function.Involutive rev
  pi_rev : ∀ x, pi (rev x) = pi x
  Q : Field → Matrix Ω Ω ℝ
  row_sum_zero : ∀ B x, ∑ y, Q B x y = 0
  offdiag_nonneg : ∀ B x y, x ≠ y → 0 ≤ Q B x y
  extended_detailed_balance :
    ∀ B x y, pi x * Q B x y = pi (rev y) * Q (-B) (rev y) (rev x)

/-- Parity-definite centered macroscopic observables. -/
structure ParityObservables {Ω Field : Type*} [Fintype Ω] [DecidableEq Ω] [Neg Field]
    (M : MicroscopicModel Ω Field) (n : ℕ) where
  obs : Fin n → Ω → ℝ
  parity : Fin n → ℝ
  parity_pm : ∀ i, parity i = 1 ∨ parity i = -1
  centered : ∀ i, ∑ x, M.pi x * obs i x = 0
  equivariant : ∀ i x, obs i (M.rev x) = parity i * obs i x

/-- Target 1: Onsager–Casimir correlation reversal identity for all `t ≥ 0`. -/
def CorrelationReversalTarget {Ω Field : Type*} [Fintype Ω] [DecidableEq Ω] [Neg Field]
    (M : MicroscopicModel Ω Field) {n : ℕ} (A : ParityObservables M n) : Prop :=
  ∀ (B : Field) (t : ℝ), 0 ≤ t → ∀ i j : Fin n,
    (∑ x, ∑ y, M.pi x * A.obs i x * (NormedSpace.exp ℝ (t • M.Q B)) x y * A.obs j y) =
      A.parity i * A.parity j *
        (∑ x, ∑ y, M.pi x * A.obs j x * (NormedSpace.exp ℝ (t • M.Q (-B))) x y * A.obs i y)

/-- Target 2: Onsager–Casimir symmetry of the kinetic response matrix
`L(B) i j := - ∑ x y, pi x * obs i x * Q B x y * obs j y`. -/
def OnsagerCasimirReciprocityTarget {Ω Field : Type*} [Fintype Ω] [DecidableEq Ω] [Neg Field]
    (M : MicroscopicModel Ω Field) {n : ℕ} (A : ParityObservables M n) : Prop :=
  ∀ (B : Field) (i j : Fin n),
    (- ∑ x, ∑ y, M.pi x * A.obs i x * M.Q B x y * A.obs j y) =
      A.parity i * A.parity j *
        (- ∑ x, ∑ y, M.pi x * A.obs j x * M.Q (-B) x y * A.obs i y)

/-- Target 3: Positive semidefiniteness of the symmetric (dissipative) part of `L(B)`
when `B = 0` (time-reversal symmetric equilibrium). -/
def DissipativePositivityTarget {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (M : MicroscopicModel Ω ℝ) {n : ℕ} (A : ParityObservables M n) : Prop :=
  ∀ (X : Fin n → ℝ),
    0 ≤ ∑ i, ∑ j, X i * (- ∑ x, ∑ y, M.pi x * A.obs i x * M.Q 0 x y * A.obs j y) * X j

end Roadmap.Thermodynamics.OnsagerMicroscopicDerivation
```

---

## 5. Acceptance Criteria

1. **Zero `sorry`, `standard_only` axioms**: All target theorems compile with zero forbidden constructs and pass `scripts/verify_axioms.sh --profile standard_only`.
2. **Concrete realizability witnesses**: Include at least two finite witnesses—(a) a 2-state reversible Markov chain with even observables (`B = 0`), and (b) a 3-state model with non-zero parity-odd field `B ≠ 0` showing genuine antisymmetric Hall-like off-diagonal terms where $L_{ij}(\mathbf{B}) = -L_{ji}(\mathbf{B})$ when $\varepsilon_i \varepsilon_j = -1$ or $L(\mathbf{B})^\top \ne L(\mathbf{B})$ unless $\mathbf{B}$ is reversed.
3. **Falsification counterexample**: Exhibit an explicit non-equilibrium driven 3-state cycle violating detailed balance where Onsager symmetry fails ($L_{12} \ne L_{21}$ for even observables at $B = 0$).
4. **Documentation and review**: Complete five-point `## ModelAssumptions` docstring, primary citations (Onsager 1931 I & II; Casimir 1945; de Groot & Mazur 1962), and clean pass of Stage 1 blocking rubrics in [`review/README.md`](../../../review/README.md) (plus dual-blind audit before `Chemlib/` promotion).
