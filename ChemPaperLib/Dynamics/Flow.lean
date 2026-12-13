/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
import ChemPaperLib.Kinetics.MassAction
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Forward solutions, continuation and stability of flows

## ModelAssumptions

- **Premise structure**: `BoundedSpeedDescent` (10 local fields — `compactSet`, `compact`,
  `confined`, `speedBound`, `speed`, `continuousDissipation`, `nonneg`, `lowerBound`,
  `boundedBelow`, `descent`; no parent).
- **Physical idealizations**: A confined path dissipates a bounded-below energy with bounded
  speed.
- **Validity regime**: The estimates hold for all nonnegative times with continuous nonnegative
  dissipation on a compact set.
- **Failure modes**: Without a lower bound, constant positive dissipation can accompany energy
  decreasing linearly forever.
- **Regime-independent results**: The half-line solution characterization uses only derivatives on
  the time domain.
-/

namespace ChemPaperLib.Dynamics

open ChemPaperLib.Kinetics
open Set Filter
open scoped BigOperators Topology NNReal
noncomputable section

variable {ι : Type*} [Fintype ι]
variable (vf : (ι → ℝ) → (ι → ℝ)) (x₀ : ι → ℝ) (x : ℝ → ι → ℝ)

/-- Initial condition and within-domain ODE on the nonnegative half-line. -/
def IsForwardSolutionIci : Prop :=
  x 0 = x₀ ∧ ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt x (vf (x t)) (Ici 0) t

/-- Functions represent forward trajectories up to agreement on the half-line. -/
def IsGlobalForwardSolution : Prop :=
  IsForwardSolutionIci vf x₀ x ∧ ∀ t > 0, HasDerivAt x (vf (x t)) t

omit [Fintype ι] in
theorem isGlobalForwardSolution_iff_ici [Finite ι] :
    IsGlobalForwardSolution vf x₀ x ↔ IsForwardSolutionIci vf x₀ x := by
  let := Fintype.ofFinite ι
  refine ⟨And.left, fun h => ⟨h, ?_⟩⟩
  intro t ht
  exact (h.2 t ht.le).hasDerivAt (Ici_mem_nhds ht)

/-- Initial condition and within-domain ODE on the segment from zero to `T`. -/
def IsForwardSolutionSegment (T : ℝ) : Prop :=
  x 0 = x₀ ∧ ∀ t ∈ Icc 0 T, HasDerivWithinAt x (vf (x t)) (Icc 0 T) t

variable (D : Set (ι → ℝ)) (xStar : ι → ℝ)

/-- Includes existence, and extension of every finite trajectory from the initial state. -/
def HasForwardContinuation (vf : (ι → ℝ) → (ι → ℝ)) (z : ι → ℝ) : Prop :=
  (∃ x, IsGlobalForwardSolution vf z x) ∧
  ∀ T > 0, ∀ x, IsForwardSolutionSegment vf z x T →
    ∃ y, IsGlobalForwardSolution vf z y ∧ EqOn y x (Icc 0 T)

/-- Local stability in `M` together with nearby continuation and attraction. -/
def LocallyAsymptoticallyStableWithin (M : Set (ι → ℝ)) (vf : (ι → ℝ) → (ι → ℝ))
    (xStar : ι → ℝ) : Prop :=
  xStar ∈ M ∧ vf xStar = 0 ∧
  (∀ ε > 0, ∃ δ > 0, ∀ z ∈ M, dist z xStar < δ →
    ∀ T > 0, ∀ x, IsForwardSolutionSegment vf z x T →
      ∀ t ∈ Icc 0 T, x t ∈ M ∧ dist (x t) xStar < ε) ∧
  ∃ δ > 0, ∀ z ∈ M, dist z xStar < δ →
    HasForwardContinuation vf z ∧ ∀ x, IsGlobalForwardSolution vf z x →
      Tendsto x atTop (𝓝 xStar)

/-- Equilibrium in `D` attracting every forward solution from `D`, with continuation. -/
def GloballyConvergesTo (D : Set (ι → ℝ)) (vf : (ι → ℝ) → (ι → ℝ)) (xStar : ι → ℝ) : Prop :=
  xStar ∈ D ∧ vf xStar = 0 ∧ ∀ z ∈ D, HasForwardContinuation vf z ∧
    ∀ x, IsGlobalForwardSolution vf z x → Tendsto x atTop (𝓝 xStar)

/-- Global convergence with forward uniqueness on the nonnegative half-line. -/
def UniquelyGloballyConvergesTo (D : Set (ι → ℝ)) (vf : (ι → ℝ) → (ι → ℝ))
    (xStar : ι → ℝ) : Prop :=
  GloballyConvergesTo D vf xStar ∧ ∀ z ∈ D, ∀ x y,
    IsGlobalForwardSolution vf z x → IsGlobalForwardSolution vf z y → EqOn x y (Ici 0)

/-- Horn–Jackson relative entropy functional with reference state `xStar`. -/
def hornJacksonEnergy (xStar x : ι → ℝ) : ℝ :=
  ∑ i, (x i * (Real.log (x i / xStar i) - 1) + xStar i)

theorem hornJacksonEnergy_nonneg {xStar x : ι → ℝ} (hs : IsPos xStar) (hx : ∀ i, 0 ≤ x i) :
    0 ≤ hornJacksonEnergy xStar x := by
  apply Finset.sum_nonneg
  intro i _
  rcases (hx i).eq_or_lt with hi | hi
  · simp [← hi, (hs i).le]
  · have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos (hs i) hi)) hi.le
    rw [Real.log_div (hs i).ne' hi.ne'] at h
    rw [Real.log_div hi.ne' (hs i).ne']
    have hid : x i * (xStar i / x i) = xStar i := by field_simp
    linarith only [h, hid]

/-- Hypotheses for the bounded-speed descent argument along a single trajectory. -/
structure BoundedSpeedDescent (x : ℝ → ι → ℝ) (energy dissipation : (ι → ℝ) → ℝ) where
  /-- Compact region containing the forward trajectory. -/
  compactSet : Set (ι → ℝ)
  compact : IsCompact compactSet
  confined : ∀ t ≥ 0, x t ∈ compactSet
  /-- Lipschitz bound on the forward trajectory. -/
  speedBound : ℝ≥0
  speed : LipschitzOnWith speedBound x (Ici 0)
  continuousDissipation : ContinuousOn dissipation compactSet
  nonneg : ∀ z ∈ compactSet, 0 ≤ dissipation z
  /-- Uniform lower bound on energy along the trajectory. -/
  lowerBound : ℝ
  boundedBelow : ∀ t ≥ 0, lowerBound ≤ energy (x t)
  descent : ∀ t ≥ 0, HasDerivWithinAt (energy ∘ x) (-dissipation (x t)) (Ici 0) t

section

variable {S C R : Type*} [Fintype S] [Fintype C] [Fintype R]
  [DecidableEq S] [DecidableEq C] [DecidableEq R]

/-- GAC at a positive initial state, with existence and uniqueness made explicit.
Trajectory uniqueness is only on nonnegative times, as required by the forward solution predicate;
arbitrary values at negative times never enter the assertion. -/
def ComplexBalancedGACAt (N : ReactionNetwork S C R) (k : Rates R)
    (x₀ : S → ℝ) : Prop :=
  ∃ xStar : S → ℝ,
    (N.PosCompatClass x₀ xStar ∧ N.IsComplexBalanced k xStar) ∧
    (∀ y, N.PosCompatClass x₀ y ∧ N.IsComplexBalanced k y → y = xStar) ∧
    (∃ x, IsGlobalForwardSolution (N.massActionVF k) x₀ x) ∧
    (∀ x, IsGlobalForwardSolution (N.massActionVF k) x₀ x →
      (∀ t ≥ 0, IsPos (x t)) ∧ Filter.Tendsto x Filter.atTop (𝓝 xStar)) ∧
    (∀ x y, IsGlobalForwardSolution (N.massActionVF k) x₀ x →
      IsGlobalForwardSolution (N.massActionVF k) x₀ y →
      Set.EqOn x y (Set.Ici 0))

end

end
end ChemPaperLib.Dynamics
