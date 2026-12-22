import Chemlib.StatisticalMechanics.FinsetEnsemble
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Free energy perturbation and thermodynamic integration

Finite sums use counting measure on the same nonempty sets of microstates as
`MicrocanonicalEnsemble`. Inverse temperature is β = 1/(k T). The identities
concern ensemble expectations, with no sampling approximation.

Reference: R. W. Zwanzig, *High-Temperature Equation of State by a Perturbation
Method. I*, Journal of Chemical Physics 22 (1954), 1420–1426.
-/

namespace FormalChem.StatisticalMechanics.FreeEnergyPerturbation

noncomputable section
open Chemlib.StatisticalMechanics
open scoped Topology
open MeasureTheory
variable {α : Type*}

/-- Canonical partition function for counting measure on the given microstates. -/
abbrev partition (s : Finset α) (β : ℝ) (H : α → ℝ) : ℝ :=
  FinsetEnsemble.partition s β H

/-- The canonical mass of a state in the ensemble. Used only for states in `s`. -/
abbrev weight (s : Finset α) (β : ℝ) (H : α → ℝ) (x : α) : ℝ :=
  FinsetEnsemble.weight s β H x

abbrev expectation (s : Finset α) (β : ℝ) (H A : α → ℝ) : ℝ :=
  FinsetEnsemble.expectation s β H A

abbrev freeEnergy (s : Finset α) (β : ℝ) (H : α → ℝ) : ℝ :=
  FinsetEnsemble.freeEnergy s β H

/-- Variance in its second-moment form. -/
abbrev variance (s : Finset α) (β : ℝ) (H A : α → ℝ) : ℝ :=
  FinsetEnsemble.variance s β H A

variable {s : Finset α} {β : ℝ}

theorem partition_pos (hs : s.Nonempty) (β : ℝ) (H : α → ℝ) : 0 < partition s β H :=
  FinsetEnsemble.partition_pos hs β H

theorem weight_sum (hs : s.Nonempty) (β : ℝ) (H : α → ℝ) : ∑ x ∈ s, weight s β H x = 1 :=
  FinsetEnsemble.weight_sum hs β H

/-- At constant energy the canonical weights agree with the upstream shell distribution. -/
theorem weight_on_shell {H : α → ℝ} {E : ℝ} (β : ℝ) {x : α}
    (hx : x ∈ Chemlib.StatisticalMechanics.MicrocanonicalEnsemble.energyShell s H E) :
    weight (Chemlib.StatisticalMechanics.MicrocanonicalEnsemble.energyShell s H E) β H x =
      Chemlib.StatisticalMechanics.MicrocanonicalEnsemble.shellProbability (Chemlib.StatisticalMechanics.MicrocanonicalEnsemble.energyShell s H E) {x} :=
  FinsetEnsemble.weight_on_shell β hx

private theorem expectation_ratio (s : Finset α) (β : ℝ) (H A : α → ℝ) :
    expectation s β H A = FinsetEnsemble.moment s β H A / partition s β H := by
  unfold expectation FinsetEnsemble.expectation FinsetEnsemble.weight FinsetEnsemble.moment
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem expectation_const (hs : s.Nonempty) (β : ℝ) (H : α → ℝ) (c : ℝ) :
    expectation s β H (fun _ => c) = c :=
  FinsetEnsemble.expectation_const hs β H c

/-- Endpoint form of the exact exponential-average identity. -/
theorem zwanzig (hs : s.Nonempty) (β : ℝ) (H K : α → ℝ) (hβ : 0 < β) :
    freeEnergy s β K - freeEnergy s β H = -(1 / β) *
      Real.log (expectation s β H (fun x => Real.exp (-β * (K x - H x)))) :=
  FinsetEnsemble.zwanzig hs β H K hβ

theorem zwanzig_forward_reverse (hs : s.Nonempty) (β : ℝ) (H D : α → ℝ) (hβ : 0 < β) :
    let K := fun x => H x + D x
    (freeEnergy s β K - freeEnergy s β H = -(1 / β) *
      Real.log (expectation s β H (fun x => Real.exp (-β * D x)))) ∧
    (freeEnergy s β H - freeEnergy s β K = -(1 / β) *
      Real.log (expectation s β K (fun x => Real.exp (β * D x)))) := by
  dsimp only
  constructor
  · simpa using zwanzig hs β H (fun x => H x + D x) hβ
  · simpa using zwanzig hs β (fun x => H x + D x) H hβ

theorem constant_shift (hs : s.Nonempty) (hβ : 0 < β) (H : α → ℝ) (c : ℝ) :
    freeEnergy s β (fun x => H x + c) - freeEnergy s β H = c := by
  rw [(zwanzig_forward_reverse hs β H (fun _ => c) hβ).1, expectation_const hs, Real.log_exp]
  field_simp

theorem zero_shift (s : Finset α) (β : ℝ) (H : α → ℝ) :
    freeEnergy s β (fun x => H x + 0) - freeEnergy s β H = 0 := by simp

/-- Both variational bounds, including the equality condition for each endpoint. -/
theorem gibbs_bogoliubov (hs : s.Nonempty) (hβ : 0 < β) (H D : α → ℝ) :
    let K := fun x => H x + D x
    let dF := freeEnergy s β K - freeEnergy s β H
    expectation s β K D ≤ dF ∧ dF ≤ expectation s β H D ∧
      (expectation s β K D = dF ↔ ∃ c, ∀ x ∈ s, D x = c) ∧
      (dF = expectation s β H D ↔ ∃ c, ∀ x ∈ s, D x = c) :=
  FinsetEnsemble.gibbs_bogoliubov hs hβ H D

theorem variance_nonneg (hs : s.Nonempty) (β : ℝ) (H A : α → ℝ) :
    0 ≤ variance s β H A :=
  FinsetEnsemble.variance_nonneg hs β H A

/-- Kirkwood's derivative along an arbitrary pointwise differentiable path. -/
theorem freeEnergy_path_hasDerivAt (hs : s.Nonempty) (hβ : 0 < β)
    {P : ℝ → α → ℝ} {v : α → ℝ} {t : ℝ}
    (h : ∀ x ∈ s, HasDerivAt (fun u => P u x) (v x) t) :
    HasDerivAt (fun u => freeEnergy s β (P u)) (expectation s β (P t) v) t :=
  FinsetEnsemble.freeEnergy_path_hasDerivAt hs hβ h

/-- The integral form uses the interval integrability hypothesis of the FTC. -/
theorem thermodynamic_integration (hs : s.Nonempty) (hβ : 0 < β)
    {P V : ℝ → α → ℝ}
    (h : ∀ t ∈ Set.uIcc 0 1, ∀ x ∈ s, HasDerivAt (fun u => P u x) (V t x) t)
    (hi : IntervalIntegrable (fun t => expectation s β (P t) (V t)) volume 0 1) :
    freeEnergy s β (P 1) - freeEnergy s β (P 0) =
      ∫ t in (0 : ℝ)..1, expectation s β (P t) (V t) :=
  (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht =>
    freeEnergy_path_hasDerivAt hs hβ (h t ht)) hi).symm

theorem thermodynamic_integration_eq_zwanzig (hs : s.Nonempty) (hβ : 0 < β)
    {P V : ℝ → α → ℝ}
    (h : ∀ t ∈ Set.uIcc 0 1, ∀ x ∈ s, HasDerivAt (fun u => P u x) (V t x) t)
    (hi : IntervalIntegrable (fun t => expectation s β (P t) (V t)) volume 0 1) :
    (∫ t in (0 : ℝ)..1, expectation s β (P t) (V t)) = -(1 / β) *
      Real.log (expectation s β (P 0) (fun x => Real.exp (-β * (P 1 x - P 0 x)))) :=
  (thermodynamic_integration hs hβ h hi).symm.trans (zwanzig hs β _ _ hβ)

/-- Linear perturbation of a reference Hamiltonian. -/
def coupling (H D : α → ℝ) (t : ℝ) (x : α) : ℝ := H x + t * D x

private theorem coupling_hasDerivAt (H D : α → ℝ) (t : ℝ) (x : α) :
    HasDerivAt (fun u => coupling H D u x) (D x) t := by
  simpa [coupling] using (((hasDerivAt_id t).mul_const (D x)).const_add (H x))

theorem coupling_freeEnergy_hasDerivAt (hs : s.Nonempty) (hβ : 0 < β) (H D : α → ℝ) (t : ℝ) :
    HasDerivAt (fun u => freeEnergy s β (coupling H D u))
      (expectation s β (coupling H D t) D) t :=
  freeEnergy_path_hasDerivAt hs hβ (fun x _ => coupling_hasDerivAt H D t x)

private theorem coupling_mean_hasDerivAt (hs : s.Nonempty) (β : ℝ) (H D : α → ℝ) (t : ℝ) :
    HasDerivAt (fun u => expectation s β (coupling H D u) D)
      (-β * variance s β (coupling H D t) D) t := by
  let P := coupling H D
  have hden := FinsetEnsemble.partition_hasDerivAt (s := s) β (fun x _ => coupling_hasDerivAt H D t x)
  have hnum : HasDerivAt (fun u => FinsetEnsemble.moment s β (P u) D)
      (-β * FinsetEnsemble.moment s β (P t) (fun x => D x ^ 2)) t := by
    unfold FinsetEnsemble.moment
    rw [Finset.mul_sum]
    apply HasDerivAt.fun_sum
    intro x _
    convert (((coupling_hasDerivAt H D t x).const_mul (-β)).exp.mul_const (D x)) using 1
    ring
  have hz := (partition_pos hs β (P t)).ne'
  change HasDerivAt (fun u => expectation s β (P u) D) (-β * variance s β (P t) D) t
  simp only [variance, FinsetEnsemble.variance, expectation_ratio]
  convert hnum.div hden hz using 1
  dsimp only [P] at *
  field_simp
  ring

theorem coupling_freeEnergy_second (hs : s.Nonempty) (hβ : 0 < β) (H D : α → ℝ) (t : ℝ) :
    HasDerivAt (deriv (fun u => freeEnergy s β (coupling H D u)))
      (-β * variance s β (coupling H D t) D) t := by
  have hd := funext (fun u => (coupling_freeEnergy_hasDerivAt hs hβ H D u).deriv)
  rw [hd]
  exact coupling_mean_hasDerivAt hs β H D t

/-- The first two derivatives at the reference ensemble and the sign of the curvature. -/
theorem cumulants_at_zero (hs : s.Nonempty) (hβ : 0 < β) (H D : α → ℝ) :
    let F := fun t => freeEnergy s β (coupling H D t)
    HasDerivAt F (expectation s β H D) 0 ∧
      HasDerivAt (deriv F) (-β * variance s β H D) 0 ∧ deriv (deriv F) 0 ≤ 0 := by
  intro F
  have h0 : coupling H D 0 = H := by funext x; simp [coupling]
  have h1 := coupling_freeEnergy_hasDerivAt hs hβ H D 0
  have h2 := coupling_freeEnergy_second hs hβ H D 0
  rw [h0] at h1 h2
  exact ⟨h1, h2, h2.deriv.trans_le
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hβ.le) (variance_nonneg hs β H D))⟩

theorem coupling_freeEnergy_concave (hs : s.Nonempty) (hβ : 0 < β) (H D : α → ℝ) :
    ConcaveOn ℝ Set.univ (fun t => freeEnergy s β (coupling H D t)) := by
  apply concaveOn_univ_of_deriv2_nonpos
    (fun t => (coupling_freeEnergy_hasDerivAt hs hβ H D t).differentiableAt)
    (fun t => (coupling_freeEnergy_second hs hβ H D t).differentiableAt)
  intro t
  change deriv (deriv _) t ≤ 0
  rw [(coupling_freeEnergy_second hs hβ H D t).deriv]
  exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (variance_nonneg hs β _ _)

theorem linear_thermodynamic_integration (hs : s.Nonempty) (hβ : 0 < β) (H K : α → ℝ) :
    freeEnergy s β K - freeEnergy s β H =
      ∫ t in (0 : ℝ)..1, expectation s β (fun x => (1 - t) * H x + t * K x)
        (fun x => K x - H x) := by
  let D := fun x => K x - H x
  let P := coupling H D
  have hp : ∀ t, (fun x => (1 - t) * H x + t * K x) = P t := by
    intro t; funext x; dsimp [P, D, coupling]; ring
  simp_rw [hp]
  have hi : Continuous (fun t => expectation s β (P t) D) :=
    continuous_iff_continuousAt.mpr (fun t => (coupling_mean_hasDerivAt hs β H D t).continuousAt)
  have h := thermodynamic_integration (P := P) (V := fun _ => D) hs hβ
    (fun t _ x _ => coupling_hasDerivAt H D t x) (hi.intervalIntegrable ..)
  have h0 : P 0 = H := by funext x; simp [P, coupling]
  have h1 : P 1 = K := by funext x; simp [P, coupling, D]
  rwa [h0, h1] at h

/-- Taylor expansion at zero coupling, with a Peano remainder. -/
theorem second_order_cumulant (hs : s.Nonempty) (hβ : 0 < β) (H D : α → ℝ) :
    (fun t => freeEnergy s β (coupling H D t) - freeEnergy s β H -
      (t * expectation s β H D - β / 2 * t ^ 2 * variance s β H D))
      =o[𝓝 (0 : ℝ)] (fun t => t ^ 2) := by
  let F := fun t => freeEnergy s β (coupling H D t)
  have hZ : ContDiff ℝ 2 (fun t => partition s β (coupling H D t)) := by
    unfold partition FinsetEnsemble.partition coupling
    fun_prop
  have hF : ContDiff ℝ 2 F :=
    contDiff_const.mul (hZ.log (fun t => (partition_pos hs β _).ne'))
  have h0 : coupling H D 0 = H := by funext x; simp [coupling]
  have hc := cumulants_at_zero hs hβ H D
  have h1 : deriv F 0 = expectation s β H D := hc.1.deriv
  have h2 : deriv (deriv F) 0 = -β * variance s β H D := hc.2.1.deriv
  have ht := taylor_isLittleO_univ (x₀ := 0) hF
  simp only [sub_zero] at ht
  convert ht using 1
  funext t
  change F t - freeEnergy s β H - _ = F t - taylorWithinEval F 2 Set.univ 0 t
  simp only [taylorWithinEval_succ, taylor_within_zero_eval, iteratedDerivWithin_univ,
    iteratedDeriv_succ, iteratedDeriv_zero, h1, h2, sub_zero, smul_eq_mul]
  change _ = F t - (freeEnergy s β (coupling H D 0) + _ + _)
  rw [h0]
  norm_num
  ring

/-- Two equiprobable reference states with energy increments 0 and 8 at β = 1.
The quadratic truncation is −4, while the exact increment is positive. -/
theorem two_state_truncation_strict :
    let s := (Finset.univ : Finset Bool)
    let H := fun _ : Bool => (0 : ℝ)
    let D := fun x : Bool => if x then (8 : ℝ) else 0
    expectation s 1 H D - 1 / 2 * variance s 1 H D <
      freeEnergy s 1 (coupling H D 1) - freeEnergy s 1 H := by
  intro s H D
  have hmean : expectation s 1 H D = 4 := by
    norm_num [s, H, D, expectation, FinsetEnsemble.expectation, FinsetEnsemble.weight,
      FinsetEnsemble.partition, Fintype.sum_bool]
  have hvar : variance s 1 H D = 16 := by
    norm_num [s, H, D, variance, FinsetEnsemble.variance, FinsetEnsemble.expectation, FinsetEnsemble.weight,
      FinsetEnsemble.partition, Fintype.sum_bool]
  have hz : partition s 1 (coupling H D 1) < partition s 1 H := by
    norm_num [s, H, D, coupling, partition, FinsetEnsemble.partition, Fintype.sum_bool]
    linarith [Real.exp_lt_one_iff.mpr (show (-8 : ℝ) < 0 by norm_num)]
  have hlog : Real.log (partition s 1 (coupling H D 1)) < Real.log (partition s 1 H) :=
    Real.log_lt_log (partition_pos Finset.univ_nonempty 1 (coupling H D 1)) hz
  rw [hmean, hvar]
  unfold freeEnergy FinsetEnsemble.freeEnergy
  linarith

end

end FormalChem.StatisticalMechanics.FreeEnergyPerturbation
