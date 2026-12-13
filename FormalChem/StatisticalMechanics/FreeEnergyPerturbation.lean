import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.Jensen
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Chemlib.StatisticalMechanics.MicrocanonicalEnsemble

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
open scoped Topology
open MeasureTheory
variable {α : Type*}

/-- Canonical partition function for counting measure on the given microstates. -/
def partition (s : Finset α) (β : ℝ) (H : α → ℝ) : ℝ :=
  ∑ x ∈ s, Real.exp (-β * H x)

/-- The canonical mass of a state in the ensemble. Used only for states in `s`. -/
def weight (s : Finset α) (β : ℝ) (H : α → ℝ) (x : α) : ℝ :=
  Real.exp (-β * H x) / partition s β H

def expectation (s : Finset α) (β : ℝ) (H A : α → ℝ) : ℝ :=
  ∑ x ∈ s, weight s β H x * A x

def freeEnergy (s : Finset α) (β : ℝ) (H : α → ℝ) : ℝ :=
  -(1 / β) * Real.log (partition s β H)

/-- Variance in its second-moment form. -/
def variance (s : Finset α) (β : ℝ) (H A : α → ℝ) : ℝ :=
  expectation s β H (fun x => A x ^ 2) - expectation s β H A ^ 2

variable {s : Finset α} {β : ℝ}

theorem partition_pos (hs : s.Nonempty) (β : ℝ) (H : α → ℝ) : 0 < partition s β H :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) hs

private theorem weight_pos (hs : s.Nonempty) (β : ℝ) (H : α → ℝ) (x : α) :
    0 < weight s β H x := div_pos (Real.exp_pos _) (partition_pos hs β H)

theorem weight_sum (hs : s.Nonempty) (β : ℝ) (H : α → ℝ) : ∑ x ∈ s, weight s β H x = 1 := by
  simp only [weight, ← Finset.sum_div]
  exact div_self (partition_pos hs β H).ne'

/-- At constant energy the canonical weights agree with the upstream shell distribution. -/
theorem weight_on_shell {H : α → ℝ} {E : ℝ} (β : ℝ) {x : α}
    (hx : x ∈ Chemlib.StatisticalMechanics.MicrocanonicalEnsemble.energyShell s H E) :
    weight (Chemlib.StatisticalMechanics.MicrocanonicalEnsemble.energyShell s H E) β H x =
      Chemlib.StatisticalMechanics.MicrocanonicalEnsemble.shellProbability (Chemlib.StatisticalMechanics.MicrocanonicalEnsemble.energyShell s H E) {x} := by
  let t := Chemlib.StatisticalMechanics.MicrocanonicalEnsemble.energyShell s H E
  have hz : partition t β H = t.card * Real.exp (-β * E) := by
    unfold partition
    calc
      _ = ∑ _y ∈ t, Real.exp (-β * E) :=
        Finset.sum_congr rfl fun _ hy => by rw [(Chemlib.StatisticalMechanics.MicrocanonicalEnsemble.mem_energyShell.mp hy).2]
      _ = _ := by simp [nsmul_eq_mul]
  rw [Chemlib.StatisticalMechanics.MicrocanonicalEnsemble.singleton_probability hx]
  change Real.exp (-β * H x) / partition t β H = _
  rw [hz, (Chemlib.StatisticalMechanics.MicrocanonicalEnsemble.mem_energyShell.mp hx).2]
  field_simp [Real.exp_ne_zero]
  rfl

private def moment (s : Finset α) (β : ℝ) (H A : α → ℝ) : ℝ :=
  ∑ x ∈ s, Real.exp (-β * H x) * A x

private theorem expectation_ratio (s : Finset α) (β : ℝ) (H A : α → ℝ) :
    expectation s β H A = moment s β H A / partition s β H := by
  unfold expectation weight moment
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem expectation_scale (s : Finset α) (β : ℝ) (H A : α → ℝ) (c : ℝ) :
    expectation s β H (fun x => c * A x) = c * expectation s β H A := by
  unfold expectation
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem expectation_const (hs : s.Nonempty) (β : ℝ) (H : α → ℝ) (c : ℝ) :
    expectation s β H (fun _ => c) = c := by
  rw [expectation, ← Finset.sum_mul, weight_sum hs, one_mul]

private theorem reweight (s : Finset α) (β : ℝ) (H K : α → ℝ) :
    expectation s β H (fun x => Real.exp (-β * (K x - H x))) =
      partition s β K / partition s β H := by
  rw [expectation_ratio]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  rw [← Real.exp_add]
  congr 1
  ring

/-- Endpoint form of the exact exponential-average identity. -/
theorem zwanzig (hs : s.Nonempty) (β : ℝ) (H K : α → ℝ) :
    freeEnergy s β K - freeEnergy s β H = -(1 / β) *
      Real.log (expectation s β H (fun x => Real.exp (-β * (K x - H x)))) := by
  rw [reweight, Real.log_div (partition_pos hs β K).ne' (partition_pos hs β H).ne']
  unfold freeEnergy
  ring

theorem zwanzig_forward_reverse (hs : s.Nonempty) (β : ℝ) (H D : α → ℝ) :
    let K := fun x => H x + D x
    (freeEnergy s β K - freeEnergy s β H = -(1 / β) *
      Real.log (expectation s β H (fun x => Real.exp (-β * D x)))) ∧
    (freeEnergy s β H - freeEnergy s β K = -(1 / β) *
      Real.log (expectation s β K (fun x => Real.exp (β * D x)))) := by
  dsimp only
  constructor
  · simpa using zwanzig hs β H (fun x => H x + D x)
  · simpa using zwanzig hs β (fun x => H x + D x) H

theorem constant_shift (hs : s.Nonempty) (hβ : 0 < β) (H : α → ℝ) (c : ℝ) :
    freeEnergy s β (fun x => H x + c) - freeEnergy s β H = c := by
  rw [(zwanzig_forward_reverse hs β H (fun _ => c)).1, expectation_const hs, Real.log_exp]
  field_simp

theorem zero_shift (s : Finset α) (β : ℝ) (H : α → ℝ) :
    freeEnergy s β (fun x => H x + 0) - freeEnergy s β H = 0 := by simp

private theorem gibbs_upper (hs : s.Nonempty) (hβ : 0 < β) (H K : α → ℝ) :
    let D := fun x => K x - H x
    let dF := freeEnergy s β K - freeEnergy s β H
    dF ≤ expectation s β H D ∧
      (dF = expectation s β H D ↔ ∃ c, ∀ x ∈ s, D x = c) := by
  intro D dF
  let p := fun x => -β * D x
  have hpos := fun x (_ : x ∈ s) => weight_pos hs β H x
  have hmem := fun x (_ : x ∈ s) => Set.mem_univ (p x)
  have hj := strictConvexOn_exp.convexOn.map_sum_le (fun x hx => (hpos x hx).le)
    (weight_sum hs β H) hmem
  have he := strictConvexOn_exp.map_sum_eq_iff_of_pos hpos (weight_sum hs β H) hmem
  change Real.exp (expectation s β H p) ≤ expectation s β H (fun x => Real.exp (p x)) at hj
  change Real.exp (expectation s β H p) = expectation s β H (fun x => Real.exp (p x)) ↔ _ at he
  have hex : expectation s β H (fun x => Real.exp (p x)) = Real.exp (-β * dF) := by
    change _ = Real.exp (-β * (freeEnergy s β K - freeEnergy s β H))
    rw [zwanzig hs β H K]
    rw [show ∀ y : ℝ, -β * (-(1 / β) * y) = y by intro y; field_simp]
    apply Eq.symm
    apply Real.exp_log
    rw [reweight]
    exact div_pos (partition_pos hs β K) (partition_pos hs β H)
  rw [hex, Real.exp_le_exp, expectation_scale] at hj
  rw [hex, Real.exp_eq_exp, expectation_scale] at he
  refine ⟨le_of_not_gt (fun h => hj.not_gt (mul_lt_mul_of_neg_left h (neg_lt_zero.mpr hβ))), ?_⟩
  constructor
  · intro h
    obtain ⟨a, ha⟩ := hs
    refine ⟨D a, fun x hx => ?_⟩
    have hp : p x = p a := he.mp (by rw [h]) hx ha
    exact mul_left_cancel₀ (neg_ne_zero.mpr hβ.ne') hp
  · rintro ⟨c, hc⟩
    have h := he.mpr (fun {x} hx {y} hy => by simp only [p, hc x hx, hc y hy])
    exact (mul_left_cancel₀ (neg_ne_zero.mpr hβ.ne') h).symm

/-- Both variational bounds, including the equality condition for each endpoint. -/
theorem gibbs_bogoliubov (hs : s.Nonempty) (hβ : 0 < β) (H D : α → ℝ) :
    let K := fun x => H x + D x
    let dF := freeEnergy s β K - freeEnergy s β H
    expectation s β K D ≤ dF ∧ dF ≤ expectation s β H D ∧
      (expectation s β K D = dF ↔ ∃ c, ∀ x ∈ s, D x = c) ∧
      (dF = expectation s β H D ↔ ∃ c, ∀ x ∈ s, D x = c) := by
  intro K dF
  have hf := gibbs_upper hs hβ H K
  have hr := gibbs_upper hs hβ K H
  simp only [K, add_sub_cancel_left] at hf
  have hd : (fun x => H x - K x) = fun x => (-1 : ℝ) * D x := by funext x; dsimp [K]; ring
  dsimp only at hr
  rw [hd, expectation_scale] at hr
  change expectation s β K D ≤ freeEnergy s β K - freeEnergy s β H ∧ _
  refine ⟨by linarith [hr.1], hf.1, ?_, hf.2⟩
  constructor
  · intro h
    obtain ⟨c, hc⟩ := hr.2.mp (by dsimp [dF] at h; linarith)
    exact ⟨-c, fun x hx => by linarith [hc x hx]⟩
  · rintro ⟨c, hc⟩
    have h := hr.2.mpr ⟨-c, fun x hx => by dsimp [K]; rw [hc x hx]; ring⟩
    dsimp [dF]
    linarith

theorem variance_nonneg (hs : s.Nonempty) (β : ℝ) (H A : α → ℝ) :
    0 ≤ variance s β H A := by
  apply sub_nonneg.mpr
  exact (even_two.convexOn_pow (𝕜 := ℝ)).map_sum_le
    (fun x _ => (weight_pos hs β H x).le) (weight_sum hs β H) (fun x _ => Set.mem_univ (A x))

private theorem partition_hasDerivAt {P : ℝ → α → ℝ} {v : α → ℝ} {t : ℝ}
    (β : ℝ) (h : ∀ x ∈ s, HasDerivAt (fun u => P u x) (v x) t) :
    HasDerivAt (fun u => partition s β (P u)) (-β * moment s β (P t) v) t := by
  unfold partition moment
  rw [Finset.mul_sum]
  apply HasDerivAt.fun_sum
  intro x hx
  convert ((h x hx).const_mul (-β)).exp using 1
  ring

/-- Kirkwood's derivative along an arbitrary pointwise differentiable path. -/
theorem freeEnergy_path_hasDerivAt (hs : s.Nonempty) (hβ : 0 < β)
    {P : ℝ → α → ℝ} {v : α → ℝ} {t : ℝ}
    (h : ∀ x ∈ s, HasDerivAt (fun u => P u x) (v x) t) :
    HasDerivAt (fun u => freeEnergy s β (P u)) (expectation s β (P t) v) t := by
  have hd := ((partition_hasDerivAt β h).log (partition_pos hs β (P t)).ne').const_mul (-(1 / β))
  simp only [expectation_ratio, freeEnergy]
  convert hd using 1
  field_simp [hβ.ne', (partition_pos hs β (P t)).ne']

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
  (thermodynamic_integration hs hβ h hi).symm.trans (zwanzig hs β _ _)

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
  have hden := partition_hasDerivAt (s := s) β (fun x _ => coupling_hasDerivAt H D t x)
  have hnum : HasDerivAt (fun u => moment s β (P u) D)
      (-β * moment s β (P t) (fun x => D x ^ 2)) t := by
    unfold moment
    rw [Finset.mul_sum]
    apply HasDerivAt.fun_sum
    intro x _
    convert (((coupling_hasDerivAt H D t x).const_mul (-β)).exp.mul_const (D x)) using 1
    ring
  have hz := (partition_pos hs β (P t)).ne'
  change HasDerivAt (fun u => expectation s β (P u) D) (-β * variance s β (P t) D) t
  simp only [variance, expectation_ratio]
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
    unfold partition coupling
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
    norm_num [s, H, D, expectation, weight, partition, Fintype.sum_bool]
  have hvar : variance s 1 H D = 16 := by
    rw [variance, hmean]
    norm_num [s, H, D, expectation, weight, partition, Fintype.sum_bool]
  have hz : partition s 1 (coupling H D 1) < partition s 1 H := by
    norm_num [s, H, D, coupling, partition, Fintype.sum_bool]
    linarith [Real.exp_lt_one_iff.mpr (show (-8 : ℝ) < 0 by norm_num)]
  have hlog : Real.log (partition s 1 (coupling H D 1)) < Real.log (partition s 1 H) :=
    Real.log_lt_log (partition_pos Finset.univ_nonempty 1 (coupling H D 1)) hz
  rw [hmean, hvar]
  unfold freeEnergy
  linarith

end

end FormalChem.StatisticalMechanics.FreeEnergyPerturbation
