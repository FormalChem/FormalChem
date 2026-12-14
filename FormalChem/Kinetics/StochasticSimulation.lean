import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Probability.CentralLimitTheorem
import Mathlib.Probability.Distributions.Binomial
import Mathlib.Probability.Distributions.Exponential
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Chemlib.Kinetics.FirstOrderRateLaws

/-!
# Gillespie stochastic simulation and the chemical master equation

Gillespie, *Exact Stochastic Simulation of Coupled Chemical Reactions*,
J. Phys. Chem. 81 (1977), 2340–2361. Propensities are supplied as arbitrary
nonnegative channel rates `rate : S → R → ℝ` on finitely many reaction channels.
Single-step clock races and Direct-Method sampling apply to an arbitrary state
type `S`, while the multi-step renewal, chemical master equation, matrix
exponential, and empirical-endpoint theorems assume a finite state space
`[Fintype S]` (excluding unbounded birth reactions such as `∅ → A` without
state-space truncation). Reaction labels are retained even for parallel jumps
and self jumps. An inactive clock is omitted from comparisons.
-/

noncomputable section

namespace FormalChem.Kinetics.StochasticSimulation

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped BigOperators ENNReal Matrix

structure ReactionSystem (S R : Type*) where
  jump : S → R → S
  rate : S → R → ℝ
  nonneg : ∀ x r, 0 ≤ rate x r

variable {S R : Type*} [Fintype R]

def total (D : ReactionSystem S R) (x : S) := ∑ r, D.rate x r

def weight (D : ReactionSystem S R) (x : S) (r : R) := D.rate x r / total D x

theorem weights_sum (D : ReactionSystem S R) (x : S) (h : 0 < total D x) :
    ∑ r, weight D x r = 1 := by
  simp only [weight, ← Finset.sum_div]
  exact div_self h.ne'

theorem inactive_weight (D : ReactionSystem S R) (x : S) (r : R) (h : D.rate x r = 0) :
    weight D x r = 0 := by simp [weight, h]

/-- Product of all clock tails, including unit factors for disabled clocks. -/
theorem product_survival (a : R → ℝ) (t : ℝ) :
    ∏ r, Real.exp (-(a r * t)) = Real.exp (-((∑ r, a r) * t)) := by
  rw [← Real.exp_sum, Finset.sum_neg_distrib, ← Finset.sum_mul]

/-- Survival of the first firing solves the first-order loss equation. -/
theorem survival_rate_law (a : R → ℝ) :
    Chemlib.Kinetics.FirstOrderRateLaws.IsSolution (∑ r, a r) (fun t => ∏ r, Real.exp (-(a r * t))) := by
  intro t
  simp_rw [product_survival]
  convert ((hasDerivAt_id t).const_mul (-(∑ r, a r))).exp using 1 <;> simp [mul_comm, neg_mul]

theorem waiting_density (a : R → ℝ) (t : ℝ) :
    HasDerivAt (fun u => 1 - ∏ r, Real.exp (-(a r * u)))
      ((∑ r, a r) * Real.exp (-((∑ r, a r) * t))) t := by
  have h := (survival_rate_law a t).const_sub 1
  have v := Chemlib.Kinetics.FirstOrderRateLaws.integrated_rate_law (survival_rate_law a) t
  simpa [v, neg_mul] using h

theorem mean_wait (b : ℝ) (hb : 0 < b) :
    (∫ t : ℝ in Ioi 0, t * (b * Real.exp (-(b * t)))) = 1 / b := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (by norm_num) hb
  norm_num [Real.Gamma_nat_eq_factorial] at h
  calc
    _ = b * ∫ t : ℝ in Ioi 0, t * Real.exp (-(b * t)) := by
      rw [← integral_const_mul]; congr 1; ext; ring
    _ = _ := by rw [h]; field_simp

/-- A dummy coordinate for a disabled clock is sampled and ignored. -/
def clockLaw (b : ℝ) := expMeasure (if 0 < b then b else 1)

private instance (b : ℝ) : IsProbabilityMeasure (clockLaw b) := by
  apply isProbabilityMeasure_expMeasure
  split_ifs with h <;> positivity

def tailSet (b t : ℝ) : Set ℝ := if 0 < b then Ioi t else univ

private theorem tail_mass {b t : ℝ} (hb : 0 ≤ b) (ht : 0 ≤ t) :
    clockLaw b (tailSet b t) = ENNReal.ofReal (Real.exp (-(b * t))) := by
  by_cases h : 0 < b
  · have := isProbabilityMeasure_expMeasure h
    have hc := cdf_expMeasure_eq h t
    rw [cdf_eq_real, ite_eq_left ht] at hc
    have hv : (expMeasure b).real (Ioi t) = Real.exp (-(b * t)) := by
      rw [← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic, hc]; ring
    simpa [tailSet, clockLaw, h] using congrArg ENNReal.ofReal hv
  · have e : b = 0 := le_antisymm (le_of_not_gt h) hb
    simp [tailSet, e]

/-- The event that every enabled coordinate clock exceeds the deadline. -/
def noFiring (a : R → ℝ) (t : ℝ) : Set (R → ℝ) :=
  univ.pi fun r => tailSet (a r) t

theorem noFiring_probability (D : ReactionSystem S R) (x : S) {t : ℝ} (ht : 0 ≤ t) :
    Measure.pi (fun r => clockLaw (D.rate x r)) (noFiring (D.rate x) t) =
      ENNReal.ofReal (Real.exp (-(total D x * t))) := by
  rw [noFiring, Measure.pi_pi]
  simp_rw [tail_mass (D.nonneg x _) ht]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le), product_survival, total]

section Race

variable {n : ℕ}

/-- Strict winners among enabled clocks. A tie has no strict winner. -/
def winsAt (a : Fin (n + 1) → ℝ) (r : Fin (n + 1)) (B : Set ℝ) : Set (Fin (n + 1) → ℝ) :=
  {v | 0 < a r ∧ v r ∈ B ∧ ∀ j : Fin n, v (r.succAbove j) ∈ tailSet (a (r.succAbove j)) (v r)}

/-- Slice the product clock law at coordinate r. Fubini integrates its density
against the probability that every other enabled clock is still running. -/
theorem race_joint_law (D : ReactionSystem S (Fin (n + 1))) (x : S) (r : Fin (n + 1))
    {B : Set ℝ} (hB : MeasurableSet B) (h : 0 < total D x) :
    Measure.pi (fun i => clockLaw (D.rate x i)) (winsAt (D.rate x) r B) =
      ENNReal.ofReal (weight D x r) * expMeasure (total D x) B := by
  let a := D.rate x
  by_cases hr : 0 < a r
  · let C : Set (ℝ × (Fin n → ℝ)) :=
      {z | z.1 ∈ B ∧ ∀ j, z.2 j ∈ tailSet (a (r.succAbove j)) z.1}
    have hm : MeasurableSet C := by
      change MeasurableSet ((Prod.fst ⁻¹' B) ∩ {z : ℝ × (Fin n → ℝ) | ∀ j, z.2 j ∈ tailSet (a (r.succAbove j)) z.1})
      apply (hB.preimage measurable_fst).inter
      simp only [ofPred_forall]
      apply MeasurableSet.iInter
      intro j
      by_cases hj : 0 < a (r.succAbove j)
      · simpa [tailSet, hj] using measurableSet_lt measurable_fst
          ((measurable_pi_apply j).comp measurable_snd : Measurable (fun z : ℝ × (Fin n → ℝ) => z.2 j))
      · simp [tailSet, hj]
    have splitLaw := measurePreserving_piFinSuccAbove (fun i => clockLaw (a i)) r
    have he : winsAt a r B = (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) r) ⁻¹' C := by
      ext v; simp [winsAt, hr, C, Fin.removeNth]
    change Measure.pi (fun i => clockLaw (a i)) (winsAt a r B) = _
    rw [he, splitLaw.measure_preimage hm.nullMeasurableSet, Measure.prod_apply hm]
    let g := fun t => ∏ j : Fin n, clockLaw (a (r.succAbove j)) (tailSet (a (r.succAbove j)) t)
    have slice (t : ℝ) : Measure.pi (fun j : Fin n => clockLaw (a (r.succAbove j)))
        (Prod.mk t ⁻¹' C) = B.indicator g t := by
      by_cases ht : t ∈ B
      · rw [indicator_of_mem ht]
        convert Measure.pi_pi (μ := fun j : Fin n => clockLaw (a (r.succAbove j)))
          (fun j => tailSet (a (r.succAbove j)) t) using 2
        ext v; simp [C, ht]
      · simp [C, ht, indicator_of_notMem]
    simp_rw [slice]
    rw [lintegral_indicator hB]
    change (∫⁻ t in B, g t ∂clockLaw (a r)) = _
    have hc : clockLaw (a r) = volume.withDensity (exponentialPDF (a r)) := by
      simp [clockLaw, hr]; rfl
    rw [hc, setLIntegral_withDensity_eq_setLIntegral_mul_non_measurable volume (f := exponentialPDF (a r))
      (measurable_exponentialPDFReal _).ennreal_ofReal g hB
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    change _ = _ * (volume.withDensity (exponentialPDF (total D x))) B
    rw [withDensity_apply _ hB, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_congr
    intro t
    simp only [Pi.mul_apply]
    by_cases ht : 0 ≤ t
    · have tails (j : Fin n) := @tail_mass (a (r.succAbove j)) t (D.nonneg x _) ht
      simp only [g, tails, exponentialPDF_of_nonneg ht]
      rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le), product_survival,
        ← ENNReal.ofReal_mul (mul_nonneg hr.le (Real.exp_pos _).le),
        ← ENNReal.ofReal_mul (show 0 ≤ weight D x r from div_nonneg hr.le h.le)]
      congr 1
      have hs : total D x = a r + ∑ j, a (r.succAbove j) := r.sum_univ_succAbove a
      rw [mul_assoc, ← Real.exp_add, ← neg_add, ← add_mul, ← hs]
      unfold weight; field_simp [h.ne']; rfl
    · simp [exponentialPDF_of_neg (lt_of_not_ge ht)]
  · have hz : D.rate x r = 0 := le_antisymm (le_of_not_gt hr) (D.nonneg x r)
    simp [winsAt, hz, weight]

theorem winner_probability (D : ReactionSystem S (Fin (n + 1))) (x : S) (r : Fin (n + 1))
    (h : 0 < total D x) :
    Measure.pi (fun i => clockLaw (D.rate x i)) (winsAt (D.rate x) r univ) =
      ENNReal.ofReal (weight D x r) := by
  have := isProbabilityMeasure_expMeasure h
  simpa using race_joint_law D x r MeasurableSet.univ h

private theorem wins_measurable (a : Fin (n + 1) → ℝ) (r : Fin (n + 1)) {B : Set ℝ}
    (hB : MeasurableSet B) : MeasurableSet (winsAt a r B) := by
  by_cases hr : 0 < a r
  · have hj (j : Fin n) : MeasurableSet {v : Fin (n + 1) → ℝ |
        v (r.succAbove j) ∈ tailSet (a (r.succAbove j)) (v r)} := by
      by_cases h : 0 < a (r.succAbove j)
      · simpa [tailSet, h] using measurableSet_lt (measurable_pi_apply r)
          (measurable_pi_apply (r.succAbove j) : Measurable (fun v : Fin (n + 1) → ℝ => v _))
      · simp [tailSet, h]
    simp only [winsAt, hr, true_and]
    change MeasurableSet (((fun v : Fin (n + 1) → ℝ => v r) ⁻¹' B) ∩
      {v | ∀ j, v (r.succAbove j) ∈ tailSet (a (r.succAbove j)) (v r)})
    rw [Set.ofPred_forall]
    exact (hB.preimage (measurable_pi_apply r)).inter (MeasurableSet.iInter hj)
  · simp [winsAt, hr]

private theorem winner_lt {a : Fin (n + 1) → ℝ} {i j : Fin (n + 1)} {v B}
    (h : v ∈ winsAt a i B) (hj : 0 < a j) (hne : j ≠ i) : v i < v j := by
  obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hne
  simpa [hk, tailSet, hj] using h.2.2 k

private theorem winners_disjoint (a : Fin (n + 1) → ℝ) (B : Set ℝ) :
    Pairwise (fun i j => Disjoint (winsAt a i B) (winsAt a j B)) := by
  intro i j hij
  exact Set.disjoint_left.mpr fun _ hi hj =>
    (winner_lt hi hj.1 hij.symm).not_gt (winner_lt hj hi.1 hij)

/-- Choose the unique strict winner. The default value only matters on the
exceptional set (or if every rate is zero). -/
def nextChannel (a : Fin (n + 1) → ℝ) (v : Fin (n + 1) → ℝ) : Fin (n + 1) :=
  open Classical in if h : ∃ i, v ∈ winsAt a i univ then h.choose else 0

def nextTime (a : Fin (n + 1) → ℝ) (v : Fin (n + 1) → ℝ) := v (nextChannel a v)

private theorem weight_mass (D : ReactionSystem S R) (x : S) (h : 0 < total D x) :
    ∑ i, ENNReal.ofReal (weight D x i) = 1 := by
  have hw i : 0 ≤ weight D x i := div_nonneg (D.nonneg x i) h.le
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hw i), weights_sum D x h, ENNReal.ofReal_one]

private theorem winner_ae (D : ReactionSystem S (Fin (n + 1))) (x : S) (h : 0 < total D x) :
    ∀ᵐ v ∂Measure.pi (fun i => clockLaw (D.rate x i)),
      v ∈ winsAt (D.rate x) (nextChannel (D.rate x) v) univ := by
  have full : ∀ᵐ v ∂Measure.pi (fun i => clockLaw (D.rate x i)),
      v ∈ ⋃ i, winsAt (D.rate x) i univ := by
    apply (mem_ae_iff_prob_eq_one (MeasurableSet.iUnion fun i => wins_measurable _ i .univ)).mpr
    rw [measure_iUnion (winners_disjoint _ _) (fun i => wins_measurable _ i .univ), tsum_fintype]
    simp_rw [winner_probability D x _ h]
    exact weight_mass D x h
  filter_upwards [full] with v hv
  have he := mem_iUnion.mp hv
  simpa only [nextChannel, dite_eq_left he] using he.choose_spec

private theorem race_rectangle (D : ReactionSystem S (Fin (n + 1))) (x : S) (h : 0 < total D x)
    (B : Set ℝ) (hB : MeasurableSet B) (J : Set (Fin (n + 1))) :
    Measure.pi (fun i => clockLaw (D.rate x i))
      (nextTime (D.rate x) ⁻¹' B ∩ nextChannel (D.rate x) ⁻¹' J) =
    (∑ i ∈ J.toFinite.toFinset, ENNReal.ofReal (weight D x i)) * expMeasure (total D x) B := by
  classical
  let a := D.rate x
  let I := J.toFinite.toFinset
  have eqv : (nextTime a ⁻¹' B ∩ nextChannel a ⁻¹' J) =ᵐ[Measure.pi (fun i => clockLaw (a i))]
      ⋃ i ∈ I, winsAt a i B := by
    filter_upwards [winner_ae D x h] with v hv
    simp only [mem_inter_iff, mem_preimage, mem_iUnion, exists_prop]
    constructor
    · rintro ⟨ht, hj⟩
      exact ⟨_, by simpa [I] using hj, hv.1, ht, hv.2.2⟩
    · rintro ⟨i, hi, hw⟩
      have eqi : i = nextChannel a v := by
        by_contra hn
        exact (winner_lt hw hv.1 (Ne.symm hn)).not_gt (winner_lt hv hw.1 hn)
      subst i
      exact ⟨hw.2.1, by simpa [I] using hi⟩
  rw [measure_congr eqv, measure_biUnion_finset
    (fun i _ j _ hij => winners_disjoint a B hij) (fun i _ => wins_measurable a i hB),
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => race_joint_law D x i hB h

theorem race_independent (D : ReactionSystem S (Fin (n + 1))) (x : S) (h : 0 < total D x) :
    IndepFun (nextTime (D.rate x)) (nextChannel (D.rate x))
      (Measure.pi (fun i => clockLaw (D.rate x i))) := by
  classical
  have := isProbabilityMeasure_expMeasure h
  apply indepFun_iff_measure_inter_preimage_eq_mul.mpr
  intro B J hB _
  have times := race_rectangle D x h B hB univ
  have labels := race_rectangle D x h univ .univ J
  simp [weight_mass D x h] at times
  simp only [preimage_univ, univ_inter, measure_univ, mul_one] at labels
  rw [race_rectangle D x h B hB J, times, labels, mul_comm]

theorem nextTime_law (D : ReactionSystem S (Fin (n + 1))) (x : S) (h : 0 < total D x)
    {B : Set ℝ} (hB : MeasurableSet B) :
    Measure.pi (fun i => clockLaw (D.rate x i)) (nextTime (D.rate x) ⁻¹' B) =
      expMeasure (total D x) B := by
  simpa [weight_mass D x h] using race_rectangle D x h B hB univ

/-- Almost surely the winning enabled clock realizes the minimum. -/
theorem nextTime_is_minimum (D : ReactionSystem S (Fin (n + 1))) (x : S) (h : 0 < total D x) :
    ∀ᵐ v ∂Measure.pi (fun i => clockLaw (D.rate x i)),
      IsLeast (v '' {i | 0 < D.rate x i}) (nextTime (D.rate x) v) := by
  filter_upwards [winner_ae D x h] with v hv
  refine ⟨⟨_, hv.1, rfl⟩, ?_⟩
  rintro _ ⟨j, hj, rfl⟩
  by_cases he : j = nextChannel (D.rate x) v
  · rw [he]; exact le_refl _
  · exact (winner_lt hv hj he).le

theorem joint_density_factorization (D : ReactionSystem S R) (x : S) (r : R)
    (h : 0 < total D x) (t : ℝ) :
    D.rate x r * Real.exp (-(total D x * t)) =
      (total D x * Real.exp (-(total D x * t))) * weight D x r := by
  unfold weight; field_simp

/-- Integrating the reaction density over an arbitrary nonnegative Borel time set. -/
theorem race_joint_density (D : ReactionSystem S (Fin (n + 1))) (x : S) (r : Fin (n + 1))
    (h : 0 < total D x) {B : Set ℝ} (hB : MeasurableSet B) (hpos : B ⊆ Ici 0) :
    Measure.pi (fun i => clockLaw (D.rate x i)) (winsAt (D.rate x) r B) =
      ∫⁻ t in B, ENNReal.ofReal (D.rate x r * Real.exp (-(total D x * t))) := by
  rw [race_joint_law D x r hB h]
  change _ * volume.withDensity (exponentialPDF (total D x)) B = _
  rw [withDensity_apply _ hB, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply setLIntegral_congr_fun hB
  intro t ht
  dsimp only
  rw [exponentialPDF_of_nonneg (show 0 ≤ t from hpos ht), joint_density_factorization D x r h,
    mul_comm _ (weight D x r), ENNReal.ofReal_mul (show 0 ≤ weight D x r from
      div_nonneg (D.nonneg x r) h.le)]

theorem exponential_mean {b : ℝ} (hb : 0 < b) : (∫ t, t ∂expMeasure b) = 1 / b := by
  change (∫ t : ℝ, t ∂volume.withDensity (exponentialPDF b)) = _
  rw [integral_withDensity_eq_integral_toReal_smul (f := exponentialPDF b)
    (measurable_exponentialPDFReal _).ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  rw [← mean_wait b hb, ← integral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  filter_upwards with t
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have nh : t ∉ Ioi (0:ℝ) := not_lt.mpr ht.le
    simp [exponentialPDF_of_neg ht, nh]
  · simp
  · rw [indicator_of_mem (show t ∈ Ioi 0 from ht), exponentialPDF_of_nonneg ht.le,
      ENNReal.toReal_ofReal (mul_nonneg hb.le (Real.exp_pos _).le), smul_eq_mul, mul_comm]

/-- The expected minimum enabled clock time under the independent product law. -/
theorem nextTime_mean (D : ReactionSystem S (Fin (n + 1))) (x : S) (h : 0 < total D x) :
    (∫ v, nextTime (D.rate x) v ∂Measure.pi (fun i => clockLaw (D.rate x i))) = 1 / total D x := by
  let a := D.rate x
  let μ := Measure.pi (fun i => clockLaw (a i))
  let τ := nextTime a
  have hm : AEMeasurable τ μ := by
    let piece := fun i => (winsAt a i univ).indicator (fun v => v i)
    have meas i : Measurable (piece i) := (measurable_pi_apply i).indicator (wins_measurable _ _ .univ)
    refine (Finset.measurable_fun_sum Finset.univ (fun i _ => meas i)).aemeasurable.congr ?_
    filter_upwards [winner_ae D x h] with v hv
    rw [Finset.sum_eq_single (nextChannel a v)]
    · exact indicator_of_mem hv _
    · intro j _ hne
      exact indicator_of_notMem (fun hj => Set.disjoint_left.mp (winners_disjoint a univ hne) hj hv) _
    · simp
  have law : μ.map τ = expMeasure (total D x) := by
    ext B hB
    rw [Measure.map_apply_of_aemeasurable hm hB]
    exact nextTime_law D x h hB
  change (∫ v, id (τ v) ∂μ) = _
  rw [← integral_map hm measurable_id.aestronglyMeasurable, law]
  exact exponential_mean h

end Race

section Direct

variable {n : ℕ}

def channelBin (D : ReactionSystem S (Fin n)) (x : S) (r : Fin n) : Set ℝ :=
  Ico (∑ j ∈ Finset.Iio r, weight D x j) (∑ j ∈ Finset.Iic r, weight D x j)

theorem uniform_channel (D : ReactionSystem S (Fin n)) (x : S) (r : Fin n) (h : 0 < total D x) :
    volume.restrict (Ico 0 1) (channelBin D x r) = ENNReal.ofReal (weight D x r) := by
  have hw (j) : 0 ≤ weight D x j := div_nonneg (D.nonneg x j) h.le
  have hb : channelBin D x r ⊆ Ico 0 1 := by
    intro u hu
    exact ⟨(Finset.sum_nonneg fun j _ => hw j).trans hu.1,
      hu.2.trans_le ((Finset.sum_le_univ_sum_of_nonneg hw).trans_eq (weights_sum D x h))⟩
  rw [Measure.restrict_apply (show MeasurableSet (channelBin D x r) from measurableSet_Ico), inter_eq_left.mpr hb, channelBin,
    Real.volume_Ico, Finset.Iic_eq_cons_Iio, Finset.sum_cons, add_sub_cancel_right]

theorem uniform_wait {b t : ℝ} (hb : 0 < b) (ht : 0 ≤ t) :
    volume.restrict (Ioo 0 1) {u : ℝ | t < -Real.log u / b} =
      ENNReal.ofReal (Real.exp (-(b * t))) := by
  have he : Real.exp (-(b * t)) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hb.le ht))
  rw [Measure.restrict_apply (measurableSet_lt measurable_const (by fun_prop))]
  have hs : {u : ℝ | t < -Real.log u / b} ∩ Ioo 0 1 = Ioo 0 (Real.exp (-(b * t))) := by
    ext u
    constructor
    · rintro ⟨hd, hu, _⟩
      change t < -Real.log u / b at hd
      exact ⟨hu, (Real.log_lt_iff_lt_exp hu).1 (by nlinarith [(lt_div_iff₀ hb).1 hd])⟩
    · rintro ⟨hu, he'⟩
      change t < -Real.log u / b ∧ _
      exact ⟨(lt_div_iff₀ hb).2 (by nlinarith [(Real.log_lt_iff_lt_exp hu).2 he']),
        hu, he'.trans_le he⟩
  rw [hs, Real.volume_Ioo, sub_zero]

/-- Joint sampling on the unit square, using independent uniform coordinates. -/
theorem direct_method_rectangle (D : ReactionSystem S (Fin n)) (x : S) (r : Fin n)
    {t : ℝ} (ht : 0 ≤ t) (h : 0 < total D x) :
    ((volume.restrict (Ioo (0:ℝ) 1)).prod (volume.restrict (Ico (0:ℝ) 1)))
        ({u : ℝ | t < -Real.log u / total D x} ×ˢ channelBin D x r) =
      ENNReal.ofReal (Real.exp (-(total D x * t))) * ENNReal.ofReal (weight D x r) := by
  rw [Measure.prod_prod, uniform_wait h ht, uniform_channel D x r h]

/-- The cumulative intervals partition the unit interval even if some channels
have zero width. At a shared endpoint the interval on its right is used. -/
theorem channelBin_unique (D : ReactionSystem S (Fin (n + 1))) (x : S) (h : 0 < total D x)
    {u : ℝ} (hu : u ∈ Ico 0 1) : ∃! r, u ∈ channelBin D x r := by
  classical
  let w := weight D x
  let hi := fun r => ∑ j ∈ Finset.Iic r, w j
  let A := Finset.univ.filter fun r => u < hi r
  have htop : hi (Fin.last n) = 1 := by simpa [hi, w, ← Fin.top_eq_last] using weights_sum D x h
  have hA : A.Nonempty := ⟨Fin.last n, Finset.mem_filter.mpr ⟨Finset.mem_univ _, htop ▸ hu.2⟩⟩
  let r := A.min' hA
  have hr := (Finset.mem_filter.mp (A.min'_mem hA)).2
  have hlo : (∑ j ∈ Finset.Iio r, w j) ≤ u := by
    by_cases hl : (Finset.Iio r).Nonempty
    · let k := (Finset.Iio r).max' hl
      have hk : k < r := Finset.mem_Iio.mp (Finset.max'_mem _ hl)
      have sets : Finset.Iic k = Finset.Iio r := by
        ext j; simp only [Finset.mem_Iic, Finset.mem_Iio]
        exact ⟨fun hj => hj.trans_lt hk, fun hj => Finset.le_max' _ _ (Finset.mem_Iio.mpr hj)⟩
      rw [← sets]
      exact le_of_not_gt fun hlt => hk.not_ge (A.min'_le k (Finset.mem_filter.mpr ⟨by simp, hlt⟩))
    · simpa [Finset.not_nonempty_iff_eq_empty.mp hl] using hu.1
  have gap {i j : Fin (n + 1)} (hij : i < j) :
      hi i ≤ ∑ k ∈ Finset.Iio j, w k :=
    Finset.sum_le_sum_of_subset_of_nonneg (fun _ hk =>
      Finset.mem_Iio.mpr ((Finset.mem_Iic.mp hk).trans_lt hij))
      (fun k _ _ => div_nonneg (D.nonneg x k) h.le)
  refine ⟨r, ⟨hlo, hr⟩, ?_⟩
  intro j hj
  rcases lt_trichotomy j r with hlt | heq | hgt
  · exact False.elim (hj.2.not_ge ((gap hlt).trans hlo))
  · exact heq
  · exact False.elim (hr.not_ge ((gap hgt).trans hj.1))

/-- Inverse transform of the Lebesgue uniform probability on the open unit interval. -/
theorem inverse_wait_law {b : ℝ} (hb : 0 < b) :
    MeasurePreserving (fun u => -Real.log u / b) (volume.restrict (Ioo 0 1)) (expMeasure b) := by
  let U := volume.restrict (Ioo (0:ℝ) 1)
  let f := fun u => -Real.log u / b
  have mf : Measurable f := by dsimp [f]; fun_prop
  have : IsProbabilityMeasure U := ⟨by simp [U, Real.volume_Ioo]⟩
  have : IsProbabilityMeasure (U.map f) := inferInstance
  have := isProbabilityMeasure_expMeasure hb
  have posTail (t : ℝ) (ht : 0 ≤ t) :
      U.map f (Ioi t) = ENNReal.ofReal (Real.exp (-(b * t))) := by
    rw [Measure.map_apply mf measurableSet_Ioi]
    exact uniform_wait hb ht
  have expTail (t : ℝ) (ht : 0 ≤ t) :
      expMeasure b (Ioi t) = ENNReal.ofReal (Real.exp (-(b * t))) := by
    simpa [tailSet, clockLaw, hb] using tail_mass hb.le ht
  refine ⟨mf, Measure.ext_of_Iic (U.map f) (expMeasure b) fun t => ?_⟩
  rw [← compl_Ioi, prob_compl_eq_one_sub measurableSet_Ioi, prob_compl_eq_one_sub measurableSet_Ioi]
  congr 1
  rcases le_or_gt 0 t with ht | ht
  · rw [posTail _ ht, expTail _ ht]
  · have full (m : Measure ℝ) [IsProbabilityMeasure m] (hm : m (Ioi 0) = 1) : m (Ioi t) = 1 :=
      le_antisymm prob_le_one (hm ▸ measure_mono (Ioi_subset_Ioi ht.le))
    rw [full _ (by simpa using posTail 0 le_rfl), full _ (by simpa using expTail 0 le_rfl)]

/-- For any independent uniform inputs, every Borel time set and every selected
channel have exactly the same probability as in the race of enabled clocks. -/
theorem direct_eq_race {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {U V : Ω → ℝ} (hU : MeasurePreserving U μ (volume.restrict (Ioo 0 1)))
    (hV : MeasurePreserving V μ (volume.restrict (Ioo 0 1))) (hi : IndepFun U V μ)
    (D : ReactionSystem S (Fin (n + 1))) (x : S) (h : 0 < total D x) (r : Fin (n + 1))
    {B : Set ℝ} (hB : MeasurableSet B) :
    μ ({ω | -Real.log (U ω) / total D x ∈ B} ∩ V ⁻¹' channelBin D x r) =
      Measure.pi (fun i => clockLaw (D.rate x i)) (winsAt (D.rate x) r B) := by
  let f := fun u : ℝ => -Real.log u / total D x
  have m : Measurable f := by dsimp [f]; fun_prop
  have bin : MeasurableSet (channelBin D x r) := measurableSet_Ico
  change μ (U ⁻¹' (f ⁻¹' B) ∩ V ⁻¹' channelBin D x r) = _
  rw [hi.measure_inter_preimage_eq_mul _ _ (hB.preimage m) bin,
    hU.measure_preimage (hB.preimage m).nullMeasurableSet,
    hV.measure_preimage bin.nullMeasurableSet,
    (inverse_wait_law h).measure_preimage hB.nullMeasurableSet,
    restrict_Ioo_eq_restrict_Ico, uniform_channel D x r h, race_joint_law D x r hB h, mul_comm]

end Direct

section Dynamics

variable [Fintype S] [DecidableEq S]

/-- Incoming channel sum minus total firing rate on the diagonal. The two
contributions of a self jump cancel. Rows index the pre-jump state. -/
def generator (D : ReactionSystem S R) : Matrix S S ℝ := fun x y =>
  (∑ r, if D.jump x r = y then D.rate x r else 0) - if x = y then total D x else 0

omit [Fintype S] in
theorem generator_off_diagonal (D : ReactionSystem S R) {x y : S} (h : x ≠ y) :
    generator D x y = ∑ r, if D.jump x r = y then D.rate x r else 0 := by simp [generator, h]

theorem generator_row_sum (D : ReactionSystem S R) (x : S) : ∑ y, generator D x y = 0 := by
  simp only [generator, Finset.sum_sub_distrib]
  rw [Finset.sum_comm]; simp [total]

theorem generator_diagonal (D : ReactionSystem S R) (x : S) :
    generator D x x = -∑ y ∈ Finset.univ.erase x, generator D x y := by
  have := Finset.sum_erase_add Finset.univ (generator D x) (Finset.mem_univ x)
  linarith [generator_row_sum D x]

def gain (D : ReactionSystem S R) (P : Matrix S S ℝ) (x y : S) :=
  ∑ r, D.rate x r * P (D.jump x r) y

private theorem generator_action (D : ReactionSystem S R) (P : Matrix S S ℝ) (x y : S) :
    (generator D * P) x y = gain D P x y - total D x * P x y := by
  simp only [Matrix.mul_apply, generator, sub_mul, Finset.sum_sub_distrib,
    Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp [gain]

/-- Transition probabilities with rows indexed by their starting state. -/
def transition (D : ReactionSystem S R) (t : ℝ) : Matrix S S ℝ :=
  NormedSpace.exp (t • generator D)

/-- First-jump decomposition, using the unnormalized joint time/channel density.
At a trap all terms under the integral vanish. -/
def FirstJump (D : ReactionSystem S R) (P : ℝ → Matrix S S ℝ) : Prop :=
  ∀ t, 0 ≤ t → ∀ x y, P t x y = Real.exp (-(total D x * t)) * (1 : Matrix S S ℝ) x y +
    ∫ s in 0..t, Real.exp (-(total D x * s)) * gain D (P (t - s)) x y

omit [Fintype S] in
/-- The normalized jump-chain form of the renewal equation, including traps. -/
theorem firstJump_normalized (D : ReactionSystem S R) (P : ℝ → Matrix S S ℝ)
    (hp : FirstJump D P) {t : ℝ} (ht : 0 ≤ t) (x y : S) :
    P t x y = Real.exp (-(total D x * t)) * (1 : Matrix S S ℝ) x y +
      ∫ s in 0..t, (total D x * Real.exp (-(total D x * s))) *
        ∑ r, weight D x r * P (t - s) (D.jump x r) y := by
  rw [hp t ht x y]
  congr 1
  apply intervalIntegral.integral_congr
  intro s _
  simp only [gain, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  have hle : D.rate x r ≤ total D x :=
    Finset.single_le_sum (fun j _ => D.nonneg x j) (Finset.mem_univ r)
  by_cases hb : 0 < total D x
  · linear_combination P (t - s) (D.jump x r) y * joint_density_factorization D x r hb s
  · have hz := le_antisymm (hle.trans (le_of_not_gt hb)) (D.nonneg x r)
    simp [weight, hz]

private theorem integral_delay (b t : ℝ) (g : ℝ → ℝ) :
    (∫ s in 0..t, Real.exp (-(b * s)) * g (t - s)) =
      Real.exp (-(b * t)) * ∫ v in 0..t, Real.exp (b * v) * g v := by
  rw [← intervalIntegral.integral_const_mul]
  let f := fun v => Real.exp (-(b * t)) * (Real.exp (b * v) * g v)
  calc
    _ = ∫ s in 0..t, f (t - s) := by
      apply intervalIntegral.integral_congr
      intro s _
      simp only [f, ← mul_assoc, ← Real.exp_add]; ring_nf
    _ = _ := by simpa only [sub_self, sub_zero] using intervalIntegral.integral_comp_sub_left (a := 0) (b := t) f t

private theorem exp_slope (b t : ℝ) :
    HasDerivAt (fun s => Real.exp (b * s)) (b * Real.exp (b * t)) t := by
  simpa [mul_comm] using ((hasDerivAt_id t).const_mul b).exp

/-- Scalar variation of constants on physical time, including the right derivative at zero. -/
private theorem delay_iff {b c : ℝ} {f g : ℝ → ℝ} (hf : ContinuousOn f (Ici 0))
    (hg : ContinuousOn g (Ici 0)) :
    (∀ t, 0 ≤ t → f t = Real.exp (-(b * t)) * c + ∫ s in 0..t, Real.exp (-(b * s)) * g (t - s)) ↔
    f 0 = c ∧ ∀ t, 0 ≤ t → HasDerivWithinAt f (g t - b * f t) (Ici 0) t := by
  let G := fun s : ℝ => Real.exp (b * s) * g (max s 0)
  have hG : Continuous G := (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
    (hg.comp_continuous (continuous_id.max continuous_const) (fun x => (le_max_right x 0 : 0 ≤ max x 0)))
  have eqI (t : ℝ) (ht : 0 ≤ t) : (∫ s in 0..t, Real.exp (b * s) * g s) = ∫ s in 0..t, G s := by
    apply intervalIntegral.integral_congr
    intro s hs
    simp [G, max_eq_left ((uIcc_of_le ht ▸ hs : s ∈ Icc 0 t).1)]
  have di (t : ℝ) := intervalIntegral.integral_hasDerivAt_right (a := 0)
    (hG.intervalIntegrable 0 t) hG.aestronglyMeasurable.stronglyMeasurableAtFilter hG.continuousAt
  have form (t : ℝ) (ht : 0 ≤ t) :
    Real.exp (-(b * t)) * c + (∫ s in 0..t, Real.exp (-(b * s)) * g (t - s))
        = Real.exp (-(b * t)) * (c + ∫ s in 0..t, G s) := by rw [integral_delay, eqI t ht, mul_add]
  conv_lhs => intro t ht; rw [form t ht]
  constructor
  · intro h
    refine ⟨by simpa using h 0 le_rfl, ?_⟩
    intro t ht
    have d := ((exp_slope (-b) t).fun_mul ((di t).const_add c)).hasDerivWithinAt (s := Ici 0)
    apply (d.congr (fun u hu => by simpa [neg_mul] using h u hu)
      (by simpa [neg_mul] using h t ht)).congr_deriv
    rw [h t ht]
    simp only [G, max_eq_left ht, neg_mul, mul_add]
    have e : Real.exp (-(b * t)) * Real.exp (b * t) = 1 := by rw [← Real.exp_add]; simp
    linear_combination g t * e
  · rintro ⟨h₀, hd⟩ t ht
    have de (u : ℝ) (hu : 0 ≤ u) :
        HasDerivWithinAt (fun s => Real.exp (b * s) * f s) (G u) (Ici 0) u := by
      apply ((exp_slope b u).hasDerivWithinAt.fun_mul (hd u hu)).congr_deriv
      simp only [G, max_eq_left hu]; ring
    have hi := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht
      (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hf).mono
        (fun _ hu => hu.1))
      (fun u hu => (de u hu.1.le).mono (fun v hv => hu.1.le.trans hv.le))
      (hG.intervalIntegrable 0 t)
    change (∫ s in 0..t, G s) = Real.exp (b * t) * f t - Real.exp (b * 0) * f 0 at hi
    simp only [mul_zero, Real.exp_zero, one_mul, h₀] at hi
    rw [hi, add_sub_cancel, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

private theorem backward_iff (D : ReactionSystem S R) (P : ℝ → Matrix S S ℝ)
    (hc : ContinuousOn P (Ici 0)) :
    FirstJump D P ↔ P 0 = 1 ∧ ∀ t, 0 ≤ t →
      HasDerivWithinAt P (generator D * P t) (Ici 0) t := by
  have hcoord x y : ContinuousOn (fun t => P t x y) (Ici 0) :=
    (continuous_apply y).comp_continuousOn ((continuous_apply x).comp_continuousOn hc)
  have hgain x y : ContinuousOn (fun t => gain D (P t) x y) (Ici 0) :=
    continuousOn_finsetSum _ fun r _ => continuousOn_const.mul (hcoord (D.jump x r) y)
  have eqv x y := @delay_iff (total D x) ((1 : Matrix S S ℝ) x y) _ _
    (hcoord x y) (hgain x y)
  constructor
  · intro h
    have e x y := (eqv x y).mp (fun t ht => h t ht x y)
    refine ⟨Matrix.ext fun x y => (e x y).1, fun t ht => ?_⟩
    apply hasDerivWithinAt_pi.mpr
    intro x
    apply hasDerivWithinAt_pi.mpr
    intro y
    simpa only [generator_action] using (e x y).2 t ht
  · rintro ⟨hi, hd⟩ t ht x y
    apply (eqv x y).mpr _ t ht
    refine ⟨by rw [hi], fun s hs => ?_⟩
    simpa only [← generator_action] using
      (hasDerivWithinAt_pi.mp (hasDerivWithinAt_pi.mp (hd s hs) x) y)

open scoped Matrix.Norms.Operator

private theorem linear_unique {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] E) {f g : ℝ → E} (hf : ∀ t, 0 ≤ t → HasDerivWithinAt f (L (f t)) (Ici 0) t)
    (hg : ∀ t, 0 ≤ t → HasDerivWithinAt g (L (g t)) (Ici 0) t) (hi : f 0 = g 0) :
    EqOn f g (Ici 0) := by
  intro t ht
  apply ODE_solution_unique (v := fun _ => L) (fun _ => L.lipschitzWith)
    (fun u hu => (hf u hu.1).continuousWithinAt.mono Icc_subset_Ici_self)
    (fun u hu => (hf u hu.1).mono (Ici_subset_Ici.mpr hu.1))
    (fun u hu => (hg u hu.1).continuousWithinAt.mono Icc_subset_Ici_self)
    (fun u hu => (hg u hu.1).mono (Ici_subset_Ici.mpr hu.1)) hi
  exact ⟨ht, le_rfl⟩

theorem firstJump_iff_transition (D : ReactionSystem S R) (P : ℝ → Matrix S S ℝ)
    (hc : ContinuousOn P (Ici 0)) :
    FirstJump D P ↔ EqOn P (transition D) (Ici 0) := by
  rw [backward_iff D P hc]
  have hd (t : ℝ) : HasDerivAt (transition D) (generator D * transition D t) t :=
    hasDerivAt_exp_smul_const' _ _
  have hi : transition D 0 = 1 := by simp [transition]
  constructor
  · rintro ⟨h₀, hp⟩
    exact linear_unique (LinearMap.mulLeft ℝ (generator D)).toContinuousLinearMap hp
      (fun t _ => (hd t).hasDerivWithinAt) (h₀.trans hi.symm)
  · intro h
    refine ⟨(h (show 0 ∈ Ici (0:ℝ) from le_refl (0:ℝ))).trans hi, fun t ht => ?_⟩
    rw [h ht]
    exact (hd t).hasDerivWithinAt.congr (fun _ hu => h hu) (h ht)

theorem firstJump_iff_forward (D : ReactionSystem S R) (P : ℝ → Matrix S S ℝ)
    (hc : ContinuousOn P (Ici 0)) :
    FirstJump D P ↔ P 0 = 1 ∧ ∀ t, 0 ≤ t →
      HasDerivWithinAt P (P t * generator D) (Ici 0) t := by
  rw [firstJump_iff_transition D P hc]
  have hd (t : ℝ) : HasDerivAt (transition D) (transition D t * generator D) t :=
    hasDerivAt_exp_smul_const _ _
  have hi : transition D 0 = 1 := by simp [transition]
  constructor
  · intro h
    refine ⟨(h (show 0 ∈ Ici (0:ℝ) from le_refl (0:ℝ))).trans hi, fun t ht => ?_⟩
    rw [h ht]
    exact (hd t).hasDerivWithinAt.congr (fun _ hu => h hu) (h ht)
  · rintro ⟨h₀, hp⟩
    exact linear_unique (LinearMap.mulRight ℝ (generator D)).toContinuousLinearMap hp
      (fun t _ => (hd t).hasDerivWithinAt) (h₀.trans hi.symm)

/-- Forward solution for an arbitrary initial population law in column convention. -/
def cme (D : ReactionSystem S R) (p₀ : S → ℝ) (t : ℝ) :=
  NormedSpace.exp (t • (generator D)ᵀ) *ᵥ p₀

theorem cme_derivative (D : ReactionSystem S R) (p₀ : S → ℝ) (t : ℝ) :
    HasDerivAt (cme D p₀) ((generator D)ᵀ *ᵥ cme D p₀ t) t := by
  let L := ((Matrix.mulVecBilin ℝ ℝ (m := S) (n := S) (A := ℝ)).flip p₀).toContinuousLinearMap
  rw [cme, Matrix.mulVec_mulVec]
  exact L.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_const' (generator D)ᵀ t)

theorem cme_unique (D : ReactionSystem S R) {p : ℝ → S → ℝ}
    (hd : ∀ t, 0 ≤ t → HasDerivWithinAt p ((generator D)ᵀ *ᵥ p t) (Ici 0) t) :
    EqOn p (cme D (p 0)) (Ici 0) :=
  linear_unique (generator D)ᵀ.mulVecLin.toContinuousLinearMap hd
    (fun t _ => (cme_derivative D _ t).hasDerivWithinAt) (by simp [cme])

theorem cme_from_state (D : ReactionSystem S R) (x y : S) (t : ℝ) :
    cme D (Pi.single x 1) t y = transition D t x y := by
  simp [cme, transition, ← Matrix.transpose_smul, Matrix.exp_transpose]

/-- One more allowed reaction before the observation time. Conditioning on its
label and time integrates the joint density established by `race_joint_law`. -/
def renewStep (D : ReactionSystem S R) (P : ℝ → Matrix S S ℝ) (t : ℝ) : Matrix S S ℝ :=
  fun x y => Real.exp (-(total D x * t)) * (1 : Matrix S S ℝ) x y +
    ∫ s in 0..t, Real.exp (-(total D x * s)) * gain D (P (t - s)) x y

omit [Fintype S] [DecidableEq S] in
/-- Conditioning an actual pair of uniform draws on a channel and a firing
before the deadline gives the corresponding term of the renewal integral. -/
private theorem sampled_continuation {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {U V : Ω → ℝ} (hU : MeasurePreserving U μ (volume.restrict (Ioo 0 1)))
    (hV : MeasurePreserving V μ (volume.restrict (Ioo 0 1))) (hi : IndepFun U V μ)
    {n : ℕ} (D : ReactionSystem S (Fin (n + 1))) (x : S) (h : 0 < total D x) (r : Fin (n + 1))
    {t : ℝ} (ht : 0 ≤ t) (f : ℝ → ℝ) (hf : Measurable f) :
    let τ := fun ω => -Real.log (U ω) / total D x
    (∫ ω in τ ⁻¹' Ioc 0 t ∩ V ⁻¹' channelBin D x r, f (τ ω) ∂μ) =
      ∫ s in 0..t, (D.rate x r * Real.exp (-(total D x * s))) * f s := by
  let τ := fun ω => -Real.log (U ω) / total D x
  let E := τ ⁻¹' Ioc 0 t ∩ V ⁻¹' channelBin D x r
  let d := fun s => ENNReal.ofReal (D.rate x r * Real.exp (-(total D x * s)))
  have mτ : Measurable τ := (Real.measurable_log.comp hU.measurable).neg.div_const _
  have md : Measurable d := by dsimp [d]; fun_prop
  have law : (μ.restrict E).map τ = (volume.restrict (Ioc 0 t)).withDensity d := by
    ext B hB
    rw [Measure.map_apply mτ hB, Measure.restrict_apply (hB.preimage mτ),
      withDensity_apply _ hB, Measure.restrict_restrict hB]
    have eqv : τ ⁻¹' B ∩ E = τ ⁻¹' (B ∩ Ioc 0 t) ∩ V ⁻¹' channelBin D x r := by
      ext; simp [E, and_assoc]
    rw [eqv]
    exact (direct_eq_race hU hV hi D x h r (hB.inter measurableSet_Ioc)).trans
      (race_joint_density D x r h (hB.inter measurableSet_Ioc) fun _ hs => hs.2.1.le)
  change (∫ ω, f (τ ω) ∂μ.restrict E) = _
  rw [← integral_map mτ.aemeasurable hf.aestronglyMeasurable, law,
    integral_withDensity_eq_integral_toReal_smul md (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    intervalIntegral.integral_of_le ht]
  apply integral_congr_ae
  filter_upwards with s
  simp [d, ENNReal.toReal_ofReal (mul_nonneg (D.nonneg x r) (Real.exp_pos _).le)]

omit [Fintype S] in
/-- A direct-method step applied to a continuation kernel adds the probability
of no firing to the expected continuation at the sampled state and residual time. -/
theorem renewStep_uniform_draws {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {U V : Ω → ℝ} (hU : MeasurePreserving U μ (volume.restrict (Ioo 0 1)))
    (hV : MeasurePreserving V μ (volume.restrict (Ioo 0 1))) (hi : IndepFun U V μ)
    {n : ℕ} (D : ReactionSystem S (Fin (n + 1))) (x y : S) (h : 0 < total D x)
    (P : ℝ → Matrix S S ℝ) (hc : Continuous P) {t : ℝ} (ht : 0 ≤ t) :
    let τ := fun ω => -Real.log (U ω) / total D x
    renewStep D P t x y = μ.real (τ ⁻¹' Ioi t) * (1 : Matrix S S ℝ) x y +
      ∑ r, ∫ ω in τ ⁻¹' Ioc 0 t ∩ V ⁻¹' channelBin D x r, P (t - τ ω) (D.jump x r) y ∂μ := by
  dsimp only
  have mw : MeasurableSet {u : ℝ | t < -Real.log u / total D x} :=
    measurableSet_lt measurable_const (by fun_prop)
  have tail := (hU.measure_preimage mw.nullMeasurableSet).trans (uniform_wait h ht)
  change renewStep D P t x y = (μ (U ⁻¹' {u : ℝ | t < -Real.log u / total D x})).toReal * _ + _
  rw [renewStep, tail, ENNReal.toReal_ofReal (Real.exp_pos _).le]
  congr 1
  have f (r : Fin (n + 1)) : Continuous (fun s : ℝ => P (t - s) (D.jump x r) y) :=
    ((continuous_apply y).comp ((continuous_apply (D.jump x r)).comp hc)).comp
      (continuous_const.sub continuous_id)
  have summand (r : Fin (n + 1)) := sampled_continuation hU hV hi D x h r ht _ (f r).measurable
  simp_rw [summand]
  have integrable (r : Fin (n + 1)) : IntervalIntegrable (fun s =>
      D.rate x r * Real.exp (-(total D x * s)) * P (t - s) (D.jump x r) y) volume 0 t :=
    ((continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg)).mul
      (f r)).intervalIntegrable ..
  rw [← intervalIntegral.integral_finsetSum (fun i _ => integrable i)]
  apply intervalIntegral.integral_congr
  intro s _
  simp only [gain, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  ring

/-- Cumulative mass of finite reaction histories ending at y with strictly
fewer than k firings. Zero permitted histories gives the zero kernel. -/
def finiteHistories (D : ReactionSystem S R) : ℕ → ℝ → Matrix S S ℝ
  | 0 => fun _ => 0
  | k + 1 => renewStep D (finiteHistories D k)

omit [Fintype S] [DecidableEq S] in
private theorem continuous_gain (D : ReactionSystem S R) {P : ℝ → Matrix S S ℝ}
    (hc : Continuous P) (x y : S) : Continuous (fun t => gain D (P t) x y) :=
  continuous_finsetSum _ fun r _ => continuous_const.mul
    ((continuous_apply y).comp ((continuous_apply (D.jump x r)).comp hc))

omit [Fintype S] in
private theorem continuous_histories (D : ReactionSystem S R) (k : ℕ) :
    Continuous (finiteHistories D k) := by
  induction k with
  | zero => exact continuous_const
  | succ k ih =>
    apply continuous_pi
    intro x
    apply continuous_pi
    intro y
    change Continuous (fun t => Real.exp (-(total D x * t)) * (1 : Matrix S S ℝ) x y +
      ∫ s in 0..t, Real.exp (-(total D x * s)) * gain D (finiteHistories D k (t - s)) x y)
    have replace (t : ℝ) := integral_delay (total D x) t (fun v => gain D (finiteHistories D k v) x y)
    conv => arg 1; intro t; rw [replace t]
    have hg := continuous_gain D ih x y
    have hc : Continuous (fun t => Real.exp (total D x * t) * gain D (finiteHistories D k t) x y) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hg
    have hi := (intervalIntegral.differentiable_integral_of_continuous (a := 0) hc).continuous
    exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).mul continuous_const).add
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).mul hi)

private theorem continuous_transition (D : ReactionSystem S R) : Continuous (transition D) :=
  continuous_iff_continuousAt.mpr fun t => (hasDerivAt_exp_smul_const (generator D) t).continuousAt

theorem transition_firstJump (D : ReactionSystem S R) : FirstJump D (transition D) :=
  (firstJump_iff_transition D _ (continuous_transition D).continuousOn).mpr fun _ _ => rfl

private theorem jump_mass (b t : ℝ) :
    (∫ s in 0..t, b * Real.exp (-(b * s))) = 1 - Real.exp (-(b * t)) := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
    (fun s _ => @hasDerivAt_neg_exp_mul_exp b s)
    (show IntervalIntegrable (fun s => b * Real.exp (-(b * s))) volume 0 t from
      (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg)).intervalIntegrable ..)
  simpa using h.trans (by simp; ring)

/-- On a bounded time interval, each first-jump integral has total mass
at most q < 1, including when the starting state is absorbing. -/
private theorem renew_bound (D : ReactionSystem S R) {P H : ℝ → Matrix S S ℝ}
    (hP : Continuous P) (hH : Continuous H) {T C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ t ∈ Icc 0 T, ∀ x y, |P t x y - H t x y| ≤ C)
    {t : ℝ} (ht : t ∈ Icc 0 T) (x y : S) :
    |renewStep D P t x y - renewStep D H t x y| ≤
      (1 - Real.exp (-((∑ z, total D z) * T))) * C := by
  let b := total D x
  let d := fun s => Real.exp (-(b * s))
  let f := fun s => d s * gain D (P (t - s)) x y
  let g := fun s => d s * gain D (H (t - s)) x y
  have hd : Continuous d := Real.continuous_exp.comp (continuous_const.mul continuous_id).neg
  have hf : Continuous f := hd.mul ((continuous_gain D hP x y).comp (continuous_const.sub continuous_id))
  have hg : Continuous g := hd.mul ((continuous_gain D hH x y).comp (continuous_const.sub continuous_id))
  have diff : renewStep D P t x y - renewStep D H t x y = ∫ s in 0..t, (f s - g s) := by
    rw [intervalIntegral.integral_sub (hf.intervalIntegrable ..) (hg.intervalIntegrable ..)]
    simp [renewStep, f, g, d, b]
  have hb z : 0 ≤ total D z := Finset.sum_nonneg fun r _ => D.nonneg z r
  have maxb : b ≤ ∑ z, total D z := Finset.single_le_sum (fun z _ => hb z) (Finset.mem_univ x)
  rw [diff]
  calc
    _ ≤ ∫ s in 0..t, |f s - g s| := intervalIntegral.abs_integral_le_integral_abs ht.1
    _ ≤ ∫ s in 0..t, (b * d s) * C := by
      apply intervalIntegral.integral_mono_on ht.1 ((hf.sub hg).abs.intervalIntegrable ..)
        (((continuous_const.mul hd).mul continuous_const).intervalIntegrable ..)
      intro s hs
      have hts : t - s ∈ Icc 0 T := ⟨sub_nonneg.mpr hs.2, (sub_le_self _ hs.1).trans ht.2⟩
      change |f s - g s| ≤ (b * d s) * C
      have hdpos : 0 < d s := Real.exp_pos _
      simp only [f, g, ← mul_sub, abs_mul, abs_of_pos hdpos]
      rw [mul_right_comm b, mul_comm _ (d s)]
      apply mul_le_mul_of_nonneg_left _ hdpos.le
      simp only [gain, ← Finset.sum_sub_distrib, ← mul_sub, b, total, Finset.sum_mul]
      apply (Finset.abs_sum_le_sum_abs ..).trans
      apply Finset.sum_le_sum
      intro r _
      rw [abs_mul, abs_of_nonneg (D.nonneg x r)]
      exact mul_le_mul_of_nonneg_left (hbound _ hts _ _) (D.nonneg x r)
    _ = (1 - Real.exp (-(b * t))) * C := by rw [intervalIntegral.integral_mul_const, ← jump_mass]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ hC
      exact sub_le_sub_left (Real.exp_le_exp.mpr (neg_le_neg
        (mul_le_mul maxb ht.2 ht.1 ((hb x).trans maxb)))) 1

/-- The distribution obtained by summing finite direct-method histories is
the matrix-exponential transition law, without a renewal hypothesis on the sampler. -/
theorem finiteHistories_converge (D : ReactionSystem S R) {T : ℝ} (hT : 0 ≤ T) (x y : S) :
    Tendsto (fun k => finiteHistories D k T x y) atTop (𝓝 (transition D T x y)) := by
  let q := 1 - Real.exp (-((∑ z, total D z) * T))
  have hrate : 0 ≤ ∑ z, total D z := Finset.sum_nonneg fun z _ =>
    Finset.sum_nonneg fun r _ => D.nonneg z r
  have hq : 0 ≤ q := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hrate hT)))
  have hq' : q < 1 := sub_lt_self _ (Real.exp_pos _)
  let size := fun t => ∑ i : S, ∑ j : S, |transition D t i j|
  have hc := continuous_transition D
  have hsize : Continuous size := continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    ((continuous_apply j).comp ((continuous_apply i).comp hc)).abs
  obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image (K := Icc 0 T) hsize.continuousOn
  have coord (t) (ht : t ∈ Icc 0 T) (i j : S) : |transition D t i j| ≤ C := calc
    _ ≤ ∑ l : S, |transition D t i l| := Finset.single_le_sum (fun l _ => abs_nonneg _) (Finset.mem_univ j)
    _ ≤ size t := Finset.single_le_sum (f := fun l => ∑ j : S, |transition D t l j|)
      (fun l _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    _ ≤ C := hC (mem_image_of_mem size ht)
  have hC₀ := (abs_nonneg _).trans (coord T ⟨hT, le_rfl⟩ x y)
  have bound (k : ℕ) : ∀ t ∈ Icc 0 T, ∀ i j,
      |finiteHistories D k t i j - transition D t i j| ≤ C * q ^ k := by
    induction k with
    | zero => intro t ht i j; simpa [finiteHistories] using coord t ht i j
    | succ k ih =>
      intro t ht i j
      have e : transition D t i j = renewStep D (transition D) t i j :=
        transition_firstJump D t ht.1 i j
      rw [e, finiteHistories]
      calc
        _ ≤ q * (C * q ^ k) := renew_bound D (continuous_histories D k) hc
          (mul_nonneg hC₀ (pow_nonneg hq k)) ih ht i j
        _ = _ := by ring
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  exact squeeze_zero (fun _ => norm_nonneg _) (fun k => bound k T ⟨hT, le_rfl⟩ x y)
    (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq hq').const_mul C)

theorem transition_nonneg (D : ReactionSystem S R) {t : ℝ} (ht : 0 ≤ t) (x y : S) :
    0 ≤ transition D t x y := by
  have pos (k : ℕ) : ∀ s, 0 ≤ s → ∀ i j, 0 ≤ finiteHistories D k s i j := by
    induction k with
    | zero => intros; exact le_rfl
    | succ k ih =>
      intro s hs i j
      apply add_nonneg
      · exact mul_nonneg (Real.exp_pos _).le (by simp [Matrix.one_apply]; split <;> norm_num)
      · exact intervalIntegral.integral_nonneg hs fun u hu => mul_nonneg (Real.exp_pos _).le
          (Finset.sum_nonneg fun r _ => mul_nonneg (D.nonneg i r) (ih _ (sub_nonneg.mpr hu.2) _ j))
  exact le_of_tendsto_of_tendsto' tendsto_const_nhds (finiteHistories_converge D ht x y)
    (fun k => pos k t ht x y)

theorem transition_row_sum (D : ReactionSystem S R) (t : ℝ) (x : S) :
    ∑ y, transition D t x y = 1 := by
  have deriv (s : ℝ) : HasDerivAt (fun u => ∑ y, transition D u x y) 0 s := by
    have hd : HasDerivAt (transition D) (transition D s * generator D) s :=
      hasDerivAt_exp_smul_const _ _
    apply (HasDerivAt.fun_sum (u := Finset.univ) (fun j _ =>
      hasDerivAt_pi.mp (hasDerivAt_pi.mp hd x) j)).congr_deriv
    simp only [Matrix.mul_apply]; rw [Finset.sum_comm]
    simp [← Finset.mul_sum, generator_row_sum]
  simpa [transition, Matrix.one_apply] using is_const_of_deriv_eq_zero
    (fun s => (deriv s).differentiableAt) (fun s => (deriv s).deriv) t 0

/-- The normalized endpoint law obtained as the limit of the finite history sums. -/
def endpointLaw (D : ReactionSystem S R) (x : S) {t : ℝ} (ht : 0 ≤ t) : PMF S :=
  PMF.ofFintype (fun y => ENNReal.ofReal (transition D t x y)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun y _ => transition_nonneg D ht x y),
      transition_row_sum, ENNReal.ofReal_one])

end Dynamics

section Empirical

variable {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSingletonClass S]
  {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The occupation indicator of a single trajectory observed at the specified time. -/
def hit (X : Ω → S) (y : S) : Ω → ℝ := (X ⁻¹' {y}).indicator 1

def frequency (X : ℕ → Ω → S) (y : S) (M : ℕ) (ω : Ω) : ℝ :=
  (M : ℝ)⁻¹ * (∑ i ∈ Finset.range M, hit (X i) y) ω

/-- The elementary Bernoulli calculation and pairwise independence give the
exact variance before Chebyshev's inequality is applied. -/
theorem empirical_moments (X : ℕ → Ω → S) (y : S) (p : ℝ)
    (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (hp : ∀ i, μ.real (X i ⁻¹' {y}) = p) {M : ℕ} (hM : 0 < M) :
    (∫ ω, frequency X y M ω ∂μ) = p ∧
    variance (frequency X y M) μ = p * (1 - p) / M ∧
    variance (frequency X y M) μ ≤ 1 / (4 * M) := by
  have hs i := (measurableSet_singleton y).preimage (hm i)
  have hL i : MemLp (hit (X i) y) 2 μ := (memLp_const (1:ℝ)).indicator (hs i).nullMeasurableSet
  have e i : (∫ ω, hit (X i) y ω ∂μ) = p := (integral_indicator_one (hs i)).trans (hp i)
  have v i : variance (hit (X i) y) μ = p * (1 - p) := by
    have sq : hit (X i) y ^ 2 = hit (X i) y := by
      funext ω; by_cases hw : X i ω = y <;> simp [hit, hw]
    rw [variance_eq_sub (hL i), sq, e]; ring
  have pair {i j : ℕ} (hne : i ≠ j) : IndepFun (hit (X i) y) (hit (X j) y) μ := by
    have m : Measurable (({y} : Set S).indicator (1 : S → ℝ)) :=
      measurable_one.indicator (measurableSet_singleton y)
    have eqv i : hit (X i) y = ({y} : Set S).indicator (1 : S → ℝ) ∘ X i := by
      funext ω; by_cases hω : X i ω = y <;> simp [hit, Function.comp_apply, hω]
    rw [eqv, eqv]; exact (hi.indepFun hne).comp m m
  have hpos : (0 : ℝ) < M := by exact_mod_cast hM
  have hvar : variance (frequency X y M) μ = p * (1 - p) / M := by
    unfold frequency
    rw [variance_const_mul, IndepFun.variance_sum (fun i _ => hL i)
      (fun _ _ _ _ h => pair h)]
    simp [v]; field_simp
  refine ⟨?_, hvar, ?_⟩
  · simp only [frequency, Finset.sum_apply, integral_const_mul, integral_finsetSum _ (fun i _ =>
      (hL i).integrable (by norm_num)), e, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp
  · rw [hvar, div_le_div_iff₀ hpos (by positivity)]
    nlinarith [mul_nonneg hpos.le (sq_nonneg (2 * p - 1))]

theorem empirical_chebyshev (X : ℕ → Ω → S) (y : S) (p : ℝ)
    (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (hp : ∀ i, μ.real (X i ⁻¹' {y}) = p) {M : ℕ} (hM : 0 < M) {ε : ℝ} (hε : 0 < ε) :
    μ.real {ω | ε ≤ |frequency X y M ω - p|} ≤ 1 / (4 * M * ε ^ 2) := by
  have hL i : MemLp (hit (X i) y) 2 μ := (memLp_const (1:ℝ)).indicator
    (((measurableSet_singleton y).preimage (hm i)).nullMeasurableSet)
  have hF : MemLp (frequency X y M) 2 μ := by
    unfold frequency
    simpa only [Finset.sum_apply] using
      (memLp_finsetSum (Finset.range M) (fun i _ => hL i)).const_mul (M : ℝ)⁻¹
  have h := meas_ge_le_variance_div_sq hF hε
  obtain ⟨e, _, v⟩ := empirical_moments X y p hm hi hp hM
  rw [e] at h
  have hv := div_le_div_of_nonneg_right v (sq_nonneg ε)
  rw [div_div] at hv
  have bound := ENNReal.toReal_mono ENNReal.ofReal_ne_top (h.trans (ENNReal.ofReal_le_ofReal hv))
  rwa [ENNReal.toReal_ofReal (by positivity)] at bound

/-- Weak law for independent observations of the fixed-time Gillespie state. -/
theorem empirical_convergence (X : ℕ → Ω → S) (y : S) (p : ℝ)
    (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (hp : ∀ i, μ.real (X i ⁻¹' {y}) = p) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun M => μ.real {ω | ε ≤ |frequency X y M ω - p|}) atTop (𝓝 0) := by
  have hlim : Tendsto (fun M : ℕ => 1 / (4 * (M:ℝ) * ε ^ 2)) atTop (𝓝 0) := by
    have h := (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop :
      Tendsto (fun M : ℕ => (M : ℝ)⁻¹) atTop (𝓝 0)).mul_const ((4 * ε ^ 2)⁻¹)
    simpa [one_div, mul_inv_rev, mul_assoc, mul_comm, mul_left_comm] using h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => ENNReal.toReal_nonneg)
  exact (eventually_gt_atTop 0).mono fun _ hM => empirical_chebyshev X y p hm hi hp hM hε

private theorem endpoint_coordinate [Fintype S] [DecidableEq S] (D : ReactionSystem S R)
    (x y : S) {t : ℝ} (ht : 0 ≤ t) (i : ℕ) :
    (Measure.infinitePi (fun _ : ℕ => (endpointLaw D x ht).toMeasure)).real
      ((fun v : ℕ → S => v i) ⁻¹' {y}) = cme D (Pi.single x 1) t y := by
  rw [cme_from_state]
  rw [measureReal_def, (measurePreserving_eval_infinitePi
    (fun _ : ℕ => (endpointLaw D x ht).toMeasure) i).measure_preimage
      (measurableSet_singleton y).nullMeasurableSet,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  exact ENNReal.toReal_ofReal (transition_nonneg D ht x y)

/-- Exact moments and the finite-sample deviation bound for the product of
the endpoint laws constructed from the direct-method history sums. -/
theorem gillespie_empirical_moments [Fintype S] [DecidableEq S] (D : ReactionSystem S R)
    (x y : S) {t ε : ℝ} (ht : 0 ≤ t) (hε : 0 < ε) {M : ℕ} (hM : 0 < M) :
    let ν := Measure.infinitePi (fun _ : ℕ => (endpointLaw D x ht).toMeasure)
    let F := frequency (fun i (v : ℕ → S) => v i) y M
    let p := cme D (Pi.single x 1) t y
    (∫ ω, F ω ∂ν) = p ∧ variance F ν = p * (1 - p) / M ∧ variance F ν ≤ 1 / (4 * M) ∧
      ν.real {ω | ε ≤ |F ω - p|} ≤ 1 / (4 * M * ε ^ 2) := by
  have hi := iIndepFun_infinitePi (P := fun _ : ℕ => (endpointLaw D x ht).toMeasure)
    (X := fun (_ : ℕ) (z : S) => z) (fun _ => measurable_id)
  have hp := endpoint_coordinate D x y ht
  obtain ⟨e, v, b⟩ := empirical_moments _ _ _ (fun i => measurable_pi_apply i) hi hp hM
  exact ⟨e, v, b, empirical_chebyshev _ _ _ (fun i => measurable_pi_apply i) hi hp hM hε⟩

/-- Independent trajectories observed at a common time have the product of
the endpoint laws. This specialization constructs that product and identifies
its empirical limit with the forward CME solution for a point initial state. -/
theorem gillespie_empirical_limit [Fintype S] [DecidableEq S] (D : ReactionSystem S R)
    (x y : S) {t ε : ℝ} (ht : 0 ≤ t) (hε : 0 < ε) :
    let ν := Measure.infinitePi (fun _ : ℕ => (endpointLaw D x ht).toMeasure)
    Tendsto (fun M => ν.real {ω | ε ≤ |frequency (fun i (v : ℕ → S) => v i) y M ω -
      cme D (Pi.single x 1) t y|}) atTop (𝓝 0) := by
  dsimp only
  exact empirical_convergence _ _ _ (fun i => measurable_pi_apply i)
    (iIndepFun_infinitePi (X := fun (_ : ℕ) (z : S) => z) (fun _ => measurable_id))
    (endpoint_coordinate D x y ht) hε

end Empirical

end FormalChem.Kinetics.StochasticSimulation
