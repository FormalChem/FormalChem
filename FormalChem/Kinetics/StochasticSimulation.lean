module

public import FormalChem.Kinetics.StochasticSimulation.MasterEquation
public import Chemlib.Kinetics.FirstOrderRateLaws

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

## Physical Scope
- Quantities use the units and types declared by this module.
- Positivity and regularity hypotheses mark its admissible regime.
- Equations follow the stated coordinates and constitutive conventions.
- Results cover the finite or asymptotic regime in their hypotheses.
- Behavior outside those hypotheses is not inferred by these results.
-/

@[expose] public section

noncomputable section

namespace FormalChem.Kinetics.StochasticSimulation

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped BigOperators ENNReal Matrix

variable {S R : Type*} [Fintype R]

/-- Product of all clock tails, including unit factors for disabled clocks. -/
theorem product_survival (a : R → ℝ) (t : ℝ) :
    ∏ r, Real.exp (-(a r * t)) = Real.exp (-((∑ r, a r) * t)) := by
  rw [← Real.exp_sum, Finset.sum_neg_distrib, ← Finset.sum_mul]

/-- Survival of the first firing solves the first-order loss equation. -/
theorem survival_rate_law (a : R → ℝ) :
    Chemlib.Kinetics.FirstOrderRateLaws.IsSolution (∑ r, a r) (fun t => ∏ r,
        Real.exp (-(a r * t))) := by
  intro t
  simp_rw [product_survival]
  convert ((hasDerivAt_id t).const_mul (-(∑ r, a r))).exp using 1 <;> simp [mul_comm, neg_mul]

/-- The waiting density is exponential with rate equal to total propensity. -/
theorem waiting_density (a : R → ℝ) (t : ℝ) :
    HasDerivAt (fun u => 1 - ∏ r, Real.exp (-(a r * u)))
      ((∑ r, a r) * Real.exp (-((∑ r, a r) * t))) t := by
  have h := (survival_rate_law a t).const_sub 1
  simpa only [product_survival, neg_mul, neg_neg] using h

/-- The mean waiting time is the reciprocal of the rate. -/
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

instance (b : ℝ) : IsProbabilityMeasure (clockLaw b) := by
  apply isProbabilityMeasure_expMeasure
  split_ifs with h <;> positivity

/-- Clock values surviving until the specified time, including inactive channels. -/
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

/-- Probability that no reaction has fired by a given time. -/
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
      change MeasurableSet ((Prod.fst ⁻¹' B) ∩ {z : ℝ × (Fin n → ℝ) | ∀ j,
          z.2 j ∈ tailSet (a (r.succAbove j)) z.1})
      apply (hB.preimage measurable_fst).inter
      simp only [ofPred_forall]
      apply MeasurableSet.iInter
      intro j
      by_cases hj : 0 < a (r.succAbove j)
      · simpa [tailSet, hj] using measurableSet_lt measurable_fst
          ((measurable_pi_apply j).comp measurable_snd : Measurable (fun z : ℝ × (Fin n →
              ℝ) => z.2 j))
      · simp [tailSet, hj]
    have splitLaw := measurePreserving_piFinSuccAbove (fun i => clockLaw (a i)) r
    have he : winsAt a r B = (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) =>
        ℝ) r) ⁻¹' C := by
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
    rw [hc, setLIntegral_withDensity_eq_setLIntegral_mul_non_measurable volume
        (f := exponentialPDF (a r))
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

/-- The probability of winning the clock race equals the normalized propensity. -/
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

/-- Time shown by the winning reaction clock. -/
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

/-- Waiting time and winning channel are independent. -/
theorem race_independent (D : ReactionSystem S (Fin (n + 1))) (x : S) (h : 0 < total D x) :
    IndepFun (nextTime (D.rate x)) (nextChannel (D.rate x))
      (Measure.pi (fun i => clockLaw (D.rate x i))) := by
  classical
  have := isProbabilityMeasure_expMeasure h
  apply indepFun_iff_measure_inter_preimage_eq_mul.mpr
  intro B J hB _
  have times := race_rectangle D x h B hB univ
  have labels := race_rectangle D x h univ .univ J
  simp only [preimage_univ, subset_univ, inf_of_le_left, Finite.toFinset_ofPred,
      mem_eq_mem, mem_univ, Finset.filter_true, weight_mass D x h, one_mul] at times
  simp only [preimage_univ, univ_inter, measure_univ, mul_one] at labels
  rw [race_rectangle D x h B hB J, times, labels, mul_comm]

/-- The next firing time has the exponential law with total rate. -/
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

/-- The mean of the exponential distribution is the reciprocal of its rate. -/
theorem exponential_mean {b : ℝ} (hb : 0 < b) : (∫ t, t ∂expMeasure b) = 1 / b := by
  change (∫ t : ℝ, t ∂volume.withDensity (exponentialPDF b)) = _
  rw [integral_withDensity_eq_integral_toReal_smul (f := exponentialPDF b)
    (measurable_exponentialPDFReal _).ennreal_ofReal (Eventually.of_forall fun _ =>
        ENNReal.ofReal_lt_top)]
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
    have meas i : Measurable (piece i) := (measurable_pi_apply i).indicator
        (wins_measurable _ _ .univ)
    refine (Finset.measurable_fun_sum Finset.univ (fun i _ => meas i)).aemeasurable.congr ?_
    filter_upwards [winner_ae D x h] with v hv
    rw [Finset.sum_eq_single (nextChannel a v)]
    · exact indicator_of_mem hv _
    · intro j _ hne
      exact indicator_of_notMem (fun hj => Set.disjoint_left.mp (winners_disjoint
          a univ hne) hj hv) _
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

/-- Cumulative probability interval for selecting a reaction. -/
def channelBin (D : ReactionSystem S (Fin n)) (x : S) (r : Fin n) : Set ℝ :=
  Ico (∑ j ∈ Finset.Iio r, weight D x j) (∑ j ∈ Finset.Iic r, weight D x j)

/-- A uniform draw selects each channel with its prescribed weight. -/
theorem uniform_channel (D : ReactionSystem S (Fin n)) (x : S) (r : Fin n) (h : 0 < total D x) :
    volume.restrict (Ico 0 1) (channelBin D x r) = ENNReal.ofReal (weight D x r) := by
  have hw (j) : 0 ≤ weight D x j := div_nonneg (D.nonneg x j) h.le
  have hb : channelBin D x r ⊆ Ico 0 1 := by
    intro u hu
    exact ⟨(Finset.sum_nonneg fun j _ => hw j).trans hu.1,
      hu.2.trans_le ((Finset.sum_le_univ_sum_of_nonneg hw).trans_eq (weights_sum D x h))⟩
  rw [Measure.restrict_apply (show MeasurableSet (channelBin D x r) from measurableSet_Ico),
      inter_eq_left.mpr hb, channelBin,
    Real.volume_Ico, Finset.Iic_eq_cons_Iio, Finset.sum_cons, add_sub_cancel_right]

/-- An inverse logarithmic transform of a uniform draw gives exponential waiting. -/
theorem uniform_wait {b t : ℝ} (hb : 0 < b) (ht : 0 ≤ t) :
    volume.restrict (Ioo 0 1) {u : ℝ | t < -Real.log u / b} =
      ENNReal.ofReal (Real.exp (-(b * t))) := by
  have he : Real.exp (-(b * t)) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr
      (mul_nonneg hb.le ht))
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

open scoped Matrix.Norms.Operator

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
    integral_withDensity_eq_integral_toReal_smul md (Eventually.of_forall fun _ =>
        ENNReal.ofReal_lt_top),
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

end Dynamics

end FormalChem.Kinetics.StochasticSimulation
