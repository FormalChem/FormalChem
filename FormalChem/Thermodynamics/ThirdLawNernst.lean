import Chemlib.Thermodynamics.HeatCapacityRelations
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.Order.LiminfLimsup

/-!
# Nernst's heat theorem and reversible cooling

In equilibrium the entropy increment on a fixed-parameter branch is the integral
of heat capacity divided by absolute temperature. Its integration constant is the
ground-state entropy. Nernst's postulate makes this constant common to all branches.

The finite-step argument uses the continuous extension of each branch to zero.
For the converse, branches with different ground-state entropies must also have
overlapping entropy ranges. Continuity then supplies the starting temperature.

Reference: H. B. Callen, *Thermodynamics and an Introduction to Thermostatistics*,
2nd ed. (1985), Chapter 11.
-/

namespace FormalChem.Thermodynamics.ThirdLawNernst

open Set Filter MeasureTheory
open scoped Topology Interval
noncomputable section

/-- Entropy and heat capacity along one fixed-parameter equilibrium branch. -/
structure EntropyIntegral (S C : ℝ → ℝ) (s : ℝ) : Prop where
  integrable : ∀ b, 0 ≤ b → IntervalIntegrable (fun u => C u / u) volume 0 b
  entropy_eq : ∀ b, 0 ≤ b → S b = s + ∫ u in 0..b, C u / u

variable {S C : ℝ → ℝ} {s : ℝ}

private theorem near_pos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin

private theorem near_interval {d : ℝ} (hd : 0 < d) : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo 0 d :=
  (nhdsGT_basis 0).mem_of_mem hd

private theorem increment (h : EntropyIntegral S C s) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    S b - S a = ∫ u in a..b, C u / u := by
  have hi := (h.integrable a ha).symm.trans (h.integrable b hb)
  have hadd := intervalIntegral.integral_add_adjacent_intervals (h.integrable a ha) hi
  rw [h.entropy_eq a ha, h.entropy_eq b hb, ← hadd]
  ring

theorem entropy_strictMono (h : EntropyIntegral S C s) (hp : ∀ t > 0, 0 < C t) :
    StrictMonoOn S (Ici 0) := by
  intro a ha b hb hab
  rw [← sub_pos, increment h ha hb]
  exact intervalIntegral.intervalIntegral_pos_of_pos_on
    ((h.integrable a ha).symm.trans (h.integrable b hb))
    (fun u hu => div_pos (hp u (ha.trans_lt hu.1)) (ha.trans_lt hu.1)) hab

theorem entropy_tendsto (h : EntropyIntegral S C s) : Tendsto S (𝓝[>] 0) (𝓝 s) := by
  have hc := intervalIntegral.continuousOn_primitive_interval' (h.integrable 1 zero_le_one)
    (left_mem_uIcc : (0 : ℝ) ∈ [[0, 1]])
  have hi := (hc 0 left_mem_uIcc).tendsto
  have hm : 𝓝[>] (0 : ℝ) ≤ 𝓝[[[0, 1]]] 0 := by
    apply le_inf nhdsWithin_le_nhds
    apply Filter.le_principal_iff.mpr
    rw [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
    exact (near_interval zero_lt_one).mono (fun _ hx => ⟨hx.1.le, hx.2.le⟩)
  have hz : Tendsto (fun b => ∫ u in 0..b, C u / u) (𝓝[>] 0) (𝓝 0) := by
    simpa using hi.mono_left hm
  apply (show Tendsto (fun b => s + ∫ u in 0..b, C u / u) (𝓝[>] 0) (𝓝 s) by
    simpa using hz.const_add s).congr'
  filter_upwards [self_mem_nhdsWithin] with b hb using (h.entropy_eq b (le_of_lt hb)).symm

/-- The common integration constant cancels between any two external parameters. -/
theorem nernst_entropy_difference {X : Type*} {E K : X → ℝ → ℝ}
    (h : ∀ x, EntropyIntegral (E x) (K x) s) (x y : X) :
    Tendsto (fun t => E y t - E x t) (𝓝[>] 0) (𝓝 0) := by
  simpa using (entropy_tendsto (h y)).sub (entropy_tendsto (h x))

/-- If capacity stayed above ε, every interval [b/2,b] would contribute at
least ε/2 to entropy, even as both of its endpoints approach zero. -/
private theorem capacity_frequently_small (h : EntropyIntegral S C s) {e : ℝ} (he : 0 < e) :
    ∃ᶠ t in 𝓝[>] (0 : ℝ), C t < e := by
  by_contra hn
  have hl : ∀ᶠ t in 𝓝[>] (0 : ℝ), e ≤ C t := by simpa using hn
  have hs := (Metric.tendsto_nhds.mp (entropy_tendsto h)) (e / 4) (by positivity)
  obtain ⟨d, hd, hall⟩ := (nhdsGT_basis (0 : ℝ)).eventually_iff.mp (hl.and hs)
  let b := d / 2
  have hb : 0 < b := half_pos hd
  have hbd : b < d := half_lt_self hd
  have ha : 0 < b / 2 := half_pos hb
  have hab := half_lt_self hb
  have hcmp := intervalIntegral.integral_mono_on (f := fun _ => e / b)
    (g := fun u => C u / u) hab.le intervalIntegrable_const
    ((h.integrable _ ha.le).symm.trans (h.integrable _ hb.le)) (by
      intro u hu
      have hu' := ha.trans_le hu.1
      exact (div_le_div_of_nonneg_left he.le hu' hu.2).trans
        (div_le_div_of_nonneg_right (hall ⟨hu', hu.2.trans_lt hbd⟩).1 hu'.le))
  rw [intervalIntegral.integral_const, smul_eq_mul, ← increment h ha.le hb.le] at hcmp
  have harea : (b - b / 2) * (e / b) = e / 2 := by field_simp; ring
  rw [harea] at hcmp
  have hend := (hall ⟨hb, hbd⟩).2
  have hstart := (hall ⟨ha, hab.trans hbd⟩).2
  rw [Real.dist_eq, abs_lt] at hend hstart
  linarith

theorem capacity_liminf_zero (h : EntropyIntegral S C s) (hn : ∀ t > 0, 0 ≤ C t) :
    liminf C (𝓝[>] 0) = 0 := by
  have hnon : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 ≤ C t := near_pos.mono (fun t ht => hn t ht)
  apply le_antisymm
  · apply liminf_le_of_le ⟨0, hnon⟩
    intro b hb
    by_contra! hpos
    obtain ⟨t, ht, hbt⟩ := ((capacity_frequently_small h hpos).and_eventually hb).exists
    exact ht.not_ge hbt
  · exact le_liminf_of_le (.of_frequently_le
      ((capacity_frequently_small h zero_lt_one).mono fun _ ht => ht.le)) hnon

theorem capacity_limit_eq_zero (h : EntropyIntegral S C s) (hn : ∀ t > 0, 0 ≤ C t)
    {c : ℝ} (hc : Tendsto C (𝓝[>] 0) (𝓝 c)) : c = 0 :=
  hc.liminf_eq.symm.trans (capacity_liminf_zero h hn)

theorem capacity_tendsto_of_monotone_near (h : EntropyIntegral S C s) (hn : ∀ t > 0, 0 ≤ C t)
    {d : ℝ} (hd : 0 < d) (hm : MonotoneOn C (Ioo 0 d) ∨ AntitoneOn C (Ioo 0 d)) :
    Tendsto C (𝓝[>] 0) (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro e he
    exact near_pos.mono fun t ht => he.trans_le (hn t ht)
  · intro e he
    have small := capacity_frequently_small h he
    rcases hm with hm | hm
    · obtain ⟨b, hb, hbd⟩ := (small.and_eventually ((nhdsGT_basis 0).mem_of_mem hd)).exists
      exact (near_interval hbd.1).mono fun t ht =>
        (hm ⟨ht.1, ht.2.trans hbd.2⟩ hbd ht.2.le).trans_lt hb
    · filter_upwards [(nhdsGT_basis 0).mem_of_mem hd] with t ht
      obtain ⟨b, hb, hbt⟩ := (small.and_eventually ((nhdsGT_basis 0).mem_of_mem ht.1)).exists
      exact (hm ⟨hbt.1, hbt.2.trans ht.2⟩ ht hbt.2.le).trans_lt hb

/-- Along a regular stable path of states, the Mayer inequality squeezes the
isochoric capacity between zero and the isobaric capacity. -/
theorem cp_cv_tendsto_zero {F v : Chemlib.Thermodynamics.MaxwellRelations.Field} {w : ℝ → ℝ}
    (h : EntropyIntegral S (fun t => Chemlib.Thermodynamics.HeatCapacityRelations.cp F v (t, w t)) s)
    (stable : ∀ t > 0, ContDiffAt ℝ 2 F (t, w t) ∧ Chemlib.Thermodynamics.HeatCapacityRelations.VolumeBranch F v (t, w t) ∧
      0 < w t ∧ 0 < Chemlib.Thermodynamics.HeatCapacityRelations.isothermalCompressibility F v (t, w t) ∧
      0 ≤ Chemlib.Thermodynamics.HeatCapacityRelations.cv F (t, w t))
    (regular : (∃ c, Tendsto (fun t => Chemlib.Thermodynamics.HeatCapacityRelations.cp F v (t, w t)) (𝓝[>] 0) (𝓝 c)) ∨
      ∃ d > 0, MonotoneOn (fun t => Chemlib.Thermodynamics.HeatCapacityRelations.cp F v (t, w t)) (Ioo 0 d) ∨
        AntitoneOn (fun t => Chemlib.Thermodynamics.HeatCapacityRelations.cp F v (t, w t)) (Ioo 0 d)) :
    Tendsto (fun t => Chemlib.Thermodynamics.HeatCapacityRelations.cp F v (t, w t)) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun t => Chemlib.Thermodynamics.HeatCapacityRelations.cv F (t, w t)) (𝓝[>] 0) (𝓝 0) := by
  have bounds (t : ℝ) (ht : 0 < t) := by
    obtain ⟨hf, hc, hv, hk, hn⟩ := stable t ht
    exact And.intro hn (Chemlib.Thermodynamics.HeatCapacityRelations.cv_le_cp hf hc ht hv hk)
  have hn (t : ℝ) (ht : 0 < t) := (bounds t ht).1.trans (bounds t ht).2
  have hp : Tendsto (fun t => Chemlib.Thermodynamics.HeatCapacityRelations.cp F v (t, w t)) (𝓝[>] 0) (𝓝 0) := by
    rcases regular with ⟨c, hc⟩ | ⟨d, hd, hm⟩
    · simpa only [capacity_limit_eq_zero h hn hc] using hc
    · exact capacity_tendsto_of_monotone_near h hn hd hm
  exact ⟨hp, tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hp
    (near_pos.mono fun t ht => (bounds t ht).1)
    (near_pos.mono fun t ht => (bounds t ht).2)⟩

/-- Maxwell's relation on a fixed pressure interval. The error bounds the variation
of the pressure derivative from its value at the pressure of interest, uniformly
over the interval. Volume there has a strictly positive limiting value. -/
theorem expansion_tendsto_zero {E V alpha : ℝ → ℝ → ℝ} {a b p v0 : ℝ} {err : ℝ → ℝ}
    (hab : a < b) (hp : p ∈ Icc a b)
    (cont : ∀ t > 0, ContinuousOn (E t) (Icc a b))
    (maxwell : ∀ t > 0, ∀ q ∈ Icc a b, HasDerivAt (E t) (-(V t q * alpha t q)) q)
    (uniform : ∀ t > 0, ∀ q ∈ Ioo a b, |deriv (E t) q - deriv (E t) p| ≤ err t)
    (herr : Tendsto err (𝓝[>] 0) (𝓝 0))
    (hdelta : Tendsto (fun t => E t b - E t a) (𝓝[>] 0) (𝓝 0))
    (hv : Tendsto (fun t => V t p) (𝓝[>] 0) (𝓝 v0)) (hv0 : 0 < v0) :
    Tendsto (fun t => alpha t p) (𝓝[>] 0) (𝓝 0) := by
  let slope := fun t => (E t b - E t a) / (b - a)
  have hs : Tendsto slope (𝓝[>] 0) (𝓝 0) := by simpa [slope] using hdelta.div_const (b - a)
  have bound (t : ℝ) (ht : 0 < t) :
      slope t - err t ≤ deriv (E t) p ∧ deriv (E t) p ≤ slope t + err t := by
    obtain ⟨q, hq, heq⟩ := exists_deriv_eq_slope (E t) hab (cont t ht)
      (fun q hq => (maxwell t ht q (Ioo_subset_Icc_self hq)).differentiableAt.differentiableWithinAt)
    have he := abs_le.mp (uniform t ht q hq)
    change deriv (E t) q = slope t at heq
    rw [heq] at he
    constructor <;> linarith
  have hd : Tendsto (fun t => deriv (E t) p) (𝓝[>] 0) (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hs.sub herr)
      (by simpa using hs.add herr) (near_pos.mono fun t ht => (bound t ht).1)
      (near_pos.mono fun t ht => (bound t ht).2)
  apply (show Tendsto (fun t => -(deriv (E t) p) / V t p) (𝓝[>] 0) (𝓝 0) by
    simpa [Pi.div_def] using hd.neg.div hv hv0.ne').congr'
  filter_upwards [near_pos, hv.eventually (lt_mem_nhds hv0)] with t ht htV
  rw [(maxwell t ht p hp).deriv, neg_neg]
  exact mul_div_cancel_left₀ _ htV.ne'

variable {X : Type*}

/-- A reversible isotherm releases heat at fixed temperature. -/
def Isotherm (E : X → ℝ → ℝ) (i f : ℝ × X) : Prop :=
  f.1 = i.1 ∧ E f.2 f.1 < E i.2 i.1

/-- Endpoints of a reversible cooling adiabat lie on the same entropy level.
Absolute temperature has its physical nonnegative domain. -/
def Adiabat (E : X → ℝ → ℝ) (i f : ℝ × X) : Prop :=
  0 ≤ f.1 ∧ f.1 < i.1 ∧ E f.2 f.1 = E i.2 i.1

/-- A finite alternating protocol indexed by the kind of its next step
(true for an isotherm), its length, and its initial and final states. -/
inductive CoolingPath (E : X → ℝ → ℝ) : Bool → ℕ → ℝ × X → ℝ × X → Prop
  | start (phase i) : CoolingPath E phase 0 i i
  | isothermal {n i j k} : CoolingPath E true n i j → Isotherm E j k →
      CoolingPath E false (n + 1) i k
  | adiabatic {n i j k} : CoolingPath E false n i j → Adiabat E j k →
      CoolingPath E true (n + 1) i k

/-- Nernst–Simon unattainability for every finite alternating sequence, with either
initial phase. The zero-temperature entropy is the continuous extension of the
positive-temperature branch. -/
theorem finite_cooling_positive {E : X → ℝ → ℝ}
    (cont : ∀ x, ContinuousWithinAt (E x) (Ici 0) 0)
    (nernst : ∀ x, Tendsto (E x) (𝓝[>] 0) (𝓝 s)) (above : ∀ x t, 0 < t → s < E x t)
    {phase n i f} (path : CoolingPath E phase n i f) (hi : 0 < i.1) : 0 < f.1 := by
  have ground x : E x 0 = s :=
    tendsto_nhds_unique ((cont x).mono Ioi_subset_Ici_self).tendsto (nernst x)
  induction path with
  | start => exact hi
  | isothermal _ step ih => exact step.1 ▸ ih hi
  | @adiabatic n i j k _ step ih =>
    obtain ⟨hk, _, he⟩ := step
    exact hk.lt_of_ne (fun hz => by
      rw [← hz, ground] at he
      exact (above j.2 j.1 (ih hi)).ne he)

/-- Converse for two specified branches. Warming the lower-entropy branch must
span the higher branch's ground-state entropy. -/
theorem adiabat_to_zero_of_gap {E : X → ℝ → ℝ} {x y : X} {b : ℝ}
    (gap : E x 0 < E y 0) (hb : 0 ≤ b) (overlap : E y 0 ≤ E x b)
    (hc : ContinuousOn (E x) (Icc 0 b)) :
    ∃ t > 0, Adiabat E (t, x) (0, y) := by
  obtain ⟨t, ht, he⟩ := intermediate_value_Icc hb hc ⟨gap.le, overlap⟩
  have hp := ht.1.lt_of_ne (fun hz => gap.ne (hz ▸ he))
  exact ⟨t, hp, le_rfl, hp, he.symm⟩

/-- For continuous branches with overlapping ranges, equality of all ground-state
entropies is equivalent to the absence of a one-step adiabat to zero. -/
theorem ground_entropy_eq_iff_no_adiabat {E : X → ℝ → ℝ}
    (above : ∀ x t, 0 < t → E x 0 < E x t)
    (span : ∀ x y, E x 0 < E y 0 → ∃ b ≥ 0, E y 0 ≤ E x b ∧ ContinuousOn (E x) (Icc 0 b)) :
    (∀ x y, E x 0 = E y 0) ↔ ∀ x y t, 0 < t → ¬ Adiabat E (t, x) (0, y) := by
  constructor
  · intro common x y t ht step
    exact (above x t ht).ne ((common x y).trans step.2.2)
  · intro inaccessible
    have noGap x y (gap : E x 0 < E y 0) : False := by
      obtain ⟨b, hb, ho, hc⟩ := span x y gap
      obtain ⟨t, ht, step⟩ := adiabat_to_zero_of_gap gap hb ho hc
      exact inaccessible x y t ht step
    exact fun x y => le_antisymm (le_of_not_gt (noGap y x)) (le_of_not_gt (noGap x y))

/-- On a continuous pressure interval, a varying ground-state entropy alone
supplies an accessible *intermediate* final pressure. Only local warming of the
initial branch is needed. -/
theorem adiabat_to_zero_at_intermediate_pressure {E : ℝ → ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (gap : E a 0 < E b 0)
    (hc : ContinuousOn (fun p => E p 0) (Icc a b))
    (limit : Tendsto (E a) (𝓝[>] 0) (𝓝 (E a 0)))
    (above : ∀ t > 0, E a 0 < E a t) :
    ∃ t > 0, ∃ p ∈ Icc a b, Adiabat E (t, a) (0, p) := by
  obtain ⟨t, ht, hlt⟩ := (near_pos.and (limit.eventually (gt_mem_nhds gap))).exists
  obtain ⟨p, hp, he⟩ := intermediate_value_Icc hab hc ⟨(above t ht).le, hlt.le⟩
  exact ⟨t, ht, p, hp, le_rfl, ht, he⟩

/-- The finite-protocol equivalence, including a one-adiabat protocol as a
special case on the reverse implication. -/
theorem ground_entropy_eq_iff_finite_cooling {E : X → ℝ → ℝ}
    (cont : ∀ x, ContinuousWithinAt (E x) (Ici 0) 0)
    (above : ∀ x t, 0 < t → E x 0 < E x t)
    (span : ∀ x y, E x 0 < E y 0 → ∃ b ≥ 0, E y 0 ≤ E x b ∧ ContinuousOn (E x) (Icc 0 b)) :
    (∀ x y, E x 0 = E y 0) ↔
      ∀ phase n i f, CoolingPath E phase n i f → 0 < i.1 → 0 < f.1 := by
  constructor
  · intro common phase n i f path hi
    apply finite_cooling_positive (s := E i.2 0) cont _ _ path hi
    · intro x
      rw [← common x i.2]
      exact ((cont x).mono Ioi_subset_Ici_self).tendsto
    · intro x t ht
      rw [← common x i.2]
      exact above x t ht
  · intro finite
    apply (ground_entropy_eq_iff_no_adiabat above span).mpr
    intro x y t ht step
    exact lt_irrefl (0 : ℝ) (finite _ _ _ _ ((CoolingPath.start false (t, x)).adiabatic step) ht)

/-- The parameter is the material coefficient on a fixed-pressure branch. -/
def debyeEntropy (s a t : ℝ) : ℝ := s + a * t ^ 3

def debyeCapacity (a t : ℝ) : ℝ := 3 * a * t ^ 3

theorem debye_integral (s a : ℝ) :
    EntropyIntegral (debyeEntropy s a) (debyeCapacity a) s := by
  have density : (fun u => debyeCapacity a u / u) = (fun u : ℝ => 3 * a * u ^ 2) := by
    funext u
    by_cases hu : u = 0
    · simp [hu, debyeCapacity]
    · unfold debyeCapacity
      field_simp
  constructor
  · intro b _
    rw [density]
    exact (continuous_const.mul (continuous_id.pow 2)).intervalIntegrable _ _
  · intro b _
    rw [density, intervalIntegral.integral_const_mul, integral_pow]
    unfold debyeEntropy
    ring

theorem debye_low_temperature (s : ℝ) {a : ℝ} (ha : 0 < a) :
    (∀ t > 0, 0 < debyeCapacity a t ∧ s < debyeEntropy s a t) ∧
    Tendsto (debyeEntropy s a) (𝓝[>] 0) (𝓝 s) ∧ Tendsto (debyeCapacity a) (𝓝[>] 0) (𝓝 0) := by
  refine ⟨?_, entropy_tendsto (debye_integral s a), ?_⟩
  · intro t ht
    simp only [debyeCapacity, debyeEntropy, lt_add_iff_pos_right]
    constructor <;> positivity
  · have hc : Continuous (debyeCapacity a) := by unfold debyeCapacity; fun_prop
    simpa [debyeCapacity] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds

/-- A pressure realization with coefficient 2 − p for 0 ≤ p ≤ 1. Its volume
derivative in temperature is t³, so its expansivity is t³ / V. -/
def debyeVolume (t p : ℝ) : ℝ := 2 - p + t ^ 4 / 4

theorem debye_pressure_maxwell (s : ℝ) {p : ℝ} (hp : p ∈ Icc 0 1) :
    (∀ t : ℝ, HasDerivAt (fun u => debyeVolume u p) (t ^ 3) t ∧
      HasDerivAt (fun q => debyeEntropy s (2 - q) t)
        (-(debyeVolume t p * (t ^ 3 / debyeVolume t p))) p) ∧
    Tendsto (fun t => t ^ 3 / debyeVolume t p) (𝓝[>] 0) (𝓝 0) := by
  have vpos (t : ℝ) : 0 < debyeVolume t p := by
    unfold debyeVolume
    linarith [hp.2, show 0 ≤ t ^ 4 by positivity]
  constructor
  · intro t
    constructor
    · unfold debyeVolume
      convert (((hasDerivAt_pow 4 t).div_const 4).const_add (2 - p)) using 1
      ring
    · have hd := (((hasDerivAt_id p).const_sub 2).mul_const (t ^ 3)).const_add s
      change HasDerivAt (fun q => s + (2 - q) * t ^ 3) (-1 * t ^ 3) p at hd
      have he : -(debyeVolume t p * (t ^ 3 / debyeVolume t p)) = -1 * t ^ 3 := by
        field_simp [(vpos t).ne']
      rw [he]
      exact hd
  · have hc : ContinuousAt (fun t => t ^ 3 / debyeVolume t p) 0 := by
      unfold debyeVolume at *
      fun_prop (disch := exact (vpos 0).ne')
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds

def coolingRatio (a b : ℝ) : ℝ := (a / b) ^ (1 / 3 : ℝ)

theorem coolingRatio_spec {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    0 < coolingRatio a b ∧ coolingRatio a b < 1 ∧ (coolingRatio a b) ^ 3 = a / b := by
  have h := div_pos ha (ha.trans hab)
  refine ⟨Real.rpow_pos_of_pos h _, Real.rpow_lt_one h.le ((div_lt_one (ha.trans hab)).mpr hab)
    (by norm_num), ?_⟩
  rw [coolingRatio, ← Real.rpow_mul_natCast h.le]
  norm_num

private theorem debye_isentropic {a b : ℝ} (ha : 0 < a) (hab : a < b) (s t : ℝ) :
    debyeEntropy s b (coolingRatio a b * t) = debyeEntropy s a t := by
  rw [debyeEntropy, debyeEntropy, mul_pow, (coolingRatio_spec ha hab).2.2]
  field_simp [(ha.trans hab).ne']

/-- Entropy conservation determines the exit temperature uniquely. -/
theorem debye_adiabat_temperature {a b t u : ℝ} (ha : 0 < a) (hab : a < b)
    (step : Adiabat (debyeEntropy s) (t, a) (u, b)) : u = coolingRatio a b * t := by
  have he := step.2.2.trans (debye_isentropic ha hab s t).symm
  change s + b * u ^ 3 = s + b * (coolingRatio a b * t) ^ 3 at he
  have hc := mul_left_cancel₀ (ha.trans hab).ne' (add_left_cancel he)
  exact (Odd.strictMono_pow (by decide : Odd 3)).injective hc

/-- After n cycles there are 2n elementary steps. Each isotherm changes the
coefficient from b to a, and each adiabat returns to b at the lower temperature. -/
theorem debye_geometric_cooling (s : ℝ) {a b t : ℝ} (ha : 0 < a) (hab : a < b) (ht : 0 < t) :
    (∀ n : ℕ, CoolingPath (debyeEntropy s) true (2 * n) (t, b) (coolingRatio a b ^ n * t, b) ∧
      0 < coolingRatio a b ^ n * t) ∧
    Tendsto (fun n : ℕ => coolingRatio a b ^ n * t) atTop (𝓝 0) := by
  obtain ⟨hr, hr1, _⟩ := coolingRatio_spec ha hab
  constructor
  · intro n
    induction n with
    | zero => simpa using And.intro (CoolingPath.start (E := debyeEntropy s) true (t, b)) ht
    | succ n ih =>
      let u := coolingRatio a b ^ n * t
      have hu : 0 < u := ih.2
      have iso : Isotherm (debyeEntropy s) (u, b) (u, a) :=
        ⟨rfl, add_lt_add_right (mul_lt_mul_of_pos_right hab (pow_pos hu 3)) s⟩
      have adi : Adiabat (debyeEntropy s) (u, a) (coolingRatio a b * u, b) :=
        ⟨(mul_pos hr hu).le, mul_lt_of_lt_one_left hu hr1, debye_isentropic ha hab s u⟩
      have next_temp : coolingRatio a b ^ (n + 1) * t = coolingRatio a b * u := by
        dsimp [u]
        ring
      rw [next_temp, Nat.mul_succ]
      exact ⟨(ih.1.isothermal iso).adiabatic adi, mul_pos hr hu⟩
  · simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr.le hr1).mul_const t

end
end FormalChem.Thermodynamics.ThirdLawNernst
