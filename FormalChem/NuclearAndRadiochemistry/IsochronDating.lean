module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Isochron dating

A stable reference isotope has constant inventory. Each parent decay removes one
parent atom and produces one daughter atom. The balance laws below apply after
closure. All ratios refer to the same reference isotope within each sample.

The lines used to test for a common initial ratio pass through the measured
points with the slope dictated by the common age. Fitting a line to noisy data
and estimating its slope error are statistical steps outside these balance laws.
The uncertainty calculation propagates a supplied slope error at fixed decay rate.

## Physical Scope
- Quantities use the units and types declared by this module.
- Positivity and regularity hypotheses mark its admissible regime.
- Equations follow the stated coordinates and constitutive conventions.
- Results cover the finite or asymptotic regime in their hypotheses.
- Behavior outside those hypotheses is not inferred by these results.
-/

@[expose] public section

namespace FormalChem.NuclearAndRadiochemistry.IsochronDating

open Set

/-- Inventories in a closed sample with one parent-daughter decay channel. -/
structure Sample (rate : ℝ) where
  /-- Parent abundance through time. -/
  parent : ℝ → ℝ
  /-- Daughter abundance through time. -/
  daughter : ℝ → ℝ
  /-- Abundance of the reference isotope. -/
  reference : ℝ
  /-- The reference abundance is positive. -/
  reference_pos : 0 < reference
  /-- Parent depletion law. -/
  parent_law : ∀ t ∈ Ici 0, HasDerivWithinAt parent (-(rate * parent t)) (Ici 0) t
  /-- Daughter production law. -/
  daughter_law : ∀ t ∈ Ici 0, HasDerivWithinAt daughter (rate * parent t) (Ici 0) t

noncomputable section

variable {rate t : ℝ} {ι : Type*}

/-- Parent abundance relative to the reference isotope. -/
def Sample.parentRatio (s : Sample rate) (u : ℝ) : ℝ := s.parent u / s.reference

/-- Daughter abundance relative to the reference isotope. -/
def Sample.daughterRatio (s : Sample rate) (u : ℝ) : ℝ := s.daughter u / s.reference

private theorem constant_on_elapsed_time {f : ℝ → ℝ}
    (hf : ∀ u ∈ Ici 0, HasDerivWithinAt f 0 (Ici 0) u) (ht : 0 ≤ t) : f t = f 0 := by
  apply constant_of_has_deriv_right_zero (a := 0) (b := t) _ _ t ⟨ht, le_rfl⟩
  · exact fun u hu => ((hf u hu.1).continuousWithinAt).mono Icc_subset_Ici_self
  · exact fun u hu => (hf u hu.1).mono (Ici_subset_Ici.mpr hu.1)

/-- Integrating the parent balance reconstructs the inventory at closure. -/
theorem parent_at_closure (s : Sample rate) (ht : 0 ≤ t) :
    s.parent 0 = s.parent t * Real.exp (rate * t) := by
  have h := constant_on_elapsed_time (f := fun u => s.parent u * Real.exp (rate * u))
    (fun u hu => by
      have he := ((hasDerivAt_id u).const_mul rate).exp
      convert (s.parent_law u hu).mul he.hasDerivWithinAt using 1 <;> simp [Pi.mul_def]
      ring) ht
  simpa using h.symm

/-- Conservation follows by adding the opposing balance laws. -/
theorem total_inventory_conserved (s : Sample rate) (ht : 0 ≤ t) :
    s.parent t + s.daughter t = s.parent 0 + s.daughter 0 := by
  apply constant_on_elapsed_time (f := fun u => s.parent u + s.daughter u) _ ht
  intro u hu
  simpa only [Pi.add_def, neg_add_cancel] using (s.parent_law u hu).add (s.daughter_law u hu)

/-- Daughter ingrowth in terms of the surviving parent. -/
theorem daughter_ingrowth (s : Sample rate) (ht : 0 ≤ t) :
    s.daughter t - s.daughter 0 = s.parent t * (Real.exp (rate * t) - 1) := by
  have h := total_inventory_conserved s ht
  rw [parent_at_closure s ht] at h
  linarith only [h]

/-- The present isotope ratios satisfy an affine relation. -/
theorem isotope_ratio_affine (s : Sample rate) (ht : 0 ≤ t) :
    s.daughterRatio t = s.daughterRatio 0 + (Real.exp (rate * t) - 1) * s.parentRatio t := by
  unfold Sample.daughterRatio Sample.parentRatio
  field_simp [s.reference_pos.ne']
  linarith only [daughter_ingrowth s ht]

/-- A common initial ratio characterizes the suite isochron. -/
theorem suite_isochron_iff (s : ι → Sample rate) (ht : 0 ≤ t) (b : ℝ) :
    (∀ i, (s i).daughterRatio 0 = b) ↔
      ∀ i, (s i).daughterRatio t = b + (Real.exp (rate * t) - 1) * (s i).parentRatio t := by
  simp only [isotope_ratio_affine _ ht, add_left_inj]

/-- The line through each observation with the physical slope is evaluated at x = 0. -/
theorem common_intercept_iff (s : ι → Sample rate) (ht : 0 ≤ t) (b : ℝ) :
    (∀ i, (s i).daughterRatio 0 = b) ↔
      ∀ i, (fun x : ℝ => (s i).daughterRatio t +
        (Real.exp (rate * t) - 1) * (x - (s i).parentRatio t)) 0 = b := by
  simp only [isotope_ratio_affine _ ht, zero_sub, mul_neg, add_neg_cancel_right]

/-- A secant through two different parent ratios determines the physical slope. -/
theorem slope_from_two_samples (a b : Sample rate) (ht : 0 ≤ t)
    (hc : a.daughterRatio 0 = b.daughterRatio 0) (hx : a.parentRatio t ≠ b.parentRatio t) :
    (a.daughterRatio t - b.daughterRatio t) / (a.parentRatio t - b.parentRatio t) =
      Real.exp (rate * t) - 1 := by
  rw [div_eq_iff (sub_ne_zero.mpr hx), isotope_ratio_affine a ht, isotope_ratio_affine b ht, hc]
  ring

/-- The isochron slope has the sign of the age. -/
theorem slope_nonneg_iff (hr : 0 < rate) :
    0 ≤ Real.exp (rate * t) - 1 ↔ 0 ≤ t := by
  rw [sub_nonneg, Real.one_le_exp_iff, mul_nonneg_iff_of_pos_left hr]

/-- Solve the slope equation before differentiating its inverse. -/
theorem age_from_slope_iff {m : ℝ} (hr : 0 < rate) (hm : 0 < 1 + m) :
    Real.exp (rate * t) - 1 = m ↔ t = Real.log (1 + m) / rate := by
  rw [eq_div_iff hr.ne']
  constructor
  · intro h
    rw [show 1 + m = Real.exp (rate * t) by linarith, Real.log_exp, mul_comm]
  · intro h
    rw [mul_comm, h, Real.exp_log hm]
    ring

/-- Two distinct parent ratios determine the age. -/
theorem age_from_two_samples (a b : Sample rate) (hr : 0 < rate) (ht : 0 ≤ t)
    (hc : a.daughterRatio 0 = b.daughterRatio 0) (hx : a.parentRatio t ≠ b.parentRatio t) :
    t = Real.log (1 + (a.daughterRatio t - b.daughterRatio t) /
      (a.parentRatio t - b.parentRatio t)) / rate := by
  rw [slope_from_two_samples a b ht hc hx]
  exact (age_from_slope_iff hr (by linarith [Real.exp_pos (rate * t)])).1 rfl

/-- Age sensitivity to the measured slope. -/
theorem age_hasDerivAt {m : ℝ} (hr : 0 < rate) (hm : 0 < 1 + m) :
    HasDerivAt (fun x : ℝ => Real.log (1 + x) / rate) (1 / (rate * (1 + m))) m := by
  have h := ((((hasDerivAt_id m).const_add 1).log hm.ne').div_const rate)
  convert h using 1
  · rfl
  · change 1 / (rate * (1 + m)) = 1 / (1 + m) / rate
    field_simp [hr.ne', hm.ne']

/-- Absolute first-order propagation for a nonnegative slope uncertainty. -/
theorem first_order_age_uncertainty {m sigma : ℝ} (hr : 0 < rate) (hm : 0 < 1 + m)
    (hs : 0 ≤ sigma) :
    |deriv (fun x : ℝ => Real.log (1 + x) / rate) m * sigma| = sigma / (rate * (1 + m)) := by
  rw [(age_hasDerivAt hr hm).deriv, abs_of_nonneg (mul_nonneg (by positivity) hs)]
  ring

/-- Exact age shift under a finite change in slope. -/
theorem finite_age_change {m delta : ℝ} (hm : 0 < 1 + m) (hd : 0 < 1 + (m + delta)) :
    Real.log (1 + (m + delta)) / rate - Real.log (1 + m) / rate =
      Real.log ((1 + (m + delta)) / (1 + m)) / rate := by
  rw [Real.log_div hd.ne' hm.ne', sub_div]

/-- Every strictly positive finite slope increment gives less than its tangent estimate. -/
theorem finite_age_change_lt_linear {m delta : ℝ} (hr : 0 < rate) (hm : 0 < 1 + m)
    (hd : 0 < delta) :
    Real.log (1 + (m + delta)) / rate - Real.log (1 + m) / rate <
      delta / (rate * (1 + m)) := by
  rw [finite_age_change hm (by linarith only [hd, hm])]
  have hq : 1 < (1 + (m + delta)) / (1 + m) := by
    rw [lt_div_iff₀ hm]
    linarith
  have hlog := Real.log_lt_sub_one_of_pos (lt_trans zero_lt_one hq) hq.ne'
  calc
    _ < ((1 + (m + delta)) / (1 + m) - 1) / rate := div_lt_div_of_pos_right hlog hr
    _ = _ := by field_simp; ring

private def closedSample (p d : ℝ) : Sample 1 where
  parent := fun u => p * Real.exp (-u)
  daughter := fun u => d + p - p * Real.exp (-u)
  reference := 1
  reference_pos := zero_lt_one
  parent_law := fun u _ => by
    convert (((hasDerivAt_id u).neg.exp.const_mul p).hasDerivWithinAt) using 1 <;> simp
  daughter_law := fun u _ => by
    convert ((hasDerivAt_const u (d + p)).sub
      ((hasDerivAt_id u).neg.exp.const_mul p)).hasDerivWithinAt using 1 <;> simp [Pi.sub_def]

/-- Even an exact line through arbitrarily many points can have a nonphysical slope. -/
theorem collinearity_without_common_initial :
    ∃ s : ℕ → Sample 1, (∀ n, (s n).daughterRatio 0 = 1 + (s n).parentRatio 0) ∧
      (∀ i j, (s i).parentRatio 0 = (s j).parentRatio 0 → i = j) ∧
      ¬ ∃ b, ∀ n, (s n).daughterRatio 0 = b := by
  refine ⟨fun n => closedSample n (1 + n), ?_, ?_, ?_⟩
  · simp [closedSample, Sample.daughterRatio, Sample.parentRatio]
  · simp [closedSample, Sample.parentRatio]
  · rintro ⟨b, hb⟩
    have h0 := hb 0
    have h1 := hb 1
    norm_num [closedSample, Sample.daughterRatio] at h0 h1
    linarith

end

end FormalChem.NuclearAndRadiochemistry.IsochronDating
