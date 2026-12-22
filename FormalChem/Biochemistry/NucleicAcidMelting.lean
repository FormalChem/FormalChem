import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

/-!
# Two-state melting of a perfectly matched duplex

Only complete duplexes and random-coil single strands are populated. Hairpins,
mismatches and tertiary structures are outside this model. Concentrations and
monovalent salt activities are relative to their standard states. H and S are
standard *association* changes, constant over the transition; H is negative.
The fraction f counts strands in duplexes, so duplex concentration is C*f/2.

Reference: J. SantaLucia Jr., Proc. Natl. Acad. Sci. USA 95 (1998), 1460-1465.

## Physical scope

- The gas constant `R` is positive. Standard association enthalpy `H` is negative (J·mol⁻¹). Standard association entropy `S` and `R` use J·mol⁻¹·K⁻¹. The positive total strand concentration `C` is relative to `c° = 1 mol·L⁻¹`, and the statistical divisor `a` is 1 or 4.
- **Physical idealizations**: Models two-state bimolecular hybridization of perfectly matched duplexes and unstructured single strands (`selfComplementary_mass_action` for `a = 1`, `nonSelfComplementary_mass_action` for equimolar complementary strands `a = 4`) with unit activity coefficients, temperature-independent `H` and `S` (`ΔCp = 0` in `association`, `log_association`), and linear Beer–Lambert UV additivity (`absorbance_linear_melted`), excluding hairpins, mismatches, frayed intermediates, non-equimolar mixtures, and heat-capacity changes; monovalent salt dependence enters solely via `saltEntropy`, and sequence thermodynamics is modeled by additive dinucleotide steps (`nearestNeighbourTotal`).
- **Validity regime**: For positive temperature `T`, the dimensionless drive
  `q = 2 * (C / a) * association H S R T` is positive. For `H < 0`, a finite
  positive melting temperature requires `S + R * Real.log (C / a) < 0`,
  equivalently `C / a < Real.exp (-S / R)`. On this branch the melting
  temperature increases with concentration and, for a positive salt
  coefficient, with positive salt activity after the entropy correction.
  With `C = a * Real.exp x`, the branch condition is `S + R * x < 0` and
  the slope of reciprocal melting temperature with respect to `x` is `R / H`.
  The quartile transition from `f = 3/4` to `f = 1/4` has drive ratio `27`
  and reciprocal-temperature width `R * Real.log 27 / (-H)`.
- **Failure modes**: For exothermic association a zero denominator admits
  no finite midpoint, and a positive denominator gives a negative formal
  temperature. Neither case describes melting on the positive Kelvin axis.
  At `H = 0` the drive is independent of temperature. For `H > 0` the
  temperature dependence reverses. Non-positive concentrations, activities,
  statistical divisors and gas constants are outside the physical model.
  Only `a = 1` and `a = 4` correspond to the two mass-action laws derived here.
  Dropping `f ≤ 1` admits an additional unphysical quadratic root above one.
- **Regime-independent results**: `nearestNeighbour_gibbs_additive` is
  algebraic. The mass-action reductions and the optical mixing law require
  positive concentration and the stated balance or additivity assumptions.
  Recovery of the melted fraction also requires positive optical contrast.
  The quadratic root and sigmoid identities require `q > 0`, with `f ≤ 1`
  for uniqueness. At positive `R` and `T`, `log_association` allows arbitrary
  `H` and `S`. The reciprocal-temperature midpoint criterion requires only
  `H ≠ 0` in addition to positive `R`, `T`, `C` and `a`.
-/

namespace FormalChem.Biochemistry.NucleicAcidMelting

noncomputable section

/-- Association constant from standard Gibbs energy. -/
def association (H S R T : ℝ) : ℝ := Real.exp (-(H - T * S) / (R * T))

/-- At equilibrium the dimensionless drive q satisfies f = q*(1-f)^2.
The statistical divisor a is 1 for identical strands and 4 for equal
amounts of distinct complementary strands. -/
def drive (H S R C a T : ℝ) : ℝ := 2 * (C / a) * association H S R T

/-- Physical root of the bimolecular equilibrium equation. -/
def duplexFraction (q : ℝ) : ℝ :=
  (Real.sqrt (1 + 4 * q) - 1) / (Real.sqrt (1 + 4 * q) + 1)

/-- Melting temperature for exothermic association on the branch
`H < 0`, `S + R * Real.log (C / a) < 0`, with positive `R`, `C` and `a`.
The quotient has no physical interpretation at a zero denominator. -/
def meltingTemperature (H S R C a : ℝ) : ℝ := H / (S + R * Real.log (C / a))

/-- Mass action for two identical free strands and strand conservation. -/
theorem selfComplementary_mass_action {C u d K f : ℝ} (hC : 0 < C)
    (hmass : u + 2 * d = C) (hbound : 2 * d = C * f) (heq : d = K * u ^ 2) :
    f = 2 * C * K * (1 - f) ^ 2 := by
  have hu : u = C * (1 - f) := by linarith
  apply mul_left_cancel₀ hC.ne'
  linear_combination -hbound + 2 * heq + 2 * K * (u + C * (1 - f)) * hu

/-- Separate conservation of each complementary strand in an equimolar mixture. -/
theorem nonSelfComplementary_mass_action {C u v d K f : ℝ} (hC : 0 < C)
    (hu : u + d = C / 2) (hv : v + d = C / 2) (hbound : 2 * d = C * f)
    (heq : d = K * u * v) : f = 2 * (C / 4) * K * (1 - f) ^ 2 := by
  let w := C * (1 - f) / 2
  have hu' : u = w := by dsimp [w]; linarith
  have hv' : v = w := by dsimp [w]; linarith
  rw [hu', hv'] at heq
  apply mul_left_cancel₀ hC.ne'
  dsimp [w] at heq
  linear_combination -hbound + 2 * heq

/-- The smaller quadratic root is the unique physical fraction. -/
theorem mass_action_iff_duplexFraction {q f : ℝ} (hq : 0 < q) (hf : f ≤ 1) :
    f = q * (1 - f) ^ 2 ↔ f = duplexFraction q := by
  let s := Real.sqrt (1 + 4 * q)
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = 1 + 4 * q := Real.sq_sqrt (by linarith)
  have hp : 0 < s + 1 := by linarith
  change _ ↔ f = (s - 1) / (s + 1)
  rw [eq_div_iff hp.ne']
  constructor
  · intro heq
    have hfn : 0 ≤ f := heq ▸ mul_nonneg hq.le (sq_nonneg _)
    have he : (s * (1 - f)) ^ 2 = (1 + f) ^ 2 := by
      linear_combination (1 - f) ^ 2 * hs2 - 4 * heq
    have h := (sq_eq_sq₀ (mul_nonneg hs (sub_nonneg.mpr hf)) (by linarith : 0 ≤ 1 + f)).mp he
    linarith
  · intro he
    have h : s * (1 - f) = 1 + f := by linarith
    have he2 := congrArg (fun x : ℝ => x ^ 2) h
    linear_combination ((1 - f) ^ 2 * hs2 - he2) / 4

/-- Bounded sigmoid with log odds determined by the *free* strand activity.
Bimolecular mass action gives a nonlinear argument to the logistic function. -/
theorem duplexFraction_sigmoid {q : ℝ} (hq : 0 < q) :
    duplexFraction q = Real.sigmoid (Real.log ((Real.sqrt (1 + 4*q) - 1) / 2)) ∧
      0 < duplexFraction q ∧ duplexFraction q < 1 := by
  have hs : 1 < Real.sqrt (1 + 4*q) := by
    simpa using Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 1)
      (by linarith : 1 < 1 + 4*q)
  have hp : 0 < (Real.sqrt (1 + 4*q) - 1) / 2 := by linarith
  have he : duplexFraction q = Real.sigmoid (Real.log ((Real.sqrt (1 + 4*q) - 1) / 2)) := by
    rw [duplexFraction, Real.sigmoid_def, Real.exp_neg, Real.exp_log hp]
    field_simp [show Real.sqrt (1 + 4*q) - 1 ≠ 0 by linarith,
      show Real.sqrt (1 + 4*q) + 1 ≠ 0 by linarith]
    ring
  exact ⟨he, he ▸ Real.sigmoid_pos _, he ▸ Real.sigmoid_lt_one _⟩

/-- The van 't Hoff relation for positive gas constant and absolute temperature. -/
theorem log_association {H S R T : ℝ} (hR : 0 < R) (hT : 0 < T) :
    Real.log (association H S R T) = S / R - (H / R) * (1 / T) := by
  rw [association, Real.log_exp]
  field_simp
  ring

/-- Along the positive Kelvin axis an exothermic association melts strictly. -/
theorem duplexFraction_strictAnti_temperature {H S R C a : ℝ} (hH : H < 0)
    (hR : 0 < R) (hC : 0 < C) (ha : 0 < a) :
    StrictAntiOn (fun T => duplexFraction (drive H S R C a T)) (Set.Ioi 0) := by
  intro x hx y hy hxy
  have hlog : Real.log (association H S R y) < Real.log (association H S R x) := by
    rw [log_association hR hy, log_association hR hx]
    linarith only [mul_lt_mul_of_neg_left (one_div_lt_one_div_of_lt hx hxy) (div_neg_of_neg_of_pos hH hR)]
  have hk := (Real.log_lt_log_iff (Real.exp_pos _) (Real.exp_pos _)).mp hlog
  have hq := mul_lt_mul_of_pos_left hk (show 0 < 2 * (C / a) by positivity)
  have hqy : 0 < drive H S R C a y := by unfold drive association; positivity
  have hqx : 0 < drive H S R C a x := by unfold drive association; positivity
  change duplexFraction _ < duplexFraction _
  rw [(duplexFraction_sigmoid hqy).1, (duplexFraction_sigmoid hqx).1]
  apply Real.sigmoid_strictMono
  apply Real.log_lt_log
  · have h := Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 1)
        (by linarith : 1 < 1 + 4 * drive H S R C a y)
    rw [Real.sqrt_one] at h
    linarith
  · apply div_lt_div_of_pos_right _ (by norm_num)
    apply sub_lt_sub_right
    apply Real.sqrt_lt_sqrt (by positivity)
    change drive H S R C a y < drive H S R C a x at hq
    linarith

/-- Characterization in both directions, including the log-concentration slope. -/
theorem halfHybridised_iff_reciprocal_temperature {H S R C a T : ℝ}
    (hH : H ≠ 0) (hR : 0 < R) (hC : 0 < C) (ha : 0 < a) (hT : 0 < T) :
    duplexFraction (drive H S R C a T) = 1 / 2 ↔
      1 / T = S / H + (R / H) * Real.log (C / a) := by
  have hc := div_pos hC ha
  have hq : 0 < drive H S R C a T := by unfold drive association; positivity
  rw [eq_comm (a := duplexFraction _), ← mass_action_iff_duplexFraction hq (by norm_num)]
  have hlog := log_association (H := H) (S := S) hR hT
  have hprod := Real.log_mul hc.ne' (Real.exp_pos (-(H - T * S) / (R * T))).ne'
  change Real.log (C / a * association H S R T) = _ at hprod
  change _ = Real.log (C / a) + Real.log (association H S R T) at hprod
  rw [hlog] at hprod
  unfold drive
  constructor
  · intro h
    have he : C / a * association H S R T = 1 := by linarith
    rw [he, Real.log_one] at hprod
    field_simp [hH, hT.ne', hR.ne'] at hprod ⊢
    linear_combination hprod
  · intro h
    have hz : Real.log (C / a * association H S R T) = 0 := by
      rw [hprod, h]
      field_simp [hH, hR.ne']
      ring
    have he := congrArg Real.exp hz
    rw [Real.exp_log (show 0 < C / a * association H S R T from mul_pos hc (Real.exp_pos _)), Real.exp_zero] at he
    linarith

/-- For identical strands, half hybridisation at positive temperature implies
the midpoint law with divisor one and forces a nonzero denominator. -/
theorem selfComplementary_melting {H S R C T u d : ℝ} (hH : H < 0)
    (hR : 0 < R) (hC : 0 < C) (hT : 0 < T) (hm : u + 2*d = C)
    (hf : 2*d = C * (1/2)) (hk : d = association H S R T * u^2) :
    1/T = S/H + (R/H) * Real.log C ∧ T = meltingTemperature H S R C 1 := by
  have h := selfComplementary_mass_action hC hm hf hk
  have hq : 0 < drive H S R C 1 T := by unfold drive association; positivity
  have he := (mass_action_iff_duplexFraction hq (by norm_num : (1:ℝ)/2 ≤ 1)).mp
    (by simpa [drive] using h)
  have hi := (halfHybridised_iff_reciprocal_temperature hH.ne hR hC (by norm_num) hT).mp he.symm
  simp only [div_one] at hi
  refine ⟨hi, ?_⟩
  unfold meltingTemperature
  rw [div_one]
  field_simp [hT.ne', hH.ne] at hi
  apply (eq_div_iff (show S + R * Real.log C ≠ 0 by
    intro hz; apply hH.ne; linear_combination hi + T * hz)).2
  linear_combination -hi

/-- For equimolar complementary strands, half hybridisation at positive
temperature implies the midpoint law with divisor four and forces a nonzero
denominator. -/
theorem nonSelfComplementary_melting {H S R C T u v d : ℝ} (hH : H < 0)
    (hR : 0 < R) (hC : 0 < C) (hT : 0 < T) (hu : u+d = C/2) (hv : v+d = C/2)
    (hf : 2*d = C * (1/2)) (hk : d = association H S R T * u*v) :
    1/T = S/H + (R/H) * Real.log (C/4) ∧ T = meltingTemperature H S R C 4 := by
  have h := nonSelfComplementary_mass_action hC hu hv hf hk
  have hq : 0 < drive H S R C 4 T := by unfold drive association; positivity
  have he := (mass_action_iff_duplexFraction hq (by norm_num : (1:ℝ)/2 ≤ 1)).mp h
  have hi := (halfHybridised_iff_reciprocal_temperature hH.ne hR hC (by norm_num) hT).mp he.symm
  refine ⟨hi, ?_⟩
  unfold meltingTemperature
  field_simp [hT.ne', hH.ne] at hi
  apply (eq_div_iff (show S + R * Real.log (C/4) ≠ 0 by
    intro hz; apply hH.ne; linear_combination hi + T * hz)).2
  linear_combination -hi

/-- At log concentration `x = log (C / a)` on the positive-temperature
branch, the reciprocal melting temperature has slope `R / H`. -/
theorem reciprocalMelting_log_slope {H S R a : ℝ} (hH : H < 0)
    (_hR : 0 < R) (ha : 0 < a) (x : ℝ) (hx : S + R * x < 0) :
    HasDerivAt (fun z => 1 / meltingTemperature H S R (a * Real.exp z) a) (R/H) x := by
  have hd : HasDerivAt (fun z : ℝ => (S + R * z) / H) (R / H) x := by
    simpa using (((hasDerivAt_id x).const_mul R).const_add S).div_const H
  apply hd.congr_of_eventuallyEq
  have hcont : ContinuousAt (fun z : ℝ => S + R * z) x := by fun_prop
  filter_upwards [hcont.eventually_lt_const hx] with z hz
  change S + R * z < 0 at hz
  rw [meltingTemperature, mul_div_cancel_left₀ _ ha.ne', Real.log_exp]
  apply (div_eq_iff (div_ne_zero hH.ne hz.ne)).mpr
  field_simp [hH.ne, hz.ne]

/-- Increasing total strand concentration stabilizes either type of duplex. -/
theorem meltingTemperature_strictMono_concentration {H S R a : ℝ}
    (hH : H < 0) (hR : 0 < R) (ha : 0 < a) :
    StrictMonoOn (fun C => meltingTemperature H S R C a)
      {C | 0 < C ∧ S + R * Real.log (C/a) < 0} := by
  intro x hx y hy hxy
  change H / _ < H / _
  rw [← neg_div_neg_eq H _, ← neg_div_neg_eq H _]
  apply div_lt_div_of_pos_left (neg_pos.mpr hH) (neg_pos.mpr hy.2)
  apply neg_lt_neg
  exact add_lt_add_right (mul_lt_mul_of_pos_left
    (Real.log_lt_log (div_pos hx.1 ha) (div_lt_div_of_pos_right hxy ha)) hR) _

/-- Logarithmic correction to the association entropy for positive monovalent
counterion activity.
The coefficient can include the number of nearest-neighbour steps. -/
def saltEntropy (S coefficient activity : ℝ) : ℝ := S + coefficient * Real.log activity

/-- With positive gas constant, concentration and statistical divisor, a
positive salt coefficient raises the melting temperature as salt activity
increases within the positive-temperature branch. -/
theorem meltingTemperature_strictMono_salt {H S R C a coefficient : ℝ}
    (hH : H < 0) (_hR : 0 < R) (_hC : 0 < C) (_ha : 0 < a) (hk : 0 < coefficient) :
    StrictMonoOn (fun I => meltingTemperature H (saltEntropy S coefficient I) R C a)
      {I | 0 < I ∧ saltEntropy S coefficient I + R * Real.log (C/a) < 0} := by
  intro x hx y hy hxy
  change H / _ < H / _
  rw [← neg_div_neg_eq H _, ← neg_div_neg_eq H _]
  apply div_lt_div_of_pos_left (neg_pos.mpr hH) (neg_pos.mpr hy.2)
  apply neg_lt_neg
  exact add_lt_add_left (add_lt_add_right
    (mul_lt_mul_of_pos_left (Real.log_lt_log hx.1 hxy) hk) _) _

/-- Each step uses adjacent bases of one strand, read in order. Its perfectly
matched partner is implicit. The offset includes terminal and symmetry terms. -/
def nearestNeighbourTotal {Base : Type*} {n : ℕ} (strand : Fin (n+1) → Base)
    (offset : ℝ) (step : Base → Base → ℝ) : ℝ :=
  offset + ∑ i : Fin n, step (strand i.castSucc) (strand i.succ)

/-- Enthalpy and entropy step sums induce a free-energy sum on the same steps. -/
theorem nearestNeighbour_gibbs_additive {Base : Type*} {n : ℕ} (strand : Fin (n+1) → Base)
    (H₀ S₀ T : ℝ) (h s : Base → Base → ℝ) :
    nearestNeighbourTotal strand H₀ h - T * nearestNeighbourTotal strand S₀ s =
      nearestNeighbourTotal strand (H₀ - T*S₀) (fun b c => h b c - T * s b c) := by
  simp only [nearestNeighbourTotal, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

/-- Between 75 and 25 percent hybridisation the mass-action drives have ratio
27. The exact reciprocal-temperature width scales as the inverse enthalpy
magnitude; the Kelvin width also carries the two endpoint temperatures. -/
theorem transitionWidth_quartiles {H S R C a cold hot : ℝ} (hH : H < 0)
    (hR : 0 < R) (hC : 0 < C) (ha : 0 < a) (hc : 0 < cold) (hh : 0 < hot)
    (hcold : duplexFraction (drive H S R C a cold) = 3/4)
    (hhot : duplexFraction (drive H S R C a hot) = 1/4) :
    1/cold - 1/hot = R * Real.log 27 / (-H) ∧
      hot - cold = cold * hot * (R * Real.log 27 / (-H)) := by
  have hq (t : ℝ) (_ht : 0 < t) : 0 < drive H S R C a t := by unfold drive association; positivity
  have h1 := (mass_action_iff_duplexFraction (hq cold hc) (by norm_num : (3:ℝ)/4 ≤ 1)).mpr hcold.symm
  have h2 := (mass_action_iff_duplexFraction (hq hot hh) (by norm_num : (1:ℝ)/4 ≤ 1)).mpr hhot.symm
  have he : association H S R cold = 27 * association H S R hot := by
    apply mul_left_cancel₀ (show 2 * (C/a) ≠ 0 by positivity)
    unfold drive at h1 h2
    linear_combination -16 * h1 + 48 * h2
  have hk : 0 < association H S R hot := Real.exp_pos _
  have hl := congrArg Real.log he
  rw [Real.log_mul (by norm_num) hk.ne', log_association hR hc,
    log_association hR hh] at hl
  have hw : 1/cold - 1/hot = R * Real.log 27 / (-H) := by
    field_simp [hc.ne', hh.ne', hR.ne', hH.ne] at hl ⊢
    linear_combination -hl
  refine ⟨hw, ?_⟩
  rw [← hw]
  field_simp

/-- Beer-Lambert addition per unit path length. With hyperchromic contrast,
the concentration-normalized absorbance increases with melted fraction, and
subtracting the duplex baseline and dividing by the contrast recovers it. -/
theorem absorbance_linear_melted {C u d melted coilExt duplexExt : ℝ} (hC : 0 < C)
    (hm : u + 2*d = C) (hf : u = C * melted) :
    let signal := (coilExt*u + duplexExt*d)/C
    let baseline := duplexExt/2
    signal = baseline + (coilExt - baseline) * melted ∧
      (baseline < coilExt →
        StrictMono (fun f : ℝ => baseline + (coilExt - baseline)*f) ∧
        (signal - baseline)/(coilExt - baseline) = melted) := by
  dsimp only
  have he : (coilExt*u + duplexExt*d)/C =
      duplexExt/2 + (coilExt - duplexExt/2) * melted := by
    apply (div_eq_iff hC.ne').2
    linear_combination (duplexExt/2) * hm + (coilExt - duplexExt/2) * hf
  refine ⟨he, fun h => ⟨fun _ _ hxy =>
    add_lt_add_right (mul_lt_mul_of_pos_left hxy (sub_pos.mpr h)) _, ?_⟩⟩
  rw [he]
  apply (div_eq_iff (sub_ne_zero.mpr h.ne')).2
  ring

end

end FormalChem.Biochemistry.NucleicAcidMelting
