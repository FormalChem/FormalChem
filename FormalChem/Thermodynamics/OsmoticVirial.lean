module

public import Chemlib.Foundations.Premises
public import Chemlib.Thermodynamics.EquationOfStateInterface
public import Chemlib.Thermodynamics.EquationOfStateInterface
public import FormalChem.Thermodynamics.VirialExpansion
public import FormalChem.Thermodynamics.ColligativeProperties
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Osmotic virial expansion

At fixed solvent chemical potential, the grand pressure is measured in units of
`k T`; its logarithmic activity derivative is the solute number density. Spatial
integrals use ordinary three-dimensional volume. Thus the particle coefficient
has units of volume and its molar counterpart is multiplied by Avogadro's number.

The two cluster remainders are controlled on the physical (positive activity)
side. We use a local C² extension of the grand pressure to construct an actual
inverse branch and to give the pressure an ordinary derivative at the origin.
McMillan and Mayer, J. Chem. Phys. 13 (1945), 276–305.

## Physical Scope
- Quantities use the units and types declared by this module.
- Positivity and regularity hypotheses mark its admissible regime.
- Equations follow the stated coordinates and constitutive conventions.
- Results cover the finite or asymptotic regime in their hypotheses.
- Behavior outside those hypotheses is not inferred by these results.
-/

@[expose] public section

namespace FormalChem.Thermodynamics.OsmoticVirial

open Set Filter Asymptotics MeasureTheory
open scoped Topology

noncomputable section

/-- Three-dimensional displacement space. -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- Mayer function of a pair interaction. -/
def mayer (β : ℝ) (w : Space → ℝ) (x : Space) : ℝ := Real.exp (-β * w x) - 1

/-- Second cluster integral. -/
def cluster (f : Space → ℝ) : ℝ := (∫ x, f x) / 2

/-- Second osmotic virial coefficient. -/
def secondVirial (f : Space → ℝ) : ℝ := -(∫ x, f x) / 2

/-- Particle density from the activity derivative. -/
def density (p : ℝ → ℝ) (z : ℝ) : ℝ := z * deriv p z

/-- Activity expansion through the two-particle cluster, with differentiable
thermodynamics near the vacuum. The density remainder is specified separately
because a pointwise cubic bound alone cannot be differentiated. -/
structure ClusterExpansion (f : Space → ℝ) where
  /-- Reduced grand pressure. -/
  grand : ℝ → ℝ
  /-- Integrable Mayer function. -/
  integrable : Integrable f
  /-- Regularity of the grand pressure. -/
  smooth : ContDiffAt ℝ 2 grand 0
  /-- Low-activity pressure expansion. -/
  pressure_series :
    (fun z => grand z - z - cluster f * z ^ 2) =O[𝓝[>] 0] (fun z => z ^ 3)
  /-- Low-activity density expansion. -/
  density_series :
    (fun z => density grand z - z - 2 * cluster f * z ^ 2) =O[𝓝[>] 0] (fun z => z ^ 3)

variable {f : Space → ℝ} (s : ClusterExpansion f)

private lemma cubic_quadratic :
    (fun z : ℝ => z ^ 3) =O[𝓝[>] 0] (fun z => z ^ 2) :=
  ((isLittleO_pow_pow (by decide : 2 < 3)).mono nhdsWithin_le_nhds).isBigO

private lemma grand_linear :
    (fun z => s.grand z - z) =o[𝓝[>] 0] (fun z => z) := by
  have h := (s.pressure_series.trans cubic_quadratic).add
    ((isBigO_refl (fun z : ℝ => z ^ 2) (𝓝[>] 0)).const_mul_left (cluster f))
  exact (h.congr_left (f₂ := fun z => s.grand z - z) (fun z => by ring)).trans_isLittleO
    ((isLittleO_pow_id one_lt_two).mono nhdsWithin_le_nhds)

private lemma grand_zero : s.grand 0 = 0 := by
  have h := (grand_linear s).tendsto_zero_of_tendsto
    (show Tendsto (fun z : ℝ => z) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds)
  exact tendsto_nhds_unique (s.smooth.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (by simpa using h.add (show Tendsto (fun z : ℝ => z) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds))

private lemma grand_derivative : HasDerivAt s.grand 1 0 := by
  have hw : HasDerivWithinAt s.grand 1 (Ioi 0) 0 := by
    simpa [hasDerivWithinAt_iff_isLittleO, grand_zero s] using grand_linear s
  have hd := (s.smooth.differentiableAt (by decide)).hasDerivAt
  rwa [← hw.derivWithin (uniqueDiffWithinAt_Ioi 0), hd.hasDerivWithinAt.derivWithin
    (uniqueDiffWithinAt_Ioi 0)]

private lemma density_derivative : HasStrictDerivAt (density s.grand) 1 0 := by
  have h : ContDiffAt ℝ 1 (deriv s.grand) 0 := s.smooth.derivWithin (by decide)
  have hd := (hasStrictDerivAt_id (0 : ℝ)).mul (h.hasStrictDerivAt_deriv (by decide))
  change HasStrictDerivAt (id * deriv s.grand) 1 0
  simpa [(grand_derivative s).deriv] using hd

/-- Activity as a function of density on the branch through the vacuum. -/
@[no_expose] def activity : ℝ → ℝ := (density_derivative s).localInverse _ _ _ one_ne_zero

/-- Local inverse of the density map. -/
theorem activity_local_inverse :
    (∀ᶠ c in 𝓝 0, density s.grand (activity s c) = c) ∧
    (∀ᶠ z in 𝓝 0, activity s (density s.grand z) = z) := by
  exact ⟨by simpa [activity, density] using
    (density_derivative s).eventually_right_inverse one_ne_zero,
    (density_derivative s).eventually_left_inverse one_ne_zero⟩

private lemma activity_zero : activity s 0 = 0 := by
  simpa [density] using mem_of_mem_nhds (activity_local_inverse s).2

private lemma activity_derivative : HasDerivAt (activity s) 1 0 := by
  simpa [activity, density] using ((density_derivative s).to_localInverse one_ne_zero).hasDerivAt

private lemma activity_tendsto : Tendsto (activity s) (𝓝[>] 0) (𝓝[>] 0) := by
  have hd := activity_derivative s
  have hq : Tendsto (fun c => activity s c / c) (𝓝[>] 0) (𝓝 1) := by
    exact (hasDerivAt_iff_tendsto_slope_left_right.mp hd).2.congr fun c => by
      simp [slope_def_field, activity_zero]
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨by simpa [activity_zero] using hd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
  filter_upwards [hq.eventually_const_lt zero_lt_one, self_mem_nhdsWithin] with c hc hc'
  exact (div_pos_iff_of_pos_right hc').mp hc

private lemma activity_bound : activity s =O[𝓝[>] 0] (fun c => c) := by
  simpa [activity_zero] using (activity_derivative s).isBigO_sub.mono nhdsWithin_le_nhds

private lemma density_remainder :
    (fun c => c - activity s c - 2 * cluster f * activity s c ^ 2) =O[𝓝[>] 0] (fun c => c ^ 3) := by
  have h := (s.density_series.comp_tendsto (activity_tendsto s)).trans ((activity_bound s).pow 3)
  apply h.congr' _ .rfl
  filter_upwards [((activity_local_inverse s).1).filter_mono nhdsWithin_le_nhds] with c hc
  simp [Function.comp_apply, hc]

private lemma activity_square :
    (fun c => activity s c ^ 2 - c ^ 2) =O[𝓝[>] 0] (fun c => c ^ 3) := by
  have h := ((density_remainder s).trans cubic_quadratic).add
    (((activity_bound s).pow 2).const_mul_left (2 * cluster f))
  have h' := h.mul ((activity_bound s).add (isBigO_refl (fun c : ℝ => c) _))
  exact (h'.const_mul_left (-1)).congr (fun c => by ring) (fun c => by ring)

/-- Expansion of activity in density. -/
theorem activity_inversion :
    (fun c => activity s c - (c - 2 * cluster f * c ^ 2)) =O[𝓝[>] 0] (fun c => c ^ 3) := by
  exact (((density_remainder s).const_mul_left (-1)).sub
    ((activity_square s).const_mul_left (2 * cluster f))).congr_left (fun c => by ring)

/-- The quadratic coefficient after eliminating activity is the difference
of the pressure and density cluster coefficients. -/
theorem cluster_to_virial :
    (fun c => s.grand (activity s c) - c - (cluster f - 2 * cluster f) * c ^ 2)
      =O[𝓝[>] 0] (fun c => c ^ 3) := by
  have hp := (s.pressure_series.comp_tendsto (activity_tendsto s)).trans ((activity_bound s).pow 3)
  exact ((hp.add (activity_inversion s)).add ((activity_square s).const_mul_left (cluster f)))
    |>.congr_left (fun c => by simp only [Function.comp_apply]; ring)

/-- Osmotic pressure as a function of density. -/
def pressure (k T c : ℝ) : ℝ := k * T * s.grand (activity s c)

/-- The continuous extension of the reduced pressure at zero concentration. -/
def reduced (k T c : ℝ) : ℝ := if c = 0 then 1 else pressure s k T c / (k * T * c)

/-- Expansion of reduced osmotic pressure. -/
theorem reduced_expansion {k T : ℝ} (hk : 0 < k) (hT : 0 < T) :
    (fun c => pressure s k T c / (k * T * c) - (1 + secondVirial f * c))
      =O[𝓝[>] 0] (fun c => c ^ 2) := by
  have hn : ∀ᶠ c : ℝ in 𝓝[>] 0, c ≠ 0 := eventually_mem_nhdsWithin.mono fun _ h =>
      ne_of_gt (mem_Ioi.mp h)
  let g := fun c => pressure s k T c / (k * T * c) - (1 + secondVirial f * c)
  have h : (fun c => c * g c) =O[𝓝[>] 0] (fun c => c ^ 3) := by
    apply (cluster_to_virial s).congr' _ .rfl
    filter_upwards [hn] with c hc
    dsimp [g, pressure, secondVirial, cluster]
    field_simp [hk.ne', hT.ne', hc]
    ring
  apply ((isBigO_mul_iff_isBigO_div hn).mp h).congr' .rfl
  filter_upwards [hn] with c hc
  field_simp

/-- Osmotic pressure vanishes at zero density. -/
theorem pressure_zero (k T : ℝ) : pressure s k T 0 = 0 := by
  simp [pressure, activity_zero, grand_zero]

private lemma pressure_derivative (k T : ℝ) : HasDerivAt (pressure s k T) (k * T) 0 := by
  have h := (grand_derivative s).comp_of_eq 0 (activity_derivative s) (activity_zero s).symm
  unfold pressure
  simpa [pressure, Function.comp_def] using h.const_mul (k * T)

/-- For molar concentration, number density is `N * c` and `R = N * k`.
The initial slope agrees with the independently derived membrane law. -/
theorem molar_pressure_slope (N k T : ℝ) {V : ℝ} (hV : 0 < V) :
    deriv (fun c => pressure s k T (N * c)) 0 = (N * k) * T ∧
    deriv (fun c => pressure s k T (N * c)) 0 =
      deriv (fun c => ColligativeProperties.osmoticPressure (N * k) T V (V * c)) 0 := by
  have h := (pressure_derivative s k T).comp_of_eq 0 ((hasDerivAt_id (0 : ℝ)).const_mul N) (by simp)
  have he : deriv (fun c => pressure s k T (N * c)) 0 = (N * k) * T := by
    rw [show (N * k) * T = k * T * (N * 1) by ring]
    exact h.deriv
  exact ⟨he, he.trans (ColligativeProperties.vanTHoff_hasDerivAt (N * k) T hV).deriv.symm⟩

private lemma reduced_derivative {k T : ℝ} (hk : 0 < k) (hT : 0 < T) :
    HasDerivWithinAt (reduced s k T) (secondVirial f) (Ioi 0) 0 := by
  apply hasDerivWithinAt_iff_isLittleO.mpr
  apply ((reduced_expansion s hk hT).trans_isLittleO
    ((isLittleO_pow_id one_lt_two).mono nhdsWithin_le_nhds)).congr' _ _
  · filter_upwards [self_mem_nhdsWithin] with c hc
    simp [reduced, ne_of_gt (mem_Ioi.mp hc)]
    ring
  · simp

/-- Dilute van ’t Hoff limit. -/
theorem vanTHoff_limit {k T : ℝ} (hk : 0 < k) (hT : 0 < T) :
    Tendsto (fun c => pressure s k T c / (k * T * c)) (𝓝[>] 0) (𝓝 1) := by
  have h := (reduced_derivative s hk hT).continuousWithinAt.tendsto
  simp [reduced] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with c hc
  simp [reduced, ne_of_gt (mem_Ioi.mp hc)]

/-- McMillan–Mayer osmotic expansion. -/
theorem mcmillan_mayer {k T : ℝ} (hk : 0 < k) (hT : 0 < T) :
    derivWithin (reduced s k T) (Ioi 0) 0 = -cluster f ∧
    derivWithin (reduced s k T) (Ioi 0) 0 = -(∫ x, f x) / 2 := by
  rw [(reduced_derivative s hk hT).derivWithin (uniqueDiffWithinAt_Ioi 0)]
  simp [secondVirial, cluster, neg_div]

/-- Re-express the virial expansion per mole. Both the denominator and
the initial reduced slope acquire the same number-to-moles conversion. -/
theorem molar_reduced_expansion {N k T : ℝ} (hN : 0 < N) (hk : 0 < k) (hT : 0 < T) :
    (fun c => pressure s k T (N * c) / ((N * k) * T * c) - (1 + N * secondVirial f * c))
      =O[𝓝[>] 0] (fun c => c ^ 2) ∧
    derivWithin (fun c => reduced s k T (N * c)) (Ioi 0) 0 = N * secondVirial f := by
  have hm : MapsTo (fun c => N * c) (Ioi 0) (Ioi 0) := fun _ hc => mul_pos hN hc
  have hd := (hasDerivAt_id (0 : ℝ)).const_mul N
  have ht : Tendsto (fun c => N * c) (𝓝[>] 0) (𝓝[>] 0) := by
    simpa using hd.continuousAt.continuousWithinAt.tendsto_nhdsWithin hm
  constructor
  · have h := (reduced_expansion s hk hT).comp_tendsto ht
    have hb := ((isBigO_refl (fun c : ℝ => c) (𝓝[>] 0)).const_mul_left N).pow 2
    exact (h.trans hb).congr_left fun c => by simp only [Function.comp_apply]; ring
  · have h := (reduced_derivative s hk hT).comp_of_eq 0 hd.hasDerivWithinAt hm (by simp)
    simpa [Function.comp_def, mul_comm N] using h.derivWithin (uniqueDiffWithinAt_Ioi 0)

/-- The pair potential enters the observed slope through its Boltzmann weight. -/
theorem mayer_slope {w : Space → ℝ} {k T : ℝ} (hk : 0 < k) (hT : 0 < T)
    (model : ClusterExpansion (mayer (1 / (k * T)) w)) :
    derivWithin (reduced model k T) (Ioi 0) 0 =
      -(∫ x, Real.exp (-(1 / (k * T)) * w x) - 1) / 2 :=
  (mcmillan_mayer model hk hT).2

/-- Sign of the coefficient for repulsive interactions. -/
theorem repulsive_sign {β : ℝ} {w : Space → ℝ} (hβ : 0 < β)
    (hw : ∀ x, 0 ≤ w x) (hs : 0 < volume {x | 0 < w x}) (hi : Integrable (mayer β w)) :
    (∀ x, mayer β w x ≤ 0) ∧ 0 < secondVirial (mayer β w) := by
  have hf (x) : mayer β w x ≤ 0 :=
    sub_nonpos.mpr (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (hw x)))
  refine ⟨hf, ?_⟩
  have hsub : {x | 0 < w x} ⊆ Function.support (fun x => -mayer β w x) := by
    intro x hx
    exact ne_of_gt (neg_pos.mpr (sub_neg.mpr (Real.exp_lt_one_iff.mpr
      (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hβ) hx))))
  have h := (integral_pos_iff_support_of_nonneg (fun x => neg_nonneg.mpr (hf x)) hi.neg).2
    (hs.trans_le (measure_mono hsub))
  rw [integral_neg] at h
  exact div_pos h (by norm_num)

/-- Sign of the coefficient for attractive interactions. -/
theorem attractive_sign {β : ℝ} {w : Space → ℝ} (hβ : 0 < β)
    (hw : ∀ x, w x ≤ 0) (hs : 0 < volume {x | w x < 0}) (hi : Integrable (mayer β w)) :
    (∀ x, 0 ≤ mayer β w x) ∧ secondVirial (mayer β w) < 0 := by
  have hf (x) : 0 ≤ mayer β w x :=
    sub_nonneg.mpr (Real.one_le_exp_iff.mpr (mul_nonneg_of_nonpos_of_nonpos (by linarith) (hw x)))
  refine ⟨hf, ?_⟩
  have hsub : {x | w x < 0} ⊆ Function.support (mayer β w) := by
    intro x hx
    exact ne_of_gt (sub_pos.mpr (Real.one_lt_exp_iff.mpr
      (mul_pos_of_neg_of_neg (neg_lt_zero.mpr hβ) hx)))
  have h := (integral_pos_iff_support_of_nonneg hf hi).2 (hs.trans_le (measure_mono hsub))
  exact div_neg_of_neg_of_pos (neg_lt_zero.mpr h) (by norm_num)

/-- Direction of the deviation from ideal pressure. -/
theorem pressure_deviation {k T : ℝ} (hk : 0 < k) (hT : 0 < T) :
    (0 < secondVirial f → ∀ᶠ c in 𝓝[>] 0, k * T * c < pressure s k T c) ∧
    (secondVirial f < 0 → ∀ᶠ c in 𝓝[>] 0, pressure s k T c < k * T * c) := by
  have h := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp (reduced_derivative s hk hT)
  constructor
  · intro hb
    filter_upwards [h.eventually_const_lt hb, self_mem_nhdsWithin] with c hs hc
    have hc' : 0 < c := hc
    simp only [slope_def_field, reduced, hc'.ne', ↓reduceIte, sub_zero] at hs
    have he := sub_pos.mp ((div_pos_iff_of_pos_right hc').mp hs)
    simpa using (lt_div_iff₀ (mul_pos (mul_pos hk hT) hc')).mp he
  · intro hb
    filter_upwards [h.eventually_lt_const hb, self_mem_nhdsWithin] with c hs hc
    have hc' : 0 < c := hc
    simp only [slope_def_field, reduced, hc'.ne', ↓reduceIte, sub_zero] at hs
    have he := sub_neg.mp (by simpa only [zero_mul] using (div_lt_iff₀ hc').mp hs)
    simpa using (div_lt_iff₀ (mul_pos (mul_pos hk hT) hc')).mp he

private def ballTerm (r a : ℝ) : Space → ℝ := (Metric.ball 0 r).indicator fun _ => a

private lemma ballTerm_integrable (r a : ℝ) : Integrable (ballTerm r a) :=
  (integrableOn_const measure_ball_lt_top.ne).integrable_indicator
    measurableSet_ball

private lemma ballTerm_integral {r : ℝ} (hr : 0 ≤ r) (a : ℝ) :
    (∫ x, ballTerm r a x) = 4 * Real.pi / 3 * r ^ 3 * a := by
  rw [ballTerm, integral_indicator_const _ measurableSet_ball, measureReal_def,
    EuclideanSpace.volume_ball_fin_three, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hr, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
  ring

/-- Infinite core energy is encoded by a zero Boltzmann weight. -/
def hardSphereMayer (σ : ℝ) (x : Space) : ℝ := (if ‖x‖ < σ then 0 else 1) - 1

/-- Volume of a single sphere whose contact diameter is σ. -/
def particleVolume (σ : ℝ) : ℝ := 4 * Real.pi / 3 * (σ / 2) ^ 3

/-- Second coefficient for hard spheres. -/
theorem hardSphere_coefficient {σ : ℝ} (hσ : 0 ≤ σ) :
    secondVirial (hardSphereMayer σ) = -(∫ r in (0 : ℝ)..σ, (-1 * (4 * Real.pi)) * r ^ 2) / 2 ∧
    secondVirial (hardSphereMayer σ) = (2 * Real.pi / 3) * σ ^ 3 ∧
    secondVirial (hardSphereMayer σ) = 4 * particleVolume σ := by
  have he : hardSphereMayer σ = ballTerm σ (-1) := by
    funext x
    by_cases hx : ‖x‖ < σ <;> simp [hardSphereMayer, ballTerm, indicator, Metric.mem_ball, hx]
  rw [secondVirial, he, ballTerm_integral hσ, intervalIntegral.integral_const_mul, integral_pow]
  norm_num [particleVolume]
  exact ⟨by ring, by ring, by ring⟩

/-- Hard core for r < σ, well energy -ε up to λσ, zero energy beyond. -/
def squareWellMayer (σ L ε k T : ℝ) (x : Space) : ℝ :=
  (if ‖x‖ < σ then 0 else if ‖x‖ < L * σ then Real.exp (ε / (k * T)) else 1) - 1

/-- Second coefficient for a square well. -/
theorem squareWell_coefficient {σ L : ℝ} (hσ : 0 < σ) (hL : 1 < L) (ε k T : ℝ) :
    secondVirial (squareWellMayer σ L ε k T) =
      (2 * Real.pi / 3) * σ ^ 3 * (1 - (L ^ 3 - 1) * (Real.exp (ε / (k * T)) - 1)) := by
  let a := Real.exp (ε / (k * T))
  have hR : σ < L * σ := lt_mul_of_one_lt_left hσ hL
  have he : squareWellMayer σ L ε k T =
      (fun x => ballTerm (L * σ) (a - 1) x - ballTerm σ a x) := by
    funext x
    by_cases hx : ‖x‖ < σ
    · simp [squareWellMayer, ballTerm, indicator, Metric.mem_ball, hx, hx.trans hR, a]
    · by_cases hy : ‖x‖ < L * σ <;>
        simp [squareWellMayer, ballTerm, indicator, Metric.mem_ball, hx, hy, a]
  rw [secondVirial, he, integral_sub (ballTerm_integrable _ _) (ballTerm_integrable _ _),
    ballTerm_integral (hσ.trans hR).le, ballTerm_integral hσ.le]
  dsimp [a]
  ring

/-- Theta temperature of the square well. -/
def thetaTemperature (L ε k : ℝ) : ℝ := ε / (k * Real.log (1 + 1 / (L ^ 3 - 1)))

private lemma shell_pos {L : ℝ} (hL : 1 < L) : 0 < L ^ 3 - 1 := by
  have h := pow_lt_pow_left₀ hL (by norm_num) (by decide : 3 ≠ 0)
  simpa using sub_pos.mpr h

private lemma well_mono {σ L ε k : ℝ} (hσ : 0 < σ) (hL : 1 < L) (hε : 0 < ε) (hk : 0 < k) :
    StrictMonoOn (fun T => secondVirial (squareWellMayer σ L ε k T)) (Ioi 0) := by
  intro t ht u _hu htu
  simp only [squareWell_coefficient hσ hL]
  apply mul_lt_mul_of_pos_left _ (by positivity)
  apply sub_lt_sub_left
  apply mul_lt_mul_of_pos_left _ (shell_pos hL)
  apply sub_lt_sub_right
  apply Real.exp_lt_exp.mpr
  exact div_lt_div_of_pos_left hε (mul_pos hk ht) (mul_lt_mul_of_pos_left htu hk)

/-- Cancellation of the square-well coefficient at theta temperature. -/
theorem squareWell_theta {σ L ε k : ℝ} (hσ : 0 < σ) (hL : 1 < L) (hε : 0 < ε) (hk : 0 < k) :
    let B := fun T => secondVirial (squareWellMayer σ L ε k T)
    let θ := thetaTemperature L ε k
    0 < θ ∧ B θ = 0 ∧ ∀ T, 0 < T →
      (B T = 0 ↔ T = θ) ∧ (B T < 0 ↔ T < θ) ∧ (0 < B T ↔ θ < T) := by
  dsimp only
  have hd := shell_pos hL
  have ha : 1 < 1 + 1 / (L ^ 3 - 1) := by linarith [one_div_pos.mpr hd]
  have hl := Real.log_pos ha
  have ht : 0 < thetaTemperature L ε k := div_pos hε (mul_pos hk hl)
  have hex : ε / (k * thetaTemperature L ε k) = Real.log (1 + 1 / (L ^ 3 - 1)) := by
    unfold thetaTemperature
    field_simp [hk.ne', hl.ne', hε.ne']
  have hz : secondVirial (squareWellMayer σ L ε k (thetaTemperature L ε k)) = 0 := by
    rw [squareWell_coefficient hσ hL, hex, Real.exp_log (zero_lt_one.trans ha)]
    field_simp [hd.ne']
    ring
  refine ⟨ht, hz, fun T hT => ?_⟩
  have hm := well_mono hσ hL hε hk
  rw [← hz]
  exact ⟨hm.eq_iff_eq hT ht, hm.lt_iff_lt hT ht, hm.lt_iff_lt ht hT⟩

open Chemlib.Foundations.Premises Chemlib.Foundations.Units
open Chemlib.Thermodynamics.EquationOfStateClass

/-- With R = N k the molar factor equals reduced pressure at number density N/V. -/
theorem reduced_eq_compressibility {M : Type*} [EquationOfState M] (model : M)
    (temp : PositiveTemperature) (k : BoltzmannConstant) (v : Quantity MolarVolume)
    (hv : EquationOfState.minVolume model < v.value) {N : ℝ} (hN : 0 < N)
    (hR : EquationOfState.gasConstant model = N * k.kB)
    (hp : EquationOfState.pressure model temp.T v.value =
      pressure s k.kB temp.T (N / v.value)) :
    reduced s k.kB temp.T (N / v.value) = compressibilityFactor model temp.T v.value := by
  have hV := (EquationOfState.minVolume_nonneg model).trans_lt hv
  rw [reduced, ite_eq_right (div_pos hN hV).ne', compressibilityFactor, hp, hR]
  field_simp [k.kB_pos, temp.T_pos]

/-- The hard-sphere osmotic slope agrees with the radial gas-phase Mayer integral. -/
theorem hardSphere_molar_slope {σ N : ℝ} (hσ : 0 ≤ σ) (hN : 0 < N)
    (gas : ClusterExpansion (hardSphereMayer σ)) (k : BoltzmannConstant)
    (temp : PositiveTemperature) :
    derivWithin (fun c => reduced gas k.kB temp.T (N * c)) (Ioi 0) 0 =
      N * VirialExpansion.radialSecond (VirialExpansion.hardSphereMayer σ) := by
  rw [(molar_reduced_expansion gas hN k.kB_pos temp.T_pos).2,
    (hardSphere_coefficient hσ).2.1, (VirialExpansion.hardSphere_second hσ).1]

end
end FormalChem.Thermodynamics.OsmoticVirial
