module

public import Chemlib.Foundations.Premises
public import Chemlib.Thermodynamics.EquationOfStateInterface
public import Chemlib.Thermodynamics.EquationOfStateInterface
public import Chemlib.Thermodynamics.VanDerWaals
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Virial expansion and the radial Mayer integral

The equation of state uses molar density. The microscopic Mayer integral uses
number density, so its coefficient is a volume per particle. The hard-core
diameter is twice the molecular radius. The square-well temperature law uses
inverse thermal energy β = 1/(k T).

Reference: E. A. Mason and T. H. Spurling, *The Virial Equation of State*
(1969), Chapter 2.

## Physical Scope
- Quantities use the units and types declared by this module.
- Positivity and regularity hypotheses mark its admissible regime.
- Equations follow the stated coordinates and constitutive conventions.
- Results cover the finite or asymptotic regime in their hypotheses.
- Behavior outside those hypotheses is not inferred by these results.
-/

@[expose] public section

namespace FormalChem.Thermodynamics.VirialExpansion

open Set Filter MeasureTheory Asymptotics
open scoped Topology
noncomputable section

/-- Dimensionless compressibility factor. -/
def compressibility (p V R T : ℝ) : ℝ := p * V / (R * T)

/-- Density form of the upstream EOS, extended to zero density by its ideal gas limit. -/
def vdwZ (a b R T ρ : ℝ) : ℝ := 1 / (1 - b * ρ) - a / (R * T) * ρ

/-- Second van der Waals virial coefficient. -/
def vdwSecond (a b R T : ℝ) : ℝ := b - a / (R * T)
/-- Third van der Waals virial coefficient. -/
def vdwThird (b : ℝ) : ℝ := b ^ 2
/-- Van der Waals Boyle temperature. -/
def vdwBoyle (a b R : ℝ) : ℝ := a / (R * b)

variable {a b R T ρ θ : ℝ}

/-- Pressure representation of the compressibility factor. -/
theorem compressibility_pressure_eq (hRT : R * T ≠ 0) (hρ : ρ ≠ 0) (hx : b * ρ < 1) :
    compressibility (Chemlib.Thermodynamics.VanDerWaals.pressure a b R T (1 / ρ)) (1 / ρ) R T =
      vdwZ a b R T ρ := by
  have hd := (sub_pos.mpr hx).ne'
  have hV : 1 / ρ - b = (1 - b * ρ) / ρ := by field_simp
  rw [compressibility, Chemlib.Thermodynamics.VanDerWaals.pressure, hV, vdwZ]
  field_simp [hρ, hd, (mul_ne_zero_iff.mp hRT).1, (mul_ne_zero_iff.mp hRT).2]

/-- Zero-density value of the van der Waals factor. -/
theorem vdwZ_zero : vdwZ a b R T 0 = 1 := by simp [vdwZ]

/-- Exact van der Waals remainder. -/
theorem vdwRemainder_eq (hx : b * ρ < 1) :
    vdwZ a b R T ρ - (1 + vdwSecond a b R T * ρ) = vdwThird b * ρ ^ 2 / (1 - b * ρ) := by
  unfold vdwZ vdwSecond vdwThird
  generalize a / (R * T) = d
  field_simp [(sub_pos.mpr hx).ne']
  ring

/-- The geometric series after removing its constant and linear terms. -/
theorem vdwTail_hasSum (h₀ : 0 ≤ b * ρ) (h₁ : b * ρ < 1) :
    HasSum (fun n : ℕ => b ^ (n + 2) * ρ ^ (n + 2))
      (vdwZ a b R T ρ - (1 + vdwSecond a b R T * ρ)) := by
  rw [vdwRemainder_eq h₁]
  have h := (hasSum_geometric_of_lt_one h₀ h₁).mul_left ((b * ρ) ^ 2)
  rw [mul_pow, ← div_eq_mul_inv] at h
  exact h.congr_fun fun n => by simp only [mul_pow, pow_add]; ring

/-- Virial expansion of the van der Waals factor. -/
theorem vdwExpansion (h₀ : 0 ≤ b * ρ) (h₁ : b * ρ < 1) :
    vdwZ a b R T ρ = 1 + vdwSecond a b R T * ρ + ∑' n : ℕ, b ^ (n + 2) * ρ ^ (n + 2) := by
  rw [(vdwTail_hasSum h₀ h₁).tsum_eq]
  ring

/-- The second coefficient vanishes at the Boyle temperature. -/
theorem vdwSecond_at_boyle (M : Chemlib.Thermodynamics.VanDerWaals.VanDerWaalsParameters a b R) :
    vdwSecond a b R (vdwBoyle a b R) = 0 := by
  unfold vdwSecond vdwBoyle
  field_simp [M.attraction_pos.ne', M.excludedVolume_pos.ne', M.gasConstant_pos.ne']
  ring

/-- Temperature dependence of the sign of the second coefficient. -/
theorem vdwSecond_sign
    (M : Chemlib.Thermodynamics.VanDerWaals.VanDerWaalsParameters a b R)
    (hT : 0 < T) :
    (vdwSecond a b R T < 0 ↔ T < vdwBoyle a b R) ∧
    (0 < vdwSecond a b R T ↔ vdwBoyle a b R < T) := by
  obtain ⟨_, hb, hR⟩ := M
  unfold vdwSecond vdwBoyle
  rw [sub_neg, sub_pos, lt_div_iff₀ (mul_pos hR hT), lt_div_iff₀ (mul_pos hR hb),
    div_lt_iff₀ (mul_pos hR hT), div_lt_iff₀ (mul_pos hR hb)]
  simp [mul_comm, mul_left_comm]

/-- Absolute value of the van der Waals remainder. -/
theorem vdwAbsRemainder_eq (hx : b * ρ < 1) :
    |vdwZ a b R T ρ - (1 + vdwSecond a b R T * ρ)| = vdwThird b * ρ ^ 2 / (1 - b * ρ) := by
  rw [vdwRemainder_eq hx, abs_of_nonneg]
  exact div_nonneg (mul_nonneg (sq_nonneg b) (sq_nonneg ρ)) (sub_nonneg.mpr hx.le)

/-- Bound on the absolute remainder. -/
theorem vdwAbsRemainder_bound (hρ : b * ρ ≤ θ) (hθ : θ < 1) :
    |vdwZ a b R T ρ - (1 + vdwSecond a b R T * ρ)| ≤ vdwThird b / (1 - θ) * ρ ^ 2 := by
  rw [vdwAbsRemainder_eq (hρ.trans_lt hθ), vdwThird]
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_left (by positivity) (sub_pos.mpr hθ) (by linarith)

/-- For positive excluded volume and positive density, the third coefficient alone
strictly underestimates the error from truncation after the linear term. -/
theorem vdwRemainder_gt_quadratic (hx : 0 < b * ρ) (h₁ : b * ρ < 1) :
    vdwThird b * ρ ^ 2 < vdwZ a b R T ρ - (1 + vdwSecond a b R T * ρ) := by
  rw [vdwRemainder_eq h₁, lt_div_iff₀ (sub_pos.mpr h₁), vdwThird, ← mul_pow]
  nlinarith [pow_pos hx 3]

private theorem eventually_dilute (b : ℝ) : ∀ᶠ ρ in 𝓝 (0 : ℝ), b * ρ < 1 :=
  (continuous_const.mul continuous_id).continuousAt.eventually_lt continuousAt_const (by simp)

/-- Error of the first-order approximation. -/
theorem vdwFirstOrder_error :
    (fun ρ => vdwZ a b R T ρ - (1 + vdwSecond a b R T * ρ)) =O[𝓝 0] (fun ρ : ℝ => ρ ^ 2) := by
  apply IsBigO.of_bound (vdwThird b / (1 - 1 / 2))
  filter_upwards [eventually_dilute (2 * b)] with ρ hρ
  simp only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ρ)]
  exact vdwAbsRemainder_bound (θ := 1 / 2) (by linarith) (by norm_num)

/-- After subtraction of the quadratic term the vdW remainder is of cubic order. -/
theorem vdwCubicRemainder :
    (fun ρ => vdwZ a b R T ρ - (1 + vdwSecond a b R T * ρ + vdwThird b * ρ ^ 2))
      =O[𝓝 0] (fun ρ : ℝ => ρ ^ 3) := by
  have hc : ContinuousAt (fun ρ : ℝ => b ^ 3 / (1 - b * ρ)) 0 :=
    continuousAt_const.div (continuousAt_const.sub (continuousAt_const.mul continuousAt_id))
      (by change (1 : ℝ) - b * 0 ≠ 0; simp)
  have h := (hc.tendsto.isBigO_one ℝ).mul (isBigO_refl (fun ρ : ℝ => ρ ^ 3) (𝓝 0))
  apply h.congr' _ (Eventually.of_forall fun _ => one_mul _)
  filter_upwards [eventually_dilute b] with ρ hρ
  rw [← sub_sub, vdwRemainder_eq hρ, vdwThird]
  field_simp [(sub_pos.mpr hρ).ne']
  ring

/-- Dilute limit of the normalized remainder. -/
theorem vdwAbsRemainder_limit :
    Tendsto (fun ρ => |vdwZ a b R T ρ - (1 + vdwSecond a b R T * ρ)| / ρ ^ 2)
      (𝓝[≠] 0) (𝓝 (vdwThird b)) := by
  have hc : ContinuousAt (fun ρ : ℝ => vdwThird b / (1 - b * ρ)) 0 :=
    continuousAt_const.div (continuousAt_const.sub (continuousAt_const.mul continuousAt_id))
      (by change (1 : ℝ) - b * 0 ≠ 0; simp)
  have h := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ))
  simp only [mul_zero, sub_zero, div_one] at h
  apply h.congr'
  filter_upwards [(eventually_dilute b).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
    with ρ hρ hn
  have hn' : ρ ≠ 0 := hn
  rw [vdwAbsRemainder_eq hρ]
  field_simp [hn', (sub_pos.mpr hρ).ne']

/-- A nonpositive convergent tail gives a signed one-sided bound. -/
theorem remainder_le_of_nonpositive_tail {z B C : ℝ} {c : ℕ → ℝ} (hρ : 0 ≤ ρ)
    (hc : ∀ n, c n ≤ 0)
    (hs : HasSum (fun n : ℕ => c n * ρ ^ (n + 3)) (z - (1 + B * ρ + C * ρ ^ 2))) :
    z - (1 + B * ρ) ≤ C * ρ ^ 2 := by
  have h : ∑' n : ℕ, c n * ρ ^ (n + 3) ≤ 0 :=
    tsum_nonpos fun n => mul_nonpos_of_nonpos_of_nonneg (hc n) (pow_nonneg hρ (n + 3))
  rw [hs.tsum_eq] at h
  linarith

/-- The Boltzmann weight minus one for a finite pair potential. -/
def mayer (β : ℝ) (u : ℝ → ℝ) (r : ℝ) : ℝ := Real.exp (-β * u r) - 1

/-- Radial integral for the second coefficient. -/
def radialSecond (f : ℝ → ℝ) : ℝ := -2 * Real.pi * ∫ r in Ici (0 : ℝ), f r * r ^ 2

/-- Second coefficient from a pair potential. -/
def pairSecond (β : ℝ) (u : ℝ → ℝ) : ℝ := radialSecond (mayer β u)

/-- The Mayer function is nonpositive for repulsion. -/
theorem mayer_nonpos {β v : ℝ} (hβ : 0 ≤ β) (hv : 0 ≤ v) :
    Real.exp (-β * v) - 1 ≤ 0 :=
  sub_nonpos.mpr (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hβ) hv))

/-- An integrable radial Mayer function for a repulsive potential gives a finite,
nonnegative second virial coefficient. -/
theorem pairSecond_nonneg {β : ℝ} {u : ℝ → ℝ} (hβ : 0 ≤ β) (hu : ∀ r ≥ 0, 0 ≤ u r)
    (hi : IntegrableOn (fun r => mayer β u r * r ^ 2) (Ici 0)) :
    0 ≤ pairSecond β u := by
  apply mul_nonneg_of_nonpos_of_nonpos (by nlinarith [Real.pi_pos] : -2 * Real.pi ≤ 0)
  apply le_trans _ (integral_zero (μ := volume.restrict (Ici (0 : ℝ))) (G := ℝ)).le
  apply integral_mono_ae hi (integrable_zero ℝ ℝ _)
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ici (a := (0 : ℝ)))] with r hr
  exact mul_nonpos_of_nonpos_of_nonneg (mayer_nonpos hβ (hu r hr)) (sq_nonneg r)

/-- Monotonicity of the second coefficient in the potential. -/
theorem pairSecond_mono {β : ℝ} {u v : ℝ → ℝ} (hβ : 0 ≤ β) (huv : ∀ r ≥ 0, u r ≤ v r)
    (hu : IntegrableOn (fun r => mayer β u r * r ^ 2) (Ici 0))
    (hv : IntegrableOn (fun r => mayer β v r * r ^ 2) (Ici 0)) :
    pairSecond β u ≤ pairSecond β v := by
  apply mul_le_mul_of_nonpos_left _ (by nlinarith [Real.pi_pos] : -2 * Real.pi ≤ 0)
  apply integral_mono_ae hv hu
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ici (a := (0 : ℝ)))] with r hr
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg r)
  exact sub_le_sub_right (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left (huv r hr) (neg_nonpos.mpr hβ))) 1

/-- A layer with constant Mayer value on the half-open radial interval [l,h). -/
def layer (l h c : ℝ) : ℝ → ℝ := (Ico l h).indicator (fun _ => c)

private theorem layer_integrable (l h c : ℝ) :
    Integrable (fun r => layer l h c r * r ^ 2) := by
  simp only [layer, ← indicator_mul_left (Ico l h) (fun _ => c) (fun r => r ^ 2)]
  apply IntegrableOn.integrable_indicator _ measurableSet_Ico
  exact ((continuous_const.mul (continuous_id.pow 2)).integrableOn_Icc).mono_set Ico_subset_Icc_self

private theorem layer_integral {l h : ℝ} (hl : 0 ≤ l) (hlh : l ≤ h) (c : ℝ) :
    (∫ r in Ici (0 : ℝ), layer l h c r * r ^ 2) = c * (h ^ 3 - l ^ 3) / 3 := by
  simp only [layer, ← indicator_mul_left (Ico l h) (fun _ => c) (fun r => r ^ 2)]
  have hsub : Ico l h ⊆ Ici 0 := fun _ hr => hl.trans hr.1
  rw [setIntegral_indicator measurableSet_Ico, inter_eq_right.mpr hsub,
    integral_const_mul, integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le hlh,
    integral_pow]
  norm_num
  ring

/-- The Boltzmann weight vanishes in the impenetrable core. -/
def hardSphereMayer (σ : ℝ) : ℝ → ℝ := layer 0 σ (-1)

/-- Volume of one spherical molecule. -/
def molecularVolume (σ : ℝ) : ℝ := (4 * Real.pi / 3) * (σ / 2) ^ 3

/-- Hard-sphere second coefficient. -/
theorem hardSphere_second {σ : ℝ} (hσ : 0 ≤ σ) :
    radialSecond (hardSphereMayer σ) = (2 * Real.pi / 3) * σ ^ 3 ∧
    radialSecond (hardSphereMayer σ) = 4 * molecularVolume σ := by
  rw [radialSecond, hardSphereMayer, layer_integral le_rfl hσ]
  unfold molecularVolume
  constructor <;> ring

/-- The square-well shell has potential −ε between σ and λσ. -/
def squareWellMayer (σ lam β ε r : ℝ) : ℝ :=
  hardSphereMayer σ r + layer σ (lam * σ) (Real.exp (β * ε) - 1) r

/-- Square-well second coefficient. -/
theorem squareWell_second {σ lam : ℝ} (hσ : 0 ≤ σ) (hlam : 1 ≤ lam) (β ε : ℝ) :
    radialSecond (squareWellMayer σ lam β ε) =
      (2 * Real.pi / 3) * σ ^ 3 * (1 - (lam ^ 3 - 1) * (Real.exp (β * ε) - 1)) := by
  have hs : σ ≤ lam * σ := by simpa using mul_le_mul_of_nonneg_right hlam hσ
  simp only [radialSecond, squareWellMayer, hardSphereMayer, add_mul]
  rw [integral_add (layer_integrable ..).integrableOn (layer_integrable ..).integrableOn,
    layer_integral le_rfl hσ, layer_integral hσ hs]
  ring

/-- Square-well coefficient as a function of temperature. -/
def squareWellSecondAt (σ lam ε k T : ℝ) : ℝ :=
  radialSecond (squareWellMayer σ lam (1 / (k * T)) ε)

/-- Boyle temperature of the square well. -/
def squareWellBoyle (lam ε k : ℝ) : ℝ := ε / (k * Real.log (1 + 1 / (lam ^ 3 - 1)))

variable {σ lam ε k : ℝ}

private theorem shell_factor_pos (hlam : 1 < lam) : 0 < lam ^ 3 - 1 := by
  simpa using (pow_lt_pow_left₀ hlam zero_le_one (by decide : 3 ≠ 0))

/-- Temperature monotonicity of the square-well coefficient. -/
theorem squareWell_strictMono (hσ : 0 < σ) (hlam : 1 < lam) (hε : 0 < ε) (hk : 0 < k) :
    StrictMonoOn (squareWellSecondAt σ lam ε k) (Ioi 0) := by
  intro s hs t _ht hst
  unfold squareWellSecondAt
  rw [squareWell_second hσ.le hlam.le, squareWell_second hσ.le hlam.le]
  apply mul_lt_mul_of_pos_left _ (by positivity)
  apply sub_lt_sub_left
  apply mul_lt_mul_of_pos_left _ (shell_factor_pos hlam)
  apply sub_lt_sub_right
  apply Real.exp_lt_exp.mpr
  exact mul_lt_mul_of_pos_right (div_lt_div_of_pos_left one_pos (mul_pos hk hs)
    (mul_lt_mul_of_pos_left hst hk)) hε

/-- Uniqueness of the square-well Boyle temperature. -/
theorem squareWell_boyle_unique (hσ : 0 < σ) (hlam : 1 < lam) (hε : 0 < ε) (hk : 0 < k) :
    0 < squareWellBoyle lam ε k ∧
    ∀ T > 0, squareWellSecondAt σ lam ε k T = 0 ↔ T = squareWellBoyle lam ε k := by
  have hd := shell_factor_pos hlam
  have harg : 1 < 1 + 1 / (lam ^ 3 - 1) := by linarith [one_div_pos.mpr hd]
  have hlog := Real.log_pos harg
  have hB : 0 < squareWellBoyle lam ε k := div_pos hε (mul_pos hk hlog)
  have he : 1 / (k * squareWellBoyle lam ε k) * ε = Real.log (1 + 1 / (lam ^ 3 - 1)) := by
    unfold squareWellBoyle
    field_simp [hk.ne', hε.ne', hlog.ne']
  have hz : squareWellSecondAt σ lam ε k (squareWellBoyle lam ε k) = 0 := by
    rw [squareWellSecondAt, squareWell_second hσ.le hlam.le, he, Real.exp_log (by linarith)]
    field_simp [hd.ne']
    ring
  refine ⟨hB, fun T hT => ⟨fun h => ?_, fun e => e ▸ hz⟩⟩
  exact (squareWell_strictMono hσ hlam hε hk).injOn hT hB (h.trans hz.symm)

variable {Z : ℝ → ℝ} {B C : ℝ}

/-- Taylor expansion in density. -/
theorem density_taylor (hZ : ContDiffAt ℝ 2 Z 0) (h₀ : Z 0 = 1) (h₁ : deriv Z 0 = B)
    (h₂ : deriv (deriv Z) 0 = 2 * C) :
    (fun ρ => Z ρ - (1 + B * ρ + C * ρ ^ 2)) =o[𝓝 0] (fun ρ : ℝ => ρ ^ 2) := by
  obtain ⟨s, hs, hCs⟩ := hZ.contDiffOn le_rfl (by simp)
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp hs
  have hmem : (0 : ℝ) ∈ Metric.ball 0 δ := Metric.mem_ball_self hδ
  have ht := taylor_isLittleO (convex_ball (0 : ℝ) δ) hmem (hCs.mono hsub)
  rw [nhdsWithin_eq_nhds.mpr (Metric.ball_mem_nhds 0 hδ)] at ht
  have hp (x : ℝ) : taylorWithinEval Z 2 (Metric.ball 0 δ) 0 x = 1 + B * x + C * x ^ 2 := by
    rw [taylorWithinEval_succ, taylorWithinEval_succ, taylor_within_zero_eval]
    norm_num [iteratedDerivWithin_of_isOpen Metric.isOpen_ball hmem, iteratedDeriv_succ,
      h₀, h₁, h₂, smul_eq_mul]
    ring
  simpa only [hp, sub_zero] using ht

/-- Density error of the first-order approximation. -/
theorem density_firstOrder_error (hZ : ContDiffAt ℝ 2 Z 0) (h₀ : Z 0 = 1) (h₁ : deriv Z 0 = B)
    (h₂ : deriv (deriv Z) 0 = 2 * C) :
    (fun ρ => Z ρ - (1 + B * ρ)) =O[𝓝 0] (fun ρ : ℝ => ρ ^ 2) := by
  have h := (density_taylor hZ h₀ h₁ h₂).isBigO.add
    ((isBigO_refl (fun ρ : ℝ => ρ ^ 2) (𝓝 0)).const_mul_left C)
  exact h.congr (fun _ => by ring) (fun _ => rfl)

/-- Dilute limit of the absolute density remainder. -/
theorem density_absRemainder_limit (hZ : ContDiffAt ℝ 2 Z 0) (h₀ : Z 0 = 1) (h₁ : deriv Z 0 = B)
    (h₂ : deriv (deriv Z) 0 = 2 * C) :
    Tendsto (fun ρ => |Z ρ - (1 + B * ρ)| / ρ ^ 2) (𝓝[≠] 0) (𝓝 |C|) := by
  have h := ((density_taylor hZ h₀ h₁ h₂).tendsto_div_nhds_zero.mono_left
    (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ))).add_const C
  rw [zero_add] at h
  apply h.abs.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx' : x ≠ 0 := hx
  calc
    _ = |(Z x - (1 + B * x)) / x ^ 2| := by
      congr 1
      field_simp [hx']
      ring
    _ = _ := by rw [abs_div, abs_of_nonneg (sq_nonneg x)]

open Chemlib.Foundations.Premises Chemlib.Foundations.Units
open Chemlib.Thermodynamics.EquationOfStateClass
open Chemlib.Thermodynamics.EquationOfStateClass
open Chemlib.Thermodynamics.VanDerWaals (VanDerWaalsFluid)

/-- Molar density is reciprocal molar volume, in moles per cubic metre. -/
def molarDensity (v : Quantity MolarVolume) : Quantity Concentration :=
  Quantity.cast (by dim_eq) v.inv

/-- Write the interface compressibility as a function of molar density. -/
@[chemlib_simp] theorem vdw_compressibility (m : VanDerWaalsFluid)
    (t : PositiveTemperature) (v : Quantity MolarVolume) (hv : m.b < v.value) :
    compressibilityFactor m t.T v.value =
      vdwZ m.a m.b m.R t.T (molarDensity v).value := by
  have hp := m.b_pos.trans hv
  have hx : m.b * (1 / v.value) < 1 := by
    rwa [← mul_div_assoc, mul_one, div_lt_one hp]
  have h := compressibility_pressure_eq (a := m.a) (mul_pos m.R_pos t.T_pos).ne'
    (one_div_ne_zero hp.ne') hx
  rw [one_div_one_div, one_div] at h
  exact h

/-- Exact error of the linear density approximation for a dimensioned molar state. -/
theorem molarState_virial_error {m : VanDerWaalsFluid} (s : MolarState m) :
    let c := (molarDensity s.v).value
    s.zQ.value - (1 + vdwSecond m.a m.b (EquationOfState.gasConstant m) s.t.value * c) =
      vdwThird m.b * c ^ 2 / (1 - m.b * c) := by
  have hv : m.b < s.v.value := s.hv
  rw [s.zQ_value, vdw_compressibility m ⟨_, s.ht⟩ s.v hv]
  apply vdwRemainder_eq
  change m.b * s.v.value⁻¹ < 1
  rwa [← div_eq_mul_inv, div_lt_one (m.b_pos.trans hv)]

end
end FormalChem.Thermodynamics.VirialExpansion
