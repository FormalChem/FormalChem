import Papers.NH3SynthesisDeepTheory.Common

/-!
# Multimode isotope effects and temperature dependence

## ModelAssumptions

Mode energies are signed isotope differences. At one temperature a retained mode
and a positive scale can be fitted separately for each proposed mechanism.
Across temperatures the semiclassical intercept and energy difference are fixed.
The Wigner coefficients satisfy `0 < cD < cH`.
-/

namespace Papers.NH3SynthesisDeepTheory.MultiModeKIE

open Filter Set
open scoped Topology

noncomputable section

/-- Independent harmonic factors combine by adding their signed zero-point shifts. -/
theorem multimode_zpe_product_factorization (M : ℕ) (ΔE : Fin M → ℝ) (β : ℝ) :
    (∏ i, Real.exp (β * ΔE i)) = Real.exp (β * ∑ i, ΔE i) ∧
      (M = 1 → ∀ i : Fin M, (∏ j, Real.exp (β * ΔE j)) = Real.exp (β * ΔE i)) := by
  constructor
  · rw [Finset.mul_sum, Real.exp_sum]
  · intro h
    subst M
    intro i
    rw [Fin.prod_univ_one, Subsingleton.elim i 0]

/-- The finite spectator product, total fixed anharmonic shift and one signed retained mode. -/
def modeRatio (M : ℕ) (ΔE : Fin M → ℝ) (anh β δ : ℝ) : ℝ :=
  (∏ i, Real.exp (β * ΔE i)) * Real.exp (β * anh) * Real.exp (β * δ)

private theorem modeRatio_surjective_pos (M : ℕ) (ΔE : Fin M → ℝ) (anh β t : ℝ)
    (hβ : 0 < β) (ht : 0 < t) : ∃ δ, modeRatio M ΔE anh β δ = t := by
  let S := (∏ i, Real.exp (β * ΔE i)) * Real.exp (β * anh)
  have hS : 0 < S := mul_pos (Finset.prod_pos fun i _ => Real.exp_pos _) (Real.exp_pos _)
  refine ⟨Real.log (t / S) / β, ?_⟩
  change S * Real.exp (β * (Real.log (t / S) / β)) = t
  rw [mul_div_cancel₀ _ hβ.ne', Real.exp_log (div_pos ht hS), mul_div_cancel₀ _ hS.ne']

/-- Two vacant sites. At fixed nitrogen feed the nitrogen terms are absorbed into
the rate scale and the effective adsorption constant `K`. -/
def pureRate (k K p : ℝ) : ℝ := k / (1 + √(K * p)) ^ 2

/-- Replacing one vacancy by adsorbed H gives the additional dissociative load. -/
def assistedRate (k K p : ℝ) : ℝ := pureRate k K p * √(K * p)

/-- At a single pressure the pure channel uses reciprocal H and D adsorption loads.
The assisted channel keeps one adsorption constant and shifts the transition-state
coefficient. The fixed tunneling ratio multiplies the H rate in each channel.
Only a signed mode and a positive rate scale are fitted in each construction. -/
theorem multimode_single_temp_unidentifiable (M : ℕ) (ΔE : Fin M → ℝ)
    (anh Qt β₀ p K r₀ ρ : ℝ) (hQ : 0 < Qt) (hβ : 0 < β₀) (hp : 0 < p)
    (hK : 0 < K) (hr : 0 < r₀) (hρ : ρ ∈ Ioo (0 : ℝ) 1) :
    ∃ δeq δts kd ka : ℝ,
      let R := modeRatio M ΔE anh β₀
      let KH := √(R δeq) / p
      let KD := (√(R δeq))⁻¹ / p
      let kaH := Qt * R δts * ka
      let rdH := Qt * pureRate kd KH p
      let raH := assistedRate kaH K p
      0 < kd ∧ 0 < ka ∧ 0 < KH ∧ 0 < KD ∧ 0 < kaH ∧
      KH / KD = R δeq ∧ (1 ≤ Qt → KD < KH) ∧ kaH / ka = ρ ∧
      rdH = r₀ ∧ raH = r₀ ∧
      rdH / pureRate kd KD p = ρ ∧ raH / assistedRate ka K p = ρ := by
  obtain ⟨hρ₀, hρ₁⟩ := hρ
  let u := Qt / ρ
  have hu : 0 < u := div_pos hQ hρ₀
  obtain ⟨δeq, heq⟩ := modeRatio_surjective_pos M ΔE anh β₀ (u ^ 2) hβ (pow_pos hu 2)
  obtain ⟨δts, hts⟩ := modeRatio_surjective_pos M ΔE anh β₀ (ρ / Qt) hβ (div_pos hρ₀ hQ)
  let kd := r₀ * (1 + √u) ^ 2 / Qt
  let ka := r₀ * (1 + √(K * p)) ^ 2 / (ρ * √(K * p))
  have hkd : 0 < kd := by unfold kd; positivity
  have hka : 0 < ka := by unfold ka; positivity
  have hdH : Qt * pureRate kd (u / p) p = r₀ := by
    rw [pureRate, div_mul_cancel₀ _ hp.ne']
    unfold kd
    field_simp
  have hdD : pureRate kd (u⁻¹ / p) p = r₀ / ρ := by
    rw [pureRate, div_mul_cancel₀ _ hp.ne', Real.sqrt_inv]
    calc
      _ = r₀ * (√u) ^ 2 / Qt := by
        rw [show 1 + (√u)⁻¹ = (1 + √u) / √u by field_simp; ring]
        unfold kd
        field_simp
      _ = r₀ / ρ := by rw [Real.sq_sqrt hu.le]; unfold u; field_simp
  have haH : assistedRate (ρ * ka) K p = r₀ := by
    unfold assistedRate pureRate ka
    field_simp
  have haD : assistedRate ka K p = r₀ / ρ := by
    unfold assistedRate pureRate ka
    field_simp
  refine ⟨δeq, δts, kd, ka, ?_⟩
  dsimp only
  rw [heq, hts, Real.sqrt_sq hu.le, mul_div_cancel₀ _ hQ.ne', hdH, hdD, haH, haD]
  refine ⟨hkd, hka, div_pos hu hp, div_pos (inv_pos.mpr hu) hp, mul_pos hρ₀ hka,
    ?_, ?_, mul_div_cancel_right₀ _ hka.ne', rfl, rfl,
    div_div_cancel₀ hr.ne', div_div_cancel₀ hr.ne'⟩
  · field_simp
  · intro h
    have hu₁ : 1 < u := (one_lt_div hρ₀).2 (hρ₁.trans_le h)
    exact div_lt_div_of_pos_right ((inv_lt_one_of_one_lt₀ hu₁).trans hu₁) hp

/-- Ratio of the H and D Wigner corrections. -/
def wigner (cH cD β : ℝ) : ℝ :=
  (1 + cH * β ^ 2) / (1 + cD * β ^ 2)

def logWigner (cH cD β : ℝ) : ℝ := Real.log (wigner cH cD β)

theorem wigner_tunneling_strict_gt_one_and_limit (cH cD : ℝ)
    (hD : 0 < cD) (hHD : cD < cH) :
    (∀ β : ℝ, 0 < β → 1 < wigner cH cD β) ∧
      Tendsto (wigner cH cD) (𝓝[>] 0) (𝓝 1) := by
  constructor
  · intro β hβ
    exact (one_lt_div (by positivity : 0 < 1 + cD * β ^ 2)).2
      (add_lt_add_right (mul_lt_mul_of_pos_right hHD (pow_pos hβ 2)) 1)
  · have hc : ContinuousAt (wigner cH cD) 0 := by
      unfold wigner
      fun_prop (disch := norm_num)
    apply tendsto_nhdsWithin_of_tendsto_nhds
    simpa [wigner] using hc.tendsto

private theorem correction_hasDerivAt (c β : ℝ) :
    HasDerivAt (fun b => 1 + c * b ^ 2) (2 * c * β) β := by
  apply ((((hasDerivAt_id' β).fun_pow 2).const_mul c).const_add 1).congr_deriv
  norm_num
  ring

private theorem logWigner_hasDerivAt (cH cD β : ℝ) (hH : 0 < cH) (hD : 0 < cD) :
    HasDerivAt (logWigner cH cD)
      (2 * cH * β / (1 + cH * β ^ 2) - 2 * cD * β / (1 + cD * β ^ 2)) β := by
  have hlog : logWigner cH cD = fun b =>
      Real.log (1 + cH * b ^ 2) - Real.log (1 + cD * b ^ 2) := by
    funext b
    exact Real.log_div (by positivity) (by positivity)
  rw [hlog]
  exact ((correction_hasDerivAt cH β).log (by positivity)).fun_sub
    ((correction_hasDerivAt cD β).log (by positivity))

/-- The sign polynomial left after removing the positive factors from the curvature. -/
def wignerMargin (cH cD β : ℝ) : ℝ :=
  1 - (cH + cD) * β ^ 2 - 3 * cH * cD * β ^ 4

/-- The exact curvature test and a sufficient bound in terms of the H correction alone. -/
theorem wigner_log_second_deriv_exact_and_domain (cH cD β : ℝ)
    (hD : 0 < cD) (hHD : cD < cH) :
    deriv (deriv (logWigner cH cD)) β =
      2 * (cH - cD) * wignerMargin cH cD β /
        ((1 + cH * β ^ 2) ^ 2 * (1 + cD * β ^ 2) ^ 2) ∧
    (0 < deriv (deriv (logWigner cH cD)) β ↔ 0 < wignerMargin cH cD β) ∧
    (cH * β ^ 2 < 1 / 3 → 0 < deriv (deriv (logWigner cH cD)) β) := by
  have hH := hD.trans hHD
  have hfirst := funext fun b => (logWigner_hasDerivAt cH cD b hH hD).deriv
  have hd (c : ℝ) (hc : 0 < c) :=
    ((hasDerivAt_id' β).const_mul (2 * c)).fun_div (correction_hasDerivAt c β) (by positivity)
  have hsecond : deriv (deriv (logWigner cH cD)) β =
      2 * (cH - cD) * wignerMargin cH cD β /
        ((1 + cH * β ^ 2) ^ 2 * (1 + cD * β ^ 2) ^ 2) := by
    rw [hfirst, ((hd cH hH).fun_sub (hd cD hD)).deriv]
    rw [div_sub_div _ _ (by positivity) (by positivity)]
    unfold wignerMargin
    ring
  have hsign : 0 < deriv (deriv (logWigner cH cD)) β ↔ 0 < wignerMargin cH cD β := by
    rw [hsecond, div_pos_iff_of_pos_right (by positivity),
      mul_pos_iff_of_pos_left (mul_pos (by norm_num) (sub_pos.mpr hHD))]
  refine ⟨hsecond, hsign, fun hb => hsign.mpr ?_⟩
  have hdβ := (mul_le_mul_of_nonneg_right hHD.le (sq_nonneg β)).trans_lt hb
  have hm := mul_lt_mul_of_le_of_lt_of_nonneg_of_pos hb.le hdβ (by positivity) (by norm_num)
  unfold wignerMargin
  linarith only [hb, hdβ, hm]

/-- The independent real intercept `logA` parametrizes the positive prefactor `exp logA`. -/
def semiLogKIE (logA ΔE β : ℝ) : ℝ := logA + ΔE * β

private theorem semi_secant (logA ΔE u v : ℝ) (huv : u ≠ v) :
    (semiLogKIE logA ΔE v - semiLogKIE logA ΔE u) / (v - u) = ΔE := by
  apply (div_eq_iff (sub_ne_zero.mpr huv.symm)).2
  unfold semiLogKIE
  ring

/-- The reconstructed intercept and slope fit both observations and every fit equals them. -/
theorem two_temperature_kie_linear_inversion (β₁ β₂ y₁ y₂ : ℝ) (hβ : β₁ ≠ β₂) :
    let ΔE := (y₂ - y₁) / (β₂ - β₁)
    let logA := y₁ - ΔE * β₁
    semiLogKIE logA ΔE β₁ = y₁ ∧ semiLogKIE logA ΔE β₂ = y₂ ∧
      ∀ a e : ℝ, semiLogKIE a e β₁ = y₁ → semiLogKIE a e β₂ = y₂ → a = logA ∧ e = ΔE := by
  dsimp only
  refine ⟨sub_add_cancel _ _, ?_, ?_⟩
  · unfold semiLogKIE
    linear_combination div_mul_cancel₀ (y₂ - y₁) (sub_ne_zero.mpr hβ.symm)
  · intro a e h₁ h₂
    have he := semi_secant a e β₁ β₂ hβ
    rw [h₁, h₂] at he
    rw [he, ← h₁]
    exact ⟨(add_sub_cancel_right _ _).symm, rfl⟩

/-- A positive endpoint margin suffices for strict separation on the whole interval.
The semiclassical line has exactly equal adjacent secants. -/
theorem three_temperature_wigner_secant_separation (cH cD logA ΔE β₁ β₂ β₃ βmax : ℝ)
    (hD : 0 < cD) (hHD : cD < cH) (hmax : 0 < wignerMargin cH cD βmax)
    (h₁ : 0 < β₁) (h₁₂ : β₁ < β₂) (h₂₃ : β₂ < β₃) (h₃ : β₃ ≤ βmax) :
    let g := semiLogKIE logA ΔE
    let f := fun β => g β + logWigner cH cD β
    (f β₂ - f β₁) / (β₂ - β₁) < (f β₃ - f β₂) / (β₃ - β₂) ∧
      (g β₂ - g β₁) / (β₂ - β₁) = (g β₃ - g β₂) / (β₃ - β₂) := by
  have hH := hD.trans hHD
  have hconv : StrictConvexOn ℝ (Icc 0 βmax) (logWigner cH cD) := by
    apply strictConvexOn_of_deriv2_pos' (convex_Icc _ _)
    · exact fun β _ => (logWigner_hasDerivAt cH cD β hH hD).continuousAt.continuousWithinAt
    intro β hβ
    apply (wigner_log_second_deriv_exact_and_domain cH cD β hD hHD).2.1.mpr
    exact hmax.trans_le (sub_le_sub
      (sub_le_sub_left (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hβ.1 hβ.2 2)
        (by positivity)) 1)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hβ.1 hβ.2 4) (by positivity)))
  have h₁₃ := h₁₂.trans h₂₃
  have hs := hconv.slope_strict_mono_adjacent
    ⟨h₁.le, h₁₃.le.trans h₃⟩ ⟨(h₁.trans h₁₃).le, h₃⟩ h₁₂ h₂₃
  have hl := semi_secant logA ΔE β₁ β₂ h₁₂.ne
  have hr := semi_secant logA ΔE β₂ β₃ h₂₃.ne
  dsimp only
  refine ⟨?_, hl.trans hr.symm⟩
  rw [add_sub_add_comm, add_sub_add_comm, add_div, add_div, hl, hr]
  exact add_lt_add_right hs _

end
end Papers.NH3SynthesisDeepTheory.MultiModeKIE
