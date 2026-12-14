import Papers.NH3SynthesisDeepTheory.NitrogenaseFeMoCo
import Papers.NH3SynthesisDeepTheory.DynamicInterfaceAndNonCHE
import Papers.NH3SynthesisDeepTheory.SubsurfaceAndDynamicEnsemble
import Papers.NH3SynthesisDeepTheory.MultiModeKIE
import Papers.NH3SynthesisDeepTheory.CertifiedIntervalKernel

/-! # Ammonia synthesis deep theory -/

namespace Papers.NH3SynthesisDeepTheory

open Set Filter
open scoped Topology NNReal

noncomputable section

/-! ## Nitrogenase electron balance and ATP coupling -/

section

open NitrogenaseFeMoCo

theorem lt_mandatory_eight_electron_stoichiometry (f : ℝ) (hf : 0 ≤ f) :
    ltElectrons f = 8 + 2 * f ∧
    bioFE f = 6 / (8 + 2 * f) ∧
    bioFE f ≤ 3 / 4 ∧
    StrictAntiOn bioFE (Ici 0) ∧
    (bioFE f = 3 / 4 ↔ f = 0) :=
  NitrogenaseFeMoCo.lt_mandatory_eight_electron_stoichiometry f hf

theorem lt_atp_coupling_floor (nATP f extra : ℝ)
    (hn : 2 ≤ nATP) (hf : 0 ≤ f) (hextra : 0 ≤ extra) :
    let total := nATP * (8 + 2 * f) + extra
    16 ≤ total ∧ (total = 16 ↔ nATP = 2 ∧ f = 0 ∧ extra = 0) :=
  NitrogenaseFeMoCo.lt_atp_coupling_floor nATP f extra hn hf hextra

theorem re_oa_thermodynamic_rescue (ΔGre ΔGbind : ℝ) :
    (ΔGre + ΔGbind ≤ 0 ↔ ΔGre ≤ -ΔGbind) ∧
    (0 < ΔGbind → ΔGre ≤ -ΔGbind → -ΔGbind < 0 ∧ ΔGre + ΔGbind ≤ 0) :=
  NitrogenaseFeMoCo.re_oa_thermodynamic_rescue ΔGre ΔGbind

theorem re_oa_h2_inhibition_monotone (pN₂ kf kr kcat : ℝ)
    (hp : 0 < pN₂) (hf : 0 < kf) (hr : 0 < kr) (hc : 0 < kcat) :
    (∀ pH₂ ∈ Ioi (0 : ℝ), n2Occupancy pN₂ kf kr pH₂ ∈ Ioo (0 : ℝ) 1) ∧
    StrictAntiOn (turnover pN₂ kf kr kcat) (Ioi 0) ∧
    Tendsto (turnover pN₂ kf kr kcat) atTop (𝓝 0) :=
  NitrogenaseFeMoCo.re_oa_h2_inhibition_monotone pN₂ kf kr kcat hp hf hr hc

theorem re_oa_d2_hd_stoichiometry_bound (rD₂ rHD re rOther : ℝ)
    (hD₂ : re = 2 * rD₂ + rOther) (hH : re = rHD + rOther)
    (he : 0 < re) (ho : 0 ≤ rOther) :
    rHD = 2 * rD₂ ∧ rHD / re ≤ 1 ∧ (rHD / re = 1 ↔ rOther = 0) :=
  NitrogenaseFeMoCo.re_oa_d2_hd_stoichiometry_bound rD₂ rHD re rOther hD₂ hH he ho

theorem atp_conformational_ratchet_window (W ΔGATP F ΔGbare : ℝ)
    (hW : 0 < W) (hcap : W ≤ 2 * |ΔGATP|) (hF : 0 < F) (hbare : 0 < ΔGbare) :
    0 < W / F ∧ W / F ≤ 2 * |ΔGATP| / F ∧
    (ΔGbare - W < 0 ↔ 0 < ΔGbare ∧ ΔGbare < W) :=
  NitrogenaseFeMoCo.atp_conformational_ratchet_window W ΔGATP F ΔGbare hW hcap hF hbare

end

/-! ## Dynamic interfaces, non-CHE barriers and chemical looping -/

section

open DynamicInterfaceAndNonCHE

theorem dynamic_sei_parabolic_flux_and_fe (L₀ D κ c₀ η α A Kₕ Kₙ : ℝ)
    (hL₀ : 0 < L₀) (hD : 0 < D) (hκ : 0 < κ) (hc₀ : 0 < c₀)
    (hη : 0 ≤ η) (hα : 0 < α) (hA : 0 < A) (hKₕ : 0 ≤ Kₕ) (hKₙ : 0 ≤ Kₙ) :
    StrictAntiOn (protonSupply L₀ D κ c₀) (Ici 0) ∧
    StrictMonoOn (fun t => instantaneousFE η α (protonSupply L₀ D κ c₀ t)) (Ici 0) ∧
    (∀ t ∈ Ici (0 : ℝ), instantaneousFE η α (protonSupply L₀ D κ c₀ t) < 1 / (1 + η)) ∧
    StrictAntiOn (fun t => ammoniaCurrent A Kₕ Kₙ (protonSupply L₀ D κ c₀ t)) (Ici 0) :=
  DynamicInterfaceAndNonCHE.dynamic_sei_parabolic_flux_and_fe L₀ D κ c₀ η α A Kₕ Kₙ hL₀ hD hκ hc₀ hη
    hα hA hKₕ hKₙ

theorem finite_li_inventory_cumulative_fe_bound (Qtot QN Qrec η h : ℝ)
    (hη : 0 ≤ η) (hh : h ∈ Ico (0 : ℝ) 1)
    (hN : 0 < (1 + η) * QN) (htot : (1 + η) * QN ≤ Qtot)
    (hrec : Qrec ≤ (1 - h) * QN) :
    Qrec / Qtot ≤ (1 - h) / (1 + η) ∧ (0 < h → Qrec / Qtot < 1 / (1 + η)) :=
  DynamicInterfaceAndNonCHE.finite_li_inventory_cumulative_fe_bound Qtot QN Qrec η h hη hh hN htot
    hrec

theorem non_che_stark_ph_weighted_shift (P : PCET) (E ΔpH : ℝ)
    (ha₁ : 0 < P.a₁) (ha₂ : 0 < P.a₂) :
    IsLeast (range (P.barrier E ΔpH)) (P.minimum E ΔpH) ∧
    P.minimum E ΔpH = P.minimum 0 0 - P.effective.μ * E -
      P.effective.α * E ^ 2 / 2 + P.effective.c * ΔpH :=
  DynamicInterfaceAndNonCHE.non_che_stark_ph_weighted_shift P E ΔpH ha₁ ha₂

theorem non_che_overpotential_common_mode_invariance (P : PCET) (U₀ : ℝ) (eq : StarkResponse)
    (ha₁ : 0 < P.a₁) (ha₂ : 0 < P.a₂) :
    ((∀ E ΔpH, P.floor U₀ eq E ΔpH = P.floor U₀ eq 0 0) ↔
      P.effective.μ = eq.μ ∧ P.effective.α = eq.α ∧ P.effective.c = eq.c) ∧
    (P.first = eq → P.second = eq → ∀ E ΔpH, P.floor U₀ eq E ΔpH = P.floor U₀ eq 0 0) :=
  DynamicInterfaceAndNonCHE.non_che_overpotential_common_mode_invariance P U₀ eq ha₁ ha₂

theorem non_che_bounded_field_breakthrough_iff (P : PCET) (U₀ : ℝ) (eq : StarkResponse)
    (M : ℝ) (ha₁ : 0 < P.a₁) (ha₂ : 0 < P.a₂) (hM : 0 < M) :
    let f := fun E => P.floor U₀ eq E 0
    let μ := P.effective.μ - eq.μ
    let α := P.effective.α - eq.α
    let D := Icc (-M) M
    let reduces := ∃ E ∈ D, f E < f 0
    (∀ E, f E - f 0 = -μ * E - α * E ^ 2 / 2) ∧
    (α = 0 → (reduces ↔ μ ≠ 0) ∧ IsGreatest ((fun E => f 0 - f E) '' D) (|μ| * M)) ∧
    (α < 0 → StrictConvexOn ℝ D f ∧
      let c := max (-M) (min M (μ / |α|))
      c ∈ D ∧ (∀ E ∈ D, f c ≤ f E ∧ (f E = f c ↔ E = c)) ∧ (reduces ↔ μ ≠ 0)) ∧
    (0 < α → StrictConcaveOn ℝ D f ∧ ∃ b ∈ D, (b = -M ∨ b = M) ∧
      f b < f 0 ∧ f 0 - f b = |μ| * M + α * M ^ 2 / 2 ∧ ∀ E ∈ D, f b ≤ f E) ∧
    (reduces ↔ μ ≠ 0 ∨ 0 < α) :=
  DynamicInterfaceAndNonCHE.non_che_bounded_field_breakthrough_iff P U₀ eq M ha₁ ha₂ hM

theorem hydride_imide_amide_stoichiometric_closure :
    Chemlib.Foundations.Stoichiometry.ElementBalanced loopAtoms
      (Matrix.of fun s r => loopChange r s) ∧
    loopChange .nitridation + loopChange .imideHydrogenation = loopChange .net ∧
    (1 : ℤ) • loopChange .nitridation + (2 : ℤ) • loopChange .amideFormation +
      (2 : ℤ) • loopChange .amideHydrogenation = loopChange .net :=
  DynamicInterfaceAndNonCHE.hydride_imide_amide_stoichiometric_closure

/-- Logical equivalence for a two-stage window: `max (ΔG₁ T₁ P₁) (ΔG₂ T₂ P₂) < 0`
holds iff both stage free energies are separately negative (`max_lt_iff`). No
inter-stage cycle work or thermodynamic coupling between the two stages is modeled here. -/
theorem chemical_looping_decoupling_window (ΔG₁ ΔG₂ : ℝ → ℝ → ℝ) (T₁ P₁ T₂ P₂ : ℝ) :
    max (ΔG₁ T₁ P₁) (ΔG₂ T₂ P₂) < 0 ↔ ΔG₁ T₁ P₁ < 0 ∧ ΔG₂ T₂ P₂ < 0 :=
  DynamicInterfaceAndNonCHE.chemical_looping_decoupling_window ΔG₁ ΔG₂ T₁ P₁ T₂ P₂

theorem alkali_promoter_work_function_barrier_shift (Φ k E₀ γ : ℝ)
    (hΦ : 0 < Φ) (hk : 0 < k) (hγ : 0 < γ) :
    StrictMonoOn (workFunctionShift Φ k) (Icc 0 1) ∧
    StrictConcaveOn ℝ (Icc 0 1) (workFunctionShift Φ k) ∧
    (∀ θ ∈ Icc (0 : ℝ) 1,
      deriv (deriv (workFunctionShift Φ k)) θ = -2 * k * Φ / (1 + k * θ) ^ 3 ∧
      deriv (deriv (workFunctionShift Φ k)) θ < 0) ∧
    StrictAntiOn (promotedBarrier E₀ γ Φ k) (Icc 0 1) ∧
    (∀ θ ∈ Icc (0 : ℝ) 1, E₀ - γ * Φ / (1 + k) ≤ promotedBarrier E₀ γ Φ k θ ∧
      (promotedBarrier E₀ γ Φ k θ = E₀ - γ * Φ / (1 + k) ↔ θ = 1)) :=
  DynamicInterfaceAndNonCHE.alkali_promoter_work_function_barrier_shift Φ k E₀ γ hΦ hk hγ

end

/-! ## Subsurface exchange and ensemble kinetics -/

section

open SubsurfaceAndDynamicEnsemble

theorem subsurface_steady_state_equilibrium_ratio (kIn kOut θs θb : ℝ)
    (hk : 0 < kIn ∧ 0 < kOut) (hs : θs ∈ Ioo (0 : ℝ) 1) (hb : θb ∈ Ioo (0 : ℝ) 1) :
    kIn * θs * (1 - θb) = kOut * θb * (1 - θs) ↔
      θb / (1 - θb) = kIn / kOut * (θs / (1 - θs)) :=
  SubsurfaceAndDynamicEnsemble.subsurface_steady_state_equilibrium_ratio kIn kOut θs θb hk hs hb

theorem subsurface_steady_state_scale_invariance (kIn kOut s : ℝ) (hs : 0 < s) :
    steadyStates (s * kIn) (s * kOut) = steadyStates kIn kOut ∧
    ∀ (α : Type*) (branch : Set (ℝ × ℝ)) (obs : ℝ × ℝ → α),
      obs '' (branch ∩ steadyStates (s * kIn) (s * kOut)) =
        obs '' (branch ∩ steadyStates kIn kOut) :=
  SubsurfaceAndDynamicEnsemble.subsurface_steady_state_scale_invariance kIn kOut s hs

theorem subsurface_transient_initial_slope_and_dilution (Cs r J : ℝ)
    (hCs : 0 < Cs) (hr : 0 < r) (hJ : 0 < J) :
    HasDerivAt (surfaceLabel Cs r J) (r / Cs) 0 ∧
    HasDerivAt (baselineLabel Cs r) (r / Cs) 0 ∧
    (∀ t : ℝ, 0 < t → surfaceLabel Cs r J t < baselineLabel Cs r t) ∧
    Tendsto (surfaceLabel Cs r J) atTop (𝓝 (r / (r + J))) ∧
    r / (r + J) < 1 :=
  SubsurfaceAndDynamicEnsemble.subsurface_transient_initial_slope_and_dilution Cs r J hCs hr hJ

theorem dynamic_ensemble_apparent_ea_mean (ι : Type*) (I : Finset ι) (w E : ι → ℝ)
    (β : ℝ) (hI : I.Nonempty) (hw : ∀ i ∈ I, 0 < w i) :
    0 < ensembleRate I w E β ∧
    (∑ i ∈ I, siteProbability I w E β i) = 1 ∧
    apparentEa (ensembleRate I w E) β = meanBarrier I w E β :=
  SubsurfaceAndDynamicEnsemble.dynamic_ensemble_apparent_ea_mean ι I w E β hI hw

theorem dynamic_ensemble_non_arrhenius_convexity (ι : Type*) (I : Finset ι) (w E : ι → ℝ)
    (β : ℝ) (hI : I.Nonempty) (hw : ∀ i ∈ I, 0 < w i) :
    deriv (apparentEa (ensembleRate I w E)) β = -barrierVariance I w E β ∧
    deriv (apparentEa (ensembleRate I w E)) β ≤ 0 ∧
    deriv (deriv (fun b => Real.log (ensembleRate I w E b))) β = barrierVariance I w E β ∧
    0 ≤ deriv (deriv (fun b => Real.log (ensembleRate I w E b))) β ∧
    (deriv (apparentEa (ensembleRate I w E)) β < 0 ↔ ∃ i ∈ I, ∃ j ∈ I, E i ≠ E j) ∧
    (0 < deriv (deriv (fun b => Real.log (ensembleRate I w E b))) β ↔
      ∃ i ∈ I, ∃ j ∈ I, E i ≠ E j) ∧
    ConvexOn ℝ univ (fun b => Real.log (ensembleRate I w E b)) ∧
    (StrictConvexOn ℝ univ (fun b => Real.log (ensembleRate I w E b)) ↔
      ∃ i ∈ I, ∃ j ∈ I, E i ≠ E j) ∧
    ∀ c : ℝ, 0 < c → (StrictMonoOn (fun T => apparentEa (ensembleRate I w E) (c / T)) (Ioi 0) ↔
      ∃ i ∈ I, ∃ j ∈ I, E i ≠ E j) :=
  SubsurfaceAndDynamicEnsemble.dynamic_ensemble_non_arrhenius_convexity ι I w E β hI hw

theorem dynamic_ensemble_temp_dependent_weight_shift (ι : Type*) (I : Finset ι)
    (w : ι → ℝ → ℝ) (E : ι → ℝ) (β : ℝ) (hI : I.Nonempty)
    (hw : ∀ i ∈ I, 0 < w i β) (hd : ∀ i ∈ I, DifferentiableAt ℝ (w i) β) :
    0 < variableRate I w E β ∧
    apparentEa (variableRate I w E) β = meanBarrier I (fun i => w i β) E β -
      ∑ i ∈ I, siteProbability I (fun j => w j β) E β i * (deriv (w i) β / w i β) :=
  SubsurfaceAndDynamicEnsemble.dynamic_ensemble_temp_dependent_weight_shift ι I w E β hI hw hd

end

/-! ## Multimode isotope effects -/

section

open MultiModeKIE

theorem multimode_zpe_product_factorization (M : ℕ) (ΔE : Fin M → ℝ) (β : ℝ) :
    (∏ i, Real.exp (β * ΔE i)) = Real.exp (β * ∑ i, ΔE i) ∧
      (M = 1 → ∀ i : Fin M, (∏ j, Real.exp (β * ΔE j)) = Real.exp (β * ΔE i)) :=
  MultiModeKIE.multimode_zpe_product_factorization M ΔE β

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
      rdH / pureRate kd KD p = ρ ∧ raH / assistedRate ka K p = ρ :=
  MultiModeKIE.multimode_single_temp_unidentifiable M ΔE anh Qt β₀ p K r₀ ρ hQ hβ hp hK hr hρ

theorem wigner_tunneling_strict_gt_one_and_limit (cH cD : ℝ)
    (hD : 0 < cD) (hHD : cD < cH) :
    (∀ β : ℝ, 0 < β → 1 < wigner cH cD β) ∧
      Tendsto (wigner cH cD) (𝓝[>] 0) (𝓝 1) :=
  MultiModeKIE.wigner_tunneling_strict_gt_one_and_limit cH cD hD hHD

theorem wigner_log_second_deriv_exact_and_domain (cH cD β : ℝ)
    (hD : 0 < cD) (hHD : cD < cH) :
    deriv (deriv (logWigner cH cD)) β =
      2 * (cH - cD) * wignerMargin cH cD β /
        ((1 + cH * β ^ 2) ^ 2 * (1 + cD * β ^ 2) ^ 2) ∧
    (0 < deriv (deriv (logWigner cH cD)) β ↔ 0 < wignerMargin cH cD β) ∧
    (cH * β ^ 2 < 1 / 3 → 0 < deriv (deriv (logWigner cH cD)) β) :=
  MultiModeKIE.wigner_log_second_deriv_exact_and_domain cH cD β hD hHD

theorem two_temperature_kie_linear_inversion (β₁ β₂ y₁ y₂ : ℝ) (hβ : β₁ ≠ β₂) :
    let ΔE := (y₂ - y₁) / (β₂ - β₁)
    let logA := y₁ - ΔE * β₁
    semiLogKIE logA ΔE β₁ = y₁ ∧ semiLogKIE logA ΔE β₂ = y₂ ∧
      ∀ a e : ℝ, semiLogKIE a e β₁ = y₁ → semiLogKIE a e β₂ = y₂ → a = logA ∧ e = ΔE :=
  MultiModeKIE.two_temperature_kie_linear_inversion β₁ β₂ y₁ y₂ hβ

theorem three_temperature_wigner_secant_separation (cH cD logA ΔE β₁ β₂ β₃ βmax : ℝ)
    (hD : 0 < cD) (hHD : cD < cH) (hmax : 0 < wignerMargin cH cD βmax)
    (h₁ : 0 < β₁) (h₁₂ : β₁ < β₂) (h₂₃ : β₂ < β₃) (h₃ : β₃ ≤ βmax) :
    let g := semiLogKIE logA ΔE
    let f := fun β => g β + logWigner cH cD β
    (f β₂ - f β₁) / (β₂ - β₁) < (f β₃ - f β₂) / (β₃ - β₂) ∧
      (g β₂ - g β₁) / (β₂ - β₁) = (g β₃ - g β₂) / (β₃ - β₂) :=
  MultiModeKIE.three_temperature_wigner_secant_separation cH cD logA ΔE β₁ β₂ β₃ βmax hD hHD hmax h₁
    h₁₂ h₂₃ h₃

end

/-! ## Rational enclosures, root certification and joint exclusion -/

section

open CertifiedIntervalKernel

theorem ratInterval_add_sound {A B : RatInterval} {x y : ℝ}
    (hx : InInterval A x) (hy : InInterval B y) : InInterval (A.add B) (x + y) :=
  CertifiedIntervalKernel.ratInterval_add_sound hx hy

theorem ratInterval_sub_sound {A B : RatInterval} {x y : ℝ}
    (hx : InInterval A x) (hy : InInterval B y) : InInterval (A.sub B) (x - y) :=
  CertifiedIntervalKernel.ratInterval_sub_sound hx hy

theorem ratInterval_mul_sound {A B : RatInterval} {x y : ℝ}
    (hx : InInterval A x) (hy : InInterval B y) : InInterval (A.mul B) (x * y) :=
  CertifiedIntervalKernel.ratInterval_mul_sound hx hy

theorem ratInterval_inv_sound {A : RatInterval} {x : ℝ}
    (h : 0 < A.lo ∨ A.hi < 0) (hx : InInterval A x) : InInterval (A.inv h) x⁻¹ :=
  CertifiedIntervalKernel.ratInterval_inv_sound h hx

theorem ratInterval_pow_sound {A : RatInterval} {x : ℝ}
    (hx : InInterval A x) (n : ℕ) : InInterval (A.pow n) (x ^ n) :=
  CertifiedIntervalKernel.ratInterval_pow_sound hx n

theorem rat_exp_taylor_enclosure_sound (x : ℚ) (N k : ℕ)
    (hn : 0 < N) (hx : |x / dyadicScale k| ≤ 1) :
    InInterval ((RatInterval.taylor (x / dyadicScale k) N).pow (2 ^ k)) (Real.exp x) :=
  CertifiedIntervalKernel.rat_exp_taylor_enclosure_sound x N k hn hx

theorem krawczyk_1d_root_exists_unique (f f' : ℝ → ℝ) (a b Y : ℝ) (q : ℝ≥0)
    (hab : a < b) (hY : Y ≠ 0) (hq : q < 1)
    (hd : ∀ x ∈ Icc a b, HasDerivWithinAt f (f' x) (Icc a b) x)
    (selfMap : MapsTo (fun x => x - Y * f x) (Icc a b) (Icc a b))
    (bound : ∀ x ∈ Icc a b, |1 - Y * f' x| ≤ q) :
    ∃! x, x ∈ Icc a b ∧ f x = 0 :=
  CertifiedIntervalKernel.krawczyk_1d_root_exists_unique f f' a b Y q hab hY hq hd selfMap bound

theorem krawczyk_2d_normalized_contraction_sound (f : Vec2 → Vec2) (J : Vec2 → End2)
    (m D : Vec2) (Y : End2) (q : ℝ≥0) (hD : ∀ i, 0 < D i)
    (hY : Function.Injective Y) (hq : q < 1)
    (hd : ∀ x ∈ box2 m D, HasFDerivAt f (J x) x)
    (selfMap : MapsTo (fun x => x - Y (f x)) (box2 m D) (box2 m D))
    (bound : ∀ x ∈ box2 m D, rhoD (ContinuousLinearMap.id ℝ Vec2 - Y.comp (J x)) D ≤ q) :
    ∃! x, x ∈ box2 m D ∧ f x = 0 :=
  CertifiedIntervalKernel.krawczyk_2d_normalized_contraction_sound f J m D Y q hD hY hq hd selfMap
    bound

theorem certTree_binary_split_cover_sound {n k : ℕ}
    (tree : CertTree n k) (B : RatBox n)
    (check : RatBox n → Fin k → RatInterval → Prop) (excluded : (Fin n → ℝ) → Prop)
    (valid : tree.Valid check B)
    (leaf : ∀ b j I, check b j I → ∀ x, InBox b x → excluded x) :
    ∀ x, InBox B x → excluded x :=
  CertifiedIntervalKernel.certTree_binary_split_cover_sound tree B check excluded valid leaf

theorem joint_multi_observable_certTree_falsification {n k : ℕ}
    (tree : CertTree n k) (B : RatBox n) (model : (Fin n → ℝ) → Fin k → ℝ)
    (obs : Fin k → RatInterval) (δ : Fin k → ℚ) (hδ : ∀ j, 0 ≤ δ j)
    (valid : tree.Valid (leafExcludes model (fun j => expandedBand (obs j) (δ j) (hδ j))) B) :
    ¬ ∃ x, InBox B x ∧ ∀ j, InInterval (expandedBand (obs j) (δ j) (hδ j)) (model x j) :=
  CertifiedIntervalKernel.joint_multi_observable_certTree_falsification tree B model obs δ hδ valid

end

end
end Papers.NH3SynthesisDeepTheory
