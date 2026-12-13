import Papers.NH3SynthesisMechanisms.FrumkinTemkin
import Papers.NH3SynthesisMechanisms.VolcanoDecoupling
import Papers.NH3SynthesisMechanisms.MvKDegeneracy
import Papers.NH3SynthesisMechanisms.ElectroLiSEI
import Papers.NH3SynthesisMechanisms.FalsificationKernel

/-! # Ammonia synthesis mechanisms -/

namespace Papers.NH3SynthesisMechanisms

open Set Filter
open scoped Topology

noncomputable section

/-! ## Frumkin equilibria and heterogeneous hydrogen orders -/

section

open FrumkinTemkin
open ChemPaperLib.SurfaceAndCatalysis (OpenSimplex withVacancy)
open ChemPaperLib.SurfaceAndCatalysis.FowlerGuggenheim (logActivity)

theorem frumkin_equilibrium_exists_unique {K a : ℝ} (hK : 0 < K) (ha : -4 < a) :
    ∃ M : ModelAssumptions, M.K = K ∧ M.a = a ∧
      ∀ p, 0 < p → ∀ x ∈ Ioo (0 : ℝ) 1,
        Real.log (√(K * p)) = logActivity a x ↔ M.θ p = x :=
  FrumkinTemkin.frumkin_equilibrium_exists_unique hK ha

theorem frumkin_coverage_cap_iff (M : ModelAssumptions) {p t : ℝ}
    (hp : 0 < p) (ht : t ∈ Ioo (0 : ℝ) 1) :
    M.θ p ≤ t ↔ M.K * p ≤ (t / (1 - t) * Real.exp (M.a * t)) ^ 2 :=
  FrumkinTemkin.frumkin_coverage_cap_iff M hp ht

theorem frumkin_strict_slope_and_log_deriv (M : ModelAssumptions) (p : ℝ) (hp : 0 < p) :
    (∀ a : ℝ, StrictMonoOn (logActivity a) (Ioo 0 1) ↔ -4 ≤ a) ∧
    deriv (logActivity (-4)) (1 / 2) = 0 ∧
    (∀ a : ℝ, (∀ x ∈ Ioo (0 : ℝ) 1, 0 < 1 + a * x * (1 - x) ∧
      0 < deriv (logActivity a) x) ↔ -4 < a) ∧
    p * deriv M.θ p = M.θ p * (1 - M.θ p) / (2 * (1 + M.a * M.θ p * (1 - M.θ p))) ∧
    0 < p * deriv M.θ p :=
  FrumkinTemkin.frumkin_strict_slope_and_log_deriv M p hp

theorem frumkin_pure_dissoc_order_exact (M : ModelAssumptions) (A b p : ℝ)
    (hA : 0 < A) (hp : 0 < p) :
    reactionOrder (dissRate M A b) p = diss (M.θ p) M.a b ∧
    (M.a = 0 → b = 0 →
      M.θ p = ChemPaperLib.SurfaceAndCatalysis.LangmuirIsotherm.coverage 1 (√(M.K * p)) ∧
      reactionOrder (dissRate M A b) p = -M.θ p) :=
  FrumkinTemkin.frumkin_pure_dissoc_order_exact M A b p hA hp

theorem frumkin_pure_dissoc_order_interval_bounds (M : ModelAssumptions) (A b p W B : ℝ)
    (hA : 0 < A) (hp : 0 < p) :
    (M.a ∈ Icc 0 W → b ∈ Icc 0 B →
      -(1 + B / 8) < reactionOrder (dissRate M A b) p ∧ reactionOrder (dissRate M A b) p < 0) ∧
    (-2 ≤ b → reactionOrder (dissRate M A b) p < 0) ∧
    (M.a ∈ Icc (-W) W → b ∈ Icc (-B) B → W < 4 → 2 < B →
      reactionOrder (dissRate M A b) p ≤ (B - 2) ^ 2 / (8 * B * (1 - W / 4))) :=
  FrumkinTemkin.frumkin_pure_dissoc_order_interval_bounds M A b p W B hA hp

theorem frumkin_h_assisted_order_exact_and_ceiling (M : ModelAssumptions) (A b p : ℝ)
    (hA : 0 < A) (hp : 0 < p) :
    reactionOrder (assistedRate M A b) p = assisted (M.θ p) M.a b ∧
    assisted (M.θ p) M.a b = 1 / 2 -
      M.θ p * (2 + (M.a + b) * (1 - M.θ p)) / (2 * (1 + M.a * M.θ p * (1 - M.θ p))) ∧
    (0 ≤ M.a → 0 ≤ M.a + b → reactionOrder (assistedRate M A b) p < 1 / 2) :=
  FrumkinTemkin.frumkin_h_assisted_order_exact_and_ceiling M A b p hA hp

theorem temkin_heterogeneous_pure_dissoc_order_neg (K : SiteAffinity) (A : ℝ → ℝ) (p : ℝ)
    (hA : ContinuousOn A (Icc 0 1)) (hn : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ A s)
    (hpos : ∃ s ∈ Icc (0 : ℝ) 1, 0 < A s) (hp : 0 < p) :
    (∀ s ∈ Icc (0 : ℝ) 1, OpenSimplex (Option Unit)
      (withVacancy (fun _ : Unit => siteCoverage K p s))) ∧
    0 < temkinRate K A p ∧
    HasDerivAt (temkinRate K A)
      (-(∫ s in (0 : ℝ)..1, A s * (1 - siteCoverage K p s) ^ 2 * siteCoverage K p s / p)) p ∧
    deriv (temkinRate K A) p < 0 ∧ reactionOrder (temkinRate K A) p < 0 :=
  FrumkinTemkin.temkin_heterogeneous_pure_dissoc_order_neg K A p hA hn hpos hp

end

/-! ## Single-site and bifunctional scaling -/

section

open VolcanoDecoupling

theorem single_site_volcano_ceiling (a₁ a₂ b₁ b₂ x : ℝ) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) :
    volcanoMinimum a₁ a₂ b₁ b₂ ≤ singleBarrier a₁ a₂ b₁ b₂ x ∧
    (singleBarrier a₁ a₂ b₁ b₂ x = volcanoMinimum a₁ a₂ b₁ b₂ ↔
      x = optimalDescriptor a₁ a₂ b₁ b₂) :=
  VolcanoDecoupling.single_site_volcano_ceiling a₁ a₂ b₁ b₂ x ha₁ ha₂

theorem electrochemical_che_overpotential_floor (a₁ a₂ b₁ b₂ Ueq : ℝ)
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (h : -(a₁ + a₂) * Ueq < a₂ * b₁ + a₁ * b₂) :
    0 < Ueq + volcanoMinimum a₁ a₂ b₁ b₂ ∧
    ∀ x, Ueq + volcanoMinimum a₁ a₂ b₁ b₂ ≤ Ueq - limitingPotential a₁ a₂ b₁ b₂ x :=
  VolcanoDecoupling.electrochemical_che_overpotential_floor a₁ a₂ b₁ b₂ Ueq ha₁ ha₂ h

theorem bifunctional_minimax_and_breakthrough_iff (a₁ a₂ b₁ b₂ γ δ₀ δ₁ : ℝ)
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hγ : 0 < γ) :
    IsLeast {t | ∃ x₁ x₂, dualBarrier a₁ a₂ b₁ b₂ γ δ₀ δ₁ x₁ x₂ = t}
      (dualMinimum a₁ a₂ b₁ b₂ γ δ₀ δ₁) ∧
    ((∃ x₁ x₂, dualBarrier a₁ a₂ b₁ b₂ γ δ₀ δ₁ x₁ x₂ < volcanoMinimum a₁ a₂ b₁ b₂) ↔
      δ₀ < volcanoMinimum a₁ a₂ b₁ b₂ ∧ δ₁ < volcanoMinimum a₁ a₂ b₁ b₂) :=
  VolcanoDecoupling.bifunctional_minimax_and_breakthrough_iff a₁ a₂ b₁ b₂ γ δ₀ δ₁ ha₁ ha₂ hγ

theorem bifunctional_tof_general_comparison (a₁ a₂ b₁ b₂ γ δ₀ δ₁ A₁ A₂ Atr R T x₁ x₂ : ℝ)
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) (hAtr : 0 < Atr)
    (hR : 0 < R) (hT : 0 < T) :
    IsGreatest (Set.range (singleTOF a₁ a₂ b₁ b₂ A₁ A₂ R T)) (optimal_tof a₁ a₂ b₁ b₂ A₁ A₂ R T) ∧
    (optimal_tof a₁ a₂ b₁ b₂ A₁ A₂ R T < dualTOF a₁ a₂ b₁ b₂ γ δ₀ δ₁ A₁ A₂ Atr R T x₁ x₂ ↔
      dualWaitingTime a₁ a₂ b₁ b₂ γ δ₀ δ₁ A₁ A₂ Atr R T x₁ x₂ <
        (optimal_tof a₁ a₂ b₁ b₂ A₁ A₂ R T)⁻¹) :=
  VolcanoDecoupling.bifunctional_tof_general_comparison a₁ a₂ b₁ b₂ γ δ₀ δ₁ A₁ A₂ Atr R T x₁ x₂ ha₁
    ha₂ hA₁ hA₂ hAtr hR hT

theorem bifunctional_tof_beats_sabatier_peak_symmetric (a b₁ b₂ γ δ₀ δ₁ A R T x₁ x₂ : ℝ)
    (ha : 0 < a) (hγ : 0 < γ) (hA : 0 < A) (hR : 0 < R) (hT : 0 < T)
    (hmin : ∀ u v, dualBarrier a a b₁ b₂ γ δ₀ δ₁ x₁ x₂ ≤ dualBarrier a a b₁ b₂ γ δ₀ δ₁ u v)
    (hgap : R * T * Real.log (3 / 2) < volcanoMinimum a a b₁ b₂ - dualMinimum a a b₁ b₂ γ δ₀ δ₁) :
    IsGreatest (Set.range (singleTOF a a b₁ b₂ A A R T))
      (A * Real.exp (-(volcanoMinimum a a b₁ b₂ / (R * T))) / 2) ∧
    A * Real.exp (-(volcanoMinimum a a b₁ b₂ / (R * T))) / 2 <
      dualTOF a a b₁ b₂ γ δ₀ δ₁ A A A R T x₁ x₂ :=
  VolcanoDecoupling.bifunctional_tof_beats_sabatier_peak_symmetric a b₁ b₂ γ δ₀ δ₁ A R T x₁ x₂ ha
    hγ hA hR hT hmin hgap

end

/-! ## Lattice vacancies and isotope exchange -/

section

open MvKDegeneracy

theorem mvk_vacancy_equilibrium_orders (m ν : ℕ) (k K : ℝ) (ψ : ℝ → ℝ → ℝ)
    (n p a : ℝ) (hν : 0 < ν) (hk : 0 < k) (hK : 0 < K)
    (hn : 0 < n) (hp : 0 < p) (ha : 0 < a) (hψ : RegularAt ψ p a) :
    vacancy K p a ∈ Ioo (0 : ℝ) 1 ∧
    alpha m ν k K ψ n p a = 1 ∧
    beta m ν k K ψ n p a = m / 2 + 3 * ν / 2 * (1 - vacancy K p a) + bPsi ψ p a ∧
    gamma m ν k K ψ n p a = -(ν : ℝ) * (1 - vacancy K p a) + gPsi ψ p a ∧
    beta m ν k K ψ n p a - m / 2 - bPsi ψ p a ∈ Ioo (0 : ℝ) (3 * ν / 2) ∧
    gamma m ν k K ψ n p a - gPsi ψ p a ∈ Ioo (-(ν : ℝ)) 0 :=
  MvKDegeneracy.mvk_vacancy_equilibrium_orders m ν k K ψ n p a hν hk hK hn hp ha hψ

theorem mvk_order_elimination_invariant (m ν : ℕ) (k K : ℝ) (ψ : ℝ → ℝ → ℝ)
    (n p a : ℝ) (hν : 0 < ν) (hk : 0 < k) (hK : 0 < K)
    (hn : 0 < n) (hp : 0 < p) (ha : 0 < a) (hψ : RegularAt ψ p a) :
    beta m ν k K ψ n p a + 3 / 2 * gamma m ν k K ψ n p a =
      m / 2 + bPsi ψ p a + 3 / 2 * gPsi ψ p a :=
  MvKDegeneracy.mvk_order_elimination_invariant m ν k K ψ n p a hν hk hK hn hp ha hψ

theorem mvk_m0_m1_matched_beta_gamma_gap (ν : ℕ) (ψ : ℝ → ℝ → ℝ) (n p a r₀ β : ℝ)
    (hν : 0 < ν) (hn : 0 < n) (hp : 0 < p) (ha : 0 < a) (hr : 0 < r₀)
    (hψ : RegularAt ψ p a) :
    ((∃ k₁ K₁ k₂ K₂ : ℝ, Matches 0 ν k₁ K₁ ψ n p a r₀ β ∧ Matches 1 ν k₂ K₂ ψ n p a r₀ β) ↔
      β - bPsi ψ p a ∈ Ioo (1 / 2 : ℝ) (3 * ν / 2)) ∧
    ∀ k₁ K₁ k₂ K₂ : ℝ, 0 < k₁ → 0 < K₁ → 0 < k₂ → 0 < K₂ →
      beta 0 ν k₁ K₁ ψ n p a = beta 1 ν k₂ K₂ ψ n p a →
      gamma 1 ν k₂ K₂ ψ n p a - gamma 0 ν k₁ K₁ ψ n p a = 1 / 3 ∧
      ∀ δ : ℝ, 0 ≤ δ →
        (gamma 0 ν k₁ K₁ ψ n p a + δ < gamma 1 ν k₂ K₂ ψ n p a - δ ↔ δ < 1 / 6) :=
  MvKDegeneracy.mvk_m0_m1_matched_beta_gamma_gap ν ψ n p a r₀ β hν hn hp ha hr hψ

theorem mvk_m0_shared_kv_identity (ν : ℕ) (k₁ K₁ k₂ K₂ : ℝ) (ψ : ℝ → ℝ → ℝ)
    (hν : 0 < ν) (hk₁ : 0 < k₁) (hK₁ : 0 < K₁) (hk₂ : 0 < k₂) (hK₂ : 0 < K₂)
    (hψ : ∀ p a : ℝ, 0 < p → 0 < a → RegularAt ψ p a) :
    (∀ n p a : ℝ, 0 < n → 0 < p → 0 < a →
      alpha 0 ν k₁ K₁ ψ n p a = alpha 0 ν k₂ K₂ ψ n p a ∧
      beta 0 ν k₁ K₁ ψ n p a = beta 0 ν k₂ K₂ ψ n p a ∧
      gamma 0 ν k₁ K₁ ψ n p a = gamma 0 ν k₂ K₂ ψ n p a) ↔ K₁ = K₂ :=
  MvKDegeneracy.mvk_m0_shared_kv_identity ν k₁ K₁ k₂ K₂ ψ hν hk₁ hK₁ hk₂ hK₂ hψ

theorem mvk_prereduced_transient_nier_separability (ν : ℕ) (k₁ k₂ n φ₀ η : ℝ)
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hn : 0 < n) (hφ : φ₀ ∈ Ioo (0 : ℝ) 1)
    (hη : η ∈ Ioc (0 : ℝ) 1) :
    (∀ p : ℝ, 0 < p → 0 < nier 0 ν k₁ n φ₀ η p ∧ 0 < nier 1 ν k₂ n φ₀ η p) ∧
    0 < η * k₁ * n * φ₀ ^ ν ∧
    Tendsto (nier 0 ν k₁ n φ₀ η) (𝓝[>] 0) (𝓝 (η * k₁ * n * φ₀ ^ ν)) ∧
    Tendsto (nier 1 ν k₂ n φ₀ η) (𝓝[>] 0) (𝓝 0) :=
  MvKDegeneracy.mvk_prereduced_transient_nier_separability ν k₁ k₂ n φ₀ η hk₁ hk₂ hn hφ hη

end

/-! ## Faradaic efficiency and lithium phases -/

section

open ElectroLiSEI

theorem sei_fe_from_fluxes (P : ElectrochemicalParams) (η e c : ℝ)
    (hη : 0 ≤ η) (he : 0 < e) (hc : 0 < c) :
    0 < P.ammoniaFlux e c ∧
    P.seiFE η e c = 1 / (1 + η + P.hCoeff / (3 * P.nCoeff) * c * e) :=
  ElectroLiSEI.sei_fe_from_fluxes P η e c hη he hc

theorem aqueous_her_suppression_and_sei_threshold (P : ElectrochemicalParams) (e ε : ℝ)
    (he : 0 < e) (hε : ε ∈ Ioo (0 : ℝ) 1) :
    0 < P.threshold e ε ∧ 0 < P.threshold e (1 - ε) ∧
    ∀ c, 0 < c →
      (P.seiFE 0 e c < ε ↔ P.threshold e ε < c) ∧
      (1 - ε < P.seiFE 0 e c ↔ c < P.threshold e (1 - ε)) :=
  ElectroLiSEI.aqueous_her_suppression_and_sei_threshold P e ε he hε

theorem loss_ratio_and_share_from_fluxes (F rNH3 rLoss : ℝ)
    (hF : 0 < F) (hn : 0 < rNH3) (hl : 0 < rLoss) :
    let jN := 3 * F * rNH3
    let jLoss := 3 * F * rLoss
    0 < rLoss / rNH3 ∧ jLoss / jN = rLoss / rNH3 ∧
      jLoss / (jN + jLoss) = lossShare (rLoss / rNH3) :=
  ElectroLiSEI.loss_ratio_and_share_from_fluxes F rNH3 rLoss hF hn hl

theorem loss_ratio_to_share (η : ℝ) (hη : 0 < η) :
    lossShare η ∈ Ioo (0 : ℝ) 1 ∧ lossRatio (lossShare η) = η ∧
    1 / (1 + η) = 1 - lossShare η :=
  ElectroLiSEI.loss_ratio_to_share η hη

theorem loss_share_to_ratio (f : ℝ) (hf : f ∈ Ioo (0 : ℝ) 1) :
    0 < lossRatio f ∧ lossShare (lossRatio f) = f :=
  ElectroLiSEI.loss_share_to_ratio f hf

theorem li_sei_parasitic_fe_supremum (P : ElectrochemicalParams) (η e : ℝ)
    (hη : 0 < η) (he : 0 < e) :
    1 / (1 + η) = 1 - lossShare η ∧
    (∀ c, 0 < c → 0 < P.ammoniaFlux e c ∧ P.seiFE η e c < 1 / (1 + η)) ∧
    IsLUB (P.seiFE η e '' Ioi 0) (1 / (1 + η)) ∧
    Tendsto (P.seiFE η e) (𝓝[>] 0) (𝓝 (1 / (1 + η))) ∧
    Tendsto (P.ammoniaFlux e) (𝓝[>] 0) (𝓝 0) :=
  ElectroLiSEI.li_sei_parasitic_fe_supremum P η e hη he

theorem sei_ceiling_requires_vanishing_flux (P : ElectrochemicalParams) (η e : ℝ)
    (hη : 0 < η) (he : 0 < e) (c : ℕ → ℝ) (hc : ∀ i, 0 < c i)
    (hlim : Tendsto (fun i => P.seiFE η e (c i)) atTop (𝓝 (1 / (1 + η)))) :
    Tendsto c atTop (𝓝[>] 0) ∧ Tendsto (fun i => P.ammoniaFlux e (c i)) atTop (𝓝 0) :=
  ElectroLiSEI.sei_ceiling_requires_vanishing_flux P η e hη he c hc hlim

theorem sei_loss_disjoint_threshold (η : ℝ) (hη : 0 < η) :
    (1 / (1 + η) < 94 / 100 ↔ 3 / 47 < η) ∧
    (3 / 47 < η ↔ 6 / 100 < lossShare η) ∧
    (Disjoint (Icc 0 (1 / (1 + η))) (Icc (94 / 100) 1) ↔ 3 / 47 < η) :=
  ElectroLiSEI.sei_loss_disjoint_threshold η hη

theorem sei_six_percent_ratio_overlap (P : ElectrochemicalParams) (e : ℝ) (he : 0 < e) :
    lossShare (6 / 100) = 3 / 53 ∧
    IsLUB (P.seiFE (6 / 100) e '' Ioi 0) (50 / 53) ∧
    (94 : ℝ) / 100 < 50 / 53 ∧
    ¬ Disjoint (Icc (0 : ℝ) (50 / 53)) (Icc (94 / 100) 1) ∧
    ∃ c, 0 < c ∧ P.seiFE (6 / 100) e c ∈ Ioo (94 / 100) 1 :=
  ElectroLiSEI.sei_six_percent_ratio_overlap P e he

theorem sei_critical_ratio_endpoint (P : ElectrochemicalParams) (e : ℝ) (he : 0 < e) :
    lossShare (3 / 47) = 6 / 100 ∧ lossRatio (6 / 100) = 3 / 47 ∧
    IsLUB (P.seiFE (3 / 47) e '' Ioi 0) (94 / 100) ∧
    Icc (0 : ℝ) (94 / 100) ∩ Icc (94 / 100) 1 = {94 / 100} ∧
    (∀ c, 0 < c → P.seiFE (3 / 47) e c < 94 / 100) ∧
    Disjoint (P.seiFE (3 / 47) e '' Ioi 0) (Icc (94 / 100) 1) :=
  ElectroLiSEI.sei_critical_ratio_endpoint P e he

theorem sei_eight_percent_ratio_disjoint (P : ElectrochemicalParams) (e : ℝ) (he : 0 < e) :
    lossShare (8 / 100) = 2 / 27 ∧ (6 : ℝ) / 100 < 2 / 27 ∧
    IsLUB (P.seiFE (8 / 100) e '' Ioi 0) (25 / 27) ∧
    (25 : ℝ) / 27 < 94 / 100 ∧
    Disjoint (Icc (0 : ℝ) (25 / 27)) (Icc (94 / 100) 1) :=
  ElectroLiSEI.sei_eight_percent_ratio_disjoint P e he

theorem lih_competing_branch_fe_ceiling (F rNH3 rLiH rH2 η fraction : ℝ)
    (hF : 0 < F) (hn : 0 < rNH3) (hl : 0 < rLiH) (hh : 0 ≤ rH2) (hη : 0 ≤ η)
    (hf : fraction ∈ Ioc (0 : ℝ) 1) :
    let vN := 3 * F * rNH3
    let vLiH := 2 * F * rLiH
    0 < vN ∧ 0 < vLiH ∧ fraction * vLiH ∈ Ioc 0 vLiH ∧
    lihFE F rNH3 rLiH rH2 η fraction ≤ vN / (vN + fraction * vLiH) ∧
    vN / (vN + fraction * vLiH) = 1 / (1 + fraction * (vLiH / vN)) ∧
    1 / (1 + fraction * (vLiH / vN)) < 1 :=
  ElectroLiSEI.lih_competing_branch_fe_ceiling F rNH3 rLiH rH2 η fraction hF hn hl hh hη hf

theorem lih_fe_ceiling_strict_anti (F fraction : ℝ) (rNH3 rLiH : ℝ → ℝ)
    (hF : 0 < F) (hf : fraction ∈ Ioc (0 : ℝ) 1)
    (hn : ∀ c, 0 < c → 0 < rNH3 c) (hl : ∀ c, 0 < c → 0 < rLiH c)
    (hratio : StrictMonoOn (fun c => (2 * F * rLiH c) / (3 * F * rNH3 c)) (Ioi 0)) :
    StrictAntiOn (fun c => (3 * F * rNH3 c) /
      (3 * F * rNH3 c + fraction * (2 * F * rLiH c))) (Ioi 0) :=
  ElectroLiSEI.lih_fe_ceiling_strict_anti F fraction rNH3 rLiH hF hf hn hl hratio

theorem underpotential_window_width (C : LithiumCell) :
    C.equilibrium C.activity - C.equilibrium 1 =
      C.R * C.T / C.F * Real.log (1 / C.activity) ∧
    0 < C.equilibrium C.activity - C.equilibrium 1 :=
  ElectroLiSEI.underpotential_window_width C

theorem bulk_li0_vs_underpotential_alloy_separability (C : LithiumCell) (H : PotentialHistory)
    (initial jBulk jBulkSide jAlloySide kAlloy aN c alpha : ℝ)
    (hinit : initial = 0) (hbulk : 0 ≤ jBulk)
    (hrequires : 0 < jBulk → 0 < initial ∨
      ∃ t ∈ Icc 0 H.duration, H.effective t ≤ C.equilibrium 1)
    (hhistory : ∀ t ∈ Icc 0 H.duration,
      H.effective t ∈ Ioo (C.equilibrium 1) (C.equilibrium C.activity))
    (hk : 0 < kAlloy) (hn : 0 < aN) (hc : 0 < c)
    (hmeasured : 0 < jBulk + jBulkSide) (hside : 0 ≤ jAlloySide) :
    let jAlloy := C.alloyCurrent kAlloy aN c alpha (H.effective H.duration)
    C.equilibrium C.activity - C.equilibrium 1 =
      C.R * C.T / C.F * Real.log (1 / C.activity) ∧
    0 < C.equilibrium C.activity - C.equilibrium 1 ∧
    jBulk = 0 ∧ 0 < jAlloy ∧ 0 < jBulkSide ∧
    currentFE jBulk jBulkSide = 0 ∧ 0 < currentFE jAlloy jAlloySide ∧
    0 < currentFE jAlloy jAlloySide - currentFE jBulk jBulkSide :=
  ElectroLiSEI.bulk_li0_vs_underpotential_alloy_separability C H initial jBulk jBulkSide jAlloySide
    kAlloy aN c alpha hinit hbulk hrequires hhistory hk hn hc hmeasured hside

end

/-! ## Exclusion, order separation and isotope ambiguity -/

section

open FalsificationKernel
open ChemPaperLib.OrganicAndInorganic.KineticIsotopeEffect (groundRate kie)

theorem rat_disjoint_witness_sound {lo hi yL yH : ℚ}
    (sep : hi < yL ∨ yH < lo) :
    Disjoint (Icc (lo : ℝ) (hi : ℝ)) (Icc (yL : ℝ) (yH : ℝ)) :=
  FalsificationKernel.rat_disjoint_witness_sound sep

theorem box_cover_contrapositive_falsification_linear {P : Type*} {n : ℕ}
    (domain : Set P) (box : Fin n → Set P) (model : P → ℝ)
    (L H : Fin n → ℚ) (yL yH δ : ℚ) (hδ : 0 ≤ δ)
    (cover : ∀ p ∈ domain, ∃ k, p ∈ box k)
    (enclose : ∀ k, ∀ p ∈ box k, model p ∈ Icc (L k : ℝ) (H k : ℝ))
    (sep : ∀ k, H k + δ < yL ∨ yH < L k - δ) :
    ∀ p ∈ domain, model p ∉ Icc (yL : ℝ) (yH : ℝ) ∧
      ∀ e : ℝ, |e| ≤ δ → model p + e ∉ Icc (yL : ℝ) (yH : ℝ) :=
  FalsificationKernel.box_cover_contrapositive_falsification_linear domain box model L H yL yH δ hδ
    cover enclose sep

theorem box_cover_contrapositive_falsification_log {P : Type*} {n : ℕ}
    (domain : Set P) (box : Fin n → Set P) (model : P → ℝ)
    (L H : Fin n → ℚ) (yL yH δ fLo fHi : ℚ) (hδ : 0 ≤ δ)
    (hL : ∀ k, 0 < L k) (hf : (fLo : ℝ) ≤ Real.exp (-δ) ∧ Real.exp δ ≤ fHi)
    (cover : ∀ p ∈ domain, ∃ k, p ∈ box k)
    (enclose : ∀ k, ∀ p ∈ box k, model p ∈ Icc (L k : ℝ) (H k : ℝ))
    (sep : ∀ k, H k * fHi < yL ∨ yH < L k * fLo) :
    ∀ p ∈ domain, model p ∉ Icc (yL : ℝ) (yH : ℝ) ∧
      ∀ e : ℝ, |e| ≤ δ → model p * Real.exp e ∉ Icc (yL : ℝ) (yH : ℝ) :=
  FalsificationKernel.box_cover_contrapositive_falsification_log domain box model L H yL yH δ fLo
    fHi hδ hL hf cover enclose sep

theorem robust_low_pressure_order_separation_bound {x a b t A B z c d : ℝ}
    (hx : 0 < x) (hxt : x ≤ t) (ht : t < 1 / 2)
    (ha : a ∈ Set.Icc 0 A) (hb : b ∈ Set.Icc 0 B)
    (hm : 0 < 1 - 2 * t - B * t * (1 - t))
    (hz : z ∈ Set.Ioo (0 : ℝ) 1) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    0 < orderGapBound t A B ∧ orderGapBound t A B ≤ assisted x a b ∧
      diss z c d < 0 ∧ orderGapBound t A B < assisted x a b - diss z c d :=
  FalsificationKernel.robust_low_pressure_order_separation_bound hx hxt ht ha hb hm hz hc hd

theorem uniform_low_pressure_gap_iff {t A B : ℝ} (ht0 : 0 < t) (ht : t < 1 / 2)
    (hA : 0 ≤ A) (hB : 0 ≤ B) :
    (∃ ε : ℝ, 0 < ε ∧ ∀ x a b z c d : ℝ,
      0 < x → x ≤ t → a ∈ Set.Icc 0 A → b ∈ Set.Icc 0 B →
      z ∈ Set.Ioo (0 : ℝ) 1 → 0 ≤ c → 0 ≤ d →
      ε ≤ assisted x a b - diss z c d) ↔ 0 < 1 - 2 * t - B * t * (1 - t) :=
  FalsificationKernel.uniform_low_pressure_gap_iff ht0 ht hA hB

theorem harmonic_ratio_realization {H D T κ : ℝ} (hH : 0 < H) (hm : H < D)
    (hT : 0 < T) (hκ : 0 < κ) :
    ∃ M : RetainedMode, M.factor H D T = κ ∧
      (1 < κ → M.product < M.reactant ∧ 1 < kie M.reactant (some M.product) H D T) ∧
      (κ < 1 → M.reactant < M.product ∧ kie M.reactant (some M.product) H D T < 1) ∧
      groundRate 1 0 M.reactant (some M.product) H T /
        groundRate 1 0 M.reactant (some M.product) D T = κ :=
  FalsificationKernel.harmonic_ratio_realization hH hm hT hκ

theorem single_point_inverse_kie_unidentifiable_zpe {n p r₀ ρ H D T : ℝ}
    (hn : 0 < n) (hp : 0 < p) (hr : 0 < r₀) (hρ : ρ ∈ Ioo (0 : ℝ) 1)
    (hH : 0 < H) (hm : H < D) (hT : 0 < T) :
    ∃ F : CleavageFit,
      let KD := F.deuteriumK H D T
      let kaD := F.deuteriumRateCoeff H D T
      let rd := pureAmmonia F.kd F.KN F.KH n p
      let ra := assistedAmmonia F.ka F.KN F.KH n p
      rd = r₀ ∧ ra = r₀ ∧
      rd / pureAmmonia F.kd F.KN KD n p = ρ ∧
      ra / assistedAmmonia kaD F.KN F.KH n p = ρ ∧
      0 < KD ∧ 1 < F.KH / KD ∧ 0 < kaD ∧ F.ka / kaD = ρ ∧
      F.adsorption.product < F.adsorption.reactant ∧
      F.activation.reactant < F.activation.product :=
  FalsificationKernel.single_point_inverse_kie_unidentifiable_zpe hn hp hr hρ hH hm hT

end

end
end Papers.NH3SynthesisMechanisms
