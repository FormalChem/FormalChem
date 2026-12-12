import Papers.NH3SynthesisMechanisms.Common
import ChemPaperLib.Electrochemistry.ButlerVolmer
import ChemPaperLib.Electrochemistry.NernstEquation

/-!
# Electrochemical competition in ammonia synthesis

## ModelAssumptions

The competitive adsorption model uses positive rate constants, adsorption constants,
nitrogen activity and Faraday constant. The Butler–Volmer factors are fixed as proton
activity varies. Each nitrogen turnover produces two ammonia molecules. An extra loss
current scales with the nitrogen current. Its share refers to these two currents alone.

The LiH model counts two electrons per hydride and three per ammonia. Its irreversible
fraction is fixed. The lithium phase comparison uses a one-electron Nernst potential,
a corrected potential history, and distinct conditions for metal availability and
forward alloy nitridation.
-/

namespace Papers.NH3SynthesisMechanisms.ElectroLiSEI

open ChemPaperLib.Electrochemistry Filter Set
open scoped Topology

noncomputable section

structure ElectrochemicalParams where
  F : ℝ
  kN : ℝ
  kH : ℝ
  KN : ℝ
  KH : ℝ
  aN : ℝ
  alphaN : ℝ
  alphaH : ℝ
  scale : ℝ
  overpotential : ℝ
  F_pos : 0 < F
  kN_pos : 0 < kN
  kH_pos : 0 < kH
  KN_pos : 0 < KN
  KH_pos : 0 < KH
  aN_pos : 0 < aN

namespace ElectrochemicalParams

def nCoeff (P : ElectrochemicalParams) : ℝ :=
  bvForward P.kN P.alphaN P.scale P.overpotential * P.KN * P.aN

def hCoeff (P : ElectrochemicalParams) : ℝ :=
  bvForward P.kH P.alphaH P.scale P.overpotential * P.KH

private theorem nCoeff_pos (P : ElectrochemicalParams) : 0 < P.nCoeff :=
  mul_pos (mul_pos (bvForward_pos P.kN_pos _ _ _) P.KN_pos) P.aN_pos

private theorem hCoeff_pos (P : ElectrochemicalParams) : 0 < P.hCoeff :=
  mul_pos (bvForward_pos P.kH_pos _ _ _) P.KH_pos

/-- Common proton-electron factor with competitive Langmuir site balance. -/
def commonFactor (P : ElectrochemicalParams) (e c : ℝ) : ℝ :=
  c * e / (1 + P.KH * c * e + P.KN * P.aN)

def ammoniaFlux (P : ElectrochemicalParams) (e c : ℝ) : ℝ :=
  2 * P.nCoeff * P.commonFactor e c

def hydrogenFlux (P : ElectrochemicalParams) (e c : ℝ) : ℝ :=
  P.hCoeff * c * e * P.commonFactor e c

/-- The loss ratio η multiplies the nitrogen current. Only positive feeds are used. -/
def seiFE (P : ElectrochemicalParams) (η e c : ℝ) : ℝ :=
  let jN := 3 * P.F * P.ammoniaFlux e c
  let jH := 2 * P.F * P.hydrogenFlux e c
  jN / (jN + η * jN + jH)

def threshold (P : ElectrochemicalParams) (e τ : ℝ) : ℝ :=
  (1 - τ) * (3 * P.nCoeff) / (τ * P.hCoeff * e)

private theorem commonFactor_pos (P : ElectrochemicalParams) (e c : ℝ)
    (he : 0 < e) (hc : 0 < c) : 0 < P.commonFactor e c :=
  div_pos (mul_pos hc he) (add_pos (add_pos one_pos (mul_pos (mul_pos P.KH_pos hc) he))
    (mul_pos P.KN_pos P.aN_pos))

end ElectrochemicalParams

/-- Cancel the positive common flux only at positive supply. -/
theorem sei_fe_from_fluxes (P : ElectrochemicalParams) (η e c : ℝ)
    (hη : 0 ≤ η) (he : 0 < e) (hc : 0 < c) :
    0 < P.ammoniaFlux e c ∧
    P.seiFE η e c = 1 / (1 + η + P.hCoeff / (3 * P.nCoeff) * c * e) := by
  have hn := P.nCoeff_pos
  have hh := P.hCoeff_pos
  have hF := P.F_pos
  have hcommon := P.commonFactor_pos e c he hc
  have ha : 0 < P.ammoniaFlux e c := mul_pos (mul_pos two_pos hn) hcommon
  have hb : 0 < P.hydrogenFlux e c := mul_pos (mul_pos (mul_pos hh hc) he) hcommon
  refine ⟨ha, ?_⟩
  unfold ElectrochemicalParams.seiFE
  dsimp only
  rw [div_eq_div_iff (by positivity) (by positivity)]
  unfold ElectrochemicalParams.ammoniaFlux ElectrochemicalParams.hydrogenFlux
  field_simp

private theorem lossless_threshold (P : ElectrochemicalParams) (e τ : ℝ)
    (he : 0 < e) (hτ : τ ∈ Ioo (0 : ℝ) 1) :
    0 < P.threshold e τ ∧ ∀ c, 0 < c →
      (P.seiFE 0 e c < τ ↔ P.threshold e τ < c) ∧
      (τ < P.seiFE 0 e c ↔ c < P.threshold e τ) := by
  have hn := P.nCoeff_pos
  have hh := P.hCoeff_pos
  obtain ⟨ht, hu⟩ := hτ
  have hd : 0 < τ * P.hCoeff * e := by positivity
  refine ⟨div_pos (mul_pos (sub_pos.mpr hu) (by positivity)) hd, ?_⟩
  intro c hc
  rw [(sei_fe_from_fluxes P 0 e c le_rfl he hc).2, ElectrochemicalParams.threshold,
    add_zero]
  have hden : 0 < 1 + P.hCoeff / (3 * P.nCoeff) * c * e := by positivity
  rw [div_lt_iff₀ hden, lt_div_iff₀ hden, div_lt_iff₀ hd, lt_div_iff₀ hd]
  constructor <;> constructor <;> intro h <;> field_simp at h ⊢ <;> linarith only [h]

/-- With zero parasitic loss the high and low activity cutoffs are both sharp. -/
theorem aqueous_her_suppression_and_sei_threshold (P : ElectrochemicalParams) (e ε : ℝ)
    (he : 0 < e) (hε : ε ∈ Ioo (0 : ℝ) 1) :
    0 < P.threshold e ε ∧ 0 < P.threshold e (1 - ε) ∧
    ∀ c, 0 < c →
      (P.seiFE 0 e c < ε ↔ P.threshold e ε < c) ∧
      (1 - ε < P.seiFE 0 e c ↔ c < P.threshold e (1 - ε)) := by
  have hi := lossless_threshold P e ε he hε
  have lo := lossless_threshold P e (1 - ε) he ⟨sub_pos.mpr hε.2, sub_lt_self _ hε.1⟩
  exact ⟨hi.1, lo.1, fun c hc => ⟨(hi.2 c hc).1, (lo.2 c hc).2⟩⟩

/-- Fraction of the combined loss and nitrogen current diverted to loss. -/
def lossShare (η : ℝ) : ℝ := η / (1 + η)

/-- Loss per unit nitrogen current given the diverted fraction. -/
def lossRatio (f : ℝ) : ℝ := f / (1 - f)

/-- Both fluxes are expressed in ammonia equivalents before conversion to current. -/
theorem loss_ratio_and_share_from_fluxes (F rNH3 rLoss : ℝ)
    (hF : 0 < F) (hn : 0 < rNH3) (hl : 0 < rLoss) :
    let jN := 3 * F * rNH3
    let jLoss := 3 * F * rLoss
    0 < rLoss / rNH3 ∧ jLoss / jN = rLoss / rNH3 ∧
      jLoss / (jN + jLoss) = lossShare (rLoss / rNH3) := by
  dsimp only
  refine ⟨div_pos hl hn, mul_div_mul_left _ _ (by positivity), ?_⟩
  unfold lossShare
  field_simp

theorem loss_ratio_to_share (η : ℝ) (hη : 0 < η) :
    lossShare η ∈ Ioo (0 : ℝ) 1 ∧ lossRatio (lossShare η) = η ∧
    1 / (1 + η) = 1 - lossShare η := by
  have h : 0 < 1 + η := by positivity
  have hlt : lossShare η < 1 := (div_lt_one h).mpr (by linarith)
  refine ⟨⟨div_pos hη h, hlt⟩, ?_, ?_⟩
  · rw [lossRatio, div_eq_iff (sub_pos.mpr hlt).ne', lossShare]
    field_simp
    ring
  · unfold lossShare
    field_simp
    ring

theorem loss_share_to_ratio (f : ℝ) (hf : f ∈ Ioo (0 : ℝ) 1) :
    0 < lossRatio f ∧ lossShare (lossRatio f) = f := by
  have h := sub_pos.mpr hf.2
  have hr : 0 < lossRatio f := div_pos hf.1 h
  refine ⟨hr, ?_⟩
  rw [lossShare, div_eq_iff (by positivity), lossRatio]
  field_simp
  ring

/-- At fixed positive electron supply the limiting FE is the least upper bound.
Every positive proton activity gives positive production strictly below the bound.
The ammonia flux tends to zero along the same approach to the bound. -/
theorem li_sei_parasitic_fe_supremum (P : ElectrochemicalParams) (η e : ℝ)
    (hη : 0 < η) (he : 0 < e) :
    1 / (1 + η) = 1 - lossShare η ∧
    (∀ c, 0 < c → 0 < P.ammoniaFlux e c ∧ P.seiFE η e c < 1 / (1 + η)) ∧
    IsLUB (P.seiFE η e '' Ioi 0) (1 / (1 + η)) ∧
    Tendsto (P.seiFE η e) (𝓝[>] 0) (𝓝 (1 / (1 + η))) ∧
    Tendsto (P.ammoniaFlux e) (𝓝[>] 0) (𝓝 0) := by
  have hn := P.nCoeff_pos
  have hh := P.hCoeff_pos
  have hbound (c : ℝ) (hc : 0 < c) :
      0 < P.ammoniaFlux e c ∧ P.seiFE η e c < 1 / (1 + η) := by
    obtain ⟨ha, hfe⟩ := sei_fe_from_fluxes P η e c hη.le he hc
    refine ⟨ha, ?_⟩
    rw [hfe]
    exact one_div_lt_one_div_of_lt (by positivity) (lt_add_of_pos_right _ (by positivity))
  have hlim : Tendsto (P.seiFE η e) (𝓝[>] 0) (𝓝 (1 / (1 + η))) := by
    have hcont : ContinuousAt (fun c => 1 / (1 + η + P.hCoeff / (3 * P.nCoeff) * c * e))
        (0 : ℝ) := by
      fun_prop (disch := simp only [mul_zero, zero_mul, add_zero]; positivity)
    have hright : Tendsto (fun c => 1 / (1 + η + P.hCoeff / (3 * P.nCoeff) * c * e))
        (𝓝[>] 0) (𝓝 (1 / (1 + η))) := by
      simpa [ContinuousWithinAt] using hcont.continuousWithinAt (s := Ioi 0)
    apply hright.congr'
    filter_upwards [self_mem_nhdsWithin] with c hc
    exact (sei_fe_from_fluxes P η e c hη.le he hc).2.symm
  refine ⟨(loss_ratio_to_share η hη).2.2, hbound, ⟨?_, ?_⟩, hlim, ?_⟩
  · rintro _ ⟨c, hc, rfl⟩
    exact (hbound c hc).2.le
  · intro b hb
    apply le_of_tendsto hlim
    filter_upwards [self_mem_nhdsWithin] with c hc
    exact hb (mem_image_of_mem _ hc)
  · have hcont : ContinuousAt (P.ammoniaFlux e) 0 := by
      unfold ElectrochemicalParams.ammoniaFlux ElectrochemicalParams.commonFactor
      have hKN := P.KN_pos
      have hN := P.aN_pos
      fun_prop (disch := simp only [mul_zero, zero_mul, add_zero]; positivity)
    simpa [ContinuousWithinAt, ElectrochemicalParams.ammoniaFlux, ElectrochemicalParams.commonFactor]
      using hcont.continuousWithinAt (s := Ioi 0)

/-- Any positive-feed sequence approaching the ceiling must lose throughput. -/
theorem sei_ceiling_requires_vanishing_flux (P : ElectrochemicalParams) (η e : ℝ)
    (hη : 0 < η) (he : 0 < e) (c : ℕ → ℝ) (hc : ∀ i, 0 < c i)
    (hlim : Tendsto (fun i => P.seiFE η e (c i)) atTop (𝓝 (1 / (1 + η)))) :
    Tendsto c atTop (𝓝[>] 0) ∧ Tendsto (fun i => P.ammoniaFlux e (c i)) atTop (𝓝 0) := by
  have hn := P.nCoeff_pos
  have hh := P.hCoeff_pos
  have hrecip : Tendsto (fun i => 1 / P.seiFE η e (c i)) atTop (𝓝 (1 + η)) := by
    simpa only [one_div_one_div, Pi.div_def] using
      (tendsto_const_nhds (x := (1 : ℝ))).div hlim (by positivity)
  have hzero := (hrecip.sub_const (1 + η)).div_const (P.hCoeff / (3 * P.nCoeff) * e)
  rw [sub_self, zero_div] at hzero
  have hright : Tendsto c atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hzero.congr' ?_, Eventually.of_forall hc⟩
    apply Eventually.of_forall
    intro i
    dsimp only
    rw [(sei_fe_from_fluxes P η e (c i) hη.le he (hc i)).2, one_div_one_div,
      add_sub_cancel_left]
    field_simp
  exact ⟨hright, (li_sei_parasitic_fe_supremum P η e hη he).2.2.2.2.comp hright⟩

/-- The closed envelope misses the observation interval exactly above the ratio cutoff. -/
theorem sei_loss_disjoint_threshold (η : ℝ) (hη : 0 < η) :
    (1 / (1 + η) < 94 / 100 ↔ 3 / 47 < η) ∧
    (3 / 47 < η ↔ 6 / 100 < lossShare η) ∧
    (Disjoint (Icc 0 (1 / (1 + η))) (Icc (94 / 100) 1) ↔ 3 / 47 < η) := by
  have ht : 1 / (1 + η) < 94 / 100 ↔ 3 / 47 < η := by
    rw [div_lt_iff₀ (by positivity)]
    constructor <;> intro h <;> linarith
  refine ⟨ht, ?_, ?_⟩
  · rw [← ht, (loss_ratio_to_share η hη).2.2]
    constructor <;> intro h <;> linarith
  · rw [← ht, Set.disjoint_left]
    constructor
    · intro h
      by_contra! hle
      exact h (a := 94 / 100) ⟨by norm_num, hle⟩ ⟨le_rfl, by norm_num⟩
    · exact fun h _ hx hy => (h.trans_le hy.1).not_ge hx.2

/-- At a six percent loss ratio even the positive-feed model reaches the observation band. -/
theorem sei_six_percent_ratio_overlap (P : ElectrochemicalParams) (e : ℝ) (he : 0 < e) :
    lossShare (6 / 100) = 3 / 53 ∧
    IsLUB (P.seiFE (6 / 100) e '' Ioi 0) (50 / 53) ∧
    (94 : ℝ) / 100 < 50 / 53 ∧
    ¬ Disjoint (Icc (0 : ℝ) (50 / 53)) (Icc (94 / 100) 1) ∧
    ∃ c, 0 < c ∧ P.seiFE (6 / 100) e c ∈ Ioo (94 / 100) 1 := by
  have h := (li_sei_parasitic_fe_supremum P (6 / 100) e (by norm_num) he).2.2.1
  rw [show 1 / (1 + 6 / 100 : ℝ) = 50 / 53 by norm_num] at h
  obtain ⟨x, ⟨c, hc, rfl⟩, hlow, hupp⟩ := h.exists_between (b := 94 / 100) (by norm_num)
  refine ⟨by norm_num [lossShare], h, by norm_num, ?_, c, hc, hlow, hupp.trans_lt (by norm_num)⟩
  exact Set.not_disjoint_iff.mpr ⟨94 / 100, by norm_num, by norm_num⟩

/-- At the cutoff the closed intervals touch, but every positive-feed FE is smaller. -/
theorem sei_critical_ratio_endpoint (P : ElectrochemicalParams) (e : ℝ) (he : 0 < e) :
    lossShare (3 / 47) = 6 / 100 ∧ lossRatio (6 / 100) = 3 / 47 ∧
    IsLUB (P.seiFE (3 / 47) e '' Ioi 0) (94 / 100) ∧
    Icc (0 : ℝ) (94 / 100) ∩ Icc (94 / 100) 1 = {94 / 100} ∧
    (∀ c, 0 < c → P.seiFE (3 / 47) e c < 94 / 100) ∧
    Disjoint (P.seiFE (3 / 47) e '' Ioi 0) (Icc (94 / 100) 1) := by
  have h := li_sei_parasitic_fe_supremum P (3 / 47) e (by norm_num) he
  rw [show 1 / (1 + 3 / 47 : ℝ) = 94 / 100 by norm_num] at h
  refine ⟨by norm_num [lossShare], by norm_num [lossRatio], h.2.2.1,
    Icc_inter_Icc_eq_singleton (by norm_num) (by norm_num), fun c hc => (h.2.1 c hc).2, ?_⟩
  rw [Set.disjoint_left]
  rintro _ ⟨c, hc, rfl⟩ hx
  exact (h.2.1 c hc).2.not_ge hx.1

theorem sei_eight_percent_ratio_disjoint (P : ElectrochemicalParams) (e : ℝ) (he : 0 < e) :
    lossShare (8 / 100) = 2 / 27 ∧ (6 : ℝ) / 100 < 2 / 27 ∧
    IsLUB (P.seiFE (8 / 100) e '' Ioi 0) (25 / 27) ∧
    (25 : ℝ) / 27 < 94 / 100 ∧
    Disjoint (Icc (0 : ℝ) (25 / 27)) (Icc (94 / 100) 1) := by
  have h := (li_sei_parasitic_fe_supremum P (8 / 100) e (by norm_num) he).2.2.1
  have hd := (sei_loss_disjoint_threshold (8 / 100) (by norm_num)).2.2.mpr (by norm_num)
  rw [show 1 / (1 + 8 / 100 : ℝ) = 25 / 27 by norm_num] at h hd
  exact ⟨by norm_num [lossShare], by norm_num, h, by norm_num, hd⟩

/-- Li⁺ and H⁺ together consume two electrons per LiH. Only the irreversible
fraction of this current is charged against the nitrogen branch. -/
def lihFE (F rNH3 rLiH rH2 η fraction : ℝ) : ℝ :=
  let vN := 3 * F * rNH3
  let vLiH := 2 * F * rLiH
  vN / (vN + 2 * F * rH2 + fraction * vLiH + η * vN)

private theorem lih_ceiling_normalized (vN vLiH fraction : ℝ) (hn : 0 < vN) :
    vN / (vN + fraction * vLiH) = 1 / (1 + fraction * (vLiH / vN)) := by
  rw [← mul_div_assoc, one_add_div hn.ne', one_div, inv_div]

theorem lih_competing_branch_fe_ceiling (F rNH3 rLiH rH2 η fraction : ℝ)
    (hF : 0 < F) (hn : 0 < rNH3) (hl : 0 < rLiH) (hh : 0 ≤ rH2) (hη : 0 ≤ η)
    (hf : fraction ∈ Ioc (0 : ℝ) 1) :
    let vN := 3 * F * rNH3
    let vLiH := 2 * F * rLiH
    0 < vN ∧ 0 < vLiH ∧ fraction * vLiH ∈ Ioc 0 vLiH ∧
    lihFE F rNH3 rLiH rH2 η fraction ≤ vN / (vN + fraction * vLiH) ∧
    vN / (vN + fraction * vLiH) = 1 / (1 + fraction * (vLiH / vN)) ∧
    1 / (1 + fraction * (vLiH / vN)) < 1 := by
  intro vN vLiH
  have hvn : 0 < vN := by unfold vN; positivity
  have hvl : 0 < vLiH := by unfold vLiH; positivity
  have hfl := mul_pos hf.1 hvl
  refine ⟨hvn, hvl, ⟨hfl, mul_le_of_le_one_left hvl.le hf.2⟩, ?_,
    lih_ceiling_normalized _ _ _ hvn, ?_⟩
  · apply div_le_div_of_nonneg_left hvn.le (add_pos hvn hfl)
    have hher : 0 ≤ 2 * F * rH2 := by positivity
    exact (add_le_add_left (le_add_of_nonneg_right hher) _).trans
      (le_add_of_nonneg_right (mul_nonneg hη hvn.le))
  · have hr := mul_pos hf.1 (div_pos hvl hvn)
    exact (div_lt_one (add_pos one_pos hr)).mpr (lt_add_of_pos_right _ hr)

/-- The relative electron current must grow strictly. Growth of the LiH flux alone
does not control the ceiling when the ammonia flux also changes. -/
theorem lih_fe_ceiling_strict_anti (F fraction : ℝ) (rNH3 rLiH : ℝ → ℝ)
    (hF : 0 < F) (hf : fraction ∈ Ioc (0 : ℝ) 1)
    (hn : ∀ c, 0 < c → 0 < rNH3 c) (hl : ∀ c, 0 < c → 0 < rLiH c)
    (hratio : StrictMonoOn (fun c => (2 * F * rLiH c) / (3 * F * rNH3 c)) (Ioi 0)) :
    StrictAntiOn (fun c => (3 * F * rNH3 c) /
      (3 * F * rNH3 c + fraction * (2 * F * rLiH c))) (Ioi 0) := by
  intro c hc d hd hcd
  have hnc := mul_pos (mul_pos (show (0 : ℝ) < 3 by norm_num) hF) (hn c hc)
  have hnd := mul_pos (mul_pos (show (0 : ℝ) < 3 by norm_num) hF) (hn d hd)
  have hlc := mul_pos (mul_pos two_pos hF) (hl c hc)
  dsimp only
  rw [lih_ceiling_normalized _ _ _ hnc, lih_ceiling_normalized _ _ _ hnd]
  exact one_div_lt_one_div_of_lt (add_pos one_pos (mul_pos hf.1 (div_pos hlc hnc)))
    (add_lt_add_right (mul_lt_mul_of_pos_left (hratio hc hd hcd) hf.1) _)

/-- One-electron lithium reduction with fixed electrolyte activity absorbed into E0. -/
structure LithiumCell where
  E0 : ℝ
  R : ℝ
  T : ℝ
  F : ℝ
  activity : ℝ
  R_pos : 0 < R
  T_pos : 0 < T
  F_pos : 0 < F
  alloy_activity : activity ∈ Ioo (0 : ℝ) 1

def LithiumCell.equilibrium (C : LithiumCell) (a : ℝ) : ℝ :=
  NernstEquation.nernst C.E0 C.R C.T 1 C.F a

/-- The thermodynamic window exists independently of forward nitridation kinetics. -/
theorem underpotential_window_width (C : LithiumCell) :
    C.equilibrium C.activity - C.equilibrium 1 =
      C.R * C.T / C.F * Real.log (1 / C.activity) ∧
    0 < C.equilibrium C.activity - C.equilibrium 1 := by
  unfold LithiumCell.equilibrium
  rw [NernstEquation.nernst_at_unit_quotient,
    NernstEquation.nernst_eq_standard_add_log_inv C.alloy_activity.1, one_mul,
    add_sub_cancel_left]
  exact ⟨rfl, mul_pos (div_pos (mul_pos C.R_pos C.T_pos) C.F_pos)
    (Real.log_pos ((one_lt_div C.alloy_activity.1).mpr C.alloy_activity.2))⟩

/-- A signed current and uncompensated resistance determine the interfacial potential. -/
structure PotentialHistory where
  applied : ℝ → ℝ
  current : ℝ → ℝ
  resistance : ℝ
  duration : ℝ
  resistance_nonneg : 0 ≤ resistance
  duration_pos : 0 < duration

def PotentialHistory.effective (H : PotentialHistory) (t : ℝ) : ℝ :=
  H.applied t - H.current t * H.resistance

/-- With protons available, the six-electron cycle has a cathodic Butler–Volmer
factor below the alloy equilibrium potential. Its rate constant is independent
of the thermodynamic window. -/
def LithiumCell.alloyCurrent (C : LithiumCell) (kAlloy aN c alpha u : ℝ) : ℝ :=
  if u < C.equilibrium C.activity ∧ 0 < c then
    6 * C.F * bvForward kAlloy alpha (C.F / (C.R * C.T)) (C.equilibrium C.activity - u) *
      aN * C.activity
  else 0

/-- The two hypotheses can have different finite total side currents. -/
def currentFE (jN jSide : ℝ) : ℝ := jN / (jN + jSide)

/-- The bulk hypothesis requires an initial inventory or a deposition opportunity
at some time up to measurement. Positive total current makes the bulk FE defined
even with no nitrogen current. The alloy model has a separate kinetic coefficient. -/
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
    0 < currentFE jAlloy jAlloySide - currentFE jBulk jBulkSide := by
  intro jAlloy
  have hb : jBulk = 0 := by
    refine le_antisymm (le_of_not_gt fun h => ?_) hbulk
    rcases hrequires h with hs | ⟨t, ht, hu⟩
    · exact hs.ne hinit.symm
    · exact (hhistory t ht).1.not_ge hu
  have hu := (hhistory H.duration ⟨H.duration_pos.le, le_rfl⟩).2
  have ha : 0 < jAlloy := by
    unfold jAlloy LithiumCell.alloyCurrent
    rw [ite_eq_left ⟨hu, hc⟩]
    exact mul_pos (mul_pos (mul_pos (mul_pos (by norm_num) C.F_pos)
      (bvForward_pos hk _ _ _)) hn) C.alloy_activity.1
  have hzero : currentFE jBulk jBulkSide = 0 := by simp [currentFE, hb]
  have hpos : 0 < currentFE jAlloy jAlloySide := div_pos ha (add_pos_of_pos_of_nonneg ha hside)
  obtain ⟨hwidth, hwidth_pos⟩ := underpotential_window_width C
  exact ⟨hwidth, hwidth_pos, hb, ha, by simpa [hb] using hmeasured, hzero, hpos,
    sub_pos.mpr (hzero.trans_lt hpos)⟩

end
end Papers.NH3SynthesisMechanisms.ElectroLiSEI
