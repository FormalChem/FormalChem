import Papers.NH3SynthesisMechanisms.Common
import ChemPaperLib.OrganicAndInorganic.KineticIsotopeEffect

/-!
# Conditional exclusion of a mechanism and single-point ambiguity

## ModelAssumptions

A finite cover and its enclosures are inputs. Each closed model interval must miss the
observation interval after the specified observable error. Logarithmic errors multiply
a positive prediction by an exponential, with certified rational factor bounds.
For the low-pressure comparison, the coverage cap is independently established.
For the isotope comparison the only changing mode is a retained harmonic oscillator.
The rates use its ground-state factor at fixed temperature.
-/

namespace Papers.NH3SynthesisMechanisms.FalsificationKernel

open Set
open ChemPaperLib.OrganicAndInorganic.KineticIsotopeEffect

noncomputable section

/-- Strict separation of rational endpoints also separates the real closed intervals. -/
theorem rat_disjoint_witness_sound {lo hi yL yH : ℚ}
    (sep : hi < yL ∨ yH < lo) :
    Disjoint (Icc (lo : ℝ) (hi : ℝ)) (Icc (yL : ℝ) (yH : ℝ)) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  rcases sep with h | h
  · exact (not_lt_of_ge (hy.1.trans hx.2)) (by exact_mod_cast h)
  · exact (not_lt_of_ge (hx.1.trans hy.2)) (by exact_mod_cast h)

/-- Opposite sides of the observation are allowed on different subboxes. -/
theorem box_cover_contrapositive_falsification_linear {P : Type*} {n : ℕ}
    (domain : Set P) (box : Fin n → Set P) (model : P → ℝ)
    (L H : Fin n → ℚ) (yL yH δ : ℚ) (hδ : 0 ≤ δ)
    (cover : ∀ p ∈ domain, ∃ k, p ∈ box k)
    (enclose : ∀ k, ∀ p ∈ box k, model p ∈ Icc (L k : ℝ) (H k : ℝ))
    (sep : ∀ k, H k + δ < yL ∨ yH < L k - δ) :
    ∀ p ∈ domain, model p ∉ Icc (yL : ℝ) (yH : ℝ) ∧
      ∀ e : ℝ, |e| ≤ δ → model p + e ∉ Icc (yL : ℝ) (yH : ℝ) := by
  intro p hp
  obtain ⟨k, hk⟩ := cover p hp
  obtain ⟨lo, hi⟩ := enclose k p hk
  have exclude (e : ℝ) (he : |e| ≤ δ) : model p + e ∉ Icc (yL : ℝ) (yH : ℝ) := by
    apply Set.disjoint_left.mp (rat_disjoint_witness_sound (sep k))
    rw [Rat.cast_sub, Rat.cast_add, sub_eq_add_neg]
    exact ⟨add_le_add lo (abs_le.mp he).1, add_le_add hi (abs_le.mp he).2⟩
  exact ⟨by simpa using exclude 0 (by simpa using hδ), exclude⟩

/-- In log space the rational factors enclose exp on the error interval. -/
theorem box_cover_contrapositive_falsification_log {P : Type*} {n : ℕ}
    (domain : Set P) (box : Fin n → Set P) (model : P → ℝ)
    (L H : Fin n → ℚ) (yL yH δ fLo fHi : ℚ) (hδ : 0 ≤ δ)
    (hL : ∀ k, 0 < L k) (hf : (fLo : ℝ) ≤ Real.exp (-δ) ∧ Real.exp δ ≤ fHi)
    (cover : ∀ p ∈ domain, ∃ k, p ∈ box k)
    (enclose : ∀ k, ∀ p ∈ box k, model p ∈ Icc (L k : ℝ) (H k : ℝ))
    (sep : ∀ k, H k * fHi < yL ∨ yH < L k * fLo) :
    ∀ p ∈ domain, model p ∉ Icc (yL : ℝ) (yH : ℝ) ∧
      ∀ e : ℝ, |e| ≤ δ → model p * Real.exp e ∉ Icc (yL : ℝ) (yH : ℝ) := by
  intro p hp
  obtain ⟨k, hk⟩ := cover p hp
  obtain ⟨lo, hi⟩ := enclose k p hk
  have hl : 0 ≤ (L k : ℝ) := by exact_mod_cast (hL k).le
  have exclude (e : ℝ) (he : |e| ≤ δ) :
      model p * Real.exp e ∉ Icc (yL : ℝ) (yH : ℝ) := by
    apply Set.disjoint_left.mp (rat_disjoint_witness_sound (sep k))
    rw [Rat.cast_mul, Rat.cast_mul]
    have h₁ := hf.1.trans (Real.exp_le_exp.mpr (abs_le.mp he).1)
    have h₂ := (Real.exp_le_exp.mpr (abs_le.mp he).2).trans hf.2
    exact ⟨(mul_le_mul_of_nonneg_left h₁ hl).trans
      (mul_le_mul_of_nonneg_right lo (Real.exp_pos _).le),
      mul_le_mul hi h₂ (Real.exp_pos _).le ((hl.trans lo).trans hi)⟩
  exact ⟨by simpa using exclude 0 (by simpa using hδ), exclude⟩

/-- Uniform lower bound, where t caps assisted coverage, A and B cap repulsion. -/
def orderGapBound (t A B : ℝ) : ℝ :=
  (1 - 2 * t - B * t * (1 - t)) / (2 * (1 + A / 4))

/-- Every assisted order exceeds every pure order by more than the given positive bound. -/
theorem robust_low_pressure_order_separation_bound {x a b t A B z c d : ℝ}
    (hx : 0 < x) (hxt : x ≤ t) (ht : t < 1 / 2)
    (ha : a ∈ Set.Icc 0 A) (hb : b ∈ Set.Icc 0 B)
    (hm : 0 < 1 - 2 * t - B * t * (1 - t))
    (hz : z ∈ Set.Ioo (0 : ℝ) 1) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    0 < orderGapBound t A B ∧ orderGapBound t A B ≤ assisted x a b ∧
      diss z c d < 0 ∧ orderGapBound t A B < assisted x a b - diss z c d := by
  have hv : 0 < 1 - x := by linarith
  have hp := mul_pos hx hv
  have hA := ha.1.trans ha.2
  have hB := hb.1.trans hb.2
  have hq : x * (1 - x) ≤ t * (1 - t) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hxt) (show 0 ≤ 1 - t - x by linarith)]
  have hnum : 1 - 2 * t - B * t * (1 - t) ≤ 1 - 2 * x - b * x * (1 - x) := by
    linarith [mul_le_mul hb.2 hq hp.le hB]
  have hden : 2 * (1 + a * x * (1 - x)) ≤ 2 * (1 + A / 4) := by
    have hq' : x * (1 - x) ≤ 1 / 4 := by nlinarith [sq_nonneg (2 * x - 1)]
    linarith [mul_le_mul ha.2 hq' hp.le hA]
  have ha0 := ha.1
  have hlow : orderGapBound t A B ≤ assisted x a b :=
    div_le_div₀ (hm.le.trans hnum) hnum (by positivity) hden
  have hz0 := hz.1
  have hz1 := sub_pos.mpr hz.2
  have hneg : diss z c d < 0 :=
    div_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) (by positivity)
  exact ⟨div_pos hm (by positivity), hlow, hneg, by linarith⟩

/-- Necessity follows by letting the pure branch approach zero coverage. -/
theorem uniform_low_pressure_gap_iff {t A B : ℝ} (ht0 : 0 < t) (ht : t < 1 / 2)
    (hA : 0 ≤ A) (hB : 0 ≤ B) :
    (∃ ε : ℝ, 0 < ε ∧ ∀ x a b z c d : ℝ,
      0 < x → x ≤ t → a ∈ Set.Icc 0 A → b ∈ Set.Icc 0 B →
      z ∈ Set.Ioo (0 : ℝ) 1 → 0 ≤ c → 0 ≤ d →
      ε ≤ assisted x a b - diss z c d) ↔ 0 < 1 - 2 * t - B * t * (1 - t) := by
  constructor
  · rintro ⟨ε, hε, h⟩
    let z := min (ε / 2) (1 / 2)
    have hz : z ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨lt_min (by positivity) (by norm_num), (min_le_right _ _).trans_lt (by norm_num)⟩
    have he := h t 0 B z 0 0 ht0 le_rfl ⟨le_rfl, hA⟩ ⟨hB, le_rfl⟩ hz le_rfl le_rfl
    simp only [assisted, diss, zero_mul, add_zero, mul_one] at he
    linarith [show z ≤ ε / 2 from min_le_left _ _]
  · intro hm
    refine ⟨orderGapBound t A B, div_pos hm (by positivity), ?_⟩
    intro x a b z c d hx hxt ha hb hz hc hd
    exact (robust_low_pressure_order_separation_bound hx hxt ht ha hb hm hz hc hd).2.2.2.le

/-- A single retained mode has positive curvature on both surfaces. -/
structure RetainedMode where
  reactant : ℝ
  product : ℝ
  reactant_pos : 0 < reactant
  product_pos : 0 < product

def RetainedMode.factor (M : RetainedMode) (H D T : ℝ) : ℝ :=
  zpeKIE M.reactant (some M.product) H D T

/-- At fixed masses and temperature the zero-point factor is realized by two positive
force constants. Softening and stiffening also give the corresponding directions for the
full harmonic quotient, which in general includes the excitation correction. -/
theorem harmonic_ratio_realization {H D T κ : ℝ} (hH : 0 < H) (hm : H < D)
    (hT : 0 < T) (hκ : 0 < κ) :
    ∃ M : RetainedMode, M.factor H D T = κ ∧
      (1 < κ → M.product < M.reactant ∧ 1 < kie M.reactant (some M.product) H D T) ∧
      (κ < 1 → M.reactant < M.product ∧ kie M.reactant (some M.product) H D T < 1) ∧
      groundRate 1 0 M.reactant (some M.product) H T /
        groundRate 1 0 M.reactant (some M.product) D T = κ := by
  let c := (1 / √H - 1 / √D) / 2
  have hc : 0 < c := half_pos (sub_pos.mpr
    (one_div_lt_one_div_of_lt (Real.sqrt_pos.mpr hH) (Real.sqrt_lt_sqrt hH.le hm)))
  let d := Real.log κ * T / c
  let u := 1 + |d|
  have hu : 0 < u := by unfold u; positivity
  have hv : 0 < u + d := by unfold u; linarith [neg_le_abs d]
  let M : RetainedMode := ⟨(u + d)^2, u^2, pow_pos hv 2, pow_pos hu 2⟩
  have hfactor : M.factor H D T = κ := by
    have hgap : netGap M.reactant (some M.product) H D = d * c := by
      simp only [M, netGap, gap, Option.elim_some, zpe, frequency,
        Real.sqrt_sq hv.le, Real.sqrt_sq hu.le, c]
      ring
    rw [RetainedMode.factor, zpeKIE, hgap, show d * c = Real.log κ * T from
      div_mul_cancel₀ _ hc.ne', mul_div_cancel_right₀ _ hT.ne', Real.exp_log hκ]
  refine ⟨M, hfactor, ?_, ?_, (bigeleisenMayer_rateRatio one_pos 0 M.reactant
    (some M.product) H D T).2.trans hfactor⟩
  · intro h
    have hd : 0 < d := div_pos (mul_pos (Real.log_pos h) hT) hc
    have hs : M.product < M.reactant := pow_lt_pow_left₀ (lt_add_of_pos_right u hd)
      hu.le (by decide : 2 ≠ 0)
    exact ⟨hs, (retained_normal_iff M.reactant_pos M.product_pos hH hm hT).mpr hs⟩
  · intro h
    have hd : d < 0 := div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
      (Real.log_neg hκ h) hT) hc
    have hs : M.reactant < M.product := pow_lt_pow_left₀ (by linarith : u + d < u)
      hv.le (by decide : 2 ≠ 0)
    have hrev := (retained_normal_iff M.product_pos M.reactant_pos hH hm hT).mpr hs
    refine ⟨hs, ?_⟩
    simpa only [kie, stateFactor, Option.elim_some, inv_div] using inv_lt_one_of_one_lt₀ hrev

/-- Shared H-feed adsorption constants, with independently fitted cleavage coefficients.
For pure cleavage the isotope shift acts on the dissociative equilibrium constant.
For assisted cleavage the pre-equilibrium factor acts on the effective rate coefficient. -/
structure CleavageFit where
  KN : ℝ
  KH : ℝ
  kd : ℝ
  ka : ℝ
  KN_pos : 0 < KN
  KH_pos : 0 < KH
  kd_pos : 0 < kd
  ka_pos : 0 < ka
  adsorption : RetainedMode
  activation : RetainedMode

def pureAmmonia (k KN K n p : ℝ) : ℝ :=
  2 * k * (KN * n) / (1 + √(K * p) + KN * n) ^ 2

def assistedAmmonia (k KN K n p : ℝ) : ℝ :=
  pureAmmonia k KN K n p * √(K * p)

def CleavageFit.deuteriumK (F : CleavageFit) (H D T : ℝ) : ℝ :=
  F.KH / F.adsorption.factor H D T

def CleavageFit.deuteriumRateCoeff (F : CleavageFit) (H D T : ℝ) : ℝ :=
  F.ka / F.activation.factor H D T

/-- At any one positive feed point both channels can realize the same ammonia rate
and inverse H/D ratio. Their isotope shifts act on different kinetic parameters. -/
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
      F.activation.reactant < F.activation.product := by
  obtain ⟨hρ₀, hρ₁⟩ := hρ
  let t := 3 / √ρ
  have hroot := Real.sqrt_pos.mpr hρ₀
  have hroot₁ : √ρ < 1 := (Real.sqrt_lt' one_pos).mpr (by simpa using hρ₁)
  have ht : 3 < t := (lt_div_iff₀ hroot).mpr (by linarith)
  have ht₀ : 0 < t := by linarith
  let s := t - 2
  have hs₁ : 1 < s := by unfold s; linarith
  have hs : 0 < s := by linarith
  have hsum : 1 + s + 1 = t := by unfold s; ring
  have hrho : ρ * t ^ 2 = 9 := by
    unfold t
    rw [div_pow, Real.sq_sqrt hρ₀.le, mul_div_cancel₀ _ hρ₀.ne']
    norm_num
  -- The dissociative load scales with the square root of the equilibrium constant.
  have hs₂ : 1 < s ^ 2 := one_lt_pow₀ hs₁ (by decide)
  obtain ⟨ads, hads, hsoft, _⟩ := harmonic_ratio_realization hH hm hT (pow_pos hs 2)
  obtain ⟨act, hact, _, hstiff, _⟩ := harmonic_ratio_realization hH hm hT hρ₀
  let KN := 1 / n
  let KH := s ^ 2 / p
  let kd := r₀ * t ^ 2 / 2
  let ka := kd / s
  have hKN : 0 < KN := one_div_pos.mpr hn
  have hKH : 0 < KH := div_pos (pow_pos hs 2) hp
  have hkd : 0 < kd := by unfold kd; positivity
  have hka : 0 < ka := div_pos hkd hs
  let F : CleavageFit := ⟨KN, KH, kd, ka, hKN, hKH, hkd, hka, ads, act⟩
  have hN : KN * n = 1 := div_mul_cancel₀ _ hn.ne'
  have hLoad : √(KH * p) = s := by
    rw [show KH * p = s ^ 2 from div_mul_cancel₀ _ hp.ne', Real.sqrt_sq hs.le]
  have hKD : F.deuteriumK H D T = 1 / p := by
    change KH / ads.factor H D T = _
    rw [hads]
    unfold KH
    field_simp
  have hkaD : F.deuteriumRateCoeff H D T = ka / ρ := by
    change ka / act.factor H D T = _
    rw [hact]
  have hd : pureAmmonia kd KN KH n p = r₀ := by
    rw [pureAmmonia, hN, hLoad, hsum]
    unfold kd
    field_simp
  have ha : assistedAmmonia ka KN KH n p = r₀ := by
    rw [assistedAmmonia, pureAmmonia, hN, hLoad, hsum]
    unfold ka kd
    field_simp
  refine ⟨F, ?_⟩
  dsimp only
  rw [hKD, hkaD]
  change pureAmmonia kd KN KH n p = _ ∧ assistedAmmonia ka KN KH n p = _ ∧ _
  refine ⟨hd, ha, ?_, ?_, one_div_pos.mpr hp, ?_, div_pos hka hρ₀, ?_,
    (hsoft hs₂).1, (hstiff hρ₁).1⟩
  · change pureAmmonia kd KN KH n p / pureAmmonia kd KN (1 / p) n p = ρ
    rw [hd, pureAmmonia, hN, div_mul_cancel₀ _ hp.ne', Real.sqrt_one]
    unfold kd
    norm_num
    field_simp
    linarith only [hrho]
  · change assistedAmmonia ka KN KH n p / assistedAmmonia (ka / ρ) KN KH n p = ρ
    rw [ha, assistedAmmonia, pureAmmonia, hN, hLoad, hsum]
    unfold ka kd
    field_simp
  · change 1 < KH / (1 / p)
    rw [one_div, div_inv_eq_mul, show KH * p = s ^ 2 from div_mul_cancel₀ _ hp.ne']
    exact hs₂
  · change ka / (ka / ρ) = ρ
    field_simp

end
end Papers.NH3SynthesisMechanisms.FalsificationKernel
