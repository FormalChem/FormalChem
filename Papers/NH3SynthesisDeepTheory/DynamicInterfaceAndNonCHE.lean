import Papers.NH3SynthesisDeepTheory.Common
import Papers.NH3SynthesisMechanisms.VolcanoDecoupling
import Chemlib.Foundations.Stoichiometry

/-!
# Dynamic SEI transport, non-CHE barriers and chemical looping

## ModelAssumptions

The parabolic film limits proton supply. The competing Langmuir rates have fixed
adsorption parameters and no additional LiH branch. Recovery losses apply to the
integrated nitrogen charge. The two affine PCET barriers have opposite slopes
and an unrestricted descriptor, while the electric field has a finite window.
The looping reactions track integer inventories of Li, N and H.
-/

namespace Papers.NH3SynthesisDeepTheory.DynamicInterfaceAndNonCHE

open Set
open Papers.NH3SynthesisMechanisms.VolcanoDecoupling
open Chemlib.Foundations.Stoichiometry

noncomputable section

/-! ## Growing solid electrolyte interphase -/

def seiThickness (L₀ D t : ℝ) : ℝ := Real.sqrt (L₀ ^ 2 + 2 * D * t)

def protonSupply (L₀ D κ c₀ t : ℝ) : ℝ := c₀ / (1 + κ * seiThickness L₀ D t)

def instantaneousFE (η α c : ℝ) : ℝ := 1 / (1 + η + α * c)

def ammoniaCurrent (A Kₕ Kₙ c : ℝ) : ℝ := A * (c / (1 + Kₕ * c + Kₙ))

/-- With positive current prefactor, growing SEI improves selectivity while
reducing ammonia current. The efficiency ceiling is strict at every finite time. -/
theorem dynamic_sei_parabolic_flux_and_fe (L₀ D κ c₀ η α A Kₕ Kₙ : ℝ)
    (hL₀ : 0 < L₀) (hD : 0 < D) (hκ : 0 < κ) (hc₀ : 0 < c₀)
    (hη : 0 ≤ η) (hα : 0 < α) (hA : 0 < A) (hKₕ : 0 ≤ Kₕ) (hKₙ : 0 ≤ Kₙ) :
    StrictAntiOn (protonSupply L₀ D κ c₀) (Ici 0) ∧
    StrictMonoOn (fun t => instantaneousFE η α (protonSupply L₀ D κ c₀ t)) (Ici 0) ∧
    (∀ t ∈ Ici (0 : ℝ), instantaneousFE η α (protonSupply L₀ D κ c₀ t) < 1 / (1 + η)) ∧
    StrictAntiOn (fun t => ammoniaCurrent A Kₕ Kₙ (protonSupply L₀ D κ c₀ t)) (Ici 0) := by
  have hL (t : ℝ) (ht : t ∈ Ici (0 : ℝ)) : 0 < seiThickness L₀ D t := by
    change 0 ≤ t at ht
    exact Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg (pow_pos hL₀ 2) (by positivity))
  have hc (t : ℝ) (ht : t ∈ Ici (0 : ℝ)) : 0 < protonSupply L₀ D κ c₀ t :=
    div_pos hc₀ (add_pos one_pos (mul_pos hκ (hL t ht)))
  have hs : StrictAntiOn (protonSupply L₀ D κ c₀) (Ici 0) := by
    intro s hs t _ hst
    apply div_lt_div_of_pos_left hc₀ (add_pos one_pos (mul_pos hκ (hL s hs)))
    apply add_lt_add_right (mul_lt_mul_of_pos_left _ hκ)
    change 0 ≤ s at hs
    exact Real.sqrt_lt_sqrt (by positivity) (add_lt_add_right
      (mul_lt_mul_of_pos_left hst (by positivity)) _)
  refine ⟨hs, ?_, ?_, ?_⟩
  · intro s hs' t ht hst
    exact div_lt_div_of_pos_left one_pos
      (add_pos (by positivity) (mul_pos hα (hc t ht)))
      (add_lt_add_right (mul_lt_mul_of_pos_left (hs hs' ht hst) hα) _)
  · intro t ht
    exact div_lt_div_of_pos_left one_pos (by positivity)
      (lt_add_of_pos_right _ (mul_pos hα (hc t ht)))
  · intro s hs' t ht hst
    have hden (u : ℝ) (hu : u ∈ Ici (0 : ℝ)) :
        0 < 1 + Kₕ * protonSupply L₀ D κ c₀ u + Kₙ := by
      have := hc u hu
      positivity
    apply mul_lt_mul_of_pos_left _ hA
    rw [div_lt_div_iff₀ (hden t ht) (hden s hs')]
    linarith only [mul_lt_mul_of_pos_left (hs hs' ht hst) (by positivity : 0 < 1 + Kₙ)]

/-- `h ∈ [0, 1)` is a lower bound on the unrecovered hydrolysis fraction of the
integrated nitrogen charge `QN` (`h ≤ 1 - Qrec / QN`, encoded via `Qrec ≤ (1 - h) * QN`),
including uncollected ammonia. Ammonia recovered by hydrolysis of `Li₃N` contributes to
the recovered charge equivalent `Qrec`. -/
theorem finite_li_inventory_cumulative_fe_bound (Qtot QN Qrec η h : ℝ)
    (hη : 0 ≤ η) (hh : h ∈ Ico (0 : ℝ) 1)
    (hN : 0 < (1 + η) * QN) (htot : (1 + η) * QN ≤ Qtot)
    (hrec : Qrec ≤ (1 - h) * QN) :
    Qrec / Qtot ≤ (1 - h) / (1 + η) ∧ (0 < h → Qrec / Qtot < 1 / (1 + η)) := by
  have hden : 0 < 1 + η := by positivity
  have hb : Qrec / Qtot ≤ (1 - h) / (1 + η) := by
    rw [div_le_div_iff₀ (hN.trans_le htot) hden]
    linarith only [mul_le_mul_of_nonneg_right hrec hden.le,
      mul_le_mul_of_nonneg_left htot (sub_nonneg.mpr hh.2.le)]
  exact ⟨hb, fun hpos => hb.trans_lt (div_lt_div_of_pos_right (sub_lt_self _ hpos) hden)⟩

/-! ## Affine PCET barriers and field-dependent equilibrium -/

/-- Dipole, polarizability and pH coefficient in a common system of units. -/
structure StarkResponse where
  μ : ℝ
  α : ℝ
  c : ℝ

def StarkResponse.shift (r : StarkResponse) (E ΔpH : ℝ) : ℝ :=
  -r.μ * E - r.α * E ^ 2 / 2 + r.c * ΔpH

structure PCET where
  a₁ : ℝ
  a₂ : ℝ
  b₁ : ℝ
  b₂ : ℝ
  first : StarkResponse
  second : StarkResponse

def PCET.barrier (P : PCET) (E ΔpH x : ℝ) : ℝ :=
  singleBarrier P.a₁ P.a₂ (P.b₁ + P.first.shift E ΔpH) (P.b₂ + P.second.shift E ΔpH) x

def PCET.minimum (P : PCET) (E ΔpH : ℝ) : ℝ :=
  volcanoMinimum P.a₁ P.a₂ (P.b₁ + P.first.shift E ΔpH) (P.b₂ + P.second.shift E ΔpH)

def PCET.weighted (P : PCET) (u v : ℝ) : ℝ := (P.a₂ * u + P.a₁ * v) / (P.a₁ + P.a₂)

def PCET.effective (P : PCET) : StarkResponse :=
  ⟨P.weighted P.first.μ P.second.μ, P.weighted P.first.α P.second.α,
    P.weighted P.first.c P.second.c⟩

/-- The shifted minimum is attained over all descriptors. Each step's response
is weighted by the magnitude of the opposite slope. -/
theorem non_che_stark_ph_weighted_shift (P : PCET) (E ΔpH : ℝ)
    (ha₁ : 0 < P.a₁) (ha₂ : 0 < P.a₂) :
    IsLeast (range (P.barrier E ΔpH)) (P.minimum E ΔpH) ∧
    P.minimum E ΔpH = P.minimum 0 0 - P.effective.μ * E -
      P.effective.α * E ^ 2 / 2 + P.effective.c * ΔpH := by
  have h (x : ℝ) := single_site_volcano_ceiling P.a₁ P.a₂
    (P.b₁ + P.first.shift E ΔpH) (P.b₂ + P.second.shift E ΔpH) x ha₁ ha₂
  refine ⟨⟨⟨_, (h _).2.mpr rfl⟩, ?_⟩, ?_⟩
  · rintro _ ⟨x, rfl⟩
    exact (h x).1
  · simp only [PCET.minimum, volcanoMinimum, StarkResponse.shift, PCET.effective, PCET.weighted]
    ring

def equilibriumPotential (U₀ : ℝ) (eq : StarkResponse) (E ΔpH : ℝ) : ℝ :=
  U₀ + eq.μ * E + eq.α * E ^ 2 / 2 - eq.c * ΔpH

def PCET.floor (P : PCET) (U₀ : ℝ) (eq : StarkResponse) (E ΔpH : ℝ) : ℝ :=
  equilibriumPotential U₀ eq E ΔpH + P.minimum E ΔpH

private theorem floor_shift (P : PCET) (U₀ : ℝ) (eq : StarkResponse)
    (ha₁ : 0 < P.a₁) (ha₂ : 0 < P.a₂) (E ΔpH : ℝ) :
    P.floor U₀ eq E ΔpH - P.floor U₀ eq 0 0 =
      -(P.effective.μ - eq.μ) * E - (P.effective.α - eq.α) * E ^ 2 / 2 +
      (P.effective.c - eq.c) * ΔpH := by
  unfold PCET.floor equilibriumPotential
  rw [(non_che_stark_ph_weighted_shift P E ΔpH ha₁ ha₂).2]
  ring

/-- Invariance for all fields and pH shifts determines the three effective
coefficients. Identical responses of both steps and equilibrium suffice. -/
theorem non_che_overpotential_common_mode_invariance (P : PCET) (U₀ : ℝ) (eq : StarkResponse)
    (ha₁ : 0 < P.a₁) (ha₂ : 0 < P.a₂) :
    ((∀ E ΔpH, P.floor U₀ eq E ΔpH = P.floor U₀ eq 0 0) ↔
      P.effective.μ = eq.μ ∧ P.effective.α = eq.α ∧ P.effective.c = eq.c) ∧
    (P.first = eq → P.second = eq → ∀ E ΔpH, P.floor U₀ eq E ΔpH = P.floor U₀ eq 0 0) := by
  have shift := floor_shift P U₀ eq ha₁ ha₂
  have cancel (hμ : P.effective.μ = eq.μ) (hα : P.effective.α = eq.α)
      (hc : P.effective.c = eq.c) (E ΔpH : ℝ) : P.floor U₀ eq E ΔpH = P.floor U₀ eq 0 0 := by
    rw [← sub_eq_zero, shift, hμ, hα, hc]
    ring
  refine ⟨⟨?_, fun ⟨hμ, hα, hc⟩ => cancel hμ hα hc⟩, ?_⟩
  · intro hinv
    have h (E p : ℝ) := (shift E p).symm.trans (sub_eq_zero.mpr (hinv E p))
    exact ⟨by linarith only [h 1 0, h (-1) 0], by linarith only [h 1 0, h (-1) 0],
      by linarith only [h 0 1]⟩
  · intro h₁ h₂
    have hw (u : ℝ) : P.weighted u u = u := by
      rw [PCET.weighted, div_eq_iff (add_pos ha₁ ha₂).ne']
      ring
    apply cancel <;> simp only [PCET.effective, h₁, h₂, hw]

/-! ## Optimization over a bounded electric-field window -/

/-- For nonnegative net polarizability a single endpoint maximizes both terms
in the reduction. If the dipole vanishes, both endpoints attain the same value. -/
private theorem boundary_reduction {f : ℝ → ℝ} {μ α M : ℝ}
    (hM : 0 < M) (hα : 0 ≤ α) (hf : ∀ x, f x - f 0 = -μ * x - α * x ^ 2 / 2) :
    ∃ b ∈ Icc (-M) M, (b = -M ∨ b = M) ∧
      f 0 - f b = |μ| * M + α * M ^ 2 / 2 ∧ ∀ x ∈ Icc (-M) M, f b ≤ f x := by
  obtain ⟨b, hb, he, hp⟩ : ∃ b ∈ Icc (-M) M, (b = -M ∨ b = M) ∧ μ * b = |μ| * M := by
    rcases lt_or_ge μ 0 with h | h
    · exact ⟨-M, left_mem_Icc.mpr (neg_le_self hM.le), Or.inl rfl,
        by rw [abs_of_neg h, neg_mul, mul_neg]⟩
    · exact ⟨M, right_mem_Icc.mpr (neg_le_self hM.le), Or.inr rfl, by rw [abs_of_nonneg h]⟩
  have hs : b ^ 2 = M ^ 2 := by rcases he with rfl | rfl <;> ring
  have hbest : f 0 - f b = |μ| * M + α * M ^ 2 / 2 := by
    rw [← hp, ← hs]
    linarith only [hf b]
  refine ⟨b, hb, he, hbest, ?_⟩
  intro x hx
  have hl : μ * x ≤ |μ| * M := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_le.mpr hx) (abs_nonneg μ)
  linarith only [hbest, hl, hf x, mul_le_mul_of_nonneg_left (sq_le_sq' hx.1 hx.2) hα]

/-- The first-order term in the expansion about the clipped vertex is
nonnegative even when the unconstrained vertex lies outside the window. -/
private theorem clipped_minimum {f : ℝ → ℝ} {μ α M : ℝ}
    (hM : 0 < M) (hα : α < 0) (hf : ∀ x, f x - f 0 = -μ * x - α * x ^ 2 / 2) :
    let c := max (-M) (min M (μ / |α|))
    c ∈ Icc (-M) M ∧
    (∀ x ∈ Icc (-M) M, f c ≤ f x ∧ (f x = f c ↔ x = c)) ∧
    ((∃ x ∈ Icc (-M) M, f x < f 0) ↔ μ ≠ 0) := by
  intro c
  have ha := abs_pos.mpr hα.ne
  have hc : c ∈ Icc (-M) M := ⟨le_max_left _ _, max_le (neg_le_self hM.le) (min_le_left _ _)⟩
  have hfirst (x : ℝ) (hx : x ∈ Icc (-M) M) : 0 ≤ (|α| * c - μ) * (x - c) := by
    unfold c
    rcases le_total (μ / |α|) (-M) with hl | hl
    · rw [min_eq_right (hl.trans (neg_le_self hM.le)), max_eq_left hl]
      exact mul_nonneg (sub_nonneg.mpr (by rw [mul_comm]; exact (div_le_iff₀ ha).mp hl))
        (sub_nonneg.mpr hx.1)
    rcases le_total M (μ / |α|) with hr | hr
    · rw [min_eq_left hr, max_eq_right (neg_le_self hM.le)]
      exact mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr (by rw [mul_comm]; exact (le_div_iff₀ ha).mp hr)) (sub_nonpos.mpr hx.2)
    rw [min_eq_right hr, max_eq_right hl, mul_div_cancel₀ _ ha.ne', sub_self, zero_mul]
  have hstrict (x : ℝ) (hx : x ∈ Icc (-M) M) (hne : x ≠ c) : f c < f x := by
    have hgap : f x - f c = (|α| * c - μ) * (x - c) + |α| * (x - c) ^ 2 / 2 := by
      rw [abs_of_neg hα]
      linarith only [hf x, hf c]
    rw [← sub_pos, hgap]
    exact add_pos_of_nonneg_of_pos (hfirst x hx)
      (half_pos (mul_pos ha (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))))
  refine ⟨hc, ?_, ?_, ?_⟩
  · intro x hx
    by_cases h : x = c
    · simp [h]
    · exact ⟨(hstrict x hx h).le, iff_of_false (hstrict x hx h).ne' h⟩
  · rintro ⟨x, _, hx⟩ hμ
    have h := hf x
    rw [hμ] at h
    linarith only [hx, h, mul_nonpos_of_nonpos_of_nonneg hα.le (sq_nonneg x)]
  · intro hμ
    have hne : c ≠ 0 := by
      simp [c, max_eq_iff, min_eq_iff, div_eq_zero_iff, hμ, hM.ne', ha.ne']
    exact ⟨c, hc, hstrict 0 ⟨(neg_nonpos.mpr hM.le), hM.le⟩ hne.symm⟩

/-- At fixed zero pH shift, the net coefficients determine both the existence
of a strict improvement and the location of the optimum. In the concave case
at least one endpoint improves the floor, with the choice depending on the dipole. -/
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
    (reduces ↔ μ ≠ 0 ∨ 0 < α) := by
  intro f μ α D reduces
  have hf (x : ℝ) : f x - f 0 = -μ * x - α * x ^ 2 / 2 := by
    simpa only [mul_zero, add_zero] using floor_shift P U₀ eq ha₁ ha₂ x 0
  have hgap (x y a b : ℝ) (hab : a + b = 1) :
      a * f x + b * f y - f (a * x + b * y) = -α * a * b * (x - y) ^ 2 / 2 := by
    have h (z : ℝ) := sub_eq_iff_eq_add.mp (hf z)
    rw [h x, h y, h (a * x + b * y), show b = 1 - a by linarith only [hab]]
    ring
  have hlin (hα : α = 0) : (reduces ↔ μ ≠ 0) ∧
      IsGreatest ((fun E => f 0 - f E) '' D) (|μ| * M) := by
    obtain ⟨b, hb, _, hbest, hl⟩ := boundary_reduction hM hα.ge hf
    rw [hα, zero_mul, zero_div, add_zero] at hbest
    refine ⟨⟨?_, ?_⟩, ⟨b, hb, hbest⟩, ?_⟩
    · rintro ⟨x, hx, hlt⟩ hμ
      rw [hμ, abs_zero, zero_mul] at hbest
      linarith only [hl x hx, hlt, hbest]
    · intro hμ
      exact ⟨b, hb, sub_pos.mp (hbest.symm ▸ mul_pos (abs_pos.mpr hμ) hM)⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact (sub_le_sub_left (hl x hx) _).trans_eq hbest
  have hpos (hα : 0 < α) : ∃ b ∈ D, (b = -M ∨ b = M) ∧
      f b < f 0 ∧ f 0 - f b = |μ| * M + α * M ^ 2 / 2 ∧ ∀ x ∈ D, f b ≤ f x := by
    obtain ⟨b, hb, he, hbest, hl⟩ := boundary_reduction hM hα.le hf
    exact ⟨b, hb, he, sub_pos.mp (by rw [hbest]; positivity), hbest, hl⟩
  refine ⟨hf, hlin, fun hα => ⟨⟨convex_Icc _ _, ?_⟩, clipped_minimum hM hα hf⟩,
    fun hα => ⟨⟨convex_Icc _ _, ?_⟩, hpos hα⟩, ?_⟩
  · intro x _ y _ hxy a b ha hb hab
    simp only [smul_eq_mul]
    rw [← sub_pos, hgap x y a b hab]
    exact half_pos (mul_pos (mul_pos (mul_pos (neg_pos.mpr hα) ha) hb)
      (sq_pos_of_ne_zero (sub_ne_zero.mpr hxy)))
  · intro x _ y _ hxy a b ha hb hab
    simp only [smul_eq_mul]
    rw [← sub_neg, hgap x y a b hab]
    have hs := sq_pos_of_ne_zero (sub_ne_zero.mpr hxy)
    rw [neg_mul, neg_mul, neg_mul, neg_div]
    exact neg_neg_of_pos (by positivity)
  · rcases lt_trichotomy α 0 with h | h | h
    · rw [or_iff_left (not_lt.mpr h.le)]
      exact (clipped_minimum hM h hf).2.2
    · rw [or_iff_left (not_lt.mpr h.le)]
      exact (hlin h).1
    · obtain ⟨b, hb, _, hlt, _⟩ := hpos h
      exact iff_of_true ⟨b, hb, hlt⟩ (Or.inr h)

/-! ## Integer balances in the hydride, imide and amide cycles -/

inductive LoopAtom
  | Li | N | H

inductive LoopSpecies
  | LiH | N₂ | Li₂NH | H₂ | LiNH₂ | NH₃
  deriving DecidableEq

instance : Fintype LoopSpecies where
  elems := {.LiH, .N₂, .Li₂NH, .H₂, .LiNH₂, .NH₃}
  complete s := by cases s <;> simp

inductive LoopStage
  | nitridation | imideHydrogenation | amideFormation | amideHydrogenation | net

/-- The rows count Li, N and H atoms per formula unit. -/
def loopAtoms : ElementMatrix LoopAtom LoopSpecies := Matrix.of fun e s =>
  let counts (li n h : ℤ) := match e with
    | .Li => li
    | .N => n
    | .H => h
  match s with
  | .LiH => counts 1 0 1
  | .N₂ => counts 0 2 0
  | .Li₂NH => counts 2 1 1
  | .H₂ => counts 0 0 2
  | .LiNH₂ => counts 1 1 2
  | .NH₃ => counts 0 1 3

/-- Products have positive coefficients. Each column is one unscaled reaction. -/
def loopChange : LoopStage → LoopSpecies → ℤ :=
  let unit (s : LoopSpecies) : LoopSpecies → ℤ := Pi.single s 1
  fun stage => match stage with
  | .nitridation => 2 • unit .Li₂NH + unit .H₂ - (4 • unit .LiH + unit .N₂)
  | .imideHydrogenation => 4 • unit .LiH + 2 • unit .NH₃ - (2 • unit .Li₂NH + 4 • unit .H₂)
  | .amideFormation => unit .LiH + unit .LiNH₂ - (unit .Li₂NH + unit .H₂)
  | .amideHydrogenation => unit .LiH + unit .NH₃ - (unit .LiNH₂ + unit .H₂)
  | .net => 2 • unit .NH₃ - (unit .N₂ + 3 • unit .H₂)

/-- Each stage conserves all three elements. Summing the signed species vectors
eliminates the carrier and all intermediates in both cycles. -/
theorem hydride_imide_amide_stoichiometric_closure :
    Chemlib.Foundations.Stoichiometry.ElementBalanced loopAtoms
      (Matrix.of fun s r => loopChange r s) ∧
    loopChange .nitridation + loopChange .imideHydrogenation = loopChange .net ∧
    (1 : ℤ) • loopChange .nitridation + (2 : ℤ) • loopChange .amideFormation +
      (2 : ℤ) • loopChange .amideHydrogenation = loopChange .net := by
  refine ⟨?_, ?_, ?_⟩
  · intro e r
    cases e <;> cases r <;> decide +kernel
  · funext s
    cases s <;> decide +kernel
  · funext s
    cases s <;> decide +kernel

/-- Logical equivalence for a two-stage window: `max (ΔG₁ T₁ P₁) (ΔG₂ T₂ P₂) < 0`
holds iff both stage free energies are separately negative (`max_lt_iff`). No
inter-stage cycle work or thermodynamic coupling between the two stages is modeled here. -/
theorem chemical_looping_decoupling_window (ΔG₁ ΔG₂ : ℝ → ℝ → ℝ) (T₁ P₁ T₂ P₂ : ℝ) :
    max (ΔG₁ T₁ P₁) (ΔG₂ T₂ P₂) < 0 ↔ ΔG₁ T₁ P₁ < 0 ∧ ΔG₂ T₂ P₂ < 0 :=
  max_lt_iff

/-! ## Alkali coverage, work function and activation barrier -/

def workFunctionShift (Φ k θ : ℝ) : ℝ := Φ * θ / (1 + k * θ)

def promotedBarrier (E₀ γ Φ k θ : ℝ) : ℝ := E₀ - γ * workFunctionShift Φ k θ

private theorem shift_deriv (Φ k θ : ℝ) (hd : 1 + k * θ ≠ 0) :
    HasDerivAt (workFunctionShift Φ k) (Φ / (1 + k * θ) ^ 2) θ := by
  have h := hasDerivAt_id' θ
  apply ((h.const_mul Φ).fun_div ((h.const_mul k).const_add 1) hd).congr_deriv
  ring

private theorem shift_second_deriv (Φ k θ : ℝ) (hd : 1 + k * θ ≠ 0) :
    deriv (deriv (workFunctionShift Φ k)) θ = -2 * k * Φ / (1 + k * θ) ^ 3 := by
  have h := ((hasDerivAt_id' θ).const_mul k).const_add 1
  have h' : HasDerivAt (fun x => Φ / (1 + k * x) ^ 2) (-2 * k * Φ / (1 + k * θ) ^ 3) θ := by
    apply ((hasDerivAt_const θ Φ).fun_div (h.fun_pow 2) (pow_ne_zero 2 hd)).congr_deriv
    field_simp
    ring
  apply HasDerivAt.deriv
  apply h'.congr_of_eventuallyEq
  filter_upwards [h.continuousAt.eventually_ne hd] with x hx
  exact (shift_deriv Φ k x hx).deriv

/-- Positive depolarization parameter k gives strict concavity on the full
coverage interval. Only full coverage attains the minimum activation barrier. -/
theorem alkali_promoter_work_function_barrier_shift (Φ k E₀ γ : ℝ)
    (hΦ : 0 < Φ) (hk : 0 < k) (hγ : 0 < γ) :
    StrictMonoOn (workFunctionShift Φ k) (Icc 0 1) ∧
    StrictConcaveOn ℝ (Icc 0 1) (workFunctionShift Φ k) ∧
    (∀ θ ∈ Icc (0 : ℝ) 1,
      deriv (deriv (workFunctionShift Φ k)) θ = -2 * k * Φ / (1 + k * θ) ^ 3 ∧
      deriv (deriv (workFunctionShift Φ k)) θ < 0) ∧
    StrictAntiOn (promotedBarrier E₀ γ Φ k) (Icc 0 1) ∧
    (∀ θ ∈ Icc (0 : ℝ) 1, E₀ - γ * Φ / (1 + k) ≤ promotedBarrier E₀ γ Φ k θ ∧
      (promotedBarrier E₀ γ Φ k θ = E₀ - γ * Φ / (1 + k) ↔ θ = 1)) := by
  have hd (θ : ℝ) (hθ : θ ∈ Icc (0 : ℝ) 1) : 0 < 1 + k * θ :=
    add_pos_of_pos_of_nonneg one_pos (mul_nonneg hk.le hθ.1)
  have hc : ContinuousOn (workFunctionShift Φ k) (Icc 0 1) :=
    fun θ hθ => (shift_deriv Φ k θ (hd θ hθ).ne').continuousAt.continuousWithinAt
  have hm : StrictMonoOn (workFunctionShift Φ k) (Icc 0 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hc
    intro θ hθ
    have hp := hd θ (interior_subset hθ)
    rw [(shift_deriv Φ k θ hp.ne').deriv]
    positivity
  have hneg (θ : ℝ) (hθ : θ ∈ Icc (0 : ℝ) 1) :
      deriv (deriv (workFunctionShift Φ k)) θ < 0 := by
    have hp := hd θ hθ
    rw [shift_second_deriv Φ k θ hp.ne', neg_mul, neg_mul, neg_div]
    exact neg_neg_of_pos (by positivity)
  have ha : StrictAntiOn (promotedBarrier E₀ γ Φ k) (Icc 0 1) := by
    intro s hs t ht hst
    exact sub_lt_sub_left (mul_lt_mul_of_pos_left (hm hs ht hst) hγ) _
  refine ⟨hm, strictConcaveOn_of_deriv2_neg' (convex_Icc _ _) hc hneg,
    fun θ hθ => ⟨shift_second_deriv Φ k θ (hd θ hθ).ne', hneg θ hθ⟩, ha, ?_⟩
  intro θ hθ
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.mpr zero_le_one
  have hb : promotedBarrier E₀ γ Φ k 1 = E₀ - γ * Φ / (1 + k) := by
    simp [promotedBarrier, workFunctionShift, mul_div_assoc]
  rw [← hb]
  exact ⟨ha.antitoneOn hθ h1 hθ.2, (ha.eq_iff_eq hθ h1).trans eq_comm⟩

end
end Papers.NH3SynthesisDeepTheory.DynamicInterfaceAndNonCHE
