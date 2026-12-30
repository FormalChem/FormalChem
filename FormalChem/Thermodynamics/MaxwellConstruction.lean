module

public import Chemlib.Foundations.Premises
public import Chemlib.Thermodynamics.EquationOfStateInterface
public import Chemlib.Thermodynamics.EquationOfStateInterface
public import Chemlib.Thermodynamics.VanDerWaals
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Maxwell construction on a subcritical isotherm

On a volume interval containing both stable branches, the signed area is the difference
of their molar Gibbs energies. Each stable root minimizes Gibbs energy on its branch.
Comparing these minima at two pressures gives strict decrease without differentiating the
inverse isotherm at a spinodal. The outer volume bounds ensure both branches attain the
full spinodal pressure interval. A concrete subcritical van der Waals fluid satisfies
these bounds and has the two stationary volumes 4 and 9.

Reference: H. B. Callen, *Thermodynamics and an Introduction to Thermostatistics*,
2nd ed. (1985), Ch. 9.

## Physical Scope
- Quantities use the units and types declared by this module.
- Positivity and regularity hypotheses mark its admissible regime.
- Equations follow the stated coordinates and constitutive conventions.
- Results cover the finite or asymptotic regime in their hypotheses.
- Behavior outside those hypotheses is not inferred by these results.
-/

@[expose] public section

namespace FormalChem.Thermodynamics.MaxwellConstruction

open Set MeasureTheory Function Filter
open scoped Topology
noncomputable section

/-- Molar Gibbs energy at imposed pressure. -/
def gibbs (f : ℝ → ℝ) (q v : ℝ) : ℝ := f v + q * v

/-- Signed area between the isotherm and the imposed pressure. -/
def area (p : ℝ → ℝ) (q x y : ℝ) : ℝ := ∫ v in x..y, p v - q

/-- A closed portion of the physical isotherm spanning the three inverse branches.
The two coverage inequalities are needed because a stable branch can have a finite
asymptotic pressure. -/
structure Loop (p f : ℝ → ℝ) (a s t b : ℝ) : Prop where
  /-- Left endpoint precedes the first spinodal. -/
  left_lt : a < s
  /-- Ordering of spinodal volumes. -/
  spin_lt : s < t
  /-- Second spinodal precedes the right endpoint. -/
  right_lt : t < b
  /-- Continuous pressure curve. -/
  continuous : ContinuousOn p (Icc a b)
  /-- Pressure is minus the Helmholtz derivative. -/
  helmholtz : ∀ v ∈ Icc a b, HasDerivAt f (-p v) v
  /-- Decreasing liquid branch. -/
  liquid_anti : StrictAntiOn p (Icc a s)
  /-- Increasing intermediate branch. -/
  unstable_mono : StrictMonoOn p (Icc s t)
  /-- Decreasing gas branch. -/
  gas_anti : StrictAntiOn p (Icc t b)
  /-- Liquid branch reaches the upper pressure. -/
  covers_high : p t ≤ p a
  /-- Gas branch reaches the lower pressure. -/
  covers_low : p b ≤ p s

/-- The inverse of pressure restricted to one volume branch, used only on its range. -/
def branchRoot (p : ℝ → ℝ) (x y : ℝ) := invFunOn p (Icc x y)

/-- Area evaluated between the two stable roots at pressure `q`. -/
def phi (p : ℝ → ℝ) (a s t b q : ℝ) : ℝ :=
  area p q (branchRoot p a s q) (branchRoot p t b q)

/-- The affine line of slope `-q` through the liquid point touches both phases
and supports the Helmholtz graph throughout the specified interval. -/
def SupportingTangent (f : ℝ → ℝ) (a b q l g : ℝ) : Prop :=
  HasDerivAt f (-q) l ∧ HasDerivAt f (-q) g ∧
  f g = f l - q * (g - l) ∧ ∀ v ∈ Icc a b, f l - q * (v - l) ≤ f v

/-- A liquid, unstable and vapour root at a common pressure, on the respective branches. -/
def ThreeRoots (p : ℝ → ℝ) (a s t b q l m g : ℝ) : Prop :=
  (l ∈ Icc a s ∧ p l = q) ∧ (m ∈ Icc s t ∧ p m = q) ∧ (g ∈ Icc t b ∧ p g = q)

variable {p f : ℝ → ℝ} {a s t b q x y : ℝ}

private theorem gibbs_deriv (h : HasDerivAt f (-p x) x) (q : ℝ) :
    HasDerivAt (gibbs f q) (q - p x) x := by
  rw [show q - p x = -p x + q * 1 by ring]
  exact h.add ((hasDerivAt_id x).const_mul q)

/-- Signed area as a Gibbs energy difference. -/
theorem area_eq_gibbs_sub (h : Loop p f a s t b) (hx : a ≤ x) (hxy : x ≤ y)
    (hy : y ≤ b) (q : ℝ) : area p q x y = gibbs f q x - gibbs f q y := by
  have sub : uIcc x y ⊆ Icc a b := by
    rw [uIcc_of_le hxy]
    exact Icc_subset_Icc hx hy
  have D (v) (hv : v ∈ uIcc x y) :
      HasDerivAt (fun w => -gibbs f q w) (p v - q) v := by
    rw [show p v - q = -(q - p v) by ring]
    exact (gibbs_deriv (h.helmholtz v (sub hv)) q).neg
  have I : IntervalIntegrable (fun v => p v - q) volume x y :=
    ((h.continuous.mono sub).sub continuousOn_const).intervalIntegrable
  simpa [area, sub_eq_add_neg, add_comm] using intervalIntegral.integral_eq_sub_of_hasDerivAt D I

/-- Ordering of spinodal pressures. -/
theorem spinodal_pressure_lt (h : Loop p f a s t b) : p s < p t :=
  h.unstable_mono (left_mem_Icc.mpr h.spin_lt.le) (right_mem_Icc.mpr h.spin_lt.le) h.spin_lt

/-- Roots on the liquid, intermediate and gas branches. -/
theorem branch_roots (h : Loop p f a s t b) (hq : q ∈ Icc (p s) (p t)) :
    ThreeRoots p a s t b q (branchRoot p a s q) (branchRoot p s t q) (branchRoot p t b q) := by
  have st := h.spin_lt.le
  refine ⟨invFunOn_pos ?_, invFunOn_pos ?_, invFunOn_pos ?_⟩
  · exact intermediate_value_Icc' h.left_lt.le
      (h.continuous.mono (Icc_subset_Icc_right (st.trans h.right_lt.le)))
      ⟨hq.1, hq.2.trans h.covers_high⟩
  · exact intermediate_value_Icc st
      (h.continuous.mono (Icc_subset_Icc h.left_lt.le h.right_lt.le)) hq
  · exact intermediate_value_Icc' h.right_lt.le
      (h.continuous.mono (Icc_subset_Icc_left (h.left_lt.le.trans st)))
      ⟨h.covers_low.trans hq.1, hq.2⟩

/-- Area function as a difference of Gibbs energies. -/
theorem phi_eq_gibbs_sub (h : Loop p f a s t b) (hq : q ∈ Icc (p s) (p t)) :
    phi p a s t b q = gibbs f q (branchRoot p a s q) - gibbs f q (branchRoot p t b q) := by
  obtain ⟨⟨hl, _⟩, _, ⟨hg, _⟩⟩ := branch_roots h hq
  exact area_eq_gibbs_sub h hl.1 (hl.2.trans (h.spin_lt.le.trans hg.1)) hg.2 q

private theorem branch_min {c d r v : ℝ} (h : Loop p f a s t b) (hc : a ≤ c) (hd : d ≤ b)
    (hm : StrictAntiOn p (Icc c d)) (hr : r ∈ Icc c d) (hv : v ∈ Icc c d) (he : p r = q) :
    gibbs f q r ≤ gibbs f q v := by
  rcases le_total v r with hvr | hrv
  · have H := intervalIntegral.integral_nonneg (μ := volume) (f := fun w => p w - q) hvr
      (fun w hw => sub_nonneg.mpr (he ▸ hm.antitoneOn ⟨hv.1.trans hw.1, hw.2.trans hr.2⟩ hr hw.2))
    change 0 ≤ area p q v r at H
    rwa [area_eq_gibbs_sub h (hc.trans hv.1) hvr (hr.2.trans hd) q, sub_nonneg] at H
  · have N : 0 ≤ ∫ w in r..v, -(p w - q) := intervalIntegral.integral_nonneg hrv
      fun w hw => neg_nonneg.mpr (sub_nonpos.mpr (he ▸ hm.antitoneOn hr
        ⟨hr.1.trans hw.1, hw.2.trans hv.2⟩ hw.1))
    rw [intervalIntegral.integral_neg] at N
    change 0 ≤ -area p q r v at N
    rw [area_eq_gibbs_sub h (hc.trans hr.1) hrv (hv.2.trans hd) q] at N
    linarith

/-- The signed area decreases with pressure. -/
theorem phi_strictAntiOn (h : Loop p f a s t b) :
    StrictAntiOn (phi p a s t b) (Icc (p s) (p t)) := by
  intro u hu v hv huv
  obtain ⟨⟨lu, _elu⟩, _, ⟨gu, egu⟩⟩ := branch_roots h hu
  obtain ⟨⟨lv, elv⟩, _, ⟨gv, _egv⟩⟩ := branch_roots h hv
  have L := branch_min h le_rfl (h.spin_lt.le.trans h.right_lt.le) h.liquid_anti lv lu elv
  have G := branch_min h (h.left_lt.le.trans h.spin_lt.le) le_rfl h.gas_anti gu gv egu
  rw [phi_eq_gibbs_sub h hu, phi_eq_gibbs_sub h hv]
  unfold gibbs at *
  nlinarith only [L, G, mul_pos (sub_pos.mpr huv) (sub_pos.mpr (lu.2.trans_lt
    (h.spin_lt.trans_le gv.1)))]

private theorem continuous_branch {c d : ℝ} {S : Set ℝ} (hc : ContinuousOn p (Icc c d))
    (hi : InjOn p (Icc c d)) (hr : ∀ z ∈ S, branchRoot p c d z ∈ Icc c d ∧
      p (branchRoot p c d z) = z) : ContinuousOn (branchRoot p c d) S := by
  let k (z : S) : Icc c d := ⟨branchRoot p c d z, (hr z z.property).1⟩
  have emb := hc.domRestrict.isClosedEmbedding (f := (Icc c d).domRestrict p)
    (fun u v he => Subtype.ext (hi u.property v.property he))
  have hk : Continuous k := emb.isEmbedding.isInducing.continuous_iff.mpr (by
    convert continuous_subtypeVal (p := fun z => z ∈ S) using 1
    funext z
    exact (hr z z.property).2)
  exact continuousOn_iff_continuous_domRestrict.mpr (continuous_subtypeVal.comp hk)

/-- Continuity of the signed area. -/
theorem phi_continuousOn (h : Loop p f a s t b) :
    ContinuousOn (phi p a s t b) (Icc (p s) (p t)) := by
  have L := continuous_branch (h.continuous.mono (Icc_subset_Icc_right
    (h.spin_lt.le.trans h.right_lt.le))) h.liquid_anti.injOn (fun z hz => (branch_roots h hz).1)
  have G := continuous_branch (h.continuous.mono (Icc_subset_Icc_left
    (h.left_lt.le.trans h.spin_lt.le))) h.gas_anti.injOn (fun z hz => (branch_roots h hz).2.2)
  have F : ContinuousOn f (Icc a b) := fun v hv =>
      (h.helmholtz v hv).continuousAt.continuousWithinAt
  have FL := F.comp L (fun z hz => (Icc_subset_Icc_right
    (h.spin_lt.le.trans h.right_lt.le)) (branch_roots h hz).1.1)
  have FG := F.comp G (fun z hz => (Icc_subset_Icc_left
    (h.left_lt.le.trans h.spin_lt.le)) (branch_roots h hz).2.2.1)
  exact ((FL.add (continuousOn_id.mul L)).sub (FG.add (continuousOn_id.mul G))).congr
    (fun z hz => phi_eq_gibbs_sub h hz)

variable {l m g : ℝ}

/-- The outer roots bracket the spinodal points. -/
theorem roots_strictly_bracket_spinodals (r : ThreeRoots p a s t b q l m g)
    (hq : q ∈ Ioo (p s) (p t)) : l < s ∧ s < m ∧ m < t ∧ t < g := by
  obtain ⟨⟨hl, el⟩, ⟨hm, em⟩, ⟨hg, eg⟩⟩ := r
  refine ⟨hl.2.lt_of_ne ?_, hm.1.lt_of_ne ?_, hm.2.lt_of_ne ?_, hg.1.lt_of_ne ?_⟩ <;>
    rintro rfl <;> simp_all [mem_Ioo]

private theorem gibbs_on_lobes (h : Loop p f a s t b) (r : ThreeRoots p a s t b q l m g) :
    StrictMonoOn (gibbs f q) (Icc l m) ∧ StrictAntiOn (gibbs f q) (Icc m g) := by
  obtain ⟨⟨hl, el⟩, ⟨hm, em⟩, ⟨hg, eg⟩⟩ := r
  have D (v) (hv : v ∈ Icc a b) := gibbs_deriv (h.helmholtz v hv) q
  have C : ContinuousOn (gibbs f q) (Icc a b) :=
    fun v hv => (D v hv).continuousAt.continuousWithinAt
  have S₁ := Icc_subset_Icc hl.1 (hm.2.trans h.right_lt.le)
  have S₂ := Icc_subset_Icc (h.left_lt.le.trans hm.1) hg.2
  constructor
  · apply strictMonoOn_of_deriv_pos (convex_Icc l m) (C.mono S₁)
    intro v hv
    rw [interior_Icc] at hv
    rw [(D v (S₁ (mem_Icc_of_Ioo hv))).deriv, sub_pos]
    rcases le_total v s with hs | hs
    · exact (h.liquid_anti hl ⟨hl.1.trans hv.1.le, hs⟩ hv.1).trans_eq el
    · exact (h.unstable_mono ⟨hs, hv.2.le.trans hm.2⟩ hm hv.2).trans_eq em
  · apply strictAntiOn_of_deriv_neg (convex_Icc m g) (C.mono S₂)
    intro v hv
    rw [interior_Icc] at hv
    rw [(D v (S₂ (mem_Icc_of_Ioo hv))).deriv, sub_neg]
    rcases le_total v t with ht | ht
    · exact em ▸ h.unstable_mono hm ⟨hm.1.trans hv.1.le, ht⟩ hv.1
    · exact eg ▸ h.gas_anti ⟨ht, hv.2.le.trans hg.2⟩ hg hv.2

/-- Equal areas are equivalent to equal Gibbs energies. -/
theorem equalArea_iff_equalGibbs (h : Loop p f a s t b) (r : ThreeRoots p a s t b q l m g) :
    area p q l g = 0 ↔ gibbs f q l = gibbs f q g := by
  rw [area_eq_gibbs_sub h r.1.1.1 (r.1.1.2.trans (h.spin_lt.le.trans r.2.2.1.1))
    r.2.2.1.2 q, sub_eq_zero]

/-- Equal Gibbs energies characterize a supporting tangent. -/
theorem equalGibbs_iff_supportingTangent (h : Loop p f a s t b)
    (r : ThreeRoots p a s t b q l m g) :
    gibbs f q l = gibbs f q g ↔ SupportingTangent f a b q l g := by
  obtain ⟨up, down⟩ := gibbs_on_lobes h r
  obtain ⟨⟨hl, el⟩, ⟨hm, _⟩, ⟨hg, eg⟩⟩ := r
  have lm := hl.2.trans hm.1
  have mg := hm.2.trans hg.1
  constructor
  · intro eq
    refine ⟨el ▸ h.helmholtz l ⟨hl.1, hl.2.trans (h.spin_lt.le.trans h.right_lt.le)⟩,
      eg ▸ h.helmholtz g ⟨(h.left_lt.le.trans h.spin_lt.le).trans hg.1, hg.2⟩, ?_, ?_⟩
    · unfold gibbs at eq
      linarith
    · intro v hv
      suffices gibbs f q l ≤ gibbs f q v by unfold gibbs at this; linarith
      by_cases vl : v < l
      · exact branch_min h le_rfl (h.spin_lt.le.trans h.right_lt.le) h.liquid_anti hl
          ⟨hv.1, vl.le.trans hl.2⟩ el
      by_cases gv : g < v
      · rw [eq]
        exact branch_min h (h.left_lt.le.trans h.spin_lt.le) le_rfl h.gas_anti hg
          ⟨hg.1.trans gv.le, hv.2⟩ eg
      rcases le_total v m with vm | mv
      · exact up.monotoneOn (left_mem_Icc.mpr lm) ⟨le_of_not_gt vl, vm⟩ (le_of_not_gt vl)
      · rw [eq]
        exact down.antitoneOn ⟨mv, le_of_not_gt gv⟩ (right_mem_Icc.mpr mg) (le_of_not_gt gv)
  · intro H
    unfold gibbs
    linarith [H.2.2.1]

private theorem lowerLobe_eq (h : Loop p f a s t b) (r : ThreeRoots p a s t b q l m g) :
    (∫ v in l..m, q - p v) = gibbs f q m - gibbs f q l := by
  have A := area_eq_gibbs_sub h r.1.1.1 (r.1.1.2.trans r.2.1.1.1)
    (r.2.1.1.2.trans h.right_lt.le) q
  unfold area at A
  simp_rw [← neg_sub (p _) q]
  rw [intervalIntegral.integral_neg, A]
  ring

/-- Equality of the two lobe areas. -/
theorem equal_lobes_iff (h : Loop p f a s t b) (r : ThreeRoots p a s t b q l m g) :
    (∫ v in l..m, q - p v) = (∫ v in m..g, p v - q) ↔ area p q l g = 0 := by
  change _ = area p q m g ↔ _
  rw [lowerLobe_eq h r, area_eq_gibbs_sub h (h.left_lt.le.trans r.2.1.1.1)
    (r.2.1.1.2.trans r.2.2.1.1) r.2.2.1.2 q, equalArea_iff_equalGibbs h r]
  constructor <;> intro H <;> linarith

/-- Both lobe areas are positive. -/
theorem lobe_areas_pos (h : Loop p f a s t b) (r : ThreeRoots p a s t b q l m g)
    (hq : q ∈ Ioo (p s) (p t)) :
    0 < (∫ v in l..m, q - p v) ∧ 0 < (∫ v in m..g, p v - q) := by
  obtain ⟨ls, sm, mt, tg⟩ := roots_strictly_bracket_spinodals r hq
  have lm := ls.trans sm
  have mg := mt.trans tg
  obtain ⟨up, down⟩ := gibbs_on_lobes h r
  change 0 < _ ∧ 0 < area p q m g
  rw [lowerLobe_eq h r, area_eq_gibbs_sub h (h.left_lt.le.trans r.2.1.1.1) mg.le r.2.2.1.2 q]
  exact ⟨sub_pos.mpr (up (left_mem_Icc.mpr lm.le) (right_mem_Icc.mpr lm.le) lm),
    sub_pos.mpr (down (left_mem_Icc.mpr mg.le) (right_mem_Icc.mpr mg.le) mg)⟩

/-- Opposite signs of the endpoint areas. -/
theorem phi_endpoint_signs (h : Loop p f a s t b) :
    0 < phi p a s t b (p s) ∧ phi p a s t b (p t) < 0 := by
  have st := h.spin_lt
  have ps := spinodal_pressure_lt h
  have low := left_mem_Icc.mpr ps.le
  have high := right_mem_Icc.mpr ps.le
  have rl := branch_roots h low
  have rh := branch_roots h high
  have ls := h.liquid_anti.injOn rl.1.1 (right_mem_Icc.mpr h.left_lt.le) rl.1.2
  have ms := h.unstable_mono.injOn rl.2.1.1 (left_mem_Icc.mpr st.le) rl.2.1.2
  have mt := h.unstable_mono.injOn rh.2.1.1 (right_mem_Icc.mpr st.le) rh.2.1.2
  have gt := h.gas_anti.injOn rh.2.2.1 (left_mem_Icc.mpr h.right_lt.le) rh.2.2.2
  have D := (gibbs_on_lobes h rl).2
  have U := (gibbs_on_lobes h rh).1
  rw [ms] at D
  rw [mt] at U
  have sg := st.trans_le rl.2.2.1.1
  have lt' := rh.1.1.2.trans_lt st
  rw [phi_eq_gibbs_sub h low, phi_eq_gibbs_sub h high, ls, gt, sub_pos, sub_neg]
  exact ⟨D (left_mem_Icc.mpr sg.le) (right_mem_Icc.mpr sg.le) sg,
    U (left_mem_Icc.mpr lt'.le) (right_mem_Icc.mpr lt'.le) lt'⟩

/-- Existence and uniqueness of coexistence pressure. -/
theorem existsUnique_coexistence (h : Loop p f a s t b) :
    ∃! q ∈ Ioo (p s) (p t), phi p a s t b q = 0 := by
  obtain ⟨pos, neg⟩ := phi_endpoint_signs h
  obtain ⟨z, hz, ez⟩ := intermediate_value_Icc' (spinodal_pressure_lt h).le
    (phi_continuousOn h) ⟨neg.le, pos.le⟩
  refine ⟨z, ⟨⟨hz.1.lt_of_ne (fun E => pos.ne' (E ▸ ez)),
    hz.2.lt_of_ne (fun E => neg.ne (E ▸ ez))⟩, ez⟩, ?_⟩
  intro w hw
  exact (phi_strictAntiOn h).injOn (mem_Icc_of_Ioo hw.1) hz (hw.2.trans ez.symm)

/-- One-sided signs on the pressure interval follow from continuity at the spinodals. -/
theorem phi_near_spinodals (h : Loop p f a s t b) :
    (∀ᶠ q in 𝓝[Ioo (p s) (p t)] (p s), 0 < phi p a s t b q) ∧
    (∀ᶠ q in 𝓝[Ioo (p s) (p t)] (p t), phi p a s t b q < 0) := by
  have st := (spinodal_pressure_lt h).le
  have C := phi_continuousOn h
  obtain ⟨pos, neg⟩ := phi_endpoint_signs h
  exact ⟨((C _ (left_mem_Icc.mpr st)).mono Ioo_subset_Icc_self).tendsto.eventually
    (lt_mem_nhds pos), ((C _ (right_mem_Icc.mpr st)).mono Ioo_subset_Icc_self).tendsto.eventually
    (gt_mem_nhds neg)⟩

/-- Equal areas alone characterize the pressure, even if roots coinciding at a
spinodal are allowed as candidates. At the unique solution both lobes are positive
by `lobe_areas_pos`. -/
theorem existsUnique_equal_lobes (h : Loop p f a s t b) :
    ∃! q : ℝ, ∃ l m g : ℝ, ThreeRoots p a s t b q l m g ∧
      (∫ v in l..m, q - p v) = (∫ v in m..g, p v - q) := by
  obtain ⟨z, ⟨hz, ez⟩, _⟩ := existsUnique_coexistence h
  have r := branch_roots h (mem_Icc_of_Ioo hz)
  refine ⟨z, ⟨_, _, _, r, (equal_lobes_iff h r).2 ez⟩, ?_⟩
  rintro w ⟨l, m, g, r', E⟩
  have hw : w ∈ Icc (p s) (p t) := r'.2.1.2 ▸
    ⟨h.unstable_mono.monotoneOn (left_mem_Icc.mpr h.spin_lt.le) r'.2.1.1 r'.2.1.1.1,
      h.unstable_mono.monotoneOn r'.2.1.1 (right_mem_Icc.mpr h.spin_lt.le) r'.2.1.1.2⟩
  have rw' := branch_roots h hw
  have L := h.liquid_anti.injOn rw'.1.1 r'.1.1 (rw'.1.2.trans r'.1.2.symm)
  have G := h.gas_anti.injOn rw'.2.2.1 r'.2.2.1 (rw'.2.2.2.trans r'.2.2.2.symm)
  apply (phi_strictAntiOn h).injOn hw (mem_Icc_of_Ioo hz)
  rw [ez]
  unfold phi
  rw [L, G]
  exact (equal_lobes_iff h r').1 E

/-! ## A subcritical van der Waals fluid -/

open Chemlib.Thermodynamics.VanDerWaals

/-- A rational subcritical isotherm with a positive lower spinodal pressure. -/
def examplePressure : ℝ → ℝ := pressure 361 (36 / 19) 1 50

/-- Molar Helmholtz energy with the arbitrary additive constant set to zero. -/
def exampleHelmholtz (v : ℝ) : ℝ := -50 * Real.log (v - 36 / 19) - 361 / v

/-- Subcritical conditions for the example. -/
theorem example_subcritical :
    0 < (50 : ℝ) ∧ ∃ Tc : ℝ, IsCritical 361 (36 / 19) 1 Tc (3 * (36 / 19)) ∧ 50 < Tc := by
  have M : Chemlib.Thermodynamics.VanDerWaals.VanDerWaalsParameters 361 (36 / 19) 1 :=
    ⟨by norm_num, by norm_num, by norm_num⟩
  exact ⟨by norm_num, _, (isCritical_iff M).2 ⟨rfl, rfl⟩, by norm_num⟩

/-- Derivative of the example Helmholtz potential. -/
theorem example_helmholtz_deriv (hv : 36 / 19 < x) :
    HasDerivAt exampleHelmholtz (-examplePressure x) x := by
  have V : x ≠ 0 := by linarith
  have B := (sub_pos.mpr hv).ne'
  have D := ((Real.hasDerivAt_log B).comp x ((hasDerivAt_id x).sub_const (36 / 19))).const_mul (-50)
  apply (D.sub ((hasDerivAt_const x (361 : ℝ)).div (hasDerivAt_id x) V)).congr_deriv
  simp [examplePressure, pressure, div_eq_mul_inv]
  ring

private theorem example_deriv_factor (hv : 36 / 19 < x) :
    deriv examplePressure x =
      -(50 * (x - 4) * (x - 9) * (x - 36 / 25)) / (x ^ 3 * (x - 36 / 19) ^ 2) := by
  rw [examplePressure, (pressure_hasDerivAt (by norm_num) hv).deriv]
  have V : x ≠ 0 := by linarith
  set b : ℝ := 36 / 19
  have B : x - b ≠ 0 := (sub_pos.mpr hv).ne'
  field_simp [V, B]
  dsimp [b]
  ring

/-- The derivative changes sign at both stationary volumes on the entire physical domain. -/
theorem example_spinodal_signs :
    (∀ v ∈ Ioo (36 / 19) 4, deriv examplePressure v < 0) ∧
    deriv examplePressure 4 = 0 ∧ (∀ v ∈ Ioo 4 9, 0 < deriv examplePressure v) ∧
    deriv examplePressure 9 = 0 ∧ (∀ v ∈ Ioi 9, deriv examplePressure v < 0) := by
  have den (v : ℝ) (hv : 36 / 19 < v) : 0 < v ^ 3 * (v - 36 / 19) ^ 2 :=
    mul_pos (pow_pos (by linarith) _) (pow_pos (sub_pos.mpr hv) _)
  refine ⟨?_, by rw [example_deriv_factor (by norm_num)]; norm_num, ?_,
    by rw [example_deriv_factor (by norm_num)]; norm_num, ?_⟩
  · intro v hv
    rw [example_deriv_factor hv.1]
    have h₁ : v - 4 < 0 := sub_neg.mpr hv.2
    have h₂ : v - 9 < 0 := by linarith [hv.2]
    have h₃ : 0 < v - 36 / 25 := by linarith [hv.1]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos
      (mul_pos (mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (by norm_num) h₁) h₂) h₃)) (den v hv.1)
  · intro v hv
    have V : 36 / 19 < v := by linarith [hv.1]
    rw [example_deriv_factor V]
    have H : 0 < v - 36 / 25 := by linarith [hv.1]
    exact div_pos (neg_pos.mpr (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg
      (mul_pos (by norm_num) (sub_pos.mpr hv.1)) (sub_neg.mpr hv.2)) H)) (den v V)
  · intro v hv
    change 9 < v at hv
    have V : 36 / 19 < v := by linarith
    rw [example_deriv_factor V]
    have h₁ : 0 < v - 4 := by linarith
    have _h₂ : 0 < v - 9 := by linarith
    have h₃ : 0 < v - 36 / 25 := by linarith
    exact div_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) (den v V)

/-- Away from the stationary points, the isothermal compressibility
`κ_T = -1 / (v * dp/dv)` is positive on both stable branches and negative between them. -/
theorem example_compressibility_signs :
    (∀ v ∈ Ioo (36 / 19) 4, 0 < -1 / (v * deriv examplePressure v)) ∧
    (∀ v ∈ Ioo 4 9, -1 / (v * deriv examplePressure v) < 0) ∧
    (∀ v ∈ Ioi 9, 0 < -1 / (v * deriv examplePressure v)) := by
  obtain ⟨L, _, M, _, G⟩ := example_spinodal_signs
  refine ⟨fun v hv => div_pos_of_neg_of_neg (by norm_num)
    (mul_neg_of_pos_of_neg (by linarith [hv.1]) (L v hv)), fun v hv =>
    div_neg_of_neg_of_pos (by norm_num) (mul_pos (by linarith [hv.1]) (M v hv)), fun v hv => ?_⟩
  exact div_pos_of_neg_of_neg (by norm_num)
    (mul_neg_of_pos_of_neg (lt_trans (by norm_num : (0 : ℝ) < 9) hv) (G v hv))

private theorem example_continuous : ContinuousOn examplePressure (Ioi (36 / 19)) := by
  intro v hv
  exact (pressure_hasDerivAt (a := 361) (R := 1) (T := 50) (by norm_num) hv
    ).continuousAt.continuousWithinAt

/-- Monotonicity of the example pressure branches. -/
theorem example_stable_unstable_branches :
    StrictAntiOn examplePressure (Ioc (36 / 19) 4) ∧
    StrictMonoOn examplePressure (Icc 4 9) ∧ StrictAntiOn examplePressure (Ici 9) := by
  obtain ⟨L, _, M, _, G⟩ := example_spinodal_signs
  refine ⟨strictAntiOn_of_deriv_neg (convex_Ioc _ _) (example_continuous.mono
    (fun _ hv => hv.1)) ?_, strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (example_continuous.mono (fun _ hv => lt_of_lt_of_le (by norm_num : (36 : ℝ) / 19 <
      4) hv.1)) ?_,
    strictAntiOn_of_deriv_neg (convex_Ici _) (example_continuous.mono
      (fun _ hv => lt_of_lt_of_le (by norm_num : (36 : ℝ) / 19 < 9) hv)) ?_⟩
  · simpa only [interior_Ioc] using L
  · simpa only [interior_Icc] using M
  · simpa only [interior_Ici] using G

/-- Every such finite truncation covers both spinodal pressures. Allowing arbitrary
truncations gives the supporting inequality at every physical volume. -/
theorem example_loop {a b : ℝ} (ha : 36 / 19 < a) (ha' : a ≤ 2) (hb : 100 ≤ b) :
    Loop examplePressure exampleHelmholtz a 4 9 b := by
  obtain ⟨L, M, G⟩ := example_stable_unstable_branches
  refine ⟨by linarith, by norm_num, by linarith,
    example_continuous.mono (fun _ hv => ha.trans_le hv.1),
    fun _ hv => example_helmholtz_deriv (ha.trans_le hv.1),
    L.mono (fun _ hv => ⟨ha.trans_le hv.1, hv.2⟩), M, G.mono (fun _ hv => hv.1), ?_, ?_⟩
  · exact (by norm_num [examplePressure, pressure] : examplePressure 9 ≤ examplePressure 2).trans
      (L.antitoneOn ⟨ha, by linarith⟩ ⟨by norm_num, by norm_num⟩ ha')
  · exact (G.antitoneOn (by norm_num : (100 : ℝ) ∈ Ici 9) (by change 9 ≤ b; linarith) hb).trans
      (by norm_num [examplePressure, pressure])

/-- Unique coexistence pressure in the example. -/
theorem example_unique_coexistence :
    ∃! q ∈ Ioo (examplePressure 4) (examplePressure 9), phi examplePressure 2 4 9 100 q = 0 :=
  existsUnique_coexistence (example_loop (by norm_num) le_rfl le_rfl)

/-- The two coexisting phases minimize the molar Gibbs energy over all physical volumes. -/
theorem example_global_gibbs_minima {q : ℝ} (hq : q ∈ Ioo (examplePressure 4) (examplePressure 9))
    (eq : phi examplePressure 2 4 9 100 q = 0) :
    let l := branchRoot examplePressure 2 4 q
    let g := branchRoot examplePressure 9 100 q
    gibbs exampleHelmholtz q l = gibbs exampleHelmholtz q g ∧
    ∀ v > 36 / 19, gibbs exampleHelmholtz q l ≤ gibbs exampleHelmholtz q v := by
  have H := example_loop (by norm_num : (36 : ℝ) / 19 < 2) le_rfl (le_refl 100)
  have r := branch_roots H (mem_Icc_of_Ioo hq)
  have E := (equalArea_iff_equalGibbs H r).1 eq
  refine ⟨E, ?_⟩
  intro v hv
  have H' := example_loop (lt_min (by norm_num : (36 : ℝ) / 19 < 2) hv)
    (min_le_left 2 v) (le_max_left 100 v)
  have r' : ThreeRoots examplePressure (min 2 v) 4 9 (max 100 v) q _ _ _ :=
    ⟨⟨⟨(min_le_left 2 v).trans r.1.1.1, r.1.1.2⟩, r.1.2⟩, r.2.1,
      ⟨⟨r.2.2.1.1, r.2.2.1.2.trans (le_max_left 100 v)⟩, r.2.2.2⟩⟩
  have T := ((equalGibbs_iff_supportingTangent H' r').1 E).2.2.2 v
    ⟨min_le_right _ _, le_max_right _ _⟩
  dsimp [gibbs]
  linarith

open Chemlib.Foundations.Premises Chemlib.Foundations.Units
open Chemlib.Thermodynamics.EquationOfStateClass

/-- The equal-area pressure pays the Helmholtz energy difference between phases. -/
theorem coexistence_work_iff {M : Type*} [EquationOfState M] (model : M)
    (temp : PositiveTemperature) (q : Quantity Pressure) (l g : Quantity MolarVolume)
    (h : Loop (EquationOfState.pressure model temp.T) f a s t b)
    (r : ThreeRoots (EquationOfState.pressure model temp.T) a s t b q.value l.value m g.value) :
    area (EquationOfState.pressure model temp.T) q.value l.value g.value = 0 ↔
      (Quantity.cast (by dim_eq) (q * (g - l)) : Quantity MolarEnergy).value =
        f l.value - f g.value := by
  rw [equalArea_iff_equalGibbs h r]
  change f l.value + q.value * l.value = f g.value + q.value * g.value ↔
    q.value * (g.value - l.value) = f l.value - f g.value
  rw [mul_sub]
  constructor <;> intro he <;> linarith

end
end FormalChem.Thermodynamics.MaxwellConstruction
