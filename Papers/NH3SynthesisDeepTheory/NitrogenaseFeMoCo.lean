import Papers.NH3SynthesisDeepTheory.Common

/-!
# Nitrogenase electron balance and reversible H₂ elimination at FeMoCo

## ModelAssumptions

The Lowe–Thorneley cycle fixes one N₂ to two NH₃ and releases one obligatory H₂
plus `f` additional H₂ equivalents. Reductive elimination couples to N₂ binding.
The reverse step is oxidative addition of H₂ or D₂. The inhibition model uses
pre-equilibrium occupancy at fixed nitrogen pressure and fixed rate constants.
-/

namespace Papers.NH3SynthesisDeepTheory.NitrogenaseFeMoCo

open Set Filter
open scoped Topology

noncomputable section

/-- Three electrons per NH₃ and two per H₂, counted per N₂ fixed. -/
def ltElectrons (f : ℝ) : ℝ := 3 * 2 + 2 * (1 + f)

def bioFE (f : ℝ) : ℝ := 6 / ltElectrons f

theorem lt_mandatory_eight_electron_stoichiometry (f : ℝ) (hf : 0 ≤ f) :
    ltElectrons f = 8 + 2 * f ∧
    bioFE f = 6 / (8 + 2 * f) ∧
    bioFE f ≤ 3 / 4 ∧
    StrictAntiOn bioFE (Ici 0) ∧
    (bioFE f = 3 / 4 ↔ f = 0) := by
  have he : ltElectrons f = 8 + 2 * f := by
    unfold ltElectrons
    ring
  have hzero : bioFE 0 = 3 / 4 := by norm_num [bioFE, ltElectrons]
  have hanti : StrictAntiOn bioFE (Ici 0) := by
    intro x hx y _ hxy
    change 0 ≤ x at hx
    unfold bioFE ltElectrons
    exact div_lt_div_of_pos_left (by norm_num) (by positivity) (by linarith)
  refine ⟨he, by rw [bioFE, he], (hanti.antitoneOn self_mem_Ici hf hf).trans_eq hzero,
    hanti, ?_⟩
  rw [← hzero]
  exact ⟨fun h => hanti.injOn hf self_mem_Ici h, congrArg bioFE⟩

/-- The coupling cost is per electron, while the extra ATP cost is per N₂. -/
theorem lt_atp_coupling_floor (nATP f extra : ℝ)
    (hn : 2 ≤ nATP) (hf : 0 ≤ f) (hextra : 0 ≤ extra) :
    let total := nATP * (8 + 2 * f) + extra
    16 ≤ total ∧ (total = 16 ↔ nATP = 2 ∧ f = 0 ∧ extra = 0) := by
  dsimp only
  have hcross := mul_nonneg (sub_nonneg.mpr hn) hf
  refine ⟨by linarith, ?_, ?_⟩
  · intro h
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  · rintro ⟨rfl, rfl, rfl⟩
    norm_num

/-- Elimination can offset endergonic bare binding, with equality at zero net free energy. -/
theorem re_oa_thermodynamic_rescue (ΔGre ΔGbind : ℝ) :
    (ΔGre + ΔGbind ≤ 0 ↔ ΔGre ≤ -ΔGbind) ∧
    (0 < ΔGbind → ΔGre ≤ -ΔGbind → -ΔGbind < 0 ∧ ΔGre + ΔGbind ≤ 0) := by
  have hnet : ΔGre + ΔGbind ≤ 0 ↔ ΔGre ≤ -ΔGbind := le_neg_iff_add_nonpos_right.symm
  exact ⟨hnet, fun hb hr => ⟨neg_neg_of_pos hb, hnet.mpr hr⟩⟩

def n2Occupancy (pN₂ kf kr pH₂ : ℝ) : ℝ :=
  kf * pN₂ / (kf * pN₂ + kr * pH₂)

def turnover (pN₂ kf kr kcat pH₂ : ℝ) : ℝ :=
  kcat * n2Occupancy pN₂ kf kr pH₂

theorem re_oa_h2_inhibition_monotone (pN₂ kf kr kcat : ℝ)
    (hp : 0 < pN₂) (hf : 0 < kf) (hr : 0 < kr) (hc : 0 < kcat) :
    (∀ pH₂ ∈ Ioi (0 : ℝ), n2Occupancy pN₂ kf kr pH₂ ∈ Ioo (0 : ℝ) 1) ∧
    StrictAntiOn (turnover pN₂ kf kr kcat) (Ioi 0) ∧
    Tendsto (turnover pN₂ kf kr kcat) atTop (𝓝 0) := by
  have hn := mul_pos hf hp
  refine ⟨?_, ?_, ?_⟩
  · intro p h
    have hrev := mul_pos hr (mem_Ioi.mp h)
    have hd := add_pos hn hrev
    exact ⟨div_pos hn hd, (div_lt_one hd).mpr (lt_add_of_pos_right _ hrev)⟩
  · intro x hx y _ hxy
    apply mul_lt_mul_of_pos_left _ hc
    exact div_lt_div_of_pos_left hn (add_pos hn (mul_pos hr (mem_Ioi.mp hx)))
      (add_lt_add_right (mul_lt_mul_of_pos_left hxy hr) _)
  · have hd : Tendsto (fun p => kf * pN₂ + kr * p) atTop atTop :=
      tendsto_atTop_mono (fun _ => le_add_of_nonneg_left hn.le) (tendsto_id.const_mul_atTop hr)
    have hθ : Tendsto (n2Occupancy pN₂ kf kr) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hd
    have hrate := hθ.const_mul kcat
    rw [mul_zero] at hrate
    exact hrate

/-- For D₂ + 2H⁺ + 2e⁻ → 2HD in protic solution, the same electron flux is counted
by D₂ consumption and by proton incorporation into HD. The latter balance excludes
uncoupled exchange and pre-stored reducing equivalents. -/
theorem re_oa_d2_hd_stoichiometry_bound (rD₂ rHD re rOther : ℝ)
    (hD₂ : re = 2 * rD₂ + rOther) (hH : re = rHD + rOther)
    (he : 0 < re) (ho : 0 ≤ rOther) :
    rHD = 2 * rD₂ ∧ rHD / re ≤ 1 ∧ (rHD / re = 1 ↔ rOther = 0) := by
  refine ⟨add_right_cancel (hH.symm.trans hD₂), (div_le_one he).mpr ?_, ?_⟩
  · rw [hH]
    exact le_add_of_nonneg_right ho
  · rw [div_eq_one_iff_eq he.ne', hH]
    simp

/-- Usable work per electron shifts the potential by W/F. Strictly exergonic
transfer excludes the threshold at which the work just covers the bare cost. -/
theorem atp_conformational_ratchet_window (W ΔGATP F ΔGbare : ℝ)
    (hW : 0 < W) (hcap : W ≤ 2 * |ΔGATP|) (hF : 0 < F) (hbare : 0 < ΔGbare) :
    0 < W / F ∧ W / F ≤ 2 * |ΔGATP| / F ∧
    (ΔGbare - W < 0 ↔ 0 < ΔGbare ∧ ΔGbare < W) :=
  ⟨div_pos hW hF, div_le_div_of_nonneg_right hcap hF.le,
    sub_neg.trans ⟨fun h => ⟨hbare, h⟩, And.right⟩⟩

end
end Papers.NH3SynthesisDeepTheory.NitrogenaseFeMoCo
