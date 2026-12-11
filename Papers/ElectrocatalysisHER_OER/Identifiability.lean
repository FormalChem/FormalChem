import Papers.ElectrocatalysisHER_OER.HER

/-!
# Identifiability from steady HER polarization

For the single-site Volmer–Heyrovsky–Tafel model at fixed activities, exchanging the
two electrochemical steps and reversing the Tafel step complements H coverage.
Gennero de Chialvo and Chialvo, J. Electrochem. Soc. (2000),
doi:10.1149/1.1393407, derived the two parameter sets. Bao et al.,
ChemElectroChem (2021), doi:10.1002/celc.202001436, give the parameter
exchange after Eq. (14). Here the current follows the reduction-positive
convention. The rational witness gives the precision needed for a separate
absolute coverage observation to distinguish that pair.
-/

namespace Papers.ElectrocatalysisHER_OER

open Set ChemPaperLib.Electrochemistry

noncomputable section

def VHTRates.mirror (r : VHTRates) : VHTRates :=
  ⟨r.kH, r.kmH, r.kV, r.kmV, r.kmT, r.kT⟩

def VHTBVParams.mirror (p : VHTBVParams) : VHTBVParams :=
  ⟨p.kH0, p.kmH0, p.kV0, p.kmV0, p.kmT, p.kT, p.αH, p.αV, p.f,
   p.kH0_pos, p.kmH0_pos, p.kV0_pos, p.kmV0_pos, p.kmT_pos, p.kT_pos,
   p.αH_mem, p.αV_mem, p.f_pos⟩

/-- Applying the parameter exchange twice returns the original model. -/
theorem vht_mirror_involutive : Function.Involutive VHTBVParams.mirror := by
  intro p
  rfl

theorem vht_mirror_thermodynamicallyConsistent (p : VHTBVParams)
    (h : p.ThermodynamicallyConsistent) : p.mirror.ThermodynamicallyConsistent := by
  have hT : (p.kT / p.kmT) * (p.kmT / p.kT) = 1 := by
    field_simp [p.kT_pos.ne', p.kmT_pos.ne']
  dsimp [VHTBVParams.ThermodynamicallyConsistent, VHTBVParams.mirror] at h ⊢
  exact ⟨by rw [← h.1, mul_assoc, hT, mul_one], by rw [mul_comm]; exact h.2⟩

theorem vht_mirror_flux (r : VHTRates) (h : ℝ) :
    let j := vhtFlux r (vhtLift h)
    vhtFlux r.mirror (vhtLift (1 - h)) = ![j 1, j 0, -j 2] := by
  dsimp only
  ext i
  fin_cases i <;> simp [VHTRates.mirror, vhtFlux, vhtLift, vhtForward, vhtReverse]

private theorem mirror_rhs (r : VHTRates) (h : ℝ) :
    vhtRHS1D r.mirror (1 - h) = -vhtRHS1D r h := by
  dsimp [vhtRHS1D, VHTRates.mirror]
  ring

theorem vht_mirror_steady (r : VHTRates) (hr : r.Pos) :
    vhtSteady r.mirror = 1 - vhtSteady r := by
  obtain ⟨hv, hmv, hh, hmh, ht, hmt⟩ := hr
  have hp : r.Pos := ⟨hv, hmv, hh, hmh, ht, hmt⟩
  have hm : r.mirror.Pos := ⟨hh, hmh, hv, hmv, hmt, ht⟩
  obtain ⟨_, hi, hz, _, _⟩ := HER.vht_existsUnique_ness_and_exp_convergence r hp.inward
  obtain ⟨_, _, _, hu, _⟩ := HER.vht_existsUnique_ness_and_exp_convergence r.mirror hm.inward
  apply (hu _ ⟨by linarith [hi.2], by linarith [hi.1]⟩ _).symm
  rw [mirror_rhs, hz, neg_zero]

theorem vht_mirror_steadyCurrent (p : VHTBVParams) (u : ℝ) :
    vhtSteadyCurrent p.mirror u = vhtSteadyCurrent p u := by
  let r := p.ratesAtDrive u
  change vhtCurrent r.mirror (vhtSteady r.mirror) = vhtCurrent r (vhtSteady r)
  rw [vht_mirror_steady r (p.ratesAtDrive_pos u)]
  simp [vhtCurrent, vht_mirror_flux, add_comm]

/-- Disjoint closed error intervals for the two absolute coverages. -/
theorem vht_coverage_error_separates (h y ε : ℝ) (hε : 2 * ε < |h - (1 - h)|) :
    ¬ (|y - h| ≤ ε ∧ |y - (1 - h)| ≤ ε) := by
  rintro ⟨hy, hy'⟩
  obtain ⟨h₁, h₂⟩ := abs_le.mp hy
  obtain ⟨h₃, h₄⟩ := abs_le.mp hy'
  exact (not_lt_of_ge (abs_le.mpr ⟨by linarith, by linarith⟩)) hε

/-- The two closed error intervals in the explicit witness first meet at 1/2 ML. -/
theorem vht_witness_coverage_precision (ε : ℝ) :
    (∃ y : ℝ, |y - 7 / 11| ≤ ε ∧ |y - 4 / 11| ≤ ε) ↔ 3 / 22 ≤ ε := by
  constructor
  · rintro ⟨y, ha, hb⟩
    linarith [(abs_le.mp ha).1, (abs_le.mp hb).2]
  · intro he
    refine ⟨1 / 2, ?_, ?_⟩ <;> norm_num <;> exact he

private def witnessParams : VHTBVParams :=
  ⟨4, 4, 1, 1, 1, 1, 1 / 2, 1 / 2, 1, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num,
    by constructor <;> norm_num, by constructor <;> norm_num, by norm_num⟩

private theorem witness_rates :
    witnessParams.ratesAtDrive (2 * Real.log 2) = ⟨8, 2, 2, 1 / 2, 1, 1⟩ := by
  have hp : (1 / 2 : ℝ) * 1 * (2 * Real.log 2) = Real.log 2 := by ring
  have hm : -(1 - (1 / 2 : ℝ)) * 1 * (2 * Real.log 2) = -Real.log 2 := by ring
  unfold VHTBVParams.ratesAtDrive bvForward bvReverse
  dsimp only [witnessParams]
  rw [hp, hm, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  norm_num

/-- Distinct thermodynamically consistent parameters give the same entire current
curve. At drive log 4 the signed Tafel fluxes have opposite signs. -/
theorem vht_mirror_nonidentifiability_witness :
    ∃ p q : VHTBVParams, p ≠ q ∧ p.ThermodynamicallyConsistent ∧
      q.ThermodynamicallyConsistent ∧ (∀ u, vhtSteadyCurrent p u = vhtSteadyCurrent q u) ∧
      let u := 2 * Real.log 2
      let r := p.ratesAtDrive u
      let s := q.ratesAtDrive u
      vhtSteady r = 7 / 11 ∧ vhtSteady s = 4 / 11 ∧ vhtSteadyCurrent p u = 30 / 11 ∧
      vhtFlux r (vhtLift (vhtSteady r)) 2 = 3 / 11 ∧
      vhtFlux s (vhtLift (vhtSteady s)) 2 = -(3 / 11) := by
  have hc : witnessParams.ThermodynamicallyConsistent := by
    norm_num [witnessParams, VHTBVParams.ThermodynamicallyConsistent]
  refine ⟨witnessParams, witnessParams.mirror, ?_, hc,
    vht_mirror_thermodynamicallyConsistent _ hc, fun u => (vht_mirror_steadyCurrent _ u).symm, ?_⟩
  · intro heq
    have h := congrArg VHTBVParams.kV0 heq
    norm_num [witnessParams, VHTBVParams.mirror] at h
  · let r := witnessParams.ratesAtDrive (2 * Real.log 2)
    have hr : r.Pos := witnessParams.ratesAtDrive_pos _
    obtain ⟨_, _, _, hu, _⟩ := HER.vht_existsUnique_ness_and_exp_convergence r hr.inward
    have hs : vhtSteady r = 7 / 11 := by
      apply (hu _ (by constructor <;> norm_num) _).symm
      dsimp only [r]
      rw [witness_rates]
      norm_num [vhtRHS1D]
    change vhtSteady r = _ ∧ vhtSteady r.mirror = _ ∧
      vhtCurrent r (vhtSteady r) = _ ∧ vhtFlux r (vhtLift (vhtSteady r)) 2 = _ ∧
      vhtFlux r.mirror (vhtLift (vhtSteady r.mirror)) 2 = _
    rw [vht_mirror_steady r hr, hs]
    dsimp only [r]
    rw [witness_rates]
    norm_num [VHTRates.mirror, vhtCurrent, vhtFlux, vhtLift, vhtForward, vhtReverse]

end
end Papers.ElectrocatalysisHER_OER
