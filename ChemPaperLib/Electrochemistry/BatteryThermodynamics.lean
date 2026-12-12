import ChemPaperLib.Foundations.Premises
import ChemPaperLib.Electrochemistry.NernstEquation
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Reversible cell thermodynamics

At fixed pressure and composition, H and S are molar reaction differences.
The electrical work delivered per mole is n F E. Heat is positive into the
cell. A virtual reversible reaction at open circuit gives molar quantities;
actual heat flow also depends on the reaction rate. For insertion the host
energy is measured relative to the reference electrode chemical potential.
-/

namespace ChemPaperLib.Electrochemistry.BatteryThermodynamics

open ChemPaperLib.Foundations.Premises

noncomputable section

open Set
open ChemPaperLib.Electrochemistry.NernstEquation

/-- Reversible electrical work against the Gibbs energy of reaction. -/
theorem voltage_of_work_balance {g E n F : ℝ} (hq : n * F ≠ 0)
    (hw : g + n * F * E = 0) : E = cellPotentialOfGibbs g n F := by
  apply (eq_div_iff hq).2
  linarith only [hw, mul_comm E (n * F)]

/-- Differentiate the Legendre transform using dH = T dS at fixed pressure. -/
theorem gibbs_temperature_derivative {H S : ℝ → ℝ} {T s : ℝ}
    (he : HasDerivAt H (T * s) T) (hs : HasDerivAt S s T) :
    HasDerivAt (fun t => H t - t * S t) (-S T) T := by
  apply (he.sub ((hasDerivAt_id T).mul hs)).congr_deriv
  simp

theorem voltage_temperature_derivative {H S E : ℝ → ℝ} {T s n F : ℝ}
    (hq : n * F ≠ 0) (hw : ∀ t, (H t - t * S t) + n * F * E t = 0)
    (he : HasDerivAt H (T * s) T) (hs : HasDerivAt S s T) :
    HasDerivAt E (S T / (n * F)) T :=
  nernst_temperatureCoefficient_of_gibbs (E := fun t _ => E t)
    (dG := fun t _ => H t - t * S t) (p := 0) hq
    (fun t _ => voltage_of_work_balance hq (hw t)) (gibbs_temperature_derivative he hs)

/-- Eliminate electrical work between the first law and the Gibbs balance. -/
theorem reversible_molar_heat {H S T q w : ℝ} (hH : H = q - w)
    (hG : H - T * S + w = 0) : q = T * S := by linarith

/-- Signed reaction rate converts heat per mole to heat per unit time. -/
theorem reversible_heat_rate {H S T q w v : ℝ} (hH : H = q - w)
    (hG : H - T * S + w = 0) : v * q = v * T * S := by
  rw [reversible_molar_heat hH hG, mul_assoc]

/-- For a single reaction, zero current forces zero reversible heat flow. -/
theorem heat_rate_at_open_circuit {v n F q : ℝ} (hq : n * F ≠ 0)
    (hi : n * F * v = 0) : v * q = 0 := by
  rw [((mul_eq_zero.mp hi).resolve_left hq), zero_mul]

theorem entropy_zero_iff_stationary {E : ℝ → ℝ} {S n F T : ℝ} (hq : n * F ≠ 0)
    (hd : HasDerivAt E (S / (n * F)) T) : S = 0 ↔ deriv E T = 0 := by
  simp [hd.deriv, hq]

theorem heat_zero_iff_stationary {E : ℝ → ℝ} {H S T q w n F : ℝ}
    (hT : T ≠ 0) (hq : n * F ≠ 0) (hd : HasDerivAt E (S / (n * F)) T)
    (hH : H = q - w) (hG : H - T * S + w = 0) : q = 0 ↔ deriv E T = 0 := by
  rw [reversible_molar_heat hH hG, ← entropy_zero_iff_stationary hq hd]
  simp [hT]

theorem heat_at_voltage_extremum {E : ℝ → ℝ} {H S T q w n F : ℝ}
    (hq : n * F ≠ 0) (hd : HasDerivAt E (S / (n * F)) T) (hx : IsLocalExtr E T)
    (hH : H = q - w) (hG : H - T * S + w = 0) : q = 0 := by
  rw [reversible_molar_heat hH hG, (entropy_zero_iff_stationary hq hd).2 hx.deriv_eq_zero,
    mul_zero]

/-- Equilibrium minimizes host plus electrical reservoir energy under insertion. -/
theorem insertion_voltage_per_mole {G : ℝ → ℝ} {x E n F : ℝ} (hq : n * F ≠ 0)
    (hg : DifferentiableAt ℝ G x)
    (he : IsLocalMin (fun y => G y + (n * F * E) * y) x) :
    E = -deriv G x / (n * F) := by
  have hz := he.hasDerivAt_eq_zero (hg.hasDerivAt.add ((hasDerivAt_id x).const_mul (n * F * E)))
  apply (eq_div_iff hq).2
  simp only [mul_one] at hz
  linarith only [hz, mul_comm E (n * F)]

/-- Charge as insertion coordinate absorbs the Faraday conversion. -/
theorem insertion_voltage_per_charge {G : ℝ → ℝ} {x E : ℝ}
    (hg : DifferentiableAt ℝ G x) (he : IsLocalMin (fun y => G y + E * y) x) :
    E = -deriv G x := by
  simpa using insertion_voltage_per_mole (n := 1) (F := 1) (E := E) (by norm_num)
    hg (by simpa using he)

theorem maximum_of_entropy_sign_change {E S : ℝ → ℝ} {a T b q : ℝ}
    (ha : a < T) (hb : T < b) (hq : 0 < q) (hc : ContinuousAt E T)
    (hd : ∀ x ∈ Ioo a b, HasDerivAt E (S x / q) x)
    (hl : ∀ x ∈ Ioo a T, 0 ≤ S x) (hr : ∀ x ∈ Ioo T b, S x ≤ 0) : IsLocalMax E T := by
  have L x (hx : x ∈ Ioo a T) := hd x ⟨hx.1, hx.2.trans hb⟩
  have R x (hx : x ∈ Ioo T b) := hd x ⟨ha.trans hx.1, hx.2⟩
  exact isLocalMax_of_deriv_Ioo ha hb hc
    (fun x hx => (L x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => (R x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => (L x hx).deriv ▸ div_nonneg (hl x hx) hq.le)
    (fun x hx => (R x hx).deriv ▸ div_nonpos_of_nonpos_of_nonneg (hr x hx) hq.le)

theorem minimum_of_entropy_sign_change {E S : ℝ → ℝ} {a T b q : ℝ}
    (ha : a < T) (hb : T < b) (hq : 0 < q) (hc : ContinuousAt E T)
    (hd : ∀ x ∈ Ioo a b, HasDerivAt E (S x / q) x)
    (hl : ∀ x ∈ Ioo a T, S x ≤ 0) (hr : ∀ x ∈ Ioo T b, 0 ≤ S x) : IsLocalMin E T := by
  have h := maximum_of_entropy_sign_change (E := -E) (S := fun x => -S x)
    ha hb hq hc.neg (fun x hx => by simpa [neg_div] using (hd x hx).neg)
    (fun x hx => neg_nonneg.mpr (hl x hx)) (fun x hx => neg_nonpos.mpr (hr x hx))
  simpa using h.neg

/-- A voltage plateau has interior extrema and nowhere has either strict slope sign. -/
theorem plateau_counterexample (C T : ℝ) :
    IsLocalMax (fun _ : ℝ => C) T ∧ IsLocalMin (fun _ : ℝ => C) T ∧
    ∀ t : ℝ, deriv (fun _ : ℝ => C) t = 0 := by
  exact ⟨Filter.Eventually.of_forall (fun _ => le_rfl),
    Filter.Eventually.of_forall (fun _ => le_rfl), fun _ => deriv_const ..⟩

/-- Data at a temperature and the fixed-composition reversible balance along its isobar. -/
structure ModelAssumptions extends PositiveTemperature, FaradayConstant where
  H : ℝ → ℝ
  S : ℝ → ℝ
  E : ℝ → ℝ
  n : ℝ
  s : ℝ
  q : ℝ
  electrons_pos : 0 < n
  entropy_slope : HasDerivAt S s T
  isobaric : HasDerivAt H (T * s) T
  electrical : ∀ t, (H t - t * S t) + n * F * E t = 0
  first_law : H T = q - n * F * E T

/-- Compatibility migration alias for `PositiveTemperature.T_pos`. -/
theorem ModelAssumptions.temperature_pos (self : ModelAssumptions) : 0 < self.T := self.T_pos

/-- Compatibility migration alias for `FaradayConstant.F_pos`. -/
theorem ModelAssumptions.faraday_pos (self : ModelAssumptions) : 0 < self.F := self.F_pos

/-- Explicit cell with nonzero entropy, voltage slope and molar heat. -/
theorem model_realizable : ∃ M : ModelAssumptions, M.q = 1 := by
  refine ⟨{ H := fun _ => 0, S := fun _ => 1, E := id, T := 1, n := 1, F := 1,
            s := 0, q := 1, T_pos := by norm_num, electrons_pos := by norm_num,
            F_pos := by norm_num, entropy_slope := hasDerivAt_const _ _,
            isobaric := by simpa using (hasDerivAt_const (1 : ℝ) (0 : ℝ)),
            electrical := by intro t; simp, first_law := by norm_num }, rfl⟩

theorem modelAssumptions_bridge (M : ModelAssumptions) :
    HasDerivAt M.E (M.S M.T / (M.n * M.F)) M.T ∧ M.q = M.T * M.S M.T ∧
    (M.q = 0 ↔ deriv M.E M.T = 0) := by
  have hq := (mul_pos M.electrons_pos M.faraday_pos).ne'
  have hd := voltage_temperature_derivative hq M.electrical M.isobaric M.entropy_slope
  exact ⟨hd, reversible_molar_heat M.first_law (M.electrical M.T),
    heat_zero_iff_stationary M.temperature_pos.ne' hq hd M.first_law (M.electrical M.T)⟩

end
end ChemPaperLib.Electrochemistry.BatteryThermodynamics
