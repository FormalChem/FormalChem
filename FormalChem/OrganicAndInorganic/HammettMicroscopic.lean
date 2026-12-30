module

public import Chemlib.Foundations.Units
public import Chemlib.OrganicAndInorganic.HammettEquation
public import Chemlib.Kinetics.ArrheniusLaw
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
The electrostatic barrier response determines the local Hammett slope and its
specialization to globally constant derivatives.

## Physical Scope
- Quantities use the units and types declared by this module.
- Positivity and regularity hypotheses mark its admissible regime.
- Equations follow the stated coordinates and constitutive conventions.
- Results cover the finite or asymptotic regime in their hypotheses.
- Behavior outside those hypotheses is not inferred by these results.
-/

@[expose] public section

namespace FormalChem.OrganicAndInorganic.HammettMicroscopic
open Chemlib.Foundations
open Chemlib.OrganicAndInorganic.HammettEquation
open Chemlib.Kinetics.ArrheniusLaw (arrhenius arrhenius_pos log_arrhenius)
noncomputable section

/-- A constant slope gives an affine response. -/
theorem eq_affine_of_constant_slope (F : ℝ → ℝ) (m : ℝ)
    (hF : ∀ s, HasDerivAt F m s) : ∀ s, F s = F 0 + m * s := by
  have h (s : ℝ) : HasDerivAt (fun t => F t - m * t) 0 s := by
    simpa [Pi.sub_def] using (hF s).sub ((hasDerivAt_id s).const_mul m)
  intro s
  have heq := is_const_of_deriv_eq_zero (fun t => (h t).differentiableAt)
    (fun t => (h t).deriv) s 0
  simpa using (sub_eq_iff_eq_add.mp heq)

/-- Molar reaction rate obtained from per-molecule barrier `E_mol (φ σ)` converted by `N_A`. -/
def microscopicSeriesRate (A N_A R T : ℝ) (E_mol φ : ℝ → ℝ) (σ : ℝ) : ℝ :=
  arrhenius A (N_A * E_mol (φ σ)) R T

private theorem log10_seriesRate_ratio {A N_A R T : ℝ} (hA : 0 < A)
    (E_mol φ : ℝ → ℝ) (σ : ℝ) :
    log10 (microscopicSeriesRate A N_A R T E_mol φ σ /
      microscopicSeriesRate A N_A R T E_mol φ 0) =
      N_A * (E_mol (φ 0) - E_mol (φ σ)) / (R * T * Real.log 10) := by
  unfold log10 microscopicSeriesRate
  rw [Real.log_div (arrhenius_pos hA).ne' (arrhenius_pos hA).ne',
    log_arrhenius hA, log_arrhenius hA]
  ring

/-- Local first-order perturbation (arbitrary nonlinear `φ`, `E_mol`):
the local Hammett slope at `σ = 0` is `(N_A * q * α) / (R * T * log 10)`. -/
theorem hasDerivAt_log10_seriesRate_zero {A N_A R T q α : ℝ} {E_mol φ : ℝ → ℝ}
    (hA : 0 < A) (hR : 0 < R) (hT : 0 < T)
    (hφ : HasDerivAt φ α 0) (hE : HasDerivAt E_mol (-q) (φ 0)) :
    HasDerivAt
      (fun σ => log10 (microscopicSeriesRate A N_A R T E_mol φ σ /
        microscopicSeriesRate A N_A R T E_mol φ 0))
      ((N_A * q * α) / (R * T * Real.log 10)) 0 := by
  simp_rw [log10_seriesRate_ratio hA]
  have h := (hasDerivAt_const (0 : ℝ) (E_mol (φ 0))).sub (hE.comp 0 hφ)
  apply ((h.const_mul N_A).div_const (R * T * Real.log 10)).congr_deriv
  apply (div_left_inj₀ (mul_pos (mul_pos hR hT) (Real.log_pos (by norm_num))).ne').2
  ring

/-- Global first-order electrostatic perturbation reproduces the full Hammett rate and
free-energy identities with `ρ = (N_A * q * α) / (R * T * log 10)`. -/
theorem hammett_of_electrostatic_perturbation {A N_A R T q α σ : ℝ} {E_mol φ : ℝ → ℝ}
    (hA : 0 < A) (hR : 0 < R) (hT : 0 < T)
    (hφ : ∀ s, HasDerivAt φ α s) (hE : ∀ u, HasDerivAt E_mol (-q) u) :
    let ρ := (N_A * q * α) / (R * T * Real.log 10)
    let kx := microscopicSeriesRate A N_A R T E_mol φ σ
    let kh := microscopicSeriesRate A N_A R T E_mol φ 0
    log10 (kx / kh) = ρ * σ ∧
    kx / kh = rateRatio ρ σ ∧
    freeEnergyDifference R T kx kh = deltaG R T ρ σ := by
  intro ρ kx kh
  have hbarrier : E_mol (φ 0) - E_mol (φ σ) = q * α * σ := by
    rw [eq_affine_of_constant_slope E_mol (-q) hE (φ σ),
      eq_affine_of_constant_slope E_mol (-q) hE (φ 0),
      eq_affine_of_constant_slope φ α hφ σ]
    ring
  have hlog : log10 (kx / kh) = ρ * σ := by
    rw [log10_seriesRate_ratio hA, hbarrier]
    dsimp [ρ]
    ring
  have hx : 0 < kx := arrhenius_pos hA
  have hh : 0 < kh := arrhenius_pos hA
  refine ⟨hlog, ?_, (hammett_iff_freeEnergy hR hT hx hh).mp hlog⟩
  have hln := (div_eq_iff (Real.log_pos (by norm_num : (1 : ℝ) < 10)).ne').mp hlog
  rw [← Real.exp_log (div_pos hx hh), hln, rateRatio]
  congr 1
  ring

/-- Converting the molar thermal energy to its molecular value cancels Avogadro's
constant in the SI reaction constant. -/
theorem hammett_of_electrostatic_perturbation_SI {A T q α σ : ℝ} {E_mol φ : ℝ → ℝ}
    (hA : 0 < A) (hT : 0 < T)
    (hφ : ∀ s, HasDerivAt φ α s) (hE : ∀ u, HasDerivAt E_mol (-q) u) :
    let th := Units.thermalStateOf T hT
    let kB := Units.boltzmannConstantOfUnits.kB
    let ρ := (q * α) / (kB * T * Real.log 10)
    let kx := microscopicSeriesRate A Units.avogadroConstant.value th.R T E_mol φ σ
    let kh := microscopicSeriesRate A Units.avogadroConstant.value th.R T E_mol φ 0
    log10 (kx / kh) = ρ * σ ∧
    kx / kh = rateRatio ρ σ ∧
    freeEnergyDifference th.R T kx kh = deltaG th.R T ρ σ := by
  intro th kB ρ kx kh
  have hslope : (Units.avogadroConstant.value * q * α) / (th.R * T * Real.log 10) = ρ := by
    rw [Units.molarEnergy_eq_avogadro_mul_molecularEnergy T hT]
    dsimp only [ρ, kB]
    rw [mul_assoc Units.avogadroConstant.value q,
      mul_assoc Units.avogadroConstant.value, mul_div_mul_left _ _ Units.avogadroConstant_pos.ne']
  rw [← hslope]
  exact hammett_of_electrostatic_perturbation hA th.R_pos hT hφ hE

end
end FormalChem.OrganicAndInorganic.HammettMicroscopic
