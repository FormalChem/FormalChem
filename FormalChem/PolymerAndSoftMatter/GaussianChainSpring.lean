import Chemlib.Foundations.Premises
import Chemlib.PolymerAndSoftMatter.FreelyJointedChain
import Chemlib.StatisticalMechanics.BoltzmannGibbs
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Entropic elasticity of a Gaussian chain

The endpoint density is per unit Cartesian volume. Spherical integration supplies the
factor (4πr²) for radial moments. The logarithm for a constrained endpoint uses
the Cartesian density in a fixed reference volume. The force below is the applied
tension, with positive sign for stretching.

Reference: M. Rubinstein and R. H. Colby, Polymer Physics (2003), Ch. 2.

## ModelAssumptions

- **Premise structure**: `ModelAssumptions` (`extends Chemlib.PolymerAndSoftMatter.FreelyJointedChain.ModelAssumptions, BoltzmannConstant`; 6 inherited fields — segment count `segments : ℕ` [dimensionless, `segments_pos : 0 < segments`], bond length `length : ℝ` [`m`, `length_pos : 0 < length`], and Boltzmann constant `kB : ℝ` [`J·K⁻¹`, `kB_pos : 0 < kB`] — plus 1 local field `internalEnergy : ℝ` [`J`]).
- **Physical idealizations**: Represents an ideal polymer by the 3D isotropic Gaussian endpoint density (`density`, `spherical_density`) matched to the freely jointed chain second moment (`gaussian_mean_square`, `gaussian_matches_chain`), with equal-energy conformation count `multiplicity` (`multiplicity_eq`) and extension-independent `internalEnergy` (`freeEnergy`), yielding purely entropic Hookean elasticity (`force_linear`, `stiffness_eq`) while excluding finite extensibility, excluded volume, and energetic stretching terms.
- **Validity regime**: Physically valid in the large-`N` Gaussian regime (`segments ≫ 1`) at small dimensionless relative extension `|r| / (segments * length) ≪ 1` and positive temperature `T > 0` (`K`, with end-to-end distance `r` in `m`, `force` in `N`, and `stiffness` in `N·m⁻¹`); no finite-`N` or extension cutoff is encoded in `ModelAssumptions`, so `density` stays strictly positive for all `r : ℝ` (`density_pos`).
- **Failure modes**: Violating `segments_pos` (`segments = 0`) or taking `length = 0` sends `Chemlib.PolymerAndSoftMatter.FreelyJointedChain.radialRate` to `0` by division-by-zero totalization, collapsing `density` and `multiplicity` to `0` and breaking `density_pos` and `density_normalized` (while `Real.log 0 = 0` and division-by-zero totalization make the `gaussian_mean_square`, `entropy_eq`, and `stretching_work` equations hold degenerately as `0 = 0`, even though their proofs require positive density and `stretching_work_pos` fails); violating `T > 0` breaks `stretching_work_pos` and `stiffness_decreases`, violating `kB_pos` (`kB ≤ 0`) breaks `stretching_work_pos`, `stiffness_decreases`, `force_temperature_deriv_pos`, and `force_temperature_strictMono`, and extension-dependent internal energy falls outside `freeEnergy`.
- **Regime-independent results**: Given `M : ModelAssumptions`, `density_pos`, `spherical_density`, `density_normalized`, `gaussian_mean_square`, `gaussian_matches_chain`, `multiplicity_eq`, and `entropy_eq` hold for all real `r` without small-extension or temperature bounds; `stretching_work`, `freeEnergy_hasDerivAt`, `force_eq`, `stiffness_eq`, `force_linear`, and `force_temperature_hasDerivAt` hold for all real `T` and `r` (including `T ≤ 0`), and `force_temperature_deriv_pos` and `force_temperature_strictMono` hold for all `T : ℝ` whenever `0 < r`.
-/

namespace FormalChem.PolymerAndSoftMatter.GaussianChainSpring

open Chemlib.PolymerAndSoftMatter.FreelyJointedChain
open Chemlib.StatisticalMechanics.BoltzmannGibbs (Z Z_pos)
open MeasureTheory Real Set

noncomputable section

structure ModelAssumptions extends Chemlib.PolymerAndSoftMatter.FreelyJointedChain.ModelAssumptions,
    Chemlib.Foundations.Premises.BoltzmannConstant where
  internalEnergy : ℝ

theorem modelAssumptions_nonempty : Nonempty ModelAssumptions :=
  ⟨{ unitChain with kB := 1, kB_pos := zero_lt_one, internalEnergy := 0 }⟩

variable (M : ModelAssumptions)

private abbrev rate := radialRate M.segments M.length

private lemma rate_pos : 0 < rate M := by
  have := M.segments_pos
  have := M.length_pos
  unfold rate radialRate
  positivity

def density (r : ℝ) := (rate M / π) ^ (3 / 2 : ℝ) * exp (-rate M * r ^ 2)

theorem density_pos (r : ℝ) : 0 < density M r := by
  have := rate_pos M
  unfold density
  positivity

theorem spherical_density (r : ℝ) :
    4 * π * r ^ 2 * density M r = radialDensity M.segments M.length r := by
  unfold density radialDensity radialPrefactor
  ring

private lemma gamma_half_step : Gamma (3 / 2) = (1 / 2) * √π := by
  rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Gamma_add_one (by norm_num), Gamma_one_half_eq]

private lemma prefactor_cancel :
    radialPrefactor M.segments M.length * (rate M ^ (-(3 / 2 : ℝ)) * (1 / 2) * Gamma (3 / 2)) = 1 := by
  change 4 * π * (rate M / π) ^ (3 / 2 : ℝ) * _ = 1
  rw [div_rpow (rate_pos M).le pi_pos.le, rpow_neg (rate_pos M).le, gamma_half_step,
    show π ^ (3 / 2 : ℝ) = π * √π by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, rpow_add pi_pos, rpow_one, sqrt_eq_rpow]]
  have hp := rpow_pos_of_pos (rate_pos M) (3 / 2 : ℝ)
  field_simp
  norm_num

theorem density_normalized :
    ∫ r in Ioi (0 : ℝ), 4 * π * r ^ 2 * density M r = 1 := by
  simp_rw [spherical_density, radialDensity, mul_assoc]
  rw [integral_const_mul]
  have h := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 2) (by norm_num) (by norm_num) (rate_pos M)
  norm_num at h
  simp only [neg_mul] at *
  rw [h]
  exact prefactor_cancel M

theorem gaussian_mean_square :
    ∫ r in Ioi (0 : ℝ), r ^ 2 * (4 * π * r ^ 2 * density M r) = M.segments * M.length ^ 2 := by
  simp_rw [spherical_density, radialDensity]
  have regroup (r : ℝ) : r ^ 2 * (radialPrefactor M.segments M.length * r ^ 2 *
      exp (-rate M * r ^ 2)) = radialPrefactor M.segments M.length * (r ^ 4 * exp (-rate M * r ^ 2)) := by ring
  simp_rw [regroup]
  rw [integral_const_mul]
  have h := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 4) (by norm_num) (by norm_num) (rate_pos M)
  norm_num at h
  simp only [neg_mul] at *
  rw [h, show (-(5 / 2) : ℝ) = -(3 / 2) + -1 by norm_num, rpow_add (rate_pos M), rpow_neg_one,
    show (5 / 2 : ℝ) = 3 / 2 + 1 by norm_num, Gamma_add_one (by norm_num)]
  calc
    _ = (radialPrefactor M.segments M.length * (rate M ^ (-(3 / 2 : ℝ)) * (1 / 2) * Gamma (3 / 2))) *
      (3 / (2 * rate M)) := by ring
    _ = _ := by rw [prefactor_cancel]; unfold rate radialRate; field_simp

theorem gaussian_matches_chain :
    (∫ r in Ioi (0 : ℝ), r ^ 2 * (4 * π * r ^ 2 * density M r)) =
      mean M.segments (fun p => squaredLength (endpoint M.length p)) := by
  rw [gaussian_mean_square, endpoint_mean_square]

/-- The equal-weight path partition function counts the unconstrained conformations. -/
def multiplicity (r : ℝ) := Z 1 (fun _ : Path M.segments => (0 : ℝ)) * density M r

theorem multiplicity_eq (r : ℝ) : multiplicity M r = 6 ^ M.segments * density M r := by
  simp [multiplicity, Z, Chemlib.PolymerAndSoftMatter.FreelyJointedChain.Path, Direction, Fintype.card_prod]

def entropy (r : ℝ) := M.kB * log (multiplicity M r)

theorem entropy_eq (r : ℝ) :
    entropy M r = entropy M 0 - 3 * M.kB * r ^ 2 / (2 * M.segments * M.length ^ 2) := by
  have hz := Z_pos 1 (fun _ : Path M.segments => (0 : ℝ)) zero_lt_one
  have hp : 0 < (rate M / π) ^ (3 / 2 : ℝ) := rpow_pos_of_pos (div_pos (rate_pos M) pi_pos) _
  unfold entropy multiplicity
  rw [log_mul hz.ne' (density_pos M r).ne', log_mul hz.ne' (density_pos M 0).ne']
  unfold density
  rw [log_mul hp.ne' (exp_pos _).ne', log_exp]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, exp_zero, mul_one]
  unfold rate radialRate
  ring

def freeEnergy (T r : ℝ) := M.internalEnergy - T * entropy M r

theorem stretching_work (T r : ℝ) : freeEnergy M T r - freeEnergy M T 0 =
    3 * M.kB * T * r ^ 2 / (2 * M.segments * M.length ^ 2) := by
  unfold freeEnergy
  rw [entropy_eq M r]
  ring

theorem stretching_work_pos {T r : ℝ} (hT : 0 < T) (hr : r ≠ 0) :
    freeEnergy M T 0 < freeEnergy M T r := by
  apply sub_pos.mp
  rw [stretching_work]
  have := M.kB_pos
  have := M.segments_pos
  have := M.length_pos
  positivity

def force (T : ℝ) := deriv (freeEnergy M T)

theorem freeEnergy_hasDerivAt (T r : ℝ) : HasDerivAt (freeEnergy M T)
    (3 * M.kB * T * r / (M.segments * M.length ^ 2)) r := by
  have eqn : freeEnergy M T = fun x => freeEnergy M T 0 +
      (3 * M.kB * T / (2 * M.segments * M.length ^ 2)) * x ^ 2 := by
    funext x
    linarith [stretching_work M T x, show 3 * M.kB * T * x ^ 2 / (2 * M.segments * M.length ^ 2) =
      (3 * M.kB * T / (2 * M.segments * M.length ^ 2)) * x ^ 2 by ring]
  rw [eqn]
  apply ((((hasDerivAt_id r).pow 2).const_mul _).const_add _).congr_deriv
  simp [id]
  ring

theorem force_eq (T r : ℝ) : force M T r = 3 * M.kB * T * r / (M.segments * M.length ^ 2) :=
  (freeEnergy_hasDerivAt M T r).deriv

def stiffness (T : ℝ) := deriv (force M T) 0

private lemma force_slope (T r : ℝ) : HasDerivAt (force M T)
    (3 * M.kB * T / (M.segments * M.length ^ 2)) r := by
  simp_rw [funext (force_eq M T)]
  convert (hasDerivAt_id r).const_mul (3 * M.kB * T / (M.segments * M.length ^ 2)) using 1 <;>
    simp [id, div_eq_mul_inv, mul_right_comm]

theorem stiffness_eq (T : ℝ) : stiffness M T = 3 * M.kB * T / (M.segments * M.length ^ 2) :=
  (force_slope M T 0).deriv

theorem force_linear (T r : ℝ) : force M T r = stiffness M T * r := by
  rw [force_eq, stiffness_eq]
  ring

theorem stiffness_decreases {L : ModelAssumptions} (hk : L.kB = M.kB) (hb : L.length = M.length)
    (hN : M.segments < L.segments) {T : ℝ} (hT : 0 < T) : stiffness L T < stiffness M T := by
  rw [stiffness_eq, stiffness_eq, hk, hb]
  have := M.kB_pos
  have := M.length_pos
  have := M.segments_pos
  exact div_lt_div_of_pos_left (by positivity) (by positivity)
    (mul_lt_mul_of_pos_right (by exact_mod_cast hN) (by positivity))

theorem force_temperature_hasDerivAt (T r : ℝ) : HasDerivAt (fun t => force M t r)
    (3 * M.kB * r / (M.segments * M.length ^ 2)) T := by
  simp_rw [force_eq]
  convert (hasDerivAt_id T).const_mul (3 * M.kB * r / (M.segments * M.length ^ 2)) using 1
  · funext t; simp [id]; ring
  · simp

theorem force_temperature_deriv_pos (T : ℝ) {r : ℝ} (hr : 0 < r) :
    0 < deriv (fun t => force M t r) T := by
  rw [(force_temperature_hasDerivAt M T r).deriv]
  have := M.kB_pos
  have := M.segments_pos
  have := M.length_pos
  positivity

theorem force_temperature_strictMono {r : ℝ} (hr : 0 < r) : StrictMono (fun t => force M t r) :=
  strictMono_of_deriv_pos fun T => force_temperature_deriv_pos M T hr

end
end FormalChem.PolymerAndSoftMatter.GaussianChainSpring
