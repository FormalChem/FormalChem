module

public import Mathlib.Algebra.Order.Star.Real
public import Chemlib.Foundations.Premises
public import Chemlib.PolymerAndSoftMatter.RouseDynamics
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Data.Nat.Dist

/-!
# Pair statistics, hydrodynamic radii and diffusion in a fixed mobility matrix

## Physical Scope
- Quantities use the units and types declared by this module.
- Positivity and regularity hypotheses mark its admissible regime.
- Equations follow the stated coordinates and constitutive conventions.
- Results cover the finite or asymptotic regime in their hypotheses.
- Behavior outside those hypotheses is not inferred by these results.
-/

@[expose] public section

namespace FormalChem.PolymerAndSoftMatter.ZimmDynamics

open Chemlib.PolymerAndSoftMatter

open Real Filter Set MeasureTheory
open scoped BigOperators Topology Matrix
noncomputable section

/-- One Cartesian entry of the Oseen tensor; q is inverse pair distance. -/
def oseen (eta q : ℝ) (u : Fin 3 → ℝ) (i j : Fin 3) : ℝ :=
  q / (8 * π * eta) * ((if i = j then 1 else 0) + u i * u j)

/-- Isotropy identifies the scalar with one third of the trace. The random
distance and direction may be correlated. -/
theorem oseen_preaverage {Ω : Type*} [MeasurableSpace Ω] (law : Measure Ω)
    (q : Ω → ℝ) (u : Ω → Fin 3 → ℝ) (eta h : ℝ)
    (hunit : ∀ᵐ x ∂law, ∑ i, u x i ^ 2 = 1)
    (hi : ∀ i, Integrable (fun x => oseen eta (q x) (u x) i i) law)
    (hiso : ∀ i j, (∫ x, oseen eta (q x) (u x) i j ∂law) = if i = j then h else 0) :
    h = (∫ x, q x ∂law) / (6 * π * eta) := by
  have ht : (∫ x, ∑ i, oseen eta (q x) (u x) i i ∂law) = 3 * h := by
    rw [integral_finsetSum _ (fun i _ => hi i)]
    simp [hiso]
  have he : (∫ x, ∑ i, oseen eta (q x) (u x) i i ∂law) =
      ∫ x, q x * (4 / (8 * π * eta)) ∂law := by
    apply integral_congr_ae
    filter_upwards [hunit] with x hx
    simp only [oseen, ite_true, ← Finset.mul_sum, Finset.sum_add_distrib, ← sq, hx]
    simp
    ring
  rw [he, integral_mul_const] at ht
  calc
    h = ((∫ x, q x ∂law) * (4 / (8 * π * eta))) / 3 := by linarith
    _ = _ := by ring

/-- Sum of hydrodynamic contributions over bead pairs. -/
def pairSum {N : ℕ} (q : Fin N → Fin N → ℝ) : ℝ :=
  ∑ i, ∑ j, if i = j then 0 else q i j

/-- The pair-defined hydrodynamic radius is finite and positive for a positive
ordered-pair sum (e.g. at least two beads with positive pair terms). A single
bead has zero pair sum: Lean assigns the totalized inverse the value zero,
and the Kirkwood diffusion then comes entirely from self friction. -/
def hydrodynamicRadius {N : ℕ} (q : Fin N → Fin N → ℝ) : ℝ :=
  (pairSum q / (N : ℝ)^2)⁻¹

/-- A positive pair sum gives a positive hydrodynamic radius. -/
theorem hydrodynamicRadius_pos_of_pairSum_pos {N : ℕ} {q : Fin N → Fin N → ℝ}
    (hq : 0 < pairSum q) : 0 < hydrodynamicRadius q := by
  cases N with
  | zero => simp [pairSum] at hq
  | succ n => exact inv_pos.mpr (div_pos hq (by positivity))

/-- Counting ordered pairs with a prescribed contour separation. -/
theorem pairSum_by_separation (N : ℕ) (f : ℕ → ℝ) :
    pairSum (fun i j : Fin N => f (Nat.dist i.val j.val)) =
      2 * ∑ k ∈ Finset.range N, ((N:ℝ)-(k+1)) * f (k+1) := by
  induction N with
  | zero => simp [pairSum]
  | succ N ih =>
    unfold pairSum at ih ⊢
    simp only [Fin.sum_univ_succ (n := N), ite_true, Fin.succ_ne_zero, Ne.symm (Fin.succ_ne_zero _),
      ite_false, Fin.val_zero, Fin.val_succ, Nat.dist_zero_left, Nat.dist_zero_right,
      Nat.dist_succ_succ, Fin.succ_inj, zero_add, Finset.sum_add_distrib]
    rw [ih, Finset.sum_range_succ]
    simp only [Nat.cast_succ, sub_self, zero_mul, add_zero]
    have he (k : ℕ) : ((N:ℝ)+1-(k+1))*f (k+1) =
        f (k+1) + ((N:ℝ)-(k+1))*f (k+1) := by ring
    simp_rw [he]
    rw [Finset.sum_add_distrib, Fin.sum_univ_eq_sum_range (fun k => f (k+1))]
    ring

/-- The inverse-distance moment of the Gaussian end-to-end density fixes
the dimensionless amplitude A = sqrt(6/pi) for a theta subchain. -/
theorem gaussian_inverse_distance (G : GaussianChainSpring.GaussianChainModel) :
    (∫ r in Ioi (0:ℝ), r⁻¹ * (4*π*r^2 * GaussianChainSpring.density G r)) =
      √(6/π) / (G.length * √(G.segments:ℝ)) := by
  let rate := Chemlib.PolymerAndSoftMatter.FreelyJointedChain.radialRate G.segments G.length
  have hN : 0 < (G.segments:ℝ) := by exact_mod_cast G.segments_pos
  have hb := G.length_pos
  have hr : 0 < rate := by
    dsimp [rate, Chemlib.PolymerAndSoftMatter.FreelyJointedChain.radialRate]; positivity
  have he : (∫ r in Ioi (0:ℝ), r⁻¹ * (4*π*r^2 * GaussianChainSpring.density G r)) =
      ∫ r in Ioi (0:ℝ), (4*π*(rate/π)^(3/2:ℝ)) * (r * exp (-rate*r^2)) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro r h
    have hr' : r ≠ 0 := ne_of_gt h
    simp only [GaussianChainSpring.spherical_density,
      Chemlib.PolymerAndSoftMatter.FreelyJointedChain.radialDensity,
      Chemlib.PolymerAndSoftMatter.FreelyJointedChain.radialPrefactor, rate]
    field_simp
  rw [he, integral_const_mul]
  have hi := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 1) (by norm_num) (by norm_num) hr
  norm_num at hi
  simp only [neg_mul]
  rw [hi, show (3/2:ℝ) = 1 + 1/2 by norm_num, Real.rpow_add (div_pos hr pi_pos),
    Real.rpow_one, ← Real.sqrt_eq_rpow]
  calc
    _ = 2 * √(rate / π) := by
      rw [Real.rpow_neg_one]
      field_simp
      norm_num
    _ = _ := by
      apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
      rw [mul_pow, Real.sq_sqrt (div_nonneg hr.le pi_pos.le), div_pow,
        Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt hN.le]
      dsimp [rate, Chemlib.PolymerAndSoftMatter.FreelyJointedChain.radialRate]
      ring

/-- Kirkwood short-time center-of-mass diffusivity for a mobility matrix H.
The diagonal of H contributes the self mobility. -/
def kirkwoodDiffusivity {N : ℕ} (kBT : ℝ) (H : Matrix (Fin N) (Fin N) ℝ) :=
  kBT / (N : ℝ)^2 * ((1 : Fin N → ℝ) ⬝ᵥ H *ᵥ 1)

/-- Diffusivity of rigid translation for a fixed mobility, from its total resistance. -/
def rigidDiffusivity {N : ℕ} (kBT : ℝ) (H : Matrix (Fin N) (Fin N) ℝ) :=
  kBT / ((1 : Fin N → ℝ) ⬝ᵥ H⁻¹ *ᵥ 1)

private theorem ones_dot_ones (N : ℕ) : (1 : Fin N → ℝ) ⬝ᵥ 1 = (N : ℝ) := by
  simp [dotProduct]

/-- Cauchy–Schwarz in the mobility metric, on the translation vector and its
inverse-mobility image. Positive definiteness includes symmetry over the reals. -/
theorem fixman_kirkwood_product {N : ℕ} {H : Matrix (Fin N) (Fin N) ℝ} (hH : H.PosDef) :
    (N : ℝ)^2 ≤ ((1 : Fin N → ℝ) ⬝ᵥ H *ᵥ 1) * ((1 : Fin N → ℝ) ⬝ᵥ H⁻¹ *ᵥ 1) := by
  let := hH.isUnit.invertible
  have h := hH.star_dotProduct_mulVec_mul_le (1 : Fin N → ℝ) (H⁻¹ *ᵥ 1)
  simpa [Matrix.mulVec_mulVec, ones_dot_ones, dotProduct_comm (H⁻¹ *ᵥ 1), pow_two] using h

/-- For a nonempty chain the rigid translation coefficient is bounded by the
Kirkwood short-time coefficient. -/
theorem fixman_kirkwood_inequality {N : ℕ} (hN : 0 < N) {H : Matrix (Fin N) (Fin N) ℝ}
    (hH : H.PosDef) {kBT : ℝ} (hT : 0 ≤ kBT) :
    rigidDiffusivity kBT H ≤ kirkwoodDiffusivity kBT H := by
  let : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have hR : 0 < (1 : Fin N → ℝ) ⬝ᵥ H⁻¹ *ᵥ 1 := by
    simpa using hH.inv.dotProduct_mulVec_pos (one_ne_zero : (1 : Fin N → ℝ) ≠ 0)
  have hn : 0 < (N : ℝ)^2 := by positivity
  unfold rigidDiffusivity kirkwoodDiffusivity
  rw [div_mul_eq_mul_div, div_le_div_iff₀ hR hn]
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (fixman_kirkwood_product hH) hT

/-- Uniform row sums, as for a translationally invariant ring, give equality. -/
theorem fixman_kirkwood_eq_of_uniform_rows {N : ℕ} (hN : 0 < N)
    {H : Matrix (Fin N) (Fin N) ℝ} (hH : H.PosDef) {c : ℝ}
    (hrow : H *ᵥ 1 = c • (1 : Fin N → ℝ)) (kBT : ℝ) :
    rigidDiffusivity kBT H = kirkwoodDiffusivity kBT H := by
  let : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  let := hH.isUnit.invertible
  have hc : c ≠ 0 := by
    intro hz
    rw [hz, zero_smul] at hrow
    exact one_ne_zero (hH.mulVec_injective (hrow.trans (Matrix.mulVec_zero H).symm))
  have hinv : H⁻¹ *ᵥ 1 = c⁻¹ • (1 : Fin N → ℝ) := by
    apply hH.mulVec_injective
    simp [Matrix.mulVec_smul, hrow, smul_smul, hc, Matrix.mulVec_mulVec]
  rw [rigidDiffusivity, kirkwoodDiffusivity, hrow, hinv]
  simp only [dotProduct_smul, ones_dot_ones, smul_eq_mul]
  have hn : (N : ℝ) ≠ 0 := by positivity
  field_simp

/-- At positive thermal energy, equality characterizes uniform row sums. -/
theorem fixman_kirkwood_eq_iff_uniform_rows {N : ℕ} (hN : 0 < N)
    {H : Matrix (Fin N) (Fin N) ℝ} (hH : H.PosDef) {kBT : ℝ} (hT : 0 < kBT) :
    rigidDiffusivity kBT H = kirkwoodDiffusivity kBT H ↔
      ∃ c : ℝ, H *ᵥ 1 = c • (1 : Fin N → ℝ) := by
  constructor
  · intro heq
    let : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
    let := hH.isUnit.invertible
    let u : Fin N → ℝ := 1
    let v := H⁻¹ *ᵥ u
    let r := u ⬝ᵥ v
    have hr : 0 < r := by
      simpa [r, v, u] using hH.inv.dotProduct_mulVec_pos (one_ne_zero : (1 : Fin N → ℝ) ≠ 0)
    have hv : H *ᵥ v = u := by simp [v, Matrix.mulVec_mulVec]
    have huu : u ⬝ᵥ u = (N : ℝ) := ones_dot_ones N
    have hvu : v ⬝ᵥ (H *ᵥ u) = (N : ℝ) := by
      simpa [hv, huu] using hH.isHermitian.star_dotProduct_mulVec_comm v u
    have hvuv : v ⬝ᵥ u = r := dotProduct_comm _ _
    change kBT / r = kBT / (N : ℝ)^2 * (u ⬝ᵥ H *ᵥ u) at heq
    rw [div_mul_eq_mul_div, div_eq_div_iff hr.ne' (by positivity), mul_assoc] at heq
    have hprod := mul_left_cancel₀ hT.ne' heq
    let c := (N : ℝ) / r
    have hz : (u - c • v) ⬝ᵥ (H *ᵥ (u - c • v)) = 0 := by
      simp only [Matrix.mulVec_sub, Matrix.mulVec_smul, hv, sub_dotProduct, dotProduct_sub,
        dotProduct_smul, smul_dotProduct, smul_eq_mul, hvu, huu, hvuv]
      dsimp only [c]
      field_simp
      nlinarith
    have hzero := (hH.posSemidef.dotProduct_mulVec_zero_iff (x := u - c • v)).mp (by simpa using hz)
    exact ⟨c, sub_eq_zero.mp (by simpa only [Matrix.mulVec_sub, Matrix.mulVec_smul,
      hv] using hzero)⟩
  · rintro ⟨c, hc⟩
    exact fixman_kirkwood_eq_of_uniform_rows hN hH hc kBT

end
end FormalChem.PolymerAndSoftMatter.ZimmDynamics
