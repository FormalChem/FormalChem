import ChemPaperLib.SurfaceAndCatalysis.TriangularPairDiffusion.Geometry
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # Finite-time decay of the H–H pair and the instantaneous Tafel flux

Time is the physical time multiplied by the attempted jump rate per unordered
bond. The six coordinates and their generator are derived from site exchanges
in TriangularPairDiffusion. The square-root estimate uses the Poincaré bound
9/2 for this six-shell observable space, not the gap of the many-particle chain.
-/

namespace ChemPaperLib.SurfaceAndCatalysis.TriangularPairDiffusion

open Finset ContinuousLinearMap
noncomputable section

def generator : Profile →L[ℝ] Profile where
  toFun := rhs
  map_add' x y := by
    funext i
    simp [rhs, mul_add, sum_add_distrib]
    ring
  map_smul' c x := by
    funext i
    simp [rhs, smul_eq_mul, mul_sub, mul_left_comm, mul_sum]
  cont := by
    unfold rhs
    fun_prop

def flow (v : Profile) (t : ℝ) : Profile := (NormedSpace.exp (t • generator)) v

@[simp] theorem flow_zero (v : Profile) : flow v 0 = v := by
  simp [flow, NormedSpace.exp_zero]

theorem flow_deriv (v : Profile) (t : ℝ) :
    HasDerivAt (flow v) (rhs (flow v t)) t := by
  change HasDerivAt (fun u : ℝ => (NormedSpace.exp (u • generator)) v)
    (generator ((NormedSpace.exp (t • generator)) v)) t
  simpa [mul_apply_eq_comp] using
    (hasDerivAt_exp_smul_const' generator t).clm_apply (hasDerivAt_const t v)

private theorem mass_deriv {p : ℝ → Profile} {s : ℝ} (h : HasDerivAt p (rhs (p s)) s) :
    HasDerivAt (fun t => mass (p t)) 0 s := by
  have d := hasDerivAt_pi.mp h
  have H := ((((((d 0).const_mul 6).add ((d 1).const_mul 6)).add ((d 2).const_mul 3)).add
    ((d 3).const_mul 6)).add ((d 4).const_mul 12)).add ((d 5).const_mul 2)
  exact H.congr_deriv (mass_rhs (p s))

private theorem energy_deriv {p : ℝ → Profile} {s : ℝ} (h : HasDerivAt p (rhs (p s)) s) :
    HasDerivAt (fun t => weighted (p t) (p t)) (2 * weighted (p s) (rhs (p s))) s := by
  have d (i : Shell) := (hasDerivAt_pi.mp h i).mul (hasDerivAt_pi.mp h i)
  have H := ((((((d 0).const_mul 6).add ((d 1).const_mul 6)).add ((d 2).const_mul 3)).add
    ((d 3).const_mul 6)).add ((d 4).const_mul 12)).add ((d 5).const_mul 2)
  convert H using 1
  · ext t
    dsimp [weighted]
    ring
  · dsimp [weighted]
    ring

theorem flow_mass (v : Profile) (t : ℝ) : mass (flow v t) = mass v := by
  have H s := mass_deriv (flow_deriv v s)
  have := is_const_of_deriv_eq_zero (fun s => (H s).differentiableAt) (fun s => (H s).deriv) t 0
  simpa using this

theorem energy_decay (v : Profile) (hv : mass v = 0) {t : ℝ} (ht : 0 ≤ t) :
    weighted (flow v t) (flow v t) ≤ weighted v v * Real.exp (-9*t) := by
  let F := fun s => Real.exp (9*s) * weighted (flow v s) (flow v s)
  have H (s : ℝ) : HasDerivAt F (Real.exp (9*s) *
      (9 * weighted (flow v s) (flow v s) + 2 * weighted (flow v s) (rhs (flow v s)))) s := by
    apply (((hasDerivAt_const_mul (x := s) 9).exp).mul (energy_deriv (flow_deriv v s))).congr_deriv
    ring
  have anti : Antitone F := by
    apply antitone_of_deriv_nonpos (fun s => (H s).differentiableAt)
    intro s
    rw [(H s).deriv]
    apply mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
    have hp := shell_poincare (flow v s)
    rw [flow_mass, hv] at hp
    linarith
  have hbound := anti ht
  change Real.exp (9*t) * _ ≤ Real.exp (9*0) * _ at hbound
  simp only [mul_zero, Real.exp_zero, one_mul, flow_zero] at hbound
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv]
  exact (le_div_iff₀ (Real.exp_pos _)).mpr (by simpa [mul_comm] using hbound)

private theorem first_le_energy (v : Profile) : 6 * (v 0)^2 ≤ weighted v v := by
  unfold weighted
  nlinarith only [sq_nonneg (v 1), sq_nonneg (v 2), sq_nonneg (v 3),
    sq_nonneg (v 4), sq_nonneg (v 5)]

/-- Bound on the first (nearest-neighbour) pair coordinate for a difference
profile of zero conserved mass. -/
theorem nearest_decay (v : Profile) (hv : mass v = 0) {t : ℝ} (ht : 0 ≤ t) :
    |flow v t 0| ≤ Real.sqrt (weighted v v / 6) * Real.exp (-(9/2)*t) := by
  have e := energy_decay v hv ht
  have co := first_le_energy (flow v t)
  have nn : 0 ≤ weighted v v / 6 := by nlinarith [first_le_energy v, sq_nonneg (v 0)]
  apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le)).mp
  rw [sq_abs, mul_pow, Real.sq_sqrt nn]
  have he : (Real.exp (-(9/2)*t))^2 = Real.exp (-9*t) := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  rw [he]
  linarith

/-- Per-bond rate of the non-electronic Tafel step at coverage 1/3. The
empty-pair fraction equals 1 - 2/3 + the occupied-pair fraction. -/
def tafel (kf kr p : ℝ) := kf * p - kr * (1 - 2 * (1/3) + p)

theorem prepared_flux_bound (kf kr : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    |tafel kf kr (flow (initial rows) t 0) - tafel kf kr (flow (initial isolated) t 0)| ≤
      |kf-kr| * (Real.sqrt (29/162) * Real.exp (-(9/2)*t)) := by
  let v := initial rows - initial isolated
  have hv : mass v = 0 := by norm_num [v, mass, initial_profiles.1, initial_profiles.2]
  have he : weighted v v / 6 = 29/162 := by
    norm_num [v, weighted, initial_profiles.1, initial_profiles.2]
  have hd : flow v t 0 = flow (initial rows) t 0 - flow (initial isolated) t 0 := by
    simp [v, flow]
  have hflux : tafel kf kr (flow (initial rows) t 0) - tafel kf kr (flow (initial isolated) t 0) =
      (kf-kr) * flow v t 0 := by rw [hd]; unfold tafel; ring
  rw [hflux, abs_mul]
  exact mul_le_mul_of_nonneg_left (by simpa [he] using nearest_decay v hv ht) (abs_nonneg _)

/-- Integer polynomial certificate for the observable used in the threshold
calculation. These four initial derivatives and the annihilating polynomial
determine the complete scalar Laplace transform. -/
theorem prepared_quartic :
    let z := initial rows - initial isolated
    let a := rhs z
    let b := rhs a
    let c := rhs b
    (∀ i, rhs c i + 46*c i + 748*b i + 5008*a i + 11200*z i = 0) ∧
      z 0 = 2/9 ∧ a 0 = -2 ∧ b 0 = 224/9 ∧ c 0 = -(1112/3) := by
  let z : Profile := ![2/9,1/9,-(2/9),-(2/9),1/18,-(1/3)]
  let a : Profile := ![-2,-2,32/9,38/9,-(16/9),14/3]
  let b : Profile := ![224/9,332/9,-(584/9),-(664/9),316/9,-(232/3)]
  let c : Profile := ![-(1112/3),-(2032/3),10864/9,11456/9,-(5752/9),4048/3]
  have h0 : initial rows - initial isolated = z := by
    rw [initial_profiles.1, initial_profiles.2]
    funext i
    fin_cases i <;> norm_num [z]
  have h1 : rhs z = a := by funext i; fin_cases i <;> norm_num [rhs,counts,Fin.sum_univ_succ,z,a]
  have h2 : rhs a = b := by funext i; fin_cases i <;> norm_num [rhs,counts,Fin.sum_univ_succ,a,b]
  have h3 : rhs b = c := by funext i; fin_cases i <;> norm_num [rhs,counts,Fin.sum_univ_succ,b,c]
  dsimp only
  rw [h0,h1,h2,h3]
  constructor
  · intro i
    fin_cases i <;> norm_num [rhs,counts,Fin.sum_univ_succ,c,b,a,z]
  · norm_num [z,a,b,c]

end
end ChemPaperLib.SurfaceAndCatalysis.TriangularPairDiffusion
