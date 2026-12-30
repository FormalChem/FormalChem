module

public import FormalChem.Dynamics.StableManifold
public import Chemlib.Dynamics.LaSalle
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Dominated cutoff equations and center growth

## CenterManifoldModel

1. `DominatedModel` gives a complete split flow fixing zero. Its bounded forcing vanishes
   to first order there. The backward time-one map has a bounded C¹ remainder with the
   same vanishing property and Lipschitz constant at most `k`.
2. The base block has norm at most `s` and the inverse normal block has norm at most `u`.
   The two bounds in `Gap` give contraction for graphs and their tangent maps.
3. `CenterManifoldModel` adds subexponential growth in both time directions on the base.
   Domination alone would allow an exponentially expanding base.
4. `ODEAssumptions` gives the backward linear evolution and a bound on the perturbation
   of the time-one map. `ODEAssumptions.model` derives the required remainder estimate.
5. `RateAssumptions` requires a neutral center, normal dissipation at rate `α` and a
   forcing Lipschitz bound `L` with `4 * L < α`. The linear example has `α = 1` and `L = 0`.

## Physical Scope
- Quantities use the units and types declared by this module.
- Positivity and regularity hypotheses mark its admissible regime.
- Equations follow the stated coordinates and constitutive conventions.
- Results cover the finite or asymptotic regime in their hypotheses.
- Behavior outside those hypotheses is not inferred by these results.
-/

@[expose] public section

noncomputable section

open Function Filter Set BoundedContinuousFunction Asymptotics
open scoped Topology NNReal BoundedContinuousFunction RealInnerProductSpace ContDiff

namespace FormalChem.Dynamics.CenterManifold

open StableManifold

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Linear blocks and bounded cutoff nonlinearities of a complete split ODE.
The backward time-one remainder and its gap are in adapted coordinates. -/
structure DominatedModel (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] where
  /-- Complete flow of the cutoff system. -/
  flow : Flow ℝ (E × F)
  fixed : ∀ t, flow t 0 = 0
  /-- Linear generator on the base. -/
  center : E →L[ℝ] E
  /-- Linear generator on the normal space. -/
  stable : F →L[ℝ] F
  /-- Bounded nonlinear perturbation. -/
  forcing : (E × F) →ᵇ (E × F)
  forcing_zero : forcing 0 = 0
  forcing_flat : HasFDerivAt forcing (0 : (E × F) →L[ℝ] (E × F)) 0
  ode : ∀ z t, HasDerivAt (flow · z)
    ((center (flow t z).1, stable (flow t z).2) + forcing (flow t z)) t
  /-- Base block of the backward time-one linear map. -/
  baseBlock : E →L[ℝ] E
  /-- Invertible normal block of the backward time-one linear map. -/
  normalBlock : F ≃L[ℝ] F
  /-- Nonlinear remainder of the backward time-one map. -/
  remainder : (E × F) →ᵇ (E × F)
  backward : flow (-1) = splitMap baseBlock normalBlock remainder
  /-- Upper bound on the base operator norm. -/
  s : ℝ≥0
  /-- Upper bound on the inverse normal operator norm. -/
  u : ℝ≥0
  /-- Lipschitz bound for the time-one remainder. -/
  k : ℝ≥0
  base_bound : ‖baseBlock‖ ≤ s
  normal_bound : ‖normalBlock.symm.toContinuousLinearMap‖ ≤ u
  lip : LipschitzWith k remainder
  gap : Gap s u k
  remainder_zero : remainder 0 = 0
  regular : ContDiff ℝ 1 remainder
  flat : HasFDerivAt remainder (0 : (E × F) →L[ℝ] (E × F)) 0

/-- The center time-one block and its inverse have subexponential growth.
This permits nilpotent Jordan blocks at neutral eigenvalues. -/
def SubexponentialCenter (B : E →L[ℝ] E) : Prop :=
  ∃ A : E ≃L[ℝ] E, A.toContinuousLinearMap = B ∧ ∀ ε > (0:ℝ), ∃ C > (0:ℝ),
    ∀ (n : ℕ) (x : E), ‖A^[n] x‖ ≤ C*Real.exp (ε*n)*‖x‖ ∧
      ‖A.symm^[n] x‖ ≤ C*Real.exp (ε*n)*‖x‖

/-- A center–stable cutoff has a neutral center block in addition to the
domination needed for the graph transform. -/
structure CenterManifoldModel (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] extends DominatedModel E F where
  center_growth : SubexponentialCenter baseBlock

instance : Coe (CenterManifoldModel E F) (DominatedModel E F) :=
  ⟨CenterManifoldModel.toDominatedModel⟩

/-- Data at the level of an autonomous cutoff ODE. The homogeneous
backward evolution is supplied together with its generator and endpoint
blocks. The last two inequalities are scalar smallness conditions. -/
structure DominatedODE (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] where
  /-- Complete flow of the cutoff system. -/
  flow : Flow ℝ (E × F)
  fixed : ∀ t, flow t 0 = 0
  smooth : ContDiff ℝ 1 (flow (-1))
  /-- Linear generator on the base. -/
  center : E →L[ℝ] E
  /-- Linear generator on the normal space. -/
  stable : F →L[ℝ] F
  /-- Bounded nonlinear perturbation. -/
  forcing : (E × F) →ᵇ (E × F)
  forcing_zero : forcing 0 = 0
  forcing_flat : HasFDerivAt forcing (0 : (E × F) →L[ℝ] (E × F)) 0
  /-- Lipschitz bound for the forcing. -/
  L : ℝ≥0
  lip : LipschitzWith L forcing
  ode : ∀ z t, HasDerivAt (flow · z)
    ((center.prodMap stable) (flow t z) + forcing (flow t z)) t
  /-- Backward evolution of the linearized system. -/
  linearBack : ℝ → (E × F) →L[ℝ] (E × F)
  linear_zero : ∀ z, linearBack 0 z = z
  linear_ode : ∀ z t, HasDerivAt (linearBack · z) (-((center.prodMap stable) (linearBack t z))) t
  /-- Base block of the backward time-one linear map. -/
  baseBlock : E →L[ℝ] E
  /-- Invertible normal block of the backward time-one linear map. -/
  normalBlock : F ≃L[ℝ] F
  endpoint : linearBack 1 = baseBlock.prodMap normalBlock.toContinuousLinearMap
  /-- Upper bound on the base operator norm. -/
  s : ℝ≥0
  /-- Upper bound on the inverse normal operator norm. -/
  u : ℝ≥0
  /-- Lipschitz bound for the time-one remainder. -/
  k : ℝ≥0
  base_bound : ‖baseBlock‖ ≤ s
  normal_bound : ‖normalBlock.symm.toContinuousLinearMap‖ ≤ u
  perturbation_size :
    let b := ‖center.prodMap stable‖+1
    (Real.exp b-1)/b * (L * Real.exp (‖center.prodMap stable‖+L)) ≤ k
  gap : Gap s u k

/-- ODE data with a neutral center evolution. -/
structure ODEAssumptions (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] extends DominatedODE E F where
  center_growth : SubexponentialCenter baseBlock

namespace DominatedODE

variable (o : DominatedODE E F)

/-- Block diagonal linearization. -/
abbrev A := o.center.prodMap o.stable
/-- Positive bound for the linear part. -/
abbrev b := ‖A o‖+1
/-- Integrated exponential bound over one time unit. -/
abbrev gain := (Real.exp (b o)-1)/b o
/-- Growth bound for the cutoff flow. -/
abbrev amplification := Real.exp (‖A o‖+o.L)

/-- Backward orbit of the cutoff system. -/
def orbit (z : E × F) (t : ℝ) := o.flow (-t) z
/-- Difference between the backward orbit and the linear evolution. -/
def error (z : E × F) (t : ℝ) := orbit o z t-o.linearBack t z

private theorem back_deriv (z : E × F) (t : ℝ) : HasDerivAt (orbit o z)
    (-(A o (orbit o z t) + o.forcing (orbit o z t))) t := by
  simpa only [orbit,Function.comp_def,neg_one_smul] using!
    (o.ode z (-t)).scomp t (hasDerivAt_neg t)

theorem separation (x y : E × F) {t : ℝ} (ht : t ∈ Icc 0 1) :
    ‖orbit o x t-orbit o y t‖ ≤ amplification o*‖x-y‖ := by
  let K : ℝ := ‖A o‖+o.L
  let w (t : ℝ) := orbit o x t-orbit o y t
  let d (t : ℝ) := -(A o (w t) + (o.forcing (orbit o x t)-o.forcing (orbit o y t)))
  have hd (s : ℝ) : HasDerivAt w (d s) s := by
    convert (back_deriv o x s).sub (back_deriv o y s) using 1
    dsimp only [d,w]; rw [map_sub]; abel
  have init : w 0 = x-y := by simp [w,orbit]
  have bd (s : ℝ) : ‖d s‖ ≤ K*‖w s‖+0 := by
    have hf := o.lip.dist_le_mul (orbit o x s) (orbit o y s)
    simp only [dist_eq_norm] at hf
    rw [show ‖d s‖ = _ from norm_neg _,add_zero]
    exact (norm_add_le ..).trans ((add_le_add ((A o).le_opNorm _) hf).trans_eq (add_mul ..).symm)
  have gr := norm_le_gronwallBound_of_norm_deriv_right_le
    (HasDerivAt.continuousOn fun s _ => hd s) (fun s _ => (hd s).hasDerivWithinAt)
    (show ‖w 0‖ ≤ ‖x-y‖ by rw [init]) (fun s _ => bd s) t ht
  rw [gronwallBound_ε0,sub_zero,mul_comm] at gr
  exact gr.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
    (mul_le_of_le_one_right (by dsimp [K]; positivity) ht.2)) (norm_nonneg _))

theorem error_bound (x y : E × F) (D : ℝ)
    (bound : ∀ t ∈ Icc (0 : ℝ) 1, ‖o.forcing (orbit o x t) - o.forcing (orbit o y t)‖ ≤ D) :
    ‖error o x 1-error o y 1‖ ≤ gain o*D := by
  let w (t : ℝ) := error o x t-error o y t
  let d (t : ℝ) := -(A o (w t) + (o.forcing (orbit o x t)-o.forcing (orbit o y t)))
  have hd (s : ℝ) : HasDerivAt w (d s) s := by
    convert ((back_deriv o x s).sub (o.linear_ode x s)).sub
      ((back_deriv o y s).sub (o.linear_ode y s)) using 1
    all_goals first | rfl | (dsimp only [d,w,error]; simp only [map_sub]; abel)
  have bd (s : ℝ) (hs : s ∈ Ico 0 1) : ‖d s‖ ≤ b o*‖w s‖+D := by
    rw [show ‖d s‖ = _ from norm_neg _]
    exact (norm_add_le ..).trans (add_le_add (((A o).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)))
      (bound s (Ico_subset_Icc_self hs)))
  have gr := norm_le_gronwallBound_of_norm_deriv_right_le
    (HasDerivAt.continuousOn fun s _ => hd s) (fun s _ => (hd s).hasDerivWithinAt)
    (show ‖w 0‖ ≤ 0 by simp [w,error,orbit,o.linear_zero]) bd 1 ⟨zero_le_one,le_rfl⟩
  have pos : 0 < b o := by dsimp [b]; positivity
  rw [gronwallBound_of_K_ne_0 pos.ne'] at gr
  simp only [sub_zero,mul_one,zero_mul,zero_add] at gr
  exact gr.trans_eq (by dsimp [gain]; ring)

theorem error_zero (t : ℝ) : error o 0 t = 0 := by simp [error,orbit,o.fixed]

/-- Grönwall estimates construct the bounded, small, first-order flat
backward return-map remainder from the cutoff ODE data. -/
def model : DominatedModel E F := by
  have bp : 0 < b o := by dsimp [b]; positivity
  have gp : 0 < gain o := div_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr bp)) bp
  have amp := Real.exp_pos (‖A o‖+o.L)
  let R : (E × F) →ᵇ (E × F) := ofNormedAddCommGroup (fun z => error o z 1)
    (by unfold error orbit; fun_prop) (gain o*‖o.forcing‖) (fun z => by
      have H := error_bound o z 0 ‖o.forcing‖ (fun t _ => by
        simp only [orbit,o.fixed,o.forcing_zero,sub_zero]
        exact o.forcing.norm_coe_le_norm _)
      simpa only [error_zero,sub_zero] using H)
  have lipR : LipschitzWith o.k R := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_eq_norm,dist_eq_norm]
    change ‖error o x 1-error o y 1‖ ≤ _
    apply (error_bound o x y ((o.L : ℝ)*(amplification o*‖x-y‖)) (fun t ht => ?_)).trans
    · rw [← mul_assoc,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by simpa only [mul_assoc] using o.perturbation_size
          : gain o * o.L * amplification o ≤ o.k) (norm_nonneg _)
    · have H := o.lip.dist_le_mul (orbit o x t) (orbit o y t)
      simp only [dist_eq_norm] at H
      exact H.trans (mul_le_mul_of_nonneg_left (separation o x y ht) o.L.val_nonneg)
  have flatR : HasFDerivAt R (0 : (E × F) →L[ℝ] (E × F)) 0 := by
    rw [hasFDerivAt_iff_isLittleO,isLittleO_iff]
    intro η hη
    let ε := η/(gain o*amplification o)
    have hε : 0 < ε := div_pos hη (mul_pos gp amp)
    have tiny : ∀ᶠ z in 𝓝 0, ‖o.forcing z‖ ≤ ε*‖z‖ := by
      simpa [o.forcing_zero] using o.forcing_flat.isLittleO.bound hε
    obtain ⟨δ,hδ,near⟩ := Metric.eventually_nhds_iff.mp tiny
    filter_upwards [Metric.ball_mem_nhds (0:E × F) (div_pos hδ amp)] with z hz
    rw [Metric.mem_ball,dist_zero_right] at hz
    have H := error_bound o z 0 (ε*(amplification o*‖z‖)) (fun t ht => by
      have bd : ‖orbit o z t‖ ≤ amplification o*‖z‖ := by
        simpa only [orbit,o.fixed,sub_zero] using separation o z 0 ht
      have inside := bd.trans_lt (by simpa [mul_comm] using (lt_div_iff₀ amp).mp hz)
      simpa only [orbit,o.fixed,o.forcing_zero,sub_zero] using
        (near (by simpa only [dist_zero_right] using inside)).trans
            (mul_le_mul_of_nonneg_left bd hε.le))
    change ‖error o z 1-error o 0 1-(0 : (E × F) →L[ℝ] (E × F)) (z-0)‖ ≤ η*‖z-0‖
    simp only [zero_apply,sub_zero]
    exact H.trans_eq (by
        unfold ε; field_simp [gp.ne', amp.ne', (sub_pos.mpr (Real.one_lt_exp_iff.mpr bp)).ne'])
  refine { flow := o.flow, fixed := o.fixed, center := o.center, stable := o.stable,
           forcing := o.forcing, forcing_zero := o.forcing_zero, forcing_flat := o.forcing_flat,
           ode := o.ode, baseBlock := o.baseBlock, normalBlock := o.normalBlock, remainder := R,
           s := o.s, u := o.u, k := o.k, base_bound := o.base_bound, normal_bound := o.normal_bound,
           lip := lipR, gap := o.gap, flat := flatR, remainder_zero := error_zero o 1,
           regular := o.smooth.sub (o.linearBack 1).contDiff, backward := ?_ }
  funext z
  change o.flow (-1) z = _ + (o.flow (-1) z-o.linearBack 1 z)
  rw [o.endpoint]
  change o.flow (-1) z = (o.baseBlock.prodMap o.normalBlock.toContinuousLinearMap) z +
    (o.flow (-1) z - (o.baseBlock.prodMap o.normalBlock.toContinuousLinearMap) z)
  abel

end DominatedODE

/-- The return map of the cutoff ODE inherits its center spectral bound. -/
def ODEAssumptions.model (o : ODEAssumptions E F) : CenterManifoldModel E F :=
  ⟨o.toDominatedODE.model,o.center_growth⟩

variable (m : CenterManifoldModel E F)

/-- Center and stable velocities of the cutoff system. -/
def velocity (z : E × F) : E × F := (m.center z.1, m.stable z.2) + m.forcing z

/-- A continuously differentiable invariant graph and its infinitesimal
invariance equation for the cutoff vector field. -/
structure CenterGraph (h : E → F) : Prop where
  zero : h 0 = 0
  regular : ContDiff ℝ 1 h
  tangent : HasFDerivAt h (0 : E →L[ℝ] F) 0
  invariant : ∀ t z, (m.flow t z).2 = h (m.flow t z).1 ↔ z.2 = h z.1
  equation : ∀ x, fderiv ℝ h x (velocity m (x,h x)).1 = (velocity m (x,h x)).2

section Estimates

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] {M : CenterManifoldModel X Y}

/-- Quantitative center–stable splitting in real inner product coordinates.
The center generator is energy-neutral and the normal generator dissipates
energy at rate at least α. The cutoff Lipschitz constant is L. -/
structure RateAssumptions (M : CenterManifoldModel X Y) where
  /-- Normal dissipation rate. -/
  α : ℝ
  /-- Lipschitz bound for the forcing. -/
  L : ℝ≥0
  neutral : ∀ x, ⟪x,M.center x⟫ = 0
  dissipative : ∀ v, ⟪v,M.stable v⟫ ≤ -α * ‖v‖^2
  lip : LipschitzWith L M.forcing
  small : 4 * (L : ℝ) < α

end Estimates

/-- A positive real multiplier of the center time-one block must equal
one. In particular neither exp(1) nor exp(−1) can occur on a center line. -/
theorem center_positive_multiplier {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B : E →L[ℝ] E} (growth : SubexponentialCenter B) {v : E} (hv : v ≠ 0)
    {μ : ℝ} (hμ : 0 < μ) (eigen : B v = μ • v) : μ = 1 := by
  obtain ⟨A,rfl,subexp⟩ := growth
  change A v = μ • v at eigen
  have bound (D : E ≃L[ℝ] E) {a : ℝ} (ha : 1 < a) (eqn : D v = a • v)
      (est : ∀ ε > (0:ℝ), ∃ C > (0:ℝ), ∀ n : ℕ, ‖D^[n] v‖ ≤ C*Real.exp (ε*n)*‖v‖) : False := by
    let ε := Real.log a / 2
    have pos : 0 < ε := half_pos (Real.log_pos ha)
    obtain ⟨C,_,bd⟩ := est ε pos
    obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt C (Real.one_lt_exp_iff.mpr pos)
    have iter (j : ℕ) : D^[j] v = a^j • v := by
      induction j with
      | zero => simp
      | succ j ih => rw [iterate_succ_apply',ih,map_smul,eqn,smul_smul,pow_succ]
    have e := bd n
    rw [iter,norm_smul,Real.norm_eq_abs,abs_of_pos (pow_pos (zero_lt_one.trans ha) n),
      mul_le_mul_iff_left₀ (norm_pos_iff.mpr hv)] at e
    have repr : a = Real.exp ε * Real.exp ε := by
      rw [← Real.exp_add, show ε+ε = Real.log a by dsimp [ε]; ring,
          Real.exp_log (zero_lt_one.trans ha)]
    rw [repr,mul_pow, mul_comm ε (n:ℝ), Real.exp_natCast_mul] at e
    exact hn.not_ge ((mul_le_mul_iff_left₀ (pow_pos (Real.exp_pos _) n)).mp e)
  rcases lt_trichotomy μ 1 with h | eq | h
  · have inv : A.symm v = μ⁻¹ • v := A.injective (by simp [map_smul,eigen,smul_smul,hμ.ne'])
    exact False.elim (bound A.symm (one_lt_inv_iff₀.mpr ⟨hμ,h⟩) inv (fun ε he => by
      obtain ⟨C,hC,bd⟩ := subexp ε he
      exact ⟨C,hC,fun n => (bd n v).2⟩))
  · exact eq
  · exact False.elim (bound A h eigen (fun ε he => by
      obtain ⟨C,hC,bd⟩ := subexp ε he
      exact ⟨C,hC,fun n => (bd n v).1⟩))

/-- The planar linear cutoff system x′ = 0, y′ = −y. -/
def linearExample : ODEAssumptions ℝ ℝ := by
  let I := ContinuousLinearMap.id ℝ ℝ
  let N : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.unitsEquivAut ℝ
    (Units.mk0 (Real.exp 1) (Real.exp_pos 1).ne')
  let Φ : Flow ℝ (ℝ × ℝ) :=
    { toFun := fun t z => (z.1, Real.exp (-t) * z.2)
      cont' := by fun_prop
      map_zero' := by simp
      map_add' := by intros; simp [Real.exp_add]; ring }
  refine { flow := Φ, fixed := by simp [Φ], smooth := ?_, center := 0, stable := -I,
           forcing := 0, forcing_zero := rfl, forcing_flat := hasFDerivAt_const _ _,
           L := 0, lip := LipschitzWith.const 0, ode := ?_,
           linearBack := fun t => I.prodMap (Real.exp t • I),
           linear_zero := ?_, linear_ode := ?_, baseBlock := I, normalBlock := N,
           endpoint := ?_, s := 1, u := ⟨Real.exp (-1), (Real.exp_pos _).le⟩, k := 0,
           base_bound := ?_, normal_bound := ?_, center_growth := ?_,
               perturbation_size := by simp, gap := ?_ }
  · change ContDiff ℝ 1 (fun z : ℝ × ℝ => (z.1, Real.exp (-(-1)) * z.2))
    fun_prop
  · intro z t
    convert (hasDerivAt_const t z.1).prodMk (((hasDerivAt_neg t).exp).mul_const z.2) using 1
    simp [Φ,I]
  · intro z
    simp [I]
  · intro z t
    change HasDerivAt (fun s => (z.1, Real.exp s * z.2)) (-(0, -(Real.exp t * z.2))) t
    simpa using (hasDerivAt_const t z.1).prodMk ((Real.hasDerivAt_exp t).mul_const z.2)
  · apply ContinuousLinearMap.ext
    intro z
    exact Prod.ext rfl (mul_comm _ _)
  · simp [I]
  · apply ContinuousLinearMap.opNorm_le_bound _ (Real.exp_pos _).le
    intro x
    change ‖x * (Real.exp 1)⁻¹‖ ≤ Real.exp (-1) * ‖x‖
    simp [Real.exp_neg, norm_mul, mul_comm]
  · constructor
    · change Real.exp (-1) * (1 + 2*(0:ℝ)) < 1
      simpa only [mul_zero, add_zero, mul_one] using Real.exp_lt_one_iff.mpr
          (show (-1:ℝ) < 0 by norm_num)
    · change Real.exp (-1) * (1 + 3*(0:ℝ)) < 1
      simpa only [mul_zero, add_zero, mul_one] using Real.exp_lt_one_iff.mpr
          (show (-1:ℝ) < 0 by norm_num)
  · refine ⟨ContinuousLinearEquiv.refl ℝ ℝ,rfl,fun ε hε => ⟨1,zero_lt_one,fun n x => ?_⟩⟩
    have bound := mul_le_mul_of_nonneg_right (Real.one_le_exp (mul_nonneg hε.le
        (Nat.cast_nonneg n))) (norm_nonneg x)
    simpa using And.intro bound bound

/-- Dissipation and spectral gap for the linear example. -/
def linearExampleRates : RateAssumptions linearExample.model where
  α := 1
  L := 0
  neutral := by intro x; change ⟪x, (0 : ℝ)⟫ = 0; simp
  dissipative := by intro v; change ⟪v, -v⟫ ≤ -(1:ℝ) * ‖v‖^2; simp [sq]
  lip := LipschitzWith.const 0
  small := by norm_num

/-- The linear cutoff also realizes the underlying domination hypotheses. -/
theorem dominatedModel_nonempty : Nonempty (DominatedModel ℝ ℝ) :=
  ⟨linearExample.model.toDominatedModel⟩

/-- A linear example realizes the center manifold assumptions. -/
theorem CenterManifoldModel_nonempty : Nonempty (CenterManifoldModel ℝ ℝ) :=
  ⟨linearExample.model⟩

end FormalChem.Dynamics.CenterManifold
