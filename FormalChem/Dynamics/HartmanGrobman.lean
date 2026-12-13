import Chemlib.Dynamics.LinearSystems
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Dynamics.OmegaLimit
import Mathlib.Analysis.Normed.Group.CocompactMap
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-!
# Hartman–Grobman linearization

The product norm is the maximum of the stable and unstable norms. The stable
correction is propagated forward and the unstable correction backward. Banach
uniqueness gives inverse conjugacies for invertible discrete perturbations.
For a local vector field, coordinate truncation makes the remainder bounded
and globally Lipschitz. Grönwall estimates control its time-one map and its
displacement at intermediate times. Each contracting linear factor is
parametrized by its unique crossing of the unit sphere.

Reference: L. Perko, *Differential Equations and Dynamical Systems*, 3rd ed.,
§2.8 (2001).
-/

namespace FormalChem.Dynamics.HartmanGrobman

noncomputable section

open Set Filter Function
open scoped Topology

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- A conjugacy uses the same real time parameter on both sides. -/
def Conjugates (Φ : Flow ℝ X) (Ψ : Flow ℝ Y) (h : X ≃ₜ Y) : Prop :=
  ∀ t x, h (Φ t x) = Ψ t (h x)

variable {Φ : Flow ℝ X} {Ψ : Flow ℝ Y} {Θ : Flow ℝ Z} {h : X ≃ₜ Y}

theorem Conjugates.symm (hc : Conjugates Φ Ψ h) : Conjugates Ψ Φ h.symm := by
  intro t y
  apply h.injective
  simp [hc t]

theorem Conjugates.trans {k : Y ≃ₜ Z} (hc : Conjugates Φ Ψ h) (hd : Conjugates Ψ Θ k) :
    Conjugates Φ Θ (h.trans k) := fun t x => (congrArg k (hc t x)).trans (hd t (h x))

/-- This covers full, forward and backward orbits by choosing the time set. -/
theorem Conjugates.image_orbit (hc : Conjugates Φ Ψ h) (I : Set ℝ) (x : X) :
    h '' ((fun t => Φ t x) '' I) = (fun t => Ψ t (h x)) '' I := by
  simp only [image_image, hc _ _]

theorem Conjugates.equilibrium_iff (hc : Conjugates Φ Ψ h) (x : X) :
    (∀ t, Φ t x = x) ↔ ∀ t, Ψ t (h x) = h x := by
  simp only [← hc _ _, h.injective.eq_iff]

/-- Each return time is preserved in both directions. -/
theorem Conjugates.returnTime_iff (hc : Conjugates Φ Ψ h) (x : X) (t : ℝ) :
    Φ t x = x ↔ Ψ t (h x) = h x := by rw [← hc, h.injective.eq_iff]

theorem Conjugates.leastPeriod_iff (hc : Conjugates Φ Ψ h) (x : X) (T : ℝ) :
    IsLeast {t | 0 < t ∧ Φ t x = x} T ↔ IsLeast {t | 0 < t ∧ Ψ t (h x) = h x} T := by
  simp only [← hc _ _, h.injective.eq_iff]

/-- The elapsed time between ordered observations of an orbit is preserved. -/
theorem Conjugates.positiveElapsedTime (hc : Conjugates Φ Ψ h) (x : X) {a b : ℝ}
    (hab : a < b) : 0 < b - a ∧ Ψ (b - a) (h (Φ a x)) = h (Φ b x) := by
  refine ⟨sub_pos.mpr hab, ?_⟩
  rw [hc, hc, ← Ψ.map_add, sub_add_cancel]

/-- With the filters at positive and negative infinity these are the omega and alpha limits. -/
theorem Conjugates.image_limitSet (hc : Conjugates Φ Ψ h) (f : Filter ℝ) (s : Set X) :
    h '' omegaLimit f Φ s = omegaLimit f Ψ (h '' s) := by
  apply Subset.antisymm
  · exact (mapsTo_omegaLimit s (mapsTo_image h s) hc h.continuous).image_subset
  · intro y hy
    have hs : MapsTo h.symm (h '' s) s := by rintro _ ⟨x, hx, rfl⟩; simpa
    exact ⟨h.symm y, mapsTo_omegaLimit (h '' s) hs hc.symm h.symm.continuous hy, h.apply_symm_apply y⟩

open scoped Matrix Matrix.Norms.Operator
open NormedSpace

/-- Fundamental matrices realized as a jointly continuous real flow. -/
def matrixFlow {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) :
    Flow ℝ (n → ℝ) where
  toFun t x := exp (t • A) *ᵥ x
  cont' := by unfold uncurry; fun_prop
  map_zero' x := by rw [Chemlib.Dynamics.LinearSystems.fundamental_zero, Matrix.one_mulVec]
  map_add' s t x := by rw [Chemlib.Dynamics.LinearSystems.fundamental_add, Matrix.mulVec_mulVec]

/-- Product flow in invariant stable and unstable coordinates. -/
def productFlow (Φ : Flow ℝ X) (Ψ : Flow ℝ Y) : Flow ℝ (X × Y) where
  toFun t x := (Φ t x.1, Ψ t x.2)
  cont' := by unfold uncurry; fun_prop
  map_zero' x := by simp
  map_add' s t x := by simp [Flow.map_add]

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Uniform exponential contraction with constant one in the chosen norm. -/
def Contracts (φ : Flow ℝ E) (α : ℝ) : Prop :=
  0 < α ∧ ∀ t ≥ 0, ∀ x, ‖φ t x‖ ≤ Real.exp (-α * t) * ‖x‖

/-- A hyperbolic splitting of a block diagonal real generator in adapted norms. -/
structure HyperbolicSplitting {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] (A : Matrix m m ℝ) (B : Matrix n n ℝ) where
  rate : ℝ
  rate_pos : 0 < rate
  stable : ∀ t ≥ 0, ‖exp (t • A)‖ ≤ Real.exp (-rate * t)
  unstable : ∀ t ≥ 0, ‖exp ((-t) • B)‖ ≤ Real.exp (-rate * t)

variable {φ : Flow ℝ E} {α : ℝ}

omit [NormedSpace ℝ E] in
private theorem cancel_time (φ : Flow ℝ E) (s t : ℝ) (x : E) :
    φ (s - t) (φ t x) = φ s x := by rw [← φ.map_add, sub_add_cancel]

omit [NormedSpace ℝ E] in
private theorem flow_zero (c : Contracts φ α) (t : ℝ) : φ t 0 = 0 := by
  have hn (s : ℝ) (hs : 0 ≤ s) : φ s 0 = 0 := norm_le_zero_iff.mp (by simpa using c.2 s hs 0)
  rcases le_total 0 t with ht | ht
  · exact hn t ht
  · rw [← hn (-t) (neg_nonneg.mpr ht), ← φ.map_add, add_neg_cancel, φ.map_zero_apply, hn (-t) (neg_nonneg.mpr ht)]

omit [NormedSpace ℝ E] in
private theorem norm_orbit_strictAnti (c : Contracts φ α) {x : E} (hx : x ≠ 0) :
    StrictAnti (fun t => ‖φ t x‖) := by
  intro a b hab
  have ha : φ a x ≠ 0 := by
    intro h
    have := congrArg (φ (-a)) h
    simp [← φ.map_add, flow_zero c] at this
    exact hx this
  have h := c.2 (b - a) (sub_nonneg.mpr hab.le) (φ a x)
  rw [cancel_time] at h
  exact h.trans_lt (mul_lt_of_lt_one_left (norm_pos_iff.mpr ha)
    (Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos c.1) (sub_pos.mpr hab))))

omit [NormedSpace ℝ E] in
private theorem hits_unit_sphere (c : Contracts φ α) {x : E} (hx : x ≠ 0) :
    ∃ t, ‖φ t x‖ = 1 := by
  have hp := norm_pos_iff.mpr hx
  have small : Tendsto (fun t : ℝ => Real.exp (-α * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr c.1))
  obtain ⟨T, hT, ht⟩ := ((eventually_ge_atTop (0 : ℝ)).and
    (small.eventually_lt_const (lt_min hp (inv_pos.mpr hp)))).exists
  have h₁ := c.2 T hT x
  have h₂ := c.2 T hT (φ (-T) x)
  rw [← φ.map_add, add_neg_cancel, φ.map_zero_apply] at h₂
  apply intermediate_value_univ T (-T) (show Continuous (fun t => ‖φ t x‖) by fun_prop)
  constructor
  · have hlt := (lt_min_iff.mp ht).2
    rw [← one_div, lt_div_iff₀ hp] at hlt
    exact h₁.trans hlt.le
  · by_contra! h
    exact (not_lt_of_ge h₂) ((mul_lt_of_lt_one_right (Real.exp_pos _) h).trans (lt_min_iff.mp ht).1)

private def radial (φ : Flow ℝ E) (x : E) : E :=
  φ (-Real.log ‖x‖) (normalize x)

private theorem radial_zero (φ : Flow ℝ E) : radial φ 0 = 0 := by simp [radial]

private theorem radial_ne_zero (c : Contracts φ α) {x : E} (hx : x ≠ 0) : radial φ x ≠ 0 := by
  intro h
  have := congrArg (φ (Real.log ‖x‖)) h
  simp [radial, ← φ.map_add, flow_zero c, hx] at this

private theorem radial_bijective (c : Contracts φ α) : Bijective (radial φ) := by
  constructor
  · intro x y h
    by_cases hx : x = 0
    · subst x
      by_contra hy
      exact radial_ne_zero c (Ne.symm hy) ((radial_zero φ).symm.trans h).symm
    have hy : y ≠ 0 := by
      rintro rfl
      exact radial_ne_zero c hx (h.trans (radial_zero φ))
    have hnorm (z : E) (hz : z ≠ 0) : ‖φ (Real.log ‖z‖) (radial φ z)‖ = 1 := by
      simp [radial, ← φ.map_add, norm_normalize hz]
    have hx' := hnorm x hx
    rw [h] at hx'
    have ht := (norm_orbit_strictAnti c (radial_ne_zero c hy)).injective (hx'.trans (hnorm y hy).symm)
    have hr : ‖x‖ = ‖y‖ := (Real.log_injOn_pos (norm_pos_iff.mpr hx) (norm_pos_iff.mpr hy) ht)
    have hd := congrArg (φ (Real.log ‖y‖)) h
    simp [radial, ht, ← φ.map_add] at hd
    calc x = ‖x‖ • normalize x := (norm_smul_normalize x).symm
         _ = y := by rw [hr, hd, norm_smul_normalize]
  · intro y
    by_cases hy : y = 0
    · exact ⟨0, (radial_zero φ).trans hy.symm⟩
    obtain ⟨t, ht⟩ := hits_unit_sphere c hy
    refine ⟨Real.exp t • φ t y, ?_⟩
    simp [radial, norm_smul, ht, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
      normalize_smul_of_pos (Real.exp_pos _), normalize_eq_self_of_norm_eq_one ht, ← φ.map_add]

private theorem radial_continuous (c : Contracts φ α) : Continuous (radial φ) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : x = 0
  · subst x
    rw [ContinuousAt, radial_zero, tendsto_zero_iff_norm_tendsto_zero]
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _
      (show Tendsto (fun x : E => ‖x‖ ^ α) (𝓝 0) (𝓝 0) by
        simpa [Function.comp_def, Real.zero_rpow c.1.ne'] using
          ((Real.continuous_rpow_const c.1.le).comp continuous_norm).continuousAt
            (x := (0 : E)) |>.tendsto)
    filter_upwards [(continuous_norm.continuousAt (x := (0 : E))).tendsto.eventually_lt_const (by simp : ‖(0 : E)‖ < 1)]
      with x hx
    by_cases h0 : x = 0
    · simp [h0, radial_zero, Real.zero_rpow c.1.ne']
    have h := c.2 (-Real.log ‖x‖) (neg_nonneg.mpr (Real.log_nonpos (norm_nonneg _) hx.le))
      (normalize x)
    simpa [radial, norm_normalize h0, Real.rpow_def_of_pos (norm_pos_iff.mpr h0), mul_comm] using h
  · unfold radial NormedSpace.normalize
    have hn := (norm_ne_zero_iff.mpr hx)
    fun_prop (disch := assumption)

private theorem radial_proper [ProperSpace E] (c : Contracts φ α) : IsProperMap (radial φ) := by
  apply isProperMap_iff_tendsto_cocompact.mpr
  refine ⟨radial_continuous c, tendsto_cocompact_cocompact_of_norm fun ε => ?_⟩
  obtain ⟨r, hr⟩ := eventually_atTop.mp ((tendsto_rpow_atTop c.1).eventually_gt_atTop ε)
  refine ⟨max r 1, fun x hx => ?_⟩
  have h₁ : 1 < ‖x‖ := (le_max_right _ _).trans_lt hx
  have hp := zero_lt_one.trans h₁
  have h := c.2 (Real.log ‖x‖) (Real.log_nonneg h₁.le) (radial φ x)
  have he : φ (Real.log ‖x‖) (radial φ x) = normalize x := by simp [radial, ← φ.map_add]
  rw [he, norm_normalize (norm_pos_iff.mp hp)] at h
  apply (hr _ ((le_max_left _ _).trans hx.le)).trans_le
  rw [Real.rpow_def_of_pos hp, mul_comm]
  rwa [neg_mul, Real.exp_neg, ← div_eq_inv_mul, le_div_iff₀ (Real.exp_pos _), one_mul] at h

/-- Flow for the scalar generator minus the identity. -/
def scalarDecay (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : Flow ℝ E where
  toFun t x := Real.exp (-t) • x
  cont' := by unfold uncurry; fun_prop
  map_zero' x := by simp
  map_add' s t x := by rw [neg_add, Real.exp_add, mul_smul]

/-- In radial coordinates the unit sphere is a global section of a contracting flow. -/
theorem conjugate_scalarDecay [ProperSpace E] (c : Contracts φ α) :
    ∃ h : E ≃ₜ E, Conjugates (scalarDecay E) φ h := by
  let h := (Equiv.ofBijective (radial φ) (radial_bijective c)).toHomeomorphOfContinuousClosed
    (radial_continuous c) (radial_proper c).isClosedMap
  refine ⟨h, fun t x => ?_⟩
  change radial φ (Real.exp (-t) • x) = φ t (radial φ x)
  by_cases hx : x = 0
  · simp [hx, radial_zero, flow_zero c]
  simp [radial, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    normalize_smul_of_pos (Real.exp_pos _), Real.log_mul (Real.exp_ne_zero _) (norm_ne_zero_iff.mpr hx),
    ← φ.map_add, add_comm]

/-- A linear isomorphism in radial coordinates identifies equal-dimensional contracting factors. -/
theorem conjugate_of_contracts [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {ψ : Flow ℝ F} {β : ℝ} (c : Contracts φ α) (d : Contracts ψ β)
    (dim : Module.finrank ℝ E = Module.finrank ℝ F) :
    ∃ h : E ≃ₜ F, Conjugates φ ψ h := by
  obtain ⟨a, ha⟩ := conjugate_scalarDecay c
  obtain ⟨b, hb⟩ := conjugate_scalarDecay d
  let e : E ≃L[ℝ] F := ContinuousLinearEquiv.ofFinrankEq dim
  have he : Conjugates (scalarDecay E) (scalarDecay F) e.toHomeomorph :=
    fun t x => e.map_smul (Real.exp (-t)) x
  exact ⟨_, (ha.symm.trans he).trans hb⟩

private theorem block_contracts {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] {A : Matrix m m ℝ} {B : Matrix n n ℝ} (a : HyperbolicSplitting A B) :
    Contracts (matrixFlow A) a.rate ∧ Contracts (matrixFlow B).reverse a.rate := by
  constructor
  · exact ⟨a.rate_pos, fun t ht x => (Matrix.linfty_opNorm_mulVec _ _).trans
      (mul_le_mul_of_nonneg_right (a.stable t ht) (norm_nonneg x))⟩
  · exact ⟨a.rate_pos, fun t ht x => (Matrix.linfty_opNorm_mulVec _ _).trans
      (mul_le_mul_of_nonneg_right (a.unstable t ht) (norm_nonneg x))⟩

/-- Stable and unstable dimensions determine the time-preserving conjugacy class
of a real hyperbolic linear flow presented in split coordinates. -/
theorem conjugate_of_split_dimensions {m n p q : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]
    {A : Matrix m m ℝ} {B : Matrix n n ℝ} {C : Matrix p p ℝ} {D : Matrix q q ℝ}
    (a : HyperbolicSplitting A B) (b : HyperbolicSplitting C D)
    (hs : Fintype.card m = Fintype.card p) (hu : Fintype.card n = Fintype.card q) :
    ∃ h, Conjugates (productFlow (matrixFlow A) (matrixFlow B))
      (productFlow (matrixFlow C) (matrixFlow D)) h := by
  obtain ⟨s, h₁⟩ := conjugate_of_contracts (block_contracts a).1 (block_contracts b).1
    (by simpa using hs)
  obtain ⟨u, h₂⟩ := conjugate_of_contracts (block_contracts a).2 (block_contracts b).2
    (by simpa using hu)
  refine ⟨s.prodCongr u, fun t x => Prod.ext (h₁ t x.1) ?_⟩
  change u (matrixFlow B t x.2) = matrixFlow D t (u x.2)
  simpa using h₂ (-t) x.2

section Discrete

open BoundedContinuousFunction
open scoped BoundedContinuousFunction NNReal

local notation "P" => E × F
local notation "V" => (E × F) →ᵇ (E × F)

variable (S : E ≃L[ℝ] E) (U : F ≃L[ℝ] F)

private def shifted (u : V) : C(P, P) := ⟨fun x => x + u x, continuous_id.add u.continuous⟩

private def forcing (f g u : V) : V := g.compContinuous (shifted u) - f

private def step (T : P ≃ₜ P) (f g u : V) : V :=
  let d := forcing f g u
  ofNormedAddCommGroup (fun x =>
    (S (u (T.symm x)).1 + (d (T.symm x)).1, U.symm ((u (T x)).2 - (d x).2)))
    (by fun_prop) (max (‖S.toContinuousLinearMap‖ * ‖u‖ + ‖d‖)
      (‖U.symm.toContinuousLinearMap‖ * (‖u‖ + ‖d‖))) (fun x =>
    max_le_max
      (norm_add_le_of_le (S.toContinuousLinearMap.le_opNorm_of_le
        ((norm_fst_le _).trans (u.norm_coe_le_norm _)))
        ((norm_fst_le _).trans (d.norm_coe_le_norm _)))
      (U.symm.toContinuousLinearMap.le_opNorm_of_le ((norm_sub_le _ _).trans
        (add_le_add ((norm_snd_le _).trans (u.norm_coe_le_norm _))
          ((norm_snd_le _).trans (d.norm_coe_le_norm _))))))

private theorem contracting_step (T : P ≃ₜ P) (f g : V) (q k : ℝ≥0)
    (hs : ‖S.toContinuousLinearMap‖ ≤ q) (hu : ‖U.symm.toContinuousLinearMap‖ ≤ q)
    (hg : LipschitzWith k g) (hsmall : q + k < 1) :
    ContractingWith (q + k) (step S U T f g) := by
  refine ⟨hsmall, LipschitzWith.of_dist_le_mul fun u v => dist_le_iff_of_nonempty.mpr fun x => ?_⟩
  let D := dist u v
  have hd (z : P) : dist (forcing f g u z) (forcing f g v z) ≤ k * D := by
    change dist (g (z + u z) - f z) (g (z + v z) - f z) ≤ _
    rw [dist_sub_right]
    apply (hg.dist_le_mul _ _).trans
    rw [dist_add_left]
    exact mul_le_mul_of_nonneg_left (dist_coe_le_dist _) k.2
  have h₁ (z : P) : dist (S (u z).1) (S (v z).1) ≤ q * D :=
    (S.toContinuousLinearMap.dist_le_opNorm _ _).trans
      (mul_le_mul hs ((le_max_left _ _).trans (dist_coe_le_dist z)) dist_nonneg q.2)
  have h₂ (z : P) : dist (forcing f g u z).1 (forcing f g v z).1 ≤ k * D :=
    (le_max_left _ _).trans (hd z)
  have h₃ : dist ((u (T x)).2 - (forcing f g u x).2) ((v (T x)).2 - (forcing f g v x).2)
      ≤ D + k * D := by
    rw [sub_eq_add_neg, sub_eq_add_neg]
    apply (dist_add_add_le _ _ _ _).trans
    rw [dist_neg_neg]
    exact add_le_add ((le_max_right _ _).trans (dist_coe_le_dist (T x)))
      ((le_max_right _ _).trans (hd x))
  change max _ _ ≤ ((q + k : ℝ≥0) : ℝ) * D
  rw [NNReal.coe_add, add_mul]
  refine max_le ((dist_add_add_le _ _ _ _).trans (add_le_add (h₁ _) (h₂ _))) ?_
  apply (U.symm.toContinuousLinearMap.dist_le_opNorm _ _).trans
  apply (mul_le_mul hu h₃ dist_nonneg q.2).trans
  rw [mul_add]
  have hq : (q : ℝ) ≤ 1 := by exact_mod_cast (le_self_add.trans hsmall.le : q ≤ 1)
  exact add_le_add_right (mul_le_of_le_one_left (mul_nonneg k.2 (dist_nonneg (x := u) (y := v))) hq) _

private theorem step_fixed_iff (T : P ≃ₜ P) (f g u : V)
    (hT : ∀ x, T x = S.prodCongr U x + f x) :
    IsFixedPt (step S U T f g) u ↔
      Semiconj (shifted u) T (fun x => S.prodCongr U x + g x) := by
  have aux : IsFixedPt (step S U T f g) u ↔
      ∀ x, u (T x) = S.prodCongr U (u x) + forcing f g u x := by
    constructor
    · intro h x
      have h₁ := congrArg (fun v : V => (v (T x)).1) h
      have h₂ := congrArg (fun v : V => U (v x).2) h
      change S (u (T.symm (T x))).1 + (forcing f g u (T.symm (T x))).1 = (u (T x)).1 at h₁
      change U (U.symm ((u (T x)).2 - (forcing f g u x).2)) = U (u x).2 at h₂
      rw [U.apply_symm_apply] at h₂
      exact Prod.ext (by simpa using h₁.symm) ((sub_eq_iff_eq_add).mp h₂)
    · intro h
      apply BoundedContinuousFunction.ext
      intro x
      have h₁ := congrArg Prod.fst (h (T.symm x))
      have h₂ := congrArg Prod.snd (h x)
      apply Prod.ext
      · change S (u (T.symm x)).1 + (forcing f g u (T.symm x)).1 = (u x).1
        simpa using h₁.symm
      · change U.symm ((u (T x)).2 - (forcing f g u x).2) = (u x).2
        apply U.injective
        rw [U.apply_symm_apply]
        exact sub_eq_iff_eq_add.mpr h₂
  rw [aux]
  change (∀ x, u (T x) = _ + (g (x + u x) - f x)) ↔
    ∀ x, T x + u (T x) = S.prodCongr U (x + u x) + g (x + u x)
  constructor <;> intro h x
  · rw [h x, hT, (S.prodCongr U).map_add]
    abel
  · calc
      u (T x) = (T x + u (T x)) - T x := by abel
      _ = _ := by rw [h x, (S.prodCongr U).map_add, hT]; abel

/-- Banach's theorem gives a unique bounded continuous correction to the identity
intertwining a source homeomorphism with a small Lipschitz perturbation of the split map. -/
theorem existsUnique_bounded_semiconjugacy [CompleteSpace E] [CompleteSpace F]
    (T : P ≃ₜ P) (f g : V) (hT : ∀ x, T x = S.prodCongr U x + f x)
    (q k : ℝ≥0) (hs : ‖S.toContinuousLinearMap‖ ≤ q) (hu : ‖U.symm.toContinuousLinearMap‖ ≤ q)
    (hg : LipschitzWith k g) (hsmall : q + k < 1) :
    ∃! u : V, Semiconj (fun x => x + u x) T (fun x => S.prodCongr U x + g x) := by
  let c := contracting_step S U T f g q k hs hu hg hsmall
  exact ⟨c.fixedPoint _, (step_fixed_iff S U T f g _ hT).mp c.fixedPoint_isFixedPt,
    fun v hv => c.fixedPoint_unique ((step_fixed_iff S U T f g _ hT).mpr hv)⟩

variable [CompleteSpace E] [CompleteSpace F]

private theorem unique_between (T R : P ≃ₜ P) (f g : V)
    (hT : ∀ x, T x = S.prodCongr U x + f x) (hR : ∀ x, R x = S.prodCongr U x + g x)
    (q k : ℝ≥0) (hs : ‖S.toContinuousLinearMap‖ ≤ q) (hu : ‖U.symm.toContinuousLinearMap‖ ≤ q)
    (hg : LipschitzWith k g) (hsmall : q + k < 1) :
    ∃! u : V, Semiconj (shifted u) T R := by
  simpa only [Semiconj, hR, shifted, ContinuousMap.coe_mk] using
    existsUnique_bounded_semiconjugacy S U T f g hT q k hs hu hg hsmall

omit [NormedSpace ℝ E] [NormedSpace ℝ F] [CompleteSpace E] [CompleteSpace F] in
private theorem compose_inverse {T R : P ≃ₜ P} {u v : V}
    (hu : Semiconj (shifted u) T R) (hv : Semiconj (shifted v) R T)
    (huniq : ∃! w : V, Semiconj (shifted w) T T) :
    LeftInverse (shifted v) (shifted u) := by
  let w := u + v.compContinuous (shifted u)
  have hw (x : P) : shifted w x = shifted v (shifted u x) := by
    change x + (u x + v (x + u x)) = (x + u x) + v (x + u x)
    rw [add_assoc]
  have h₀ (x : P) : shifted (0 : V) x = x := add_zero x
  have hcomm : Semiconj (shifted w) T T := by
    intro x
    rw [hw, hw, hu.eq, hv.eq]
  have he : w = 0 := huniq.unique hcomm (fun x => by rw [h₀, h₀])
  intro x
  rw [← hw, he, h₀]

/-- Global discrete Hartman–Grobman for an invertible perturbation. Both inverse maps
are bounded continuous perturbations of the identity. -/
theorem discrete_conjugacy (T : P ≃ₜ P) (g : V) (hT : ∀ x, T x = S.prodCongr U x + g x)
    (q k : ℝ≥0) (hs : ‖S.toContinuousLinearMap‖ ≤ q) (hu : ‖U.symm.toContinuousLinearMap‖ ≤ q)
    (hg : LipschitzWith k g) (hsmall : q + k < 1) :
    ∃ (h : P ≃ₜ P) (u v : V), (∀ x, h x = x + u x) ∧ (∀ x, h.symm x = x + v x) ∧
      Semiconj h T (S.prodCongr U) := by
  let L := (S.prodCongr U).toHomeomorph
  have hL (x : P) : L x = S.prodCongr U x + (0 : V) x := (add_zero _).symm
  have hz : LipschitzWith k (0 : V) := LipschitzWith.of_dist_le_mul fun _ _ => by
    change dist (0 : P) 0 ≤ _
    rw [dist_self]
    exact mul_nonneg k.2 dist_nonneg
  obtain ⟨u, hu', _⟩ := unique_between S U T L g 0 hT hL q k hs hu hz hsmall
  obtain ⟨v, hv', _⟩ := unique_between S U L T 0 g hL hT q k hs hu hg hsmall
  let h : P ≃ₜ P :=
    { toFun := shifted u, invFun := shifted v
      left_inv := compose_inverse hu' hv' (unique_between S U T T g g hT hT q k hs hu hg hsmall)
      right_inv := compose_inverse hv' hu' (unique_between S U L L 0 0 hL hL q k hs hu hz hsmall)
      continuous_toFun := (shifted u).continuous
      continuous_invFun := (shifted v).continuous }
  exact ⟨h, u, v, fun _ => rfl, fun _ => rfl, hu'⟩

/-- A quantitative form for maps given only as a sum. The inverse-norm bound
ensures the sum is a homeomorphism, and the spectral gap controls the conjugacy. -/
theorem discrete_conjugacy_of_small_lipschitz (g : V) (q k : ℝ≥0)
    (hs : ‖S.toContinuousLinearMap‖ ≤ q) (hu : ‖U.symm.toContinuousLinearMap‖ ≤ q)
    (hg : LipschitzWith k g) (gap : q + k < 1)
    (inv : k < ‖(S.prodCongr U).symm.toContinuousLinearMap‖₊⁻¹) :
    ∃ (h : P ≃ₜ P) (u v : V), (∀ x, h x = x + u x) ∧ (∀ x, h.symm x = x + v x) ∧
      Semiconj h (fun x => S.prodCongr U x + g x) (S.prodCongr U) := by
  let L := S.prodCongr U
  let G (x : P) := L x + g x
  have approx : ApproximatesLinearOn G L.toContinuousLinearMap univ k := by
    apply LipschitzOnWith.approximatesLinearOn
    simpa [G, Pi.sub_def] using hg.lipschitzOnWith (s := univ)
  exact discrete_conjugacy S U (approx.toHomeomorph G (Or.inr inv)) g (fun _ => rfl)
    q k hs hu hg gap

private theorem conjugates_of_unit_interval (Φ : Flow ℝ X) (Ψ : Flow ℝ Y) (h : X ≃ₜ Y)
    (unit : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, h (Φ t x) = Ψ t (h x)) : Conjugates Φ Ψ h := by
  have forward (t : ℝ) (ht : 0 ≤ t) (x : X) : h (Φ t x) = Ψ t (h x) := by
    obtain ⟨n, hn⟩ := exists_nat_gt t
    have hn' : 0 < (n : ℝ) := ht.trans_lt hn
    let s := t / n
    have hs : s ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg ht hn'.le, (div_le_one hn').mpr hn.le⟩
    have step (m : ℕ) (y : X) : h (Φ (m * s) y) = Ψ (m * s) (h y) := by
      induction m generalizing y with
      | zero => simp
      | succ m ih => rw [Nat.cast_succ, add_mul, one_mul, Φ.map_add, Ψ.map_add, ih, unit s hs]
    have mul_eq : (n : ℝ) * s = t := by dsimp [s]; field_simp
    simpa only [mul_eq] using step n x
  intro t x
  rcases le_total 0 t with ht | ht
  · exact forward t ht x
  · apply (Ψ.toHomeomorph (-t)).injective
    change Ψ (-t) (h (Φ t x)) = Ψ (-t) (Ψ t (h x))
    rw [← forward (-t) (neg_nonneg.mpr ht), ← Φ.map_add, ← Ψ.map_add, neg_add_cancel,
      Φ.map_zero_apply, Ψ.map_zero_apply]

/-- A bounded displacement between the flows at intermediate times lets uniqueness
of the discrete bounded conjugacy identify all real-time translates of that conjugacy. -/
theorem flow_conjugacy (Φ Ψ : Flow ℝ P) (R : ℝ → P →L[ℝ] P)
    (linear : ∀ t x, Ψ t x = R t x) (one : ∀ x, Ψ 1 x = S.prodCongr U x)
    (g : V) (hT : ∀ x, Φ 1 x = S.prodCongr U x + g x)
    (bounded : ∀ t ∈ Icc (0 : ℝ) 1, ∃ C : ℝ, ∀ x, ‖Φ t x - Ψ t x‖ ≤ C)
    (q k : ℝ≥0) (hs : ‖S.toContinuousLinearMap‖ ≤ q) (hu : ‖U.symm.toContinuousLinearMap‖ ≤ q)
    (hg : LipschitzWith k g) (hsmall : q + k < 1) :
    ∃ h : P ≃ₜ P, Conjugates Φ Ψ h ∧ ∃ u : V, ∀ x, h x = x + u x := by
  obtain ⟨h, u, _, he, _, hdisc⟩ := discrete_conjugacy S U (Φ.toHomeomorph 1)
    g hT q k hs hu hg hsmall
  have disc (x : P) : h (Φ 1 x) = Ψ 1 (h x) := (hdisc x).trans (one _).symm
  have hz : LipschitzWith k (0 : V) := LipschitzWith.of_dist_le_mul fun _ _ => by
    change dist (0 : P) 0 ≤ _
    rw [dist_self]
    exact mul_nonneg k.2 dist_nonneg
  have unique := unique_between S U (Φ.toHomeomorph 1) (Ψ.toHomeomorph 1) g 0 hT
    (fun x => (one x).trans (add_zero _).symm) q k hs hu hz hsmall
  refine ⟨h, ?_, u, he⟩
  apply conjugates_of_unit_interval
  intro t ht x
  obtain ⟨C, hC⟩ := bounded t ht
  let d (y : P) := R (-t) ((Φ t y - Ψ t y) + u (Φ t y))
  let w : V := ofNormedAddCommGroup d (by dsimp [d]; fun_prop) (‖R (-t)‖ * (C + ‖u‖))
    (fun y => (R (-t)).le_opNorm_of_le (norm_add_le_of_le (hC y) (u.norm_coe_le_norm _)))
  have hw (y : P) : shifted w y = Ψ (-t) (h (Φ t y)) := by
    have cancel : R (-t) (Ψ t y) = y := by rw [← linear, ← Ψ.map_add]; simp
    change y + R (-t) ((Φ t y - Ψ t y) + u (Φ t y)) = _
    rw [he, linear (-t), map_add, map_sub, cancel, map_add]
    abel
  have comm (φ : Flow ℝ P) (a b : ℝ) (y : P) : φ a (φ b y) = φ b (φ a y) := by
    rw [← φ.map_add, add_comm, φ.map_add]
  have hcomm : Semiconj (shifted w) (Φ.toHomeomorph 1) (Ψ.toHomeomorph 1) := by
    intro y
    change shifted w (Φ 1 y) = Ψ 1 (shifted w y)
    rw [hw, hw, comm Φ t 1, disc, comm Ψ (-t) 1]
  have hcomm' : Semiconj (shifted u) (Φ.toHomeomorph 1) (Ψ.toHomeomorph 1) := by
    intro y
    change Φ 1 y + u (Φ 1 y) = Ψ 1 (y + u y)
    rw [← he, ← he, disc]
  have heq := hw x
  rw [unique.unique hcomm hcomm'] at heq
  change x + u x = _ at heq
  rw [← he] at heq
  rw [heq, ← Ψ.map_add, add_neg_cancel, Ψ.map_zero_apply]

end Discrete

section Local

open BoundedContinuousFunction
open scoped BoundedContinuousFunction NNReal

variable {m n : Type*} [Fintype m] [Fintype n]
local notation "P" => (m → ℝ) × (n → ℝ)

/-- Coordinate truncation to a closed ball in the finite product sup norm. -/
private def clip {i : Type*} (r : ℝ) (x : i → ℝ) : i → ℝ :=
  fun j => min r (max (-r) (x j))

private theorem clip_lipschitz {i : Type*} [Fintype i] (r : ℝ) : LipschitzWith 1 (@clip i r) := by
  apply LipschitzWith.mk_one
  intro x y
  apply (dist_pi_le_iff dist_nonneg).mpr
  intro j
  have h := ((LipschitzWith.id.const_max (-r)).const_min r).dist_le_mul (x j) (y j)
  exact (by simpa [clip] using h : dist (clip r x j) (clip r y j) ≤ dist (x j) (y j)).trans
    (dist_le_pi_dist x y j)

private theorem clip_norm {i : Type*} [Fintype i] {r : ℝ} (hr : 0 ≤ r) (x : i → ℝ) :
    ‖clip r x‖ ≤ r := by
  apply (pi_norm_le_iff_of_nonneg hr).mpr
  intro j
  exact abs_le.mpr ⟨le_min (by linarith) (le_max_left _ _), min_le_left _ _⟩

private theorem clip_eq {i : Type*} [Fintype i] {r : ℝ} (hr : 0 ≤ r) {x : i → ℝ}
    (hx : ‖x‖ ≤ r) : clip r x = x := by
  funext j
  have h := abs_le.mp ((pi_norm_le_iff_of_nonneg hr).mp hx j : |x j| ≤ r)
  simp [clip, max_eq_right h.1, min_eq_right h.2]

/-- A local small Lipschitz remainder at the origin extends to a globally
bounded Lipschitz remainder of the same constant by coordinate truncation. -/
theorem bounded_cutoff {f : P → P} {k : ℝ≥0} {s : Set P} (hs : s ∈ 𝓝 0)
    (hf : LipschitzOnWith k f s) :
    ∃ (g : P →ᵇ P), LipschitzWith k g ∧ f =ᶠ[𝓝 0] g := by
  obtain ⟨r, hr, hrs⟩ := Metric.mem_nhds_iff.mp hs
  let b := r / 2
  have hb : 0 < b := half_pos hr
  let p (x : P) : P := (clip b x.1, clip b x.2)
  have hp (x : P) : ‖p x‖ ≤ b := max_le (clip_norm hb.le _) (clip_norm hb.le _)
  have mem (x : P) : p x ∈ s := by
    apply hrs
    simpa [Metric.mem_ball] using (hp x).trans_lt (half_lt_self hr)
  have lip : LipschitzWith 1 p := LipschitzWith.mk_one fun x y =>
    max_le_max ((clip_lipschitz b).dist_le_mul x.1 y.1 |>.trans_eq (one_mul _))
      ((clip_lipschitz b).dist_le_mul x.2 y.2 |>.trans_eq (one_mul _))
  have lip' : LipschitzWith k (f ∘ p) := LipschitzWith.of_dist_le_mul fun x y =>
    (hf.dist_le_mul _ (mem x) _ (mem y)).trans (mul_le_mul_of_nonneg_left (lip.dist_le_mul x y
      |>.trans_eq (one_mul _)) k.2)
  have near (x : P) (hx : ‖x‖ ≤ b) : p x = x :=
    Prod.ext (clip_eq hb.le ((norm_fst_le _).trans hx)) (clip_eq hb.le ((norm_snd_le _).trans hx))
  have hzero : (0 : P) ∈ s := mem_of_mem_nhds hs
  let g := ofNormedAddCommGroup (f ∘ p) lip'.continuous (k * b + ‖f 0‖) fun x =>
    calc ‖f (p x)‖ ≤ dist (f (p x)) (f 0) + ‖f 0‖ := norm_le_norm_sub_add _ _
         _ ≤ k * b + ‖f 0‖ := by
            apply add_le_add_left
            exact (hf.dist_le_mul _ (mem x) _ hzero).trans (by
              rw [dist_zero_right]; exact mul_le_mul_of_nonneg_left (hp x) k.2)
  refine ⟨g, lip', ?_⟩
  filter_upwards [Metric.ball_mem_nhds (0 : P) hb] with x hx
  change f x = f (p x)
  rw [near x (le_of_lt (by simpa [Metric.mem_ball] using hx))]

/-- For the split linear map with multipliers one quarter and four, a perturbation
of Lipschitz constant one quarter can collapse an interval. The stable block and
the inverse unstable block each have norm one quarter. -/
theorem noninjective_perturbation :
    ∃ g : (ℝ × ℝ) →ᵇ (ℝ × ℝ), LipschitzWith (1 / 4) g ∧
      ¬ Injective (fun x : ℝ × ℝ => (x.1 / 4, 4 * x.2) + g x) := by
  let c (x : ℝ) := min 1 (max (-1) x)
  have hc : LipschitzWith 1 c := (LipschitzWith.id.const_max _).const_min _
  let f (x : ℝ × ℝ) : ℝ × ℝ := ((-1 / 4) * c x.1, 0)
  have hf : LipschitzWith (1 / 4) f := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    change dist ((-1 / 4 : ℝ) * c x.1, (0 : ℝ)) ((-1 / 4 : ℝ) * c y.1, 0) ≤ _
    rw [dist_prod_same_right, Real.dist_eq, ← mul_sub, abs_mul]
    norm_num only [abs_of_neg (by norm_num : (-1 / 4 : ℝ) < 0), neg_div,
      neg_neg, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact ((hc.dist_le_mul _ _).trans_eq (one_mul _)).trans (le_max_left _ _)
  let g := ofNormedAddCommGroup f hf.continuous 1 (fun x => by
    have hc' : |c x.1| ≤ 1 := abs_le.mpr ⟨le_min (by norm_num) (le_max_left _ _), min_le_left _ _⟩
    change max ‖(-1 / 4 : ℝ) * c x.1‖ ‖(0 : ℝ)‖ ≤ 1
    rw [max_le_iff, Real.norm_eq_abs, abs_mul, norm_zero]
    norm_num
    linarith)
  refine ⟨g, hf, fun hinj => ?_⟩
  have he : ((0, 0) : ℝ × ℝ) = (1, 0) := hinj (by
    change ((0 / 4, 4 * 0) : ℝ × ℝ) + f (0, 0) = (1 / 4, 4 * 0) + f (1, 0)
    apply Prod.ext <;> norm_num [f, c])
  norm_num at he

private theorem unique_zero {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {q : ℝ≥0} (hq : q < 1) (A : W ≃L[ℝ] W) (hnorm : ‖A.toContinuousLinearMap‖ ≤ q) {x : W} (hx : A x = x) :
    x = 0 := by
  by_contra hne
  have small : (q : ℝ) < 1 := by exact_mod_cast hq
  have hh := (A.toContinuousLinearMap.le_opNorm x).trans_lt
      (mul_lt_of_lt_one_left (norm_pos_iff.mpr hne) (hnorm.trans_lt small))
  exact (lt_irrefl _ (hx ▸ hh))

/-- Local discrete linearization at a fixed point. Strict differentiability follows
from continuous differentiability near the point. -/
theorem local_discrete_conjugacy (S : (m → ℝ) ≃L[ℝ] (m → ℝ)) (U : (n → ℝ) ≃L[ℝ] (n → ℝ))
    (T : P → P) (fixed : T 0 = 0) (smooth : ContDiffAt ℝ 1 T 0)
    (deriv : HasFDerivAt T (S.prodCongr U).toContinuousLinearMap 0)
    (q : ℝ≥0) (hs : ‖S.toContinuousLinearMap‖ ≤ q) (hu : ‖U.symm.toContinuousLinearMap‖ ≤ q)
    (hq : q < 1) :
    ∃ h : P ≃ₜ P, h 0 = 0 ∧ ∀ᶠ x in 𝓝 0, h (T x) = S.prodCongr U (h x) := by
  let L := S.prodCongr U
  rcases L.subsingleton_or_nnNorm_symm_pos with hsub | hn
  · exact ⟨Homeomorph.refl _, rfl, Eventually.of_forall fun _ => hsub.elim _ _⟩
  obtain ⟨k, hk, hk'⟩ := exists_between (lt_min (tsub_pos_of_lt hq) (inv_pos.mpr hn))
  have hqk : q + k < 1 := by
    have h := (lt_min_iff.mp hk').1
    rw [lt_tsub_iff_left] at h
    exact h
  obtain ⟨s, hsn, happ⟩ := (smooth.hasStrictFDerivAt deriv one_ne_zero).approximates_deriv_on_nhds
    (Or.inr hk)
  obtain ⟨g, hg, hagree⟩ := bounded_cutoff hsn happ.lipschitzOnWith
  let H (x : P) := L x + g x
  obtain ⟨h, _, _, _, _, hc⟩ := discrete_conjugacy_of_small_lipschitz S U g q k hs hu hg hqk
    (lt_min_iff.mp hk').2
  change Semiconj h H L at hc
  have agrees : ∀ᶠ x in 𝓝 0, T x = H x := by
    filter_upwards [hagree] with x hx
    change T x - L x = g x at hx
    change T x = L x + g x
    rw [← hx]; abel
  have hfix : L (h 0) = h 0 := by
    rw [← hc.eq, ← agrees.self_of_nhds, fixed]
  have hu' : U (h 0).2 = (h 0).2 := congrArg Prod.snd hfix
  refine ⟨h, Prod.ext (unique_zero hq S hs (congrArg Prod.fst hfix))
    (unique_zero hq U.symm hu ((congrArg U.symm hu').symm.trans (U.symm_apply_apply _))), ?_⟩
  filter_upwards [agrees] with x hx
  rw [hx, hc.eq]

/-- Grönwall on the segment joining zero and either sign of time. -/
private theorem symmetric_bound {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f d : ℝ → V} {t K ε : ℝ}
    (hd : ∀ s, |s| ≤ |t| → HasDerivAt f (d s) s)
    (hb : ∀ s, |s| ≤ |t| → ‖d s‖ ≤ K * ‖f s‖ + ε) :
    ‖f t‖ ≤ gronwallBound ‖f 0‖ K ε |t| := by
  have forward (a : ℝ) (ha : 0 ≤ a) (u v : ℝ → V)
      (hu : ∀ s ∈ Icc 0 a, HasDerivAt u (v s) s)
      (hv : ∀ s ∈ Icc 0 a, ‖v s‖ ≤ K * ‖u s‖ + ε) :
      ‖u a‖ ≤ gronwallBound ‖u 0‖ K ε a := by
    simpa using norm_le_gronwallBound_of_norm_deriv_right_le
      (HasDerivAt.continuousOn hu)
      (fun s hs => (hu s (Ico_subset_Icc_self hs)).hasDerivWithinAt)
      le_rfl (fun s hs => hv s (Ico_subset_Icc_self hs)) a ⟨ha, le_rfl⟩
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht]
    have h s (hs : s ∈ Icc 0 t) : |s| ≤ |t| := by simpa [abs_of_nonneg hs.1, abs_of_nonneg ht] using hs.2
    exact forward t ht f d (fun s hs => hd s (h s hs)) (fun s hs => hb s (h s hs))
  · have h s (hs : s ∈ Icc 0 (-t)) : |-s| ≤ |t| := by
      simpa [abs_of_nonneg hs.1, abs_of_nonpos ht] using hs.2
    have he := forward (-t) (neg_nonneg.mpr ht) (fun s => f (-s)) (fun s => -d (-s))
      (fun s hs => by simpa [Function.comp_def] using (hd _ (h s hs)).scomp s (hasDerivAt_neg s))
      (fun s hs => by simpa using hb _ (h s hs))
    simpa [abs_of_nonpos ht] using he

private theorem solution_on_interval (v : P → P) (K : ℝ≥0) (lip : LipschitzWith K v)
    (zero : v 0 = 0) (x : P) (T : ℝ) (hT : 0 < T) :
    ∃ y : ℝ → P, y 0 = x ∧ ∀ t ∈ Ioo (-T) T, HasDerivAt y (v (y t)) t := by
  let b := ‖x‖ * Real.exp (K * T) + 1
  have hb : 0 < b := by dsimp [b]; positivity
  let p (z : P) : P := (clip b z.1, clip b z.2)
  have hp (z : P) : ‖p z‖ ≤ b := max_le (clip_norm hb.le _) (clip_norm hb.le _)
  have near (z : P) (hz : ‖z‖ ≤ b) : p z = z :=
    Prod.ext (clip_eq hb.le ((norm_fst_le _).trans hz)) (clip_eq hb.le ((norm_snd_le _).trans hz))
  have plip : LipschitzWith 1 p := LipschitzWith.mk_one fun z w =>
    max_le_max ((clip_lipschitz b).dist_le_mul z.1 w.1 |>.trans_eq (one_mul _))
      ((clip_lipschitz b).dist_le_mul z.2 w.2 |>.trans_eq (one_mul _))
  have vlip : LipschitzWith K (v ∘ p) := by simpa using lip.comp plip
  have vn (z : P) : ‖v z‖ ≤ K * ‖z‖ := by simpa [zero] using lip.dist_le_mul z 0
  have pn (z : P) : ‖p z‖ ≤ ‖z‖ := by
    simpa [near 0 (by simpa using hb.le)] using plip.dist_le_mul z 0
  let L : ℝ≥0 := ⟨K * b, mul_nonneg K.2 hb.le⟩
  let τ : Icc (-T) T := ⟨0, by constructor <;> linarith⟩
  have pic : IsPicardLindelof (fun _ => v ∘ p) τ x (L * T.toNNReal) 0 L K := by
    refine ⟨fun _ _ => vlip.lipschitzOnWith, fun _ _ => continuousOn_const,
      fun _ _ z _ => (vn _).trans (mul_le_mul_of_nonneg_left (hp z) K.2), ?_⟩
    simp [τ, Real.toNNReal_of_nonneg hT.le]
  obtain ⟨y, hy, hdy⟩ := pic.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  have der (t : ℝ) (ht : t ∈ Ioo (-T) T) : HasDerivAt y (v (p (y t))) t :=
    (hdy t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  refine ⟨y, hy, fun t ht => ?_⟩
  have habs : |t| < T := abs_lt.mpr ht
  have he := symmetric_bound (t := t) (K := K) (ε := 0)
    (fun s hs => der s (abs_lt.mp (hs.trans_lt habs)))
    (fun s _ => by simpa using (vn (p (y s))).trans (mul_le_mul_of_nonneg_left (pn _) K.2))
  rw [gronwallBound_ε0, show y 0 = x from hy] at he
  have hbound : ‖y t‖ ≤ b := by
    apply he.trans
    calc ‖x‖ * Real.exp (K * |t|) ≤ ‖x‖ * Real.exp (K * T) := by gcongr
         _ ≤ _ := by dsimp [b]; linarith
  simpa [near _ hbound] using der t ht

private theorem global_trajectory (v : P → P) (K : ℝ≥0) (lip : LipschitzWith K v)
    (zero : v 0 = 0) (x : P) :
    ∃ y : ℝ → P, y 0 = x ∧ ∀ t, HasDerivAt y (v (y t)) t := by
  have h (r : ℝ) := solution_on_interval v K lip zero x (|r| + 1) (by positivity)
  choose y init der using h
  let I (r : ℝ) := Ioo (-(|r| + 1)) (|r| + 1)
  have mem (r : ℝ) : r ∈ I r := abs_lt.mp (by linarith : |r| < |r| + 1)
  have agree (r s t : ℝ) (hr : t ∈ I r) (hs : t ∈ I s) : y r t = y s t := by
    let a := min (|r| + 1) (|s| + 1)
    have pos : 0 < a := lt_min (by positivity) (by positivity)
    have sub₁ : Ioo (-a) a ⊆ I r := Ioo_subset_Ioo (neg_le_neg (min_le_left ..)) (min_le_left ..)
    have sub₂ : Ioo (-a) a ⊆ I s := Ioo_subset_Ioo (neg_le_neg (min_le_right ..)) (min_le_right ..)
    exact ODE_solution_unique_of_mem_Ioo (s := fun _ => univ)
      (fun _ _ => lip.lipschitzOnWith) (show 0 ∈ Ioo (-a) a from ⟨neg_lt_zero.mpr pos, pos⟩)
      (fun z hz => ⟨der r z (sub₁ hz), trivial⟩) (fun z hz => ⟨der s z (sub₂ hz), trivial⟩)
      ((init r).trans (init s).symm) (abs_lt.mp (lt_min (abs_lt.mpr hr) (abs_lt.mpr hs)))
  refine ⟨fun t => y t t, init 0, fun t => ?_⟩
  apply (der t t (mem t)).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds (mem t)] with z hz
  exact agree z t z (mem z) hz

set_option maxHeartbeats 1000000 in
private theorem global_flow (v : P → P) (K : ℝ≥0) (lip : LipschitzWith K v) (zero : v 0 = 0) :
    ∃ Φ : Flow ℝ P, ∀ x t, HasDerivAt (Φ · x) (v (Φ t x)) t := by
  choose y init der using global_trajectory v K lip zero
  have law (a b : ℝ) (x : P) : y x (a + b) = y (y x b) a := by
    have he := ODE_solution_unique_univ (s := fun _ => univ) (v := fun _ => v)
      (t₀ := 0) (f := fun s => y x (s + b)) (g := y (y x b))
      (fun _ => lip.lipschitzOnWith)
      (fun t => ⟨by simpa [Function.comp_def] using (der x (t + b)).scomp t ((hasDerivAt_id t).add_const b), trivial⟩)
      (fun t => ⟨der _ t, trivial⟩) (by simp [init])
    exact congrFun he a
  have distLE (x z : P) (t : ℝ) :
      dist (y x t) (y z t) ≤ Real.exp (K * |t|) * dist x z := by
    have he := symmetric_bound (f := fun t => y x t - y z t) (K := K) (ε := 0)
      (fun s _ => (der x s).sub (der z s))
      (fun s _ => by simpa [dist_eq_norm] using lip.dist_le_mul (y x s) (y z s)) (t := t)
    simpa [dist_eq_norm, init, gronwallBound_ε0, mul_comm] using he
  refine ⟨⟨fun t x => y x t, ?_, law, init⟩, der⟩
  apply continuous_iff_continuousAt.mpr
  rintro ⟨t, x⟩
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  have hc : Continuous (fun z : ℝ × P => Real.exp (K * |z.1|) * dist z.2 x +
      dist (y x z.1) (y x t)) := by
    have cy : Continuous (y x) := continuous_iff_continuousAt.mpr fun s => (der x s).continuousAt
    fun_prop
  change Tendsto (fun z : ℝ × P => dist (y z.2 z.1) (y x t)) (𝓝 (t, x)) (𝓝 0)
  apply squeeze_zero (fun _ => dist_nonneg) (fun z : ℝ × P =>
    (dist_triangle (y z.2 z.1) (y x z.1) (y x t)).trans
      (add_le_add_left (distLE _ _ _) _))
  simpa using hc.continuousAt (x := (t, x)) |>.tendsto

private def growthFactor (K : ℝ≥0) : ℝ≥0 :=
  ⟨Real.exp K / K * (Real.exp K - 1), by
    apply mul_nonneg (by positivity)
    exact sub_nonneg.mpr (Real.one_le_exp K.2)⟩

private theorem cutoff_flow_estimates (A : P →L[ℝ] P) (Ψ : Flow ℝ P)
    (lin : ∀ x t, HasDerivAt (Ψ · x) (A (Ψ t x)) t)
    (g : P →ᵇ P) {k K : ℝ≥0} (hg : LipschitzWith k g) (hK : 0 < K)
    (ha : ‖A‖ ≤ K) (hv : LipschitzWith K (fun x => A x + g x))
    (Φ : Flow ℝ P) (sol : ∀ x t, HasDerivAt (Φ · x) (A (Φ t x) + g (Φ t x)) t) :
    (∀ t, ∃ C : ℝ, ∀ x, ‖Φ t x - Ψ t x‖ ≤ C) ∧
    LipschitzWith (k * growthFactor K) (fun x => Φ 1 x - Ψ 1 x) := by
  have operator (z : P) : ‖A z‖ ≤ K * ‖z‖ := (A.le_opNorm z).trans
    (mul_le_mul_of_nonneg_right ha (norm_nonneg z))
  constructor
  · intro t
    refine ⟨gronwallBound 0 K ‖g‖ |t|, fun x => ?_⟩
    have he := symmetric_bound (f := fun s => Φ s x - Ψ s x) (K := K) (ε := ‖g‖) (t := t)
      (fun s _ => (sol x s).sub (lin x s)) (fun s _ => by
        rw [add_sub_right_comm, ← map_sub]
        exact norm_add_le_of_le (operator _) (g.norm_coe_le_norm _))
    simpa using he
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    have bound (s : ℝ) (hs : |s| ≤ 1) : dist (Φ s x) (Φ s y) ≤ Real.exp K * dist x y := by
      have he := symmetric_bound (f := fun s => Φ s x - Φ s y) (t := s) (K := K) (ε := 0)
        (fun t _ => (sol x t).sub (sol y t)) (fun t _ => by
          simpa only [add_zero, ← dist_eq_norm] using hv.dist_le_mul (Φ t x) (Φ t y))
      rw [gronwallBound_ε0, Flow.map_zero_apply, Flow.map_zero_apply, ← dist_eq_norm,
        ← dist_eq_norm, mul_comm] at he
      exact he.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by
        simpa using mul_le_mul_of_nonneg_left hs K.2)) dist_nonneg)
    let d (s : ℝ) := (Φ s x - Ψ s x) - (Φ s y - Ψ s y)
    have hd (s : ℝ) : HasDerivAt d (A (d s) + (g (Φ s x) - g (Φ s y))) s := by
      convert ((sol x s).sub (lin x s)).sub ((sol y s).sub (lin y s)) using 1
      dsimp [d]; simp only [map_sub]; abel
    have he := symmetric_bound (t := 1) (K := K) (ε := k * (Real.exp K * dist x y))
      (fun s _ => hd s) (fun s hs => norm_add_le_of_le (operator _) (by
        rw [← dist_eq_norm]
        exact (hg.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left (bound s (by simpa using hs)) k.2)))
    have h₀ : d 0 = 0 := by simp [d]
    rw [h₀, norm_zero, gronwallBound_of_K_ne_0 (NNReal.coe_ne_zero.mpr hK.ne'), abs_one] at he
    change ‖d 1‖ ≤ (k : ℝ) * _ * dist x y
    calc ‖d 1‖ ≤ _ := he
         _ = _ := by simp [growthFactor]; ring

private theorem extended_flow (v : P → P) (A : P →L[ℝ] P) (Ψ : Flow ℝ P)
    (lin : ∀ x t, HasDerivAt (Ψ · x) (A (Ψ t x)) t)
    (linear : ∀ t, ∃ R : P →L[ℝ] P, ∀ x, Ψ t x = R x)
    (S : (m → ℝ) ≃L[ℝ] (m → ℝ)) (U : (n → ℝ) ≃L[ℝ] (n → ℝ))
    (one : ∀ x, Ψ 1 x = S.prodCongr U x) (q : ℝ≥0) (hq : q < 1)
    (hs : ‖S.toContinuousLinearMap‖ ≤ q) (hu : ‖U.symm.toContinuousLinearMap‖ ≤ q)
    (zero : v 0 = 0) (smooth : ContDiffAt ℝ 1 v 0) (deriv : HasFDerivAt v A 0) :
    ∃ (Φ : Flow ℝ P) (h : P ≃ₜ P) (N : Set P) (w : P → P) (K : ℝ≥0),
      Conjugates Φ Ψ h ∧ IsOpen N ∧ 0 ∈ N ∧ EqOn v w N ∧ LipschitzWith K w ∧
      (∀ x t, HasDerivAt (Φ · x) (w (Φ t x)) t) := by
  let K := ‖A‖₊ + 1
  let C := growthFactor K
  have hp : 0 < C + 1 := by positivity
  obtain ⟨k, hk, hk'⟩ := exists_between (lt_min zero_lt_one (div_pos (tsub_pos_of_lt hq) hp))
  have hsmall : q + k * C < 1 := by
    apply lt_tsub_iff_left.mp
    exact (mul_le_mul_of_nonneg_left (le_self_add : C ≤ C + 1) k.2).trans_lt
      ((lt_div_iff₀ hp).mp (lt_min_iff.mp hk').2)
  obtain ⟨s, hsn, happ⟩ := (smooth.hasStrictFDerivAt deriv one_ne_zero).approximates_deriv_on_nhds
    (Or.inr hk)
  obtain ⟨g, hg, agree⟩ := bounded_cutoff hsn happ.lipschitzOnWith
  let w (x : P) := A x + g x
  have near : v =ᶠ[𝓝 0] w := by
    filter_upwards [agree] with x hx
    change v x - A x = g x at hx
    change v x = A x + g x
    rw [← hx]; abel
  have lip : LipschitzWith K w := by
    exact (A.lipschitzWith.add hg).weaken (add_le_add_right (lt_min_iff.mp hk').1.le _)
  obtain ⟨Φ, sol⟩ := global_flow w K lip (near.self_of_nhds.symm.trans zero)
  obtain ⟨bd, small⟩ := cutoff_flow_estimates A Ψ lin g hg (by dsimp [K]; positivity)
    (show ‖A‖ ≤ (K : ℝ) by dsimp [K]; simp) lip Φ sol
  obtain ⟨M, hM⟩ := bd 1
  let f := ofNormedAddCommGroup (fun x => Φ 1 x - Ψ 1 x) small.continuous M hM
  choose R hR using linear
  obtain ⟨h, hc, _⟩ := flow_conjugacy S U Φ Ψ R hR one f (fun x => by
    change Φ 1 x = S.prodCongr U x + (Φ 1 x - Ψ 1 x)
    rw [← one]; abel) (fun t _ => bd t) q (k * C) hs hu small hsmall
  obtain ⟨N, hNs, hN, h0⟩ := mem_nhds_iff.mp near
  exact ⟨Φ, h, N, w, K, hc, hN, h0, fun x hx => hNs hx, lip, sol⟩

private def matrixTimeEquiv {i : Type*} [Fintype i] [DecidableEq i] (A : Matrix i i ℝ) (t : ℝ) :
    (i → ℝ) ≃L[ℝ] (i → ℝ) :=
  { (matrixFlow A).toHomeomorph t with
    map_add' := Matrix.mulVec_add _
    map_smul' := fun c x => Matrix.mulVec_smul _ c x }

/-- The derivative of the vector field in invariant stable and unstable coordinates. -/
def splitGenerator (A : Matrix m m ℝ) (B : Matrix n n ℝ) : P →L[ℝ] P :=
  A.mulVecLin.toContinuousLinearMap.prodMap B.mulVecLin.toContinuousLinearMap

/-- Local Hartman–Grobman at the origin of a continuously differentiable vector field
with an exponentially hyperbolic splitting. The conjugacy sends every solution segment
in the neighborhood to the linear solution with the same time parameter. Conversely,
the inverse image of each linear trajectory solves the original ODE while in the neighborhood. -/
theorem local_flow_conjugacy [DecidableEq m] [DecidableEq n]
    (A : Matrix m m ℝ) (B : Matrix n n ℝ) (a : HyperbolicSplitting A B)
    (v : P → P) (zero : v 0 = 0) (smooth : ContDiffAt ℝ 1 v 0)
    (deriv : HasFDerivAt v (splitGenerator A B) 0) :
    let Ψ := productFlow (matrixFlow A) (matrixFlow B)
    ∃ (h : P ≃ₜ P) (N : Set P), IsOpen N ∧ 0 ∈ N ∧ h 0 = 0 ∧
      (∀ (γ : ℝ → P) (l r s t : ℝ), s ∈ Ioo l r → t ∈ Ioo l r →
        (∀ b ∈ Ioo l r, γ b ∈ N ∧ HasDerivAt γ (v (γ b)) b) →
        h (γ t) = Ψ (t - s) (h (γ s))) ∧
      (∀ (x : P) (t : ℝ), h.symm (Ψ t x) ∈ N →
        HasDerivAt (fun b => h.symm (Ψ b x)) (v (h.symm (Ψ t x))) t) := by
  let Ψ := productFlow (matrixFlow A) (matrixFlow B)
  let S := matrixTimeEquiv A 1
  let U := matrixTimeEquiv B 1
  let q : ℝ≥0 := ⟨Real.exp (-a.rate), (Real.exp_pos _).le⟩
  have hq : q < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr a.rate_pos)
  have hs : ‖S.toContinuousLinearMap‖ ≤ q := by
    apply S.toContinuousLinearMap.opNorm_le_bound q.2
    intro x
    change ‖matrixFlow A 1 x‖ ≤ Real.exp (-a.rate) * ‖x‖
    simpa using (block_contracts a).1.2 1 zero_le_one x
  have hu : ‖U.symm.toContinuousLinearMap‖ ≤ q := by
    apply U.symm.toContinuousLinearMap.opNorm_le_bound q.2
    intro x
    change ‖matrixFlow B (-1) x‖ ≤ Real.exp (-a.rate) * ‖x‖
    simpa using (block_contracts a).2.2 1 zero_le_one x
  have lin (x : P) (t : ℝ) : HasDerivAt (Ψ · x) (splitGenerator A B (Ψ t x)) t :=
    (Chemlib.Dynamics.LinearSystems.trajectory_hasDerivAt A x.1 t).prodMk (Chemlib.Dynamics.LinearSystems.trajectory_hasDerivAt B x.2 t)
  obtain ⟨Φ, h, N, w, K, hc, hN, h₀, agree, lip, sol⟩ := extended_flow v (splitGenerator A B) Ψ
    lin (fun t => ⟨((matrixTimeEquiv A t).prodCongr (matrixTimeEquiv B t)).toContinuousLinearMap,
      fun _ => rfl⟩) S U (fun _ => rfl) q hq hs hu zero smooth deriv
  have origin : ∀ t, Φ t 0 = 0 := by
    have hw : w 0 = 0 := (agree h₀).symm.trans zero
    have he := ODE_solution_unique_univ (s := fun _ => univ) (v := fun _ => w)
      (f := (Φ · 0)) (g := fun _ => 0) (t₀ := 0) (fun _ => lip.lipschitzOnWith)
      (fun t => ⟨sol 0 t, trivial⟩) (fun t => ⟨by simpa only [hw] using hasDerivAt_const t (0 : P), trivial⟩)
      (Φ.map_zero_apply 0)
    exact congrFun he
  have hfixed : S.prodCongr U (h 0) = h 0 := by
    change Ψ 1 (h 0) = h 0
    rw [← hc, origin]
  have uf : U (h 0).2 = (h 0).2 := congrArg Prod.snd hfixed
  have invf : U.symm (h 0).2 = (h 0).2 := (congrArg U.symm uf).symm.trans (U.symm_apply_apply _)
  refine ⟨h, N, hN, h₀, Prod.ext (unique_zero hq S hs (congrArg Prod.fst hfixed))
    (unique_zero hq U.symm hu invf), ?_, ?_⟩
  · intro γ l r s t hsl htl seg
    have d (b : ℝ) : HasDerivAt (fun b => Φ (b - s) (γ s)) (w (Φ (b - s) (γ s))) b := by
      simpa [Function.comp_def] using (sol (γ s) (b - s)).scomp b ((hasDerivAt_id b).sub_const s)
    have he := ODE_solution_unique_of_mem_Ioo (v := fun _ => w) (s := fun _ => univ)
      (fun _ _ => lip.lipschitzOnWith) hsl (f := γ) (g := fun b => Φ (b - s) (γ s))
      (fun b hb => ⟨(agree (seg b hb).1) ▸ (seg b hb).2, trivial⟩)
      (fun b _ => ⟨d b, trivial⟩) (by simp) htl
    exact (congrArg h he).trans (hc _ _)
  · intro x t ht
    have he (b : ℝ) : h.symm (Ψ b x) = Φ b (h.symm x) := hc.symm b x
    change h.symm (Ψ t x) ∈ N at ht
    change HasDerivAt (fun b => h.symm (Ψ b x)) (v (h.symm (Ψ t x))) t
    simp_rw [he] at ht ⊢
    rw [agree ht]
    exact sol _ _

end Local

end

end FormalChem.Dynamics.HartmanGrobman
