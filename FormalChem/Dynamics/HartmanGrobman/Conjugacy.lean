module

public import Chemlib.Dynamics.LinearSystems
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Dynamics.OmegaLimit
public import Mathlib.Analysis.Normed.Group.CocompactMap
public import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-!
# Time-preserving conjugacies for contractions and bounded perturbations

## Physical Scope
- Quantities use the units and types declared by this module.
- Positivity and regularity hypotheses mark its admissible regime.
- Equations follow the stated coordinates and constitutive conventions.
- Results cover the finite or asymptotic regime in their hypotheses.
- Behavior outside those hypotheses is not inferred by these results.
-/

@[expose] public section

namespace FormalChem.Dynamics.HartmanGrobman

noncomputable section

open Set Filter Function
open scoped Topology

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- A conjugacy uses the same real time parameter on both sides. -/
def Conjugates (Φ : Flow ℝ X) (Ψ : Flow ℝ Y) (h : X ≃ₜ Y) : Prop :=
  ∀ t x, h (Φ t x) = Ψ t (h x)

variable {Φ : Flow ℝ X} {Ψ : Flow ℝ Y} {Θ : Flow ℝ Z} {h : X ≃ₜ Y}

/-- Conjugacy is symmetric. -/
theorem Conjugates.symm (hc : Conjugates Φ Ψ h) : Conjugates Ψ Φ h.symm := by
  intro t y
  apply h.injective
  simp [hc t]

/-- Conjugacies compose. -/
theorem Conjugates.trans {k : Y ≃ₜ Z} (hc : Conjugates Φ Ψ h) (hd : Conjugates Ψ Θ k) :
    Conjugates Φ Θ (h.trans k) := fun t x => (congrArg k (hc t x)).trans (hd t (h x))

/-- This covers full, forward and backward orbits by choosing the time set. -/
theorem Conjugates.image_orbit (hc : Conjugates Φ Ψ h) (I : Set ℝ) (x : X) :
    h '' ((fun t => Φ t x) '' I) = (fun t => Ψ t (h x)) '' I := by
  simp only [image_image, hc _ _]

/-- Conjugacy preserves and reflects equilibria. -/
theorem Conjugates.equilibrium_iff (hc : Conjugates Φ Ψ h) (x : X) :
    (∀ t, Φ t x = x) ↔ ∀ t, Ψ t (h x) = h x := by
  simp only [← hc _ _, h.injective.eq_iff]

/-- Each return time is preserved in both directions. -/
theorem Conjugates.returnTime_iff (hc : Conjugates Φ Ψ h) (x : X) (t : ℝ) :
    Φ t x = x ↔ Ψ t (h x) = h x := by rw [← hc, h.injective.eq_iff]

/-- Conjugacy preserves and reflects least periods. -/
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
    exact ⟨h.symm y, mapsTo_omegaLimit (h '' s) hs hc.symm h.symm.continuous hy,
        h.apply_symm_apply y⟩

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
  /-- Common exponential rate of forward and backward contraction. -/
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
  · rw [← hn (-t) (neg_nonneg.mpr ht), ← φ.map_add, add_neg_cancel, φ.map_zero_apply,
      hn (-t) (neg_nonneg.mpr ht)]

omit [NormedSpace ℝ E] in
private theorem norm_orbit_strictAnti (c : Contracts φ α) {x : E} (hx : x ≠ 0) :
    StrictAnti (fun t => ‖φ t x‖) := by
  intro a b hab
  have ha : φ a x ≠ 0 := by
    intro h
    have := congrArg (φ (-a)) h
    simp only [← φ.map_add, neg_add_cancel, Flow.map_zero, id_eq, flow_zero c] at this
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
    have ht := (norm_orbit_strictAnti c (radial_ne_zero c hy)).injective
        (hx'.trans (hnorm y hy).symm)
    have hr : ‖x‖ = ‖y‖ := (Real.log_injOn_pos (norm_pos_iff.mpr hx) (norm_pos_iff.mpr hy) ht)
    have hd := congrArg (φ (Real.log ‖y‖)) h
    simp only [radial, ht, ← φ.map_add, add_neg_cancel, Flow.map_zero, id_eq] at hd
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
    filter_upwards [(continuous_norm.continuousAt (x := (0 : E))).tendsto.eventually_lt_const
        (by simp : ‖(0 : E)‖ < 1)]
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
    normalize_smul_of_pos (Real.exp_pos _), Real.log_mul (Real.exp_ne_zero _)
        (norm_ne_zero_iff.mpr hx),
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
    exact mul_le_mul_of_nonneg_left (dist_coe_le_dist _) k.val_nonneg
  have h₁ (z : P) : dist (S (u z).1) (S (v z).1) ≤ q * D :=
    (S.toContinuousLinearMap.dist_le_opNorm _ _).trans
      (mul_le_mul hs ((le_max_left _ _).trans (show dist (u z) (v z) ≤ D from dist_coe_le_dist z))
        dist_nonneg q.val_nonneg)
  have h₂ (z : P) : dist (forcing f g u z).1 (forcing f g v z).1 ≤ k * D :=
    (le_max_left _ _).trans (hd z)
  have h₃ : dist ((u (T x)).2 - (forcing f g u x).2) ((v (T x)).2 - (forcing f g v x).2)
      ≤ D + k * D := by
    rw [sub_eq_add_neg, sub_eq_add_neg]
    apply (dist_add_add_le _ _ _ _).trans
    rw [dist_neg_neg]
    exact add_le_add ((le_max_right _ _).trans
      (show dist (u (T x)) (v (T x)) ≤ D from dist_coe_le_dist (T x)))
      ((le_max_right _ _).trans (hd x))
  change max _ _ ≤ ((q + k : ℝ≥0) : ℝ) * D
  rw [NNReal.coe_add, add_mul]
  refine max_le ((dist_add_add_le _ _ _ _).trans (add_le_add (h₁ _) (h₂ _))) ?_
  apply (U.symm.toContinuousLinearMap.dist_le_opNorm _ _).trans
  apply (mul_le_mul hu h₃ dist_nonneg q.val_nonneg).trans
  rw [mul_add]
  have hq : (q : ℝ) ≤ 1 := by exact_mod_cast (le_self_add.trans hsmall.le : q ≤ 1)
  exact add_le_add_right (mul_le_of_le_one_left (mul_nonneg k.val_nonneg (dist_nonneg (x := u)
      (y := v))) hq) _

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
    exact mul_nonneg k.val_nonneg dist_nonneg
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
    exact mul_nonneg k.val_nonneg dist_nonneg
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

end

end FormalChem.Dynamics.HartmanGrobman
