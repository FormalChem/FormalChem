import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.FDeriv.Partial
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Logic.Relation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import FormalChem.Thermodynamics.ClausiusInequality

/-!
# Carathéodory integrability: entropy and absolute temperature

This file formalises the Carathéodory route to the second law. A thermodynamic
system is a smooth manifold of states (here `ℝ²` or `ℝ³`) carrying the Pfaffian
heat one-form `ω = δQ`. An *adiabatic curve* is a piecewise smooth path along
which no heat is exchanged, `ω(γ)(γ') = 0`. A state `q` is *adiabatically
reachable* from `p` inside an open set `V` when a finite chain of adiabatic legs
staying in `V` joins them. Carathéodory's inaccessibility postulate is kept as an
explicit predicate `CaratheodoryInaccessible ω p`.

Main results.
* `inaccessible_of_integratingFactor` — an integrating factor `ω = T · dS`
  (`T ≠ 0`) with `dS p ≠ 0` forces every neighbourhood of `p` to contain
  adiabatically inaccessible states (entropy is conserved along adiabatic
  curves, by the fundamental theorem of calculus).
* `reachable_nhds_of_obstruction_ne_zero` / `frobeniusObstruction_eq_zero_of_inaccessible` —
  for a C¹ one-form in three dimensions a nonzero obstruction gives local
  accessibility inside every neighbourhood, hence inaccessibility forces Ω = 0.
* `darboux_reachable` / `darboux_not_inaccessible` — the contact (Darboux) form
  `dz - y dx` is globally adiabatically connected by an explicit six-leg
  horizontal path, so it is *not* Carathéodory inaccessible, matching its
  non-vanishing Frobenius obstruction `darboux_obstruction : Ω = 1`.
* `idealGas_integratingFactor` — the ideal gas heat form
  `δQ = C_V dT + (nRT/V) dV` has integrating denominator `T` and entropy
  `S = C_V log T + nR log V`.
* `integratingFactor_reparam` — the temperatures of two descriptions are related under a
  reparametrisation `S₂ = φ(S₁)`: then `T₂ · φ'(S₁) = T₁`.
* `composite_obstruction` / `composite_integrable_iff` /
  `composite_separated_integrable` — for a composite system in thermal
  equilibrium the Frobenius obstruction is `T₂ ∂_θ T₁ - T₁ ∂_θ T₂`, which
  vanishes exactly when the `θ`-derivative of `T₁/T₂` vanishes at a nonzero denominator.
* `composite_entropy_affine_unique` — positive universal temperatures differ by a
  constant scale and additive entropies by the reciprocal scale and an offset.
* `clausius_reversible_cycle_zero` — exactness `dS = δQ_rev/T` makes the cyclic
  integral `∮ δQ_rev/T` vanish, linking to
  `FormalChem.Thermodynamics.ClausiusInequality`.

Reference: C. Carathéodory, *Untersuchungen über die Grundlagen der
Thermodynamik*, Math. Ann. 67 (1909), 355–386.
-/

namespace FormalChem.Thermodynamics.CaratheodoryIntegrability

open scoped Topology

noncomputable section

/-! ## Pfaffian one-forms, adiabatic curves, reachability and inaccessibility -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A differential `1`-form (field of covectors) on a normed space. -/
abbrev OneForm (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := E → (E →L[ℝ] ℝ)

/-- A single C¹ adiabatic leg from `p` to `q` staying inside `V`: a curve with
`γ 0 = p`, `γ 1 = q`, range in `V`, and `ω(γ t)(γ' t) = 0` on `[0,1]`. -/
def AdiabaticLeg (ω : OneForm E) (V : Set E) (p q : E) : Prop :=
  ∃ γ : ℝ → E, γ 0 = p ∧ γ 1 = q ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ V) ∧
    ContinuousOn (deriv γ) (Set.Icc 0 1) ∧
    ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ v : E, HasDerivAt γ v t ∧ ω (γ t) v = 0

/-- Adiabatic reachability inside `V`: the reflexive-transitive closure of adiabatic
legs. A piecewise-`C¹` adiabatic curve is exactly a finite chain of C¹ legs. -/
def AdiabaticReachable (ω : OneForm E) (V : Set E) : E → E → Prop :=
  Relation.ReflTransGen (AdiabaticLeg ω V)

/-- Carathéodory's local adiabatic inaccessibility: every open neighbourhood `V` of
`p` contains a state `q` unreachable from `p` by adiabatic curves staying in `V`.
This is an explicit hypothesis. -/
def CaratheodoryInaccessible (ω : OneForm E) (p : E) : Prop :=
  ∀ V : Set E, IsOpen V → p ∈ V → ∃ q ∈ V, ¬ AdiabaticReachable ω V p q

/-- On an open state domain, the temperature is nonzero and the heat form is
the temperature times the differential of the entropy. -/
def HasIntegratingFactor (ω : OneForm E) (T S : E → ℝ) (U : Set E := Set.univ) : Prop :=
  (∀ x ∈ U, T x ≠ 0) ∧ (∀ x ∈ U, DifferentiableAt ℝ S x) ∧
    ∀ x ∈ U, ω x = T x • fderiv ℝ S x

theorem hasIntegratingFactor_univ_iff {ω : OneForm E} {T S : E → ℝ} :
    HasIntegratingFactor ω T S ↔
      (∀ x, T x ≠ 0) ∧ Differentiable ℝ S ∧ ∀ x, ω x = T x • fderiv ℝ S x := by
  simp [HasIntegratingFactor, Differentiable]

/-! ## Forward theorem: an integrating factor conserves entropy and forbids access -/

/-- Entropy is constant along a single adiabatic leg: with `ω = T · dS` and `T ≠ 0`,
the heat condition `ω(γ)(γ') = 0` forces `dS(γ)(γ') = 0`, so `S ∘ γ` has zero
derivative and the fundamental theorem of calculus gives `S p = S q`. -/
theorem entropy_const_of_leg {ω : OneForm E} {T S : E → ℝ}
    (hIF : HasIntegratingFactor ω T S) {V : Set E} {p q : E}
    (h : AdiabaticLeg ω V p q) : S p = S q := by
  obtain ⟨hT, hS, hform⟩ := hasIntegratingFactor_univ_iff.mp hIF
  obtain ⟨γ, hγ0, hγ1, _, _, hadia⟩ := h
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun s => S (γ s)) 0 t := by
    intro t ht
    rw [Set.uIcc_of_le (zero_le_one)] at ht
    obtain ⟨v, hv, hωv⟩ := hadia t ht
    have hcomp : HasDerivAt (fun s => S (γ s)) (fderiv ℝ S (γ t) v) t :=
      (hS (γ t)).hasFDerivAt.comp_hasDerivAt t hv
    have hz : fderiv ℝ S (γ t) v = 0 := by
      have hval := hform (γ t)
      rw [hval] at hωv
      have hωv' : T (γ t) * fderiv ℝ S (γ t) v = 0 := by simpa using hωv
      exact (mul_eq_zero.mp hωv').resolve_left (hT (γ t))
    rwa [hz] at hcomp
  have hint : IntervalIntegrable (fun _ : ℝ => (0 : ℝ)) MeasureTheory.volume 0 1 :=
    intervalIntegrable_const
  have hmain := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  simp only [intervalIntegral.integral_zero] at hmain
  rw [hγ0, hγ1] at hmain
  linarith

/-- Entropy is constant along any adiabatic reachability chain. -/
theorem entropy_const_of_reachable {ω : OneForm E} {T S : E → ℝ}
    (hIF : HasIntegratingFactor ω T S) {V : Set E} {p q : E}
    (h : AdiabaticReachable ω V p q) : S p = S q := by
  induction h with
  | refl => rfl
  | tail _ hleg ih => exact ih.trans (entropy_const_of_leg hIF hleg)

/-- **Carathéodory forward theorem.** If `ω` has an integrating factor `ω = T · dS`
with `T ≠ 0` and the entropy differential is nonzero at `p`, then `p` is
adiabatically inaccessible: every neighbourhood contains states of different
entropy, which no adiabatic curve can reach. -/
theorem inaccessible_of_integratingFactor {ω : OneForm E} {T S : E → ℝ} {p : E}
    (hIF : HasIntegratingFactor ω T S) (hp : fderiv ℝ S p ≠ 0) :
    CaratheodoryInaccessible ω p := by
  intro V hV hpV
  have hVnhds : V ∈ 𝓝 p := hV.mem_nhds hpV
  -- Were `S` locally constant at `p`, its differential would vanish; so some
  -- neighbouring state has different entropy.
  have hex : ∃ q ∈ V, S q ≠ S p := by
    by_contra hcon
    have hconst : S =ᶠ[𝓝 p] fun _ => S p := by
      filter_upwards [hVnhds] with x hx
      by_contra hne
      exact hcon ⟨x, hx, hne⟩
    have hfd : fderiv ℝ S p = 0 := by
      rw [Filter.EventuallyEq.fderiv_eq hconst, (hasFDerivAt_const (S p) p).fderiv]
    exact hp hfd
  obtain ⟨q, hqV, hqne⟩ := hex
  refine ⟨q, hqV, ?_⟩
  intro hreach
  exact hqne (entropy_const_of_reachable hIF hreach).symm

/-- A constant covector field with a nonzero potential: the exact form `ω = dL`,
`L` a nonzero linear functional, with integrating factor `T ≡ 1` and entropy `L`.
Every state is adiabatically inaccessible — a concrete non-vacuous witness of
`CaratheodoryInaccessible`. -/
theorem exactForm_inaccessible {L : E →L[ℝ] ℝ} (hL : L ≠ 0) (p : E) :
    CaratheodoryInaccessible (fun _ => L) p := by
  have hfd : fderiv ℝ (fun x => L x) p = L := L.hasFDerivAt.fderiv
  refine inaccessible_of_integratingFactor (T := fun _ => 1) (S := fun x => L x)
    (hasIntegratingFactor_univ_iff.mpr ⟨fun _ => one_ne_zero, L.differentiable, fun x => ?_⟩) ?_
  · rw [L.hasFDerivAt.fderiv, one_smul]
  · rw [hfd]; exact hL

/-! ## The contact (Darboux) form on `ℝ³` and the Frobenius obstruction

We work in coordinates `(x, y, z)` on `ℝ³`. The coordinate differentials are the
projection functionals. The canonical non-integrable Pfaffian form is the Darboux
contact form `ω = dz - y dx`. -/

/-- The plane `ℝ²` with coordinates `(x₁, x₂)`. -/
abbrev P2 := ℝ × ℝ
/-- Space `ℝ³` with coordinates `(x, y, z) = (x.1, x.2.1, x.2.2)`. -/
abbrev P3 := ℝ × ℝ × ℝ

/-- Coordinate differential `dx` on `ℝ³`. -/
def dX : P3 →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
/-- Coordinate differential `dy` on `ℝ³`. -/
def dY : P3 →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
/-- Coordinate differential `dz` on `ℝ³`. -/
def dZ : P3 →L[ℝ] ℝ := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))

@[simp] theorem dX_apply (v : P3) : dX v = v.1 := rfl
@[simp] theorem dY_apply (v : P3) : dY v = v.2.1 := rfl
@[simp] theorem dZ_apply (v : P3) : dZ v = v.2.2 := rfl

/-- The Darboux contact one-form `ω = dz - y dx`. -/
def darboux : OneForm P3 := fun x => dZ - x.2.1 • dX

@[simp] theorem darboux_apply (x v : P3) : darboux x v = v.2.2 - x.2.1 * v.1 := by
  simp [darboux]

/-- Coordinate basis vectors of `ℝ³`. -/
def e1 : P3 := (1, 0, 0)
def e2 : P3 := (0, 1, 0)
def e3 : P3 := (0, 0, 1)

/-- Component functions of a one-form along the three axes. -/
def C1 (ω : OneForm P3) : P3 → ℝ := fun x => ω x e1
def C2 (ω : OneForm P3) : P3 → ℝ := fun x => ω x e2
def C3 (ω : OneForm P3) : P3 → ℝ := fun x => ω x e3

/-- Axis partial derivatives of a scalar field on `ℝ³`. -/
def dxf (f : P3 → ℝ) (x : P3) : ℝ := fderiv ℝ f x e1
def dyf (f : P3 → ℝ) (x : P3) : ℝ := fderiv ℝ f x e2
def dzf (f : P3 → ℝ) (x : P3) : ℝ := fderiv ℝ f x e3

/-- The Frobenius obstruction `Ω(ω) = ω · (∇ × ω)`. For a regular Pfaffian plane field,
its vanishing is the Frobenius condition. -/
def Obstruction (ω : OneForm P3) (x : P3) : ℝ :=
  C1 ω x * (dyf (C3 ω) x - dzf (C2 ω) x)
    + C2 ω x * (dzf (C1 ω) x - dxf (C3 ω) x)
    + C3 ω x * (dxf (C2 ω) x - dyf (C1 ω) x)

/-! ## Local accessibility of a contact plane field -/

open Filter Set Metric

private theorem leg_of_param {ω : OneForm E} {V : Set E} {γ v : ℝ → E}
    {a b : ℝ} (hg : ∀ t ∈ uIcc a b, HasDerivAt γ (v t) t)
    (hc : ContinuousOn v (uIcc a b)) (hV : ∀ t ∈ uIcc a b, γ t ∈ V)
    (hh : ∀ t ∈ uIcc a b, ω (γ t) (v t) = 0) : AdiabaticLeg ω V (γ a) (γ b) := by
  let l (t : ℝ) := a + (b - a) * t
  have hl (t : ℝ) : HasDerivAt l (b - a) t := by
    simpa [l] using ((hasDerivAt_id t).const_mul (b - a)).const_add a
  have hm : MapsTo l (Icc 0 1) (uIcc a b) := by
    intro t ht
    rcases le_total a b with h | h
    · rw [uIcc_of_le h]
      exact ⟨by dsimp [l]; nlinarith [mul_nonneg (sub_nonneg.mpr h) ht.1],
        by dsimp [l]; nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr ht.2)]⟩
    · rw [uIcc_of_ge h]
      exact ⟨by dsimp [l]; nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr ht.2)],
        by dsimp [l]; nlinarith [mul_nonneg (sub_nonneg.mpr h) ht.1]⟩
  have hd (t) (ht : t ∈ Icc 0 1) :
      HasDerivAt (γ ∘ l) ((b - a) • v (l t)) t := (hg _ (hm ht)).scomp t (hl t)
  refine ⟨γ ∘ l, by simp [l], by simp [l], fun t ht => hV _ (hm ht), ?_, fun t ht =>
    ⟨_, hd t ht, by simp [hh _ (hm ht)]⟩⟩
  exact (continuousOn_const.smul (hc.comp (fun t _ => (hl t).continuousAt.continuousWithinAt) hm)).congr
    fun t ht => (hd t ht).deriv

private theorem leg_reverse {ω : OneForm E} {V : Set E} {p q : E} (h : AdiabaticLeg ω V p q) :
    AdiabaticLeg ω V q p := by
  obtain ⟨γ, rfl, rfl, hm, hc, hd⟩ := h
  apply leg_of_param (v := deriv γ)
  all_goals simp only [uIcc_of_ge (zero_le_one : (0 : ℝ) ≤ 1)]
  · intro t ht
    obtain ⟨v, hv, _⟩ := hd t ht
    rwa [hv.deriv]
  · exact hc
  · exact hm
  · intro t ht
    obtain ⟨v, hv, hh⟩ := hd t ht
    rwa [hv.deriv]

private theorem reachable_reverse {ω : OneForm E} {V : Set E} {p q : E}
    (h : AdiabaticReachable ω V p q) : AdiabaticReachable ω V q p := by
  induction h with
  | refl => exact .refl
  | tail _ hl ih => exact (Relation.ReflTransGen.single (leg_reverse hl)).trans ih

/-- Flow times and initial states for which the segment stays in the prescribed
neighbourhood. The two coordinate functionals record the planar displacement. -/
private structure Move (ω : OneForm P3) (V : Set P3) (p : P3)
    (X : P3 → P3) (i j : P3 →L[ℝ] ℝ) (a b : ℝ) where
  flow : P3 × ℝ → P3
  good : Set (P3 × ℝ)
  isOpen_good : IsOpen good
  center : (p, 0) ∈ good
  cont : ContinuousOn flow good
  init : ∀ x, (x, 0) ∈ good → flow (x, 0) = x
  ode : ∀ z ∈ good, HasDerivAt (fun t => flow (z.1, t)) (X (flow z)) z.2
  leg : ∀ z ∈ good, AdiabaticLeg ω V z.1 (flow z)
  first : ∀ z ∈ good, i (flow z) = i z.1 + a * z.2
  second : ∀ z ∈ good, j (flow z) = j z.1 + b * z.2

private theorem exists_move {ω : OneForm P3} {V : Set P3} {p : P3}
    {X : P3 → P3} (hX : ContDiffAt ℝ 1 X p) (i j : P3 →L[ℝ] ℝ) (a b : ℝ)
    (h : ∀ᶠ x in 𝓝 p, x ∈ V ∧ ω x (X x) = 0 ∧ i (X x) = a ∧ j (X x) = b) :
    Nonempty (Move ω V p X i j a b) := by
  obtain ⟨ε, he, _, r, _, _, hr, hpl⟩ := IsPicardLindelof.of_contDiffAt_one hX
  obtain ⟨F, hd, hc⟩ := (hpl 0).exists_forall_mem_closedBall_eq_hasDerivWithinAt_continuousOn
  have hdomain : closedBall p (r : ℝ) ×ˢ Icc (0 - ε) (0 + ε) ∈ 𝓝 (p, (0 : ℝ)) :=
    prod_mem_nhds (closedBall_mem_nhds _ (by exact_mod_cast hr))
      (Icc_mem_nhds (by linarith) (by linarith))
  have h0 := (hd p (mem_closedBall_self r.2)).1
  have ht : Tendsto F (𝓝 (p, 0)) (𝓝 p) := by
    have ht := (hc.continuousAt hdomain).tendsto
    change Tendsto F _ (𝓝 (F (p, 0))) at ht
    rwa [show F (p, 0) = p from h0] at ht
  have hnear : ∀ᶠ z : P3 × ℝ in 𝓝 (p, 0),
      (F z ∈ V ∧ ω (F z) (X (F z)) = 0 ∧ i (X (F z)) = a ∧ j (X (F z)) = b) ∧
      ContinuousAt X (F z) ∧ z.1 ∈ ball p r ∧ z.2 ∈ Ioo (0 - ε) (0 + ε) := by
    filter_upwards [ht.eventually h, ht.eventually ((hX.eventually (by simp)).mono fun _ hx => hx.continuousAt),
      (prod_mem_nhds (ball_mem_nhds p (by exact_mod_cast hr : 0 < (r : ℝ)))
        (Ioo_mem_nhds (by linarith : 0 - ε < 0) (by linarith : 0 < 0 + ε)) :
        ball p (r : ℝ) ×ˢ Ioo (0 - ε) (0 + ε) ∈ 𝓝 (p, 0))] with z hz hx hz' using
        ⟨hz, hx, hz'.1, hz'.2⟩
  obtain ⟨δ, hδ, H⟩ := Metric.mem_nhds_iff.mp hnear
  let U := ball (p, (0 : ℝ)) δ
  have localODE (z) (hz : z ∈ U) : HasDerivAt (fun t => F (z.1, t)) (X (F z)) z.2 := by
    obtain ⟨_, _, hx, ht'⟩ := H hz
    exact ((hd z.1 (ball_subset_closedBall hx)).2 _ (Ioo_subset_Icc_self ht')).hasDerivAt
      (Icc_mem_nhds ht'.1 ht'.2)
  have init (x) (hx : (x, (0 : ℝ)) ∈ U) : F (x, 0) = x :=
    (hd x (ball_subset_closedBall (H hx).2.2.1)).1
  have seg (z : P3 × ℝ) (hz : z ∈ U) {t : ℝ} (ht' : t ∈ uIcc 0 z.2) : (z.1, t) ∈ U := by
    rw [mem_ball, Prod.dist_eq, max_lt_iff] at hz ⊢
    refine ⟨hz.1, lt_of_le_of_lt ?_ hz.2⟩
    rcases le_total 0 z.2 with h | h
    · rw [uIcc_of_le h] at ht'
      simpa [Real.dist_eq, abs_of_nonneg ht'.1, abs_of_nonneg h] using ht'.2
    · rw [uIcc_of_ge h] at ht'
      simpa [Real.dist_eq, abs_of_nonpos ht'.2, abs_of_nonpos h] using ht'.1
  have cF (z) (hz : z ∈ U) : ContinuousAt F z :=
    hc.continuousAt (prod_mem_nhds (closedBall_mem_nhds_of_mem (H hz).2.2.1)
      (Icc_mem_nhds (H hz).2.2.2.1 (H hz).2.2.2.2))
  have coord (k : P3 →L[ℝ] ℝ) (d : ℝ) (hk : ∀ z ∈ U, k (X (F z)) = d)
      (z : P3 × ℝ) (hz : z ∈ U) : k (F z) = k z.1 + d * z.2 := by
    have hs (t) (ht' : t ∈ uIcc 0 z.2) : HasDerivAt (fun s => k (F (z.1, s))) d t := by
      rw [← hk _ (seg z hz ht')]
      exact k.hasFDerivAt.comp_hasDerivAt t (localODE (z.1, t) (seg z hz ht'))
    have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt hs intervalIntegrable_const
    rw [init _ (seg z hz left_mem_uIcc)] at hi
    simp at hi
    linarith
  refine ⟨⟨F, U, isOpen_ball, mem_ball_self hδ, fun z hz => (cF z hz).continuousWithinAt,
    init, localODE, ?_, coord i a (fun z hz => (H hz).1.2.2.1),
    coord j b (fun z hz => (H hz).1.2.2.2)⟩⟩
  intro z hz
  rw [← init _ (seg z hz left_mem_uIcc)]
  exact leg_of_param (γ := fun t => F (z.1, t)) (v := fun t => X (F (z.1, t)))
    (fun t ht' => localODE _ (seg z hz ht'))
    (fun t ht' => ((H (seg z hz ht')).2.1.comp (f := fun s => F (z.1, s)) (localODE _ (seg z hz ht')).continuousAt).continuousWithinAt)
    (fun t ht' => (H (seg z hz ht')).1.1) (fun t ht' => (H (seg z hz ht')).1.2.1)

/-- If the two orders agree on a rectangle, their common parametrization has
the two vector fields as partial derivatives. Schwarz symmetry forces the
bracket to vanish at its centre. -/
private theorem bracket_eq_of_chart (f : ℝ → ℝ → P3) (X Y : P3 → P3)
    (hX : DifferentiableAt ℝ X (f 0 0)) (hY : DifferentiableAt ℝ Y (f 0 0))
    (hc : ∀ᶠ z : P2 in 𝓝 0, ContinuousAt (fun u : P2 => f u.1 u.2) z)
    (hxc : ∀ᶠ z : P2 in 𝓝 0, ContinuousAt X (f z.1 z.2))
    (hyc : ∀ᶠ z : P2 in 𝓝 0, ContinuousAt Y (f z.1 z.2))
    (hx : ∀ᶠ z : P2 in 𝓝 0, HasDerivAt (f · z.2) (X (f z.1 z.2)) z.1)
    (hy : ∀ᶠ z : P2 in 𝓝 0, HasDerivAt (f z.1 ·) (Y (f z.1 z.2)) z.2) :
    fderiv ℝ Y (f 0 0) (X (f 0 0)) = fderiv ℝ X (f 0 0) (Y (f 0 0)) := by
  let F (u : P2) := f u.1 u.2
  let A := ContinuousLinearMap.smulRightL ℝ P2 P3 (ContinuousLinearMap.fst ℝ ℝ ℝ)
  let B := ContinuousLinearMap.smulRightL ℝ P2 P3 (ContinuousLinearMap.snd ℝ ℝ ℝ)
  let D (z : P2) := A (X (F z)) + B (Y (F z))
  have hd : ∀ᶠ z in 𝓝 (0 : P2), HasFDerivAt F (D z) z := by
    filter_upwards [hc, hxc, hyc, eventually_eventually_nhds.mpr hx,
      eventually_eventually_nhds.mpr hy] with z hfc hXc hYc hxd hyd
    let L := ContinuousLinearMap.smulRightL ℝ ℝ P3 (ContinuousLinearMap.id ℝ ℝ)
    change ContinuousAt X (F z) at hXc
    change ContinuousAt Y (F z) at hYc
    have h := hasStrictFDerivAt_uncurry_coprod (f := f)
      (f₁ := fun x y => L (X (f x y))) (f₂ := fun x y => L (Y (f x y)))
      (hxd.mono fun _ h => h.hasFDerivAt) (hyd.mono fun _ h => h.hasFDerivAt)
      (L.continuous.continuousAt.comp (hXc.comp hfc)) (L.continuous.continuousAt.comp (hYc.comp hfc))
    exact h.hasFDerivAt
  have hF := hd.self_of_nhds
  change DifferentiableAt ℝ X (F 0) at hX
  change DifferentiableAt ℝ Y (F 0) at hY
  have hD := (A.hasFDerivAt.comp (0 : P2) (hX.hasFDerivAt.comp 0 hF)).add
    (B.hasFDerivAt.comp 0 (hY.hasFDerivAt.comp 0 hF))
  have h := second_derivative_symmetric_of_eventually_of_real hd hD (1, 0) (0, 1)
  simpa [D, A, B, F] using h

private theorem Move.at_params {ω V p X i j a b} (M : Move ω V p X i j a b)
    {A : Type*} [TopologicalSpace A] {o : A} {f : A → P3} {t : A → ℝ}
    (hf : ∀ᶠ z in 𝓝 o, ContinuousAt f z) (h0 : f o = p) (ht : Continuous t) (ht0 : t o = 0) :
    (M.flow (f o, t o) = p) ∧
      ∀ᶠ z in 𝓝 o, (f z, t z) ∈ M.good ∧ ContinuousAt (fun u => M.flow (f u, t u)) z := by
  refine ⟨by rw [h0, ht0, M.init _ M.center], ?_⟩
  have hp := hf.self_of_nhds.prodMk (ht.continuousAt (x := o))
  have hg := hp.eventually (M.isOpen_good.eventually_mem (show (f o, t o) ∈ M.good by rw [h0, ht0]; exact M.center))
  filter_upwards [hf, hg] with z hz hgz using
    ⟨hgz, (M.cont.continuousAt (M.isOpen_good.mem_nhds hgz)).comp (f := fun u => (f u, t u)) (hz.prodMk ht.continuousAt)⟩

private theorem flows_disagree {ω V p X Y i j} (M : Move ω V p X i j 1 0)
    (N : Move ω V p Y i j 0 1) (hX : ContDiffAt ℝ 1 X p) (hY : ContDiffAt ℝ 1 Y p)
    (hb : fderiv ℝ Y p (X p) ≠ fderiv ℝ X p (Y p)) :
    ∃ᶠ z : P2 in 𝓝 0, M.flow (N.flow (p, z.2), z.1) ≠ N.flow (M.flow (p, z.1), z.2) := by
  let f (u v : ℝ) := M.flow (N.flow (p, v), u)
  let g (u v : ℝ) := N.flow (M.flow (p, u), v)
  obtain ⟨mx, hm⟩ := M.at_params (o := (0 : P2)) (f := fun _ => p)
    (Eventually.of_forall fun _ => continuousAt_const) rfl continuous_fst rfl
  obtain ⟨ny, hn⟩ := N.at_params (o := (0 : P2)) (f := fun _ => p)
    (Eventually.of_forall fun _ => continuousAt_const) rfl continuous_snd rfl
  obtain ⟨f0, hF⟩ := M.at_params (hn.mono fun _ hz => hz.2) ny continuous_fst rfl
  obtain ⟨_, hG⟩ := N.at_params (hm.mono fun _ hz => hz.2) mx continuous_snd rfl
  change f 0 0 = p at f0
  change ¬ ∀ᶠ z : P2 in 𝓝 0, ¬ f z.1 z.2 ≠ g z.1 z.2
  simp only [not_not]
  intro he
  have ht : Tendsto (fun z : P2 => f z.1 z.2) (𝓝 0) (𝓝 p) := by
    rw [← f0]
    exact hF.self_of_nhds.2
  apply hb
  rw [← f0]
  apply bracket_eq_of_chart f X Y (f0 ▸ hX.differentiableAt one_ne_zero)
    (f0 ▸ hY.differentiableAt one_ne_zero) (hF.mono fun _ hz => hz.2)
    (ht.eventually ((hX.eventually (by simp)).mono fun _ hz => hz.continuousAt))
    (ht.eventually ((hY.eventually (by simp)).mono fun _ hz => hz.continuousAt))
  · exact hF.mono fun z hz => M.ode _ hz.1
  · filter_upwards [eventually_eventually_nhds.mpr he, hG, he] with z hz hgz hez
    have heq := (continuousAt_const.prodMk (continuousAt_id (x := z.2)) :
      ContinuousAt (fun v => (z.1, v)) z.2).eventually hz
    exact ((hez ▸ N.ode _ hgz.1) : HasDerivAt (g z.1 ·) (Y (f z.1 z.2)) z.2).congr_of_eventuallyEq heq

private abbrev Times := P3 × ℝ × ℝ × ℝ

private def threeMoves {ω V p X Y i j} (M : Move ω V p X i j 1 0)
    (N : Move ω V p Y i j 0 1) (z : Times) : P3 :=
  M.flow (N.flow (M.flow (z.1, z.2.1), z.2.2.1), z.2.2.2)

private theorem threeMoves_near {ω V p X Y i j} (M : Move ω V p X i j 1 0)
    (N : Move ω V p Y i j 0 1) :
    ∀ᶠ z : Times in 𝓝 (p, 0, 0, 0), ContinuousAt (threeMoves M N) z ∧
      AdiabaticReachable ω V z.1 (threeMoves M N z) ∧
      i (threeMoves M N z) = i z.1 + z.2.1 + z.2.2.2 ∧
      j (threeMoves M N z) = j z.1 + z.2.2.1 ∧
      (z.1, z.2.1) ∈ M.good ∧ (N.flow (M.flow (z.1, z.2.1), z.2.2.1), z.2.2.2) ∈ M.good := by
  obtain ⟨h0, hA⟩ := M.at_params (o := ((p, 0, 0, 0) : Times)) (f := Prod.fst)
    (Eventually.of_forall fun _ => continuous_fst.continuousAt) rfl
    (continuous_fst.comp continuous_snd) rfl
  obtain ⟨h1, hB⟩ := N.at_params (hA.mono fun _ hz => hz.2) h0
    (continuous_fst.comp (continuous_snd.comp continuous_snd)) rfl
  obtain ⟨_, hC⟩ := M.at_params (hB.mono fun _ hz => hz.2) h1
    (continuous_snd.comp (continuous_snd.comp continuous_snd)) rfl
  filter_upwards [hA, hB, hC] with z ha hb hc
  refine ⟨hc.2, ((Relation.ReflTransGen.single (M.leg _ ha.1)).tail (N.leg _ hb.1)).tail
    (M.leg _ hc.1), ?_, ?_, ha.1, hc.1⟩
  · dsimp only [Function.comp_apply] at ha hb hc
    simp only [threeMoves, M.first _ hc.1, N.first _ hb.1, M.first _ ha.1, one_mul, zero_mul, add_zero]
  · dsimp only [Function.comp_apply] at ha hb hc
    simp only [threeMoves, M.second _ hc.1, N.second _ hb.1, M.second _ ha.1, one_mul, zero_mul, add_zero]

/-- Slide the first horizontal leg continuously from zero to the full first
displacement. All resulting lifts end over the same two planar coordinates. -/
private theorem reachable_of_moves {ω V p X Y i j} (M : Move ω V p X i j 1 0)
    (N : Move ω V p Y i j 0 1) (k : P3 →L[ℝ] ℝ)
    (hinj : ∀ x y, i x = i y → j x = j y → k x = k y → x = y)
    (hX : ContDiffAt ℝ 1 X p) (hY : ContDiffAt ℝ 1 Y p)
    (hb : fderiv ℝ Y p (X p) ≠ fderiv ℝ X p (Y p)) :
    ∀ᶠ q in 𝓝 p, AdiabaticReachable ω V p q := by
  let times (z : (P3 × P2) × ℝ) : Times :=
    (z.1.1, i p - i z.1.1 + z.2 * z.1.2.1, j p - j z.1.1 + z.1.2.2, (1-z.2)*z.1.2.1)
  have ct : Continuous times := by dsimp [times]; fun_prop
  let S (q : P3) (u : P2) (s : ℝ) := threeMoves M N (times ((q, u), s))
  have H : ∀ᶠ z : P3 × P2 in 𝓝 (p, 0), ∀ s ∈ Icc (0 : ℝ) 1,
      ContinuousAt (fun d : (P3 × P2) × ℝ => S d.1.1 d.1.2 d.2) (z, s) ∧
      AdiabaticReachable ω V z.1 (S z.1 z.2 s) ∧ i (S z.1 z.2 s) = i p + z.2.1 ∧
      j (S z.1 z.2 s) = j p + z.2.2 ∧
      (let t := times (z,s); (N.flow (M.flow (t.1, t.2.1), t.2.2.1), t.2.2.2) ∈ M.good) := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro s _
    have ht : Tendsto times (𝓝 ((p, (0 : P2)), s)) (𝓝 (p, 0, 0, 0)) := by
      simpa [times] using ct.continuousAt (x := ((p, (0 : P2)), s)) |>.tendsto
    filter_upwards [ht.eventually (threeMoves_near M N)] with z hz
    exact ⟨hz.1.comp ct.continuousAt, hz.2.1, (hz.2.2.1).trans (by dsimp [times]; ring),
      (hz.2.2.2.1).trans (by dsimp [times]; ring), hz.2.2.2.2.2⟩
  obtain ⟨U, hU, W, hW, hUW⟩ := mem_nhds_prod_iff.mp H
  obtain ⟨u, hd, hu⟩ := ((flows_disagree M N hX hY hb).and_eventually hW).exists
  have H' (q) (hq : q ∈ U) (s) (hs : s ∈ Icc (0 : ℝ) 1) := hUW (show (q,u) ∈ U ×ˢ W from ⟨hq,hu⟩) s hs
  have hp := mem_of_mem_nhds hU
  have hleft : S p u 0 = M.flow (N.flow (p,u.2),u.1) := by
    simp [S, times, threeMoves, M.init _ M.center]
  have hright : S p u 1 = N.flow (M.flow (p,u.1),u.2) := by
    have h := (H' p hp 1 (right_mem_Icc.mpr zero_le_one)).2.2.2.2
    simpa [S, times, threeMoves] using M.init _ (by simpa [times] using h)
  let Z (q : P3) (s : ℝ) := k (S q u s)
  have neq : Z p 0 ≠ Z p 1 := by
    intro he
    apply hd
    rw [← hleft, ← hright]
    have h := H' p hp 0 (left_mem_Icc.mpr zero_le_one)
    have h' := H' p hp 1 (right_mem_Icc.mpr zero_le_one)
    exact hinj _ _ (h.2.2.1.trans h'.2.2.1.symm) (h.2.2.2.1.trans h'.2.2.2.1.symm) he
  let m := (Z p 0 + Z p 1) / 2
  have cz (s) (hs : s ∈ Icc (0 : ℝ) 1) : ContinuousAt (Z · s) p := by
    exact k.continuous.continuousAt.comp ((H' p hp s hs).1.comp
      (f := fun q => ((q,u),s)) (by fun_prop))
  have hm : ∀ᶠ q in 𝓝 p, m ∈ uIcc (Z q 0) (Z q 1) := by
    have c₀ := cz 0 (left_mem_Icc.mpr zero_le_one)
    have c₁ := cz 1 (right_mem_Icc.mpr zero_le_one)
    rcases lt_or_gt_of_ne neq with h | h
    · filter_upwards [c₀.eventually_lt_const (show Z p 0 < m by dsimp [m]; linarith),
        c₁.eventually_const_lt (show m < Z p 1 by dsimp [m]; linarith)] with q h₀ h₁
      exact mem_uIcc_of_le h₀.le h₁.le
    · filter_upwards [c₀.eventually_const_lt (show m < Z p 0 by dsimp [m]; linarith),
        c₁.eventually_lt_const (show Z p 1 < m by dsimp [m]; linarith)] with q h₀ h₁
      exact mem_uIcc_of_ge h₁.le h₀.le
  have hit (q) (hq : q ∈ U) (hmq : m ∈ uIcc (Z q 0) (Z q 1)) :
      ∃ s ∈ Icc (0 : ℝ) 1, Z q s = m := by
    have hc : ContinuousOn (Z q) (Icc 0 1) := fun s hs =>
      (k.continuous.continuousAt.comp ((H' q hq s hs).1.comp
        (f := fun r => ((q,u),r)) (by fun_prop))).continuousWithinAt
    obtain ⟨s, hs, hsm⟩ :=
      intermediate_value_uIcc (a := (0 : ℝ)) (b := 1) (by simpa using hc : ContinuousOn (Z q) (uIcc 0 1)) hmq
    exact ⟨s, by simpa using hs, hsm⟩
  obtain ⟨s, hs, hsp⟩ := hit p hp hm.self_of_nhds
  filter_upwards [hU, hm] with q hq hmq
  obtain ⟨r, hr, hrq⟩ := hit q hq hmq
  have h := H' p hp s hs
  have h' := H' q hq r hr
  have he := hinj _ _ (h.2.2.1.trans h'.2.2.1.symm) (h.2.2.2.1.trans h'.2.2.2.1.symm)
    (hsp.trans hrq.symm)
  exact h.2.1.trans (he ▸ reachable_reverse h'.2.1)

private def cyclic (ω : OneForm P3) (p u v w : P3) : ℝ :=
  let D := fderiv ℝ ω p
  ω p u * (D v w - D w v) + ω p v * (D w u - D u w) + ω p w * (D u v - D v u)

private theorem obstruction_eq_cyclic {ω : OneForm P3} {p : P3} (h : DifferentiableAt ℝ ω p) :
    Obstruction ω p = cyclic ω p e1 e2 e3 := by
  have hc (a b : P3) : fderiv ℝ (fun x => ω x a) p b = fderiv ℝ ω p b a := by
    have hd := (ContinuousLinearMap.apply ℝ ℝ a).hasFDerivAt.comp p h.hasFDerivAt
    exact congrArg (fun L : P3 →L[ℝ] ℝ => L b) hd.fderiv
  unfold Obstruction dxf dyf dzf C1 C2 C3 cyclic
  simp only [hc]

private theorem reachable_in_frame {ω : OneForm P3} {V : Set P3} {p : P3}
    (hω : ContDiffAt ℝ 1 ω p) (hV : V ∈ 𝓝 p)
    (u v w : P3) (i j k : P3 →L[ℝ] ℝ)
    (hi : i u = 1 ∧ i v = 0 ∧ i w = 0) (hj : j u = 0 ∧ j v = 1 ∧ j w = 0)
    (hinj : ∀ x y, i x = i y → j x = j y → k x = k y → x = y)
    (hr : ω p w ≠ 0) (ho : cyclic ω p u v w ≠ 0) :
    ∀ᶠ q in 𝓝 p, AdiabaticReachable ω V p q := by
  let field (a x : P3) := a - (ω x a / ω x w) • w
  have coeff (a : P3) : ContDiffAt ℝ 1 (fun x => ω x a) p :=
    (ContinuousLinearMap.apply ℝ ℝ a).contDiff.contDiffAt.comp p hω
  have smooth (a) : ContDiffAt ℝ 1 (field a) p :=
    contDiffAt_const.sub (((coeff a).div (coeff w) hr).smul contDiffAt_const)
  have horiz (a) : ∀ᶠ x in 𝓝 p, ω x (field a x) = 0 := by
    filter_upwards [(coeff w).continuousAt.eventually_ne hr] with x hx
    simp [field, div_mul_cancel₀ _ hx]
  have make (a : P3) : Nonempty (Move ω V p (field a) i j (i a) (j a)) := by
    apply exists_move (smooth a)
    filter_upwards [hV, horiz a] with x hx hax
    exact ⟨hx, hax, by simp [field, hi.2.2], by simp [field, hj.2.2]⟩
  obtain ⟨M⟩ : Nonempty (Move ω V p (field u) i j 1 0) := by simpa [hi.1, hj.1] using make u
  obtain ⟨N⟩ : Nonempty (Move ω V p (field v) i j 0 1) := by simpa [hi.2.1, hj.2.1] using make v
  apply reachable_of_moves M N k hinj (smooth u) (smooth v)
  intro he
  apply ho
  let D := fderiv ℝ ω p
  have dz (a d : P3) : ω p (fderiv ℝ (field a) p d) + D d (field a p) = 0 := by
    have hd := (hω.differentiableAt one_ne_zero).hasFDerivAt.clm_apply
      ((smooth a).differentiableAt one_ne_zero).hasFDerivAt
    have hzero : (fun x => ω x (field a x)) =ᶠ[𝓝 p] fun _ => 0 := horiz a
    have hh := hd.fderiv.symm.trans (hzero.fderiv_eq.trans (hasFDerivAt_const (0 : ℝ) p).fderiv)
    exact congrArg (fun L : P3 →L[ℝ] ℝ => L d) hh
  have eq : D (field u p) (field v p) = D (field v p) (field u p) := by
    have h₁ := dz v (field u p)
    rw [he] at h₁
    linarith [dz u (field v p)]
  calc
    cyclic ω p u v w = ω p w * (D (field u p) (field v p) - D (field v p) (field u p)) := by
      simp [cyclic, D, field, map_smul]
      field_simp [hr]
      ring
    _ = 0 := by rw [eq, sub_self, mul_zero]

/-- A nonzero three-dimensional Frobenius obstruction makes every sufficiently
nearby state reachable by piecewise-C¹ horizontal curves inside any prescribed
neighbourhood. C¹ regularity on a neighbourhood suffices. -/
theorem reachable_nhds_of_obstruction_ne_zero {ω : OneForm P3} {p : P3}
    (hω : ContDiffAt ℝ 1 ω p) (ho : Obstruction ω p ≠ 0) {V : Set P3} (hV : V ∈ 𝓝 p) :
    ∀ᶠ q in 𝓝 p, AdiabaticReachable ω V p q := by
  rw [obstruction_eq_cyclic (hω.differentiableAt one_ne_zero)] at ho
  by_cases hz : ω p e3 = 0
  · by_cases hx : ω p e1 = 0
    · have hy : ω p e2 ≠ 0 := fun he => ho (by simp [cyclic, hx, he, hz])
      apply reachable_in_frame hω hV e3 e1 e2 dZ dX dY ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ _ hy
      · intro he; apply ho; unfold cyclic at he ⊢; linarith
      · intro x y h₃ h₁ h₂; exact Prod.ext h₁ (Prod.ext h₂ h₃)
    · apply reachable_in_frame hω hV e2 e3 e1 dY dZ dX ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ _ hx
      · intro he; apply ho; unfold cyclic at he ⊢; linarith
      · intro x y h₂ h₃ h₁; exact Prod.ext h₁ (Prod.ext h₂ h₃)
  · apply reachable_in_frame hω hV e1 e2 e3 dX dY dZ ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ _ hz ho
    intro x y h₁ h₂ h₃; exact Prod.ext h₁ (Prod.ext h₂ h₃)

/-- Open-set formulation for a C² form on an open state domain. Every state in
the resulting open set can be joined to the centre inside the prescribed V. -/
theorem reachable_open_of_obstruction_ne_zero {ω : OneForm P3} {p : P3} {U V : Set P3}
    (hU : IsOpen U) (hpU : p ∈ U) (hω : ContDiffOn ℝ 2 ω U) (ho : Obstruction ω p ≠ 0)
    (hV : IsOpen V) (hpV : p ∈ V) :
    ∃ W : Set P3, IsOpen W ∧ p ∈ W ∧ W ⊆ U ∩ V ∧ ∀ q ∈ W, AdiabaticReachable ω V p q := by
  have hr := reachable_nhds_of_obstruction_ne_zero
    (((hω p hpU).contDiffAt (hU.mem_nhds hpU)).of_le (by norm_num))
    ho (hV.mem_nhds hpV)
  obtain ⟨W, hW, hWo, hpW⟩ := _root_.mem_nhds_iff.mp (inter_mem ((hU.inter hV).mem_nhds ⟨hpU, hpV⟩) hr)
  exact ⟨W, hWo, hpW, fun _ h => (hW h).1, fun _ h => (hW h).2⟩

private theorem reachable_in_class {ω : OneForm E} {V : Set E} {p q : E}
    (h : AdiabaticReachable ω V p q) :
    AdiabaticReachable ω {x | x ∈ V ∧ AdiabaticReachable ω V p x} p q := by
  induction h with
  | refl => exact .refl
  | @tail a b ha hl ih =>
    obtain ⟨γ, h0, h1, hm, hc, hd⟩ := hl
    apply ih.tail
    refine ⟨γ, h0, h1, fun t ht => ⟨hm t ht, ?_⟩, hc, hd⟩
    apply ha.tail
    rw [← h0]
    have hsub : uIcc 0 t ⊆ Icc 0 1 := by
      rw [uIcc_of_le ht.1]
      exact Icc_subset_Icc_right ht.2
    apply leg_of_param (v := deriv γ)
    · intro r hr
      obtain ⟨v, hv, _⟩ := hd r (hsub hr)
      rwa [hv.deriv]
    · exact hc.mono hsub
    · exact fun r hr => hm r (hsub hr)
    · intro r hr
      obtain ⟨v, hv, hh⟩ := hd r (hsub hr)
      rwa [hv.deriv]

/-- Coordinate expression for the coefficient of the three-form `ω ∧ dω`. -/
abbrev frobeniusObstruction := Obstruction

/-- Carathéodory's inaccessibility postulate forces the Frobenius obstruction to
vanish. The neighbourhood used in the contradiction is an open reachable class,
so every connecting curve stays inside that very neighbourhood. -/
theorem frobeniusObstruction_eq_zero_of_inaccessible {ω : OneForm P3} {p : P3}
    (hω : ContDiffAt ℝ 1 ω p) (hin : CaratheodoryInaccessible ω p) :
    frobeniusObstruction ω p = 0 := by
  by_contra hn
  have hD : ContinuousAt (fderiv ℝ ω) p := (hω.fderiv_right (m := 0) (by simp)).continuousAt
  have ce (a b : P3) : ContinuousAt (fun x => fderiv ℝ ω x a b) p :=
    (ContinuousLinearMap.apply ℝ ℝ b).continuous.continuousAt.comp
      ((ContinuousLinearMap.apply ℝ (P3 →L[ℝ] ℝ) a).continuous.continuousAt.comp hD)
  have cw (a : P3) : ContinuousAt (fun x => ω x a) p :=
    (ContinuousLinearMap.apply ℝ ℝ a).continuous.continuousAt.comp hω.continuousAt
  have cyc : ContinuousAt (fun x => cyclic ω x e1 e2 e3) p := by
    dsimp only [cyclic]
    exact (((cw e1).mul ((ce e2 e3).sub (ce e3 e2))).add
      ((cw e2).mul ((ce e3 e1).sub (ce e1 e3)))).add ((cw e3).mul ((ce e1 e2).sub (ce e2 e1)))
  have nh : ∀ᶠ x in 𝓝 p, ContDiffAt ℝ 1 ω x ∧ Obstruction ω x ≠ 0 := by
    have ne : cyclic ω p e1 e2 e3 ≠ 0 := by
      rwa [← obstruction_eq_cyclic (hω.differentiableAt one_ne_zero)]
    filter_upwards [hω.eventually (by simp), cyc.eventually_ne ne] with x hx he
    exact ⟨hx, by rwa [obstruction_eq_cyclic (hx.differentiableAt one_ne_zero)]⟩
  obtain ⟨U, hU, ho, hp⟩ := _root_.mem_nhds_iff.mp nh
  let W := {q | q ∈ U ∧ AdiabaticReachable ω U p q}
  have hw : IsOpen W := by
    apply isOpen_iff_mem_nhds.mpr
    intro q hq
    obtain ⟨hqU, hqR⟩ := hq
    have hlocal := reachable_nhds_of_obstruction_ne_zero (hU hqU).1 (hU hqU).2 (ho.mem_nhds hqU)
    filter_upwards [ho.mem_nhds hqU, hlocal] with r hrU hrR using ⟨hrU, hqR.trans hrR⟩
  obtain ⟨q, hq, hbad⟩ := hin W hw ⟨hp, .refl⟩
  exact hbad (reachable_in_class hq.2)

/-! ## Example: the Darboux form is globally adiabatically connected

Along the contact form, a straight segment `t ↦ P + t(Q-P)` is adiabatic whenever
either `y` is held constant with `Δz = y·Δx` (a horizontal lift of an `x`-move) or
`x` and `z` are held constant (a free `y`-move). Six such legs connect any two
states, so no point is Carathéodory inaccessible. -/

/-- A straight horizontal segment is an adiabatic leg of the Darboux form. -/
theorem darboux_affineLeg (P Q : P3)
    (hcoef : (Q.2.1 - P.2.1) * (Q.1 - P.1) = 0)
    (hz : Q.2.2 - P.2.2 - P.2.1 * (Q.1 - P.1) = 0) :
    AdiabaticLeg darboux Set.univ P Q := by
  refine ⟨fun t => P + t • (Q - P), by simp, by simp, fun t _ => Set.mem_univ _, ?_, ?_⟩
  · have h (t : ℝ) : HasDerivAt (fun s : ℝ => P + s • (Q - P)) (Q - P) t := by
      simpa using ((hasDerivAt_id t).smul_const (Q - P)).const_add P
    exact continuousOn_const.congr fun t _ => (h t).deriv
  intro t _
  refine ⟨Q - P, by simpa using ((hasDerivAt_id t).smul_const (Q - P)).const_add P, ?_⟩
  have hpt : (P + t • (Q - P)).2.1 = P.2.1 + t * (Q.2.1 - P.2.1) := by
    simp [Prod.smul_snd, Prod.smul_fst, Prod.snd_add, Prod.fst_add, Prod.snd_sub, Prod.fst_sub]
  rw [darboux_apply, hpt]
  have h1 : (Q - P).2.2 = Q.2.2 - P.2.2 := by simp [Prod.snd_sub]
  have h2 : (Q - P).1 = Q.1 - P.1 := by simp [Prod.fst_sub]
  rw [h1, h2]
  linear_combination hz - t * hcoef

/-- Any two states of `ℝ³` are joined by an adiabatic path of the contact form:
two legs set `x` then `y`, and a four-leg holonomy loop adjusts `z` freely. -/
theorem darboux_reachable (p q : P3) : AdiabaticReachable darboux Set.univ p q := by
  obtain ⟨px, py, pz⟩ := p
  obtain ⟨qx, qy, qz⟩ := q
  -- Intermediate states (z closes up because the loop contributes exactly `δ`).
  refine Relation.ReflTransGen.trans
    (Relation.ReflTransGen.single (darboux_affineLeg (px, py, pz)
      (qx, py, pz + py * (qx - px)) (by ring) (by ring))) ?_
  refine Relation.ReflTransGen.trans
    (Relation.ReflTransGen.single (darboux_affineLeg (qx, py, pz + py * (qx - px))
      (qx, qy, pz + py * (qx - px)) (by ring) (by ring))) ?_
  refine Relation.ReflTransGen.trans
    (Relation.ReflTransGen.single (darboux_affineLeg (qx, qy, pz + py * (qx - px))
      (qx + 1, qy, pz + py * (qx - px) + qy) (by ring) (by ring))) ?_
  refine Relation.ReflTransGen.trans
    (Relation.ReflTransGen.single (darboux_affineLeg (qx + 1, qy, pz + py * (qx - px) + qy)
      (qx + 1, qy - (qz - (pz + py * (qx - px))), pz + py * (qx - px) + qy)
      (by ring) (by ring))) ?_
  refine Relation.ReflTransGen.trans
    (Relation.ReflTransGen.single (darboux_affineLeg
      (qx + 1, qy - (qz - (pz + py * (qx - px))), pz + py * (qx - px) + qy)
      (qx, qy - (qz - (pz + py * (qx - px))), qz) (by ring) (by ring))) ?_
  exact Relation.ReflTransGen.single (darboux_affineLeg
    (qx, qy - (qz - (pz + py * (qx - px))), qz) (qx, qy, qz) (by ring) (by ring))

/-- **Carathéodory converse (contact form).** The Darboux form `dz - y dx` is not
adiabatically inaccessible at any point: the whole space is adiabatically
reachable, matching its non-vanishing Frobenius obstruction. -/
theorem darboux_not_inaccessible (p : P3) : ¬ CaratheodoryInaccessible darboux p := by
  intro h
  obtain ⟨q, _, hnr⟩ := h Set.univ isOpen_univ (Set.mem_univ p)
  exact hnr (darboux_reachable p q)

/-- Component functions of the Darboux form: `(C₁, C₂, C₃) = (-y, 0, 1)`. -/
theorem C1_darboux : C1 darboux = fun x => -x.2.1 := by funext x; simp [C1, e1]
theorem C2_darboux : C2 darboux = fun _ => (0 : ℝ) := by funext x; simp [C2, e2]
theorem C3_darboux : C3 darboux = fun _ => (1 : ℝ) := by funext x; simp [C3, e3]

theorem hasFDerivAt_dY (x : P3) : HasFDerivAt (fun y : P3 => y.2.1) dY x :=
  (hasFDerivAt_fst (p := x.2)).comp x (hasFDerivAt_snd (p := x))

theorem fderiv_C1_darboux (x : P3) : fderiv ℝ (C1 darboux) x = -dY := by
  have h : HasFDerivAt (C1 darboux) (-dY) x := by
    rw [C1_darboux]; exact (hasFDerivAt_dY x).neg
  exact h.fderiv

/-- **Frobenius obstruction of the contact form.** `Ω(dz - y dx) = 1 ≠ 0`,
confirming non-integrability and consistency with `darboux_not_inaccessible`. -/
theorem darboux_obstruction (x : P3) : Obstruction darboux x = 1 := by
  have v1 : C1 darboux x = -x.2.1 := by rw [C1_darboux]
  have v2 : C2 darboux x = 0 := by rw [C2_darboux]
  have v3 : C3 darboux x = 1 := by rw [C3_darboux]
  have hc1 : fderiv ℝ (C1 darboux) x = -dY := fderiv_C1_darboux x
  have hc2 : fderiv ℝ (C2 darboux) x = 0 := by
    rw [C2_darboux]; exact (hasFDerivAt_const (0 : ℝ) x).fderiv
  have hc3 : fderiv ℝ (C3 darboux) x = 0 := by
    rw [C3_darboux]; exact (hasFDerivAt_const (1 : ℝ) x).fderiv
  simp only [Obstruction, dxf, dyf, dzf, v1, v2, v3, hc1, hc2, hc3]
  simp [e2]

/-! ## Explicit 2D integrating factor: the ideal gas

For separable planar forms the coordinate primitives supply an entropy. One example is the ideal
gas heat form `δQ = C_V dT + (nRT/V) dV`, integrated by the denominator `T` with
entropy `S = C_V log T + nR log V`. -/

/-- Coordinate differential `dT` (first coordinate) on `ℝ²`. -/
def dX2 : P2 →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ
/-- Coordinate differential `dV` (second coordinate) on `ℝ²`. -/
def dY2 : P2 →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ℝ ℝ

@[simp] theorem dX2_apply (v : P2) : dX2 v = v.1 := rfl
@[simp] theorem dY2_apply (v : P2) : dY2 v = v.2 := rfl

/-- Ideal gas heat one-form `δQ = C_V dT + (nR T / V) dV`, coordinates `(T, V)`. -/
def idealGasHeat (Cv nR : ℝ) : OneForm P2 := fun x => Cv • dX2 + (nR * x.1 / x.2) • dY2
/-- Ideal gas entropy `S = C_V log T + nR log V`. -/
def idealGasEntropy (Cv nR : ℝ) : P2 → ℝ := fun x => Cv * Real.log x.1 + nR * Real.log x.2

/-- Differential of the ideal gas entropy: `dS = (C_V/T) dT + (nR/V) dV`. -/
theorem idealGasEntropy_hasFDerivAt (Cv nR : ℝ) (x : P2) (hx1 : x.1 ≠ 0) (hx2 : x.2 ≠ 0) :
    HasFDerivAt (idealGasEntropy Cv nR) ((Cv / x.1) • dX2 + (nR / x.2) • dY2) x := by
  have h1 : HasFDerivAt (fun y : P2 => Cv * Real.log y.1) (Cv • (x.1⁻¹ • dX2)) x :=
    ((Real.hasDerivAt_log hx1).comp_hasFDerivAt x (hasFDerivAt_fst (p := x))).const_mul Cv
  have h2 : HasFDerivAt (fun y : P2 => nR * Real.log y.2) (nR • (x.2⁻¹ • dY2)) x :=
    ((Real.hasDerivAt_log hx2).comp_hasFDerivAt x (hasFDerivAt_snd (p := x))).const_mul nR
  have hsum := h1.add h2
  have heq : Cv • (x.1⁻¹ • dX2) + nR • (x.2⁻¹ • dY2)
      = (Cv / x.1) • dX2 + (nR / x.2) • dY2 := by
    rw [smul_smul, smul_smul, div_eq_mul_inv, div_eq_mul_inv]
  rwa [heq] at hsum

/-- **Ideal gas integrating factor.** On the positive quadrant the heat form equals
`T · dS`, so `T` is an integrating denominator and `S = C_V log T + nR log V` the
entropy. -/
theorem idealGasHeat_eq_temperature_smul_fderiv (Cv nR : ℝ) (x : P2) (hx1 : 0 < x.1) (hx2 : 0 < x.2) :
    idealGasHeat Cv nR x = x.1 • fderiv ℝ (idealGasEntropy Cv nR) x := by
  have hx1' := hx1.ne'
  have hx2' := hx2.ne'
  rw [(idealGasEntropy_hasFDerivAt Cv nR x hx1' hx2').fderiv]
  apply ContinuousLinearMap.ext
  intro v
  show Cv * v.1 + nR * x.1 / x.2 * v.2 = x.1 * (Cv / x.1 * v.1 + nR / x.2 * v.2)
  field_simp

/-- The temperature and entropy of the ideal gas on its physical open quadrant. -/
theorem idealGas_integratingFactor (Cv nR : ℝ) :
    HasIntegratingFactor (idealGasHeat Cv nR) Prod.fst (idealGasEntropy Cv nR)
      (Set.Ioi 0 ×ˢ Set.Ioi 0) :=
  ⟨fun _ hx => hx.1.ne', fun x hx =>
    (idealGasEntropy_hasFDerivAt Cv nR x hx.1.ne' hx.2.ne').differentiableAt,
    fun x hx => idealGasHeat_eq_temperature_smul_fderiv Cv nR x hx.1 hx.2⟩

/-- An exact form on an open state domain has the unit integrating denominator. -/
theorem exact_integratingFactor {U : Set E} {S : E → ℝ} (hU : IsOpen U)
    (hS : DifferentiableOn ℝ S U) :
    HasIntegratingFactor (fun x => fderiv ℝ S x) (fun _ => 1) S U :=
  ⟨fun _ _ => one_ne_zero, fun x hx => (hS x hx).differentiableAt (hU.mem_nhds hx),
    fun _ _ => (one_smul ℝ _).symm⟩

/-- Coordinate primitives integrate a separable planar heat form with a common
nonvanishing denominator. Setting the denominator to one gives exact forms. -/
theorem separable_integratingFactor {U : Set P2} {T : P2 → ℝ} {f g F G : ℝ → ℝ}
    (hT : ∀ x ∈ U, T x ≠ 0) (hF : ∀ x ∈ U, HasDerivAt F (f x.1) x.1)
    (hG : ∀ x ∈ U, HasDerivAt G (g x.2) x.2) :
    HasIntegratingFactor (fun x => T x • (f x.1 • dX2 + g x.2 • dY2))
      T (fun x => F x.1 + G x.2) U := by
  have hd (x) (hx : x ∈ U) : HasFDerivAt (fun y : P2 => F y.1 + G y.2)
      (f x.1 • dX2 + g x.2 • dY2) x :=
    ((hF x hx).comp_hasFDerivAt x (hasFDerivAt_fst (p := x))).add
      ((hG x hx).comp_hasFDerivAt x (hasFDerivAt_snd (p := x)))
  exact ⟨hT, fun x hx => (hd x hx).differentiableAt, fun x hx => by rw [(hd x hx).fderiv]⟩

/-- Continuous separated coefficients have coordinate primitives given by
interval integrals. This constructs the entropy from the coefficients. -/
theorem exists_integratingFactor_separable {U : Set P2} {T : P2 → ℝ} {f g : ℝ → ℝ}
    (hT : ∀ x ∈ U, T x ≠ 0) (hf : Continuous f) (hg : Continuous g) :
    ∃ S, HasIntegratingFactor (fun x => T x • (f x.1 • dX2 + g x.2 • dY2)) T S U := by
  have prim (a : ℝ → ℝ) (ha : Continuous a) (x : ℝ) :
      HasDerivAt (fun s => ∫ r in (0 : ℝ)..s, a r) (a x) x :=
    intervalIntegral.integral_hasDerivAt_right (ha.intervalIntegrable 0 x)
      ha.stronglyMeasurable.stronglyMeasurableAtFilter ha.continuousAt
  exact ⟨_, separable_integratingFactor hT (fun x _ => prim f hf x.1) (fun x _ => prim g hg x.2)⟩

/-! ## Gauge freedom: the integrating factor is unique up to a function of `S`

If `ω = T₁ dS₁ = T₂ dS₂` with `S₂ = φ(S₁)` a reparametrisation (`φ' ≠ 0`), then the
two integrating denominators are related by `T₂ · φ'(S₁) = T₁`; equivalently the
single-system entropy allows general monotone reparametrisations. -/

/-- Reparametrising the entropy by `S₂ = φ(S₁)` rescales the integrating factor by
`φ'`: from `ω = T₁ dS₁ = T₂ d(φ∘S₁)` and `dS₁ ≠ 0` one gets `T₂ · φ'(S₁) = T₁`. -/
theorem integratingFactor_reparam {ω : OneForm E} {T₁ T₂ S₁ : E → ℝ} {φ : ℝ → ℝ} {x : E}
    (hS₁ : Differentiable ℝ S₁)
    (hform₁ : ω x = T₁ x • fderiv ℝ S₁ x)
    (hform₂ : ω x = T₂ x • fderiv ℝ (fun y => φ (S₁ y)) x)
    (hφ : HasDerivAt φ (deriv φ (S₁ x)) (S₁ x))
    (hdS : fderiv ℝ S₁ x ≠ 0) :
    T₂ x * deriv φ (S₁ x) = T₁ x := by
  have hchain : fderiv ℝ (fun y => φ (S₁ y)) x = deriv φ (S₁ x) • fderiv ℝ S₁ x :=
    (hφ.comp_hasFDerivAt x (hS₁ x).hasFDerivAt).fderiv
  have hcombine : T₁ x • fderiv ℝ S₁ x = (T₂ x * deriv φ (S₁ x)) • fderiv ℝ S₁ x := by
    rw [← hform₁, hform₂, hchain, smul_smul]
  have hzero : (T₁ x - T₂ x * deriv φ (S₁ x)) • fderiv ℝ S₁ x = 0 := by
    rw [sub_smul, hcombine, sub_self]
  rcases smul_eq_zero.mp hzero with h | h
  · exact (sub_eq_zero.mp h).symm
  · exact absurd h hdS

/-! ## Composite systems in thermal equilibrium and absolute temperature

Two systems sharing an empirical temperature `θ` have joint heat form
`δQ = T₁(θ,S₁) dS₁ + T₂(θ,S₂) dS₂` on `ℝ³` with coordinates `(θ, S₁, S₂)`.
Its Frobenius obstruction is `T₂ ∂_θ T₁ - T₁ ∂_θ T₂`, which at points with
`T₂ ≠ 0` vanishes iff `∂_θ (T₁ / T₂) = 0` (`composite_obstruction_zero_iff_ratio_deriv_zero`).
Conversely, supplied common-scale separable factors `Tᵢ = t(θ) fᵢ(Sᵢ)` have
vanishing Frobenius obstruction everywhere (`composite_separated_integrable`;
using the given scale `T = t(θ)` itself as a nowhere-vanishing integrating
factor on a domain additionally requires `t ≠ 0` there). In calibrated additive
entropy coordinates, given two
positive temperature scales `t, u` and differentiable subsystem calibrations
`F, G` satisfying `∀ θ s, u θ * deriv F s = t θ ∧ u θ * deriv G s = t θ`,
the scale ratio is constant and the additive entropies are affine-related
(`composite_entropy_affine_unique`). -/

/-- Projection `(θ, S₁, S₂) ↦ (θ, S₁)`. -/
def projThetaS1 : P3 →L[ℝ] P2 := dX.prod dY
/-- Projection `(θ, S₁, S₂) ↦ (θ, S₂)`. -/
def projThetaS2 : P3 →L[ℝ] P2 := dX.prod dZ

@[simp] theorem projThetaS1_apply (y : P3) : projThetaS1 y = (y.1, y.2.1) := rfl
@[simp] theorem projThetaS2_apply (y : P3) : projThetaS2 y = (y.1, y.2.2) := rfl

/-- The composite heat form `0·dθ + T₁(θ,S₁) dS₁ + T₂(θ,S₂) dS₂`. -/
def compositeForm (T₁ T₂ : P2 → ℝ) : OneForm P3 :=
  fun x => T₁ (x.1, x.2.1) • dY + T₂ (x.1, x.2.2) • dZ

theorem C1_composite (T₁ T₂ : P2 → ℝ) : C1 (compositeForm T₁ T₂) = fun _ => (0 : ℝ) := by
  funext x; simp [C1, compositeForm, e1]
theorem C2_composite (T₁ T₂ : P2 → ℝ) :
    C2 (compositeForm T₁ T₂) = fun x => T₁ (x.1, x.2.1) := by
  funext x; simp [C2, compositeForm, e2]
theorem C3_composite (T₁ T₂ : P2 → ℝ) :
    C3 (compositeForm T₁ T₂) = fun x => T₂ (x.1, x.2.2) := by
  funext x; simp [C3, compositeForm, e3]

/-- The `θ`-partial of the first component is `∂_θ T₁`, by the chain rule. -/
theorem dxf_C2_composite (T₁ T₂ : P2 → ℝ) (hT₁ : Differentiable ℝ T₁) (x : P3) :
    dxf (C2 (compositeForm T₁ T₂)) x = fderiv ℝ T₁ (x.1, x.2.1) (1, 0) := by
  have hfd : HasFDerivAt (fun y : P3 => T₁ (y.1, y.2.1))
      ((fderiv ℝ T₁ (x.1, x.2.1)).comp projThetaS1) x :=
    (hT₁ (x.1, x.2.1)).hasFDerivAt.comp x (projThetaS1.hasFDerivAt (x := x))
  rw [dxf, C2_composite, hfd.fderiv]
  simp [e1]

/-- The `θ`-partial of the second component is `∂_θ T₂`, by the chain rule. -/
theorem dxf_C3_composite (T₁ T₂ : P2 → ℝ) (hT₂ : Differentiable ℝ T₂) (x : P3) :
    dxf (C3 (compositeForm T₁ T₂)) x = fderiv ℝ T₂ (x.1, x.2.2) (1, 0) := by
  have hfd : HasFDerivAt (fun y : P3 => T₂ (y.1, y.2.2))
      ((fderiv ℝ T₂ (x.1, x.2.2)).comp projThetaS2) x :=
    (hT₂ (x.1, x.2.2)).hasFDerivAt.comp x (projThetaS2.hasFDerivAt (x := x))
  rw [dxf, C3_composite, hfd.fderiv]
  simp [e1]

/-- **Frobenius obstruction of the composite form.**
`Ω = T₂ ∂_θ T₁ - T₁ ∂_θ T₂`. -/
theorem composite_obstruction (T₁ T₂ : P2 → ℝ) (hT₁ : Differentiable ℝ T₁)
    (hT₂ : Differentiable ℝ T₂) (x : P3) :
    Obstruction (compositeForm T₁ T₂) x
      = T₂ (x.1, x.2.2) * fderiv ℝ T₁ (x.1, x.2.1) (1, 0)
        - T₁ (x.1, x.2.1) * fderiv ℝ T₂ (x.1, x.2.2) (1, 0) := by
  have hv1 : C1 (compositeForm T₁ T₂) x = 0 := by rw [C1_composite]
  have hv2 : C2 (compositeForm T₁ T₂) x = T₁ (x.1, x.2.1) := by rw [C2_composite]
  have hv3 : C3 (compositeForm T₁ T₂) x = T₂ (x.1, x.2.2) := by rw [C3_composite]
  have hd1y : dyf (C1 (compositeForm T₁ T₂)) x = 0 := by
    rw [dyf, C1_composite, (hasFDerivAt_const (0 : ℝ) x).fderiv]; simp
  have hd1z : dzf (C1 (compositeForm T₁ T₂)) x = 0 := by
    rw [dzf, C1_composite, (hasFDerivAt_const (0 : ℝ) x).fderiv]; simp
  simp only [Obstruction, hv1, hv2, hv3, hd1y, hd1z,
    dxf_C2_composite T₁ T₂ hT₁, dxf_C3_composite T₁ T₂ hT₂]
  ring

/-- **Carathéodory integrability of the composite system.** The joint heat form is
free of the pointwise obstruction at `x` iff its cross products agree.
The quotient interpretation is stated in `composite_ratio_deriv_zero_iff`. -/
theorem composite_integrable_iff (T₁ T₂ : P2 → ℝ) (hT₁ : Differentiable ℝ T₁)
    (hT₂ : Differentiable ℝ T₂) (x : P3) :
    Obstruction (compositeForm T₁ T₂) x = 0 ↔
      T₂ (x.1, x.2.2) * fderiv ℝ T₁ (x.1, x.2.1) (1, 0)
        = T₁ (x.1, x.2.1) * fderiv ℝ T₂ (x.1, x.2.2) (1, 0) := by
  rw [composite_obstruction T₁ T₂ hT₁ hT₂, sub_eq_zero]

/-- At a nonzero denominator the ratio has zero temperature derivative precisely
when the cross products of the two coefficients and their derivatives agree. -/
theorem composite_ratio_deriv_zero_iff (T₁ T₂ : P2 → ℝ) (h₁ : Differentiable ℝ T₁)
    (h₂ : Differentiable ℝ T₂) (x : P3) (hn : T₂ (x.1, x.2.2) ≠ 0) :
    deriv (fun t => T₁ (t, x.2.1) / T₂ (t, x.2.2)) x.1 = 0 ↔
      T₂ (x.1, x.2.2) * fderiv ℝ T₁ (x.1, x.2.1) (1, 0) =
        T₁ (x.1, x.2.1) * fderiv ℝ T₂ (x.1, x.2.2) (1, 0) := by
  have h (f : P2 → ℝ) (hf : Differentiable ℝ f) (s : ℝ) :
      HasDerivAt (fun t => f (t, s)) (fderiv ℝ f (x.1, s) (1, 0)) x.1 :=
    (hf _).hasFDerivAt.comp_hasDerivAt _ ((hasDerivAt_id _).prodMk (hasDerivAt_const _ _))
  rw [((h _ h₁ x.2.1).fun_div (h _ h₂ x.2.2) hn).deriv, div_eq_zero_iff]
  simp [hn, sub_eq_zero, mul_comm]

/-- Obstruction and quotient-derivative formulations of the composite condition. -/
theorem composite_obstruction_zero_iff_ratio_deriv_zero (T₁ T₂ : P2 → ℝ)
    (h₁ : Differentiable ℝ T₁) (h₂ : Differentiable ℝ T₂) (x : P3) (hn : T₂ (x.1, x.2.2) ≠ 0) :
    Obstruction (compositeForm T₁ T₂) x = 0 ↔
      deriv (fun t => T₁ (t, x.2.1) / T₂ (t, x.2.2)) x.1 = 0 :=
  (composite_integrable_iff T₁ T₂ h₁ h₂ x).trans (composite_ratio_deriv_zero_iff T₁ T₂ h₁ h₂ x hn).symm

/-- The `θ`-partial of a separated factor `t(θ) f(S)` is `t'(θ) f(S)`. -/
theorem sep_partial (t f : ℝ → ℝ) (ht : Differentiable ℝ t) (hf : Differentiable ℝ f) (a b : ℝ) :
    fderiv ℝ (fun p : P2 => t p.1 * f p.2) (a, b) (1, 0) = deriv t a * f b := by
  have h1 : HasFDerivAt (fun p : P2 => t p.1) (deriv t a • dX2) (a, b) :=
    (ht a).hasDerivAt.comp_hasFDerivAt (a, b) (hasFDerivAt_fst (p := (a, b)))
  have h2 : HasFDerivAt (fun p : P2 => f p.2) (deriv f b • dY2) (a, b) :=
    (hf b).hasDerivAt.comp_hasFDerivAt (a, b) (hasFDerivAt_snd (p := (a, b)))
  have hmul : HasFDerivAt (fun p : P2 => t p.1 * f p.2)
      (t a • (deriv f b • dY2) + f b • (deriv t a • dX2)) (a, b) := h1.mul h2
  rw [hmul.fderiv]
  show t a * (deriv f b * (0 : ℝ)) + f b * (deriv t a * 1) = deriv t a * f b
  ring

/-- **Separability forces vanishing Frobenius obstruction.** If both factors
separate as `Tᵢ(θ, Sᵢ) = t(θ) fᵢ(Sᵢ)` with a common differentiable `t`, the
composite form's Frobenius obstruction vanishes everywhere (using the given
scale `T = t(θ)` itself as a nowhere-vanishing integrating factor on a domain
additionally requires `t ≠ 0` on that domain). -/
theorem composite_separated_integrable (t f₁ f₂ : ℝ → ℝ)
    (ht : Differentiable ℝ t) (hf₁ : Differentiable ℝ f₁) (hf₂ : Differentiable ℝ f₂) (x : P3) :
    Obstruction (compositeForm (fun p => t p.1 * f₁ p.2) (fun p => t p.1 * f₂ p.2)) x = 0 := by
  rw [composite_integrable_iff _ _ (by fun_prop) (by fun_prop),
    sep_partial t f₁ ht hf₁, sep_partial t f₂ ht hf₂]
  ring

/-- In calibrated additive entropy coordinates the heat form is
`t(θ) (dS₁ + dS₂)`. A second positive universal temperature and two differentiable
subsystem calibrations giving the same heat coefficients have reciprocal scales.
The additive entropy retains one arbitrary choice of origin. -/
theorem composite_entropy_affine_unique (t u F G : ℝ → ℝ)
    (ht : ∀ θ, 0 < t θ) (hu : ∀ θ, 0 < u θ)
    (hF : Differentiable ℝ F) (hG : Differentiable ℝ G)
    (hheat : ∀ θ s, u θ * deriv F s = t θ ∧ u θ * deriv G s = t θ) :
    ∃ c > 0, (∀ θ, u θ = t θ / c) ∧
      ∃ a, ∀ x y, F x + G y = c * (x + y) + a := by
  let c := t 0 / u 0
  have hc : 0 < c := div_pos (ht 0) (hu 0)
  have hs (s) : deriv F s = c ∧ deriv G s = c := by
    constructor <;> apply (eq_div_iff (hu 0).ne').2
    · simpa [mul_comm] using (hheat 0 s).1
    · simpa [mul_comm] using (hheat 0 s).2
  refine ⟨c, hc, fun θ => (eq_div_iff hc.ne').2 ?_, F 0 + G 0, ?_⟩
  · simpa [(hs 0).1] using (hheat θ 0).1
  · have affine (f : ℝ → ℝ) (hf : Differentiable ℝ f) (hd : ∀ s, deriv f s = c) (x : ℝ) :
        f x - c * x = f 0 := by
      have h (s) : HasDerivAt (fun z => f z - c * z) 0 s := by
        simpa [hd] using (hf s).hasDerivAt.fun_sub ((hasDerivAt_id s).const_mul c)
      simpa using is_const_of_deriv_eq_zero (fun s => (h s).differentiableAt)
        (fun s => (h s).deriv) x 0
    intro x y
    linear_combination affine F hF (fun s => (hs s).1) x + affine G hG (fun s => (hs s).2) y

/-! ## Link to the Clausius inequality

Carathéodory's integrating denominator `T` and entropy `S` reproduce the Clausius
result that reversible cycles carry zero reduced heat: exactness `dS = δQ_rev/T`
makes `∮ δQ_rev/T = ∮ dS = 0` by the fundamental theorem of calculus, consistent
with `ClausiusInequality.integral_reversible_cycle_eq_zero`. -/

open FormalChem.Thermodynamics.ClausiusInequality in
/-- A primitive of reduced heat closes precisely when its cyclic integral vanishes. -/
theorem clausius_cycle_zero_iff_entropy_closed (p : HeatPath) (S : ℝ → ℝ)
    (hS : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt S (p.heatRate t / (p.temperature t).val) t) :
    (∫ t in (0 : ℝ)..1, p.heatRate t / (p.temperature t).val) = 0 ↔ S 1 = S 0 := by
  have hc := p.heatRate.continuous.div (continuous_subtype_val.comp p.temperature.continuous)
    (fun t => (p.temperature t).property.ne')
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hS (hc.intervalIntegrable 0 1), sub_eq_zero]

open FormalChem.Thermodynamics.ClausiusInequality in
/-- A closed entropy primitive gives the reversible Clausius equality. -/
theorem clausius_reversible_cycle_zero (p : HeatPath) (S : ℝ → ℝ)
    (hS : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt S (p.heatRate t / (p.temperature t).val) t)
    (hclosed : S 1 = S 0) :
    (∫ t in (0 : ℝ)..1, p.heatRate t / (p.temperature t).val) = 0 :=
  (clausius_cycle_zero_iff_entropy_closed p S hS).2 hclosed

open FormalChem.Thermodynamics.ClausiusInequality in
/-- For an operationally reversible cycle, a primitive of reduced heat returns
to its initial value. The upstream Clausius equality supplies the integral. -/
theorem clausius_entropy_closed_of_reversible {State : Type*} (M : ModelAssumptions State)
    {a : State} (p : HeatPath) (hr : LimitReversible M a a p.exchange) (S : ℝ → ℝ)
    (hS : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt S (p.heatRate t / (p.temperature t).val) t) :
    S 1 = S 0 :=
  (clausius_cycle_zero_iff_entropy_closed p S hS).1 (integral_reversible_cycle_eq_zero M p hr)

end

end FormalChem.Thermodynamics.CaratheodoryIntegrability
