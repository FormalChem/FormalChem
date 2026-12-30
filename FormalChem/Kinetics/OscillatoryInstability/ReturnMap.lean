module

public import FormalChem.Kinetics.OscillatoryInstability.NormalForm
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Trapping polygons and the two-crossing return map

## Physical Scope
- Quantities use the units and types declared by this module.
- Positivity and regularity hypotheses mark its admissible regime.
- Equations follow the stated coordinates and constitutive conventions.
- Results cover the finite or asymptotic regime in their hypotheses.
- Behavior outside those hypotheses is not inferred by these results.
-/

@[expose] public section

noncomputable section

namespace FormalChem.Kinetics.OscillatoryInstability

open Chemlib.Dynamics FormalChem.Dynamics Brusselator Set Filter Topology
open scoped NNReal

open PoincareBendixson LaSalle BendixsonDulac

/-- Left, bottom, top, and diagonal faces of a trapping polygon. -/
structure Polygon (A B : ℝ) where
  /-- Lower bound on the first concentration. -/
  left : ℝ
  /-- Lower bound on the second concentration. -/
  bottom : ℝ
  /-- Upper bound on the second concentration. -/
  top : ℝ
  /-- Upper bound on the concentration sum. -/
  cap : ℝ
  left_pos : 0 < left
  bottom_pos : 0 < bottom
  feed_in : (B+1)*left < A
  bottom_in : cap*bottom < B
  top_in : B < left*top
  cap_in : A + top < cap
  top_pos : 0 < top

/-- Region bounded by three coordinate faces and an upper bound on their sum. -/
def trappingPolygon {A B : ℝ} (P : Polygon A B) : Set (ℝ × ℝ) :=
  {z | P.left ≤ z.1 ∧ P.bottom ≤ z.2 ∧ z.2 ≤ P.top ∧ z.1 + z.2 ≤ P.cap}

/-- Construct an inward-pointing polygon for positive feed parameters. -/
def positiveTrap {A B : ℝ} (hA : 0 < A) (hB : 0 < B) : Polygon A B := by
  let l := A/(2*(B+1))
  let H := (B+1)/l
  let D := A+H+1
  have hl : 0 < l := by dsimp [l]; positivity
  have hH : 0 < H := by dsimp [H]; positivity
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨l, B/(2*D), H, D, hl, by positivity, ?_, ?_, ?_, by dsimp [D]; linarith, hH⟩
  · dsimp [l]
    field_simp
    nlinarith
  · rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith [mul_pos hD hB]
  · dsimp [H]
    field_simp
    nlinarith

variable {A B : ℝ}

private theorem closed_polygon (P : Polygon A B) : IsClosed (trappingPolygon P) := by
  exact (isClosed_le continuous_const continuous_fst).inter
    ((isClosed_le continuous_const continuous_snd).inter
    ((isClosed_le continuous_snd continuous_const).inter
    (isClosed_le (continuous_fst.add continuous_snd) continuous_const)))

/-- The trapping polygon is compact. -/
theorem compact_polygon (P : Polygon A B) : IsCompact (trappingPolygon P) := by
  apply (isCompact_Icc (α := ℝ) (a := P.left) (b := P.cap)).prod (isCompact_Icc
      (a := P.bottom) (b := P.top))
    |>.of_isClosed_subset (closed_polygon P)
  intro z ⟨hl,hb,ht,hc⟩
  exact ⟨⟨hl, by linarith [P.bottom_pos]⟩, hb, ht⟩

/-- The equilibrium lies in the interior of the trapping polygon. -/
theorem steadyState_interior (hA : 0 < A) (hB : 0 < B) (P : Polygon A B) :
    (A,B/A) ∈ interior (trappingPolygon P) := by
  have hl : P.left < A := by nlinarith [P.feed_in, mul_pos hB P.left_pos]
  have hD : A < P.cap := by linarith [P.cap_in, P.top_pos]
  have hb : P.bottom < B/A := (lt_div_iff₀ hA).mpr (by
    nlinarith [P.bottom_in, mul_pos (sub_pos.mpr hD) P.bottom_pos])
  have ht : B/A < P.top := (div_lt_iff₀ hA).mpr (by
    nlinarith [P.top_in, mul_pos (sub_pos.mpr hl) P.top_pos])
  apply mem_interior_iff_mem_nhds.mpr
  have ho : IsOpen {z : ℝ × ℝ | P.left < z.1 ∧ P.bottom < z.2 ∧ z.2 < P.top ∧ z.1+z.2 < P.cap} :=
    (isOpen_lt continuous_const continuous_fst).inter ((isOpen_lt continuous_const
        continuous_snd).inter
    ((isOpen_lt continuous_snd continuous_const).inter (isOpen_lt
        (continuous_fst.add continuous_snd)
      continuous_const)))
  exact mem_of_superset (ho.mem_nhds (show (A, B/A) ∈ _ from ⟨hl, hb, ht, by
      dsimp; linarith [P.cap_in]⟩))
    (fun _ ⟨a,b,c,d⟩ => ⟨a.le,b.le,c.le,d.le⟩)

/-- The velocity points inward on each face of the polygon. -/
theorem inward_velocity (P : Polygon A B) {z : ℝ × ℝ} (hz : z ∈ trappingPolygon P) :
    let v := velocity A B z
    (z.1 = P.left → 0 < v.1) ∧ (z.2 = P.bottom → 0 < v.2) ∧
    (z.2 = P.top → v.2 < 0) ∧ (z.1+z.2 = P.cap → v.1+v.2 < 0) := by
  obtain ⟨hl,hb,ht,hc⟩ := hz
  have hx := P.left_pos.trans_le hl
  have hy := P.bottom_pos.trans_le hb
  simp only [velocity, field, Matrix.cons_val_zero, Matrix.cons_val_one]
  refine ⟨fun e => ?_, fun e => ?_, fun e => ?_, fun e => ?_⟩
  · rw [e]
    nlinarith [P.feed_in, mul_nonneg (sq_nonneg P.left) hy.le]
  · have h : z.1*P.bottom < B := (mul_le_mul_of_nonneg_right (by linarith : z.1 ≤ P.cap)
      P.bottom_pos.le).trans_lt P.bottom_in
    nlinarith [mul_pos hx (sub_pos.mpr h), e ▸ le_refl z.2]
  · have h := P.top_in.trans_le (mul_le_mul_of_nonneg_right hl P.top_pos.le)
    rw [e]
    nlinarith [mul_pos hx (sub_pos.mpr h)]
  · linarith [P.cap_in]

theorem stays_above {f : ℝ → ℝ} {v l t : ℝ} (h : HasDerivWithinAt f v (Ioi t) t)
    (hs : l ≤ f t) (hb : l = f t → 0 < v) : ∀ᶠ s in 𝓝[>] t, l ≤ f s := by
  rcases hs.lt_or_eq with hl | he
  · exact (h.continuousWithinAt.tendsto.eventually (Ioi_mem_nhds hl)).mono fun _ hh => le_of_lt hh
  · have lim := (hasDerivWithinAt_iff_tendsto_slope' (by simp : t ∉ Ioi t)).mp h
    filter_upwards [lim.eventually (Ioi_mem_nhds (hb he)),
        self_mem_nhdsWithin] with s hv (ht : t < s)
    rw [slope_def_field] at hv
    change 0 < (f s - f t)/(s-t) at hv
    have := (div_pos_iff_of_pos_right (sub_pos.mpr ht)).mp hv
    linarith

/-- Every forward solution segment, including one starting at a vertex, stays
inside the compact polygon. -/
private theorem polygon_invariant_along (P : Polygon A B) {z : ℝ → ℝ × ℝ} {T : ℝ}
    (cc : ContinuousOn z (Icc 0 T))
    (hz : ∀ t ∈ Icc 0 T, z t ∈ trappingPolygon P → HasDerivWithinAt z (velocity A B
        (z t)) (Icc 0 T) t)
    (hi : z 0 ∈ trappingPolygon P) : MapsTo z (Icc 0 T) (trappingPolygon P) := by
  have closed : IsClosed ((z ⁻¹' trappingPolygon P) ∩ Icc 0 T) := by
    rw [inter_comm]
    exact cc.preimage_isClosed_of_isClosed isClosed_Icc (closed_polygon P)
  apply closed.Icc_subset_of_forall_mem_nhdsWithin hi
  rintro t ⟨ht,hs⟩
  have d := (hz t (Ico_subset_Icc_self hs) ht).mono_of_mem_nhdsWithin (Icc_mem_nhdsGT_of_mem hs)
  have dx := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t d
  have dy := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t d
  obtain ⟨hl,hb,hu,hc⟩ := inward_velocity P ht
  obtain ⟨a,b,c,e⟩ := ht
  have l := stays_above dx a (fun eq => hl eq.symm)
  have b' := stays_above dy b (fun eq => hb eq.symm)
  have u := stays_above dy.neg (neg_le_neg c) (fun eq => neg_pos.mpr (hu (by simpa using eq.symm)))
  have cap := stays_above (dx.add dy).neg (neg_le_neg e)
    (fun eq => neg_pos.mpr (hc (neg_injective eq.symm)))
  filter_upwards [l,b',u,cap] with s h₁ h₂ h₃ h₄
  exact ⟨h₁,h₂,neg_le_neg_iff.mp h₃,neg_le_neg_iff.mp h₄⟩

/-- Trajectories starting in the polygon remain inside it. -/
theorem polygon_invariant (P : Polygon A B) {z : ℝ → ℝ × ℝ} {T : ℝ}
    (hz : ∀ t ∈ Icc 0 T, HasDerivWithinAt z (velocity A B (z t)) (Icc 0 T) t)
    (hi : z 0 ∈ trappingPolygon P) : MapsTo z (Icc 0 T) (trappingPolygon P) :=
  polygon_invariant_along P (fun t ht => (hz t ht).continuousWithinAt) (fun t ht _ => hz t ht) hi

/-- A bounded Lipschitz extension agrees with the polynomial kinetics on the
entire trapping polygon. -/
theorem bounded_extension {S : Set (ℝ × ℝ)} (compact : IsCompact S) (A B : ℝ) :
    ∃ (F : (ℝ × ℝ) → ℝ × ℝ) (K L : ℝ≥0), EqOn F (velocity A B) S ∧
      LipschitzWith K F ∧ ∀ x, ‖F x‖ ≤ L := by
  obtain ⟨R,hR,hs⟩ := compact.isBounded.subset_closedBall_lt 0 (0 : ℝ × ℝ)
  let b : ContDiffBump (0 : ℝ × ℝ) := ⟨R,R+1,hR,by linarith⟩
  let F := fun z => b z • velocity A B z
  have hv : ContDiff ℝ 1 (velocity A B) := by
    change ContDiff ℝ 1 (fun z : ℝ × ℝ => (A-(B+1)*z.1+z.1^2*z.2,B*z.1-z.1^2*z.2))
    fun_prop
  have hf : ContDiff ℝ 1 F := b.contDiff.smul hv
  have hsupp : HasCompactSupport F := b.hasCompactSupport.smul_right
  obtain ⟨K,hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hsupp hf one_ne_zero
  obtain ⟨L,hL⟩ := hsupp.exists_bound_of_continuous hf.continuous
  exact ⟨F,K,L.toNNReal,fun z hz => by simp [F,b.one_of_mem_closedBall (hs hz)],hK,
    fun z => (hL z).trans (Real.le_coe_toNNReal L)⟩

/-- Glue finite Picard solutions on increasing time and initial-state boxes. -/
theorem complete_model {F : (ℝ × ℝ) → ℝ × ℝ} {K L : ℝ≥0} (lip : LipschitzWith K F)
    (bounded : ∀ x, ‖F x‖ ≤ L) : Nonempty (LaSalle.FlowModel F) := by
  let box (n : ℝ≥0) := Metric.closedBall (0 : ℝ × ℝ) n ×ˢ Icc (-(n:ℝ)) n
  have segment (n : ℝ≥0) : ∃ γ : (ℝ × ℝ) × ℝ → ℝ × ℝ, ContinuousOn γ (box n) ∧
      ∀ x ∈ Metric.closedBall (0 : ℝ × ℝ) n, γ (x,0) = x ∧
      ∀ t ∈ Icc (-(n:ℝ)) n, HasDerivWithinAt (fun s => γ (x, s)) (F (γ (x,
          t))) (Icc (-(n:ℝ)) n) t := by
    let t₀ : Icc (-(n:ℝ)) n := ⟨0,neg_nonpos.mpr n.coe_nonneg,n.coe_nonneg⟩
    have pic : IsPicardLindelof (fun _ => F) t₀ 0 (L*n+n) n L K :=
      ⟨fun _ _ => lip.lipschitzOnWith,fun _ _ => continuousOn_const,fun _ _ x _ => bounded x,
        by simp [t₀]⟩
    obtain ⟨γ,h,hc⟩ := pic.exists_forall_mem_closedBall_eq_hasDerivWithinAt_continuousOn
    exact ⟨γ,hc,h⟩
  choose γ cont sol using segment
  have deriv' {n : ℝ≥0} {x : ℝ × ℝ} (hx : ‖x‖ ≤ n) {t : ℝ} (ht : |t| < n) :
      HasDerivAt (fun s => γ n (x,s)) (F (γ n (x,t))) t := by
    obtain ⟨hl,hu⟩ := abs_lt.mp ht
    exact ((sol n x (by simpa using hx)).2 t ⟨hl.le,hu.le⟩).hasDerivAt (Icc_mem_nhds hl hu)
  have overlap {n m : ℝ≥0} {x : ℝ × ℝ} (hn : ‖x‖ ≤ n) (hm : ‖x‖ ≤ m) {t : ℝ}
      (ht : |t| < n) (hs : |t| < m) : γ n (x,t) = γ m (x,t) := by
    let a : ℝ := min (n:ℝ) m
    have hpos : 0 < a := (abs_nonneg t).trans_lt (lt_min ht hs)
    have ineq {s : ℝ} (h : s ∈ Ioo (-a) a) := abs_lt.mpr h
    apply ODE_solution_unique_of_mem_Ioo (v := fun _ => F) (s := fun _ => univ)
      (fun _ _ => lip.lipschitzOnWith) (t₀ := 0) (show 0 ∈ Ioo (-a) a from ⟨neg_lt_zero.mpr hpos,
          hpos⟩)
      (fun _ h => ⟨deriv' hn ((ineq h).trans_le (min_le_left ..)), trivial⟩)
      (fun _ h => ⟨deriv' hm ((ineq h).trans_le (min_le_right ..)), trivial⟩)
      (((sol n x (by simpa using hn)).1).trans ((sol m x (by simpa using hm)).1).symm)
      (abs_lt.mp (lt_min ht hs))
  let size := fun x : (ℝ × ℝ) × ℝ => ‖x.1‖₊ + ‖x.2‖₊ + 1
  let ψ := fun x : (ℝ × ℝ) × ℝ => γ (size x) x
  have local_eq {x : (ℝ × ℝ) × ℝ} {n : ℝ≥0} (h₁ : ‖x.1‖ < n) (h₂ : |x.2| < n) :
      ψ =ᶠ[𝓝 x] γ n := by
    filter_upwards [(continuous_fst.norm.continuousAt.eventually_lt_const h₁),
      (continuous_snd.abs.continuousAt.eventually_lt_const h₂)] with p h₁' h₂'
    apply overlap _ h₁'.le _ h₂' <;> dsimp [size] <;>
      linarith [norm_nonneg p.1, abs_nonneg p.2, Real.norm_eq_abs p.2]
  have large (x : (ℝ × ℝ) × ℝ) : ‖x.1‖ < size x ∧ |x.2| < size x := by
    dsimp [size]; constructor <;> linarith [norm_nonneg x.1, abs_nonneg x.2]
  have cp : Continuous ψ := continuous_iff_continuousAt.mpr fun x => by
    obtain ⟨hx,ht⟩ := large x
    apply ContinuousAt.congr_of_eventuallyEq _ (local_eq hx ht)
    apply (cont _).continuousAt
    exact prod_mem_nhds (Metric.closedBall_mem_nhds_of_mem (by simpa using hx))
      (Icc_mem_nhds (abs_lt.mp ht).1 (abs_lt.mp ht).2)
  have dψ (x : ℝ × ℝ) (t : ℝ) : HasDerivAt (fun s => ψ (x,s)) (F (ψ (x,t))) t := by
    obtain ⟨hx,ht⟩ := large (x,t)
    apply (deriv' hx.le ht).congr_of_eventuallyEq
    exact (local_eq hx ht).comp_tendsto (continuous_const.prodMk continuous_id).continuousAt.tendsto
  have zero (x : ℝ × ℝ) : ψ (x,0) = x := (sol _ x (by simpa using (large (x,0)).1.le)).1
  refine ⟨⟨⟨fun t x => ψ (x,t),cp.comp continuous_swap,fun t s x => ?_,zero⟩, dψ⟩⟩
  have d (u : ℝ) : HasDerivAt (fun v => ψ (x,v+s)) (F (ψ (x,u+s))) u := by
    exact (dψ x (u+s)).comp_add_const u s
  exact congrFun (ODE_solution_unique_univ (v := fun _ => F) (s := fun _ => univ)
    (fun _ => lip.lipschitzOnWith) (fun u => ⟨d u,trivial⟩)
    (fun u => ⟨dψ (ψ (x,s)) u,trivial⟩) (t₀ := 0) (by simp [zero])) t

/-- Each initial state in the polygon has a forward trajectory of the
unmodified mass-action field. -/
theorem forward_existence (P : Polygon A B) {x : ℝ × ℝ} (hx : x ∈ trappingPolygon P) :
    ∃ z : ℝ → ℝ × ℝ, z 0 = x ∧ MapsTo z (Ici 0) (trappingPolygon P) ∧
      ∀ t ≥ 0, HasDerivAt z (velocity A B (z t)) t := by
  obtain ⟨F,K,L,eq,hk,hl⟩ := bounded_extension (compact_polygon P) A B
  obtain ⟨m⟩ := complete_model hk hl
  have stay {t : ℝ} (ht : 0 ≤ t) : m.flow t x ∈ trappingPolygon P :=
    polygon_invariant_along P (fun u _ => (m.solves x u).continuousAt.continuousWithinAt)
      (fun u _ hu => (m.solves x u).hasDerivWithinAt.congr_deriv (eq hu))
      (by simpa using hx) (right_mem_Icc.mpr ht)
  exact ⟨_,m.flow.map_zero_apply x,fun _ ht => stay ht,
    fun t ht => (m.solves x t).congr_deriv (eq (stay ht))⟩

private theorem compact_orbit_crosses {F : (ℝ × ℝ) → ℝ × ℝ}
    (m : LaSalle.FlowModel F) {K : Set (ℝ × ℝ)} (hK : IsCompact K)
    (inv : IsForwardInvariant m.flow K) (reg : ∀ x ∈ K, F x ≠ 0)
    (eq : EqOn F (velocity A B) K) {x : ℝ × ℝ} (hx : x ∈ K) {σ : ℝ} (hs : σ ≠ 0) :
    ∃ t ≥ (0 : ℝ), σ * ((m.flow t x).1-A) < 0 := by
  by_contra! hn
  let S := omega m.flow x
  obtain ⟨ne,compact,_,invar⟩ := omega_properties hK (fun _ ht => inv ht hx)
  have sub : S ⊆ K := fun p hp => hK.isClosed.mem_of_mapClusterPt
    ((mem_omegaLimit_singleton_iff_mapClusterPt atTop m.flow x p).mp hp)
    ((eventually_ge_atTop 0).mono fun _ ht => inv ht hx)
  have sign (p : ℝ × ℝ) (hp : p ∈ S) : 0 ≤ σ*(p.1-A) := by
    have cl : IsClosed {z : ℝ × ℝ | 0 ≤ σ*(z.1-A)} := isClosed_le continuous_const (by fun_prop)
    exact cl.mem_of_mapClusterPt ((mem_omegaLimit_singleton_iff_mapClusterPt atTop
        m.flow x p).mp hp)
      ((eventually_ge_atTop 0).mono hn)
  let total := fun p : ℝ × ℝ => σ*(p.1+p.2)
  obtain ⟨p, hp, lo⟩ := compact.exists_isMinOn ne (show Continuous total by
      unfold total; fun_prop).continuousOn
  let z := fun t => m.flow t p
  have valid (t : ℝ) := sub (invar t hp)
  have sol (t : ℝ) := (m.solves p t).congr_deriv (eq (valid t))
  have ds (t : ℝ) : HasDerivAt (fun s => total (z s)) (-(σ*((z t).1-A))) t := by
    have d₁ := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (sol t)
    have d₂ := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (sol t)
    apply ((d₁.add d₂).const_mul σ).congr_deriv
    simp [velocity,field,z]
    ring
  have anti := antitone_of_hasDerivAt_nonpos ds (fun t => neg_nonpos.mpr (sign _ (invar t hp)))
  have eql (t : ℝ) (ht : 0 ≤ t) : total (z t) = total p :=
    le_antisymm (by simpa [z] using anti ht) (lo (invar t hp))
  have fst (t : ℝ) (ht : 0 < t) : (z t).1 = A := by
    have ev : (fun s => total (z s)) =ᶠ[𝓝 t] fun _ => total p :=
      Filter.mem_of_superset (Ioi_mem_nhds ht) fun s h => eql s (le_of_lt h)
    have zero := ((ds t).congr_of_eventuallyEq ev.symm).unique (hasDerivAt_const t (total p))
    exact sub_eq_zero.mp ((mul_eq_zero.mp (neg_eq_zero.mp zero)).resolve_left hs)
  have constant : z =ᶠ[𝓝 (1:ℝ)] fun _ => z 1 := by
    filter_upwards [Ioi_mem_nhds (zero_lt_one : (0:ℝ)<1)] with t (ht : 0<t)
    have he := mul_left_cancel₀ hs (show σ*((z t).1+(z t).2) = σ*((z 1).1+(z 1).2) from
      (eql t ht.le).trans (eql 1 zero_le_one).symm)
    exact Prod.ext ((fst t ht).trans (fst 1 zero_lt_one).symm) (by
        linarith [fst t ht, fst 1 zero_lt_one])
  exact reg _ (valid 1) ((m.solves p 1).unique ((hasDerivAt_const 1
      (z 1)).congr_of_eventuallyEq constant))

/-- A downward zero between opposite signs, allowing a horizontal tangent. -/
private theorem downward_zero {f g : ℝ → ℝ} (h : ∀ t, HasDerivAt f (g t) t)
    {a b : ℝ} (hab : a < b) (ha : 0 < f a) (hb : f b < 0) :
    ∃ t ∈ Ioo a b, f t = 0 ∧ g t ≤ 0 := by
  let Z := Icc a b ∩ f ⁻¹' {0}
  have cf := continuous_iff_continuousAt.mpr (fun t => (h t).continuousAt)
  have comp : IsCompact Z := isCompact_Icc.inter_right (isClosed_singleton.preimage cf)
  obtain ⟨u, hu, he⟩ := intermediate_value_Icc' hab.le cf.continuousOn
      (show 0 ∈ Icc (f b) (f a) from ⟨hb.le, ha.le⟩)
  obtain ⟨t,ht,least⟩ := comp.exists_isLeast (show Z.Nonempty from ⟨u,hu,he⟩)
  have zero : f t = 0 := ht.2
  have at' : a < t := lt_of_le_of_ne ht.1.1 (fun e => ha.ne' (e ▸ zero))
  have tb : t < b := lt_of_le_of_ne ht.1.2 (fun e => hb.ne (e ▸ zero))
  refine ⟨t,⟨at',tb⟩,zero,le_of_not_gt fun pos => ?_⟩
  have lim := (hasDerivWithinAt_iff_tendsto_slope' (by simp : t ∉ Iio t)).mp (h t).hasDerivWithinAt
  obtain ⟨s,hv,hs⟩ := ((lim.eventually (Ioi_mem_nhds pos)).and (Ioo_mem_nhdsLT at')).exists
  rw [slope_def_field,zero,sub_zero] at hv
  have neg : f s < 0 := (div_pos_iff.mp hv).resolve_left (fun hh => (sub_neg.mpr hs.2).not_gt hh.2)
    |>.1
  obtain ⟨w,hw,hw'⟩ := intermediate_value_Icc' hs.1.le cf.continuousOn
    (show 0 ∈ Icc (f s) (f a) from ⟨neg.le,ha.le⟩)
  exact (least (show w ∈ Z from ⟨⟨hw.1, hw.2.trans (hs.2.le.trans tb.le)⟩,
      hw'⟩)).not_gt (hw.2.trans_lt hs.2)

private def downHits {X : Type*} (f g : X × ℝ → ℝ) (x : X) : Set ℝ :=
  {t | 0 ≤ t ∧ f (x,t) = 0 ∧ g (x,t) ≤ 0}

private def downTime {X : Type*} (f g : X × ℝ → ℝ) (x : X) : ℝ := sInf (downHits f g x)

private theorem downTime_least {X : Type*} [TopologicalSpace X] {f g : X × ℝ → ℝ}
    (cf : Continuous f) (cg : Continuous g) {x : X} (ne : (downHits f g x).Nonempty) :
    IsLeast (downHits f g x) (downTime f g x) := by
  have cl : IsClosed (downHits f g x) := isClosed_Ici.inter
    ((isClosed_eq (cf.comp (continuous_const.prodMk continuous_id)) continuous_const).inter
    (isClosed_le (cg.comp (continuous_const.prodMk continuous_id)) continuous_const))
  have bd : BddBelow (downHits f g x) := ⟨0,fun _ ht => ht.1⟩
  exact ⟨cl.csInf_mem ne bd, fun _ ht => csInf_le bd ht⟩

/-- Continuity of a first downward hit. Compactness excludes earlier hits
under perturbation. Transversality gives bracketing signs at the hit. -/
private theorem continuous_downTime {X : Type*} [TopologicalSpace X] {f g : X × ℝ → ℝ}
    (cf : Continuous f) (cg : Continuous g)
    (der : ∀ x t, HasDerivAt (fun s => f (x, s)) (g (x, t)) t)
    {x : X} (ne : (downHits f g x).Nonempty)
    (ht : 0 < downTime f g x) (neg : g (x, downTime f g x) < 0) :
    ContinuousAt (downTime f g) x := by
  let T := downTime f g x
  have least := downTime_least cf cg ne
  have zero : f (x,T) = 0 := least.1.2.1
  have early (u : ℝ) (hu : T < u) : ∀ᶠ y in 𝓝 x, ∃ s ∈ downHits f g y, s < u := by
    have d := (der x T).tendsto_slope
    have ev := d.eventually (Iio_mem_nhds neg)
    obtain ⟨a,ha,ha'⟩ := ((ev.filter_mono (nhdsLT_le_nhdsNE _)).and (Ioo_mem_nhdsLT ht)).exists
    obtain ⟨b,hb,hb'⟩ := ((ev.filter_mono (nhdsGT_le_nhdsNE _)).and (Ioo_mem_nhdsGT hu)).exists
    rw [slope_def_field,zero,sub_zero] at ha hb
    have pos : 0 < f (x, a) := ((div_neg_iff.mp ha).resolve_right (fun h =>
        ha'.2.not_gt (sub_pos.mp h.2))).1
    have neg' : f (x, b) < 0 := ((div_neg_iff.mp hb).resolve_left (fun h =>
        hb'.1.not_gt (sub_neg.mp h.2))).1
    filter_upwards [((cf.comp (continuous_id.prodMk
        continuous_const)).continuousAt.tendsto.eventually
      (Ioi_mem_nhds pos)), ((cf.comp (continuous_id.prodMk
          continuous_const)).continuousAt.tendsto.eventually
      (Iio_mem_nhds neg'))] with y h₁ h₂
    obtain ⟨s,hs,e,g'⟩ := downward_zero (der y) (ha'.2.trans hb'.1) h₁ h₂
    have mem : s ∈ downHits f g y := ⟨(ha'.1.trans hs.1).le,e,g'⟩
    exact ⟨s,mem,hs.2.trans hb'.2⟩
  apply tendsto_order.mpr
  constructor
  · intro l hl
    have avoid : ∀ᶠ y in 𝓝 x, ∀ t ∈ Icc 0 l, f (y,t) ≠ 0 ∨ 0 < g (y,t) := by
      apply isCompact_Icc.eventually_forall_of_forall_eventually
      intro t ht'
      have ho : IsOpen {w | f w ≠ 0 ∨ 0 < g w} :=
        (isOpen_ne_fun cf (continuous_const (y := (0:ℝ)))).union (isOpen_lt
            (continuous_const (y := (0:ℝ))) cg)
      apply ho.mem_nhds
      change f (x,t) ≠ 0 ∨ 0 < g (x,t)
      by_contra! h
      exact (least.2 (show t ∈ downHits f g x from ⟨ht'.1,h⟩)).not_gt (ht'.2.trans_lt hl)
    filter_upwards [avoid,early (T+1) (by linarith)] with y hy ⟨s,hits,_⟩
    have mem := (downTime_least cf cg ⟨s,hits⟩).1
    exact lt_of_not_ge fun h => (hy _ ⟨mem.1, h⟩).elim (fun hn => hn mem.2.1) (fun hp =>
        hp.not_ge mem.2.2)
  · intro u hu
    filter_upwards [early u hu] with y ⟨s,mem,hs⟩
    exact ((downTime_least cf cg ⟨s,mem⟩).2 mem).trans_lt hs

private theorem section_velocity (hA : 0 < A) (B y : ℝ) :
    (velocity A B (A,y)).1 = A^2*(y-B/A) := by
  simp [velocity,field]
  field_simp
  ring

/-! The total concentration increases on the left of x=A and decreases on
the right. A compact equilibrium-free orbit therefore crosses the line in both
directions. Every hit is transverse since its x-speed is A²(y−B/A). -/

private def sectionHeight (A σ : ℝ) {F : (ℝ × ℝ) → ℝ × ℝ} (m : LaSalle.FlowModel F)
    (p : (ℝ × ℝ) × ℝ) : ℝ := σ*((m.flow p.2 p.1).1-A)

private def sectionSpeed (σ : ℝ) {F : (ℝ × ℝ) → ℝ × ℝ} (m : LaSalle.FlowModel F)
    (p : (ℝ × ℝ) × ℝ) : ℝ := σ*(F (m.flow p.2 p.1)).1

private def nextTime (A σ : ℝ) {F : (ℝ × ℝ) → ℝ × ℝ} (m : LaSalle.FlowModel F) :=
  downTime (sectionHeight A σ m) (sectionSpeed σ m)

private def nextPoint (A σ : ℝ) {F : (ℝ × ℝ) → ℝ × ℝ} (m : LaSalle.FlowModel F)
    (x : ℝ × ℝ) := m.flow (nextTime A σ m x) x

private theorem opposite_section {F : (ℝ × ℝ) → ℝ × ℝ} (hA : 0 < A) (m : LaSalle.FlowModel F)
    (cF : Continuous F) {K : Set (ℝ × ℝ)} (hK : IsCompact K) (inv : IsForwardInvariant m.flow K)
    (reg : ∀ x ∈ K, F x ≠ 0) (eq : EqOn F (velocity A B) K)
    {x : ℝ × ℝ} (hx : x ∈ K) (xa : x.1 = A) {σ : ℝ} (up : 0 < σ * (x.2 - B / A)) :
    let T := nextTime A σ m x
    let y := nextPoint A σ m x
    0 < T ∧ y ∈ K ∧ y.1 = A ∧ σ*(y.2-B/A) < 0 ∧ ContinuousAt (nextPoint A σ m) x := by
  let f := sectionHeight A σ m
  let g := sectionSpeed σ m
  let T := nextTime A σ m x
  let y := nextPoint A σ m x
  have cf : Continuous f := by unfold f sectionHeight; fun_prop
  have cg : Continuous g := by unfold g sectionSpeed; fun_prop
  have d (w : ℝ × ℝ) (t : ℝ) : HasDerivAt (fun s => f (w,s)) (g (w,t)) t :=
    (((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t
        (m.solves w t)).sub_const A).const_mul σ
  have sign {v : ℝ × ℝ} (hv : v ∈ K) (h : v.1 = A) :
      σ*(F v).1 = A^2*(σ*(v.2-B/A)) := by
    rw [eq hv, show v = (A,v.2) by exact Prod.ext h rfl, section_velocity hA]
    ring
  have hs : σ ≠ 0 := left_ne_zero_of_mul (ne_of_gt up)
  have zero : f (x,0) = 0 := by simp [f, sectionHeight,xa]
  have sp : 0 < g (x,0) := by simpa [g,sectionSpeed,sign hx xa] using mul_pos (sq_pos_of_pos hA) up
  obtain ⟨b,hb,bneg⟩ := compact_orbit_crosses m hK inv reg eq hx hs
  change f (x,b) < 0 at bneg
  have hb' := lt_of_le_of_ne hb (fun e => bneg.ne (e ▸ zero))
  have lim := (d x 0).tendsto_slope
  obtain ⟨a,ha,ha'⟩ := (((lim.eventually (Ioi_mem_nhds sp)).filter_mono
    (nhdsGT_le_nhdsNE _)).and (Ioo_mem_nhdsGT hb')).exists
  rw [slope_def_field,zero,sub_zero,sub_zero] at ha
  have ha'pos := (div_pos_iff_of_pos_right ha'.1).mp ha
  obtain ⟨v,hv,hit,sgn⟩ := downward_zero (d x) ha'.2 ha'pos bneg
  have ne : (downHits f g x).Nonempty := ⟨v,(ha'.1.trans hv.1).le,hit,sgn⟩
  have mem := (downTime_least cf cg ne).1
  have hT : 0 < T := lt_of_le_of_ne mem.1 (fun e => sp.not_ge (e ▸ mem.2.2))
  have hy : y ∈ K := inv hT.le hx
  have ya : y.1 = A := sub_eq_zero.mp ((mul_eq_zero.mp mem.2.1).resolve_left hs)
  have nz : y.2 ≠ B/A := fun hy' => reg y hy ((eq hy).trans ((velocity_zero_iff hA B y).2
      (Prod.ext ya hy')))
  have neg : σ*(y.2-B/A) < 0 := by
    have bound : σ*(F y).1 ≤ 0 := mem.2.2
    rw [sign hy ya] at bound
    exact lt_of_le_of_ne (nonpos_of_mul_nonpos_right bound (sq_pos_of_pos hA))
        (mul_ne_zero hs (sub_ne_zero.mpr nz))
  have gone : g (x,T) < 0 := (sign hy ya).trans_lt (mul_neg_of_pos_of_neg (sq_pos_of_pos hA) neg)
  have cont := continuous_downTime cf cg d ne hT gone
  exact ⟨hT,hy,ya,neg,m.flow.cont'.continuousAt.comp (cont.prodMk continuousAt_id)⟩

theorem invariant_for_extension {F : (ℝ × ℝ) → ℝ × ℝ} (m : LaSalle.FlowModel F)
    (P : Polygon A B) {K : Set (ℝ × ℝ)} (sub : K ⊆ trappingPolygon P)
    (agree : EqOn F (velocity A B) (trappingPolygon P))
    (inv : ∀ {T : ℝ} {z : ℝ → ℝ × ℝ}, z 0 ∈ K →
      FirstIntegrals.IsTrajectoryOn (velocity A B) z (Icc 0 T) → MapsTo z (Icc 0 T) K) :
    IsForwardInvariant m.flow K := by
  intro t ht z hz
  have sol (s : ℝ) := m.solves z s
  have init : m.flow 0 z ∈ K := by simpa using hz
  have outer := polygon_invariant_along (T := t) P
    (fun s _ => (sol s).continuousAt.continuousWithinAt)
    (fun s _ hs => (sol s).hasDerivWithinAt.congr_deriv (agree hs)) (sub init)
  exact inv init (fun s hs => (sol s).hasDerivWithinAt.congr_deriv (agree (outer hs)))
      (right_mem_Icc.mpr ht)

/-- An ascending section interval in a compact regular invariant set gives
a periodic orbit by the intermediate value theorem for its return map. -/
theorem cycle_of_section (hA : 0 < A) {F : (ℝ × ℝ) → ℝ × ℝ} (m : LaSalle.FlowModel F)
    (cF : Continuous F) {K : Set (ℝ × ℝ)} (hK : IsCompact K) (inv : IsForwardInvariant m.flow K)
    (reg : ∀ x ∈ K, F x ≠ 0) (eq : EqOn F (velocity A B) K)
    {l h : ℝ} (lh : l ≤ h)
    (section_iff : ∀ y, y ∈ Icc l h ↔ (A, y) ∈ K ∧ B / A < y) :
    ∃ γ T, IsPeriodicOrbit (velocity A B) γ T ∧ range γ ⊆ K := by
  let down := nextPoint A 1 m
  let up := nextPoint A (-1) m
  let both := fun y : ℝ => up (down (A,y))
  have returns (y : ℝ) (hy : y ∈ Icc l h) :
      both y ∈ K ∧ (both y).1 = A ∧ (both y).2 ∈ Icc l h ∧ ContinuousAt both y ∧
      ∃ t > (0 : ℝ), m.flow t (A,y) = both y := by
    obtain ⟨mem,pos⟩ := (section_iff y).1 hy
    obtain ⟨ht,hd,ha,hs,dc⟩ := opposite_section hA m cF hK inv reg eq mem rfl
      (σ := 1) (by simpa using sub_pos.mpr pos)
    change 1*((down (A,y)).2-B/A) < 0 at hs
    obtain ⟨hu,hmem,ha',hs',uc⟩ := opposite_section hA m cF hK inv reg eq hd ha
      (σ := -1) (by linarith)
    change -1*((both y).2-B/A) < 0 at hs'
    have inI := (section_iff (both y).2).2 ⟨(Prod.ext ha' rfl : both y = (A,(both y).2)) ▸ hmem,
      by linarith⟩
    exact ⟨hmem,ha',inI,(uc.comp dc).comp (continuousAt_const.prodMk continuousAt_id),
      _,add_pos hu ht,m.flow.map_add ..⟩
  obtain ⟨y,hy,fix⟩ := exists_mem_Icc_isFixedPt_of_mapsTo (f := fun y => (both y).2)
    (fun s hs => (returns s hs).2.2.2.1.snd.continuousWithinAt) lh (fun s hs =>
        (returns s hs).2.2.1)
  obtain ⟨_,ha,_,_,T,hT,he⟩ := returns y hy
  have p : m.flow T (A,y) = (A,y) := he.trans (Prod.ext ha fix)
  have per : Function.Periodic (fun s => m.flow s (A, y)) T := fun s => by
      dsimp only; rw [m.flow.map_add, p]
  have contained (t : ℝ) : m.flow t (A,y) ∈ K := by
    obtain ⟨n,hn⟩ := exists_nat_gt (-t/T)
    have ht : 0 ≤ t+n*T := by have := (div_lt_iff₀ hT).mp hn; linarith
    have hh := inv ht ((section_iff y).1 hy).1
    have e := per.nat_mul n t
    change m.flow (t+n*T) (A,y) = m.flow t (A,y) at e
    rwa [e] at hh
  refine ⟨_,T,⟨fun t => (m.solves _ t).congr_deriv (eq (contained t)),hT,per,?_⟩,
    by rintro _ ⟨t,rfl⟩; exact contained t⟩
  by_contra! same
  have heq : (fun t => m.flow t (A,y)) = fun _ => (A,y) := by
    funext t; simpa using same t 0
  have hd := m.solves (A,y) 0
  rw [heq,m.flow.map_zero_apply] at hd
  exact reg _ ((section_iff y).1 hy).1 (hd.unique (hasDerivAt_const 0 (A,y)))

end FormalChem.Kinetics.OscillatoryInstability

end
