module

public import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
public import FormalChem.Dynamics.StableManifold.GraphTransform

/-!
# Stable and unstable graphs

We use the sup norm in splitting coordinates. With base block `S` and normal
block `U`, the backward graph transform evaluates the old graph at the new
base coordinate and applies the inverse normal block. The same transform
allows a mildly expanding base, as long as the normal expansion dominates.

To prove C¹ regularity, integrate the differential of the perturbation along
each chord and solve a second contraction for an operator-valued field on
pairs of base points. Its diagonal is the derivative of the graph. Bounded
normal orbits characterize the graph even when the base contains center
directions. For a contracting base, all graph orbits decay exponentially.

Reference: L. Perko, *Differential Equations and Dynamical Systems*, 3rd
edition, Chapter 2.

## Physical Scope
- Quantities use the units and types declared by this module.
- Positivity and regularity hypotheses mark its admissible regime.
- Equations follow the stated coordinates and constitutive conventions.
- Results cover the finite or asymptotic regime in their hypotheses.
- Behavior outside those hypotheses is not inferred by these results.
-/

@[expose] public section

noncomputable section

open Function Set Filter BoundedContinuousFunction
open scoped Topology BoundedContinuousFunction NNReal

namespace FormalChem.Dynamics.StableManifold

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

variable (S : E →L[ℝ] E) (U : F ≃L[ℝ] F) (g : (E × F) →ᵇ (E × F))

variable {s u k : ℝ≥0}

section Cutoff

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

/-- A smooth bounded truncation which agrees with a prescribed germ and
has arbitrarily small Lipschitz constant when its differential vanishes. -/
private theorem smooth_cutoff {f : P → P} (hf : ContDiffAt ℝ 1 f 0)
    (df : HasFDerivAt f (0 : P →L[ℝ] P) 0) (k : ℝ≥0) (hk : 0 < k) :
    ∃ g : P →ᵇ P, LipschitzWith k g ∧ ContDiff ℝ 1 g ∧ f =ᶠ[𝓝 0] g := by
  let b : ContDiffBump (0 : P) := default
  let clip (x : P) := b x • x
  have hc : ContDiff ℝ 1 clip := b.contDiff.smul contDiff_id
  have hsupport : HasCompactSupport clip := b.hasCompactSupport.smul_right (f' := id)
  obtain ⟨M,hM⟩ := hsupport.exists_bound_of_continuous hc.continuous
  obtain ⟨K,hK⟩ := (hsupport.fderiv (𝕜 := ℝ)).exists_bound_of_continuous
    (hc.continuous_fderiv one_ne_zero)
  let L : ℝ≥0 := ⟨max K 1, (zero_le_one.trans (le_max_right ..))⟩
  have hL : 0 < L := zero_lt_one.trans_le (le_max_right K 1)
  have hclip : LipschitzWith L clip := lipschitzWith_of_nnNorm_fderiv_le
    (hc.differentiable one_ne_zero) (fun x => (hK x).trans (le_max_left ..))
  obtain ⟨N,hN,hl⟩ := hf.exists_lipschitzOnWith_of_nnNorm_lt (k/L)
    (by rw [df.fderiv]; simpa using div_pos hk hL)
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp (inter_mem hN (hf.eventually (by simp)))
  let a := r / (max M 0 + 1)
  have ha : 0 < a := div_pos hr (by positivity)
  let cut (x : P) := a • clip (a⁻¹ • x)
  have hcut (x : P) : cut x ∈ Metric.ball 0 r := by
    rw [Metric.mem_ball,dist_zero_right]
    dsimp only [cut]
    rw [norm_smul,Real.norm_of_nonneg ha.le]
    calc
      _ ≤ a * M := mul_le_mul_of_nonneg_left (hM _) ha.le
      _ < a * (max M 0 + 1) := mul_lt_mul_of_pos_left (by linarith [le_max_left M 0]) ha
      _ = r := div_mul_cancel₀ _ (by positivity)
  have hcLip : LipschitzWith L cut := LipschitzWith.of_dist_le_mul fun x y => by
    change dist (a • _) (a • _) ≤ _
    simp only [dist_smul₀,Real.norm_of_nonneg ha.le]
    apply (mul_le_mul_of_nonneg_left (hclip.dist_le_mul _ _) ha.le).trans
    rw [dist_smul₀,Real.norm_of_nonneg (inv_nonneg.mpr ha.le)]
    field_simp
    rfl
  have ccut : ContDiff ℝ 1 cut := contDiff_const.smul (hc.comp (contDiff_const.smul contDiff_id))
  have cs : ContDiff ℝ 1 (f ∘ cut) := contDiff_iff_contDiffAt.mpr fun x =>
    (hball (hcut x)).2.comp x ccut.contDiffAt
  have lip : LipschitzWith k (f ∘ cut) := LipschitzWith.of_dist_le_mul fun x y => by
    apply (hl.dist_le_mul _ (hball (hcut x)).1 _ (hball (hcut y)).1).trans
    apply (mul_le_mul_of_nonneg_left (hcLip.dist_le_mul x y) (k/L).val_nonneg).trans
    change (k:ℝ)/L*(L*dist x y) ≤ k*dist x y
    rw [← mul_assoc,div_mul_cancel₀ _ (show (L:ℝ) ≠ 0 by exact_mod_cast hL.ne')]
  have nb (x : P) : ‖f (cut x)‖ ≤ (k/L : ℝ≥0)*r + ‖f 0‖ := by
    apply (norm_le_norm_sub_add _ (f 0)).trans
    apply add_le_add_left
    rw [← dist_eq_norm]
    apply (hl.dist_le_mul _ (hball (hcut x)).1 _ (mem_of_mem_nhds hN)).trans
    exact mul_le_mul_of_nonneg_left (hcut x).le (k/L).val_nonneg
  refine ⟨ofNormedAddCommGroup (f ∘ cut) cs.continuous _ nb,lip,cs,?_⟩
  have t : Tendsto (fun x : P => a⁻¹ • x) (𝓝 0) (𝓝 0) := by
    simpa using ((continuous_const_smul (a⁻¹ : ℝ) : Continuous (fun x : P =>
        a⁻¹ • x)).tendsto (0:P))
  filter_upwards [t.eventually b.eventuallyEq_one] with x hx
  change f x = f (a • (b (a⁻¹ • x) • (a⁻¹ • x)))
  change b (a⁻¹ • x) = 1 at hx
  rw [hx,one_smul,smul_smul,mul_inv_cancel₀ ha.ne',one_smul]

end Cutoff

/-- Local graph, local trapping in the specified ball, and a quantitative
rate for every forward iterate. Apply this predicate to the reversed map
in exchanged coordinates to express the unstable conclusion. -/
def StablePatch (T : E × F → E × F) (p : E → F) (r q : ℝ) : Prop :=
  0 < r ∧ 0 ≤ q ∧ q < 1 ∧ ContDiff ℝ 1 p ∧ p 0 = 0 ∧
    HasFDerivAt p (0 : E →L[ℝ] F) 0 ∧
    (∀ z : E × F, (∀ n, ‖T^[n] z‖ < r) ↔ ‖z.1‖ < r ∧ z.2 = p z.1) ∧
    (∀ x, ‖x‖ < r → ∀ n, (T^[n] (x,p x)).2 = p (T^[n] (x,p x)).1 ∧
      ‖T^[n] (x,p x)‖ ≤ q^n * ‖x‖)

private theorem iterates_agree {P : Type*} [Norm P] {T R : P → P} {r : ℝ}
    (h : ∀ z, ‖z‖ < r → T z = R z) {z : P} (hz : ∀ n, ‖T^[n] z‖ < r) (n : ℕ) :
    T^[n] z = R^[n] z := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply', iterate_succ_apply', h _ (hz n), ih]

/-- The local stable manifold for a C¹ germ at a hyperbolic fixed point.
Only the derivative at the origin needs to be written in block coordinates. -/
theorem localStableManifold [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (T : E × F → E × F) (fixed : T 0 = 0) (smooth : ContDiffAt ℝ 1 T 0)
    (dT : HasFDerivAt T (S.prodMap U.toContinuousLinearMap) 0)
    (hs : ‖S‖ ≤ s) (hu : ‖U.symm.toContinuousLinearMap‖ ≤ u)
    (cs : s < 1) (cu : u < 1) :
    ∃ (p : E →ᵇ F) (r q : ℝ), StablePatch T p r q := by
  let L := S.prodMap U.toContinuousLinearMap
  let f (z : E × F) := T z - L z
  have hf : ContDiffAt ℝ 1 f 0 := smooth.sub L.contDiff.contDiffAt
  have df : HasFDerivAt f (0 : (E × F) →L[ℝ] (E × F)) 0 := by
    have d : HasFDerivAt T L 0 := dT
    simpa only [sub_self] using! d.sub (L.hasFDerivAt (x := 0))
  have hs' : (s:ℝ) < 1 := cs
  have hu' : (u:ℝ) < 1 := cu
  have at0 : ∀ᶠ k : ℝ in 𝓝 0, u*(1+2*k) < (1:ℝ) ∧ u*(s+3*k) < (1:ℝ) ∧ s+k < (1:ℝ) := by
    have h : (u:ℝ)*s < 1 := (mul_le_of_le_one_right u.val_nonneg hs'.le).trans_lt hu'
    have a := (show Continuous (fun k : ℝ => u*(1+2*k)) by fun_prop).continuousAt (x := 0)
    have b := (show Continuous (fun k : ℝ => u*(s+3*k)) by fun_prop).continuousAt (x := 0)
    have c := (show Continuous (fun k : ℝ => s+k) by fun_prop).continuousAt (x := 0)
    exact (a.eventually_lt_const (by simpa using hu')).and
      ((b.eventually_lt_const (by simpa using h)).and (c.eventually_lt_const (by simpa using hs')))
  have ev : ∀ᶠ v in 𝓝[>] (0:ℝ), 0 < v := self_mem_nhdsWithin
  obtain ⟨v,hv,hn,hd,hrate⟩ := (ev.and (at0.filter_mono nhdsWithin_le_nhds)).exists
  let k : ℝ≥0 := ⟨v,hv.le⟩
  have gap : Gap s u k := ⟨by exact_mod_cast hn,by exact_mod_cast hd⟩
  obtain ⟨g,hg,cg,agree⟩ := smooth_cutoff hf df k hv
  let R := splitMap S U g
  have h0 : g 0 = 0 := by rw [← agree.self_of_nhds]; simp [f,fixed]
  obtain ⟨p,hp,p0,hi,hdec,htrap⟩ := stableGraph_set S U g hs hu hg h0 gap (by exact_mod_cast hrate)
  have reg := invariantGraph_regular S U g hs hu hg h0 gap cg (df.congr_of_eventuallyEq agree.symm)
    p hp p0 hi
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp agree
  have eqr (z : E × F) (hz : ‖z‖ < r) : T z = R z := by
    have h := hr' (show z ∈ Metric.ball 0 r by simpa [Metric.mem_ball] using hz)
    change T z - L z = g z at h
    change T z = L z + g z
    rw [← h]; abel
  have trapped (z : E × F) : (∀ n, ‖T^[n] z‖ < r) ↔ ∀ n, ‖R^[n] z‖ < r := by
    constructor <;> intro hz n
    · rw [← iterates_agree eqr hz n]; exact hz n
    · rw [← iterates_agree (fun w hw => (eqr w hw).symm) hz n]; exact hz n
  refine ⟨p,r,s+k,hr,by positivity,hrate,reg.1,p0,reg.2,
    fun z => (trapped z).trans (htrap r z), ?_⟩
  intro x hx n
  have stays := (htrap r (x,p x)).mpr ⟨hx,rfl⟩
  rw [iterates_agree eqr ((trapped _).mpr stays) n]
  let lift (y : E) := (y,p y)
  have semi : Semiconj lift (fun y => (R (lift y)).1) R := fun y => Prod.ext rfl (hi y).symm
  have orbitEq := (semi.iterate_right n).eq x
  exact ⟨by change (R^[n] (lift x)).2 = p (R^[n] (lift x)).1; rw [← orbitEq],
    by simpa using hdec x n⟩

private theorem inverse_germ {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [CompleteSpace P] (T : P ≃ₜ P) (L : P ≃L[ℝ] P) (fixed : T 0 = 0)
    (smooth : ContDiffAt ℝ 1 T 0) (dT : HasFDerivAt T L.toContinuousLinearMap 0) :
    T.symm 0 = 0 ∧ ContDiffAt ℝ 1 T.symm 0 ∧
      HasFDerivAt T.symm L.symm.toContinuousLinearMap 0 := by
  have hz : T.symm 0 = 0 := T.injective (by rw [T.apply_symm_apply,fixed])
  have dh : HasFDerivAt T L.toContinuousLinearMap (T.symm 0) := hz.symm ▸ dT
  have ch : ContDiffAt ℝ 1 T (T.symm 0) := by rwa [hz]
  exact ⟨hz,T.toOpenPartialHomeomorph.contDiffAt_symm (mem_univ (0 : P)) dh ch,
    T.toOpenPartialHomeomorph.hasFDerivAt_symm (mem_univ _) dh⟩

/-- Apply the stable construction to inverse iterates, exchanging the two
summands. Both graphs refer to the same local diffeomorphism. -/
theorem stableUnstableManifolds [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (A : E ≃L[ℝ] E) (T : E × F ≃ₜ E × F) (fixed : T 0 = 0) (smooth : ContDiffAt ℝ 1 T 0)
    (dT : HasFDerivAt T (A.prodCongr U).toContinuousLinearMap 0)
    (hs : ‖A.toContinuousLinearMap‖ ≤ s) (hu : ‖U.symm.toContinuousLinearMap‖ ≤ u)
    (cs : s < 1) (cu : u < 1) :
    (∃ (p : E →ᵇ F) (r q : ℝ), StablePatch T p r q) ∧
    (∃ (p : F →ᵇ E) (r q : ℝ), StablePatch (fun z => (T.symm z.swap).swap) p r q) := by
  obtain ⟨hz,hc,hd⟩ := inverse_germ T (A.prodCongr U) fixed smooth dT
  let H := ContinuousLinearEquiv.prodComm ℝ F E
  have hd' : HasFDerivAt T.symm (A.prodCongr U).symm.toContinuousLinearMap
      (H 0) := by rwa [H.map_zero]
  have hc' : ContDiffAt ℝ 1 T.symm (H 0) := by rwa [H.map_zero]
  have d := H.symm.toContinuousLinearMap.hasFDerivAt.comp (0 : F × E)
    (hd'.comp (0 : F × E) H.toContinuousLinearMap.hasFDerivAt)
  constructor
  · exact localStableManifold A.toContinuousLinearMap U T fixed smooth dT hs hu cs cu
  · apply localStableManifold U.symm.toContinuousLinearMap A.symm _ _ _ _ hu hs cu cs
    · change (T.symm 0).swap = 0
      rw [hz]; rfl
    · exact H.symm.contDiff.contDiffAt.comp _ (hc'.comp _ H.contDiff.contDiffAt)
    · exact d



section FlowTime

private theorem integer_time {P : Type*} [TopologicalSpace P] (Φ : Flow ℝ P) (z : P) (n : ℕ) :
    (Φ 1)^[n] z = Φ (n:ℝ) z := by
  induction n with
  | zero => simp
  | succ n ih => rw [iterate_succ_apply',ih,Nat.cast_succ,add_comm,Φ.map_add]

private theorem between_times {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] (Φ : Flow ℝ P) (hc : ContDiff ℝ 1 (uncurry Φ))
    (hz : ∀ t, Φ t 0 = 0) : ∃ M : ℝ, 1 ≤ M ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ z : P, ‖z‖ ≤ 1 → ‖Φ t z‖ ≤ M*‖z‖ := by
  let K := Icc (0:ℝ) 1 ×ˢ Metric.closedBall (0:P) 1
  have hcompact : IsCompact K := isCompact_Icc.prod (isCompact_closedBall ..)
  obtain ⟨b,hb⟩ := hcompact.exists_bound_of_continuousOn
    (hc.continuous_fderiv one_ne_zero).continuousOn
  refine ⟨max b 1,le_max_right ..,fun t ht z h => ?_⟩
  have cv : Convex ℝ K := (convex_Icc ..).prod (convex_closedBall ..)
  have he := cv.norm_image_sub_le_of_norm_fderiv_le (fun x _ => hc.differentiable one_ne_zero x)
    hb (show (t,(0:P)) ∈ K from ⟨ht,Metric.mem_closedBall_self zero_le_one⟩)
    (show (t,z) ∈ K from ⟨ht,mem_closedBall_zero_iff.mpr h⟩)
  change ‖Φ t z-Φ t 0‖ ≤ b*max ‖t-t‖ ‖z-0‖ at he
  simpa [hz] using he.trans (mul_le_mul_of_nonneg_right (le_max_left b 1) (by positivity))

/-- A flow graph in a cylinder. The base radius is smaller than the
ambient trapping radius to allow motion between integer times. -/
def FlowPatch (Φ : ℝ → E × F → E × F) (p : E → F) : Prop :=
  p 0 = 0 ∧ ContDiff ℝ 1 p ∧ HasFDerivAt p (0 : E →L[ℝ] F) 0 ∧
    ∃ δ r M a : ℝ, 0 < δ ∧ 0 < r ∧ 0 < M ∧ 0 < a ∧
      (∀ z : E × F, ‖z.1‖ < δ → ((∀ t ≥ 0, ‖Φ t z‖ < r) ↔ z.2 = p z.1)) ∧
      ∀ x, ‖x‖ < δ → (∀ t ≥ 0, (Φ t (x,p x)).2 = p (Φ t (x,p x)).1 ∧
        ‖Φ t (x,p x)‖ ≤ M*Real.exp (-a*t)*‖x‖) ∧ Tendsto (fun t => Φ t (x,p x)) atTop (𝓝 0)

/-- Two local stable graphs agree near the origin even if their defining
radii and exponential rates differ. -/
theorem FlowPatch.unique_germ {Φ : ℝ → E × F → E × F} {p v : E → F}
    (hp : FlowPatch Φ p) (hv : FlowPatch Φ v) : p =ᶠ[𝓝 0] v := by
  obtain ⟨δ,r,M,a,hδ,_,hM,ha,_,orbit⟩ := hp.2.2.2
  obtain ⟨ε,b,K,c,hε,hb,_,_,trap,_⟩ := hv.2.2.2
  filter_upwards [Metric.ball_mem_nhds (0:E) hδ,Metric.ball_mem_nhds (0:E) hε,
    Metric.ball_mem_nhds (0:E) (div_pos hb hM)] with x hx hx' hx''
  simp only [Metric.mem_ball,dist_zero_right] at hx hx' hx''
  apply (trap (x,p x) hx').mp
  intro t ht
  apply ((orbit x hx).1 t ht).2.trans_lt
  have small := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) ht)
  exact (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hM.le small) (norm_nonneg x)).trans_lt
    (by simpa [mul_comm] using (lt_div_iff₀ hM).mp hx'')

/-- In the original time coordinate the unstable graph is the backward
trapped set, with rate `exp (a*t)` and limit at minus infinity. -/
theorem FlowPatch.backward {Φ : ℝ → E × F → E × F} {v : F → E}
    (patch : FlowPatch (fun t z => (Φ (-t) z.swap).swap) v) :
    ∃ δ r M a : ℝ, 0 < δ ∧ 0 < r ∧ 0 < M ∧ 0 < a ∧
      (∀ z : E × F, ‖z.2‖ < δ → ((∀ t ≤ 0, ‖Φ t z‖ < r) ↔ z.1 = v z.2)) ∧
      ∀ y, ‖y‖ < δ → (∀ t ≤ 0, (Φ t (v y,y)).1 = v (Φ t (v y,y)).2 ∧
        ‖Φ t (v y,y)‖ ≤ M*Real.exp (a*t)*‖y‖) ∧ Tendsto (fun t => Φ t (v y,y)) atBot (𝓝 0) := by
  obtain ⟨δ,r,M,a,hδ,hr,hM,ha,trap,orbit⟩ := patch.2.2.2
  have swap (z : E × F) : ‖z.swap‖ = ‖z‖ := max_comm ..
  refine ⟨δ,r,M,a,hδ,hr,hM,ha,fun z hz => ⟨fun h => (trap z.swap hz).mp ?_,fun h t ht => ?_⟩,?_⟩
  · intro t ht
    simpa only [Prod.swap_swap,swap] using h (-t) (neg_nonpos.mpr ht)
  · have h' := (trap z.swap hz).mpr h (-t) (neg_nonneg.mpr ht)
    simpa only [Prod.swap_swap,neg_neg,swap] using h'
  · intro y hy
    obtain ⟨h,lim⟩ := orbit y hy
    refine ⟨fun t ht => ?_,?_⟩
    · simpa only [neg_neg,neg_mul_neg,swap] using! h (-t) (neg_nonneg.mpr ht)
    · simpa [Function.comp_def] using!
        (continuous_swap.tendsto (0 : F × E)).comp (lim.comp tendsto_neg_atBot_atTop)

private theorem patch_flow [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (Φ : Flow ℝ (E × F)) (fixed : ∀ t, Φ t 0 = 0) (smooth : ContDiff ℝ 1 (uncurry Φ))
    {p : E → F} {r q : ℝ} (patch : StablePatch (Φ 1) p r q) : FlowPatch Φ p := by
  obtain ⟨hr,hq,hq',cp,p0,dp,trap,iter⟩ := patch
  obtain ⟨M,hM,unit⟩ := between_times Φ smooth fixed
  have hM' : 0 < M := zero_lt_one.trans_le hM
  let δ := min r 1 / M
  have hδ : 0 < δ := div_pos (lt_min hr zero_lt_one) hM'
  have δle : δ ≤ min r 1 := div_le_self (le_min hr.le zero_le_one) hM
  let b := (1+q)/2
  have hb : 0 < b := by dsimp [b]; linarith
  have hb' : b < 1 := by dsimp [b]; linarith
  let a := -Real.log b
  have ha : 0 < a := neg_pos.mpr (Real.log_neg hb hb')
  have estimates (x : E) (hx : ‖x‖ < δ) (t : ℝ) (ht : 0 ≤ t) :
      ‖Φ t (x,p x)‖ < r ∧ ‖Φ t (x,p x)‖ ≤ (M*Real.exp a)*Real.exp (-a*t)*‖x‖ := by
    let n := ⌊t⌋₊
    have hn : (n:ℝ) ≤ t := Nat.floor_le ht
    have hn' : t < (n:ℝ)+1 := Nat.lt_floor_add_one t
    have dec := (iter x (hx.trans_le (δle.trans (min_le_left ..))) n).2
    rw [integer_time] at dec
    have qpow := pow_le_one₀ hq hq'.le (n := n)
    have sm := dec.trans (mul_le_of_le_one_left (norm_nonneg _) qpow)
    have h := unit (t-n) ⟨sub_nonneg.mpr hn,by linarith⟩ (Φ n (x,p x))
      (sm.trans (hx.le.trans (δle.trans (min_le_right ..))))
    rw [← Φ.map_add,sub_add_cancel] at h
    refine ⟨(h.trans (mul_le_mul_of_nonneg_left sm hM'.le)).trans_lt ?_, ?_⟩
    · exact (mul_comm M ‖x‖ ▸ (lt_div_iff₀ hM').mp hx).trans_le (min_le_left ..)
    · have expn : b^n = Real.exp (-a*(n:ℝ)) := by
        calc b^n = (Real.exp (Real.log b))^n := by rw [Real.exp_log hb]
             _ = _ := by rw [← Real.exp_natCast_mul]; congr 1; dsimp [a]; ring
      have power : q^n ≤ Real.exp a*Real.exp (-a*t) := by
        apply (pow_le_pow_left₀ hq (by dsimp [b]; linarith : q ≤ b) n).trans
        rw [expn,← Real.exp_add,Real.exp_le_exp]
        nlinarith [mul_nonneg ha.le (sub_nonneg.mpr hn'.le)]
      apply (h.trans (mul_le_mul_of_nonneg_left dec hM'.le)).trans
      calc M*(q^n*‖x‖) ≤ M*((Real.exp a*Real.exp (-a*t))*‖x‖) := by gcongr
           _ = _ := by ring
  refine ⟨p0,cp,dp,δ,r,M*Real.exp a,a,hδ,hr,by positivity,ha,?_,?_⟩
  · rintro ⟨x,y⟩ hx
    constructor
    · intro all
      exact ((trap (x,y)).mp (fun n => by rw [integer_time]; exact all _ (Nat.cast_nonneg _))).2
    · intro h t ht
      change y = p x at h
      subst y
      exact (estimates x hx t ht).1
  · intro x hx
    refine ⟨fun t ht => ⟨((trap _).mp (fun n => ?_)).2,(estimates x hx t ht).2⟩, ?_⟩
    · rw [integer_time,← Φ.map_add]
      exact (estimates x hx _ (add_nonneg (Nat.cast_nonneg _) ht)).1
    · apply tendsto_zero_iff_norm_tendsto_zero.mpr
      apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
        ((eventually_ge_atTop 0).mono fun t ht => (estimates x hx t ht).2)
      have ht := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop ha)
      simpa [Function.comp_def,neg_mul] using (ht.const_mul (M*Real.exp a)).mul_const ‖x‖

private def reverseSwap (Φ : Flow ℝ (E × F)) : Flow ℝ (F × E) where
  toFun t z := (Φ (-t) z.swap).swap
  cont' := continuous_swap.comp (Φ.cont'.comp (continuous_fst.neg.prodMk
      (continuous_swap.comp continuous_snd)))
  map_zero' z := by simp
  map_add' s t z := by rw [neg_add_rev, add_comm,Φ.map_add]; rfl

/-- Stable and unstable manifolds of a C¹ flow. The second patch uses
negative real time and the exchanged splitting coordinates. -/
theorem flowStableUnstableManifolds [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (A : E ≃L[ℝ] E) (Φ : Flow ℝ (E × F)) (fixed : ∀ t, Φ t 0 = 0)
    (smooth : ContDiff ℝ 1 (uncurry Φ))
    (dT : HasFDerivAt (Φ 1) (A.prodCongr U).toContinuousLinearMap 0)
    (hs : ‖A.toContinuousLinearMap‖ ≤ s) (hu : ‖U.symm.toContinuousLinearMap‖ ≤ u)
    (cs : s < 1) (cu : u < 1) :
    (∃ p : E →ᵇ F, FlowPatch Φ p) ∧
      ∃ p : F →ᵇ E, FlowPatch (fun t z => (Φ (-t) z.swap).swap) p := by
  have ct : ContDiff ℝ 1 (Φ 1) := smooth.comp (contDiff_const.prodMk contDiff_id)
  obtain ⟨⟨p,r,q,hp⟩,⟨v,r',q',hv⟩⟩ := stableUnstableManifolds U A (Φ.toHomeomorph 1)
    (fixed 1) ct.contDiffAt dT hs hu cs cu
  have rev : ContDiff ℝ 1 (uncurry (reverseSwap Φ)) :=
    (smooth.comp (contDiff_fst.neg.prodMk (contDiff_snd.snd.prodMk contDiff_snd.fst))).snd.prodMk
      (smooth.comp (contDiff_fst.neg.prodMk (contDiff_snd.snd.prodMk contDiff_snd.fst))).fst
  have zero (t : ℝ) : reverseSwap Φ t 0 = 0 := by
    change (Φ (-t) 0).swap = 0
    rw [fixed]; rfl
  exact ⟨⟨p,patch_flow Φ fixed smooth hp⟩,⟨v,patch_flow (reverseSwap Φ) zero rev hv⟩⟩

open HartmanGrobman
open scoped Matrix Matrix.Norms.Operator

/-- Linear time-one equivalence of a matrix flow; its inverse is time minus one. -/
def matrixBlock {i : Type*} [Fintype i] [DecidableEq i] (A : Matrix i i ℝ) : (i →
    ℝ) ≃L[ℝ] (i → ℝ) :=
  { (matrixFlow A).toHomeomorph 1 with
    map_add' := Matrix.mulVec_add _
    map_smul' := fun c x => Matrix.mulVec_smul _ c x }

/-- The exponential estimates of the upstream hyperbolic splitting give
the two norm bounds for the time-one graph transform. -/
theorem hyperbolicFlowManifolds {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n]
    (A : Matrix m m ℝ) (B : Matrix n n ℝ) (split : HyperbolicSplitting A B)
    (Φ : Flow ℝ ((m → ℝ) × (n → ℝ))) (fixed : ∀ t, Φ t 0 = 0)
    (smooth : ContDiff ℝ 1 (uncurry Φ))
    (dT : HasFDerivAt (Φ 1) ((matrixBlock A).prodCongr (matrixBlock B)).toContinuousLinearMap 0) :
    (∃ p : (m → ℝ) →ᵇ (n → ℝ), FlowPatch Φ p) ∧
      ∃ p : (n → ℝ) →ᵇ (m → ℝ), FlowPatch (fun t z => (Φ (-t) z.swap).swap) p := by
  let q : ℝ≥0 := ⟨Real.exp (-split.rate),(Real.exp_pos _).le⟩
  have hq : q < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr split.rate_pos)
  apply flowStableUnstableManifolds (matrixBlock B) (matrixBlock A) Φ fixed smooth dT _ _ hq hq
  · apply ContinuousLinearMap.opNorm_le_bound _ q.val_nonneg
    intro x
    exact (Matrix.linfty_opNorm_mulVec _ _).trans (mul_le_mul_of_nonneg_right
      (by simpa [q] using split.stable 1 zero_le_one) (norm_nonneg x))
  · apply ContinuousLinearMap.opNorm_le_bound _ q.val_nonneg
    intro x
    exact (Matrix.linfty_opNorm_mulVec _ _).trans (mul_le_mul_of_nonneg_right
      (by simpa [q] using split.unstable 1 zero_le_one) (norm_nonneg x))

/-- Infinitesimal formulation for a split linear vector field plus a
remainder vanishing to first order. Grönwall's inequality on the unit
interval identifies the derivative of the return map with the matrix
exponential before the graph transform is applied. -/
theorem odeStableUnstableManifolds {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n]
    (A : Matrix m m ℝ) (B : Matrix n n ℝ) (split : HyperbolicSplitting A B)
    (Φ : Flow ℝ ((m → ℝ) × (n → ℝ))) (fixed : ∀ t, Φ t 0 = 0)
    (smooth : ContDiff ℝ 1 (uncurry Φ))
    (f : ((m → ℝ) × (n → ℝ)) → ((m → ℝ) × (n → ℝ))) (f0 : f 0 = 0)
    (df : HasFDerivAt f (0 : ((m → ℝ) × (n → ℝ)) →L[ℝ] ((m → ℝ) × (n → ℝ))) 0)
    (ode : ∀ z t, HasDerivAt (Φ · z) (splitGenerator A B (Φ t z) + f (Φ t z)) t) :
    (∃ p : (m → ℝ) →ᵇ (n → ℝ), FlowPatch Φ p) ∧
      ∃ p : (n → ℝ) →ᵇ (m → ℝ), FlowPatch (fun t z => (Φ (-t) z.swap).swap) p := by
  apply hyperbolicFlowManifolds A B split Φ fixed smooth
  let L := splitGenerator A B
  let Ψ := productFlow (matrixFlow A) (matrixFlow B)
  have lin (z : (m → ℝ) × (n → ℝ)) (t : ℝ) : HasDerivAt (Ψ · z) (L (Ψ t z)) t :=
    (Chemlib.Dynamics.LinearSystems.trajectory_hasDerivAt A z.1 t).prodMk
        (Chemlib.Dynamics.LinearSystems.trajectory_hasDerivAt B z.2 t)
  obtain ⟨M,hM,hflow⟩ := between_times Φ smooth fixed
  have hM' := zero_lt_one.trans_le hM
  let K := ‖L‖+1
  have hK : 0 < K := by dsimp [K]; positivity
  have hExp : 0 < Real.exp K - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hK)
  rw [hasFDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro η hη
  let ε := η*K/(M*(Real.exp K-1))
  have hε : 0 < ε := div_pos (mul_pos hη hK) (mul_pos hM' hExp)
  have tiny : ∀ᶠ w in 𝓝 0, ‖f w‖ ≤ ε*‖w‖ := by
    simpa only [f0,sub_zero,zero_apply] using df.isLittleO.bound hε
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp tiny
  filter_upwards [Metric.ball_mem_nhds (0 : (m → ℝ) × (n → ℝ))
    (lt_min zero_lt_one (div_pos hr hM'))] with z hz
  rw [Metric.mem_ball,dist_zero_right,lt_min_iff] at hz
  let w (t : ℝ) := Φ t z - Ψ t z
  let d (t : ℝ) := L (w t) + f (Φ t z)
  have der (t : ℝ) : HasDerivAt w (d t) t := by
    have he : d t = (L (Φ t z)+f (Φ t z))-L (Ψ t z) := by unfold d w; rw [L.map_sub]; abel
    rw [he]
    exact (ode z t).sub (lin z t)
  have bd (t : ℝ) (ht : t ∈ Icc 0 1) : ‖d t‖ ≤ K*‖w t‖ + ε*M*‖z‖ := by
    have h := hflow t ht z hz.1.le
    have inside : Φ t z ∈ Metric.ball 0 r := by
      rw [Metric.mem_ball,dist_zero_right]
      exact h.trans_lt (by simpa [mul_comm] using (lt_div_iff₀ hM').mp hz.2)
    have hh : ‖f (Φ t z)‖ ≤ ε*‖Φ t z‖ := hball inside
    rw [mul_assoc]
    exact (norm_add_le ..).trans (add_le_add ((L.le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (by dsimp [K]; linarith) (norm_nonneg _)))
      (hh.trans (mul_le_mul_of_nonneg_left h hε.le)))
  have gr := norm_le_gronwallBound_of_norm_deriv_right_le
    (HasDerivAt.continuousOn (fun t _ => der t))
    (fun t _ => (der t).hasDerivWithinAt) (show ‖w 0‖ ≤ 0 by simp [w])
    (fun t ht => bd t (Ico_subset_Icc_self ht)) 1 ⟨zero_le_one,le_rfl⟩
  have number : gronwallBound 0 K (ε*M*‖z‖) (1-0) = η*‖z‖ := by
    rw [gronwallBound_of_K_ne_0 hK.ne']
    simp only [zero_mul,zero_add,sub_zero,mul_one]
    dsimp [ε]
    field_simp [hK.ne',hM'.ne',hExp.ne']
  simp only [fixed,sub_zero]
  exact gr.trans_eq number

end FlowTime

/-- The spectral inequality for center growth leaves an open interval of
admissible Lipschitz constants, for the forward and reverse transforms
simultaneously. Here `N` bounds the inverse linear time-one map. -/
theorem trichotomy_gap {α β γ : ℝ} (hγ : 0 ≤ γ) (dom : γ < min α β) (N : ℝ≥0) (hN : 0 < N) :
    let s : ℝ≥0 := ⟨Real.exp (-α),(Real.exp_pos _).le⟩
    let u : ℝ≥0 := ⟨Real.exp (-β),(Real.exp_pos _).le⟩
    let c : ℝ≥0 := ⟨Real.exp γ,(Real.exp_pos _).le⟩
    ∃ k : ℝ≥0, 0 < k ∧ k < N⁻¹ ∧ Gap (max s c) u k ∧
      Gap (max c u) s (N*k*(N⁻¹-k)⁻¹) := by
  dsimp only
  let s : ℝ≥0 := ⟨Real.exp (-α),(Real.exp_pos _).le⟩
  let u : ℝ≥0 := ⟨Real.exp (-β),(Real.exp_pos _).le⟩
  let c : ℝ≥0 := ⟨Real.exp γ,(Real.exp_pos _).le⟩
  have hα := lt_min_iff.mp dom |>.1
  have hβ := lt_min_iff.mp dom |>.2
  have hs : s < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hu : u < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hc : 1 ≤ c := Real.one_le_exp_iff.mpr hγ
  have hsc : s*c < 1 := by
    change Real.exp (-α)*Real.exp γ < 1
    rw [← Real.exp_add,Real.exp_lt_one_iff]; linarith
  have huc : u*c < 1 := by
    change Real.exp (-β)*Real.exp γ < 1
    rw [← Real.exp_add,Real.exp_lt_one_iff]; linarith
  have near {a b : ℝ≥0} (h : a < 1) (h' : a*b < 1) : ∀ᶠ v : ℝ≥0 in 𝓝 0, Gap b a v := by
    have hn := (show Continuous (fun v : ℝ≥0 => a*(1+2*v)) by fun_prop).continuousAt (x := 0)
    have hd := (show Continuous (fun v : ℝ≥0 => a*(b+3*v)) by fun_prop).continuousAt (x := 0)
    filter_upwards [hn.eventually_lt_const (by simpa using h),
      hd.eventually_lt_const (by simpa using h')] with v hv hv' using ⟨hv,hv'⟩
  let rev (v : ℝ≥0) := N*v*(N⁻¹-v)⁻¹
  have invpos : 0 < N⁻¹ := inv_pos.mpr hN
  have cr : ContinuousAt rev 0 := by unfold rev; fun_prop (disch := simp [hN.ne'])
  have tr : Tendsto rev (𝓝 0) (𝓝 0) := by simpa [rev] using cr.tendsto
  have good : ∀ᶠ v : ℝ≥0 in 𝓝 0, v < N⁻¹ ∧ Gap c u v ∧ Gap c s (rev v) :=
    (gt_mem_nhds invpos).and ((near hu huc).and (tr.eventually (near hs hsc)))
  have ev : ∀ᶠ v in 𝓝[>] (0:ℝ≥0), 0 < v := self_mem_nhdsWithin
  obtain ⟨v,hv,hv',f,b⟩ := (ev.and (good.filter_mono nhdsWithin_le_nhds)).exists
  change ∃ k : ℝ≥0, 0 < k ∧ k < N⁻¹ ∧ Gap (max s c) u k ∧ Gap (max c u) s (rev k)
  rw [max_eq_right (hs.le.trans hc),max_eq_left (hu.le.trans hc)]
  exact ⟨v,hv,hv',f,b⟩

/-- Bounded cutoff forcing of the normal linear ODE preserves the
time-one center-stable graph at every real time. This applies also to
the reversed flow in center-unstable coordinates. -/
theorem tangentGraph_flow_invariant (Φ : Flow ℝ (E × F)) (p : E →ᵇ F)
    (graph : TangentGraph (Φ 1) p) (B : F →L[ℝ] F) (f : (E × F) →ᵇ F)
    (ode : ∀ z t, HasDerivAt (fun s => (Φ s z).2) (B (Φ t z).2 + f (Φ t z)) t) :
    ∀ t z, (Φ t z).2 = p (Φ t z).1 ↔ z.2 = p z.1 := by
  have forward (t : ℝ) (z : E × F) (hz : z.2 = p z.1) : (Φ t z).2 = p (Φ t z).1 := by
    obtain ⟨M,hM⟩ := (graph.2.2.2.2 z).mp hz
    apply (graph.2.2.2.2 _).mpr
    refine ⟨gronwallBound M ‖B‖ ‖f‖ |t|,fun n => ?_⟩
    let w := (Φ 1)^[n] z
    have eqn : (Φ 1)^[n] (Φ t z) = Φ t w := by
      unfold w
      rw [integer_time,integer_time,← Φ.map_add,← Φ.map_add,add_comm]
    rw [eqn]
    have bound (s : ℝ) : ‖B (Φ s w).2 + f (Φ s w)‖ ≤ ‖B‖*‖(Φ s w).2‖ + ‖f‖ :=
      (norm_add_le ..).trans (add_le_add (B.le_opNorm _) (f.norm_coe_le_norm _))
    have run (a : ℝ) (ha : 0 ≤ a) (v d : ℝ → F) (hd : ∀ s, HasDerivAt v (d s) s)
        (hb : ∀ s, ‖d s‖ ≤ ‖B‖*‖v s‖ + ‖f‖) (hi : ‖v 0‖ ≤ M) :
        ‖v a‖ ≤ gronwallBound M ‖B‖ ‖f‖ a := by
      simpa using norm_le_gronwallBound_of_norm_deriv_right_le
        (HasDerivAt.continuousOn (fun s _ => hd s)) (fun s _ => (hd s).hasDerivWithinAt)
        hi (fun s _ => hb s) a ⟨ha,le_rfl⟩
    rcases le_total 0 t with ht | ht
    · rw [abs_of_nonneg ht]
      exact run t ht _ _ (ode w) bound (by simpa [w] using hM n)
    · rw [abs_of_nonpos ht]
      have back := run (-t) (neg_nonneg.mpr ht) (fun s => (Φ (-s) w).2)
        (fun s => -(B (Φ (-s) w).2 + f (Φ (-s) w)))
        (fun s => by
        simpa [Function.comp_def, add_comm] using (ode w (-s)).scomp s (hasDerivAt_neg s))
        (fun s => by simpa only [norm_neg] using bound (-s)) (by simpa [w] using hM n)
      simpa using back
  intro t z
  exact ⟨fun h => by simpa [← Φ.map_add] using forward (-t) (Φ t z) h,forward t z⟩

section Saddle

/-- The nonlinear flow of `x' = -x, y' = y - x²`, written using the
diagonal coordinates `x` and `y - x²/3`. -/
def saddleFlow : Flow ℝ (ℝ × ℝ) where
  toFun t z := (Real.exp (-t)*z.1, Real.exp t*(z.2-z.1^2/3)+(Real.exp (-t)*z.1)^2/3)
  cont' := by unfold Function.uncurry; fun_prop
  map_zero' z := by ext <;> simp
  map_add' s t z := by ext <;> simp [Real.exp_add] <;> ring

/-- Every displayed trajectory solves the stated ODE at every real time. -/
theorem saddleFlow_solves (z : ℝ × ℝ) (t : ℝ) :
    HasDerivAt (saddleFlow · z)
      (-(saddleFlow t z).1, (saddleFlow t z).2-(saddleFlow t z).1^2) t := by
  let a := fun t : ℝ => Real.exp (-t)*z.1
  have da : HasDerivAt a (-a t) t := by
    simpa [a] using (((hasDerivAt_id t).neg.exp).mul_const z.1)
  have dy := ((Real.hasDerivAt_exp t).mul_const (z.2-z.1^2/3)).add ((da.pow 2).div_const 3)
  apply da.prodMk
  convert dy using 1
  dsimp [saddleFlow,a]
  ring

/-- Exact stable and unstable sets, including the converse in both time
directions, and the nonzero second derivative of the stable graph. -/
theorem saddle_exact_manifolds (x y : ℝ) :
    (Tendsto (fun t => saddleFlow t (x,y)) atTop (𝓝 0) ↔ y = x^2/3) ∧
    (Tendsto (fun t => saddleFlow t (x,y)) atBot (𝓝 0) ↔ x = 0) ∧
    HasDerivAt (fun a : ℝ => a^2/3) 0 0 ∧
    deriv (deriv (fun a : ℝ => a^2/3)) 0 = 2/3 := by
  have first : Tendsto (fun t : ℝ => Real.exp (-t)*x) atTop (𝓝 0) := by
    simpa using Real.tendsto_exp_neg_atTop_nhds_zero.mul_const x
  have cancel (t : ℝ) : Real.exp (-t)*Real.exp t = 1 := by
    rw [← Real.exp_add,neg_add_cancel,Real.exp_zero]
  have c (a : ℝ) : HasDerivAt (fun b : ℝ => b^2/3) (2*a/3) a := by
    simpa using ((hasDerivAt_id a).pow 2).div_const 3
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,by simpa using c 0,?_⟩
  · intro h
    have h₁ := (continuous_fst.tendsto (0 : ℝ × ℝ)).comp h
    have h₂ := (continuous_snd.tendsto (0 : ℝ × ℝ)).comp h
    have h₃ := Real.tendsto_exp_neg_atTop_nhds_zero.mul (h₂.sub ((h₁.pow 2).div_const 3))
    have he : Tendsto (fun _ : ℝ => y-x^2/3) atTop (𝓝 0) := by
      convert h₃ using 1
      · funext t
        change _ = Real.exp (-t)*((Real.exp t*(y-x^2/3)+(Real.exp (-t)*x)^2/3)-(Real.exp
            (-t)*x)^2/3)
        rw [add_sub_cancel_right,← mul_assoc,cancel,one_mul]
      · norm_num
    exact sub_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds he)
  · rintro rfl
    exact first.prodMk_nhds (by simpa [saddleFlow] using (first.pow 2).div_const 3)
  · intro h
    have h₁ := (continuous_fst.tendsto (0 : ℝ × ℝ)).comp h
    have h₂ := Real.tendsto_exp_atBot.mul h₁
    have he : Tendsto (fun _ : ℝ => x) atBot (𝓝 0) := by
      convert h₂ using 1
      · funext t
        change _ = Real.exp t*(Real.exp (-t)*x)
        rw [← mul_assoc,mul_comm (Real.exp t),cancel,one_mul]
      · norm_num
    exact tendsto_nhds_unique tendsto_const_nhds he
  · rintro rfl
    simpa [saddleFlow] using!
      (tendsto_const_nhds (x := (0:ℝ)) (f := atBot)).prodMk_nhds
          (Real.tendsto_exp_atBot.mul_const y)
  · rw [show deriv (fun b : ℝ => b^2/3) = fun a => 2*a/3 from funext fun a => (c a).deriv]
    simp

end Saddle

private def saddleBlock (t : ℝ) : ℝ ≃L[ℝ] ℝ :=
  { (HartmanGrobman.scalarDecay ℝ).toHomeomorph t with
    map_add' := fun _ _ => mul_add ..
    map_smul' := fun c x => by change Real.exp (-t)*(c*x) = c*(Real.exp (-t)*x); ring }

/-- The planar witness satisfies the abstract flow theorem, including its
hyperbolicity and regularity hypotheses. The graphs it constructs agree as
germs with the parabola and the vertical axis, respectively. -/
theorem saddle_instantiates :
    ∃ (p v : ℝ →ᵇ ℝ), FlowPatch saddleFlow p ∧
      FlowPatch (fun t z => (saddleFlow (-t) z.swap).swap) v ∧
      (∀ᶠ x in 𝓝 0, p x = x^2/3) ∧ (∀ᶠ y in 𝓝 0, v y = 0) := by
  let A := saddleBlock 1
  let U := A.symm
  let L := (A.prodCongr U).toContinuousLinearMap
  let b := Real.exp (-1)
  let q : ℝ≥0 := ⟨b,(Real.exp_pos _).le⟩
  have small : q < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have op : ‖A.toContinuousLinearMap‖ ≤ (q:ℝ) := by
    apply ContinuousLinearMap.opNorm_le_bound _ q.val_nonneg
    intro x
    change ‖Real.exp (-1)*x‖ ≤ Real.exp (-1)*‖x‖
    rw [norm_mul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  let f (z : ℝ × ℝ) := (z.1^2) • ((0,(b^2-Real.exp 1)/3) : ℝ × ℝ)
  have eqT (z : ℝ × ℝ) : saddleFlow 1 z = L z + f z := by
    apply Prod.ext
    · change Real.exp (-1)*z.1 = Real.exp (-1)*z.1 + z.1^2*0
      simp
    · change Real.exp 1*(z.2-z.1^2/3)+(Real.exp (-1)*z.1)^2/3 =
        Real.exp (-(-1:ℝ))*z.2 + z.1^2*((b^2-Real.exp 1)/3)
      dsimp only [b]
      rw [neg_neg]
      ring
  have d₁ := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := (0 : ℝ × ℝ))
  have d₂ : HasFDerivAt (fun z : ℝ × ℝ => z.1^2) (0 : (ℝ × ℝ) →L[ℝ] ℝ) 0 := by
    simpa [pow_two] using! d₁.mul d₁
  have df : HasFDerivAt f (0 : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) 0 := by
    simpa [f] using! d₂.smul_const ((0,(b^2-Real.exp 1)/3) : ℝ × ℝ)
  have dT : HasFDerivAt (saddleFlow 1) L 0 := by
    rw [funext eqT]
    simpa only [add_zero] using! L.hasFDerivAt.add df
  have smooth : ContDiff ℝ 1 (uncurry saddleFlow) := by unfold uncurry saddleFlow; fun_prop
  have fixed (t : ℝ) : saddleFlow t 0 = 0 := by ext <;> simp [saddleFlow]
  obtain ⟨⟨p, hp⟩, ⟨v, hv⟩⟩ := flowStableUnstableManifolds U A saddleFlow fixed
      smooth dT op op small small
  obtain ⟨δ,r,M,a,hδ,_,_,_,_,hs⟩ := hp.2.2.2
  obtain ⟨ε,r',M',a',hε,_,_,_,_,hu⟩ := hv.2.2.2
  refine ⟨p,v,hp,hv,?_,?_⟩
  · filter_upwards [Metric.ball_mem_nhds (0:ℝ) hδ] with x hx
    exact (saddle_exact_manifolds x (p x)).1.mp (hs x (by simpa [Metric.mem_ball] using hx)).2
  · filter_upwards [Metric.ball_mem_nhds (0:ℝ) hε] with y hy
    have h := (hu y (by simpa [Metric.mem_ball] using hy)).2
    have h' := (continuous_swap.tendsto (0 : ℝ × ℝ)).comp (h.comp tendsto_neg_atBot_atTop)
    apply (saddle_exact_manifolds (v y) y).2.1.mp
    simpa [Function.comp_def] using! h'

end FormalChem.Dynamics.StableManifold
