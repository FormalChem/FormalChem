module

public import FormalChem.Dynamics.HopfBifurcation.ReturnMap

/-!
# Return multipliers and orbital stability of the local Hopf branch

## Physical Scope
- Quantities use the units and types declared by this module.
- Positivity and regularity hypotheses mark its admissible regime.
- Equations follow the stated coordinates and constitutive conventions.
- Results cover the finite or asymptotic regime in their hypotheses.
- Behavior outside those hypotheses is not inferred by these results.
-/

@[expose] public section

noncomputable section

namespace FormalChem.Dynamics.HopfBifurcation

open Chemlib.Dynamics
open Filter Set Function
open scoped Topology ContDiff

/-- Stability in a tube about a set, allowing the phase on a cycle to vary. -/
def OrbitallyStable {V : Type*} [PseudoMetricSpace V] (Φ : Flow ℝ V) (K : Set V) : Prop :=
  ∀ ε > (0:ℝ), ∃ δ > (0:ℝ), ∀ z k, k ∈ K → dist z k < δ →
    ∀ t ≥ (0:ℝ), ∃ y ∈ K, dist (Φ t z) y < ε

/-- Attraction to a set from a tube of positive radius. -/
def OrbitallyAttracting {V : Type*} [PseudoMetricSpace V] (Φ : Flow ℝ V) (K : Set V) : Prop :=
  ∃ δ > (0:ℝ), ∀ z k, k ∈ K → dist z k < δ →
    ∀ ε > (0:ℝ), ∀ᶠ t in atTop, ∃ y ∈ K, dist (Φ t z) y < ε

section LocalFamily
variable {F : ℝ → Plane → Plane} (M : HopfBifurcationModel F)

/-- Nondegenerate Hopf bifurcation for a smooth planar vector field. The
periodic solutions satisfy the original ODE at all real times. -/
theorem hopf_bifurcation : Nonempty (HopfBranch F M.toPlanarJet) := by
  obtain ⟨G,N,equal,agree⟩ := HopfBifurcation.cutoff_model M
  rw [← equal]
  obtain ⟨q,T,P,q₀,cq,t₀,cT,tlim,hit,cycle,mult,contract,expand⟩ := N.returnMap
  let ν₀ := -N.toPlanarJet.a/N.d
  let T₀ := 2*Real.pi/N.w
  have pos : 0 < T₀ := div_pos (by positivity) N.positive_frequency
  have limT : Tendsto T (𝓝 (0,ν₀)) (𝓝 T₀) := by simpa only [t₀,T₀] using cT.continuousAt.tendsto
  have input : Tendsto (fun p : Plane => (p.1^2*p.2,(p.1,(0:ℝ)))) (𝓝 (0,ν₀)) (𝓝 (0:ℝ × Plane)) := by
    have hc : Continuous (fun p : Plane => (p.1^2*p.2,(p.1,(0:ℝ)))) := by fun_prop
    simpa [Prod.zero_eq_mk] using hc.tendsto (0,ν₀)
  have window := input.eventually (HopfBifurcation.compact_time_near N (T₀+1))
  have period := (limT.eventually_const_lt pos).and (limT.eventually_lt_const
      (by linarith : T₀ < T₀+1))
  let γ (μ r t : ℝ) := N.flow μ t (r,0)
  refine ⟨⟨q,T,P,γ,q₀,cq,fun _ _ => Flow.map_zero_apply ..,tlim,?_,?_,mult,contract,expand⟩⟩
  · filter_upwards [window,period,hit] with p h ht hh
    intro hp
    refine ⟨ht.1,fun t h₁ => ?_,hh hp.ne'⟩
    have eqn := agree _ (h t ⟨h₁.1,h₁.2.trans ht.2.le⟩)
    rw [← eqn]
    exact N.ode _ _ _
  · have limq : Tendsto (fun r : ℝ => (r,q r)) (𝓝 0) (𝓝 (0,ν₀)) :=
      tendsto_id.prodMk_nhds (by simpa only [q₀,ν₀] using cq.continuousAt.tendsto)
    filter_upwards [cycle, (limq.eventually (window.and period)).filter_mono
        nhdsWithin_le_nhds] with r hc h
    let μ := r^2*q r
    let _τ := T (r,q r)
    let curve := γ μ r
    refine ⟨hc.1,fun t => ?_,hc.2.positive,hc.2.periodic,hc.2.nonconstant⟩
    have hm := toIcoMod_mem_Ico' hc.2.positive t
    have place : curve (toIcoMod hc.2.positive 0 t) = curve t :=
      hc.2.periodic.sub_zsmul_eq (toIcoDiv hc.2.positive 0 t)
    have bd := h.1 _ ⟨hm.1,hm.2.le.trans h.2.2.le⟩
    change ‖(μ,curve _)‖ < 1 at bd
    rw [place] at bd
    have eqn := agree _ bd
    change HasDerivAt curve (F μ (curve t)) t
    rw [← eqn]
    exact N.ode _ _ _

private theorem return_stable {P : ℝ → ℝ} {r m : ℝ} (fix : P r = r)
    (der : HasDerivAt P m r) (hm : |m| < 1) :
    ∃ δ > (0:ℝ), ∃ k ∈ Ico (0:ℝ) 1, ∀ x, |x-r| < δ →
      ∀ n : ℕ, |P^[n] x-r| ≤ k^n*|x-r| := by
  let k := (1+|m|)/2
  have hk : |m| < k := by dsimp [k]; linarith
  have hk' : k < 1 := by dsimp [k]; linarith
  have hk₀ := (abs_nonneg m).trans hk.le
  have b := der.tendsto_slope.abs.eventually_lt_const hk
  rw [eventually_nhdsWithin_iff] at b
  obtain ⟨δ,hδ,H⟩ := Metric.eventually_nhds_iff.mp b
  have step (x : ℝ) (hx : |x-r| < δ) : |P x-r| ≤ k*|x-r| := by
    rcases eq_or_ne x r with rfl | ne
    · simp [fix]
    · have e := H (show dist x r < δ from hx) (show x ∈ ({r}ᶜ : Set ℝ) from ne)
      simpa [slope, fix, smul_eq_mul, ← div_eq_inv_mul, abs_div,
          div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr ne))]
        using e.le
  refine ⟨δ,hδ,k,⟨hk₀,hk'⟩,fun x hx n => ?_⟩
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply',pow_succ',mul_assoc]
    apply (step _ _).trans (mul_le_mul_of_nonneg_left ih hk₀)
    exact (ih.trans (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hk₀ hk'.le))).trans_lt hx

private theorem return_unstable {P : ℝ → ℝ} {r m : ℝ} (fix : P r = r)
    (der : HasDerivAt P m r) (hm : 1 < m) :
    ∃ δ > (0:ℝ), ∀ x ≠ r, ∃ n : ℕ, δ ≤ |P^[n] x-r| := by
  let k := (1+m)/2
  have hk : k < |m| := by dsimp [k]; linarith [le_abs_self m]
  have hk' : 1 < k := by dsimp [k]; linarith
  have b := der.tendsto_slope.abs.eventually_const_lt hk
  rw [eventually_nhdsWithin_iff] at b
  obtain ⟨δ,hδ,H⟩ := Metric.eventually_nhds_iff.mp b
  refine ⟨δ,hδ,fun x ne => ?_⟩
  by_contra! stay
  have growth (n : ℕ) : k^n*|x-r| ≤ |P^[n] x-r| := by
    induction n with
    | zero => simp
    | succ n ih =>
      have pos : 0 < k^n*|x-r| := mul_pos (pow_pos (by linarith) _) (abs_pos.mpr
          (sub_ne_zero.mpr ne))
      have nz := abs_pos.mp (pos.trans_le ih)
      have e := H (show dist (P^[n] x) r < δ from stay n) (show P^[n] x ∈
          ({r}ᶜ : Set ℝ) from sub_ne_zero.mp nz)
      rw [slope,smul_eq_mul,← div_eq_inv_mul,abs_div,fix,lt_div_iff₀ (abs_pos.mpr nz)] at e
      rw [iterate_succ_apply',pow_succ',mul_assoc]
      exact (mul_le_mul_of_nonneg_left ih (by linarith)).trans e.le
  have lim := (tendsto_pow_atTop_atTop_of_one_lt hk').atTop_mul_const (abs_pos.mpr
      (sub_ne_zero.mpr ne))
  obtain ⟨n,hn⟩ := (lim.eventually (eventually_ge_atTop δ)).exists
  exact (stay n).not_ge (hn.trans (growth n))

/-- Nearby intersections on the attracting side converge at a geometric
rate. On the repelling side every distinct starting point exits a fixed
section interval after finitely many returns. -/
theorem branch_return_stability {J : PlanarJet} (B : HopfBranch F J) :
    (J.a < 0 → ∀ᶠ r in 𝓝[>] (0:ℝ), ∃ δ > (0:ℝ), ∃ k ∈ Ico (0:ℝ) 1, ∀ x, |x-r| < δ →
      ∀ n : ℕ, |(B.poincare (r^2*B.q r))^[n] x-r| ≤ k^n*|x-r|) ∧
    (0 < J.a → ∀ᶠ r in 𝓝[>] (0:ℝ), ∃ δ > (0:ℝ), ∀ x ≠ r, ∃ n : ℕ,
      δ ≤ |(B.poincare (r^2*B.q r))^[n] x-r|) := by
  let m (r : ℝ) := deriv (B.poincare (r^2*B.q r)) r
  have hlim : Tendsto m (𝓝[>] 0) (𝓝 1) := by
    have hr : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    have lim := ((hr.pow 2).mul B.multiplier_limit).const_add 1
    simp only [zero_pow (by decide : 2 ≠ 0),zero_mul,add_zero] at lim
    apply lim.congr'
    filter_upwards [self_mem_nhdsWithin] with r hr'
    change 1+r^2*((m r-1)/r^2) = m r
    field_simp [(ne_of_gt (show 0 < r from hr'))]
    ring
  have near := (hlim.eventually_const_lt zero_lt_one).and B.cycle
  constructor
  · intro ha
    filter_upwards [near,B.contracting ha] with r h hm
    exact return_stable h.2.1 ((differentiableAt_of_deriv_ne_zero h.1.ne').hasDerivAt) hm
  · intro ha
    filter_upwards [near,B.expanding ha] with r h hm
    exact return_unstable h.2.1 ((differentiableAt_of_deriv_ne_zero h.1.ne').hasDerivAt) hm

/-- A quintic radial family realizes a supercritical Hopf branch. -/
theorem supercritical_quintic : Nonempty (HopfBranch (radialFamily 1 (-1) 1 1 0)
    (radialFamily_model 1 (-1) 1 1 0 one_ne_zero (by norm_num) zero_lt_one).toPlanarJet) :=
  hopf_bifurcation _

/-- A quintic radial family realizes a subcritical Hopf branch. -/
theorem subcritical_quintic : Nonempty (HopfBranch (radialFamily 1 1 (-1) 1 0)
    (radialFamily_model 1 1 (-1) 1 0 one_ne_zero one_ne_zero zero_lt_one).toPlanarJet) :=
  hopf_bifurcation _

end LocalFamily

private theorem periodic_range_compact {γ : ℝ → Plane} (cγ : Continuous γ) {T : ℝ}
    (hT : 0 < T) (per : Periodic γ T) : IsCompact (range γ) := by
  have image : range γ = γ '' Icc 0 T := by
    apply Subset.antisymm _ (image_subset_range ..)
    rintro _ ⟨t,rfl⟩
    have ht := toIcoMod_mem_Ico' hT t
    exact ⟨_,⟨ht.1,ht.2.le⟩,per.sub_zsmul_eq (toIcoDiv hT 0 t)⟩
  rw [image]
  exact isCompact_Icc.image cγ

private theorem section_capture (Φ : Flow ℝ Plane) {r T w : ℝ} (hT : 0 < T)
    (per : Periodic (Φ · (r, 0)) T) (hw : w ≠ 0)
    (smooth : ContDiff ℝ 1 (fun p : Plane × ℝ => Φ p.2 p.1))
    (trans : ∀ z t, Φ t z = (r, 0) → HasDerivAt (fun s => (Φ s z).2) w t)
    {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε) :
    let K := range (Φ · (r,0))
    ∃ δ > (0:ℝ), ∀ z k, k ∈ K → dist z k < δ →
      ∃ u ∈ Icc (0:ℝ) (2*T), ∃ x, |x-r| < η ∧ Φ u z = (x,0) ∧
        ∀ t ∈ Icc (0:ℝ) u, ∃ y ∈ K, dist (Φ t z) y < ε := by
  intro K
  let S := {z : Plane | ∃ u ∈ Icc (0:ℝ) (2*T), ∃ x, |x-r| < η ∧ Φ u z = (x,0) ∧
    ∀ t ∈ Icc (0:ℝ) u, ∃ y ∈ K, dist (Φ t z) y < ε}
  have sub : K ⊆ interior S := by
    rintro _ ⟨a,rfl⟩
    let k := Φ a (r,0)
    let u := toIcoMod hT (T/2) (-a)
    have um := toIcoMod_mem_Ico hT (T/2) (-a)
    have hu : u ∈ Ioo (0:ℝ) (2*T) := ⟨by dsimp [u]; linarith [um.1],by dsimp [u]; linarith [um.2]⟩
    have ret : Φ u k = (r,0) := by
      have eqn : Φ u (r,0) = Φ (-a) (r,0) := per.sub_zsmul_eq (toIcoDiv hT (T/2) (-a))
      change Φ u (Φ a (r,0)) = _
      rw [← Flow.map_add, add_comm, Flow.map_add, eqn, ← Flow.map_add, add_neg_cancel,
          Flow.map_zero_apply]
    let D (p : Plane × ℝ) := (Φ p.2 p.1).2
    have cD : ContDiffAt ℝ 1 D (k,u) := smooth.snd.contDiffAt
    have part : fderiv ℝ D (k,u) (0,1) = w :=
      ((cD.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt u
        ((hasDerivAt_const u k).prodMk (hasDerivAt_id u))).unique (trans k u ret)
    obtain ⟨τ,hτ,cτ,root⟩ := HopfBifurcation.scalar_implicit cD hw (congrArg Prod.snd ret) part
    have lim : Tendsto τ (𝓝 k) (𝓝 u) := hτ ▸ cτ.continuousAt.tendsto
    have place : Tendsto (fun z => Φ (τ z) z) (𝓝 k) (𝓝 (r,0)) := by
      rw [← ret]; exact Φ.cont'.continuousAt.tendsto.comp (lim.prodMk_nhds tendsto_id)
    have path : ∀ᶠ z in 𝓝 k, ∀ t ∈ Icc (0:ℝ) (2*T), dist (Φ t z) (Φ t k) < ε := by
      apply isCompact_Icc.eventually_forall_of_forall_eventually
      intro t _
      have c : Continuous (fun p : Plane × ℝ => dist (Φ p.2 p.1) (Φ p.2 k)) :=
        smooth.continuous.dist (Φ.cont'.comp (continuous_snd.prodMk continuous_const))
      exact c.continuousAt.eventually_lt continuousAt_const (by simpa)
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [lim.eventually (Ioo_mem_nhds hu.1 hu.2),
        (continuous_fst.continuousAt.tendsto.comp place).eventually
      (Metric.ball_mem_nhds r hη),root,path] with z ht hx he hp
    exact ⟨τ z,⟨ht.1.le,ht.2.le⟩,_,hx,Prod.ext rfl he,fun t h =>
      ⟨Φ t k,⟨t+a,Φ.map_add ..⟩,hp t ⟨h.1,h.2.trans ht.2.le⟩⟩⟩
  have compact := periodic_range_compact (Φ.cont'.comp (continuous_id.prodMk
      continuous_const)) hT per
  obtain ⟨δ,hδ,H⟩ := compact.exists_thickening_subset_open isOpen_interior sub
  exact ⟨δ,hδ,fun z k hk hz => interior_subset (H (Metric.mem_thickening_iff.mpr ⟨k,hk,hz⟩))⟩

private theorem section_flow_window (Φ : Flow ℝ Plane) (r b ε : ℝ) (hε : 0 < ε) :
    ∃ η > (0:ℝ), ∀ x, |x-r| < η → ∀ t ∈ Icc (0:ℝ) b,
      dist (Φ t (x,0)) (Φ t (r,0)) < ε := by
  apply Metric.eventually_nhds_iff.mp
  apply isCompact_Icc.eventually_forall_of_forall_eventually
  intro t _
  have c : Continuous (fun p : ℝ × ℝ => dist (Φ p.2 (p.1,0)) (Φ p.2 (r,0))) :=
    (Φ.cont'.comp (continuous_snd.prodMk (continuous_fst.prodMk continuous_const))).dist
      (Φ.cont'.comp (continuous_snd.prodMk continuous_const))
  exact c.continuousAt.eventually_lt continuousAt_const (by simpa)

private theorem section_clock (Φ : Flow ℝ Plane) (P τ : ℝ → ℝ) (x l b : ℝ) (hl : 0 < l)
    (steps : ∀ n : ℕ, let s := P^[n] x
      τ s ∈ Icc l b ∧ Φ (τ s) (s, 0) = (P s, 0)) :
    ∃ S : ℕ → ℝ, S 0 = 0 ∧ Tendsto S atTop atTop ∧ ∀ n,
      Φ (S n) (x,0) = (P^[n] x,0) ∧ S (n+1) ≤ S n+b := by
  let S (n : ℕ) := ∑ i ∈ Finset.range n, τ (P^[i] x)
  have succ (n : ℕ) : S (n+1) = S n+τ (P^[n] x) := Finset.sum_range_succ ..
  have lb (n : ℕ) : n*l ≤ S n := by
    induction n with
    | zero => simp [S]
    | succ n ih => rw [succ,Nat.cast_succ,add_mul,one_mul]; exact add_le_add ih (steps n).1.1
  refine ⟨S, by simp [S], tendsto_atTop_mono lb (tendsto_natCast_atTop_atTop.atTop_mul_const hl),
      fun n => ⟨?_, ?_⟩⟩
  · induction n with
    | zero => simp [S]
    | succ n ih => rw [succ,add_comm,Flow.map_add,ih,iterate_succ_apply']; exact (steps n).2
  · rw [succ]; exact add_le_add_right (steps n).1.2 _

/-- Geometric contraction at a transverse periodic return implies stability
and attraction for the continuous flow from all initial phases. -/
theorem attracting_periodic_section (Φ : Flow ℝ Plane) {r T w l b : ℝ} (hT : 0 < T)
    (per : Periodic (Φ · (r, 0)) T) (hw : w ≠ 0)
    (smooth : ContDiff ℝ 1 (fun p : Plane × ℝ => Φ p.2 p.1))
    (trans : ∀ z t, Φ t z = (r, 0) → HasDerivAt (fun s => (Φ s z).2) w t)
    (P τ : ℝ → ℝ) (hl : 0 < l)
    (hit : ∀ᶠ x in 𝓝 r, τ x ∈ Icc l b ∧ Φ (τ x) (x, 0) = (P x, 0))
    {d k : ℝ} (hd : 0 < d) (hk : k ∈ Ico (0 : ℝ) 1)
    (contract : ∀ x, |x - r| < d → ∀ n : ℕ, |P^[n] x - r| ≤ k ^ n*|x - r|) :
    OrbitallyStable Φ (range (Φ · (r,0))) ∧ OrbitallyAttracting Φ (range (Φ · (r,0))) := by
  obtain ⟨e,he,E⟩ := Metric.eventually_nhds_iff.mp hit
  have bound {x : ℝ} (hx : |x-r| < d) (n : ℕ) : |P^[n] x-r| ≤ |x-r| :=
    (contract x hx n).trans (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hk.1 hk.2.le))
  have clock {x : ℝ} (hx : |x-r| < min d e) := section_clock Φ P τ x l b hl
    (fun n => E ((bound (hx.trans_le (min_le_left ..)) n).trans_lt (hx.trans_le (min_le_right ..))))
  constructor
  · intro ε hε
    obtain ⟨η,hη,W⟩ := section_flow_window Φ r b ε hε
    obtain ⟨δ,hδ,H⟩ := section_capture Φ hT per hw smooth trans (lt_min (lt_min hd he) hη) hε
    refine ⟨δ,hδ,fun z y hy hz t ht => ?_⟩
    obtain ⟨u,_hu,x,hx,hitx,start⟩ := H z y hy hz
    by_cases before : t ≤ u
    · exact start t ⟨ht,before⟩
    have small := hx.trans_le (min_le_left ..)
    obtain ⟨S,S₀,lim,step⟩ := clock small
    obtain ⟨n,_,hn,hn'⟩ := lim.exists_le_lt_succ (a := 0) (x := t-u) (by rw [S₀]; linarith)
    let s := t-u-S n
    have hs : s ∈ Icc (0:ℝ) b := ⟨sub_nonneg.mpr hn,by dsimp [s]; linarith [(step n).2]⟩
    have eqn : Φ t z = Φ s (P^[n] x,0) := by
      rw [show t = s+S n+u by dsimp [s]; ring,Flow.map_add,hitx,Flow.map_add,(step n).1]
    rw [eqn]
    exact ⟨_,⟨s,rfl⟩,W _ ((bound (small.trans_le (min_le_left ..)) n).trans_lt
      (hx.trans_le (min_le_right ..))) s hs⟩
  · obtain ⟨δ,hδ,H⟩ := section_capture Φ hT per hw smooth trans (lt_min hd he) zero_lt_one
    refine ⟨δ,hδ,fun z y hy hz ε hε => ?_⟩
    obtain ⟨u,_,x,hx,hitx,_⟩ := H z y hy hz
    obtain ⟨S,_,lim,step⟩ := clock hx
    obtain ⟨η,hη,W⟩ := section_flow_window Φ r b ε hε
    have decay := (tendsto_pow_atTop_nhds_zero_of_lt_one hk.1 hk.2).mul_const |x-r|
    obtain ⟨N,hN⟩ := eventually_atTop.mp (decay.eventually_lt_const (by simpa using hη))
    filter_upwards [eventually_ge_atTop (S N+u)] with t ht
    obtain ⟨n,hn,lo,hi⟩ := lim.exists_le_lt_succ (a := N) (x := t-u) (by linarith)
    let s := t-u-S n
    have hs : s ∈ Icc (0:ℝ) b := ⟨sub_nonneg.mpr lo,by dsimp [s]; linarith [(step n).2]⟩
    rw [show t = s+S n+u by dsimp [s]; ring,Flow.map_add,hitx,Flow.map_add,(step n).1]
    exact ⟨_,⟨s,rfl⟩,W _ ((contract x (hx.trans_le (min_le_left ..)) n).trans_lt (hN n hn)) s hs⟩

private theorem isolated_section (Φ : Flow ℝ Plane) {r T w : ℝ} (hT : 0 < T)
    (per : Periodic (Φ · (r, 0)) T) (hw : w ≠ 0)
    (trans : ∀ z t, Φ t z = (r, 0) → HasDerivAt (fun s => (Φ s z).2) w t) :
    ∀ᶠ x in 𝓝 r, (x,0) ∈ range (Φ · (r,0)) → x = r := by
  let γ := (Φ · (r,0))
  have cγ : Continuous γ := Φ.cont'.comp (continuous_id.prodMk continuous_const)
  have cond : ∀ᶠ x in 𝓝 r, ∀ t ∈ Icc (0:ℝ) T, γ t = (x,0) → x = r := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro t _
    by_cases hit : γ t = (r,0)
    · have ne := (trans (r,0) t hit).eventually_ne (c := 0) hw
      rw [eventually_nhdsWithin_iff] at ne
      filter_upwards [(continuous_snd.tendsto (r,t)).eventually ne] with p hp he
      by_cases same : p.2 = t
      · exact (congrArg Prod.fst (he.symm.trans (same ▸ hit)))
      · exact (hp same (by change (γ p.2).2 = 0; rw [he])).elim
    · have ne := (isOpen_ne_fun (cγ.comp continuous_snd : Continuous (fun p : ℝ × ℝ => γ p.2))
        (continuous_fst.prodMk (continuous_const (y := (0:ℝ))))).mem_nhds (x := (r,t)) hit
      exact Filter.Eventually.mono ne fun _ hh he => (hh he).elim
  filter_upwards [cond] with x hx
  rintro ⟨a,ha⟩
  have hm := toIcoMod_mem_Ico' hT a
  exact hx _ ⟨hm.1,hm.2.le⟩ ((per.sub_zsmul_eq (toIcoDiv hT 0 a)).trans ha)

/-- Finite escape on the section contradicts stability of the entire cycle.
Compactness separates the intervening closed section annulus from the orbit. -/
theorem repelling_periodic_section (Φ : Flow ℝ Plane) {r T w : ℝ} (hT : 0 < T)
    (per : Periodic (Φ · (r, 0)) T) (hw : w ≠ 0)
    (trans : ∀ z t, Φ t z = (r, 0) → HasDerivAt (fun s => (Φ s z).2) w t)
    (P τ : ℝ → ℝ) (cP : ContinuousAt P r) (fixP : P r = r)
    (hit : ∀ᶠ x in 𝓝 r, 0 ≤ τ x ∧ Φ (τ x) (x, 0) = (P x, 0))
    {d : ℝ} (hd : 0 < d) (escape : ∀ x ≠ r, ∃ n : ℕ, d ≤ |P^[n] x - r|) :
    ¬ OrbitallyStable Φ (range (Φ · (r,0))) := by
  let K := range (Φ · (r,0))
  have compact : IsCompact K := periodic_range_compact
    (Φ.cont'.comp (continuous_id.prodMk continuous_const)) hT per
  obtain ⟨e,he,iso⟩ := Metric.eventually_nhds_iff.mp (isolated_section Φ hT per hw trans)
  have near : ∀ᶠ x in 𝓝 r, dist (P x) r < e/2 := by
    simpa only [fixP] using cP.tendsto.eventually (Metric.ball_mem_nhds _ (half_pos he))
  obtain ⟨v,hv,V⟩ := Metric.eventually_nhds_iff.mp (near.and hit)
  let a := min v d
  have ha : 0 < a := lt_min hv hd
  let W := {z : Plane | z.2 ≠ 0 ∨ |z.1-r| < a ∨ e/2 < |z.1-r|}
  have c : Continuous (fun z : Plane => |z.1-r|) := (continuous_fst.sub continuous_const).abs
  have op : IsOpen W := (isOpen_ne_fun continuous_snd continuous_const).union
    ((isOpen_lt c continuous_const).union (isOpen_lt continuous_const c))
  have sub : K ⊆ W := by
    intro z hz
    by_cases z₂ : z.2 = 0
    · by_cases far : e/2 < |z.1-r|
      · exact Or.inr (Or.inr far)
      · have eqn := iso (y := z.1) (show dist z.1 r < e by
        rw [Real.dist_eq]; linarith) (by rw [show (z.1, 0) = z from Prod.ext rfl z₂.symm]; exact hz)
        exact Or.inr (Or.inl (by simpa [eqn] using ha))
    · exact Or.inl z₂
  obtain ⟨ε,hε,A⟩ := compact.exists_thickening_subset_open op sub
  intro stable
  obtain ⟨δ,hδ,B⟩ := stable ε hε
  let x := r + min δ a / 2
  have hmin : 0 < min δ a := lt_min hδ ha
  have distance : |x-r| = min δ a/2 := by
      dsimp [x]; rw [add_sub_cancel_left, abs_of_pos (by positivity)]
  have xs : |x-r| < a := by rw [distance]; linarith [min_le_right δ a]
  have xd : dist ((x,0):Plane) (r,0) < δ := by
    simp only [Prod.dist_eq, dist_self, Real.dist_eq, distance,
        max_eq_left (by positivity : (0:ℝ) ≤ min δ a/2)]
    linarith [min_le_left δ a]
  have stay (t : ℝ) (ht : 0 ≤ t) : Φ t (x,0) ∈ W :=
    A (Metric.mem_thickening_iff.mpr (B _ _ ⟨0,Φ.map_zero_apply _⟩ xd t ht))
  have induct (n : ℕ) : |P^[n] x-r| < a ∧ ∃ t ≥ (0:ℝ), Φ t (x,0) = (P^[n] x,0) := by
    induction n with
    | zero => exact ⟨xs,0,le_rfl,Φ.map_zero_apply _⟩
    | succ n ih =>
      obtain ⟨small,t,ht,eqn⟩ := ih
      obtain ⟨near',htau,ret⟩ := V (small.trans_le (min_le_left ..))
      have htime := add_nonneg htau ht
      have val : Φ (τ (P^[n] x)+t) (x,0) = (P (P^[n] x),0) := by rw [Flow.map_add,eqn,ret]
      have inside := stay _ htime
      rw [val] at inside
      rw [iterate_succ_apply']
      exact ⟨inside.elim (fun h => (h rfl).elim) (fun h => h.resolve_right near'.le.not_gt),
          _, htime, val⟩
  obtain ⟨n,hn⟩ := escape x (by dsimp [x]; linarith)
  exact (induct n).1.not_ge ((min_le_right ..).trans hn)

private theorem axis_transverse {F : ℝ → Plane → Plane} (M : FlowAssumptions F)
    {q : ℝ → ℝ} (cq : ContinuousAt q 0) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < (F (r^2*q r) (r,0)).2 := by
  obtain ⟨G,_,cG,_,H,_⟩ := M.normalizedField
  let e : Plane := (1,0)
  let f (r : ℝ) := M.w+r*(M.toPlanarJet.Q e).2+r^2*(G ((q r,e),r)).2
  have c := cG.continuous
  have cf : ContinuousAt f 0 := by dsimp [f]; fun_prop
  have lim : Tendsto f (𝓝 0) (𝓝 M.w) := by simpa [f] using cf.tendsto
  filter_upwards [(lim.eventually_const_lt M.positive_frequency).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with r hv hr
  have eqn := congrArg Prod.snd (H (q r) e r)
  simp only [Prod.smul_mk, smul_eq_mul, mul_one, mul_zero, rotation, Prod.snd_add,
      Prod.smul_snd, e] at eqn
  rw [eqn]
  convert mul_pos (show 0 < r from hr) hv using 1
  dsimp [f,e]; ring

private theorem flow_window_gronwall {F : ℝ → Plane → Plane} (M : FlowAssumptions F) (μ b : ℝ)
    {K : Set Plane} (cK : IsCompact K) :
    ∃ A > (0:ℝ), ∀ z k, k ∈ K → dist z k < 1 → ∀ t ∈ Icc (0:ℝ) b,
      dist (M.flow μ t z) (M.flow μ t k) ≤ dist z k*A := by
  let Φ := M.flow μ
  let U := Metric.cthickening 1 K
  have cU : IsCompact U := cK.cthickening
  let S := Φ.toFun.uncurry '' (Icc 0 b ×ˢ U)
  have cS : IsCompact S := (isCompact_Icc.prod cU).image Φ.cont'
  have sm : ContDiff ℝ 1 (F μ) := (M.smooth.comp (contDiff_const.prodMk contDiff_id)).of_le
      (by simp)
  obtain ⟨L, lip⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact cS
      sm.locallyLipschitz.locallyLipschitzOn
  refine ⟨Real.exp (L*b),Real.exp_pos _,fun z k hk hz t ht => ?_⟩
  have uk : k ∈ U := Metric.self_subset_cthickening K hk
  have uz : z ∈ U := Metric.thickening_subset_cthickening 1 K (Metric.mem_thickening_iff.mpr ⟨k,
      hk, hz⟩)
  have bound := dist_le_of_trajectories_ODE_of_mem (v := fun _ => F μ) (s := fun _ => S)
    (fun _ _ => lip) (HasDerivAt.continuousOn fun s _ => M.ode μ z s)
    (fun s _ => (M.ode μ z s).hasDerivWithinAt) (fun s hs => ⟨(s, z),
        ⟨Ico_subset_Icc_self hs, uz⟩, rfl⟩)
    (HasDerivAt.continuousOn fun s _ => M.ode μ k s) (fun s _ => (M.ode μ k s).hasDerivWithinAt)
    (fun s hs => ⟨(s,k),⟨Ico_subset_Icc_self hs,uk⟩,rfl⟩)
    (by simp : dist (Φ 0 z) (Φ 0 k) ≤ dist z k) t ht
  rw [sub_zero] at bound
  exact bound.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 L.val_nonneg)) dist_nonneg)

/-- Arbitrary phases near a periodic orbit first meet the positive ray within
two periods, at a section radius that approaches the cycle radius. -/
def FirstSectionHit (Φ : Flow ℝ Plane) (K : Set Plane) (r T : ℝ) : Prop :=
  ∀ η > (0:ℝ), ∃ δ > (0:ℝ), ∀ z k, k ∈ K → dist z k < δ →
    ∃ t ∈ Icc (0:ℝ) (2*T), ∃ x > (0:ℝ), |x-r| < η ∧ Φ t z = (x,0) ∧
      ∀ v ∈ Ico (0:ℝ) t, ∀ s > (0:ℝ), Φ v z ≠ (s,0)

/-- Before twice the branch period, every sufficiently close initial point
has a first intersection with the positive ray. Its radius can be confined
to any prescribed interval about the branch radius. -/
theorem branch_first_section_hit {F : ℝ → Plane → Plane} (M : FlowAssumptions F)
    (B : HopfBranch F M.toPlanarJet) (flow : ∀ μ r t, B.trajectory μ r t = M.flow μ t (r, 0)) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), let μ := r^2*B.q r
      FirstSectionHit (M.flow μ) (range (B.trajectory μ r)) r (B.time (r,B.q r)) := by
  filter_upwards [HopfBifurcation.cycle_axis_unique M B flow, B.cycle,
      axis_transverse M B.regular.continuousAt,
    self_mem_nhdsWithin] with r unique cyc transverse hr
  let μ := r^2*B.q r
  let Φ := M.flow μ
  let T := B.time (r,B.q r)
  let K := range (B.trajectory μ r)
  have eqn : B.trajectory μ r = (Φ · (r,0)) := funext (flow μ r)
  have per : Periodic (Φ · (r,0)) T := eqn ▸ cyc.2.periodic
  have compact : IsCompact K := periodic_range_compact
    (continuous_iff_continuousAt.mpr fun t =>
        (cyc.2.trajectory t).continuousAt) cyc.2.positive cyc.2.periodic
  have sm : ContDiff ℝ 1 (fun p : Plane × ℝ => Φ p.2 p.1) :=
    (M.flow_smooth.comp (show ContDiff ℝ ∞ (fun p : Plane × ℝ =>
        ((μ, p.2), p.1)) by fun_prop)).of_le (by simp)
  have pos : 0 < r := hr
  obtain ⟨d,hd,cap⟩ := section_capture Φ cyc.2.positive per transverse.ne' sm (fun z t h => by
    rw [← h]; exact (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (M.ode μ z t))
    (half_pos pos) zero_lt_one
  dsimp only
  intro η hη
  let U := {p : Plane | p.2 ≠ 0 ∨ p.1 < 0 ∨ (0 < p.1 ∧ |p.1-r| < η)}
  have abscont : Continuous (fun p : Plane => |p.1-r|) := (continuous_fst.sub continuous_const).abs
  have op : IsOpen U := by
    change IsOpen ({p : Plane | p.2 ≠ 0} ∪ ({p : Plane | p.1 < 0} ∪
      ({p : Plane | 0 < p.1} ∩ {p : Plane | |p.1-r| < η})))
    exact (isOpen_ne_fun continuous_snd continuous_const).union
      ((isOpen_lt continuous_fst continuous_const).union ((isOpen_lt continuous_const
          continuous_fst).inter
      (isOpen_lt abscont continuous_const)))
  have sub : K ⊆ U := by
    rintro _ ⟨a,rfl⟩
    by_cases hy : (B.trajectory μ r a).2 = 0
    · by_cases hx : 0 ≤ (B.trajectory μ r a).1
      · have point := unique a hx hy
        exact Or.inr (Or.inr (by rw [point]; simpa using And.intro pos hη))
      · exact Or.inr (Or.inl (lt_of_not_ge hx))
    · exact Or.inl hy
  obtain ⟨ε,hε,tube⟩ := compact.exists_thickening_subset_open op sub
  obtain ⟨A,hA,gr⟩ := flow_window_gronwall M μ (2*T) compact
  refine ⟨min d (min 1 (ε/A)),lt_min hd (lt_min zero_lt_one (div_pos hε hA)),?_⟩
  intro z k hk hz
  have hk' : k ∈ range (Φ · (r,0)) := eqn ▸ hk
  obtain ⟨u,hu,x,hx,hit,_⟩ := cap z k hk' (hz.trans_le (min_le_left ..))
  have xpos : 0 < x := by linarith [(abs_lt.mp hx).1]
  let S := {s : ℝ | s ∈ Icc (0:ℝ) u ∧ 0 ≤ (Φ s z).1 ∧ (Φ s z).2 = 0}
  have c : Continuous (Φ · z) := Φ.cont'.comp (continuous_id.prodMk continuous_const)
  have cS : IsCompact S := isCompact_Icc.inter_right
    ((isClosed_le continuous_const c.fst).inter (isClosed_eq c.snd continuous_const))
  have uS : u ∈ S := ⟨⟨hu.1,le_rfl⟩,by rw [hit]; exact xpos.le,by rw [hit]⟩
  obtain ⟨t,ht,first⟩ := cS.exists_isLeast ⟨u,uS⟩
  have ht' : t ∈ Icc (0:ℝ) (2*T) := ⟨ht.1.1,ht.1.2.trans hu.2⟩
  have near := hz.trans_le (min_le_right ..)
  have dk := gr z k hk (near.trans_le (min_le_left ..)) t ht'
  have place : Φ t z ∈ U := by
    apply tube (Metric.mem_thickening_iff.mpr ⟨Φ t k,?_,dk.trans_lt ((lt_div_iff₀ hA).mp
      (near.trans_le (min_le_right ..)))⟩)
    obtain ⟨a,rfl⟩ := hk'
    exact ⟨t+a,(eqn ▸ Φ.map_add t a (r,0) : B.trajectory μ r (t+a) = Φ t (Φ a (r,0)))⟩
  have good := (place.resolve_left (not_not.mpr ht.2.2)).resolve_left (not_lt.mpr ht.2.1)
  refine ⟨t,ht',(Φ t z).1,good.1,good.2,Prod.ext rfl ht.2.2,?_⟩
  intro v hv s hs h
  exact hv.2.not_ge (first (show v ∈ S from ⟨⟨hv.1,hv.2.le.trans ht.1.2⟩,
    by rw [h]; exact hs.le,by rw [h]⟩))

/-- The return-map branch of a complete smooth planar flow, with stability
and attraction in continuous time on the supercritical side and instability
on the subcritical side. -/
theorem branch_orbital_stability {F : ℝ → Plane → Plane} (M : FlowAssumptions F) :
    ∃ B : HopfBranch F M.toPlanarJet,
      (∀ μ r t, B.trajectory μ r t = M.flow μ t (r,0)) ∧
      ContinuousAt B.time (0,-M.toPlanarJet.a/M.d) ∧
      B.time (0,-M.toPlanarJet.a/M.d) = 2*Real.pi/M.w ∧
      ∀ᶠ r in 𝓝[>] (0:ℝ), let μ := r^2*B.q r
        let K := range (B.trajectory μ r)
        FirstSectionHit (M.flow μ) K r (B.time (r,B.q r)) ∧
        (M.toPlanarJet.a < 0 → OrbitallyStable (M.flow μ) K ∧ OrbitallyAttracting (M.flow μ) K) ∧
        (0 < M.toPlanarJet.a → ¬ OrbitallyStable (M.flow μ) K) := by
  obtain ⟨q,T,P,q₀,cq,t₀,cT,tlim,hit,cycle,mult,contract,expand⟩ := M.returnMap
  let ν := -M.toPlanarJet.a/M.d
  let T₀ := 2*Real.pi/M.w
  have pos : 0 < T₀ := div_pos (by positivity) M.positive_frequency
  have limT : Tendsto T (𝓝 (0,ν)) (𝓝 T₀) := by simpa only [t₀,ν,T₀] using cT.continuousAt.tendsto
  have bounds := (limT.eventually_const_lt (show T₀/2 < T₀ by linarith)).and
    (limT.eventually_lt_const (show T₀ < 2*T₀ by linarith))
  let γ (μ r t : ℝ) := M.flow μ t (r,0)
  let B : HopfBranch F M.toPlanarJet :=
    ⟨q,T,P,γ,q₀,cq,fun _ _ => Flow.map_zero_apply ..,tlim,by
      filter_upwards [bounds,hit] with p hp hh
      exact fun hr => ⟨(half_pos pos).trans hp.1,fun t _ => M.ode _ _ _,hh hr.ne'⟩,
      cycle,mult,contract,expand⟩
  refine ⟨B,fun _ _ _ => rfl,cT.continuousAt,t₀,?_⟩
  have limq : Tendsto (fun r : ℝ => (r,q r)) (𝓝 0) (𝓝 (0,ν)) :=
    tendsto_id.prodMk_nhds (by simpa only [q₀,ν] using cq.continuousAt.tendsto)
  have localHit := limq.eventually (eventually_eventually_nhds.mpr (hit.and bounds))
  have contracting := (branch_return_stability B).1
  have expanding := (branch_return_stability B).2
  have localData : ∀ᶠ r in 𝓝[>] (0:ℝ), let μ := r^2*q r
      ∀ᶠ x in 𝓝 r, T (x,μ/x^2) ∈ Icc (T₀/2) (2*T₀) ∧
        M.flow μ (T (x,μ/x^2)) (x,0) = (P μ x,0) := by
    filter_upwards [localHit.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with r H hr
    have nr := (show 0 < r from hr).ne'
    let μ := r^2*q r
    have cp : ContinuousAt (fun x : ℝ => (x,μ/x^2)) r := continuousAt_id.prodMk
      (continuousAt_const.div (continuousAt_id.pow 2) (pow_ne_zero 2 nr))
    have cp' : Tendsto (fun x : ℝ => (x,μ/x^2)) (𝓝 r) (𝓝 (r,q r)) := by
      simpa [μ,mul_div_cancel_left₀ _ (pow_ne_zero 2 nr)] using cp.tendsto
    filter_upwards [cp'.eventually H,continuousAt_id.eventually_ne nr] with x h nx
    change x ≠ 0 at nx
    exact ⟨⟨h.2.1.le,h.2.2.le⟩,by
      have cancel : x^2*(μ/x^2) = μ := by field_simp
      simpa only [cancel] using h.1 nx⟩
  have firstHit := branch_first_section_hit M B (fun _ _ _ => rfl)
  have positive := axis_transverse M cq.continuousAt
  rcases lt_or_gt_of_ne M.nondegenerate with ha | ha
  · filter_upwards [contracting ha,localData,cycle,positive,firstHit] with r H D C V first
    obtain ⟨d,hd,k,hk,H⟩ := H
    let μ := r^2*q r
    have sm : ContDiff ℝ 1 (fun p : Plane × ℝ => M.flow μ p.2 p.1) :=
      (M.flow_smooth.comp (show ContDiff ℝ ∞ (fun p : Plane × ℝ =>
          ((μ, p.2), p.1)) by fun_prop)).of_le (by simp)
    refine ⟨first,fun _ => attracting_periodic_section (M.flow μ) C.2.positive C.2.periodic V.ne' sm
      (fun z t h => ?_) (P μ) _ (half_pos pos) D hd hk H,fun h => (ha.asymm h).elim⟩
    rw [← h]
    exact (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (M.ode μ z t)
  · filter_upwards [expanding ha,expand ha,localData,cycle,positive,firstHit] with r H m D C V first
    obtain ⟨d,hd,H⟩ := H
    let μ := r^2*q r
    refine ⟨first, fun h => (ha.asymm h).elim, fun _ => repelling_periodic_section
        (M.flow μ) C.2.positive
      C.2.periodic V.ne' (fun z t h => ?_) (P μ) _ (differentiableAt_of_deriv_ne_zero
        ((lt_trans zero_lt_one m).ne')).continuousAt C.1 (D.mono fun _ h =>
            ⟨(half_pos pos).le.trans h.1.1, h.2⟩) hd H⟩
    rw [← h]
    exact (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (M.ode μ z t)

private theorem smooth_trajectory_unique (f : Plane → Plane) (cf : ContDiff ℝ 1 f)
    (p q : ℝ → Plane) (cp : Continuous p) (cq : Continuous q) {T : ℝ} (hT : 0 ≤ T)
    (dp : ∀ t ∈ Icc 0 T, HasDerivAt p (f (p t)) t)
    (dq : ∀ t ∈ Icc 0 T, HasDerivAt q (f (q t)) t) (init : p 0 = q 0) : p T = q T := by
  let S := p '' Icc 0 T ∪ q '' Icc 0 T
  have comp : IsCompact S := (isCompact_Icc.image cp).union (isCompact_Icc.image cq)
  obtain ⟨L,lip⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact comp
    (fun x (_ : x ∈ S) => by
      obtain ⟨C,U,hU,H⟩ := cf.locallyLipschitz x
      exact ⟨C,U,mem_nhdsWithin_of_mem_nhds hU,H⟩)
  exact ODE_solution_unique_of_mem_Icc_right (v := fun _ => f) (s := fun _ => S)
    (fun _ _ => lip) cp.continuousOn (fun s hs => (dp s (Ico_subset_Icc_self hs)).hasDerivWithinAt)
    (fun s hs => Or.inl ⟨s,Ico_subset_Icc_self hs,rfl⟩) cq.continuousOn
    (fun s hs => (dq s (Ico_subset_Icc_self hs)).hasDerivWithinAt)
    (fun s hs => Or.inr ⟨s,Ico_subset_Icc_self hs,rfl⟩) init ⟨hT,le_rfl⟩

private theorem stable_local_transfer (Φ Ψ : Flow ℝ Plane) (K U : Set Plane)
    (comp : IsCompact K) (op : IsOpen U) (sub : K ⊆ U)
    (agree : ∀ z t, 0 ≤ t → (∀ s ∈ Icc 0 t, Φ s z ∈ U) → Φ t z = Ψ t z)
    (S : OrbitallyStable Φ K) :
    OrbitallyStable Ψ K ∧ (OrbitallyAttracting Φ K → OrbitallyAttracting Ψ K) := by
  obtain ⟨η,hη,tube⟩ := comp.exists_thickening_subset_open op sub
  obtain ⟨δ,hδ,stay⟩ := S η hη
  have same {z k} (hk : k ∈ K) (hz : dist z k < δ) (t : ℝ) (ht : 0 ≤ t) : Φ t z = Ψ t z :=
    agree z t ht fun s hs => tube (Metric.mem_thickening_iff.mpr (stay z k hk hz s hs.1))
  constructor
  · intro ε hε
    obtain ⟨v,hv,H⟩ := S ε hε
    exact ⟨min v δ,lt_min hv hδ,fun z k hk hz t ht => by
      rw [← same hk (hz.trans_le (min_le_right ..)) t ht]; exact H z k hk
          (hz.trans_le (min_le_left ..)) t ht⟩
  · rintro ⟨v,hv,H⟩
    refine ⟨min v δ,lt_min hv hδ,fun z k hk hz ε hε => ?_⟩
    filter_upwards [H z k hk (hz.trans_le (min_le_left ..)) ε hε,
        eventually_ge_atTop (0:ℝ)] with t h ht
    rwa [← same hk (hz.trans_le (min_le_right ..)) t ht]

/-- A smooth local Hopf family admits a complete cutoff flow. Its branch
solves the original equation inside the cutoff ball. Any complete flow of
the original equation has the same orbital stability on that branch. -/
theorem local_branch_orbital_stability {F : ℝ → Plane → Plane} (M : HopfBifurcationModel F) :
    ∃ (B : HopfBranch F M.toPlanarJet) (Φ : ℝ → Flow ℝ Plane),
      (∀ μ z t, ‖(μ,Φ μ t z)‖ < 1 → HasDerivAt (Φ μ · z) (F μ (Φ μ t z)) t) ∧
      (∀ᶠ r in 𝓝[>] (0:ℝ), let μ := r^2*B.q r
        let K := range (B.trajectory μ r)
        (∀ t, B.trajectory μ r t = Φ μ t (r,0) ∧ ‖(μ,B.trajectory μ r t)‖ < 1) ∧
        FirstSectionHit (Φ μ) K r (B.time (r,B.q r)) ∧
        (M.toPlanarJet.a < 0 → OrbitallyStable (Φ μ) K ∧ OrbitallyAttracting (Φ μ) K) ∧
        (0 < M.toPlanarJet.a → ¬ OrbitallyStable (Φ μ) K)) ∧
      ∀ᶠ r in 𝓝[>] (0:ℝ),
      let μ := r^2*B.q r
      let K := range (B.trajectory μ r)
      ∀ Ψ : Flow ℝ Plane, (∀ z t, HasDerivAt (Ψ · z) (F μ (Ψ t z)) t) →
        (M.toPlanarJet.a < 0 → OrbitallyStable Ψ K ∧ OrbitallyAttracting Ψ K) ∧
        (0 < M.toPlanarJet.a → ¬ OrbitallyStable Ψ K) := by
  obtain ⟨G,N,equal,agree⟩ := HopfBifurcation.cutoff_model M
  rw [← equal]
  obtain ⟨B,flow,ct,t₀,stable⟩ := branch_orbital_stability N
  let ν := -N.toPlanarJet.a/N.d
  let T₀ := 2*Real.pi/N.w
  have limT : Tendsto B.time (𝓝 (0,ν)) (𝓝 T₀) := by simpa only [t₀,ν,T₀] using ct.tendsto
  have input : Tendsto (fun p : Plane => (p.1^2*p.2,(p.1,(0:ℝ)))) (𝓝 (0,ν)) (𝓝 (0:ℝ × Plane)) := by
    have hc : Continuous (fun p : Plane => (p.1^2*p.2,(p.1,(0:ℝ)))) := by fun_prop
    simpa [Prod.zero_eq_mk] using hc.tendsto (0,ν)
  have window := input.eventually (HopfBifurcation.compact_time_near N (T₀+1))
  have period := limT.eventually_lt_const (by linarith : T₀ < T₀+1)
  have along : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ t, ‖(r^2*B.q r,B.trajectory (r^2*B.q r) r t)‖ < 1 := by
    have limq : Tendsto (fun r : ℝ => (r,B.q r)) (𝓝 0) (𝓝 (0,ν)) :=
      tendsto_id.prodMk_nhds (by simpa only [B.parameter,ν] using B.regular.continuousAt.tendsto)
    filter_upwards [B.cycle, (limq.eventually (window.and period)).filter_mono
        nhdsWithin_le_nhds] with r hc h
    intro t
    have hm := toIcoMod_mem_Ico' hc.2.positive t
    have eqn := hc.2.periodic.sub_zsmul_eq (x := t) (toIcoDiv hc.2.positive 0 t)
    rw [← eqn,flow]
    exact h.1 _ ⟨hm.1,hm.2.le.trans h.2.le⟩
  let B' : HopfBranch F N.toPlanarJet :=
    { B with
      section_hit := by
        filter_upwards [B.section_hit,window,period] with p H W T
        intro hp
        obtain ⟨pos,sol,hit⟩ := H hp
        refine ⟨pos,fun t ht => ?_,hit⟩
        have atT := W t ⟨ht.1,ht.2.trans T.le⟩
        rw [← flow] at atT
        rw [← agree _ atT]; exact sol t ht
      cycle := by
        filter_upwards [B.cycle,along] with r hc inside
        exact ⟨hc.1,fun t => by rw [← agree _ (inside t)]; exact hc.2.trajectory t,
          hc.2.positive,hc.2.periodic,hc.2.nonconstant⟩ }
  refine ⟨B',N.flow,fun μ z t inside => ?_,?_,?_⟩
  · rw [← agree _ inside]; exact N.ode μ z t
  · filter_upwards [along,stable] with r inside H
    exact ⟨fun t => ⟨flow _ _ t,inside t⟩,H⟩
  filter_upwards [B.cycle,along,stable] with r hc inside H
  let μ := r^2*B.q r
  let K := range (B.trajectory μ r)
  let U := {z : Plane | ‖(μ,z)‖ < 1}
  have comp : IsCompact K := periodic_range_compact
    (continuous_iff_continuousAt.mpr fun t =>
        (hc.2.trajectory t).continuousAt) hc.2.positive hc.2.periodic
  have op : IsOpen U := isOpen_lt (continuous_const.prodMk continuous_id).norm continuous_const
  have sub : K ⊆ U := by rintro _ ⟨t,rfl⟩; exact inside t
  dsimp only
  intro Ψ ode
  let Φ := N.flow μ
  have cΦ (z : Plane) : Continuous (Φ · z) := Φ.cont'.comp (continuous_id.prodMk continuous_const)
  have cΨ (z : Plane) : Continuous (Ψ · z) := Ψ.cont'.comp (continuous_id.prodMk continuous_const)
  have cF : ContDiff ℝ 1 (F μ) := (M.smooth.comp (contDiff_const.prodMk contDiff_id)).of_le
      (by simp)
  have cG : ContDiff ℝ 1 (G μ) := (N.smooth.comp (contDiff_const.prodMk contDiff_id)).of_le
      (by simp)
  constructor
  · intro ha
    obtain ⟨S,A⟩ := H.2.1 ha
    have tr := stable_local_transfer Φ Ψ K U comp op sub (fun z t ht near =>
      smooth_trajectory_unique _ cF _ _ (cΦ z) (cΨ z) ht (fun s hs => by
        rw [← agree _ (near s hs)]; exact N.ode _ _ _) (fun s _ => ode z s)
        ((Φ.map_zero_apply z).trans (Ψ.map_zero_apply z).symm)) S
    exact ⟨tr.1,tr.2 A⟩
  · intro ha S
    apply H.2.2 ha
    exact (stable_local_transfer Ψ Φ K U comp op sub (fun z t ht near =>
      smooth_trajectory_unique _ cG _ _ (cΨ z) (cΦ z) ht (fun s hs => by
        rw [agree _ (near s hs)]; exact ode z s) (fun s _ => N.ode μ z s)
        ((Ψ.map_zero_apply z).trans (Φ.map_zero_apply z).symm)) S).1

end FormalChem.Dynamics.HopfBifurcation
