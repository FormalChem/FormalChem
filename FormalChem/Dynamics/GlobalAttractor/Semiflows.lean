module

public import Chemlib.Dynamics.LaSalle
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Topology.MetricSpace.Thickening

/-!
# Global attractors and complete trajectories of continuous semiflows

## Physical Scope
- Quantities use the units and types declared by this module.
- Positivity and regularity hypotheses mark its admissible regime.
- Equations follow the stated coordinates and constitutive conventions.
- Results cover the finite or asymptotic regime in their hypotheses.
- Behavior outside those hypotheses is not inferred by these results.
-/

@[expose] public section

namespace FormalChem.Dynamics.GlobalAttractor

open Set Filter Topology
open scoped NNReal
noncomputable section

variable {X : Type*} [MetricSpace X]

/-- The acting monoid consists of nonnegative real times. -/
abbrev Semiflow (X : Type*) [MetricSpace X] := Flow ℝ≥0 X

variable (S : Semiflow X)

/-- Limit states reached from a set at arbitrarily late times. -/
abbrev setOmega (B : Set X) := omegaLimit atTop S B

/-- The omega limit is the intersection of the closed forward tails. -/
theorem setOmega_eq (B : Set X) :
    setOmega S B = ⋂ s : ℝ≥0, closure (image2 (⇑S) (Ici s) B) := by
  apply Subset.antisymm
  · exact subset_iInter fun s => omegaLimit_subset_closure_image2 _ _ _ (Ici_mem_atTop s)
  · intro x hx
    apply mem_iInter₂.mpr
    intro u hu
    obtain ⟨s, hs⟩ := eventually_atTop.mp hu
    exact closure_mono (image2_subset (fun t ht => hs t ht) Subset.rfl) (mem_iInter.mp hx s)

/-- Uniform eventual containment of each bounded set. -/
def Absorbing (K : Set X) : Prop :=
  ∀ B : Set X, Bornology.IsBounded B → ∀ᶠ t in atTop, MapsTo (S t) B K

/-- Attraction in the one-sided Hausdorff sense. -/
def AttractsBounded (A : Set X) : Prop :=
  ∀ B : Set X, Bornology.IsBounded B → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ t in atTop, MapsTo (S t) B (Metric.thickening ε A)

/-- Every time map sends the set onto itself. -/
def StrictlyInvariant (A : Set X) : Prop := ∀ t, S t '' A = A

/-- A compact strictly invariant set attracting every bounded set. -/
def IsGlobalAttractor (A : Set X) : Prop :=
  IsCompact A ∧ StrictlyInvariant S A ∧ AttractsBounded S A

private theorem shift_subset {B K : Set X} {T : ℝ≥0} (h : MapsTo (S T) B K) :
    setOmega S B ⊆ setOmega S K := by
  simp only [setOmega_eq, subset_iInter_iff]
  intro s
  apply (iInter_subset _ (s + T)).trans
  apply closure_mono
  rintro _ ⟨t, ht, x, hx, rfl⟩
  refine ⟨t - T, show s ≤ t - T from le_tsub_of_add_le_right (show s + T ≤ t from ht),
      S T x, h hx, ?_⟩
  rw [← S.map_add, tsub_add_cancel_of_le (show T ≤ t from le_add_self.trans ht)]

private theorem confined {K : Set X} (hc : IsCompact K) (ha : Absorbing S K) :
    setOmega S K ⊆ K := by
  obtain ⟨T, hT⟩ := eventually_atTop.mp (ha K hc.isBounded)
  exact (omegaLimit_subset_closure_image2 _ _ _ (Ici_mem_atTop T)).trans
    (closure_minimal (image2_subset_iff.mpr fun t ht _ hx => hT t ht hx) hc.isClosed)

/-- A compact absorbing set has a nonempty omega limit in a nonempty space. -/
theorem attractor_nonempty [Nonempty X] {K : Set X} (hc : IsCompact K) (ha : Absorbing S K) :
    (setOmega S K).Nonempty := by
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨t, ht⟩ := (ha {x} (Bornology.isBounded_singleton)).exists
  have h := ha K hc.isBounded
  exact nonempty_omegaLimit_of_isCompact_absorbing _ _ _ hc
    ⟨_, h, closure_minimal (image2_subset_iff.mpr fun _ hs => hs) hc.isClosed⟩
    ⟨S t x, ht (mem_singleton x)⟩

/-- The omega limit of a compact absorbing set is compact. -/
theorem attractor_compact {K : Set X} (hc : IsCompact K) (ha : Absorbing S K) :
    IsCompact (setOmega S K) :=
  hc.of_isClosed_subset (isClosed_omegaLimit ..) (confined S hc ha)

private theorem mem_setOmega_of_tendsto {B : Set X} {t : ℕ → ℝ≥0} {x : ℕ → X} {p : X}
    (ht : Tendsto t atTop atTop) (hx : ∀ n, x n ∈ B)
    (hp : Tendsto (fun n => S (t n) (x n)) atTop (𝓝 p)) : p ∈ setOmega S B := by
  rw [setOmega_eq]
  apply mem_iInter.mpr
  intro a
  apply isClosed_closure.mem_of_tendsto hp
  filter_upwards [ht.eventually_ge_atTop a] with n hn
  exact subset_closure ⟨_, hn, _, hx n, rfl⟩

/-- The omega limit of a compact absorbing set attracts every bounded set. -/
theorem attractor_attracts {K : Set X} (hc : IsCompact K) (ha : Absorbing S K) :
    AttractsBounded S (setOmega S K) := by
  intro B hB ε hε
  obtain ⟨T, hT⟩ := (ha B hB).exists
  obtain ⟨D, hD⟩ := eventually_atTop.mp (ha B hB)
  by_contra h
  have bad (n : ℕ) : ∃ t : ℝ≥0, (n : ℝ≥0) + D ≤ t ∧
      ∃ x ∈ B, S t x ∉ Metric.thickening ε (setOmega S K) := by
    by_contra! hn
    exact h (eventually_atTop.mpr ⟨n + D, hn⟩)
  choose t htime x hx havoid using bad
  obtain ⟨p, _, φ, hφ, hp⟩ := hc.tendsto_subseq
    (show ∀ n, S (t n) (x n) ∈ K from fun n => hD _ (le_add_self.trans (htime n)) (hx n))
  have ht : Tendsto t atTop atTop :=
    tendsto_atTop_mono (fun n => le_self_add.trans (htime n)) tendsto_natCast_atTop_atTop
  have hmem := mem_setOmega_of_tendsto S (ht.comp hφ.tendsto_atTop) (fun n => hx (φ n)) hp
  have hopen := Metric.isOpen_thickening.mem_nhds
    (Metric.self_subset_thickening hε _ (shift_subset S hT hmem))
  obtain ⟨n, hn⟩ := (hp.eventually hopen).exists
  exact havoid (φ n) hn

/-- The omega limit of a compact absorbing set is strictly invariant. -/
theorem attractor_invariant {K : Set X} (hc : IsCompact K) (ha : Absorbing S K) :
    StrictlyInvariant S (setOmega S K) := by
  intro d
  apply Subset.antisymm
  · exact image_subset_iff.mpr (S.isInvariant_omegaLimit atTop K
      (fun t => tendsto_atTop.mpr fun a =>
        (eventually_ge_atTop a).mono fun s hs => hs.trans le_add_self) d)
  · intro y hy
    obtain ⟨T, hT⟩ := eventually_atTop.mp (ha K hc.isBounded)
    have happ (n : ℕ) : ∃ t : ℝ≥0, ∃ x ∈ K,
        (n : ℝ≥0) + T + d ≤ t ∧ dist (S t x) y < 1 / ((n : ℝ) + 1) := by
      have h := omegaLimit_subset_closure_image2 atTop S K
        (Ici_mem_atTop ((n : ℝ≥0) + T + d)) hy
      obtain ⟨_, ⟨t, ht, x, hx, rfl⟩, hdist⟩ :=
        Metric.mem_closure_iff.mp h (1 / ((n : ℝ) + 1)) (by positivity)
      exact ⟨t, x, hx, ht, by rwa [dist_comm]⟩
    choose t x hx ht hd using happ
    let u (n : ℕ) := t n - d
    have hu (n : ℕ) : (n : ℝ≥0) + T ≤ u n := le_tsub_of_add_le_right (ht n)
    let z (n : ℕ) := S (u n) (x n)
    obtain ⟨p, _, φ, hφ, hp⟩ := hc.tendsto_subseq
      (show ∀ n, z n ∈ K from fun n => hT _ (le_add_self.trans (hu n)) (hx n))
    have hulim : Tendsto u atTop atTop :=
      tendsto_atTop_mono (fun n => le_self_add.trans (hu n)) tendsto_natCast_atTop_atTop
    have hpA := mem_setOmega_of_tendsto S (hulim.comp hφ.tendsto_atTop) (fun n => hx (φ n)) hp
    refine ⟨p, hpA, ?_⟩
    have hlim : Tendsto (fun n => S (t n) (x n)) atTop (𝓝 y) :=
      tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg)
        (fun n => (hd n).le) tendsto_one_div_add_atTop_nhds_zero_nat)
    apply tendsto_nhds_unique (((continuous_const.flow S continuous_id).tendsto p).comp hp)
    convert hlim.comp hφ.tendsto_atTop using 1
    ext n
    change S d (S (t (φ n) - d) (x (φ n))) = S (t (φ n)) (x (φ n))
    rw [← S.map_add, add_tsub_cancel_of_le (le_add_self.trans (ht _))]

/-- A compact absorbing set generates a global attractor. -/
theorem globalAttractor {K : Set X} (hc : IsCompact K) (ha : Absorbing S K) :
    IsGlobalAttractor S (setOmega S K) :=
  ⟨attractor_compact S hc ha, attractor_invariant S hc ha, attractor_attracts S hc ha⟩

private theorem invariant_subset {A B : Set X} (hc : IsClosed A) (ha : AttractsBounded S A)
    (hb : Bornology.IsBounded B) (hi : StrictlyInvariant S B) : B ⊆ A := by
  intro x hx
  rw [← hc.closure_eq]
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨t, ht⟩ := (ha B hb ε hε).exists
  have hx' := hx
  rw [← hi t] at hx'
  obtain ⟨z, hz, rfl⟩ := hx'
  exact Metric.mem_thickening_iff.mp (ht hz)

/-- Two global attractors of the same semiflow coincide. -/
theorem globalAttractor_unique {A B : Set X} (hA : IsGlobalAttractor S A)
    (hB : IsGlobalAttractor S B) : A = B :=
  Subset.antisymm (invariant_subset S hB.1.isClosed hB.2.2 hA.1.isBounded hA.2.1)
    (invariant_subset S hA.1.isClosed hA.2.2 hB.1.isBounded hB.2.1)

/-- Independence of the choice of bounded absorbing set, even without its closedness. -/
theorem setOmega_absorbing_eq {K B : Set X} (hc : IsCompact K) (ha : Absorbing S K)
    (hb : Bornology.IsBounded B) (hB : Absorbing S B) : setOmega S B = setOmega S K := by
  obtain ⟨t, ht⟩ := (ha B hb).exists
  obtain ⟨s, hs⟩ := (hB K hc.isBounded).exists
  exact Subset.antisymm (shift_subset S ht) (shift_subset S hs)

/-- A trajectory defined at every real time and compatible with all forward time maps. -/
def CompleteTrajectory (g : ℝ → X) : Prop :=
  ∀ s : ℝ, ∀ t : ℝ≥0, S t (g s) = g (s + t)

/-- A trajectory defined for all real times with bounded range. -/
def CompleteBoundedTrajectory (g : ℝ → X) : Prop :=
  CompleteTrajectory S g ∧ Bornology.IsBounded (range g)

private theorem range_invariant {g : ℝ → X} (hg : CompleteTrajectory S g) :
    StrictlyInvariant S (range g) := by
  intro t
  ext x
  constructor
  · rintro ⟨_, ⟨s, rfl⟩, rfl⟩
    exact ⟨_, (hg s t).symm⟩
  · rintro ⟨s, rfl⟩
    exact ⟨g (s - t), mem_range_self _, by rw [hg, sub_add_cancel]⟩

/-- Choose successive time-one predecessors, then interpolate by the semiflow.
Compatibility on overlaps makes this construction independent of the interpolation interval. -/
theorem exists_completeTrajectory {A : Set X} (hi : StrictlyInvariant S A) {x : X} (hx : x ∈ A) :
    ∃ g, CompleteTrajectory S g ∧ range g ⊆ A ∧ g 0 = x := by
  classical
  have prev (a : A) : ∃ b : A, S 1 b = a := by
    obtain ⟨b, hb, he⟩ := (hi 1).ge a.property
    exact ⟨⟨b, hb⟩, he⟩
  let p : ℕ → A := Nat.rec ⟨x, hx⟩ (fun _ a => (prev a).choose)
  have step (n : ℕ) : S 1 (p (n+1)).val = (p n).val := by
    simpa only [p] using (prev (p n)).choose_spec
  let v (s : ℝ) (n : ℕ) := S (s + n).toNNReal (p n).val
  have compat (s : ℝ) {n m : ℕ} (hn : 0 ≤ s + n) (hle : n ≤ m) : v s n = v s m := by
    induction m, hle using Nat.le_induction with
    | base => rfl
    | succ m hm ih =>
      rw [ih]
      change S (s + m).toNNReal (p m).val = S (s + (m+1 : ℕ)).toNNReal (p (m+1)).val
      rw [← step m, ← S.map_add]
      congr 1
      apply NNReal.eq
      have hsm : 0 ≤ s + m := hn.trans (by gcongr)
      simp [Real.toNNReal_of_nonneg hsm, Real.toNNReal_of_nonneg (show 0 ≤ s + (m + 1) by linarith)]
      ring
  let k (s : ℝ) := ⌈-s⌉₊
  have hk (s : ℝ) : 0 ≤ s + k s := by
    have := Nat.le_ceil (-s)
    dsimp [k]
    linarith
  let g (s : ℝ) := v s (k s)
  have eval (s : ℝ) {n : ℕ} (hn : 0 ≤ s + n) : g s = v s n :=
    (compat s (hk s) (le_max_left (k s) n)).trans (compat s hn (le_max_right (k s) n)).symm
  refine ⟨g, ?_, ?_, ?_⟩
  · intro s t
    have hst : 0 ≤ s + t + k s := by linarith [hk s, t.coe_nonneg]
    rw [eval (s + t) hst]
    change S t (S (s + k s).toNNReal (p (k s)).val) = S (s + t + k s).toNNReal (p (k s)).val
    rw [← S.map_add]
    congr 1
    apply NNReal.eq
    simp [Real.toNNReal_of_nonneg (hk s), Real.toNNReal_of_nonneg hst]
    ring
  · rintro _ ⟨s, rfl⟩
    exact hi (s + k s).toNNReal ▸ mem_image_of_mem _ (p (k s)).property
  · rw [eval 0 (n := 0) (by simp)]
    simp [v, p]

/-- The attractor consists of points on complete bounded trajectories. -/
theorem attractor_eq_completeBounded {A : Set X} (hA : IsGlobalAttractor S A) :
    A = {x | ∃ g, CompleteBoundedTrajectory S g ∧ g 0 = x} := by
  ext x
  constructor
  · intro hx
    obtain ⟨g, hg, hr, he⟩ := exists_completeTrajectory S hA.2.1 hx
    exact ⟨g, ⟨hg, hA.1.isBounded.subset hr⟩, he⟩
  · rintro ⟨g, ⟨hg, hb⟩, rfl⟩
    exact invariant_subset S hA.1.isClosed hA.2.2 hb (range_invariant S hg) (mem_range_self 0)

/-- Fixed points of every time map. -/
def equilibria : Set X := {x | ∀ t, S t x = x}

/-- Every nonequilibrium orbit eventually loses energy. -/
structure StrictLyapunov (V : X → ℝ) : Prop where
  continuous : Continuous V
  nonincreasing : ∀ t x, V (S t x) ≤ V x
  drops : ∀ x ∉ equilibria S, ∃ t, V (S t x) < V x

/-- Cluster states of a complete trajectory along a time filter. The backward and
forward limit sets use the filters at minus and plus infinity respectively. -/
def trajectoryLimit (l : Filter ℝ) (g : ℝ → X) : Set X := {x | MapClusterPt x l g}

/-- Points with a bounded past whose backward limit points lie in the given set. -/
def unstableSet (E : Set X) : Set X :=
  {x | ∃ g, CompleteTrajectory S g ∧ Bornology.IsBounded (g '' Iic 0) ∧
    trajectoryLimit atBot g ⊆ E ∧ g 0 = x}

private theorem limit_equilibria {V : X → ℝ} (hV : StrictLyapunov S V) {g : ℝ → X}
    (hg : CompleteTrajectory S g) {l : Filter ℝ} [l.IsCountablyGenerated] {c : ℝ}
    (hl : Tendsto (V ∘ g) l (𝓝 c)) (hs : ∀ t : ℝ≥0, Tendsto (fun s : ℝ => s + t) l l) :
    trajectoryLimit l g ⊆ equilibria S := by
  intro x hx
  obtain ⟨u, hux, hu⟩ := (show MapClusterPt x l g from hx).exists_seq_tendsto
  have he : V x = c := tendsto_nhds_unique ((hV.continuous.tendsto x).comp hux) (hl.comp hu)
  by_contra hn
  obtain ⟨t, ht⟩ := hV.drops x hn
  have hcont : Continuous (fun y => V (S t y)) :=
    hV.continuous.comp (continuous_const.flow S continuous_id)
  have hshift := hl.comp ((hs t).comp hu)
  have he' : V (S t x) = c := by
    apply tendsto_nhds_unique ((hcont.tendsto x).comp hux)
    simpa only [Function.comp_def, hg _ _] using hshift
  exact ht.ne (he'.trans he.symm)

/-- Both limit sets of a complete bounded gradient trajectory consist of equilibria. -/
theorem gradient_trajectory_limits {A : Set X} (hA : IsGlobalAttractor S A)
    {V : X → ℝ} (hV : StrictLyapunov S V) {g : ℝ → X} (hg : CompleteBoundedTrajectory S g) :
    trajectoryLimit atBot g ⊆ equilibria S ∧ trajectoryLimit atTop g ⊆ equilibria S := by
  have hr := invariant_subset S hA.1.isClosed hA.2.2 hg.2 (range_invariant S hg.1)
  have him : range (V ∘ g) ⊆ V '' A := by
    rintro _ ⟨s, rfl⟩
    exact mem_image_of_mem V (hr (mem_range_self s))
  have hcompact := hA.1.image hV.continuous
  have hanti : Antitone (V ∘ g) := by
    intro s t hst
    let d : ℝ≥0 := ⟨t - s, sub_nonneg.mpr hst⟩
    have he : s + d = t := by change s + (t - s) = t; ring
    simpa only [Function.comp_apply, hg.1 s d, he] using hV.nonincreasing d (g s)
  exact ⟨limit_equilibria S hV hg.1 (tendsto_atBot_ciSup hanti (hcompact.bddAbove.mono him))
      (fun t => tendsto_atBot_add_const_right _ (t : ℝ) tendsto_id),
    limit_equilibria S hV hg.1 (tendsto_atTop_ciInf hanti (hcompact.bddBelow.mono him))
      (fun t => tendsto_atTop_add_const_right _ (t : ℝ) tendsto_id)⟩

private theorem bounded_of_bounded_past {K : Set X} (hc : IsCompact K) (ha : Absorbing S K)
    {g : ℝ → X} (hg : CompleteTrajectory S g) (hb : Bornology.IsBounded (g '' Iic 0)) :
    Bornology.IsBounded (range g) := by
  obtain ⟨T, hT⟩ := eventually_atTop.mp (ha _ hb)
  apply hc.isBounded.subset
  rintro _ ⟨s, rfl⟩
  let t := max T s.toNNReal
  have hs : s ≤ t := (Real.le_coe_toNNReal s).trans (NNReal.coe_le_coe.mpr (le_max_right ..))
  have hm := hT t (le_max_left ..) (mem_image_of_mem g (show s - t ∈ Iic 0 from sub_nonpos.mpr hs))
  simpa only [hg (s - t) t, sub_add_cancel] using hm

/-- The gradient attractor is the unstable set of the equilibria. -/
theorem gradient_attractor_eq_unstable {K : Set X} (hc : IsCompact K) (ha : Absorbing S K)
    {V : X → ℝ} (hV : StrictLyapunov S V) :
    setOmega S K = unstableSet S (equilibria S) := by
  have hA := globalAttractor S hc ha
  rw [attractor_eq_completeBounded S hA]
  ext x
  constructor
  · rintro ⟨g, hg, rfl⟩
    exact ⟨g, hg.1, hg.2.subset (image_subset_range ..),
      (gradient_trajectory_limits S hA hV hg).1, rfl⟩
  · rintro ⟨g, hg, hb, _, rfl⟩
    exact ⟨g, ⟨hg, bounded_of_bounded_past S hc ha hg hb⟩, rfl⟩

section DifferentialEquations

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : Y → Y}

/-- Restrict a complete ODE flow from the LaSalle module to forward time. -/
def forwardSemiflow (m : Chemlib.Dynamics.LaSalle.FlowModel f) : Semiflow Y where
  toFun t x := m.flow t x
  cont' := by
    change Continuous (fun p : ℝ≥0 × Y => m.flow (p.1 : ℝ) p.2)
    exact (NNReal.continuous_coe.comp continuous_fst).flow _ continuous_snd
  map_add' t s x := m.flow.map_add (t : ℝ) s x
  map_zero' x := m.flow.map_zero_apply x

/-- LaSalle's differential criterion supplies the energy inequality for a semiflow. -/
theorem laSalle_nonincreasing (m : Chemlib.Dynamics.LaSalle.FlowModel f) {V : Y → ℝ}
    (hV : Differentiable ℝ V) (hd : ∀ x, Chemlib.Dynamics.LaSalle.orbitalDerivative f V x ≤ 0)
    (t : ℝ≥0) (x : Y) : V (forwardSemiflow m t x) ≤ V x :=
  Chemlib.Dynamics.LaSalle.sublevel_forwardInvariant m hV hd (V x) t.coe_nonneg
    (show x ∈ Chemlib.Dynamics.LaSalle.sublevel V (V x) from (le_refl (V x)))

end DifferentialEquations

/-- The scalar dissipative equation x' = -x, with its full real-time solutions. -/
def decayModel : Chemlib.Dynamics.LaSalle.FlowModel (fun x : ℝ => -x) where
  flow := {
    toFun := fun t x => Real.exp (-t) * x
    cont' := by unfold Function.uncurry; fun_prop
    map_add' := fun t s x => by rw [neg_add, Real.exp_add, mul_assoc]
    map_zero' := fun x => by simp }
  solves x t := by
    change HasDerivAt (fun u : ℝ => Real.exp (-u) * x) (-(Real.exp (-t) * x)) t
    simpa using (((hasDerivAt_id t).neg.exp).mul_const x)

/-- Forward semiflow of the decay equation. -/
abbrev decaySemiflow := forwardSemiflow decayModel

private theorem decay_uniform {B : Set ℝ} (hb : Bornology.IsBounded B) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in atTop, MapsTo (decaySemiflow t) B (Metric.ball 0 ε) := by
  obtain ⟨R, hR⟩ := hb.subset_closedBall 0
  have hl : Tendsto (fun t : ℝ≥0 => Real.exp (-t) * R) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (NNReal.tendsto_coe_atTop.mpr tendsto_id)).mul_const R
  filter_upwards [hl.eventually_lt_const hε] with t ht x hx
  have hx' : |x| ≤ R := by simpa [Real.dist_eq] using hR hx
  change dist (Real.exp (-(t : ℝ)) * x) 0 < ε
  rw [Real.dist_eq, sub_zero, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact (mul_le_mul_of_nonneg_left hx' (Real.exp_pos _).le).trans_lt ht

/-- The closed unit ball absorbs bounded sets under decay. -/
theorem decay_absorbing : Absorbing decaySemiflow (Metric.closedBall 0 1) := by
  intro B hb
  exact (decay_uniform hb zero_lt_one).mono fun _ h => h.mono_right Metric.ball_subset_closedBall

/-- The origin is the only equilibrium of the decay semiflow. -/
theorem decay_equilibria : equilibria decaySemiflow = {0} := by
  ext x
  constructor
  · intro hx
    have he := (show ∀ t, decaySemiflow t x = x from hx) 1
    change Real.exp (-1) * x = x at he
    have hlt : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    change x = 0
    rcases mul_eq_zero.mp (show (Real.exp (-1) - 1) * x = 0 by linarith) with h | h
    · linarith
    · exact h
  · rintro (rfl : x = 0) t
    change Real.exp _ * 0 = 0
    exact mul_zero _

private theorem decay_lyapunov : StrictLyapunov decaySemiflow (fun x => x ^ 2) := by
  refine ⟨by fun_prop, laSalle_nonincreasing decayModel (V := fun x : ℝ =>
      x ^ 2) (by fun_prop) ?_, ?_⟩
  · intro x
    have hd : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
      simpa using (hasDerivAt_pow 2 x)
    rw [Chemlib.Dynamics.LaSalle.orbitalDerivative, hd.hasFDerivAt.fderiv]
    change -x * (2 * x) ≤ 0
    nlinarith [sq_nonneg x]
  · intro x hx
    rw [decay_equilibria, mem_singleton_iff] at hx
    refine ⟨1, ?_⟩
    change (Real.exp (-1) * x) ^ 2 < x ^ 2
    rw [mul_pow]
    have he := Real.exp_pos (-1)
    have hl : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    exact mul_lt_of_lt_one_left (sq_pos_of_ne_zero hx) (by nlinarith)

/-- Both the attractor and the unstable set for scalar exponential decay are the origin. -/
theorem decay_globalAttractor :
    IsGlobalAttractor decaySemiflow {0} ∧
    setOmega decaySemiflow (Metric.closedBall 0 1) = {0} ∧
    unstableSet decaySemiflow {0} = {0} := by
  have hA : IsGlobalAttractor decaySemiflow {0} := by
    refine ⟨isCompact_singleton, ?_, ?_⟩
    · intro t
      rw [image_singleton]
      change {Real.exp _ * 0} = {0}
      rw [mul_zero]
    · intro B hb ε hε
      filter_upwards [decay_uniform hb hε] with t ht x hx
      exact Metric.mem_thickening_iff.mpr ⟨0, rfl, ht hx⟩
  have hc := isCompact_closedBall (0 : ℝ) 1
  have he := globalAttractor_unique _ (globalAttractor _ hc decay_absorbing) hA
  have hu := gradient_attractor_eq_unstable _ hc decay_absorbing decay_lyapunov
  rw [decay_equilibria, he] at hu
  exact ⟨hA, he, hu.symm⟩

end

end FormalChem.Dynamics.GlobalAttractor
