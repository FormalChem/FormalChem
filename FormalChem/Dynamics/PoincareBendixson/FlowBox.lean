module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Chemlib.Dynamics.BendixsonDulac
public import Chemlib.Dynamics.LaSalle
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Tactic.NormNum.RealSqrt

/-!
# Transversal sections and periodic limit sets

An oriented separation hypothesis orders successive crossings. The local flow box
then identifies the periodic orbit in a compact regular limit set. The harmonic
oscillator and the polynomial Hopf field illustrate confinement to an annulus.

## Physical Scope
- Quantities use the units and types declared by this module.
- Positivity and regularity hypotheses mark its admissible regime.
- Equations follow the stated coordinates and constitutive conventions.
- Results cover the finite or asymptotic regime in their hypotheses.
- Behavior outside those hypotheses is not inferred by these results.
-/

@[expose] public section

namespace FormalChem.Dynamics.PoincareBendixson

open Set Filter Topology Chemlib.Dynamics.FirstIntegrals
open Chemlib.Dynamics.BendixsonDulac Chemlib.Dynamics.LaSalle

noncomputable section

variable {F : Plane → Plane} {m : FlowModel F} {x p v : Plane}

/-- A signed defining function for a simple closed curve. -/
def JordanLevel (g : Plane → ℝ) : Prop :=
  Continuous g ∧ ∃ c : Circle → Plane, Continuous c ∧ Function.Injective c ∧
    range c = {z | g z = 0}

/-- Local crossing data for an oriented Jordan boundary. The orbit leaves the
second hit on the positive side. Any subsequent contact with the boundary
would have negative-side points arbitrarily close on its incoming branch. -/
structure OrientedDeparture (f : ℝ → ℝ) (b : ℝ) : Prop where
  outgoing : ∀ᶠ t in 𝓝[>] b, 0 < f t
  incoming : ∀ c > b, f c = 0 → ∃ᶠ t in 𝓝[<] c, f t < 0

private theorem positive_after {f : ℝ → ℝ} {b : ℝ} (h : OrientedDeparture f b)
    (hc : ContinuousOn f (Ioi b)) {t : ℝ} (ht : b < t) : 0 < f t := by
  by_contra! hn
  obtain ⟨s, hs, hpos⟩ := (Filter.Eventually.and (p := fun s =>
      s ∈ Ioo b t) (Ioo_mem_nhdsGT ht) h.outgoing).exists
  have cont : ContinuousOn f (Icc s t) := hc.mono fun _ hx => hs.1.trans_le hx.1
  let Z := Icc s t ∩ f ⁻¹' {0}
  have compact : IsCompact Z := isCompact_Icc.of_isClosed_subset
    (cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  obtain ⟨j, hj, hzero⟩ := intermediate_value_Icc' hs.2.le cont (show 0 ∈ Icc (f t)
      (f s) from ⟨hn, hpos.le⟩)
  obtain ⟨c,hc,hmin⟩ := compact.exists_isLeast ⟨j,hj,hzero⟩
  have hsc : s < c := lt_of_le_of_ne hc.1.1 (fun e => hpos.ne' (congrArg f e |>.trans
      (hc.2 : f c = 0)))
  obtain ⟨k,hk,hneg⟩ := ((h.incoming c (hs.1.trans hsc) hc.2).and_eventually
    (Ioo_mem_nhdsLT hsc)).exists
  have hkc : k ≤ t := hneg.2.le.trans hc.1.2
  obtain ⟨l,hl,hzero'⟩ := intermediate_value_Icc' hneg.1.le
    (cont.mono (Icc_subset_Icc_right hkc)) (show 0 ∈ Icc (f k) (f s) from ⟨hk.le,hpos.le⟩)
  exact (hmin (show l ∈ Z from ⟨⟨hl.1,hl.2.trans hkc⟩,hzero'⟩)).not_gt (hl.2.trans_lt hneg.2)

/-- Signed separation after distinct hits. A positive product means that the
new section coordinate lies strictly beyond the second hit in the same direction.
Only forward times matter, allowing trajectories with finite backward lifetime. -/
structure HasPlanarJordanSeparation (y : ℝ → Plane) (s : ℝ → Plane) (J : Set ℝ) : Prop where
  continuousOn : ContinuousOn y (Ici 0)
  separates : ∀ {a b u w : ℝ}, 0 ≤ a → a < b → u ∈ J → w ∈ J →
    y a = s u → y b = s w → u ≠ w →
    ∃ g : Plane → ℝ, JordanLevel g ∧ g (s w) = 0 ∧
      OrientedDeparture (g ∘ y) b ∧
      ∀ k ∈ J, (k - w) * (w - u) ≤ 0 → g (s k) ≤ 0

/-- Construction from the classical Jordan loops for an injective positive
semiorbit. The geometric data identify the zero level with the final orbit arc
closed by its straight connector, and orient the two sides along the section.
At a hypothetical later contact only the connector requires a crossing check:
injectivity already excludes contact with the old orbit arc. -/
theorem separation_of_return_loops {y s : ℝ → Plane} {J : Set ℝ}
    (hy : ContinuousOn y (Ici 0)) (hi : InjOn y (Ici 0))
    (loops : ∀ {a b u w : ℝ}, 0 ≤ a → a < b → u ∈ J → w ∈ J →
      y a = s u → y b = s w → u ≠ w →
      ∃ j ∈ Ico a b, ∃ k ∈ J, y j = s k ∧ ∃ g : Plane → ℝ, JordanLevel g ∧
        {z | g z = 0} = y '' Icc j b ∪ s '' uIcc k w ∧
        (∀ᶠ t in 𝓝[>] b, 0 < g (y t)) ∧
        (∀ t > b, y t ∈ s '' uIcc k w → ∃ᶠ q in 𝓝[<] t, g (y q) < 0) ∧
        ∀ l ∈ J, (l - w) * (w - u) ≤ 0 → g (s l) ≤ 0) :
    HasPlanarJordanSeparation y s J := by
  refine ⟨hy, ?_⟩
  intro a b u w ha hab hu hw h1 h2 hne
  obtain ⟨j,hj,k,_,_,g,hg,hloop,hout,hcross,hside⟩ := loops ha hab hu hw h1 h2 hne
  have hend : s w ∈ s '' uIcc k w := mem_image_of_mem _ right_mem_uIcc
  refine ⟨g, hg, show s w ∈ {z | g z = 0} from hloop.symm ▸ Or.inr hend,
    ⟨hout, ?_⟩, hside⟩
  intro t ht hz
  have hmem : y t ∈ y '' Icc j b ∪ s '' uIcc k w := hloop ▸ hz
  apply hcross t ht
  refine hmem.resolve_left ?_
  rintro ⟨l,hl,he⟩
  exact (hl.2.trans_lt ht).ne (hi (ha.trans (hj.1.trans hl.1)) (ha.trans (hab.trans ht).le) he)

/-- Three ordered crossings preserve their direction, strictly after distinct hits. -/
theorem transversal_monotonicity {y s : ℝ → Plane} {J : Set ℝ}
    (h : HasPlanarJordanSeparation y s J) {a b c u w k : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hbc : b < c) (hu : u ∈ J) (hw : w ∈ J) (hk : k ∈ J)
    (h1 : y a = s u) (h2 : y b = s w) (h3 : y c = s k) (hne : u ≠ w) :
    0 < (k - w) * (w - u) := by
  obtain ⟨g, hg, _, hf, hs⟩ := h.separates ha hab hu hw h1 h2 hne
  have hc := hg.1.comp_continuousOn (h.continuousOn.mono
    (Ioi_subset_Ici_self.trans (Ici_subset_Ici.mpr (ha.trans hab.le))))
  have hpos : 0 < g (y c) := positive_after hf hc hbc
  rw [h3] at hpos
  exact lt_of_not_ge fun hn => hpos.not_ge (hs k hk hn)

/-- In particular any increasing enumeration of hits has monotone section coordinates. -/
theorem successive_crossings_monotone {y s : ℝ → Plane} {J : Set ℝ}
    (h : HasPlanarJordanSeparation y s J) {t k : ℕ → ℝ} (ht : StrictMono t)
    (h0 : 0 ≤ t 0) (hk : ∀ i, k i ∈ J) (hits : ∀ i, y (t i) = s (k i)) :
    Monotone k ∨ Antitone k := by
  by_contra! hn
  obtain ⟨a,b,c,hab,hbc,hd⟩ := not_monotone_not_antitone_iff_exists_lt_lt.mp hn
  have mono := transversal_monotonicity h (h0.trans (ht.monotone (Nat.zero_le a)))
    (ht hab) (ht hbc) (hk a) (hk b) (hk c) (hits a) (hits b) (hits c)
  rcases hd with ⟨hab', hcb⟩ | ⟨hba, hbc'⟩
  · exact (mono hab'.ne).not_ge (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hcb.le)
      (sub_nonneg.mpr hab'.le))
  · exact (mono hba.ne').not_ge (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hbc'.le)
      (sub_nonpos.mpr hba.le))

private theorem omega_cluster (f : Flow ℝ Plane) (x p : Plane) :
    p ∈ omega f x ↔ p ∈ omegaSet (fun t => f t x) :=
  mem_omegaLimit_singleton_iff_mapClusterPt atTop f x p

private theorem omega_invariant (f : Flow ℝ Plane) (x : Plane) : IsInvariant f (omega f x) :=
  Flow.isInvariant_omegaLimit atTop f {x} (fun _ => tendsto_atTop_add_const_left _ _ tendsto_id)

private theorem omega_subset {f : Flow ℝ Plane} {K : Set Plane}
    (hK : IsClosed K) (hx : ∀ᶠ t in atTop, f t x ∈ K) : omega f x ⊆ K :=
  fun p hp => hK.mem_of_mapClusterPt ((omega_cluster f x p).1 hp) hx

/-- A compactly trapped orbit has a nonempty compact connected invariant omega limit. -/
theorem omega_properties {f : Flow ℝ Plane} {K : Set Plane}
    (hK : IsCompact K) (hx : ∀ t ≥ 0, f t x ∈ K) :
    (omega f x).Nonempty ∧ IsCompact (omega f x) ∧
      IsConnected (omega f x) ∧ IsInvariant f (omega f x) := by
  have hc := omega_connected hK hx
  exact ⟨hc.nonempty, hK.of_isClosed_subset (isClosed_omegaLimit ..)
    (omega_subset hK.isClosed ((eventually_ge_atTop 0).mono hx)), hc, omega_invariant f x⟩

/-- Sweeping a straight transversal along the flow gives coordinates (time, offset). -/
def sweep (f : Flow ℝ Plane) (p v : Plane) (q : Plane) : Plane :=
  f q.1 (p + q.2 • v)

/-- With independent velocity and section direction the sweep is a local chart. -/
theorem straight_flow_box (hC : ContDiff ℝ 1 (Function.uncurry m.flow))
    (hdet : (F p).1 * v.2 - (F p).2 * v.1 ≠ 0) :
    ∃ e : OpenPartialHomeomorph Plane Plane, (e : Plane → Plane) = sweep m.flow p v ∧
      (0 : Plane) ∈ e.source := by
  let f := sweep m.flow p v
  have hh : ContDiff ℝ 1 (fun q : Plane => (q.1, p + q.2 • v)) := by fun_prop
  have hc : ContDiff ℝ 1 f := hC.comp hh
  let L := fderiv ℝ f 0
  have hd : HasStrictFDerivAt f L 0 := hc.hasStrictFDerivAt one_ne_zero
  have col (i : Plane) : HasDerivAt (fun t : ℝ => f (t • i)) (L i) 0 := by
    have hd0 : HasFDerivAt f L ((0 : ℝ) • i) := by simpa using hd.hasFDerivAt
    simpa [Function.comp_def] using hd0.comp_hasDerivAt 0 ((hasDerivAt_id (0 : ℝ)).smul_const i)
  have h1 : L (1, 0) = F p := by
    have h : HasDerivAt (fun t : ℝ => m.flow t p) (L (1, 0)) 0 := by
      simpa [f, sweep] using col (1, 0)
    simpa using h.unique (m.solves p 0)
  have h2 : L (0, 1) = v := by
    have h : HasDerivAt (fun t : ℝ => p + t • v) (L (0, 1)) 0 := by
      simpa [f, sweep, Function.comp_def] using col (0, 1)
    simpa using h.unique (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p)
  have expand (q : Plane) : L q = q.1 • F p + q.2 • v := by
    conv_lhs => rw [show q = q.1 • ((1, 0) : Plane) + q.2 • ((0, 1) : Plane) by ext <;> simp]
    rw [map_add, map_smul, map_smul, h1, h2]
  have hinj : L.ker = ⊥ := by
    apply LinearMap.ker_eq_bot'.2
    intro q h
    change L q = 0 at h
    rw [expand] at h
    have a := congrArg Prod.fst h
    have b := congrArg Prod.snd h
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul, Prod.fst_zero, Prod.snd_zero] at a b
    apply Prod.ext
    · apply (mul_eq_zero.mp (show q.1 * ((F p).1 * v.2 - (F p).2 * v.1) = 0 by
        linear_combination v.2 * a - v.1 * b)).resolve_right hdet
    · apply (mul_eq_zero.mp (show q.2 * ((F p).1 * v.2 - (F p).2 * v.1) = 0 by
        linear_combination (F p).1 * b - (F p).2 * a)).resolve_right hdet
  let E := ContinuousLinearEquiv.ofBijective L hinj
    (LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp
      (LinearMap.ker_eq_bot.mp hinj)))
  have hd' : HasStrictFDerivAt f (E : Plane →L[ℝ] Plane) 0 := by
    simpa [E, ContinuousLinearEquiv.coe_ofBijective] using hd
  exact ⟨hd'.toOpenPartialHomeomorph f, hd'.toOpenPartialHomeomorph_coe,
    hd'.mem_toOpenPartialHomeomorph_source⟩

/-- Every nonzero velocity has a straight transversal, for example its
perpendicular. The inverse function theorem provides both coordinates locally. -/
theorem regular_flow_box (hC : ContDiff ℝ 1 (Function.uncurry m.flow)) (hp : F p ≠ 0) :
    ∃ v : Plane, (F p).1 * v.2 - (F p).2 * v.1 ≠ 0 ∧
      ∃ e : OpenPartialHomeomorph Plane Plane, (e : Plane → Plane) = sweep m.flow p v ∧
        (0 : Plane) ∈ e.source := by
  let v : Plane := (-(F p).2, (F p).1)
  have hdet : (F p).1 * v.2 - (F p).2 * v.1 ≠ 0 := by
    intro h
    dsimp [v] at h
    apply hp
    apply Prod.ext <;> dsimp <;> nlinarith [sq_nonneg (F p).1, sq_nonneg (F p).2]
  exact ⟨v, hdet, straight_flow_box hC hdet⟩

/-- Every regular point under consideration admits a separating straight section for
the specified initial orbit. The segment may shrink from point to point. -/
def SeparatedAt (m : FlowModel F) (x p : Plane) : Prop :=
  ∃ v : Plane, ∃ d > (0 : ℝ), (F p).1 * v.2 - (F p).2 * v.1 ≠ 0 ∧
    HasPlanarJordanSeparation (fun t => m.flow t x) (fun k => p + k • v) (Ioo (-d) d)

private theorem tube_mem {f : Flow ℝ Plane} {e : OpenPartialHomeomorph Plane Plane}
    (he : (e : Plane → Plane) = sweep f p v) {u : ℝ} (hs : (0, u) ∈ e.source)
    {J : Set ℝ} (hJ : J ∈ 𝓝 u) :
    sweep f p v '' (Ioo (-1 : ℝ) 1 ×ˢ J) ∈ 𝓝 (p + u • v) := by
  have h := e.image_mem_nhds hs (prod_mem_nhds (Ioo_mem_nhds (show (-1 : ℝ) < 0 by norm_num)
      (show (0 : ℝ) < 1 by norm_num)) hJ)
  simpa [he, sweep] using h

private theorem late_hit {f : Flow ℝ Plane} {y : Plane} {e : OpenPartialHomeomorph Plane Plane}
    (he : (e : Plane → Plane) = sweep f p v) {u : ℝ} (hs : (0, u) ∈ e.source)
    {J : Set ℝ} (hJ : J ∈ 𝓝 u) (hp : p + u • v ∈ omega f y) (T : ℝ) :
    ∃ t > T, ∃ k ∈ J, f t y = p + k • v := by
  have hf := mapClusterPt_iff_frequently.mp ((omega_cluster ..).1 hp) _ (tube_mem he hs hJ)
  obtain ⟨b, hb, ⟨⟨s,k⟩, ⟨ht,hk⟩, h⟩⟩ := frequently_atTop'.1 hf (T + 1)
  refine ⟨b - s, by linarith [ht.2], k, hk, ?_⟩
  change f s (p + k • v) = f b y at h
  simpa [← f.map_add, sub_eq_neg_add] using (congrArg (f (-s)) h).symm

/-- On the open slice of a flow box the limit set has at most one crossing. -/
theorem transversal_unique {f : Flow ℝ Plane} {e : OpenPartialHomeomorph Plane Plane}
    (he : (e : Plane → Plane) = sweep f p v) {J : Set ℝ} (hJ : IsOpen J)
    (h : HasPlanarJordanSeparation (fun t => f t x) (fun k => p + k • v) J)
    {u w : ℝ} (hu : u ∈ J) (hw : w ∈ J) (hs : (0, u) ∈ e.source) (ht : (0, w) ∈ e.source)
    (h1 : p + u • v ∈ omega f x) (h2 : p + w • v ∈ omega f x) : u = w := by
  wlog huw : u ≤ w generalizing u w
  · exact (this hw hu ht hs h2 h1 (le_of_not_ge huw)).symm
  by_contra hn
  obtain ⟨j, hj, hj'⟩ := exists_between (lt_of_le_of_ne huw hn)
  have hl := late_hit he hs (inter_mem (hJ.mem_nhds hu) (Iio_mem_nhds hj)) h1
  have hr := late_hit he ht (inter_mem (hJ.mem_nhds hw) (Ioi_mem_nhds hj')) h2
  obtain ⟨a, ha, k, hk, hak⟩ := hl 0
  obtain ⟨b, hb, l, hl', hbl⟩ := hr a
  obtain ⟨c, hc, i, hi, hci⟩ := hl b
  have hkl : k < l := lt_trans hk.2 hl'.2
  exact (transversal_monotonicity h ha.le hb hc hk.1 hl'.1 hi.1 hak hbl hci hkl.ne).not_ge
    (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (lt_trans hi.2 hl'.2).le)
        (sub_nonneg.mpr hkl.le))

/-- A neighbourhood in which the limit set is carried by the single local orbit
through its centre; orbits accumulating there hit the centre exactly if they
are themselves in the limit set. -/
private theorem local_slice (hC : ContDiff ℝ 1 (Function.uncurry m.flow))
    (h : SeparatedAt m x p) (hp : p ∈ omega m.flow x) :
    (∀ᶠ z in 𝓝 p, z ∈ omega m.flow x → z ∈ range (fun t => m.flow t p)) ∧
    ∀ y ∈ omega m.flow x, p ∈ omega m.flow y → ∀ T : ℝ, ∃ t > T, m.flow t y = p := by
  obtain ⟨v,d,hd,hdv,h⟩ := h
  obtain ⟨e, he, he0⟩ := straight_flow_box hC hdv
  let J := Ioo (-d) d ∩ (fun k : ℝ => ((0 : ℝ),k)) ⁻¹' e.source
  have hJ : IsOpen J := isOpen_Ioo.inter (e.open_source.preimage (by fun_prop))
  have h0 : 0 ∈ J := ⟨⟨neg_lt_zero.mpr hd, hd⟩, he0⟩
  have hp0 : p + (0 : ℝ) • v ∈ omega m.flow x := by simpa using hp
  have unique {k : ℝ} (hk : k ∈ J) (hpk : p + k • v ∈ omega m.flow x) : k = 0 :=
    transversal_unique he isOpen_Ioo h hk.1 h0.1 hk.2 he0 hpk hp0
  have tube := tube_mem he he0 (hJ.mem_nhds h0)
  simp only [zero_smul, add_zero] at tube
  constructor
  · filter_upwards [tube] with z hz hzw
    obtain ⟨⟨s,k⟩, ⟨_,hk⟩, rfl⟩ := hz
    have hpk := omega_invariant m.flow x (-s) hzw
    simp only [sweep, ← m.flow.map_add, neg_add_cancel, m.flow.map_zero_apply] at hpk
    have hk0 : k = 0 := unique hk hpk
    exact ⟨s, by simp [sweep, hk0]⟩
  · intro y hy hpy T
    have hh : p + (0 : ℝ) • v ∈ omega m.flow y := by simpa using hpy
    obtain ⟨t,ht,k,hk,heq⟩ := late_hit he he0 (hJ.mem_nhds h0) hh T
    have hpk := heq ▸ omega_invariant m.flow x t hy
    exact ⟨t, ht, by simpa [unique hk hpk] using heq⟩

/-- A compact relatively open piece of an omega limit attracts the entire
trajectory once it visits sufficiently late. The compact frontier argument
also works for an initially unbounded trajectory. -/
private theorem isolated_compact {f : Flow ℝ Plane} {S : Set Plane}
    (hS : IsCompact S) (hne : S.Nonempty) (hsub : S ⊆ omega f x)
    (hnear : ∀ p ∈ S, ∀ᶠ z in 𝓝 p, z ∈ omega f x → z ∈ S) :
    omega f x = S := by
  let U := interior {z | z ∈ omega f x → z ∈ S}
  obtain ⟨K,hK,hSK,hKU⟩ := exists_compact_between hS (U := U) isOpen_interior
    (fun p hp => mem_interior_iff_mem_nhds.mpr (hnear p hp))
  have hin {z} (hz : z ∈ K) : z ∈ omega f x → z ∈ S := interior_subset (hKU hz)
  have hfr : frontier K ⊆ K := hK.isClosed.frontier_subset
  have avoid : ∀ᶠ t in atTop, f t x ∉ frontier K := by
    by_contra hf
    obtain ⟨q, hq, hc⟩ := (hK.of_isClosed_subset isClosed_frontier
        hfr).exists_mapClusterPt_of_frequently
      (show ∃ᶠ t in atTop, f t x ∈ frontier K from hf)
    exact hq.2 (hSK (hin (hfr hq) ((omega_cluster ..).2 hc)))
  obtain ⟨T,hT⟩ := eventually_atTop.1 avoid
  obtain ⟨p,hp⟩ := hne
  obtain ⟨b,hb,hbp⟩ := frequently_atTop.1
    (mapClusterPt_iff_frequently.1 ((omega_cluster ..).1 (hsub hp)) _
      (isOpen_interior.mem_nhds (hSK hp))) T
  let tail := (fun t => f t x) '' Ici T
  have cover : tail ⊆ interior K ∪ Kᶜ := by
    rintro _ ⟨t,ht,rfl⟩
    by_cases hk : f t x ∈ K
    · exact Or.inl (by by_contra h; exact hT t ht ⟨subset_closure hk,h⟩)
    · exact Or.inr hk
  have hc : IsPreconnected tail := isPreconnected_Ici.image _
    (continuous_id.flow f continuous_const).continuousOn
  have confined := hc.subset_left_of_subset_union isOpen_interior hK.isClosed.isOpen_compl
    (disjoint_compl_right.mono_left interior_subset) cover ⟨_,⟨b,hb,rfl⟩,hbp⟩
  have hωK := omega_subset hK.isClosed ((eventually_ge_atTop T).mono
    (fun t ht => interior_subset (confined (mem_image_of_mem _ ht))))
  exact Subset.antisymm (fun z hz => hin (hωK hz) hz) hsub

private theorem orbit_conclusion (hC : ContDiff ℝ 1 (Function.uncurry m.flow))
    (h : SeparatedAt m x p) (hp : p ∈ omega m.flow x)
    {T : ℝ} (hT : 0 < T) (hret : m.flow T p = p) :
    IsPeriodicOrbit F (fun t => m.flow t p) T ∧ omega m.flow x = range (fun t => m.flow t p) := by
  let f := m.flow
  have per : Function.Periodic (fun t => f t p) T := by
    intro t
    change f (t + T) p = f t p
    rw [f.map_add,hret]
  have nc : ∃ a b : ℝ, f a p ≠ f b p := by
    by_contra! hh
    have eq : (fun t => f t p) = fun _ => p := funext fun t => (hh t 0).trans (f.map_zero_apply p)
    have hd := m.solves p 0
    change HasDerivAt (fun t => f t p) (F (f 0 p)) 0 at hd
    rw [eq, f.map_zero_apply] at hd
    obtain ⟨v,_,_,hdet,_⟩ := h
    exact hdet (by simp [hd.unique (hasDerivAt_const 0 p)])
  have sub : range (fun t => f t p) ⊆ omega f x := by
    rintro _ ⟨s,rfl⟩
    exact omega_invariant f x s hp
  refine ⟨⟨m.solves p,hT,per,nc⟩, isolated_compact
    (per.compact_of_continuous hT.ne' (continuous_id.flow f continuous_const))
        (range_nonempty _) sub ?_⟩
  rintro _ ⟨s,rfl⟩
  have inv : Continuous (f (-s)) := continuous_const.flow f continuous_id
  have eq : f (-s) (f s p) = p := by simp [← f.map_add]
  have near := (local_slice hC h hp).1
  rw [← eq] at near
  filter_upwards [inv.continuousAt.eventually near] with z hz hω
  obtain ⟨u,hu⟩ := hz (omega_invariant f x (-s) hω)
  rw [eq] at hu
  change f u p = f (-s) z at hu
  refine ⟨s + u, ?_⟩
  change f (s + u) p = z
  rw [f.map_add, hu, ← f.map_add]; simp

/-- A regular recurrent point of the limit set generates that whole set. -/
theorem recurrent_limit (hC : ContDiff ℝ 1 (Function.uncurry m.flow))
    (h : SeparatedAt m x p) (hp : p ∈ omega m.flow x) (hr : p ∈ omega m.flow p) :
    ∃ T > 0, IsPeriodicOrbit F (fun t => m.flow t p) T ∧
      omega m.flow x = range (fun t => m.flow t p) := by
  obtain ⟨T,hT,hr⟩ := (local_slice hC h hp).2 p hp hr 0
  exact ⟨T,hT,orbit_conclusion hC h hp hT hr⟩

/-- A periodic orbit meeting an omega limit exhausts it. -/
theorem periodic_limit (hC : ContDiff ℝ 1 (Function.uncurry m.flow))
    (h : SeparatedAt m x p) (hp : p ∈ omega m.flow x) {T : ℝ}
    (hper : IsPeriodicOrbit F (fun t => m.flow t p) T) :
    omega m.flow x = range (fun t => m.flow t p) :=
  (orbit_conclusion hC h hp hper.positive (by simpa using hper.periodic 0)).2

/-- Poincaré–Bendixson. Compactness of the limit set itself suffices. -/
theorem poincare_bendixson (hC : ContDiff ℝ 1 (Function.uncurry m.flow))
    (hJ : ∀ p ∈ omega m.flow x, F p ≠ 0 → SeparatedAt m x p)
    (hne : (omega m.flow x).Nonempty) (hc : IsCompact (omega m.flow x))
    (hreg : ∀ p ∈ omega m.flow x, F p ≠ 0) :
    ∃ p T, IsPeriodicOrbit F (fun t => m.flow t p) T ∧
      omega m.flow x = range (fun t => m.flow t p) := by
  obtain ⟨y,hy⟩ := hne
  have hyL (t : ℝ) := omega_invariant m.flow x t hy
  obtain ⟨p,hp⟩ := (omega_properties hc (fun t _ => hyL t)).1
  have hpL := omega_subset (isClosed_omegaLimit atTop m.flow {x}) (Eventually.of_forall hyL) hp
  have h := hJ p hpL (hreg p hpL)
  have hits := (local_slice hC h hpL).2 y hy hp
  obtain ⟨a,_,ha⟩ := hits 0
  obtain ⟨b,hb,hb'⟩ := hits a
  have ret : m.flow (b - a) p = p := by
    calc
      _ = m.flow (b-a) (m.flow a y) := congrArg _ ha.symm
      _ = p := by simpa [← m.flow.map_add] using hb'
  exact ⟨p, b-a, orbit_conclusion hC h hpL (sub_pos.mpr hb) ret⟩

/-- Suppose the compact positively invariant region K excludes equilibria and
`SeparatedAt m x p` holds at every regular point p of K. Entry into K implies approach to a
periodic orbit in that region, in every open neighbourhood. -/
theorem trapping_annulus (hC : ContDiff ℝ 1 (Function.uncurry m.flow))
    {K : Set Plane} (hc : IsCompact K) (hi : IsForwardInvariant m.flow K)
    {a : ℝ} (ha : m.flow a x ∈ K) (hreg : ∀ p ∈ K, F p ≠ 0)
    (hJ : ∀ p ∈ K, F p ≠ 0 → SeparatedAt m x p) :
    ∃ p T, IsPeriodicOrbit F (fun t => m.flow t p) T ∧
      omega m.flow x = range (fun t => m.flow t p) ∧ range (fun t => m.flow t p) ⊆ K ∧
      ∀ U : Set Plane, IsOpen U → range (fun t => m.flow t p) ⊆ U → ∀ᶠ t in atTop,
          m.flow t x ∈ U := by
  have late : ∀ᶠ t in atTop, m.flow t x ∈ K := by
    filter_upwards [eventually_ge_atTop a] with t ht
    simpa [← m.flow.map_add] using hi (sub_nonneg.mpr ht) ha
  have sub := omega_subset hc.isClosed late
  obtain ⟨p,_hp,hω⟩ := hc.exists_mapClusterPt_of_frequently late.frequently
  obtain ⟨q,T,hper,he⟩ := poincare_bendixson hC (fun z hz => hJ z (sub hz))
    ⟨p,(omega_cluster ..).2 hω⟩ (hc.of_isClosed_subset (isClosed_omegaLimit ..) sub)
    (fun z hz => hreg z (sub hz))
  refine ⟨q,T,hper,he,he ▸ sub,fun U hU hsub => ?_⟩
  have hm : ∀ᶠ t in atTop, MapsTo (m.flow t) {x} K := by simpa using late
  simpa using eventually_mapsTo_of_isCompact_absorbing_of_isOpen_of_omegaLimit_subset
    atTop m.flow {x} hc hm hU (he ▸ hsub : omega m.flow x ⊆ U)

/-- Bendixson's contrasting obstruction on a simply connected Green region. -/
theorem strict_divergence_excludes_cycle {U : Set Plane} (hU : PlanarRegionGreenModel U)
    (hF : ContDiffOn ℝ 1 F U)
    (hs : (∀ z ∈ U, 0 < divergence F z) ∨ (∀ z ∈ U, divergence F z < 0))
    {y : ℝ → Plane} (hy : range y ⊆ U) (T : ℝ) : ¬IsPeriodicOrbit F y T :=
  bendixson_no_periodicOrbit hU hF hs hy

/-- Euclidean squared radius in the product plane (whose default norm is the sup norm). -/
def radiusSq (z : Plane) : ℝ := z.1 ^ 2 + z.2 ^ 2

/-- Unit circle traversed at unit angular speed. -/
def unitCycle (t : ℝ) : Plane := (Real.cos t, Real.sin t)

/-- Planar Hopf field with unit angular speed and cubic radial damping. -/
def hopfField (z : Plane) : Plane :=
  ((1 - radiusSq z) * z.1 - z.2, (1 - radiusSq z) * z.2 + z.1)

/-- In polar coordinates the radial solution is parametrized by A = r₀⁻² − 1. -/
def hopfRadius (A t : ℝ) : ℝ := (Real.sqrt (1 + A * Real.exp (-2 * t)))⁻¹

/-- Hopf trajectory with specified radial parameter and initial phase. -/
def hopfPath (A phase t : ℝ) : Plane := hopfRadius A t • unitCycle (phase + t)

/-- Closed annulus of radii one half and two. -/
def hopfAnnulus : Set Plane := {z | 1 / 4 ≤ radiusSq z ∧ radiusSq z ≤ 4}

private theorem radiusSq_polar (r a : ℝ) : radiusSq (r • unitCycle a) = r ^ 2 := by
  simp only [radiusSq, unitCycle, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_pow,
    ← mul_add, Real.cos_sq_add_sin_sq, mul_one]

private theorem denom_bounds {A t : ℝ} (hA : A ∈ Icc (-(3 / 4)) 3) (ht : 0 ≤ t) :
    1 / 4 ≤ 1 + A * Real.exp (-2*t) ∧ 1 + A * Real.exp (-2*t) ≤ 4 := by
  have h1 : Real.exp (-2*t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have h0 := (Real.exp_pos (-2*t)).le
  constructor
  · nlinarith only [mul_le_mul_of_nonneg_right hA.1 h0, h1]
  · nlinarith only [mul_le_mul_of_nonneg_right hA.2 h0, h1]

/-- The explicit radius solves the cubic radial equation. -/
theorem hopf_radial_ode {A t : ℝ} (hA : A ∈ Icc (-(3 / 4)) 3) (ht : 0 ≤ t) :
    HasDerivAt (hopfRadius A) (hopfRadius A t * (1 - hopfRadius A t ^ 2)) t := by
  have h : 0 < 1 + A * Real.exp (-2*t) := by linarith [(denom_bounds hA ht).1]
  have hs := Real.sqrt_pos.mpr h
  have hd := (((((hasDerivAt_id t).const_mul (-2)).exp.const_mul A).const_add 1).sqrt
      h.ne').inv hs.ne'
  apply hd.congr_deriv
  let e := Real.exp (-2*t)
  let d := Real.sqrt (1 + A*e)
  change -(A * (e * (-2 * 1)) / (2*d)) / d^2 = d⁻¹ * (1 - d⁻¹ ^ 2)
  have he : d ^ 2 = 1 + A*e := Real.sq_sqrt h.le
  have hn : d ≠ 0 := hs.ne'
  field_simp [hn]
  nlinarith only [he]

private theorem phase_deriv (a t : ℝ) :
    HasDerivAt (fun u => unitCycle (a+u)) (-Real.sin (a+t), Real.cos (a+t)) t := by
  have h : HasDerivAt (fun u : ℝ => a+u) 1 t := (hasDerivAt_id t).const_add a
  simpa [unitCycle, Function.comp_def] using (((Real.hasDerivAt_cos (a+t)).comp t h).prodMk
    ((Real.hasDerivAt_sin (a+t)).comp t h))

/-- The polar formula solves the Cartesian cubic field on the entire forward half-line. -/
theorem hopf_trajectory {A : ℝ} (hA : A ∈ Icc (-(3 / 4)) 3) (a : ℝ) :
    IsTrajectoryOn hopfField (hopfPath A a) (Ici 0) := by
  intro t ht
  have h := (hopf_radial_ode hA ht).smul (phase_deriv a t)
  apply HasDerivAt.hasDerivWithinAt
  apply h.congr_deriv
  dsimp only [hopfField, hopfPath]
  rw [radiusSq_polar]
  ext <;> simp [unitCycle] <;> ring

/-- All initial radii in [1/2,2] are covered by the chosen parameter interval. -/
theorem hopf_initial {r : ℝ} (hr : r ∈ Icc (1 / 2) 2) (a : ℝ) :
    r⁻¹ ^ 2 - 1 ∈ Icc (-(3/4) : ℝ) 3 ∧ hopfPath (r⁻¹ ^ 2 - 1) a 0 = r • unitCycle a := by
  have hp : 0 < r := by linarith [hr.1]
  have hlo : 1/2 ≤ 1/r := (le_div_iff₀ hp).mpr (by linarith [hr.2])
  have hhi : 1/r ≤ 2 := (div_le_iff₀ hp).mpr (by linarith [hr.1])
  simp only [one_div] at hlo hhi
  refine ⟨⟨?_,?_⟩,?_⟩
  · nlinarith [sq_nonneg (r⁻¹-1/2), hlo]
  · nlinarith [mul_nonneg (sub_nonneg.mpr hhi) (show 0 ≤ 2+r⁻¹ by positivity)]
  · simp [hopfPath, hopfRadius, Real.sqrt_sq hp.le]

/-- Admissible Hopf paths remain in the annulus for forward time. -/
theorem hopf_annulus_invariant {A : ℝ} (hA : A ∈ Icc (-(3 / 4)) 3) (a : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    hopfPath A a t ∈ hopfAnnulus := by
  change radiusSq (hopfRadius A t • unitCycle (a+t)) ∈ Icc (1/4) 4
  rw [radiusSq_polar]
  have h := denom_bounds hA ht
  have hp : 0 < 1 + A * Real.exp (-2*t) := by linarith [h.1]
  rw [hopfRadius, inv_pow, Real.sq_sqrt hp.le, ← one_div]
  exact ⟨(le_div_iff₀ hp).mpr (by linarith [h.2]), (div_le_iff₀ hp).mpr (by linarith [h.1])⟩

/-- The Hopf field has no zero in the annulus. -/
theorem hopf_annulus_regular {z : Plane} (hz : z ∈ hopfAnnulus) : hopfField z ≠ 0 := by
  intro h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  change (1-radiusSq z)*z.1-z.2=0 at h1
  change (1-radiusSq z)*z.2+z.1=0 at h2
  have he : radiusSq z = 0 := by unfold radiusSq; linear_combination z.1*h2-z.2*h1
  linarith [hz.1]

/-- The unit circle is a periodic orbit of the Hopf field. -/
theorem hopf_cycle_periodic : IsPeriodicOrbit hopfField unitCycle (2 * Real.pi) := by
  refine ⟨?_,by positivity,fun t => Prod.ext (Real.cos_periodic t) (Real.sin_periodic t),?_,⟩
  · intro t
    have hr : radiusSq (unitCycle t) = 1 := by simpa using radiusSq_polar 1 t
    rw [hopfField, hr]
    unfold unitCycle
    simpa only [sub_self, zero_mul, zero_sub, zero_add] using (Real.hasDerivAt_cos t).prodMk
        (Real.hasDerivAt_sin t)
  · exact ⟨0,Real.pi,fun h => by have hh := congrArg Prod.fst h; norm_num [unitCycle] at hh⟩

/-- The radial section is transverse at every one of its positive-radius points. -/
theorem hopf_transverse {r : ℝ} (hr : 0 < r) (a : ℝ) :
    (unitCycle a).1 * (hopfField (r • unitCycle a)).2 -
      (unitCycle a).2 * (hopfField (r • unitCycle a)).1 = r ∧ r ≠ 0 := by
  refine ⟨?_,hr.ne'⟩
  simp [hopfField,unitCycle,radiusSq]
  linear_combination r * Real.cos_sq_add_sin_sq a

/-- The closed Hopf annulus is compact. -/
theorem hopf_annulus_compact : IsCompact hopfAnnulus := by
  have hc : Continuous radiusSq := by unfold radiusSq; fun_prop
  apply (isCompact_Icc (a := ((-2,-2) : Plane)) (b := (2,2))).of_isClosed_subset
    (isClosed_Icc.preimage hc)
  intro z hz
  have h : z.1 ^ 2 + z.2 ^ 2 ≤ 4 := hz.2
  constructor <;> constructor <;> dsimp <;> nlinarith [sq_nonneg z.1,sq_nonneg z.2]

/-- The harmonic oscillator acts on the entire plane by clockwise rotation. -/
def oscillatorFlow : Flow ℝ Plane where
  toFun t z := (z.1 * Real.cos t + z.2 * Real.sin t, z.2 * Real.cos t - z.1 * Real.sin t)
  cont' := by unfold Function.uncurry; fun_prop
  map_add' s t z := by ext <;> simp [Real.cos_add, Real.sin_add] <;> ring
  map_zero' z := by simp

/-- The complete rotation flow solves the unit mass–spring equations. -/
def oscillatorModel : FlowModel oscillatorField where
  flow := oscillatorFlow
  solves z t := by
    have hc := Real.hasDerivAt_cos t
    have hs := Real.hasDerivAt_sin t
    apply (((hc.const_mul z.1).add (hs.const_mul z.2)).prodMk
      ((hc.const_mul z.2).sub (hs.const_mul z.1))).congr_deriv
    ext <;> dsimp [oscillatorField, oscillatorFlow] <;> ring

private theorem oscillator_smooth : ContDiff ℝ 1 (Function.uncurry oscillatorModel.flow) := by
  change ContDiff ℝ 1 (fun q : ℝ × Plane =>
    (q.2.1 * Real.cos q.1 + q.2.2 * Real.sin q.1, q.2.2 * Real.cos q.1 - q.2.1 * Real.sin q.1))
  fun_prop

private theorem oscillator_radius (t : ℝ) (z : Plane) :
    radiusSq (oscillatorModel.flow t z) = radiusSq z := by
  have h := oscillator_energy_conserved (oscillatorModel.solves z) 0 t
  simp only [Flow.map_zero_apply, oscillatorEnergy] at h
  unfold radiusSq
  linarith

private theorem oscillator_regular_iff (p : Plane) : oscillatorField p ≠ 0 ↔ 0 < radiusSq p := by
  unfold oscillatorField radiusSq
  constructor
  · contrapose!
    intro h
    ext <;> dsimp <;> nlinarith [sq_nonneg p.1, sq_nonneg p.2]
  · intro h he
    have h₁ := congrArg Prod.fst he
    have h₂ := congrArg Prod.snd he
    dsimp at h₁ h₂
    simp_all

/-- At any regular point, a sufficiently short radial section meets each circle
in at most one point, so two distinct section coordinates cannot occur. -/
theorem oscillator_separatedAt (x p : Plane) (hp : oscillatorField p ≠ 0) :
    SeparatedAt oscillatorModel x p := by
  have hr := (oscillator_regular_iff p).mp hp
  refine ⟨p, 1, zero_lt_one, ?_,
    (continuous_id.flow oscillatorModel.flow continuous_const).continuousOn, ?_⟩
  · change p.2 * p.2 - -p.1 * p.1 ≠ 0
    unfold radiusSq at hr
    nlinarith
  · intro s t u w _ _ hu hw h₁ h₂ hne
    have hit {b k : ℝ} (h : oscillatorModel.flow b x = p + k • p) :
        (1 + k)^2 * radiusSq p = radiusSq x := by
      rw [← oscillator_radius b x, h]
      simp [radiusSq]
      ring
    have he := mul_right_cancel₀ hr.ne' ((hit h₁).trans (hit h₂).symm)
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with h | h
    · exact (hne (add_left_cancel h)).elim
    · exfalso
      linarith [hu.1, hw.1]

/-- For every nonzero oscillator radius, Poincaré–Bendixson gives a periodic orbit
whose image is the full circle through the initial state. -/
theorem oscillator_poincare_bendixson {x : Plane} (hx : 0 < radiusSq x) :
    ∃ p T, IsPeriodicOrbit oscillatorField (fun t => oscillatorModel.flow t p) T ∧
      omega oscillatorModel.flow x = range (fun t => oscillatorModel.flow t p) ∧
      omega oscillatorModel.flow x = {z | radiusSq z = radiusSq x} := by
  have per : Function.Periodic (fun t => oscillatorModel.flow t x) (2 * Real.pi) := by
    intro t
    change oscillatorFlow (t + 2 * Real.pi) x = oscillatorFlow t x
    simp [oscillatorFlow]
  have hc := per.compact_of_continuous (by positivity)
    (continuous_id.flow oscillatorModel.flow continuous_const)
  have props := omega_properties hc (fun t _ => mem_range_self t)
  have sub := omega_subset hc.isClosed (Eventually.of_forall fun t => mem_range_self t)
  have level {z} (hz : z ∈ omega oscillatorModel.flow x) : radiusSq z = radiusSq x := by
    obtain ⟨t, rfl⟩ := sub hz
    exact oscillator_radius t x
  obtain ⟨p,T,hper,he⟩ := poincare_bendixson oscillator_smooth
    (fun z _ => oscillator_separatedAt x z) props.1 props.2.1
    (fun z hz => (oscillator_regular_iff z).2 (by rwa [level hz]))
  refine ⟨p,T,hper,he,?_⟩
  have hp : p ∈ omega oscillatorModel.flow x := by
    rw [he]
    exact ⟨0, oscillatorModel.flow.map_zero_apply p⟩
  rw [he, oscillator_orbit_eq_level (oscillatorModel.solves p), Flow.map_zero_apply, ← level hp]
  ext z
  simp [oscillatorEnergy, radiusSq]

/-- For every start in the annulus of radii [1/2, 2], the complete oscillator
satisfies the trapping theorem, including eventual membership in each open
neighbourhood of the limiting orbit. -/
theorem oscillator_trapping_annulus {x : Plane} (hx : x ∈ hopfAnnulus) :
    ∃ p T, IsPeriodicOrbit oscillatorField (fun t => oscillatorModel.flow t p) T ∧
      omega oscillatorModel.flow x = range (fun t => oscillatorModel.flow t p) ∧
      range (fun t => oscillatorModel.flow t p) ⊆ hopfAnnulus ∧
      ∀ U : Set Plane, IsOpen U → range (fun t => oscillatorModel.flow t p) ⊆ U →
        ∀ᶠ t in atTop, oscillatorModel.flow t x ∈ U := by
  apply trapping_annulus oscillator_smooth hopf_annulus_compact (a := 0)
  · intro t _ z hz
    change 1 / 4 ≤ radiusSq (oscillatorModel.flow t z) ∧ radiusSq (oscillatorModel.flow t z) ≤ 4
    rwa [oscillator_radius]
  · simpa using hx
  · intro p hp
    exact (oscillator_regular_iff p).2 (lt_of_lt_of_le (by norm_num) hp.1)
  · exact fun p _ => oscillator_separatedAt x p

end
end FormalChem.Dynamics.PoincareBendixson
