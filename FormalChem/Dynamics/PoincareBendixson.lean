import Chemlib.Dynamics.BendixsonDulac
import Chemlib.Dynamics.LaSalle
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.Complex.Circle
import Mathlib.Tactic.NormNum.RealSqrt

/-!
# Poincaré–Bendixson for planar flows

`HasPlanarJordanSeparation` records local geometry on an oriented straight section. After two distinct
crossings, a Jordan curve through the second crossing separates the later orbit
from the part of the section on the earlier side. In the usual planar proof one
uses the loop formed by the last orbit arc and the segment closing it. The
predicate allows another separating Jordan curve, which is convenient for polar
systems. Orientation is tested immediately after departure and immediately before
a possible contact. A first-contact argument extends it to all later times.
The local coordinates come from the inverse function theorem for the joint C¹ flow.

## ModelAssumptions

`Chemlib.Dynamics.LaSalle.ModelAssumptions` supplies a complete real-time flow solving the autonomous ODE.
The planar theorems also assume joint C¹ dependence on time and initial state. Forward
precompactness gives a nonempty compact omega-limit set via `omega_properties`.
`poincare_bendixson` only needs the limit set itself to be nonempty, compact and free of
equilibria, together with the geometric input `SeparatedAt` at each of its points.
`trapping_annulus` obtains compact confinement from entry into a compact forward-invariant
region and requires regularity and separation throughout that region.

## Scope and Catalog Clarifications

The deductions `poincare_bendixson`, `trapping_annulus` and `recurrent_limit` for
complete C¹ planar flows are conditional on the stated local Jordan separation
hypothesis. The general Jordan curve theorem is not yet available in Mathlib.
For `spiralModel`, circles through the second radial hit give this separation
for a globally smooth complete limit-cycle flow, with distinct crossings from
(1/2, 0). The forward Hopf annulus also realizes distinct crossings.

For the complete harmonic oscillator, radius conservation gives `oscillator_separatedAt`
on radial sections. Both planar theorems apply, the second on the annulus of radii [1/2, 2].
The polynomial Hopf field is treated on the forward half-line since its exterior
solutions can have finite backward lifetime.

Reference: Perko, *Differential Equations and Dynamical Systems*, Chapter 3.
-/

namespace FormalChem.Dynamics.PoincareBendixson

open Set Filter Topology Chemlib.Dynamics.FirstIntegrals
open Chemlib.Dynamics.BendixsonDulac Chemlib.Dynamics.LaSalle

noncomputable section

variable {F : Plane → Plane} {m : ModelAssumptions F} {x p v : Plane}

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
  obtain ⟨s,hs,hpos⟩ := (Filter.Eventually.and (p := fun s => s ∈ Ioo b t) (Ioo_mem_nhdsGT ht) h.outgoing).exists
  have cont : ContinuousOn f (Icc s t) := hc.mono fun _ hx => hs.1.trans_le hx.1
  let Z := Icc s t ∩ f ⁻¹' {0}
  have compact : IsCompact Z := isCompact_Icc.of_isClosed_subset
    (cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  obtain ⟨j,hj,hzero⟩ := intermediate_value_Icc' hs.2.le cont (show 0 ∈ Icc (f t) (f s) from ⟨hn,hpos.le⟩)
  obtain ⟨c,hc,hmin⟩ := compact.exists_isLeast ⟨j,hj,hzero⟩
  have hsc : s < c := lt_of_le_of_ne hc.1.1 (fun e => hpos.ne' (congrArg f e |>.trans (hc.2 : f c = 0)))
  obtain ⟨k,hk,hneg⟩ := ((h.incoming c (hs.1.trans hsc) hc.2).and_eventually
    (Ioo_mem_nhdsLT hsc)).exists
  have hkc : k ≤ t := hneg.2.le.trans hc.1.2
  obtain ⟨l,hl,hzero'⟩ := intermediate_value_Icc' hneg.1.le
    (cont.mono (Icc_subset_Icc_right hkc)) (show 0 ∈ Icc (f k) (f s) from ⟨hk.le,hpos.le⟩)
  exact (hmin (show l ∈ Z from ⟨⟨hl.1,hl.2.trans hkc⟩,hzero'⟩)).not_gt (hl.2.trans_lt hneg.2)

private theorem departure_of_positive {f : ℝ → ℝ} {b : ℝ}
    (hp : ∀ t > b, 0 < f t) : OrientedDeparture f b :=
  ⟨Filter.Eventually.mono (p := fun t => t ∈ Ioi b) self_mem_nhdsWithin hp, fun t ht hz => ((hp t ht).ne' hz).elim⟩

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
def SeparatedAt (m : ModelAssumptions F) (x p : Plane) : Prop :=
  ∃ v : Plane, ∃ d > (0 : ℝ), (F p).1 * v.2 - (F p).2 * v.1 ≠ 0 ∧
    HasPlanarJordanSeparation (fun t => m.flow t x) (fun k => p + k • v) (Ioo (-d) d)

private theorem tube_mem {f : Flow ℝ Plane} {e : OpenPartialHomeomorph Plane Plane}
    (he : (e : Plane → Plane) = sweep f p v) {u : ℝ} (hs : (0, u) ∈ e.source)
    {J : Set ℝ} (hJ : J ∈ 𝓝 u) :
    sweep f p v '' (Ioo (-1 : ℝ) 1 ×ˢ J) ∈ 𝓝 (p + u • v) := by
  have h := e.image_mem_nhds hs (prod_mem_nhds (Ioo_mem_nhds (show (-1 : ℝ) < 0 by norm_num) (show (0 : ℝ) < 1 by norm_num)) hJ)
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
    (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (lt_trans hi.2 hl'.2).le) (sub_nonneg.mpr hkl.le))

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
    obtain ⟨q,hq,hc⟩ := (hK.of_isClosed_subset isClosed_frontier hfr).exists_mapClusterPt_of_frequently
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
    (per.compact_of_continuous hT.ne' (continuous_id.flow f continuous_const)) (range_nonempty _) sub ?_⟩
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
`SeparatedAt m x p` holds at every regular point p of K. Entry into K implies approach to a periodic orbit in that region, in every open neighbourhood. -/
theorem trapping_annulus (hC : ContDiff ℝ 1 (Function.uncurry m.flow))
    {K : Set Plane} (hc : IsCompact K) (hi : IsForwardInvariant m.flow K)
    {a : ℝ} (ha : m.flow a x ∈ K) (hreg : ∀ p ∈ K, F p ≠ 0)
    (hJ : ∀ p ∈ K, F p ≠ 0 → SeparatedAt m x p) :
    ∃ p T, IsPeriodicOrbit F (fun t => m.flow t p) T ∧
      omega m.flow x = range (fun t => m.flow t p) ∧ range (fun t => m.flow t p) ⊆ K ∧
      ∀ U : Set Plane, IsOpen U → range (fun t => m.flow t p) ⊆ U → ∀ᶠ t in atTop, m.flow t x ∈ U := by
  have late : ∀ᶠ t in atTop, m.flow t x ∈ K := by
    filter_upwards [eventually_ge_atTop a] with t ht
    simpa [← m.flow.map_add] using hi (sub_nonneg.mpr ht) ha
  have sub := omega_subset hc.isClosed late
  obtain ⟨p,hp,hω⟩ := hc.exists_mapClusterPt_of_frequently late.frequently
  obtain ⟨q,T,hper,he⟩ := poincare_bendixson hC (fun z hz => hJ z (sub hz))
    ⟨p,(omega_cluster ..).2 hω⟩ (hc.of_isClosed_subset (isClosed_omegaLimit ..) sub)
    (fun z hz => hreg z (sub hz))
  refine ⟨q,T,hper,he,he ▸ sub,fun U hU hsub => ?_⟩
  have hm : ∀ᶠ t in atTop, MapsTo (m.flow t) {x} K := by simpa using late
  simpa using eventually_mapsTo_of_isCompact_absorbing_of_isOpen_of_omegaLimit_subset
    atTop m.flow {x} hc hm hU (he ▸ hsub : omega m.flow x ⊆ U)

/-- Euclidean squared radius in the product plane (whose default norm is the sup norm). -/
def radiusSq (z : Plane) : ℝ := z.1 ^ 2 + z.2 ^ 2

def unitCycle (t : ℝ) : Plane := (Real.cos t, Real.sin t)

def hopfField (z : Plane) : Plane :=
  ((1 - radiusSq z) * z.1 - z.2, (1 - radiusSq z) * z.2 + z.1)

/-- In polar coordinates the radial solution is parametrized by A = r₀⁻² − 1. -/
def hopfRadius (A t : ℝ) : ℝ := (Real.sqrt (1 + A * Real.exp (-2 * t)))⁻¹

def hopfPath (A phase t : ℝ) : Plane := hopfRadius A t • unitCycle (phase + t)

def hopfAnnulus : Set Plane := {z | 1 / 4 ≤ radiusSq z ∧ radiusSq z ≤ 4}

private theorem radiusSq_polar (r a : ℝ) : radiusSq (r • unitCycle a) = r ^ 2 := by
  simp only [radiusSq, unitCycle, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_pow,
    ← mul_add, Real.cos_sq_add_sin_sq, mul_one]

private theorem denom_bounds {A t : ℝ} (hA : A ∈ Icc (-(3/4)) 3) (ht : 0 ≤ t) :
    1 / 4 ≤ 1 + A * Real.exp (-2*t) ∧ 1 + A * Real.exp (-2*t) ≤ 4 := by
  have h1 : Real.exp (-2*t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have h0 := (Real.exp_pos (-2*t)).le
  constructor
  · nlinarith only [mul_le_mul_of_nonneg_right hA.1 h0, h1]
  · nlinarith only [mul_le_mul_of_nonneg_right hA.2 h0, h1]

private theorem radius_pos {A t : ℝ} (hA : A ∈ Icc (-(3/4)) 3) (ht : 0 ≤ t) :
    0 < hopfRadius A t := inv_pos.mpr (Real.sqrt_pos.mpr (by linarith [(denom_bounds hA ht).1]))

theorem hopf_radial_ode {A t : ℝ} (hA : A ∈ Icc (-(3/4)) 3) (ht : 0 ≤ t) :
    HasDerivAt (hopfRadius A) (hopfRadius A t * (1 - hopfRadius A t ^ 2)) t := by
  have h : 0 < 1 + A * Real.exp (-2*t) := by linarith [(denom_bounds hA ht).1]
  have hs := Real.sqrt_pos.mpr h
  have hd := (((((hasDerivAt_id t).const_mul (-2)).exp.const_mul A).const_add 1).sqrt h.ne').inv hs.ne'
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
theorem hopf_trajectory {A : ℝ} (hA : A ∈ Icc (-(3/4)) 3) (a : ℝ) :
    IsTrajectoryOn hopfField (hopfPath A a) (Ici 0) := by
  intro t ht
  have h := (hopf_radial_ode hA ht).smul (phase_deriv a t)
  apply HasDerivAt.hasDerivWithinAt
  apply h.congr_deriv
  dsimp only [hopfField, hopfPath]
  rw [radiusSq_polar]
  ext <;> simp [unitCycle] <;> ring

/-- All initial radii in [1/2,2] are covered by the chosen parameter interval. -/
theorem hopf_initial {r : ℝ} (hr : r ∈ Icc (1/2) 2) (a : ℝ) :
    r⁻¹ ^ 2 - 1 ∈ Icc (-(3/4) : ℝ) 3 ∧ hopfPath (r⁻¹ ^ 2 - 1) a 0 = r • unitCycle a := by
  have hp : 0 < r := by linarith [hr.1]
  have hlo : 1/2 ≤ 1/r := (le_div_iff₀ hp).mpr (by linarith [hr.2])
  have hhi : 1/r ≤ 2 := (div_le_iff₀ hp).mpr (by linarith [hr.1])
  simp only [one_div] at hlo hhi
  refine ⟨⟨?_,?_⟩,?_⟩
  · nlinarith [sq_nonneg (r⁻¹-1/2), hlo]
  · nlinarith [mul_nonneg (sub_nonneg.mpr hhi) (show 0 ≤ 2+r⁻¹ by positivity)]
  · simp [hopfPath, hopfRadius, Real.sqrt_sq hp.le]

theorem hopf_annulus_invariant {A : ℝ} (hA : A ∈ Icc (-(3/4)) 3) (a : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    hopfPath A a t ∈ hopfAnnulus := by
  change radiusSq (hopfRadius A t • unitCycle (a+t)) ∈ Icc (1/4) 4
  rw [radiusSq_polar]
  have h := denom_bounds hA ht
  have hp : 0 < 1 + A * Real.exp (-2*t) := by linarith [h.1]
  rw [hopfRadius, inv_pow, Real.sq_sqrt hp.le, ← one_div]
  exact ⟨(le_div_iff₀ hp).mpr (by linarith [h.2]), (div_le_iff₀ hp).mpr (by linarith [h.1])⟩

theorem hopf_annulus_regular {z : Plane} (hz : z ∈ hopfAnnulus) : hopfField z ≠ 0 := by
  intro h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  change (1-radiusSq z)*z.1-z.2=0 at h1
  change (1-radiusSq z)*z.2+z.1=0 at h2
  have he : radiusSq z = 0 := by unfold radiusSq; linear_combination z.1*h2-z.2*h1
  linarith [hz.1]

theorem hopf_cycle_periodic : IsPeriodicOrbit hopfField unitCycle (2 * Real.pi) := by
  refine ⟨?_,by positivity,fun t => Prod.ext (Real.cos_periodic t) (Real.sin_periodic t),?_,⟩
  · intro t
    have hr : radiusSq (unitCycle t) = 1 := by simpa using radiusSq_polar 1 t
    rw [hopfField, hr]
    unfold unitCycle
    simpa only [sub_self,zero_mul,zero_sub,zero_add] using (Real.hasDerivAt_cos t).prodMk (Real.hasDerivAt_sin t)
  · exact ⟨0,Real.pi,fun h => by have hh := congrArg Prod.fst h; norm_num [unitCycle] at hh⟩

private theorem radius_tendsto (A : ℝ) : Tendsto (hopfRadius A) atTop (𝓝 1) := by
  have he : Tendsto (fun t : ℝ => Real.exp (-2*t)) atTop (𝓝 0) := by
    simpa [Function.comp_def, neg_mul] using Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop (show (0 : ℝ) < 2 by norm_num))
  unfold hopfRadius
  simpa [neg_mul] using (((he.const_mul A).const_add 1).sqrt.inv₀ (by norm_num))

private theorem polar_image : range unitCycle = {z | radiusSq z = 1} := by
  ext z
  constructor
  · rintro ⟨t,rfl⟩
    simpa using radiusSq_polar 1 t
  · intro h
    let c : ℂ := ⟨z.1,z.2⟩
    have hn : ‖c‖ = 1 := by
      have hs : ‖c‖ ^ 2 = 1 := by
        rw [← Complex.normSq_eq_norm_sq]
        simpa [Complex.normSq_apply, c, radiusSq, sq] using h
      nlinarith [norm_nonneg c]
    exact ⟨c.arg, Prod.ext (by simpa [unitCycle,hn,c] using Complex.norm_mul_cos_arg c)
      (by simpa [unitCycle,hn,c] using Complex.norm_mul_sin_arg c)⟩

/-- The explicit path has this limit set for every real `A`, since only its tail enters
`omegaSet`. For `A ∈ Icc (-(3/4)) 3`, `hopf_trajectory` identifies the whole forward
path with a solution starting in the annulus. The reverse inclusion uses observation
times with prescribed phase separated by 2π. -/
theorem hopf_omega (A a : ℝ) : omegaSet (hopfPath A a) = {z | radiusSq z = 1} := by
  ext z
  constructor
  · intro hz
    have hc : Continuous radiusSq := by unfold radiusSq; fun_prop
    have h := MapClusterPt.continuousAt_comp hc.continuousAt (show MapClusterPt z atTop _ from hz)
    have ht : Tendsto (radiusSq ∘ hopfPath A a) atTop (𝓝 1) := by
      simpa [Function.comp_def, hopfPath, radiusSq_polar] using (radius_tendsto A).pow 2
    exact eq_of_nhds_neBot (h.clusterPt.mono ht)
  · rw [← polar_image]
    rintro ⟨u,rfl⟩
    let seq (n : ℕ) : ℝ := u-a + n * (2*Real.pi)
    have ht : Tendsto seq atTop atTop := tendsto_atTop_add_const_left _ _ <|
      tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity)
    have he (n : ℕ) : unitCycle (a + seq n) = unitCycle u := by
      have eq : a + seq n = u + n * (2*Real.pi) := by dsimp [seq]; ring
      rw [eq]
      exact Prod.ext (Real.cos_add_nat_mul_two_pi ..) (Real.sin_add_nat_mul_two_pi ..)
    have hl : Tendsto (hopfPath A a ∘ seq) atTop (𝓝 (unitCycle u)) := by
      simpa [Function.comp_def, hopfPath, he] using (((radius_tendsto A).comp ht).smul_const (unitCycle u))
    exact hl.mapClusterPt.of_comp ht

private theorem radius_order {A : ℝ} (hA : A ∈ Icc (-(3/4)) 3) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s < t) :
    (0 < A → hopfRadius A s < hopfRadius A t) ∧
    (A < 0 → hopfRadius A t < hopfRadius A s) := by
  have he : Real.exp (-2*t) < Real.exp (-2*s) := Real.exp_lt_exp.mpr (by linarith)
  have ps : 0 < 1 + A * Real.exp (-2*s) := by linarith [(denom_bounds hA hs).1]
  have pt : 0 < 1 + A * Real.exp (-2*t) := by linarith [(denom_bounds hA (hs.trans hst.le)).1]
  unfold hopfRadius
  constructor
  · intro ha
    exact (inv_lt_inv₀ (Real.sqrt_pos.mpr ps) (Real.sqrt_pos.mpr pt)).mpr
      (Real.sqrt_lt_sqrt pt.le (by linarith [mul_lt_mul_of_pos_left he ha]))
  · intro ha
    exact (inv_lt_inv₀ (Real.sqrt_pos.mpr pt) (Real.sqrt_pos.mpr ps)).mpr
      (Real.sqrt_lt_sqrt ps.le (by linarith [mul_lt_mul_of_neg_left he ha]))

/-- A circle of positive radius is a Jordan zero level, with either orientation. -/
private theorem circle_level {w : ℝ} (hw : 0 < w) : JordanLevel (fun z => radiusSq z - w^2) := by
  let c (v : Circle) : Plane := (w * (v : ℂ).re, w * (v : ℂ).im)
  refine ⟨by unfold radiusSq; fun_prop, c, by dsimp [c]; fun_prop, ?_, ?_⟩
  · intro a b h
    apply Circle.ext
    exact Complex.ext (mul_left_cancel₀ hw.ne' (congrArg Prod.fst h))
      (mul_left_cancel₀ hw.ne' (congrArg Prod.snd h))
  · ext z
    constructor
    · rintro ⟨v,rfl⟩
      change (w * (v : ℂ).re)^2 + (w * (v : ℂ).im)^2 - w^2 = 0
      have eq := Circle.normSq_coe v
      rw [Complex.normSq_apply] at eq
      linear_combination w^2 * eq
    · intro h
      change z.1 ^ 2 + z.2 ^ 2 - w^2 = 0 at h
      let b : ℂ := ⟨z.1 / w, z.2 / w⟩
      have hb : ‖b‖ = 1 := by
        have hnorm : ‖b‖^2 = 1 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
          dsimp [b]
          field_simp
          linarith
        nlinarith [norm_nonneg b]
      refine ⟨⟨b, mem_sphere_zero_iff_norm.mpr hb⟩, ?_⟩
      change (w * (z.1 / w), w * (z.2 / w)) = z
      ext <;> dsimp <;> field_simp

private theorem neg_level {g : Plane → ℝ} (h : JordanLevel g) : JordanLevel (fun z => -g z) := by
  obtain ⟨hc,c,hc',hi,he⟩ := h
  exact ⟨hc.neg,c,hc',hi,by simpa using he⟩

/-- Polar Jordan separation on every straight radial section, for every initial
radius in the annulus. Distinct crossings bound a circle through the later hit;
the later spiral is strictly inside or strictly outside that circle. -/
theorem hopf_jordan_separation {A : ℝ} (hA : A ∈ Icc (-(3/4)) 3) (a angle : ℝ) :
    HasPlanarJordanSeparation (hopfPath A a) (fun k => k • unitCycle angle) (Ioi 0) := by
  refine ⟨fun t ht => (hopf_trajectory hA a t ht).continuousWithinAt, ?_⟩
  intro s t u w hs hst hu hw h1 h2 hne
  have hit {b k : ℝ} (hb : 0 ≤ b) (hk : 0 < k) (he : hopfPath A a b = k • unitCycle angle) :
      hopfRadius A b = k := by
    have hh := congrArg radiusSq he
    simp only [hopfPath, radiusSq_polar] at hh
    nlinarith [radius_pos hA hb]
  have hsu := hit hs hu h1
  have ht := hs.trans hst.le
  have htw := hit ht hw h2
  rcases lt_trichotomy A 0 with hneg | rfl | hpos
  · have hwu : w < u := htw ▸ hsu ▸ (radius_order hA hs hst).2 hneg
    refine ⟨fun z => -(radiusSq z - w^2), neg_level (circle_level hw), by simp [radiusSq_polar], ?_, ?_⟩
    · apply departure_of_positive
      intro b hb
      change 0 < -(radiusSq (hopfPath A a b) - w^2)
      have hl := (radius_order hA ht hb).2 hneg
      rw [htw] at hl
      dsimp only [hopfPath]
      rw [radiusSq_polar]
      nlinarith [sq_lt_sq' (by linarith [radius_pos hA (ht.trans hb.le), (show 0 < w from hw)]) hl]
    · intro k hk hprod
      simp only [radiusSq_polar]
      have hkw := nonneg_of_mul_nonpos_left hprod (sub_neg.mpr hwu)
      nlinarith [mul_nonneg hkw (show 0 ≤ k+w by linarith [show 0 < k from hk,show 0 < w from hw])]
  · exact (hne (by simpa [hopfRadius] using hsu.symm.trans (by simpa [hopfRadius] using htw))).elim
  · have huw : u < w := hsu ▸ htw ▸ (radius_order hA hs hst).1 hpos
    refine ⟨fun z => radiusSq z - w^2, circle_level hw, by simp [radiusSq_polar], ?_, ?_⟩
    · apply departure_of_positive
      intro b hb
      change 0 < radiusSq (hopfPath A a b) - w^2
      have hl := (radius_order hA ht hb).1 hpos
      rw [htw] at hl
      dsimp only [hopfPath]
      rw [radiusSq_polar]
      nlinarith [sq_lt_sq' (by linarith [radius_pos hA (ht.trans hb.le), (show 0 < w from hw)]) hl]
    · intro k hk hprod
      simp only [radiusSq_polar]
      have hkw := nonpos_of_mul_nonpos_left hprod (sub_pos.mpr huw)
      nlinarith [mul_nonneg (neg_nonneg.mpr hkw)
        (show 0 ≤ k+w by linarith [show 0 < k from hk, show 0 < w from hw])]

/-- The same certificate in the centred, bounded straight-section coordinates
used by the local flow box. Its direction is transverse by `hopf_transverse`. -/
theorem hopf_section_separation {A r : ℝ} (hA : A ∈ Icc (-(3/4)) 3)
    (hr : 0 < r) (a angle : ℝ) :
    HasPlanarJordanSeparation (hopfPath A a)
      (fun k => r • unitCycle angle + k • unitCycle angle) (Ioo (-(r/2)) (r/2)) := by
  have h := hopf_jordan_separation hA a angle
  have pos {k : ℝ} (hk : k ∈ Ioo (-(r/2)) (r/2)) : r+k ∈ Ioi 0 := by
    change 0 < r+k
    linarith [hk.1]
  refine ⟨h.continuousOn, ?_⟩
  intro s t u w hs hst hu hw h1 h2 hn
  rw [← add_smul] at h1 h2
  obtain ⟨g,hg,hz,hd,hside⟩ := h.separates hs hst (pos hu) (pos hw) h1 h2
    (fun he => hn (add_left_cancel he))
  refine ⟨g,hg,by simpa only [add_smul] using hz, hd, ?_⟩
  intro k hk hkw
  rw [← add_smul]
  apply hside (r+k) (pos hk)
  simpa only [add_sub_add_left_eq_sub] using hkw

/-- The lap coordinate identity holds for every real A. It gives a hit of the
positive radial section when the radius is positive, in particular for A ∈ [−3/4, 3]. -/
theorem hopf_crossings (A a : ℝ) (n : ℕ) :
    hopfPath A a (n * (2*Real.pi)) = hopfRadius A (n * (2*Real.pi)) • unitCycle a := by
  unfold hopfPath unitCycle
  rw [Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi]

/-- The inner annulus boundary gives distinct hits on its first two laps. -/
theorem hopf_distinct_crossings (a : ℝ) :
    hopfPath 3 a 0 = (1/2 : ℝ) • unitCycle a ∧
    hopfPath 3 a (2*Real.pi) = hopfRadius 3 (2*Real.pi) • unitCycle a ∧
    1/2 < hopfRadius 3 (2*Real.pi) := by
  have h0 : hopfRadius 3 0 = 1/2 := by norm_num [hopfRadius, Real.sqrt_eq_iff_eq_sq]
  refine ⟨by simp [hopfPath,h0], by simpa using hopf_crossings 3 a 1, ?_⟩
  rw [← h0]
  exact (radius_order (A := 3) (by constructor <;> norm_num) le_rfl (by positivity)).1 (by norm_num)

/-- The radial section is transverse at every one of its positive-radius points. -/
theorem hopf_transverse {r : ℝ} (hr : 0 < r) (a : ℝ) :
    (unitCycle a).1 * (hopfField (r • unitCycle a)).2 -
      (unitCycle a).2 * (hopfField (r • unitCycle a)).1 = r ∧ r ≠ 0 := by
  refine ⟨?_,hr.ne'⟩
  simp [hopfField,unitCycle,radiusSq]
  linear_combination r * Real.cos_sq_add_sin_sq a

theorem hopf_annulus_compact : IsCompact hopfAnnulus := by
  have hc : Continuous radiusSq := by unfold radiusSq; fun_prop
  apply (isCompact_Icc (a := ((-2,-2) : Plane)) (b := (2,2))).of_isClosed_subset
    (isClosed_Icc.preimage hc)
  intro z hz
  have h : z.1 ^ 2 + z.2 ^ 2 ≤ 4 := hz.2
  constructor <;> constructor <;> dsimp <;> nlinarith [sq_nonneg z.1,sq_nonneg z.2]

private theorem annulus_polar {z : Plane} (hz : z ∈ hopfAnnulus) :
    ∃ r ∈ Icc (1/2 : ℝ) 2, ∃ a : ℝ, z = r • unitCycle a := by
  let c : ℂ := ⟨z.1,z.2⟩
  have he : ‖c‖^2 = radiusSq z := by rw [← Complex.normSq_eq_norm_sq]; simp [c,Complex.normSq_apply,radiusSq,sq]
  refine ⟨‖c‖, ⟨?_,?_⟩, c.arg, ?_⟩
  · nlinarith [hz.1, norm_nonneg c]
  · nlinarith [hz.2, norm_nonneg c]
  · exact Prod.ext (Complex.norm_mul_cos_arg c).symm (Complex.norm_mul_sin_arg c).symm

/-- All solutions from the annulus coincide forward with the explicit polar solution. -/
private theorem forward_unique {y z : ℝ → Plane}
    (hy : IsTrajectoryOn hopfField y (Ici 0)) (hz : IsTrajectoryOn hopfField z (Ici 0))
    (h0 : y 0 = z 0) : EqOn y z (Ici 0) := by
  intro T hT
  let S := y '' Icc 0 T ∪ z '' Icc 0 T
  have cy : ContinuousOn y (Icc 0 T) := fun t ht =>
    ((hy t ht.1).continuousWithinAt.mono Icc_subset_Ici_self)
  have cz : ContinuousOn z (Icc 0 T) := fun t ht =>
    ((hz t ht.1).continuousWithinAt.mono Icc_subset_Ici_self)
  have hc : IsCompact S := (isCompact_Icc.image_of_continuousOn cy).union
    (isCompact_Icc.image_of_continuousOn cz)
  have hF : ContDiff ℝ 1 hopfField := by unfold hopfField radiusSq; fun_prop
  obtain ⟨K,hK⟩ := hF.locallyLipschitz.locallyLipschitzOn.exists_lipschitzOnWith_of_compact hc
  exact ODE_solution_unique_of_mem_Icc_right (v := fun _ => hopfField) (s := fun _ => S)
    (fun _ _ => hK) cy (fun t ht => (hy t ht.1).mono (Ici_subset_Ici.mpr ht.1))
    (fun t ht => Or.inl (mem_image_of_mem _ (Ico_subset_Icc_self ht))) cz
    (fun t ht => (hz t ht.1).mono (Ici_subset_Ici.mpr ht.1))
    (fun t ht => Or.inr (mem_image_of_mem _ (Ico_subset_Icc_self ht))) h0 ⟨hT,le_rfl⟩

/-- Every annular initial point admits a forward solution. Every such solution
stays in the annulus and has exactly the nonconstant unit periodic orbit as its limit set. -/
theorem hopf_annulus_limit {z : Plane} (hz : z ∈ hopfAnnulus) :
    (∃ y, y 0 = z ∧ IsTrajectoryOn hopfField y (Ici 0)) ∧
      ∀ y, y 0 = z → IsTrajectoryOn hopfField y (Ici 0) →
        (∀ t ≥ 0, y t ∈ hopfAnnulus) ∧ omegaSet y = range unitCycle := by
  obtain ⟨r,hr,a,rfl⟩ := annulus_polar hz
  obtain ⟨hA,h0⟩ := hopf_initial hr a
  have hsol := hopf_trajectory hA a
  refine ⟨⟨_,h0,hsol⟩,fun y hy hode => ?_⟩
  have he := forward_unique hode hsol (hy.trans h0.symm)
  refine ⟨fun t ht => he ht ▸ hopf_annulus_invariant hA a ht, ?_⟩
  have hev : y =ᶠ[atTop] hopfPath (r⁻¹ ^ 2 - 1) a := (eventually_ge_atTop (0 : ℝ)).mono he
  rw [polar_image, ← hopf_omega (r⁻¹ ^ 2 - 1) a]
  exact Set.ext fun _ => hev.mapClusterPt_iff

/-- The harmonic oscillator acts on the entire plane by clockwise rotation. -/
def oscillatorFlow : Flow ℝ Plane where
  toFun t z := (z.1 * Real.cos t + z.2 * Real.sin t, z.2 * Real.cos t - z.1 * Real.sin t)
  cont' := by unfold Function.uncurry; fun_prop
  map_add' s t z := by ext <;> simp [Real.cos_add, Real.sin_add] <;> ring
  map_zero' z := by simp

/-- The complete rotation flow solves the unit mass–spring equations. -/
def oscillatorModel : ModelAssumptions oscillatorField where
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

/-- Bendixson's contrasting obstruction on a simply connected Green region. -/
theorem strict_divergence_excludes_cycle {U : Set Plane} (hU : PlanarRegionGreenModel U)
    (hF : ContDiffOn ℝ 1 F U)
    (hs : (∀ z ∈ U, 0 < divergence F z) ∨ (∀ z ∈ U, divergence F z < 0))
    {y : ℝ → Plane} (hy : range y ⊆ U) (T : ℝ) : ¬IsPeriodicOrbit F y T :=
  bendixson_no_periodicOrbit hU hF hs hy

open scoped ContDiff

/-- The angular speed is one. The radial growth rate changes sign at radius one. -/
def spiralField (z : Plane) : Plane :=
  let g := (1 - radiusSq z) / (1 + radiusSq z)
  (g * z.1 - z.2, g * z.2 + z.1)

private theorem rs_nonneg (z : Plane) : 0 ≤ radiusSq z := by unfold radiusSq; positivity

theorem spiralField_smooth : ContDiff ℝ ∞ spiralField := by
  unfold spiralField radiusSq
  fun_prop (disch := intros; positivity)

private def drift (s t : ℝ) := (1 - s) * Real.exp (-t)

private def disc (s t : ℝ) := drift s t ^ 2 + 4*s

/-- Positive dilation of a rotated initial vector. Rationalizing the quadratic
root gives a single formula including the origin and the unit circle. -/
def spiralScale (s t : ℝ) := 2 / (Real.sqrt (disc s t) + drift s t)

private theorem disc_pos {s : ℝ} (hs : 0 ≤ s) (t : ℝ) : 0 < disc s t := by
  rcases hs.eq_or_lt with rfl | h
  · simp [disc, drift, Real.exp_pos]
  · unfold disc
    positivity

private theorem root_pos {s : ℝ} (hs : 0 ≤ s) (t : ℝ) :
    0 < Real.sqrt (disc s t) + drift s t := by
  rcases hs.eq_or_lt with rfl | h
  · simp [disc, drift, Real.exp_pos, Real.sqrt_sq (Real.exp_pos _).le]
  · have hlt : -drift s t < Real.sqrt (disc s t) :=
      Real.lt_sqrt_of_sq_lt (by unfold disc; nlinarith)
    linarith

private theorem scale_pos {s : ℝ} (hs : 0 ≤ s) (t : ℝ) : 0 < spiralScale s t :=
  div_pos (by norm_num) (root_pos hs t)

/-- Implicit radial law, valid also at both stationary radii. -/
private theorem scale_law {s : ℝ} (hs : 0 ≤ s) (t : ℝ) :
    s * spiralScale s t ^ 2 + drift s t * spiralScale s t = 1 := by
  unfold spiralScale
  field_simp [(root_pos hs t).ne']
  have h := Real.sq_sqrt (disc_pos hs t).le
  unfold disc at h ⊢
  linear_combination -h

/-- Two positive roots of the radial law coincide. -/
private theorem scale_unique {s b k l : ℝ} (hs : 0 ≤ s) (hk : 0 < k) (hl : 0 < l)
    (h : s*k^2+b*k=1) (h' : s*l^2+b*l=1) : k = l := by
  have eq : (k-l) * (1+s*k*l) = 0 := by linear_combination l*h - k*h'
  exact sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_right (by positivity))

private theorem scale_zero {s : ℝ} (hs : 0 ≤ s) : spiralScale s 0 = 1 := by
  apply scale_unique hs (scale_pos hs 0) zero_lt_one (scale_law hs 0)
  simp [drift]

private theorem scale_joint {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s t : E → ℝ} (hs : ContDiff ℝ ∞ s) (ht : ContDiff ℝ ∞ t) (hn : ∀ q, 0 ≤ s q) :
    ContDiff ℝ ∞ (fun q => spiralScale (s q) (t q)) := by
  have hb : ContDiff ℝ ∞ (fun q => drift (s q) (t q)) := by unfold drift; fun_prop
  have hd : ContDiff ℝ ∞ (fun q => disc (s q) (t q)) := by unfold disc; fun_prop
  unfold spiralScale
  fun_prop (disch := intro q; first | exact (root_pos (hn q) _).ne' | exact (disc_pos (hn q) _).ne')

private theorem scale_deriv {s : ℝ} (hs : 0 ≤ s) (t : ℝ) :
    HasDerivAt (spiralScale s) (spiralScale s t * (1-s*spiralScale s t^2) /
      (1+s*spiralScale s t^2)) t := by
  have hk := ((scale_joint (s := fun _ : ℝ => s) (t := id) contDiff_const contDiff_id
    (fun _ => hs)).differentiable (by simp) t).hasDerivAt
  have hb : HasDerivAt (drift s) (-drift s t) t := by
    change HasDerivAt (fun u : ℝ => (1-s)*Real.exp (-u)) (-((1-s)*Real.exp (-t))) t
    simpa [Function.comp_def] using ((((hasDerivAt_id t).neg.exp).const_mul (1-s)))
  let k := spiralScale s t
  let v := deriv (spiralScale s) t
  change HasDerivAt (spiralScale s) v t at hk
  have hd := ((hk.pow 2).const_mul s).add (hb.mul hk)
  have hc : HasDerivAt (fun u => s * spiralScale s u ^ 2 + drift s u * spiralScale s u) 0 t := by
    simp_rw [scale_law hs]
    exact hasDerivAt_const t 1
  have eq := hd.unique hc
  change s * (2 * spiralScale s t ^ (2-1) * v) +
    (-drift s t * k + drift s t * v) = 0 at eq
  have law : s*k^2 + drift s t*k = 1 := scale_law hs t
  apply hk.congr_deriv
  change v = k*(1-s*k^2)/(1+s*k^2)
  field_simp
  linear_combination k*eq - (v-k)*law

private def rotate (t : ℝ) (z : Plane) : Plane :=
  (z.1 * Real.cos t - z.2 * Real.sin t, z.1 * Real.sin t + z.2 * Real.cos t)

private def spiralPath (t : ℝ) (z : Plane) := spiralScale (radiusSq z) t • rotate t z

private theorem path_radius (t : ℝ) (z : Plane) :
    radiusSq (spiralPath t z) = radiusSq z * spiralScale (radiusSq z) t ^ 2 := by
  simp [spiralPath, rotate, radiusSq]
  linear_combination (spiralScale (z.1^2+z.2^2) t)^2 * (z.1^2+z.2^2) * Real.cos_sq_add_sin_sq t

private theorem path_smooth : ContDiff ℝ ∞ (Function.uncurry spiralPath) := by
  have hk := scale_joint (s := fun q : ℝ × Plane => radiusSq q.2) (t := Prod.fst)
    (by unfold radiusSq; fun_prop) contDiff_fst (fun q => rs_nonneg q.2)
  unfold Function.uncurry spiralPath rotate
  fun_prop

private theorem path_add (a b : ℝ) (z : Plane) :
    spiralPath (a+b) z = spiralPath a (spiralPath b z) := by
  let s := radiusSq z
  let k := spiralScale s b
  let l := spiralScale (s*k^2) a
  have hk : 0 < k := scale_pos (rs_nonneg z) b
  have hl : 0 < l := scale_pos (mul_nonneg (rs_nonneg z) (sq_nonneg k)) a
  have h1 : s*k^2 + drift s b*k=1 := scale_law (rs_nonneg z) b
  have h2 : s*k^2*l^2 + drift (s*k^2) a*l=1 :=
    scale_law (mul_nonneg (rs_nonneg z) (sq_nonneg k)) a
  have he : spiralScale s (a+b) = l*k := by
    apply scale_unique (rs_nonneg z) (scale_pos (rs_nonneg z) _) (mul_pos hl hk)
      (scale_law (rs_nonneg z) _)
    unfold drift at h1 h2 ⊢
    rw [neg_add, Real.exp_add]
    linear_combination h2 + Real.exp (-a)*l*h1
  change spiralScale (radiusSq z) (a+b) • rotate (a+b) z =
    spiralScale (radiusSq (spiralPath b z)) a • rotate a (spiralPath b z)
  rw [path_radius, show spiralScale (radiusSq z) (a+b) = l*k from he]
  ext <;> simp [rotate, Real.cos_add, Real.sin_add, spiralPath, k,l,s] <;> ring

/-- The complete Cartesian spiral flow, including its fixed origin. -/
def spiralFlow : Flow ℝ Plane where
  toFun := spiralPath
  cont' := path_smooth.continuous
  map_add' := path_add
  map_zero' z := by simp [spiralPath, rotate, scale_zero (rs_nonneg z)]

/-- The closed-form flow solves the smooth rational vector field for all real time. -/
def spiralModel : ModelAssumptions spiralField where
  flow := spiralFlow
  solves z t := by
    have hc := Real.hasDerivAt_cos t
    have hs := Real.hasDerivAt_sin t
    have hr := ((hc.const_mul z.1).sub (hs.const_mul z.2)).prodMk
      ((hs.const_mul z.1).add (hc.const_mul z.2))
    apply ((scale_deriv (rs_nonneg z) t).smul hr).congr_deriv
    change _ = spiralField (spiralPath t z)
    unfold spiralField
    rw [path_radius]
    ext <;> simp [spiralPath, rotate, div_eq_mul_inv] <;> ring

theorem spiralFlow_smooth : ContDiff ℝ ∞ (Function.uncurry spiralModel.flow) := path_smooth

/-- Denominator in the unscaled closed form. -/
def spiralDenom (s t : ℝ) :=
  2*s*Real.exp (2*t) + (1-s)^2 + (1-s)*Real.sqrt ((1-s)^2+4*s*Real.exp (2*t))

theorem spiralScale_closed_form {s : ℝ} (hs : 0 ≤ s) (t : ℝ) :
    0 < spiralDenom s t ∧
    spiralScale s t = Real.sqrt (2 * Real.exp (2*t) / spiralDenom s t) := by
  let e := Real.exp t
  let b := drift s t
  let q := Real.sqrt (disc s t)
  have he : 0 < e := Real.exp_pos _
  have he2 : Real.exp (2*t) = e^2 := by rw [two_mul, Real.exp_add, sq]
  have hb : b*e = 1-s := by simp [b,e,drift, mul_assoc, ← Real.exp_add]
  have hq : q^2 = b^2 + 4*s := Real.sq_sqrt (disc_pos hs t).le
  have hr : Real.sqrt ((1-s)^2+4*s*Real.exp (2*t)) = q*e := by
    rw [← hb, he2, Real.sqrt_eq_iff_eq_sq (by positivity) (mul_nonneg (Real.sqrt_nonneg _) he.le)]
    linear_combination -e^2*hq
  have hD : spiralDenom s t = (q+b)^2 * e^2 / 2 := by
    unfold spiralDenom
    rw [hr, he2, ← hb]
    linear_combination -e^2/2*hq
  have hpos : 0 < q+b := root_pos hs t
  rw [hD, he2]
  refine ⟨by positivity, ?_⟩
  symm
  apply (Real.sqrt_eq_iff_eq_sq (by positivity) (scale_pos hs t).le).2
  change _ = (2/(q+b))^2
  field_simp

private theorem flow_radius (x : Plane) (t : ℝ) :
    radiusSq (spiralModel.flow t x) = radiusSq x * spiralScale (radiusSq x) t ^ 2 :=
  path_radius t x

/-- The squared Euclidean radius obeys the scalar equation at every real time. -/
theorem spiral_radial_ode (x : Plane) (t : ℝ) :
    HasDerivAt (fun u => radiusSq (spiralModel.flow u x))
      (2 * radiusSq (spiralModel.flow t x) * (1 - radiusSq (spiralModel.flow t x)) /
        (1 + radiusSq (spiralModel.flow t x))) t := by
  simp_rw [flow_radius]
  apply (((scale_deriv (rs_nonneg x) t).pow 2).const_mul (radiusSq x)).congr_deriv
  ring

private theorem radius_gap (x : Plane) (t : ℝ) :
    1 - radiusSq (spiralModel.flow t x) =
      (1-radiusSq x) * (Real.exp (-t) * spiralScale (radiusSq x) t) := by
  rw [flow_radius]
  have h := scale_law (rs_nonneg x) t
  unfold drift at h
  linarith only [h, mul_assoc (1-radiusSq x) (Real.exp (-t)) (spiralScale (radiusSq x) t)]

theorem spiral_radius_order {x : Plane} (hx : 0 < radiusSq x) :
    (radiusSq x < 1 → StrictMono (fun t => radiusSq (spiralModel.flow t x))) ∧
    (1 < radiusSq x → StrictAnti (fun t => radiusSq (spiralModel.flow t x))) := by
  have hp (t : ℝ) : 0 < radiusSq (spiralModel.flow t x) := by
    rw [flow_radius]; exact mul_pos hx (sq_pos_of_pos (scale_pos hx.le t))
  constructor
  · intro h
    apply strictMono_of_deriv_pos
    intro t
    rw [(spiral_radial_ode x t).deriv, radius_gap]
    have := sub_pos.mpr h
    have := hp t
    have := scale_pos hx.le t
    positivity
  · intro h
    apply strictAnti_of_deriv_neg
    intro t
    rw [(spiral_radial_ode x t).deriv, radius_gap]
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity [hp t])
      (mul_neg_of_neg_of_pos (sub_neg.mpr h)
        (mul_pos (Real.exp_pos _) (scale_pos hx.le t)))) (by linarith [hp t])

private theorem section_radius (p : Plane) (k : ℝ) :
    radiusSq (p + k • p) = (1+k)^2 * radiusSq p := by simp [radiusSq]; ring

private theorem rs_pos {p : Plane} (hp : p ≠ 0) : 0 < radiusSq p := by
  contrapose! hp
  unfold radiusSq at hp
  ext <;> dsimp <;> nlinarith [sq_nonneg p.1, sq_nonneg p.2]

private theorem spiral_det (p : Plane) :
    (spiralField p).1*p.2 - (spiralField p).2*p.1 = -radiusSq p := by
  simp only [spiralField, radiusSq]; ring

private theorem spiral_section {x p : Plane} (hx : x ≠ 0) (hp : p ≠ 0) :
    HasPlanarJordanSeparation (fun t => spiralModel.flow t x) (fun k => p + k • p)
      (Ioo (-1) 1) := by
  refine ⟨(continuous_id.flow spiralModel.flow continuous_const).continuousOn, ?_⟩
  intro a b u w _ hab hu hw hau hbw hne
  let R (k : ℝ) := radiusSq (p+k • p)
  have inc : StrictMonoOn R (Ioo (-1) 1) := by
    intro i hi j _ hij
    dsimp [R]
    rw [section_radius, section_radius]
    exact mul_lt_mul_of_pos_right (by gcongr; linarith [hi.1]) (rs_pos hp)
  have hwpos : 0 < R w := by
    dsimp [R]; rw [section_radius]
    exact mul_pos (sq_pos_of_pos (by linarith [hw.1])) (rs_pos hp)
  have level : JordanLevel (fun z => radiusSq z - R w) := by
    simpa [Real.sq_sqrt hwpos.le] using circle_level (Real.sqrt_pos.mpr hwpos)
  have H₁ : radiusSq (spiralModel.flow a x) = R u := congrArg radiusSq hau
  have H₂ : radiusSq (spiralModel.flow b x) = R w := congrArg radiusSq hbw
  rcases lt_trichotomy (radiusSq x) 1 with hi | he | ho
  · have mono := (spiral_radius_order (rs_pos hx)).1 hi
    have huw := (inc.lt_iff_lt hu hw).mp (H₁ ▸ H₂ ▸ mono hab)
    refine ⟨_,level,sub_self _,departure_of_positive (fun c hc => ?_),?_⟩
    · change 0 < radiusSq (spiralModel.flow c x) - R w
      rw [← H₂]; exact sub_pos.mpr (mono hc)
    · intro k hk hkw
      exact sub_nonpos.mpr (inc.monotoneOn hk hw (sub_nonpos.mp
        (nonpos_of_mul_nonpos_left hkw (sub_pos.mpr huw))))
  · have const (t : ℝ) : radiusSq (spiralModel.flow t x) = 1 := by
      have h := radius_gap x t
      rw [he, sub_self, zero_mul] at h
      linarith
    exact (hne (inc.injOn hu hw (H₁.symm.trans ((const a).trans ((const b).symm.trans H₂))))).elim
  · have anti := (spiral_radius_order (rs_pos hx)).2 ho
    have hwu := (inc.lt_iff_lt hw hu).mp (H₁ ▸ H₂ ▸ anti hab)
    refine ⟨_,neg_level level,neg_eq_zero.mpr (sub_self _),departure_of_positive (fun c hc => ?_),?_⟩
    · change 0 < -(radiusSq (spiralModel.flow c x) - R w)
      rw [← H₂]; exact neg_pos.mpr (sub_neg.mpr (anti hc))
    · intro k hk hkw
      exact neg_nonpos.mpr (sub_nonneg.mpr (inc.monotoneOn hw hk (sub_nonneg.mp
        (nonneg_of_mul_nonpos_left hkw (sub_neg.mpr hwu)))))

theorem spiral_separatedAt {x p : Plane} (hx : x ≠ 0) (hp : p ≠ 0) :
    SeparatedAt spiralModel x p :=
  ⟨p,1,zero_lt_one,by rw [spiral_det]; exact neg_ne_zero.mpr (rs_pos hp).ne',spiral_section hx hp⟩

/-- At times zero and 2π the same bounded radial section through the limit
point (1,0) is hit at radii 1/2 < r < 1. Its offsets −1/2 and r−1
therefore realize the distinct-hit Jordan departure certificate. -/
theorem spiral_distinct_crossings :
    let x : Plane := (1/2, 0)
    let p : Plane := (1, 0)
    ∃ r ∈ Ioo (1/2 : ℝ) 1,
      spiralModel.flow 0 x = x ∧ spiralModel.flow (2*Real.pi) x = (r, 0) ∧
      ∃ g, JordanLevel g ∧ g (r, 0) = 0 ∧
        OrientedDeparture (fun t => g (spiralModel.flow t x)) (2*Real.pi) ∧
        ∀ k ∈ Ioo (-1 : ℝ) 1, (k-(r-1))*((r-1)-(-1/2)) ≤ 0 → g (p+k • p) ≤ 0 := by
  let x : Plane := (1/2,0)
  let p : Plane := (1,0)
  let T := 2*Real.pi
  let k := spiralScale (radiusSq x) T
  have hx : radiusSq x = 1/4 := by norm_num [radiusSq,x]
  have hk : 0 < k := scale_pos (rs_nonneg x) T
  have hT : 0 < T := by dsimp [T]; positivity
  have hinc := (spiral_radius_order (x := x) (by rw [hx]; norm_num)).1
    (by rw [hx]; norm_num) hT
  have hgap := radius_gap x T
  have hpos : 0 < (1-radiusSq x) * (Real.exp (-T) * k) := by rw [hx]; positivity
  change 1-radiusSq (spiralModel.flow T x) = (1-radiusSq x)*(Real.exp (-T)*k) at hgap
  dsimp only at hinc
  rw [Flow.map_zero_apply, flow_radius] at hinc
  rw [flow_radius] at hgap
  change radiusSq x < radiusSq x*k^2 at hinc
  change 1-radiusSq x*k^2 = _ at hgap
  rw [hx] at hinc hgap hpos
  have hu : 1 < k := by
    by_contra! hn
    nlinarith [mul_nonneg (sub_nonneg.mpr hn) (show 0 ≤ 1+k by linarith)]
  have hw : k < 2 := by nlinarith [sq_nonneg (k-2)]
  let r := k/2
  have hr : r ∈ Ioo (1/2 : ℝ) 1 := ⟨by dsimp [r]; linarith, by dsimp [r]; linarith⟩
  have h0 : spiralModel.flow 0 x = p + (-1/2 : ℝ) • p := by norm_num [p,x]
  have hit : spiralModel.flow T x = (r,0) := by
    change k • rotate (2*Real.pi) x = (k/2,0)
    ext <;> simp [rotate,x]
    ring
  have point : p + (r-1) • p = (r,0) := by ext <;> simp [p]
  have xn : x ≠ 0 := by norm_num [x]
  have pn : p ≠ 0 := by norm_num [p]
  obtain ⟨g,hg,hz,hd,hside⟩ := (spiral_section xn pn).separates (le_refl 0) hT
    (show (-1/2 : ℝ) ∈ Ioo (-1) 1 by constructor <;> norm_num)
    (show r-1 ∈ Ioo (-1) 1 by constructor <;> linarith [hr.1,hr.2])
    h0 (hit.trans point.symm) (by linarith [hr.1])
  exact ⟨r,hr,spiralModel.flow.map_zero_apply x,hit,g,hg,point ▸ hz,hd,hside⟩

/-- Every nonzero starting radius tends to one from its own side. -/
theorem spiral_radius_limit {x : Plane} (hx : x ≠ 0) :
    Tendsto (fun t => radiusSq (spiralModel.flow t x)) atTop (𝓝 1) := by
  let s := radiusSq x
  have hs : 0 < s := rs_pos hx
  have hb : Tendsto (drift s) atTop (𝓝 0) := by
    change Tendsto (fun t : ℝ => (1-s)*Real.exp (-t)) atTop (𝓝 0)
    simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul (1-s)
  have hd : Tendsto (disc s) atTop (𝓝 (4*s)) := by
    change Tendsto (fun t => drift s t ^ 2 + 4*s) atTop (𝓝 (4*s))
    simpa using (hb.pow 2).add_const (4*s)
  have hden : Tendsto (fun t => Real.sqrt (disc s t) + drift s t) atTop (𝓝 (Real.sqrt (4*s))) := by
    simpa using hd.sqrt.add hb
  have hk : Tendsto (spiralScale s) atTop (𝓝 (2 / Real.sqrt (4*s))) :=
    tendsto_const_nhds.div hden (Real.sqrt_pos.mpr (by positivity)).ne'
  have hlim := (hb.mul hk).const_sub 1
  simp only [zero_mul, sub_zero] at hlim
  apply hlim.congr
  intro t
  have h := radius_gap x t
  dsimp [drift, s]
  linarith only [h, mul_assoc (1-radiusSq x) (Real.exp (-t)) (spiralScale (radiusSq x) t)]

theorem spiral_annulus_invariant : IsForwardInvariant spiralModel.flow hopfAnnulus := by
  intro t ht x hx
  have hpos : 0 < radiusSq x := lt_of_lt_of_le (by norm_num) hx.1
  have hgap := radius_gap x t
  have hk := mul_pos (Real.exp_pos (-t)) (scale_pos hpos.le t)
  change 1/4 ≤ radiusSq (spiralModel.flow t x) ∧ radiusSq (spiralModel.flow t x) ≤ 4
  rcases lt_trichotomy (radiusSq x) 1 with hi | he | ho
  · have hl := ((spiral_radius_order hpos).1 hi).monotone ht
    rw [Flow.map_zero_apply] at hl
    exact ⟨hx.1.trans hl, by linarith [mul_pos (sub_pos.mpr hi) hk]⟩
  · rw [he, sub_self, zero_mul] at hgap
    constructor <;> linarith
  · have hu := ((spiral_radius_order hpos).2 ho).antitone ht
    rw [Flow.map_zero_apply] at hu
    exact ⟨by linarith [mul_neg_of_neg_of_pos (sub_neg.mpr ho) hk], hu.trans hx.2⟩

private theorem annulus_ne {z : Plane} (hz : z ∈ hopfAnnulus) : z ≠ 0 := by
  rintro rfl
  norm_num [hopfAnnulus, radiusSq] at hz

private theorem annulus_regular {z : Plane} (hz : z ∈ hopfAnnulus) : spiralField z ≠ 0 := by
  intro h
  have hd := spiral_det z
  simp [h] at hd
  linarith [hz.1]

private theorem spiral_on_circle (t a : ℝ) :
    spiralModel.flow t (unitCycle a) = unitCycle (t+a) := by
  have h : radiusSq (unitCycle a) = 1 := by simpa using radiusSq_polar 1 a
  change spiralScale (radiusSq (unitCycle a)) t • rotate t (unitCycle a) = _
  rw [h]
  ext <;> norm_num [spiralScale, disc, drift, rotate, unitCycle, Real.cos_add, Real.sin_add] <;> ring

theorem spiral_annulus_omega {x : Plane} (hx : x ∈ hopfAnnulus) :
    omega spiralModel.flow x = {z | radiusSq z = 1} := by
  have sub : omega spiralModel.flow x ⊆ {z | radiusSq z = 1} := by
    intro z hz
    have hc : Continuous radiusSq := by unfold radiusSq; fun_prop
    have hp := ((omega_cluster ..).1 hz).continuousAt_comp hc.continuousAt
    exact eq_of_nhds_neBot (hp.clusterPt.mono (spiral_radius_limit (annulus_ne hx)))
  have hne := (omega_properties hopf_annulus_compact
    (fun t ht => spiral_annulus_invariant ht hx)).1
  obtain ⟨z,hz⟩ := hne
  obtain ⟨a,rfl⟩ := polar_image.symm ▸ sub hz
  apply Subset.antisymm sub
  rw [← polar_image]
  rintro _ ⟨t,rfl⟩
  have h := omega_invariant spiralModel.flow x (t-a) hz
  simpa [spiral_on_circle] using h

/-- The general Poincaré–Bendixson deduction identifies a periodic orbit from
the inner boundary (1/2,0). Its image is exactly the Euclidean unit circle. -/
theorem spiral_poincare_bendixson :
    let x : Plane := (1/2,0)
    ∃ p T, IsPeriodicOrbit spiralField (fun t => spiralModel.flow t p) T ∧
      omega spiralModel.flow x = range (fun t => spiralModel.flow t p) ∧
      range (fun t => spiralModel.flow t p) = {z | radiusSq z = 1} := by
  let x : Plane := (1/2,0)
  have hx : x ∈ hopfAnnulus := by norm_num [x,hopfAnnulus,radiusSq]
  have h := omega_properties hopf_annulus_compact (fun t ht => spiral_annulus_invariant ht hx)
  have sub := omega_subset hopf_annulus_compact.isClosed
    ((eventually_ge_atTop (0 : ℝ)).mono (fun t ht => spiral_annulus_invariant ht hx))
  obtain ⟨p,T,hp,he⟩ := poincare_bendixson (m := spiralModel)
    (spiralFlow_smooth.of_le (by simp)) (fun z hz _ => spiral_separatedAt (annulus_ne hx) (annulus_ne (sub hz)))
    h.1 h.2.1 (fun z hz => annulus_regular (sub hz))
  exact ⟨p,T,hp,he,he.symm.trans (spiral_annulus_omega hx)⟩

/-- From the inner boundary (1/2,0) the trapping theorem yields the unit periodic
orbit and eventual containment in each of its open neighbourhoods. -/
theorem spiral_trapping_annulus :
    let x : Plane := (1/2,0)
    ∃ p T, IsPeriodicOrbit spiralField (fun t => spiralModel.flow t p) T ∧
      omega spiralModel.flow x = range (fun t => spiralModel.flow t p) ∧
      omega spiralModel.flow x = {z | radiusSq z = 1} ∧
      ∀ U : Set Plane, IsOpen U → {z | radiusSq z = 1} ⊆ U →
        ∀ᶠ t in atTop, spiralModel.flow t x ∈ U := by
  let x : Plane := (1/2,0)
  have hx : x ∈ hopfAnnulus := by norm_num [x,hopfAnnulus,radiusSq]
  obtain ⟨p,T,hp,he,_,hU⟩ := trapping_annulus (m := spiralModel)
    (spiralFlow_smooth.of_le (by simp)) hopf_annulus_compact spiral_annulus_invariant
    (a := 0) (x := x) (by simpa using hx) (fun _ => annulus_regular)
    (fun _ hz _ => spiral_separatedAt (annulus_ne hx) (annulus_ne hz))
  have homega := spiral_annulus_omega hx
  exact ⟨p,T,hp,he,homega,fun U hopen hsub => hU U hopen (he ▸ homega.symm ▸ hsub)⟩

end
end FormalChem.Dynamics.PoincareBendixson
