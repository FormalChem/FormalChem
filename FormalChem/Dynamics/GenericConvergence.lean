module

public import FormalChem.Dynamics.GenericConvergence.MonotoneSemiflows
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Order and convergence in cooperative semiflows

Time is nonnegative real time. The state space may be a region of a finite coordinate
space, with its relative topology. Compactness of an orbit closure is taken in that region.

References: M. W. Hirsch, *Systems of differential equations that are competitive or
cooperative II* (1985); M. W. Hirsch and H. L. Smith, *Monotone dynamical systems*, §1.

## Physical Scope
- Quantities use the units and types declared by this module.
- Positivity and regularity hypotheses mark its admissible regime.
- Equations follow the stated coordinates and constitutive conventions.
- Results cover the finite or asymptotic regime in their hypotheses.
- Behavior outside those hypotheses is not inferred by these results.
-/

@[expose] public section

namespace FormalChem.Dynamics.GenericConvergence

open KamkeComparison Set Filter
open scoped Topology NNReal

variable {n : ℕ} {D : Set (State n)}

variable {F : Flow ℝ≥0 D}

open MeasureTheory

/-- On an open phase space, every nonempty relatively open set contains a quasiconvergent state. -/
theorem dense_quasiconvergent (hD : IsOpen D) (hF : StronglyMonotone F)
    (hc : ∀ x, PrecompactOrbit F x) : Dense {x | Quasiconvergent F x} := by
  let B := Subtype.val '' {x | ¬ Quasiconvergent F x}
  have hnull : volume B = 0 := exceptional_volume_zero hD.measurableSet hF hc
  have hd : Dense Bᶜ := interior_eq_empty_iff_dense_compl.mp
      (volume.interior_eq_empty_of_null hnull)
  apply dense_iff_inter_open.mpr
  intro U hU hne
  obtain ⟨_, ⟨x, hx, rfl⟩, h⟩ := hd.inter_open_nonempty _ (hD.isOpenMap_subtypeVal U hU)
    (hne.image Subtype.val)
  exact ⟨x, hx, by_contra fun hn => h ⟨x, hn, rfl⟩⟩

/-! ## Irreducibility of the cooperative vector field -/

/-- A domain contains the line segment between any two of its comparable points. -/
def PConvex (D : Set (State n)) : Prop :=
  ∀ x ∈ D, ∀ y ∈ D, x ≤ y → ∀ t ∈ Icc (0 : ℝ) 1, x + t • (y - x) ∈ D

/-- Every nonempty proper coordinate cut receives a positive Jacobian entry from outside.
For a Metzler matrix this is the cut characterization of irreducibility. -/
def IrreducibleOn (f : State n → State n) (D : Set (State n)) : Prop :=
  ∀ z ∈ D, ∀ S : Finset (Fin n), S.Nonempty → S ≠ Finset.univ →
    ∃ i ∈ S, ∃ j ∉ S, 0 < fderiv ℝ f z (Pi.single j 1) i

/-- Nonnegative off-diagonal Jacobian entries at points of the domain. -/
def CooperativeOn (f : State n → State n) (D : Set (State n)) : Prop :=
  ∀ z ∈ D, ∀ i j : Fin n, i ≠ j → 0 ≤ fderiv ℝ f z (Pi.single j 1) i

private theorem rate_gap {f : State n → State n} (hD : IsOpen D) (hseg : PConvex D)
    (hf : ContDiffOn ℝ 1 f D) (hc : CooperativeOn f D) (hir : IrreducibleOn f D)
    {x y : D} (hxy : x < y) (hnot : ¬ StrictlyBelow x.val y.val) :
    ∃ i, x.val i = y.val i ∧ f x.val i < f y.val i := by
  classical
  let S := Finset.univ.filter (fun i => x.val i = y.val i)
  have hS (i : Fin n) : i ∈ S ↔ x.val i = y.val i := by simp [S]
  have hne : S.Nonempty := by
    by_contra h
    exact hnot (fun i => lt_of_le_of_ne (hxy.le i) fun hi => h ⟨i, (hS i).mpr hi⟩)
  have hproper : S ≠ Finset.univ := fun he => hxy.ne (Subtype.ext (funext fun i =>
    (hS i).mp (he ▸ Finset.mem_univ i)))
  let v := y.val - x.val
  let z := fun t : ℝ => x.val + t • v
  have hdom {t} (ht : t ∈ Icc (0 : ℝ) 1) : z t ∈ D :=
    hseg _ x.property _ y.property hxy.le t ht
  have hv : v = ∑ j : Fin n, v j • (Pi.single j 1 : State n) := by
    ext i
    simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply]
  have hcoord {t} (ht : t ∈ Icc (0 : ℝ) 1) (i : Fin n) (hi : i ∈ S) (j : Fin n) :
      0 ≤ v j * fderiv ℝ f (z t) (Pi.single j 1) i := by
    rcases eq_or_ne i j with rfl | hij
    · simp [v, Pi.sub_apply, (hS i).mp hi]
    · exact mul_nonneg (sub_nonneg.mpr (hxy.le j)) (hc _ (hdom ht) _ _ hij)
  have expand (t : ℝ) (i : Fin n) :
      fderiv ℝ f (z t) v i = ∑ j, v j * fderiv ℝ f (z t) (Pi.single j 1) i := by
    conv_lhs => rw [hv]
    simp [Finset.sum_apply, Pi.smul_apply]
  have hpos {t} (ht : t ∈ Icc (0 : ℝ) 1) : 0 < ∑ i ∈ S, fderiv ℝ f (z t) v i := by
    simp_rw [expand]
    obtain ⟨i, hi, j, hj, hij⟩ := hir _ (hdom ht) S hne hproper
    apply Finset.sum_pos' (fun k hk => Finset.sum_nonneg fun l _ => hcoord ht k hk l)
    refine ⟨i, hi, Finset.sum_pos' (fun l _ => hcoord ht i hi l) ⟨j, Finset.mem_univ _, ?_⟩⟩
    exact mul_pos (sub_pos.mpr (lt_of_le_of_ne (hxy.le j) (fun h => hj ((hS j).mpr h)))) hij
  let g := fun t : ℝ => ∑ i ∈ S, f (z t) i
  have hd {t} (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt g (∑ i ∈ S, fderiv ℝ f (z t) v i) t := by
    have hz : HasDerivAt z v t := by
        simpa [z] using ((hasDerivAt_id' t).smul_const v).const_add x.val
    have hdf := ((hf _ (hdom ht)).contDiffAt (hD.mem_nhds (hdom ht))).differentiableAt one_ne_zero
    exact HasDerivAt.fun_sum fun i _ => hasDerivAt_pi.mp (hdf.hasFDerivAt.comp_hasDerivAt t hz) i
  obtain ⟨t, ht, hm⟩ := exists_deriv_eq_slope (f := g) zero_lt_one
    (fun t ht => (hd ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd (Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt)
  rw [(hd (Ioo_subset_Icc_self ht)).deriv] at hm
  have hsum := hpos (Ioo_subset_Icc_self ht)
  rw [hm] at hsum
  simp [g, z, v] at hsum
  by_contra! H
  exact hsum.not_ge (Finset.sum_le_sum fun i hi => H i ((hS i).mp hi))

private abbrev trajectory (F : Flow ℝ≥0 D) (x : D) (t : ℝ) := (F t.toNNReal x).val

private theorem trajectory_cont (x : D) : Continuous (trajectory F x) :=
  continuous_subtypeVal.comp (F.continuous continuous_real_toNNReal continuous_const)

private theorem no_meeting {f : State n → State n} (hD : IsOpen D) (hf : ContDiffOn ℝ 1 f D)
    (hs : ∀ x : D, Chemlib.Dynamics.IsGlobalForwardSolution f x.val (trajectory F x))
    {x y : D} (hne : x ≠ y) {t : ℝ} (ht : 0 < t) : trajectory F x t ≠ trajectory F y t := by
  intro he
  let B := {s : ℝ | 0 ≤ s ∧ trajectory F x s = trajectory F y s}
  have hcl : IsClosed B := isClosed_Ici.inter (isClosed_eq (trajectory_cont x) (trajectory_cont y))
  have hbd : BddBelow B := ⟨0, fun _ h => h.1⟩
  let a := sInf B
  have ha : a ∈ B := hcl.csInf_mem ⟨t, ht.le, he⟩ hbd
  have hapos : 0 < a := lt_of_le_of_ne ha.1 fun h => hne (Subtype.ext (by
    have H := ha.2
    rw [← h, (hs x).1.1, (hs y).1.1] at H
    exact H))
  have hza := (F a.toNNReal x).property
  obtain ⟨K, U, hU, hK⟩ := ((hf _ hza).contDiffAt (hD.mem_nhds hza)).exists_lipschitzOnWith
  have hxU := (trajectory_cont (F := F) x).tendsto a |>.eventually hU
  change U ∈ 𝓝 (trajectory F x a) at hU
  have hyU : ∀ᶠ s in 𝓝 a, trajectory F y s ∈ U := (trajectory_cont (F := F) y).tendsto
      a |>.eventually (ha.2 ▸ hU)
  have H := ODE_solution_unique_of_eventually (v := fun _ => f) (s := fun _ => U)
    (.of_forall fun _ => hK)
    (((lt_mem_nhds hapos).and hxU).mono fun s h => ⟨(hs x).2 s h.1, h.2⟩)
    (((lt_mem_nhds hapos).and hyU).mono fun s h => ⟨(hs y).2 s h.1, h.2⟩) ha.2
  obtain ⟨s, hsa, hpos, heq⟩ := ((frequently_lt_nhds a).and_eventually
    ((lt_mem_nhds hapos).and H)).exists
  exact hsa.not_ge (csInf_le hbd (show s ∈ B from ⟨hpos.le, heq⟩))

private theorem preserve_interior {f : State n → State n} (hD : IsOpen D) (hseg : PConvex D)
    (hf : ContDiffOn ℝ 1 f D) (hc : CooperativeOn f D) (hir : IrreducibleOn f D)
    (hs : ∀ x : D, Chemlib.Dynamics.IsGlobalForwardSolution f x.val (trajectory F x))
    {x y : D} (hxy : StrictlyBelow x.val y.val) (t : ℝ≥0) :
    StrictlyBelow (F t x).val (F t y).val := by
  classical
  by_contra h
  let B := {s : ℝ | 0 ≤ s ∧ ¬ StrictlyBelow (trajectory F x s) (trajectory F y s)}
  have ho : IsOpen {s : ℝ | StrictlyBelow (trajectory F x s) (trajectory F y s)} := by
    simp only [StrictlyBelow, ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt
      ((continuous_apply i).comp (trajectory_cont x)) ((continuous_apply i).comp
          (trajectory_cont y))
  have hcl : IsClosed B := isClosed_Ici.inter ho.isClosed_compl
  have hbd : BddBelow B := ⟨0, fun _ h => h.1⟩
  let a := sInf B
  have ha : a ∈ B := hcl.csInf_mem ⟨t, t.coe_nonneg, by simpa [trajectory] using h⟩ hbd
  have ha0 : 0 < a := lt_of_le_of_ne ha.1 fun he => by
    have H := ha.2
    rw [← he, (hs x).1.1, (hs y).1.1] at H
    exact H hxy
  have hleft : ∀ᶠ s in 𝓝[<] a, StrictlyBelow (trajectory F x s) (trajectory F y s) := by
    filter_upwards [Ico_mem_nhdsLT ha0] with s hs
    exact Classical.byContradiction fun hn => hs.2.not_ge (csInf_le hbd ⟨hs.1, hn⟩)
  have hle : trajectory F x a ≤ trajectory F y a := le_of_tendsto_of_tendsto
    (trajectory_cont x).continuousAt.continuousWithinAt
    (trajectory_cont y).continuousAt.continuousWithinAt (hleft.mono fun _ h i => (h i).le)
  have hne : x ≠ y := by
    rintro rfl
    exact ha.2 (fun i => False.elim ((hxy i).false))
  have hlt : F a.toNNReal x < F a.toNNReal y :=
    lt_of_le_of_ne hle (fun he => no_meeting hD hf hs hne ha0 (congrArg Subtype.val he))
  obtain ⟨i, hi, hrate⟩ := rate_gap hD hseg hf hc hir hlt ha.2
  let g := fun s => trajectory F y s i - trajectory F x s i
  have hd := (hasDerivAt_pi.mp ((hs y).2 a ha0) i).sub (hasDerivAt_pi.mp ((hs x).2 a ha0) i)
  have hzero : g a = 0 := sub_eq_zero.mpr hi.symm
  have lim := (hasDerivWithinAt_iff_tendsto_slope' (by simp : a ∉ Iio a)).mp
    (hd.hasDerivWithinAt (s := Iio a))
  have H : f (trajectory F y a) i - f (trajectory F x a) i ≤ 0 := by
    apply le_of_tendsto lim
    filter_upwards [hleft, self_mem_nhdsWithin] with s hs (hsa : s < a)
    change slope g a s ≤ 0
    rw [slope_def_field, hzero, sub_zero]
    exact div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hs i).le) (sub_nonpos.mpr hsa.le)
  exact (sub_pos.mpr hrate).not_ge H

private noncomputable def shift (x : D) (s : ℝ) : D := by
  classical
  exact if h : (fun i => x.val i + s) ∈ D then ⟨_, h⟩ else x

private theorem shift_val {x : D} {s : ℝ} (h : (fun i => x.val i + s) ∈ D) :
    (shift x s).val = fun i => x.val i + s := by simp [shift, h]

private theorem shift_mem (hD : IsOpen D) (x : D) :
    ∀ᶠ s in 𝓝 (0 : ℝ), (fun i => x.val i + s) ∈ D := by
  have H : Continuous (fun s : ℝ => fun i => x.val i + s) := by fun_prop
  simpa using (H.tendsto 0).eventually (hD.mem_nhds (by simp))

private theorem shift_lim (hD : IsOpen D) (x : D) : Tendsto (shift x) (𝓝 0) (𝓝 x) := by
  rw [tendsto_subtype_rng]
  have H : Continuous (fun s : ℝ => fun i => x.val i + s) := by fun_prop
  apply Tendsto.congr' ((shift_mem hD x).mono fun _ h => (shift_val h).symm)
  simpa using H.tendsto 0

/-- Irreducible cooperative C¹ fields on open p-convex domains generate strongly
monotone solution semiflows. At first contact, a positive entry across the cut of
touching coordinates forces one touching rate to point strictly into the cone. -/
theorem stronglyMonotone_of_irreducible (hD : IsOpen D) (hseg : PConvex D)
    {f : State n → State n} (hf : ContDiffOn ℝ 1 f D)
    (hc : CooperativeOn f D) (hir : IrreducibleOn f D)
    (hs : ∀ x : D, Chemlib.Dynamics.IsGlobalForwardSolution f x.val (fun t : ℝ =>
        (F t.toNNReal x).val)) :
    StronglyMonotone F := by
  have hm (t : ℝ≥0) : Monotone (F t) := by
    intro x y hxy
    have hlim := ((F.continuous_toFun t).tendsto y).comp ((shift_lim hD y).mono_left
        (nhdsWithin_le_nhds (s := Ioi 0)))
    apply ge_of_tendsto hlim
    filter_upwards [(shift_mem hD y).filter_mono (nhdsWithin_le_nhds (s := Ioi 0)),
      self_mem_nhdsWithin] with s hsD (hs' : 0 < s)
    have H : StrictlyBelow x.val (shift y s).val := fun i => by
      rw [shift_val hsD]
      exact (hxy i).trans_lt (lt_add_of_pos_right _ hs')
    exact fun i => (preserve_interior hD hseg hf hc hir hs H t i).le
  intro x y hxy t ht
  by_contra h
  have hne : F t x ≠ F t y := by
    intro he
    apply no_meeting hD hf hs hxy.ne (t := (t : ℝ)) ht
    simpa [trajectory] using congrArg Subtype.val he
  obtain ⟨i, hi, hrate⟩ := rate_gap hD hseg hf hc hir (lt_of_le_of_ne (hm t hxy.le) hne) h
  let g := fun s : ℝ => trajectory F y s i - trajectory F x s i
  have hg : IsLocalMin g (t : ℝ) := by
    apply Filter.Eventually.of_forall
    intro s
    change g (t : ℝ) ≤ g s
    have hz : g (t : ℝ) = 0 := by simpa [g, trajectory] using sub_eq_zero.mpr hi.symm
    rw [hz]
    exact sub_nonneg.mpr (hm s.toNNReal hxy.le i)
  have hd := (hasDerivAt_pi.mp ((hs y).2 t ht) i).sub (hasDerivAt_pi.mp ((hs x).2 t ht) i)
  have hz := hg.hasDerivAt_eq_zero hd
  exact (sub_pos.mpr hrate).ne' (by simpa [trajectory] using hz)

/-- Hirsch's almost-everywhere theorem stated directly for solutions of cooperative ODEs. -/
theorem hirsch_generic_convergence (hD : IsOpen D) (hseg : PConvex D)
    {f : State n → State n} (hf : ContDiffOn ℝ 1 f D)
    (hc : CooperativeOn f D) (hir : IrreducibleOn f D)
    (hs : ∀ x : D, Chemlib.Dynamics.IsGlobalForwardSolution f x.val (fun t : ℝ =>
        (F t.toNNReal x).val))
    (hcomp : ∀ x, PrecompactOrbit F x) :
    volume (Subtype.val '' {x | ¬ Quasiconvergent F x}) = 0 :=
  exceptional_volume_zero hD.measurableSet (stronglyMonotone_of_irreducible hD hseg
      hf hc hir hs) hcomp

private theorem field_zero_of_fixed {f : State n → State n}
    (hs : ∀ x : D, Chemlib.Dynamics.IsGlobalForwardSolution f x.val (fun t : ℝ =>
        (F t.toNNReal x).val))
    {p : D} (hp : Equilibrium F p) : f p.val = 0 := by
  have he (t : ℝ) : (F t.toNNReal p).val = p.val := congrArg Subtype.val (hp _)
  have hd := (hs p).2 1 zero_lt_one
  simp only [he] at hd
  exact hd.unique (hasDerivAt_const _ _)

/-- Outside a Lebesgue-null subset, the ODE solution eventually lies in every
neighborhood of the zeros of its vector field. -/
theorem hirsch_approaches_equilibria (hD : IsOpen D) (hseg : PConvex D)
    {f : State n → State n} (hf : ContDiffOn ℝ 1 f D)
    (hc : CooperativeOn f D) (hir : IrreducibleOn f D)
    (hs : ∀ x : D, Chemlib.Dynamics.IsGlobalForwardSolution f x.val (fun t : ℝ =>
        (F t.toNNReal x).val))
    (hcomp : ∀ x, PrecompactOrbit F x) :
    volume (Subtype.val '' {x : D | ¬ Tendsto (fun t => F t x) atTop (𝓝ˢ {p : D | f p.val =
        0})}) = 0 := by
  apply measure_mono_null (image_mono ?_) (hirsch_generic_convergence hD hseg hf hc hir hs hcomp)
  intro x hbad hq
  apply hbad
  exact (hcomp x).tendsto_nhdsSet_of_mapClusterPt
    (.of_forall fun t => subset_closure (mem_range_self t)) fun _ _ h =>
      field_zero_of_fixed hs (hq ((mem_omegaLimit_singleton_iff_mapClusterPt ..).mpr h))

/-- Dense-open convergence for irreducible cooperative ODEs with a totally disconnected
zero set. Both equilibrium and trajectory convergence are stated in terms of the ODE. -/
theorem hirsch_dense_open_convergence (hD : IsOpen D) (hseg : PConvex D)
    {f : State n → State n} (hf : ContDiffOn ℝ 1 f D)
    (hc : CooperativeOn f D) (hir : IrreducibleOn f D)
    (hs : ∀ x : D, Chemlib.Dynamics.IsGlobalForwardSolution f x.val (fun t : ℝ =>
        (F t.toNNReal x).val))
    (hcomp : ∀ x, PrecompactOrbit F x) (hE : IsTotallyDisconnected {p : D | f p.val = 0}) :
    ∃ U : Set D, IsOpen U ∧ Dense U ∧
      ∀ x ∈ U, ∃ p : D, f p.val = 0 ∧ Tendsto (fun t => F t x) atTop (𝓝 p) := by
  have hF := stronglyMonotone_of_irreducible hD hseg hf hc hir hs
  have hd := dense_interior_convergent hD hF hcomp (fun s h =>
    hE s (fun _ hp => field_zero_of_fixed hs (h hp)))
  refine ⟨_, isOpen_interior, hd, ?_⟩
  intro x hx
  obtain ⟨p, hp, hlim⟩ := (interior_subset hx : Convergent F x)
  exact ⟨p, field_zero_of_fixed hs hp, hlim⟩

/-! ## Two-compartment exchange -/

/-- The two-compartment exchange field, with equations x' = y - x and y' = x - y. -/
def exchangeField (x : State 2) (i : Fin 2) : ℝ := x 0 + x 1 - 2 * x i

private noncomputable def mean (x : State 2) : ℝ := (x 0 + x 1) / 2

private noncomputable def exchange (t : ℝ) (x : State 2) (i : Fin 2) : ℝ :=
  mean x + (x i - mean x) * Real.exp (-(2 * t))

private theorem exchange_mean (t : ℝ) (x : State 2) : mean (exchange t x) = mean x := by
  unfold mean exchange mean
  ring

/-- The explicit continuous semiflow on the whole plane for the exchange field. -/
@[no_expose] noncomputable def exchangeFlow : Flow ℝ≥0 (univ : Set (State 2)) where
  toFun t x := ⟨exchange t x.val, mem_univ _⟩
  cont' := by
    apply Continuous.subtype_mk
    change Continuous (fun z : ℝ≥0 × (univ : Set (State 2)) => exchange z.1 z.2.val)
    apply continuous_pi
    intro i
    have hv (j : Fin 2) : Continuous (fun z : ℝ≥0 × (univ : Set (State 2)) => z.2.val j) :=
      (continuous_apply j).comp (continuous_subtypeVal.comp continuous_snd)
    unfold exchange mean
    fun_prop
  map_zero' x := by ext i; simp [exchange]
  map_add' s t x := by
    apply Subtype.ext
    ext i
    change exchange (s + t : ℝ≥0) x.val i = exchange s (exchange t x.val) i
    rw [exchange, exchange, exchange_mean, exchange, NNReal.coe_add, mul_add, neg_add, Real.exp_add]
    ring

private theorem exchange_deriv (x : State 2) (t : ℝ) :
    HasDerivAt (fun s => exchange s x) (exchangeField (exchange t x)) t := by
  apply hasDerivAt_pi.mpr
  intro i
  have hd := ((((hasDerivAt_id' t).const_mul 2).neg.exp).const_mul (x i -
      mean x)).const_add (mean x)
  convert hd using 1 <;> first
    | rfl
    | unfold exchangeField exchange mean; simp only [Pi.neg_apply]; ring

/-- All forward exchange trajectories solve the ODE, including the right derivative at zero. -/
theorem exchange_solution (x : (univ : Set (State 2))) :
    Chemlib.Dynamics.IsGlobalForwardSolution exchangeField x.val (fun t : ℝ =>
        (exchangeFlow t.toNNReal x).val) := by
  apply (Chemlib.Dynamics.isGlobalForwardSolution_iff_ici _ _ _).mpr
  constructor
  · ext i
    simp [exchangeFlow]
  · intro t ht
    have he (s : ℝ) (hs : 0 ≤ s) : (exchangeFlow s.toNNReal x).val = exchange s x.val := by
      change exchange s.toNNReal.toReal x.val = _
      rw [Real.coe_toNNReal _ hs]
    change HasDerivWithinAt _ (exchangeField (exchangeFlow t.toNNReal x).val) _ _
    rw [he t ht]
    exact (exchange_deriv x.val t).hasDerivWithinAt.congr he (he t ht)

private theorem exchange_jac (z : State 2) (i j : Fin 2) (h : i ≠ j) :
    fderiv ℝ exchangeField z (Pi.single j 1) i = 1 := by
  let P := fun k : Fin 2 => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) k
  have hd : HasFDerivAt exchangeField
      (ContinuousLinearMap.pi (fun k => P 0 + P 1 - (2 : ℝ) • P k)) z := by
    apply hasFDerivAt_pi.mpr
    intro k
    exact ((P 0).hasFDerivAt.add (P 1).hasFDerivAt).sub ((P k).hasFDerivAt.const_smul (2 : ℝ))
  rw [hd.fderiv]
  fin_cases i <;> fin_cases j <;> simp_all [P]

/-- Both off-diagonal Jacobian entries equal one, so the exchange graph is irreducible. -/
theorem exchange_irreducible : IrreducibleOn exchangeField univ := by
  intro z _ S hS hproper
  obtain ⟨i, hi⟩ := hS
  obtain ⟨j, _, hj⟩ := Finset.not_subset.mp (show ¬ Finset.univ ⊆ S from
    fun h => hproper (Finset.Subset.antisymm (Finset.subset_univ _) h))
  exact ⟨i, hi, j, hj, by rw [exchange_jac z i j (fun he => hj (he ▸ hi))]; norm_num⟩

/-- The exchange model instantiates the irreducible Kamke-to-strong-monotonicity theorem. -/
theorem exchange_strongly_monotone : StronglyMonotone exchangeFlow := by
  apply stronglyMonotone_of_irreducible isOpen_univ (fun _ _ _ _ _ _ _ => mem_univ _)
    (f := exchangeField) _ _ exchange_irreducible exchange_solution
  · apply ContDiff.contDiffOn
    unfold exchangeField
    fun_prop
  · intro z _ i j h
    rw [exchange_jac z i j h]
    norm_num

/-- The equilibrium selected by the exchange dynamics has both coordinates equal to the initial
mean. -/
theorem exchange_converges (x : (univ : Set (State 2))) :
    Tendsto (fun t => (exchangeFlow t x).val) atTop (𝓝 (fun _ : Fin 2 =>
        (x.val 0 + x.val 1) / 2)) := by
  have ht : Tendsto (fun t : ℝ≥0 => 2 * (t : ℝ)) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos (by norm_num : (0 : ℝ) < 2)).mpr
      (NNReal.tendsto_coe_atTop.mpr tendsto_id)
  have he := Real.tendsto_exp_neg_atTop_nhds_zero.comp ht
  exact tendsto_pi_nhds.mpr fun i => by
    simpa [exchangeFlow, exchange, mean] using
      ((he.const_mul (x.val i - mean x)).const_add (mean x))

end FormalChem.Dynamics.GenericConvergence
