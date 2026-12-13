import FormalChem.Dynamics.KamkeComparison
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Order and convergence in cooperative semiflows

Time is nonnegative real time. The state space may be a region of a finite coordinate
space, with its relative topology. Compactness of an orbit closure is taken in that region.

References: M. W. Hirsch, *Systems of differential equations that are competitive or
cooperative II* (1985); M. W. Hirsch and H. L. Smith, *Monotone dynamical systems*, §1.
-/

namespace FormalChem.Dynamics.GenericConvergence

open KamkeComparison Set Filter
open scoped Topology NNReal

variable {n : ℕ} {D : Set (State n)}

/-- Strict order in the product partial order requires a strict gap in at least one coordinate. -/
theorem ordered_iff {x y : D} : x < y ↔ x.val ≤ y.val ∧ x ≠ y :=
  lt_iff_le_and_ne

/-- Positive time takes distinct comparable states into the interior coordinate order. -/
def StronglyMonotone (F : Flow ℝ≥0 D) : Prop :=
  ∀ ⦃x y : D⦄, x < y → ∀ ⦃t : ℝ≥0⦄, 0 < t → StrictlyBelow (F t x).val (F t y).val

/-- Kamke comparison supplies the weak order directly from cooperative Jacobians. -/
theorem cooperative_solution_map_monotone {f : State n → State n}
    (hf : ContDiff ℝ 1 f) (hJ : OffDiagonalNonnegative f)
    {F : Flow ℝ≥0 D} (hsol : ∀ x : D, ∀ T : ℝ≥0,
      Chemlib.Dynamics.IsForwardSolutionSegment f x.val (fun t : ℝ => (F t.toNNReal x).val) T) (t : ℝ≥0) :
    Monotone (F t) := by
  intro x y hxy
  simpa using solutions_ordered_of_offDiagonal hf hJ (hsol x t) (hsol y t) hxy
    (t : ℝ) ⟨t.coe_nonneg, le_rfl⟩

variable {F : Flow ℝ≥0 D}

theorem StronglyMonotone.monotone (hF : StronglyMonotone F) (t : ℝ≥0) : Monotone (F t) := by
  rcases eq_or_ne t 0 with rfl | ht
  · simpa using (monotone_id : Monotone (id : D → D))
  intro x y hxy
  rcases eq_or_lt_of_le hxy with rfl | h
  · exact le_rfl
  exact fun i => (hF h (pos_iff_ne_zero.mpr ht) i).le

/-- Accumulation points at arbitrarily late times. -/
def omega (F : Flow ℝ≥0 D) (x : D) : Set D := omegaLimit atTop F {x}

/-- A state fixed by the entire semiflow. -/
def Equilibrium (F : Flow ℝ≥0 D) (p : D) : Prop := ∀ t, F t p = p

/-- Every accumulation point of the forward trajectory is stationary. -/
def Quasiconvergent (F : Flow ℝ≥0 D) (x : D) : Prop := omega F x ⊆ {p | Equilibrium F p}

/-- A trajectory converging to an individual equilibrium. -/
def Convergent (F : Flow ℝ≥0 D) (x : D) : Prop :=
  ∃ p, Equilibrium F p ∧ Tendsto (fun t => F t x) atTop (𝓝 p)

/-! ## Non-ordering and ordered orbit samples -/

private theorem mem_omega {x p : D} : p ∈ omega F x ↔ MapClusterPt p atTop (fun t => F t x) :=
  mem_omegaLimit_singleton_iff_mapClusterPt ..

private theorem invariant_omega (x : D) : IsInvariant F (omega F x) :=
  F.isInvariant_omegaLimit atTop {x} fun _ => tendsto_atTop_atTop.mpr fun b =>
    ⟨b, fun _ hs => hs.trans le_add_self⟩

private theorem strong_open : IsOpen {z : D × D | StrictlyBelow z.1.val z.2.val} := by
  simp only [StrictlyBelow, ofPred_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_lt
    ((continuous_apply i).comp (continuous_subtype_val.comp continuous_fst))
    ((continuous_apply i).comp (continuous_subtype_val.comp continuous_snd))

private theorem strong_eventually {α : Type*} {l : Filter α} {u v : α → D} {a b : D}
    (hu : Tendsto u l (𝓝 a)) (hv : Tendsto v l (𝓝 b)) (hab : StrictlyBelow a.val b.val) :
    ∀ᶠ k in l, StrictlyBelow (u k).val (v k).val :=
  (hu.prodMk_nhds hv).eventually (strong_open.mem_nhds hab)

/-- Sums of elements of a nondegenerate interval of positive lengths cover a whole tail. -/
private theorem multiples_cover_tail {a b : ℝ≥0} (ha : 0 < a) (hab : a < b) :
    ∀ᶠ t in (atTop : Filter ℝ≥0), ∃ k : ℕ, ∃ u ∈ Ico a b, t = k * u := by
  obtain ⟨N, hN⟩ := exists_nat_gt ((a : ℝ) / ((b : ℝ) - a))
  have hd : 0 < (b : ℝ) - a := sub_pos.mpr hab
  have hlarge := (div_lt_iff₀ hd).mp hN
  filter_upwards [eventually_ge_atTop (((N + 1 : ℕ) : ℝ≥0) * a)] with t ht
  let k := ⌊t / a⌋₊
  have hk : N + 1 ≤ k := Nat.le_floor ((le_div_iff₀ ha).mpr ht)
  have hk' : 0 < (k : ℝ≥0) := by exact_mod_cast (show 0 < k by omega)
  have hlo : k * a ≤ t := (le_div_iff₀ ha).mp (Nat.floor_le zero_le)
  have hhi : t < (k + 1 : ℝ≥0) * a := (div_lt_iff₀ ha).mp (Nat.lt_floor_add_one _)
  refine ⟨k, t / k, ⟨(le_div_iff₀ hk').mpr (by simpa only [mul_comm a] using hlo), (div_lt_iff₀ hk').mpr ?_⟩,
    (mul_div_cancel₀ _ hk'.ne').symm⟩
  apply hhi.trans_le
  change ((k : ℝ) + 1) * a ≤ (b : ℝ) * k
  have hkn : (N : ℝ) ≤ k := by exact_mod_cast (show N ≤ k by omega)
  nlinarith [mul_le_mul_of_nonneg_right hkn hd.le]

variable {X : Type*} [TopologicalSpace X] {G : Flow ℝ≥0 X}

/-- A whole interval of admissible forward steps gives comparison with every sufficiently
late point, including times between successive samples of a single arithmetic progression. -/
private theorem eventual_steps {r : X → X → Prop}
    (hrefl : ∀ x, r x x) (htrans : ∀ {x y z}, r x y → r y z → r x z)
    (hmono : ∀ t x y, r x y → r (G t x) (G t y)) {x : X}
    {a b : ℝ≥0} (ha : 0 < a) (hab : a < b) (h : ∀ u ∈ Ico a b, r x (G u x)) :
    ∀ᶠ t in atTop, r x (G t x) := by
  filter_upwards [multiples_cover_tail ha hab] with t ⟨k, u, hu, he⟩
  subst t
  induction k with
  | zero => simpa using hrefl x
  | succ k ih =>
    rw [Nat.cast_succ, add_mul, one_mul, G.map_add]
    exact htrans ih (hmono _ _ _ (h _ hu))

private theorem omega_rel_of_steps {r : X → X → Prop}
    (hc : IsClosed {z : X × X | r z.1 z.2})
    (hm : ∀ t x y, r x y → r (G t x) (G t y)) {x : X} {a : ℝ≥0}
    (h : ∀ᶠ t in atTop, r (G a x) (G t (G a x))) {p q : X}
    (hp : MapClusterPt p atTop (fun t => G t x)) (hq : MapClusterPt q atTop (fun t => G t x)) :
    r p q := by
  obtain ⟨T, hT⟩ := eventually_atTop.mp h
  have aux (s : ℝ≥0) (hs : a ≤ s) : r (G s x) q := by
    have hc' : IsClosed {v | r (G s x) v} :=
      hc.preimage (continuous_const.prodMk continuous_id)
    apply hc'.mem_of_mapClusterPt hq
    filter_upwards [eventually_ge_atTop (s + T)] with t ht
    have hv := hm (s - a) _ _ (hT (t - s) (by exact le_tsub_of_add_le_left ht))
    simpa only [← G.map_add, ← add_assoc, add_right_comm (s - a) (t - s) a,
      tsub_add_cancel_of_le hs, add_tsub_cancel_of_le (le_self_add.trans ht)] using hv
  have hc' : IsClosed {v | r v q} := hc.preimage (continuous_id.prodMk continuous_const)
  exact hc'.mem_of_mapClusterPt hp ((eventually_ge_atTop a).mono aux)

private theorem omega_le_of_rise (hF : StronglyMonotone F) {x p q : D} {a b : ℝ≥0}
    (hab : a < b) (hr : StrictlyBelow (F a x).val (F b x).val)
    (hp : p ∈ omega F x) (hq : q ∈ omega F x) : p ≤ q := by
  let d := b - a
  have hd : 0 < d := tsub_pos_of_lt hab
  have he : F d (F a x) = F b x := by rw [← F.map_add, tsub_add_cancel_of_le hab.le]
  have hcont : Continuous (fun t : ℝ≥0 => F t (F a x)) := F.continuous continuous_id continuous_const
  have hnear := strong_eventually (tendsto_const_nhds (x := F a x)) (hcont.tendsto d) (he ▸ hr)
  obtain ⟨e, hde, hI⟩ := exists_Ico_subset_of_mem_nhds hnear (exists_gt d)
  have hm := fun t (u v : D) (h : u ≤ v) => hF.monotone t h
  exact omega_rel_of_steps (G := F) (r := (· ≤ ·)) isClosed_le_prod hm
    (eventual_steps (G := F) le_refl le_trans hm hd hde fun s hs i => (hI hs i).le)
    (mem_omega.mp hp) (mem_omega.mp hq)

private theorem omega_visit {x p : D} (hp : p ∈ omega F x) {U : Set D} (hU : U ∈ 𝓝 p)
    (T : ℝ≥0) : ∃ t > T, F t x ∈ U :=
  ((mapClusterPt_iff_frequently.mp (mem_omega.mp hp) U hU).and_eventually
    (eventually_gt_atTop T)).exists.imp fun _ h => h.symm

/-- No omega-limit set contains two distinct comparable states. No compactness is needed. -/
theorem omega_unordered (hF : StronglyMonotone F) {x p q : D}
    (hp : p ∈ omega F x) (hq : q ∈ omega F x) : ¬ p < q := by
  intro h
  have hs := hF h (show (0 : ℝ≥0) < 1 by norm_num)
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.mp
    (strong_open.mem_nhds (x := (F 1 p, F 1 q)) hs)
  obtain ⟨a, _, ha⟩ := omega_visit (invariant_omega x 1 hp) hU 0
  obtain ⟨b, hab, hb⟩ := omega_visit (invariant_omega x 1 hq) hV a
  exact h.not_ge (omega_le_of_rise hF hab (hUV (mk_mem_prod ha hb)) hq hp)

/-- The coordinatewise strict version of non-ordering in positive dimension. -/
theorem omega_not_strongly_ordered [NeZero n] (hF : StronglyMonotone F) {x p q : D}
    (hp : p ∈ omega F x) (hq : q ∈ omega F x) : ¬ StrictlyBelow p.val q.val := by
  intro h
  apply omega_unordered hF hp hq
  exact lt_of_le_not_ge (fun i => (h i).le) fun h' => (h 0).not_ge (h' 0)

/-- Every point on a periodic orbit is an accumulation point of that orbit. -/
theorem periodic_mem_omega {x : D} {T : ℝ≥0} (hT : 0 < T) (hx : F T x = x) (s : ℝ≥0) :
    F s x ∈ omega F x := by
  suffices h : x ∈ omega F x from invariant_omega x s h
  have hiter (k : ℕ) : F (k * T) x = x := by
    induction k with
    | zero => simp
    | succ k ih => simp [Nat.cast_succ, add_mul, F.map_add, hx, ih]
  have hlim : Tendsto (fun k : ℕ => F (k * T) x) atTop (𝓝 x) := by
    simpa only [hiter] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => x) atTop (𝓝 x))
  exact mem_omega.mpr (MapClusterPt.of_comp
    ((tendsto_mul_const_atTop_of_pos hT).mpr tendsto_natCast_atTop_atTop)
    hlim.mapClusterPt)

/-- Distinct points on a periodic orbit are incomparable. -/
theorem periodic_orbit_unordered (hF : StronglyMonotone F) {x : D} {T : ℝ≥0}
    (hT : 0 < T) (hx : F T x = x) (s t : ℝ≥0) : ¬ F s x < F t x :=
  omega_unordered hF (periodic_mem_omega hT hx s) (periodic_mem_omega hT hx t)

/-- Compactness relative to the phase space, including the closure of the forward orbit. -/
def PrecompactOrbit (F : Flow ℝ≥0 D) (x : D) : Prop :=
  IsCompact (closure (range (fun t => F t x)))

private theorem in_closure_orbit (x : D) {l : Filter ℝ≥0} :
    ∀ᶠ t in l, F t x ∈ closure (range (fun t => F t x)) :=
  .of_forall fun t => subset_closure (mem_range_self t)

private theorem omega_subset_orbitClosure (x : D) : omega F x ⊆ closure (range (fun t => F t x)) :=
  fun _ h => isClosed_closure.mem_of_mapClusterPt (mem_omega.mp h) (in_closure_orbit x)

private theorem compact_omega {x : D} (hx : PrecompactOrbit F x) : IsCompact (omega F x) :=
  hx.of_isClosed_subset (isClosed_omegaLimit ..) (omega_subset_orbitClosure x)

private theorem omega_nonempty {x : D} (hx : PrecompactOrbit F x) : (omega F x).Nonempty := by
  obtain ⟨p, _, hp⟩ := hx.exists_mapClusterPt (f := (atTop : Filter ℝ≥0))
    (u := fun t => F t x) (le_principal_iff.mpr (in_closure_orbit x))
  exact ⟨p, mem_omega.mpr hp⟩

private theorem converge_of_subsingleton {x : D} (hx : PrecompactOrbit F x)
    (hs : (omega F x).Subsingleton) :
    ∃ p, Equilibrium F p ∧ Tendsto (fun t => F t x) atTop (𝓝 p) := by
  obtain ⟨p, hp⟩ := omega_nonempty hx
  exact ⟨p, fun s => hs (invariant_omega x s hp) hp,
    hx.tendsto_nhds_of_unique_mapClusterPt (in_closure_orbit x)
      fun _ _ h => hs (mem_omega.mpr h) hp⟩

/-- Strict comparability at two positive-time-separated samples implies convergence
of the entire precompact orbit. Equality of the samples allows a periodic orbit. -/
theorem converge_of_ordered_samples (hF : StronglyMonotone F) {x : D} (hx : PrecompactOrbit F x)
    {a b : ℝ≥0} (hab : a < b) (h : F a x < F b x ∨ F b x < F a x) :
    ∃ p, Equilibrium F p ∧ Tendsto (fun t => F t x) atTop (𝓝 p) := by
  apply converge_of_subsingleton hx
  suffices H : ∀ p ∈ omega F x, ∀ q ∈ omega F x, p ≤ q from
    fun _ hp _ hq => (H _ hp _ hq).antisymm (H _ hq _ hp)
  rcases h with hr | hf
  · have hs := hF hr (show (0 : ℝ≥0) < 1 from zero_lt_one)
    simp only [← F.map_add] at hs
    exact fun _ hp _ hq => omega_le_of_rise hF (show 1 + a < 1 + b by gcongr) hs hp hq
  · let d := b - a
    let z := F (1 + a) x
    have he : F d z = F 1 (F b x) := by
      rw [← F.map_add, ← F.map_add, add_left_comm, tsub_add_cancel_of_le hab.le]
    have hs : StrictlyBelow (F d z).val z.val := by
      rw [he]
      simpa only [z, F.map_add] using hF hf (show (0 : ℝ≥0) < 1 from zero_lt_one)
    have hc : Continuous (fun t : ℝ≥0 => F t z) := F.continuous continuous_id continuous_const
    have hn := strong_eventually (hc.tendsto d) (tendsto_const_nhds (x := z)) hs
    obtain ⟨e, hde, hI⟩ := exists_Ico_subset_of_mem_nhds hn (exists_gt d)
    have hm := fun t (u v : D) (h : v ≤ u) => hF.monotone t h
    have hc' : IsClosed {uv : D × D | uv.2 ≤ uv.1} := isClosed_le continuous_snd continuous_fst
    exact fun _ hp _ hq => omega_rel_of_steps (G := F) (r := (· ≥ ·)) hc' hm
      (eventual_steps (G := F) (r := (· ≥ ·)) le_refl (fun h₁ h₂ => h₂.trans h₁) hm
        (tsub_pos_of_lt hab) hde fun s hs i => (hI hs i).le) (mem_omega.mp hq) (mem_omega.mp hp)

/-- An upward return makes the states sampled at multiples of the return time monotone. -/
theorem monotone_samples (hF : StronglyMonotone F) {x : D} {T : ℝ≥0} (h : x ≤ F T x) :
    Monotone (fun j : ℕ => F (j * T) x) := by
  apply monotone_nat_of_le_succ
  intro j
  simpa only [Nat.cast_succ, add_mul, one_mul, F.map_add] using hF.monotone (j * T) h

/-- A downward return gives the corresponding decreasing sequence. -/
theorem antitone_samples (hF : StronglyMonotone F) {x : D} {T : ℝ≥0} (h : F T x ≤ x) :
    Antitone (fun j : ℕ => F (j * T) x) := by
  apply antitone_nat_of_succ_le
  intro j
  simpa only [Nat.cast_succ, add_mul, one_mul, F.map_add] using hF.monotone (j * T) h

/-- A weakly ordered return on a precompact orbit gives either a periodic return or
convergence to an equilibrium. The two possibilities can coincide for a fixed point. -/
theorem periodic_or_convergent_of_ordered_return (hF : StronglyMonotone F) {x : D}
    (hx : PrecompactOrbit F x) {T : ℝ≥0} (hT : 0 < T) (h : x ≤ F T x ∨ F T x ≤ x) :
    F T x = x ∨ Convergent F x := by
  by_cases he : F T x = x
  · exact Or.inl he
  right
  apply converge_of_ordered_samples hF hx hT
  rw [F.map_zero_apply]
  exact h.imp (fun h => lt_of_le_of_ne h (Ne.symm he)) (fun h => lt_of_le_of_ne h he)

/-! ## Simultaneous limits and separation -/

private theorem orbit_in_omega {x a : D} (ha : a ∈ omega F x) :
    closure (range (fun t => F t a)) ⊆ omega F x :=
  closure_minimal (range_subset_iff.mpr fun t => invariant_omega x t ha) (isClosed_omegaLimit ..)

private theorem suborbit_compact {x a : D} (hx : PrecompactOrbit F x) (ha : a ∈ omega F x) :
    PrecompactOrbit F a :=
  (compact_omega hx).of_isClosed_subset isClosed_closure (orbit_in_omega ha)

private theorem compare_lag (hF : StronglyMonotone F) {x y : D} {s k : ℝ≥0}
    (h : F s (F k x) ≤ F k y) : ∀ᶠ t in atTop, F s (F t x) ≤ F t y := by
  filter_upwards [eventually_ge_atTop k] with t ht
  have H := hF.monotone (t - k) h
  simpa only [← F.map_add, ← add_assoc, add_right_comm (t - k) s k,
    tsub_add_cancel_of_le ht, add_comm t s] using H

private theorem lag_limit (hF : StronglyMonotone F) {x y a b : D} {u : ℕ → ℝ≥0}
    (hu : Tendsto u atTop atTop)
    (ha : Tendsto (fun k => F (u k) x) atTop (𝓝 a))
    (hb : Tendsto (fun k => F (u k) y) atTop (𝓝 b)) {s k : ℝ≥0}
    (h : F s (F k x) ≤ F k y) : F s a ≤ b :=
  le_of_tendsto_of_tendsto (((F.continuous_toFun s).tendsto a).comp ha) hb
    (hu.eventually (compare_lag hF h))

private theorem fixed_of_small_times {p : D} {d : ℝ≥0} (hd : 0 < d)
    (h : ∀ s < d, F s p = p) : Equilibrium F p := by
  intro t
  obtain ⟨k, hk⟩ := exists_nat_gt (t / d)
  have hk' : 0 < (k : ℝ≥0) := zero_le.trans_lt hk
  let s := t / k
  have hs : s < d := (div_lt_iff₀ hk').mpr (by simpa only [mul_comm d] using (div_lt_iff₀ hd).mp hk)
  have hi (j : ℕ) : F (j * s) p = p := by
    induction j with
    | zero => simp
    | succ j ih => simp [Nat.cast_succ, add_mul, F.map_add, h s hs, ih]
  simpa only [s, mul_div_cancel₀ _ hk'.ne'] using hi k

/-- Simultaneous convergence of two strictly ordered starting states to the same point
forces that point to be an equilibrium. -/
theorem common_limit_equilibrium (hF : StronglyMonotone F) {x y p : D} (hxy : x < y)
    {u : ℕ → ℝ≥0} (hu : Tendsto u atTop atTop)
    (hx : Tendsto (fun k => F (u k) x) atTop (𝓝 p))
    (hy : Tendsto (fun k => F (u k) y) atTop (𝓝 p)) : Equilibrium F p := by
  have hp := mem_omega.mpr (MapClusterPt.of_comp hu hx.mapClusterPt)
  have hc : Continuous (fun s : ℝ≥0 => F s (F 1 x)) := F.continuous continuous_id continuous_const
  have h0 : StrictlyBelow (F 0 (F 1 x)).val (F 1 y).val := by simpa using hF hxy zero_lt_one
  have H := strong_eventually (hc.tendsto 0) (tendsto_const_nhds (x := F 1 y)) h0
  obtain ⟨d, hd, hI⟩ := exists_Ico_subset_of_mem_nhds H (exists_gt 0)
  apply fixed_of_small_times hd
  intro s hs
  have hp' := invariant_omega x s hp
  have hl := lag_limit hF hu hx hy (s := s) (k := 1) (fun i => (hI ⟨zero_le, hs⟩ i).le)
  exact hl.eq_of_not_lt (omega_unordered hF hp' hp)

private theorem orbit_below_colimit (hF : StronglyMonotone F) {x y a b : D} {u : ℕ → ℝ≥0}
    (hu : Tendsto u atTop atTop) (ha : Tendsto (fun k => F (u k) x) atTop (𝓝 a))
    (hb : Tendsto (fun k => F (u k) y) atTop (𝓝 b)) (hab : a < b) :
    ∀ s, F s a ≤ b := by
  have ha' : a ∈ omega F x := mem_omega.mpr (MapClusterPt.of_comp hu ha.mapClusterPt)
  let W := {s : ℝ≥0 | F s a ≤ b}
  have hc : Continuous (fun s : ℝ≥0 => F s a) := F.continuous continuous_id continuous_const
  have hclosed : IsClosed W := isClosed_le hc continuous_const
  have hopen : IsOpen W := by
    apply isOpen_iff_mem_nhds.mpr
    intro s (hs : F s a ≤ b)
    have hne : F s a ≠ b := fun he =>
      omega_unordered hF ha' (he ▸ invariant_omega x s ha') hab
    have H := hF (lt_of_le_of_ne hs hne) (show (0 : ℝ≥0) < 1 from zero_lt_one)
    have hx' := ((F.continuous_toFun 1).tendsto _).comp (((F.continuous_toFun s).tendsto _).comp ha)
    have hy' := ((F.continuous_toFun 1).tendsto _).comp hb
    obtain ⟨j, hj⟩ := (strong_eventually hx' hy' H).exists
    have hj' : StrictlyBelow (F s (F (1 + u j) x)).val (F (1 + u j) y).val := by
      simpa only [Function.comp_apply, ← F.map_add, ← add_assoc, add_comm s 1] using hj
    have hc' : Continuous (fun r : ℝ≥0 => F r (F (1 + u j) x)) :=
      F.continuous continuous_id continuous_const
    filter_upwards [strong_eventually (hc'.tendsto s) tendsto_const_nhds hj'] with r hr
    exact lag_limit hF hu ha hb (fun i => (hr i).le)
  have hzero : 0 ∈ W := by simpa [W] using hab.le
  have hall := (isClopen_iff.mp ⟨hclosed, hopen⟩).resolve_left (Set.Nonempty.ne_empty ⟨0, hzero⟩)
  exact fun s => show s ∈ W from hall.symm ▸ mem_univ s

private theorem absorb {x y a : D} (ha : a ∈ omega F x) (hy : PrecompactOrbit F y)
    {r : D → D → Prop} (hc : IsClosed {z : D × D | r z.1 z.2})
    (hm : ∀ t p q, r p q → r (F t p) (F t q))
    {S : Set (D × D)} (hS : IsOpen S) (hit : ∀ b ∈ omega F y, (a, b) ∈ S)
    (hstep : ∀ z ∈ S, r (F 1 z.1) (F 1 z.2)) :
    ∀ p ∈ omega F x, ∀ q ∈ omega F y, r p q := by
  obtain ⟨U, V, hU, hV, haU, hKV, hUV⟩ := generalized_tube_lemma
    (isCompact_singleton (x := a)) (compact_omega hy) hS
    (by rintro ⟨u, v⟩ ⟨rfl : u = a, hv⟩; exact hit v hv)
  obtain ⟨k, _, hk⟩ := omega_visit ha (hU.mem_nhds (haU (mem_singleton a))) 0
  have hv := hy.tendsto_nhdsSet_of_mapClusterPt (in_closure_orbit y)
    (fun _ _ h => mem_omega.mpr h)
  obtain ⟨T, hT⟩ := eventually_atTop.mp (hv.eventually (hV.mem_nhdsSet.mpr hKV))
  intro p hp q hq
  have hc₁ : IsClosed {u | r u q} := hc.preimage (continuous_id.prodMk continuous_const)
  apply hc₁.mem_of_mapClusterPt (mem_omega.mp hp)
  filter_upwards [eventually_ge_atTop (1 + k)] with t ht
  let s := t - (1 + k)
  have he : s + (1 + k) = t := tsub_add_cancel_of_le ht
  have hc₂ : IsClosed {v | r (F t x) v} := hc.preimage (continuous_const.prodMk continuous_id)
  apply hc₂.mem_of_mapClusterPt (mem_omega.mp hq)
  filter_upwards [eventually_ge_atTop (s + 1 + T)] with v hv'
  let w := v - (s + 1)
  have hw : T ≤ w := le_tsub_of_add_le_left hv'
  have he' : s + (1 + w) = v := by
    rw [← add_assoc, add_tsub_cancel_of_le (le_self_add.trans hv')]
  have H := hm s _ _ (hstep _ (hUV (mk_mem_prod hk (hT w hw))))
  simpa only [← F.map_add, he, he'] using H

private theorem step_open : IsOpen {z : D × D | StrictlyBelow (F 1 z.1).val (F 1 z.2).val} :=
  strong_open.preimage (((F.continuous_toFun 1).comp continuous_fst).prodMk
    ((F.continuous_toFun 1).comp continuous_snd))

private theorem separation (hF : StronglyMonotone F) {x y a b : D}
    (hx : PrecompactOrbit F x) (hy : PrecompactOrbit F y) {u : ℕ → ℝ≥0}
    (hu : Tendsto u atTop atTop) (ha : Tendsto (fun k => F (u k) x) atTop (𝓝 a))
    (hb : Tendsto (fun k => F (u k) y) atTop (𝓝 b)) (hab : a < b) :
    ∀ p ∈ omega F x, ∀ q ∈ omega F y, p < q := by
  have ha' := mem_omega.mpr (MapClusterPt.of_comp hu ha.mapClusterPt)
  have hb' := mem_omega.mpr (MapClusterPt.of_comp hu hb.mapClusterPt)
  have sub : omega F a ⊆ omega F x := (omega_subset_orbitClosure a).trans (orbit_in_omega ha')
  have below (z : D) (hz : z ∈ omega F a) : z < b := by
    have H := isClosed_Iic.mem_of_mapClusterPt (mem_omega.mp hz)
      (.of_forall (orbit_below_colimit hF hu ha hb hab))
    exact lt_of_le_of_ne H fun he => omega_unordered hF ha' (he ▸ sub hz) hab
  have hca := suborbit_compact hx ha'
  have H := absorb hb' hca (r := (· ≥ ·)) (isClosed_le continuous_snd continuous_fst)
    (fun t _ _ h => hF.monotone t h) (step_open (F := F) |>.preimage continuous_swap)
    (fun z hz => hF (below z hz) zero_lt_one) (fun _ hz i => (hz i).le)
  obtain ⟨z, hz⟩ := omega_nonempty hca
  have hzlt (q : D) (hq : q ∈ omega F y) : z < q :=
    lt_of_le_of_ne (H q hq z hz) fun he =>
      omega_unordered hF (he ▸ hq : z ∈ omega F y) hb' (below z hz)
  have K := absorb (sub hz) hy (r := (· ≤ ·)) isClosed_le_prod
    (fun t _ _ h => hF.monotone t h) step_open
    (fun q hq => hF (hzlt q hq) zero_lt_one) (fun _ hu i => (hu i).le)
  intro p hp q hq
  exact lt_of_le_of_ne (K p hp q hq) fun he =>
    omega_unordered hF (sub hz) hp (he ▸ hzlt q hq : z < p)

private theorem paired_subsequence {x y a : D} (ha : a ∈ omega F x) (hy : PrecompactOrbit F y) :
    ∃ b ∈ omega F y, ∃ u : ℕ → ℝ≥0, Tendsto u atTop atTop ∧
      Tendsto (fun k => F (u k) x) atTop (𝓝 a) ∧ Tendsto (fun k => F (u k) y) atTop (𝓝 b) := by
  obtain ⟨t, hat, ht⟩ := (mem_omega.mp ha).exists_seq_tendsto
  obtain ⟨b, _, g, hg, hb⟩ := hy.tendsto_subseq
    (x := fun k => F (t k) y) (fun k => subset_closure (mem_range_self _))
  have hu := ht.comp hg.tendsto_atTop
  exact ⟨b, mem_omega.mpr (MapClusterPt.of_comp hu hb.mapClusterPt),
    t ∘ g, hu, hat.comp hg.tendsto_atTop, hb⟩

/-- Hirsch's limit set dichotomy for strongly monotone semiflows on a finite-dimensional
domain. Strict separation quantifies over all pairs, including unrelated observation times. -/
theorem limit_set_dichotomy (hF : StronglyMonotone F) {x y : D} (hxy : x < y)
    (hx : PrecompactOrbit F x) (hy : PrecompactOrbit F y) :
    (∀ p ∈ omega F x, ∀ q ∈ omega F y, p < q) ∨
      omega F x = omega F y ∧ Quasiconvergent F x := by
  classical
  by_cases h : ∀ p ∈ omega F x, ∀ q ∈ omega F y, p < q
  · exact Or.inl h
  right
  have eq_pair {a b : D} {u : ℕ → ℝ≥0} (hu : Tendsto u atTop atTop)
      (ha : Tendsto (fun k => F (u k) x) atTop (𝓝 a))
      (hb : Tendsto (fun k => F (u k) y) atTop (𝓝 b)) : a = b := by
    have H := le_of_tendsto_of_tendsto ha hb (.of_forall fun k => hF.monotone (u k) hxy.le)
    exact H.eq_of_not_lt fun hab => h (separation hF hx hy hu ha hb hab)
  have left (a : D) (ha : a ∈ omega F x) : a ∈ omega F y ∧ Equilibrium F a := by
    obtain ⟨b, hb, u, hu, hau, hbu⟩ := paired_subsequence ha hy
    obtain rfl := eq_pair hu hau hbu
    exact ⟨hb, common_limit_equilibrium hF hxy hu hau hbu⟩
  refine ⟨Subset.antisymm (fun a ha => (left a ha).1) ?_, fun a ha => (left a ha).2⟩
  intro b hb
  obtain ⟨a, ha, u, hu, hbu, hau⟩ := paired_subsequence hb hx
  exact eq_pair hu hau hbu ▸ ha

/-! ## Countability on chains and the Lebesgue measure theorem -/

private theorem rational_gap {x : D} (hx : ¬ Quasiconvergent F x) :
    ∃ c : Fin n × ℚ, ∃ p ∈ omega F x, ∃ q ∈ omega F x,
      p.val c.1 < (c.2 : ℝ) ∧ (c.2 : ℝ) < q.val c.1 := by
  obtain ⟨p, hp, h⟩ := not_subset.mp hx
  change ¬ ∀ t, F t p = p at h
  obtain ⟨t, ht⟩ := not_forall.mp h
  have hne : ¬ ∀ i, (F t p).val i = p.val i := fun he => ht (Subtype.ext (funext he))
  obtain ⟨i, hi⟩ := not_forall.mp hne
  rcases lt_or_gt_of_ne hi with hlt | hgt
  · obtain ⟨r, hr₁, hr₂⟩ := exists_rat_btwn hlt
    exact ⟨(i, r), _, invariant_omega x t hp, _, hp, hr₁, hr₂⟩
  · obtain ⟨r, hr₁, hr₂⟩ := exists_rat_btwn hgt
    exact ⟨(i, r), _, hp, _, invariant_omega x t hp, hr₁, hr₂⟩

/-- On any strictly ordered family with precompact trajectories, the exceptional parameters
inject into the countable set of coordinate/rational pairs. No continuity of the curve is needed. -/
theorem countable_exceptional_parameters (hF : StronglyMonotone F)
    {I : Type*} [LinearOrder I] {c : I → D} (hc : StrictMono c)
    (hcomp : ∀ s, PrecompactOrbit F (c s)) : {s | ¬ Quasiconvergent F (c s)}.Countable := by
  classical
  let B := {s | ¬ Quasiconvergent F (c s)}
  choose label p hp q hq hlo hhi using (fun s : B => rational_gap s.property)
  have diff {s t : B} (hst : s < t) : label s ≠ label t := by
    intro he
    rcases limit_set_dichotomy hF (hc hst) (hcomp _) (hcomp _) with h | h
    · have H := (h _ (hq s) _ (hp t)).le (label t).1
      have H' := hhi s
      rw [he] at H'
      exact (H'.trans_le H).not_ge (hlo t).le
    · exact s.property h.2
  apply Countable.to_set
  exact Function.Injective.countable (f := label) fun s t he =>
    le_antisymm (le_of_not_gt fun h => diff h he.symm) (le_of_not_gt fun h => diff h he)

open MeasureTheory

/-- The exceptional parameters of a real ordered curve have Lebesgue measure zero. -/
theorem exceptional_parameters_volume_zero (hF : StronglyMonotone F) {c : ℝ → D}
    (hc : StrictMono c) (hcomp : ∀ s, PrecompactOrbit F (c s)) :
    volume {s | ¬ Quasiconvergent F (c s)} = 0 :=
  (countable_exceptional_parameters hF hc hcomp).measure_zero _

private theorem closed_equilibria : IsClosed {p : D | Equilibrium F p} := by
  simp only [Equilibrium, ofPred_forall]
  exact isClosed_iInter fun t => isClosed_eq (F.continuous_toFun t) continuous_id

private theorem measurable_quasi (hc : ∀ x, PrecompactOrbit F x) :
    MeasurableSet {x | Quasiconvergent F x} := by
  classical
  let E := {p : D | Equilibrium F p}
  by_cases hE : E.Nonempty
  · let d := fun z : D => Metric.infDist z E
    have hd : Continuous d := Metric.continuous_infDist_pt E
    let S := fun k N : ℕ => {x : D | ∀ t : ℝ≥0, N ≤ t → d (F t x) ≤ 1 / (k + 1 : ℝ)}
    have hS (k N : ℕ) : IsClosed (S k N) := by
      simp only [S, ofPred_forall]
      exact isClosed_iInter fun t => isClosed_iInter fun _ =>
        isClosed_le (hd.comp (F.continuous_toFun t)) continuous_const
    have eqn : {x | Quasiconvergent F x} = ⋂ k, ⋃ N, S k N := by
      ext x
      simp only [mem_ofPred_eq, mem_iInter, mem_iUnion]
      constructor
      · intro hx k
        have hpos : (0 : ℝ) < 1 / (k + 1 : ℝ) := by positivity
        have hopen := isOpen_lt hd (continuous_const (y := 1 / (k + 1 : ℝ)))
        have hn := (hc x).tendsto_nhdsSet_of_mapClusterPt (in_closure_orbit x)
          (fun _ _ h => mem_omega.mpr h)
        have hev := hn.eventually (hopen.mem_nhdsSet.mpr (fun p hp => by
          change Metric.infDist p E < _
          rw [(closed_equilibria.mem_iff_infDist_zero hE).mp (hx hp)]
          exact hpos))
        obtain ⟨T, hT⟩ := eventually_atTop.mp hev
        exact ⟨⌈T⌉₊, fun t ht => (hT t ((Nat.le_ceil _).trans ht)).le⟩
      · intro H p hp
        apply (closed_equilibria.mem_iff_infDist_zero hE).mpr
        apply le_antisymm _ Metric.infDist_nonneg
        by_contra! hpos
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt hpos
        obtain ⟨N, hN⟩ := H k
        exact hk.not_ge ((isClosed_le hd continuous_const).mem_of_mapClusterPt (mem_omega.mp hp)
          ((eventually_ge_atTop (N : ℝ≥0)).mono hN))
    rw [eqn]
    exact MeasurableSet.iInter fun k => MeasurableSet.iUnion fun N => (hS k N).measurableSet
  · suffices h : {x | Quasiconvergent F x} = ∅ by rw [h]; exact MeasurableSet.empty
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    exact hE ((omega_nonempty (hc x)).mono hx)

private theorem line_section_countable [NeZero n] (hF : StronglyMonotone F)
    (hc : ∀ x, PrecompactOrbit F x) (w : State n) :
    {s : ℝ | (fun i => w i + s) ∈ Subtype.val '' {x | ¬ Quasiconvergent F x}}.Countable := by
  let I := {s : ℝ | (fun i => w i + s) ∈ D}
  let c := fun s : I => (⟨fun i => w i + s.val, s.property⟩ : D)
  have hm : StrictMono c := by
    intro s t h
    exact lt_of_le_not_ge (fun i => show w i + s.val ≤ w i + t.val by gcongr) fun h' =>
      (show w 0 + s.val < w 0 + t.val by gcongr).not_ge (h' 0)
  apply ((countable_exceptional_parameters hF hm fun s => hc (c s)).image Subtype.val).mono
  rintro s ⟨x, hx, he⟩
  have hs : (fun i => w i + s) ∈ D := he ▸ x.property
  refine ⟨⟨s, hs⟩, ?_, rfl⟩
  change ¬ Quasiconvergent F (c ⟨s, hs⟩)
  rwa [show c ⟨s, hs⟩ = x from Subtype.ext he.symm]

/-- Almost-everywhere quasiconvergence on a measurable domain. Tonelli interchanges
the base point and displacement along the all-ones direction; translation preserves volume. -/
theorem exceptional_volume_zero (hD : MeasurableSet D) (hF : StronglyMonotone F)
    (hc : ∀ x, PrecompactOrbit F x) :
    volume (Subtype.val '' {x | ¬ Quasiconvergent F x}) = 0 := by
  classical
  let B := Subtype.val '' {x | ¬ Quasiconvergent F x}
  have hm : MeasurableSet B := hD.subtype_image (measurable_quasi hc).compl
  rcases eq_or_ne n 0 with rfl | hn
  · have hB : B = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro _ ⟨x, hx, rfl⟩
      exact hx (fun p _ t => Subsingleton.elim _ _)
    change volume B = 0
    simp [hB]
  let _ : NeZero n := ⟨hn⟩
  have hcont : Continuous (fun z : State n × ℝ => fun i => z.1 i + z.2) := by fun_prop
  have hl (w : State n) : ∀ᵐ s : ℝ, (fun i => w i + s) ∉ B :=
    ae_iff.mpr (by simpa [B] using (line_section_countable hF hc w).measure_zero volume)
  have hs := (Measure.ae_ae_comm (μ := (volume : Measure (State n))) (ν := (volume : Measure ℝ))
    (p := fun w s => (fun i => w i + s) ∉ B) (hcont.measurable hm.compl)).mp (.of_forall hl)
  obtain ⟨s, h⟩ := hs.exists
  have he : volume ((fun w : State n => w + (fun _ => s)) ⁻¹' B) = 0 :=
    by simpa only [not_not, preimage, Pi.add_def] using ae_iff.mp h
  rwa [(measurePreserving_add_right volume (fun _ : Fin n => s)).measure_preimage hm.nullMeasurableSet] at he

/-- The omega-limit of a precompact continuous-time orbit is connected. -/
theorem omega_connected {x : D} (hx : PrecompactOrbit F x) : IsConnected (omega F x) := by
  refine ⟨omega_nonempty hx,
    (isPreconnected_iff_subset_of_fully_disjoint_closed (isClosed_omegaLimit ..)).mpr ?_⟩
  intro A B hA hB hcover hAB
  obtain ⟨U, V, hU, hV, hAU, hBV, hd⟩ := normal_separation hA hB hAB
  have hn := hx.tendsto_nhdsSet_of_mapClusterPt (in_closure_orbit x)
    (fun _ _ hp => mem_omega.mpr hp)
  obtain ⟨T, hT⟩ := eventually_atTop.mp (hn.eventually ((hU.union hV).mem_nhdsSet.mpr
    (hcover.trans (union_subset_union hAU hBV))))
  let tail := (fun t => F t x) '' Ici T
  have ht : IsPreconnected tail := isPreconnected_Ici.image _ (F.continuous
    continuous_id continuous_const).continuousOn
  have hcl : omega F x ⊆ closure tail := fun p hp =>
    isClosed_closure.mem_of_mapClusterPt (mem_omega.mp hp) ((eventually_ge_atTop T).mono
      fun t ht => subset_closure (mem_image_of_mem _ ht))
  rcases isPreconnected_iff_subset_of_disjoint.mp ht U V hU hV (image_subset_iff.mpr hT)
      (by rw [hd.inter_eq, inter_empty]) with h | h
  · left
    intro p hp
    exact (hcover hp).resolve_right fun hb => Set.disjoint_left.mp (hd.closure_left hV)
      (closure_mono h (hcl hp)) (hBV hb)
  · right
    intro p hp
    exact (hcover hp).resolve_left fun ha => Set.disjoint_left.mp (hd.symm.closure_left hU)
      (closure_mono h (hcl hp)) (hAU ha)

/-- With a totally disconnected equilibrium set, quasiconvergence yields a single limit. -/
theorem converge_of_quasiconvergent (hE : IsTotallyDisconnected {p | Equilibrium F p})
    {x : D} (hx : PrecompactOrbit F x) (hq : Quasiconvergent F x) :
    ∃ p, Equilibrium F p ∧ Tendsto (fun t => F t x) atTop (𝓝 p) :=
  converge_of_subsingleton hx (hE _ hq (omega_connected hx).2)

/-- On an open phase space, every nonempty relatively open set contains a quasiconvergent state. -/
theorem dense_quasiconvergent (hD : IsOpen D) (hF : StronglyMonotone F)
    (hc : ∀ x, PrecompactOrbit F x) : Dense {x | Quasiconvergent F x} := by
  let B := Subtype.val '' {x | ¬ Quasiconvergent F x}
  have hnull : volume B = 0 := exceptional_volume_zero hD.measurableSet hF hc
  have hd : Dense Bᶜ := interior_eq_empty_iff_dense_compl.mp (volume.interior_eq_empty_of_null hnull)
  apply dense_iff_inter_open.mpr
  intro U hU hne
  obtain ⟨_, ⟨x, hx, rfl⟩, h⟩ := hd.inter_open_nonempty _ (hD.isOpenMap_subtype_val U hU)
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
    have hz : HasDerivAt z v t := by simpa [z] using ((hasDerivAt_id' t).smul_const v).const_add x.val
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
  continuous_subtype_val.comp (F.continuous continuous_real_toNNReal continuous_const)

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
  have hyU : ∀ᶠ s in 𝓝 a, trajectory F y s ∈ U := (trajectory_cont (F := F) y).tendsto a |>.eventually (ha.2 ▸ hU)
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
  have ho := strong_open.preimage ((F.continuous continuous_real_toNNReal
    (continuous_const (y := x))).prodMk (F.continuous continuous_real_toNNReal (continuous_const (y := y))))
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
    (hs : ∀ x : D, Chemlib.Dynamics.IsGlobalForwardSolution f x.val (fun t : ℝ => (F t.toNNReal x).val)) :
    StronglyMonotone F := by
  have hm (t : ℝ≥0) : Monotone (F t) := by
    intro x y hxy
    have hlim := ((F.continuous_toFun t).tendsto y).comp ((shift_lim hD y).mono_left (nhdsWithin_le_nhds (s := Ioi 0)))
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
    (hs : ∀ x : D, Chemlib.Dynamics.IsGlobalForwardSolution f x.val (fun t : ℝ => (F t.toNNReal x).val))
    (hcomp : ∀ x, PrecompactOrbit F x) :
    volume (Subtype.val '' {x | ¬ Quasiconvergent F x}) = 0 :=
  exceptional_volume_zero hD.measurableSet (stronglyMonotone_of_irreducible hD hseg hf hc hir hs) hcomp

/-! ## Dense interior of the set of convergent states -/

private theorem lower_sequence [NeZero n] (hD : IsOpen D) (hF : StronglyMonotone F)
    (hc : ∀ x, PrecompactOrbit F x) {V : Set D} (hV : IsOpen V) {x : D} (hx : x ∈ V) :
    ∃ z : ℕ → D, Tendsto z atTop (𝓝 x) ∧
      (∀ k, z k ∈ V ∧ Quasiconvergent F (z k) ∧ z k < x) ∧
      ∀ i j, i < j → StrictlyBelow (z i).val (z j).val := by
  let B := {s : ℝ | (fun i => x.val i + s) ∈ Subtype.val '' {y | ¬ Quasiconvergent F y}}
  have hnull : volume B = 0 := (line_section_countable hF hc x.val).measure_zero _
  have hd : Dense Bᶜ := interior_eq_empty_iff_dense_compl.mp (volume.interior_eq_empty_of_null hnull)
  have hn := (shift_mem hD x).and ((shift_lim hD x).eventually (hV.mem_nhds hx))
  obtain ⟨a, ha, hI⟩ := exists_Ioc_subset_of_mem_nhds hn (exists_lt (0 : ℝ))
  obtain ⟨s, hmono, hmem, hs⟩ := hd.exists_seq_strictMono_tendsto_of_lt ha
  have hm (k : ℕ) := hI (show s k ∈ Ioc a 0 from ⟨(hmem k).1.1, (hmem k).1.2.le⟩)
  refine ⟨shift x ∘ s, (shift_lim hD x).comp hs, fun k => ⟨(hm k).2, ?_, ?_⟩, ?_⟩
  · by_contra h
    exact (hmem k).2 ⟨_, h, shift_val (hm k).1⟩
  · have hlt (i) : (shift x (s k)).val i < x.val i := by
      rw [shift_val (hm k).1]
      exact add_lt_of_neg_right _ (hmem k).1.2
    exact lt_of_le_not_ge (fun i => (hlt i).le) fun h => (hlt 0).not_ge (h 0)
  · intro i j hij k
    change (shift x (s i)).val k < (shift x (s j)).val k
    rw [shift_val (hm i).1, shift_val (hm j).1]
    exact add_lt_add_right (hmono hij) _

private theorem squeeze_basin (hF : StronglyMonotone F) {l u p y : D} (hp : Equilibrium F p)
    (hl : Tendsto (fun t => F t l) atTop (𝓝 p)) (hu : Tendsto (fun t => F t u) atTop (𝓝 p))
    (hly : StrictlyBelow l.val y.val) (hyu : StrictlyBelow y.val u.val) :
    y ∈ interior {x | Convergent F x} := by
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [strong_eventually (tendsto_const_nhds (x := l)) tendsto_id hly,
    strong_eventually tendsto_id (tendsto_const_nhds (x := u)) hyu] with w hlw hwu
  refine ⟨p, hp, tendsto_subtype_rng.mpr (tendsto_pi_nhds.mpr fun i => ?_)⟩
  exact ((tendsto_pi_nhds.mp (tendsto_subtype_rng.mp hl)) i).squeeze
    ((tendsto_pi_nhds.mp (tendsto_subtype_rng.mp hu)) i)
    (fun t => hF.monotone t (show l ≤ w from fun j => (hlw j).le) i)
    (fun t => hF.monotone t (show w ≤ u from fun j => (hwu j).le) i)

private theorem interior_near_exception [NeZero n] (hD : IsOpen D) (hF : StronglyMonotone F)
    (hc : ∀ x, PrecompactOrbit F x) (hE : IsTotallyDisconnected {p | Equilibrium F p})
    {K V : Set D} (hK : IsCompact K) (hV : IsOpen V) (hbound : ∀ y ∈ V, ∀ t, F t y ∈ K)
    {x : D} (hx : x ∈ V) (hbad : ¬ Quasiconvergent F x) :
    (V ∩ interior {z | Convergent F z}).Nonempty := by
  obtain ⟨z, hz, hgood, hlt⟩ := lower_sequence hD hF hc hV hx
  choose e hfixed hlim using fun j =>
    converge_of_quasiconvergent hE (hc (z j)) (hgood j).2.1
  have heK (j : ℕ) : e j ∈ K := hK.isClosed.mem_of_tendsto (hlim j)
    (.of_forall (hbound _ (hgood j).1))
  obtain ⟨p, _, g, hg, hp⟩ := hK.tendsto_subseq heK
  have hpfix : Equilibrium F p := closed_equilibria.mem_of_tendsto hp
    (.of_forall fun j => hfixed (g j))
  have hmono : Monotone e := by
    intro i j hij
    rcases hij.eq_or_lt with rfl | h
    · exact le_rfl
    exact le_of_tendsto_of_tendsto (hlim i) (hlim j) (.of_forall fun t =>
      hF.monotone t (fun k => (hlt i j h k).le))
  have hle (j : ℕ) : e j ≤ p := ge_of_tendsto hp
    ((hg.tendsto_atTop.eventually (eventually_ge_atTop j)).mono fun k hk => hmono hk)
  obtain ⟨a, ha, haneq⟩ := not_subset.mp hbad
  obtain ⟨t, hat, ht⟩ := (mem_omega.mp ha).exists_seq_tendsto
  have hea (j : ℕ) : e j ≤ a := le_of_tendsto_of_tendsto ((hlim j).comp ht) hat
    (.of_forall fun k => hF.monotone _ (hgood j).2.2.le)
  have hpa : p < a := lt_of_le_of_ne (le_of_tendsto hp (.of_forall fun j => hea (g j)))
    fun he => haneq (he ▸ hpfix)
  have H : StrictlyBelow p.val (F 1 a).val := hpfix 1 ▸ hF hpa zero_lt_one
  obtain ⟨t₀, _, ht₀⟩ := omega_visit (invariant_omega x 1 ha)
    (strong_eventually (tendsto_const_nhds (x := p)) tendsto_id H) 0
  have hn := strong_eventually (tendsto_const_nhds (x := p)) (((F.continuous_toFun t₀).tendsto x).comp hz) ht₀
  obtain ⟨N, hN⟩ := eventually_atTop.mp hn
  have heq (j : ℕ) (hj : N ≤ j) : e j = p := by
    apply (hle j).antisymm
    apply ge_of_tendsto (hlim j)
    filter_upwards [eventually_ge_atTop t₀] with t htime
    have H := hF.monotone (t - t₀) (show p ≤ F t₀ (z j) from fun i => (hN j hj i).le)
    simpa only [hpfix (t - t₀), ← F.map_add, tsub_add_cancel_of_le htime] using H
  exact ⟨z (N+1), (hgood _).1, squeeze_basin hF hpfix
    (heq N le_rfl ▸ hlim N) (heq (N+2) (by omega) ▸ hlim (N+2))
    (hlt N (N+1) (by omega)) (hlt (N+1) (N+2) (by omega))⟩

/-- With totally disconnected equilibria, convergence to a single equilibrium holds on
a dense open subset. Baire's theorem gives local uniform compact bounds on a dense open
set even when individual precompact orbit closures approach the boundary of the domain. -/
theorem dense_interior_convergent (hD : IsOpen D) (hF : StronglyMonotone F)
    (hc : ∀ x, PrecompactOrbit F x) (hE : IsTotallyDisconnected {p | Equilibrium F p}) :
    Dense (interior {x | Convergent F x}) := by
  classical
  rcases eq_or_ne n 0 with rfl | hn
  · have H : {x | Convergent F x} = univ := by
      apply eq_univ_of_forall
      intro x
      refine ⟨x, fun _ => Subsingleton.elim _ _, ?_⟩
      have he : (fun t => F t x) = fun _ => x := funext fun _ => Subsingleton.elim _ _
      rw [he]
      exact tendsto_const_nhds
    simp [H]
  let _ : NeZero n := ⟨hn⟩
  let _ := hD.locallyCompactSpace
  let _ := hD.baireSpace
  let K := CompactExhaustion.choice D
  let A := fun j : ℕ => {x : D | ∀ t, F t x ∈ K j}
  have hA (j : ℕ) : IsClosed (A j) := by
    simp only [A, ofPred_forall]
    exact isClosed_iInter fun t => (K.isCompact j).isClosed.preimage (F.continuous_toFun t)
  have hcover : ⋃ j, A j = univ := iUnion_eq_univ_iff.mpr fun x => by
    obtain ⟨j, hj⟩ := K.exists_superset_of_isCompact (hc x)
    exact ⟨j, fun t => hj (subset_closure (mem_range_self t))⟩
  have hd := dense_iUnion_interior_of_closed hA hcover
  apply dense_iff_inter_open.mpr
  intro U hU hne
  obtain ⟨y, hy, hy'⟩ := hd.inter_open_nonempty _ hU hne
  obtain ⟨j, hj⟩ := mem_iUnion.mp hy'
  let V := U ∩ interior (A j)
  have hV : IsOpen V := hU.inter isOpen_interior
  by_cases h : V ⊆ {x | Quasiconvergent F x}
  · exact ⟨y, hy, interior_maximal (fun x hx =>
      converge_of_quasiconvergent hE (hc x) (h hx)) hV (show y ∈ V from ⟨hy, hj⟩)⟩
  · obtain ⟨x, hx, hbad⟩ := not_subset.mp h
    obtain ⟨w, hw, hw'⟩ := interior_near_exception hD hF hc hE (K.isCompact j) hV
      (fun w hw => interior_subset hw.2) hx hbad
    exact ⟨w, hw.1, hw'⟩

private theorem field_zero_of_fixed {f : State n → State n}
    (hs : ∀ x : D, Chemlib.Dynamics.IsGlobalForwardSolution f x.val (fun t : ℝ => (F t.toNNReal x).val))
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
    (hs : ∀ x : D, Chemlib.Dynamics.IsGlobalForwardSolution f x.val (fun t : ℝ => (F t.toNNReal x).val))
    (hcomp : ∀ x, PrecompactOrbit F x) :
    volume (Subtype.val '' {x : D | ¬ Tendsto (fun t => F t x) atTop (𝓝ˢ {p : D | f p.val = 0})}) = 0 := by
  apply measure_mono_null (image_mono ?_) (hirsch_generic_convergence hD hseg hf hc hir hs hcomp)
  intro x hbad hq
  apply hbad
  exact (hcomp x).tendsto_nhdsSet_of_mapClusterPt (in_closure_orbit x) fun _ _ h =>
    field_zero_of_fixed hs (hq (mem_omega.mpr h))

/-- Dense-open convergence for irreducible cooperative ODEs with a totally disconnected
zero set. Both equilibrium and trajectory convergence are stated in terms of the ODE. -/
theorem hirsch_dense_open_convergence (hD : IsOpen D) (hseg : PConvex D)
    {f : State n → State n} (hf : ContDiffOn ℝ 1 f D)
    (hc : CooperativeOn f D) (hir : IrreducibleOn f D)
    (hs : ∀ x : D, Chemlib.Dynamics.IsGlobalForwardSolution f x.val (fun t : ℝ => (F t.toNNReal x).val))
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
noncomputable def exchangeFlow : Flow ℝ≥0 (univ : Set (State 2)) where
  toFun t x := ⟨exchange t x.val, mem_univ _⟩
  cont' := by
    apply Continuous.subtype_mk
    change Continuous (fun z : ℝ≥0 × (univ : Set (State 2)) => exchange z.1 z.2.val)
    apply continuous_pi
    intro i
    have hv (j : Fin 2) : Continuous (fun z : ℝ≥0 × (univ : Set (State 2)) => z.2.val j) :=
      (continuous_apply j).comp (continuous_subtype_val.comp continuous_snd)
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
  have hd := ((((hasDerivAt_id' t).const_mul 2).neg.exp).const_mul (x i - mean x)).const_add (mean x)
  convert hd using 1 <;> first | rfl | (unfold exchangeField exchange mean; simp only [Pi.neg_apply]; ring)

/-- All forward exchange trajectories solve the ODE, including the right derivative at zero. -/
theorem exchange_solution (x : (univ : Set (State 2))) :
    Chemlib.Dynamics.IsGlobalForwardSolution exchangeField x.val (fun t : ℝ => (exchangeFlow t.toNNReal x).val) := by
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

/-- The equilibrium selected by the exchange dynamics has both coordinates equal to the initial mean. -/
theorem exchange_converges (x : (univ : Set (State 2))) :
    Tendsto (fun t => (exchangeFlow t x).val) atTop (𝓝 (fun _ : Fin 2 => (x.val 0 + x.val 1) / 2)) := by
  have ht : Tendsto (fun t : ℝ≥0 => 2 * (t : ℝ)) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos (by norm_num : (0 : ℝ) < 2)).mpr
      (NNReal.tendsto_coe_atTop.mpr tendsto_id)
  have he := Real.tendsto_exp_neg_atTop_nhds_zero.comp ht
  exact tendsto_pi_nhds.mpr fun i => by
    simpa [exchangeFlow, exchange, mean] using
      ((he.const_mul (x.val i - mean x)).const_add (mean x))

end FormalChem.Dynamics.GenericConvergence
