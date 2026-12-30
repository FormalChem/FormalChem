module

public import FormalChem.Dynamics.Gronwall
public import Chemlib.Dynamics.LinearSystems
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Dynamics.OmegaLimit
public import Mathlib.Topology.MetricSpace.Sequences

/-!
# Kamke comparison theorem for cooperative systems

On a finite coordinate space the order is the pointwise order. The first contact of a
subsolution with a strict supersolution would force the gap in a touching coordinate to
have nonpositive left derivative. An affine Gronwall barrier gives ordinary comparison
by letting its initial displacement and forcing tend to zero on each finite time interval.

Reference: H. L. Smith, *Monotone Dynamical Systems* (1995), Chapter 1.

## Physical Scope
- Quantities use the units and types declared by this module.
- Positivity and regularity hypotheses mark its admissible regime.
- Equations follow the stated coordinates and constitutive conventions.
- Results cover the finite or asymptotic regime in their hypotheses.
- Behavior outside those hypotheses is not inferred by these results.
-/

@[expose] public section

namespace FormalChem.Dynamics.KamkeComparison

open Set Filter Metric
open scoped Topology Matrix NNReal

variable {n : ℕ}

/-- Componentwise ordered states with `n` real coordinates. -/
abbrev State (n : ℕ) := Fin n → ℝ

/-- Strict order in every coordinate. -/
def StrictlyBelow (x y : State n) : Prop := ∀ i, x i < y i

/-- The rates are ordered in each coordinate where two ordered states agree. -/
def Quasimonotone (f : State n → State n) : Prop :=
  ∀ x y i, x ≤ y → x i = y i → f x i ≤ f y i

/-- The off-diagonal entries of the Fréchet derivative in the standard coordinate basis. -/
def OffDiagonalNonnegative (f : State n → State n) : Prop :=
  ∀ x (i j : Fin n), i ≠ j → 0 ≤ fderiv ℝ f x (Pi.single j 1) i

private theorem line_deriv {f : State n → State n} (hf : Differentiable ℝ f)
    (x v : State n) (i : Fin n) (t : ℝ) :
    HasDerivAt (fun s : ℝ => f (x + s • v) i) (fderiv ℝ f (x + t • v) v i) t := by
  have hd : HasDerivAt (fun s : ℝ => x + s • v) v t := by
    simpa using ((hasDerivAt_id' t).smul_const v).const_add x
  exact hasDerivAt_pi.mp ((hf _).hasFDerivAt.comp_hasDerivAt t hd) i

/-- The mean value theorem along the segment joining the states gives the Kamke condition. -/
theorem quasimonotone_of_offDiagonal {f : State n → State n} (hf : Differentiable ℝ f)
    (hJ : OffDiagonalNonnegative f) : Quasimonotone f := by
  intro x y i hxy hi
  let v := y - x
  let g := fun t : ℝ => f (x + t • v) i
  have hd := line_deriv hf x v i
  obtain ⟨c, _, hc⟩ := exists_deriv_eq_slope (f := g) zero_lt_one
    (fun t _ => (hd t).continuousAt.continuousWithinAt)
    (fun t _ => (hd t).differentiableAt.differentiableWithinAt)
  have hv : v = ∑ j : Fin n, v j • (Pi.single j 1 : State n) := by
    ext k
    simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply]
  have hpos : 0 ≤ fderiv ℝ f (x + c • v) v i := by
    nth_rw 2 [hv]
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    apply Finset.sum_nonneg
    intro j _
    by_cases hij : i = j
    · subst j
      simp [v, hi]
    · exact mul_nonneg (sub_nonneg.mpr (hxy j)) (hJ _ i j hij)
  rw [(hd c).deriv] at hc
  simpa [g, v, hc] using (hc ▸ hpos : 0 ≤ (g 1 - g 0) / (1 - 0))

/-- On a coordinate line in a different coordinate the component is monotone, so its
derivative is nonnegative. -/
theorem offDiagonal_of_quasimonotone {f : State n → State n} (hf : Differentiable ℝ f)
    (hq : Quasimonotone f) : OffDiagonalNonnegative f := by
  intro x i j hij
  let v : State n := Pi.single j 1
  have hm : Monotone (fun t : ℝ => f (x + t • v) i) := by
    intro a b hab
    apply hq
    · intro k
      by_cases h : k = j
      · subst k
        simpa [v] using hab
      · simp [v, Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne h]
    · simp [v, Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne hij]
  simpa using (line_deriv hf x v i 0).nonneg_of_monotone hm

/-- Jacobian characterization on the full coordinate space. -/
theorem quasimonotone_iff_offDiagonal {f : State n → State n} (hf : Differentiable ℝ f) :
    Quasimonotone f ↔ OffDiagonalNonnegative f :=
  ⟨offDiagonal_of_quasimonotone hf, quasimonotone_of_offDiagonal hf⟩

variable {f : State n → State n} {x y dx dy : ℝ → State n} {T : ℝ}

/-- A strict supersolution cannot meet an initially strictly lower subsolution. Derivatives
at the endpoints are taken from within the time interval. -/
theorem strict_comparison (hq : Quasimonotone f)
    (hx : ∀ s ∈ Icc 0 T, HasDerivWithinAt x (dx s) (Icc 0 T) s)
    (hy : ∀ s ∈ Icc 0 T, HasDerivWithinAt y (dy s) (Icc 0 T) s)
    (hsub : ∀ s ∈ Icc 0 T, dx s ≤ f (x s))
    (hsuper : ∀ s ∈ Icc 0 T, StrictlyBelow (f (y s)) (dy s))
    (h0 : StrictlyBelow (x 0) (y 0)) : ∀ t ∈ Icc 0 T, StrictlyBelow (x t) (y t) := by
  intro t ht k
  by_contra! hbad
  let B := ⋃ i : Fin n, {s ∈ Icc (0 : ℝ) T | y s i ≤ x s i}
  have hmem (s : ℝ) : s ∈ B ↔ ∃ i, s ∈ Icc 0 T ∧ y s i ≤ x s i := mem_iUnion
  have hclosed : IsClosed B := isClosed_iUnion_of_finite fun i =>
    isClosed_Icc.isClosed_le (fun s hs => (hasDerivWithinAt_pi.mp (hy s hs) i).continuousWithinAt)
      (fun s hs => (hasDerivWithinAt_pi.mp (hx s hs) i).continuousWithinAt)
  have hbdd : BddBelow B := ⟨0, fun s hs => ((hmem s).mp hs).choose_spec.1.1⟩
  let a := sInf B
  obtain ⟨i, ha, hmeet⟩ := (hmem a).mp
    (hclosed.csInf_mem ⟨t, (hmem t).mpr ⟨k, ht, hbad⟩⟩ hbdd)
  have ha0 : 0 < a := ha.1.lt_of_ne fun he => by
    rw [← he] at hmeet
    exact (h0 i).not_ge hmeet
  have hleft : ∀ᶠ s in 𝓝[<] a, StrictlyBelow (x s) (y s) := by
    filter_upwards [Ico_mem_nhdsLT ha0] with s hs j
    by_contra! h
    exact hs.2.not_ge (csInf_le hbdd ((hmem s).mpr ⟨j, ⟨hs.1, hs.2.le.trans ha.2⟩, h⟩))
  have hdom : Icc (0 : ℝ) T ∈ 𝓝[<] a := mem_of_superset (Ico_mem_nhdsLT ha0)
    fun _ hs => ⟨hs.1, hs.2.le.trans ha.2⟩
  have x' := fun j => (hasDerivWithinAt_pi.mp (hx a ha) j).mono_of_mem_nhdsWithin hdom
  have y' := fun j => (hasDerivWithinAt_pi.mp (hy a ha) j).mono_of_mem_nhdsWithin hdom
  have hle : x a ≤ y a := fun j => le_of_tendsto_of_tendsto (x' j).continuousWithinAt
    (y' j).continuousWithinAt (hleft.mono fun _ hs => (hs j).le)
  have heq := (hle i).antisymm hmeet
  have hd := (y' i).sub (x' i)
  have hslope := (hasDerivWithinAt_iff_tendsto_slope' (by simp : a ∉ Iio a)).mp hd
  have hnonpos : dy a i - dx a i ≤ 0 := by
    apply le_of_tendsto hslope
    filter_upwards [hleft, self_mem_nhdsWithin] with s hs (hsa : s < a)
    rw [slope_def_field]
    simp only [Pi.sub_apply, ← heq, sub_self, sub_zero]
    exact div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hs i).le) (sub_nonpos.mpr hsa.le)
  exact (sub_pos.mpr (((hsub a ha i).trans (hq _ _ i hle heq)).trans_lt (hsuper a ha i))).not_ge
    hnonpos

/-- A Lipschitz bound on a unit neighborhood of the upper trajectory suffices on a fixed
time interval. The scalar displacement solves b' = K b + δ with b(0) = δ. -/
private theorem comparison_of_increment_bound (hq : Quasimonotone f) {K : ℝ≥0}
    (hK : ∀ s ∈ Icc 0 T, ∀ z, dist z (y s) ≤ 1 →
      dist (f z) (f (y s)) ≤ K * dist z (y s))
    (hx : ∀ s ∈ Icc 0 T, HasDerivWithinAt x (dx s) (Icc 0 T) s)
    (hy : ∀ s ∈ Icc 0 T, HasDerivWithinAt y (dy s) (Icc 0 T) s)
    (hsub : ∀ s ∈ Icc 0 T, dx s ≤ f (x s)) (hsuper : ∀ s ∈ Icc 0 T, f (y s) ≤ dy s)
    (h0 : x 0 ≤ y 0) : ∀ t ∈ Icc 0 T, x t ≤ y t := by
  intro t ht i
  apply le_of_forall_pos_le_add
  intro r hr
  have hT := ht.1.trans ht.2
  let C := (1 + T) * Real.exp (K * T)
  have hC : 0 < C := mul_pos (by linarith) (Real.exp_pos _)
  let δ := min r 1 / C
  have hδ : 0 < δ := div_pos (lt_min hr zero_lt_one) hC
  let b := gronwallBound δ K δ
  have db (s : ℝ) : HasDerivAt b (K * b s + δ) s := hasDerivAt_gronwallBound ..
  have hb0 : b 0 = δ := gronwallBound_x0 ..
  have hbpos {s : ℝ} (hs : 0 ≤ s) : 0 < b s := by
    exact (hb0.symm ▸ hδ : 0 < b 0).trans_le (gronwallBound_mono hδ.le hδ.le K.coe_nonneg hs)
  have hsmall : ∀ s ∈ Icc 0 T, b s ≤ min r 1 := by
    have hbound := Gronwall.perturbed_trajectory_error_bound (y := fun _ => 0) (z := b)
      (K := (K : ℝ)) (ε := 0) (η := δ) (δ := δ) K.coe_nonneg hδ.le continuousOn_const
      (fun s _ => (db s).continuousAt.continuousWithinAt)
      (fun s _ => by simpa using (hasDerivAt_const s (0 : ℝ)).hasDerivWithinAt)
      (fun s _ => by simpa using (db s).hasDerivWithinAt)
      (by simp [hb0, abs_of_pos hδ]) T (right_mem_Icc.mpr hT)
    rw [sub_zero, abs_of_pos (hbpos hT)] at hbound
    intro s hs
    calc b s ≤ b T := gronwallBound_mono hδ.le hδ.le K.coe_nonneg hs.2
      _ ≤ (δ + δ * T) * Real.exp (K * T) := hbound
      _ = min r 1 := by
        rw [show δ + δ * T = δ * (1 + T) by ring, mul_assoc]
        exact div_mul_cancel₀ _ hC.ne'
  let z := fun s (j : Fin n) => y s j + b s
  let dz := fun s (j : Fin n) => dy s j + (K * b s + δ)
  have hz (s : ℝ) (hs : s ∈ Icc 0 T) : HasDerivWithinAt z (dz s) (Icc 0 T) s :=
    hasDerivWithinAt_pi.mpr fun j =>
      (hasDerivWithinAt_pi.mp (hy s hs) j).add (db s).hasDerivWithinAt
  have hstrict (s : ℝ) (hs : s ∈ Icc 0 T) : StrictlyBelow (f (z s)) (dz s) := by
    have hdist : dist (z s) (y s) ≤ b s := (dist_pi_le_iff (hbpos hs.1).le).mpr fun j => by
      simp [z, abs_of_pos (hbpos hs.1)]
    have hfield := (hK s hs _ (hdist.trans ((hsmall s hs).trans (min_le_right ..)))).trans
      (mul_le_mul_of_nonneg_left hdist K.coe_nonneg)
    intro j
    have hj := (dist_le_pi_dist (f (z s)) (f (y s)) j).trans hfield
    rw [Real.dist_eq] at hj
    dsimp [dz]
    linarith [(le_abs_self _).trans hj, hsuper s hs j]
  have hinit (j : Fin n) : x 0 j < z 0 j := by
    dsimp [z]
    linarith [h0 j, hbpos (le_refl (0 : ℝ))]
  exact (strict_comparison hq hx hz hsub hstrict hinit t ht i).le.trans
    (add_le_add_right ((hsmall t ht).trans (min_le_left ..)) _)

/-- Comparison of differential inequalities on the forward half-line. -/
theorem kamke_comparison (hq : Quasimonotone f) {K : ℝ≥0} (hK : LipschitzWith K f)
    (hx : ∀ s ≥ 0, HasDerivWithinAt x (dx s) (Ici 0) s)
    (hy : ∀ s ≥ 0, HasDerivWithinAt y (dy s) (Ici 0) s)
    (hsub : ∀ s ≥ 0, dx s ≤ f (x s)) (hsuper : ∀ s ≥ 0, f (y s) ≤ dy s)
    (h0 : x 0 ≤ y 0) (t : ℝ) (ht : 0 ≤ t) : x t ≤ y t :=
  comparison_of_increment_bound (T := t) hq (fun _ _ z _ => hK.dist_le_mul z _)
    (fun s hs => (hx s hs.1).mono Icc_subset_Ici_self)
    (fun s hs => (hy s hs.1).mono Icc_subset_Ici_self)
    (fun s hs => hsub s hs.1) (fun s hs => hsuper s hs.1) h0 t ⟨ht, le_rfl⟩

/-- The solution map of a Lipschitz cooperative field preserves the pointwise order. -/
theorem solutions_ordered (hq : Quasimonotone f) {K : ℝ≥0} (hK : LipschitzWith K f)
    {u v : State n} (hx : Chemlib.Dynamics.IsForwardSolutionIci f u x)
        (hy : Chemlib.Dynamics.IsForwardSolutionIci f v y)
    (huv : u ≤ v) (t : ℝ) (ht : 0 ≤ t) : x t ≤ y t :=
  kamke_comparison hq hK hx.2 hy.2 (fun _ _ => le_rfl) (fun _ _ => le_rfl)
    (hx.1 ▸ hy.1 ▸ huv) t ht

/-- For a C¹ field the Jacobian criterion implies order preservation throughout any common
solution interval, using a Lipschitz constant local to that interval. -/
theorem solutions_ordered_of_offDiagonal (hf : ContDiff ℝ 1 f) (hJ : OffDiagonalNonnegative f)
    {u v : State n} (hx : Chemlib.Dynamics.IsForwardSolutionSegment f u x T)
    (hy : Chemlib.Dynamics.IsForwardSolutionSegment f v y T) (huv : u ≤ v) :
    ∀ t ∈ Icc 0 T, x t ≤ y t := by
  have hc : ContinuousOn y (Icc 0 T) := fun s hs => (hy.2 s hs).continuousWithinAt
  obtain ⟨R, _, hR⟩ := (isCompact_Icc.image_of_continuousOn hc).isBounded.subset_closedBall_lt
    0 (0 : State n)
  obtain ⟨K, hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_closedBall (0 : State n) (1 + R)) hf.locallyLipschitz.locallyLipschitzOn
  apply comparison_of_increment_bound (quasimonotone_of_offDiagonal
      (hf.differentiable one_ne_zero) hJ)
    (K := K) _ hx.2 hy.2 (fun _ _ => le_rfl) (fun _ _ => le_rfl) (hx.1 ▸ hy.1 ▸ huv)
  intro s hs z hz
  have hys : dist (y s) 0 ≤ R := hR (mem_image_of_mem _ hs)
  apply hK.dist_le_mul
  · exact (dist_triangle z (y s) 0).trans (add_le_add hz hys)
  · exact hys.trans (by linarith)

/-- Metzler generators have order-preserving matrix exponentials at nonnegative times. -/
theorem metzler_exp_monotone (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : ∀ i j, i ≠ j → 0 ≤ A i j) (t : ℝ) (ht : 0 ≤ t) :
    Monotone (fun v => NormedSpace.exp (t • A) *ᵥ v) := by
  have hq : Quasimonotone A.mulVec := by
    intro x y i hxy hi
    change (∑ j, A i j * x j) ≤ ∑ j, A i j * y j
    apply Finset.sum_le_sum
    intro j _
    by_cases hij : i = j
    · subst j
      exact le_of_eq (congrArg _ hi)
    · exact mul_le_mul_of_nonneg_left (hxy j) (hA i j hij)
  intro u v huv
  exact solutions_ordered hq A.mulVecLin.toContinuousLinearMap.lipschitzWith
    (Chemlib.Dynamics.LinearSystems.trajectory_globalForward A u).1
        (Chemlib.Dynamics.LinearSystems.trajectory_globalForward A v).1
    huv t ht

/-- A Metzler semigroup leaves the nonnegative orthant invariant. -/
theorem metzler_exp_nonnegative (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : ∀ i j, i ≠ j → 0 ≤ A i j) (t : ℝ) (ht : 0 ≤ t) {v : State n} (hv : 0 ≤ v) :
    0 ≤ NormedSpace.exp (t • A) *ᵥ v := by
  simpa using metzler_exp_monotone A hA t ht hv

/-- The forward omega-limit of a single trajectory, specialized from Mathlib's set omega-limit. -/
def trajectoryOmega (x : ℝ → State n) : Set (State n) :=
  omegaLimit atTop (fun t (_ : Unit) => x t) {()}

private theorem mem_omega {p : State n} : p ∈ trajectoryOmega x ↔ MapClusterPt p atTop x :=
  mem_omegaLimit_singleton_iff_mapClusterPt atTop (fun t (_ : Unit) => x t) () p

/-- The order passes to limits of convergent trajectories. -/
theorem limits_ordered {p q : State n} (hxy : ∀ t ≥ 0, x t ≤ y t)
    (hp : Tendsto x atTop (𝓝 p)) (hq : Tendsto y atTop (𝓝 q)) : p ≤ q :=
  le_of_tendsto_of_tendsto hp hq ((eventually_ge_atTop 0).mono hxy)

/-- Refine any prescribed sequence of observation times using compactness of the closure of
the bounded forward range. The refined times still tend to infinity. -/
private theorem extract_omega (hy : Bornology.IsBounded (y '' Ici 0))
    {τ : ℕ → ℝ} (hτ : Tendsto τ atTop atTop) :
    ∃ q ∈ trajectoryOmega y, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (y ∘ τ ∘ φ) atTop (𝓝 q) := by
  have hmem := (hτ.eventually (eventually_ge_atTop 0)).mono fun k hk =>
    (mem_image_of_mem y hk : (y ∘ τ) k ∈ y '' Ici 0)
  obtain ⟨q, _, φ, hφ, hq⟩ := tendsto_subseq_of_frequently_bounded hy hmem.frequently
  exact ⟨q, mem_omega.mpr (MapClusterPt.of_comp (hτ.comp hφ.tendsto_atTop) hq.mapClusterPt),
    φ, hφ, hq⟩

/-- Every lower accumulation point is dominated by an upper accumulation point obtained
along the same observation times. Only the upper trajectory needs to be bounded. -/
theorem omega_upper_witness (hxy : ∀ t ≥ 0, x t ≤ y t)
    (hy : Bornology.IsBounded (y '' Ici 0)) {p : State n} (hp : p ∈ trajectoryOmega x) :
    ∃ q ∈ trajectoryOmega y, p ≤ q := by
  obtain ⟨τ, hpτ, hτ⟩ := (mem_omega.mp hp).exists_seq_tendsto
  obtain ⟨q, hq, φ, hφ, hyφ⟩ := extract_omega hy hτ
  exact ⟨q, hq, le_of_tendsto_of_tendsto (hpτ.comp hφ.tendsto_atTop) hyφ
    (((hτ.comp hφ.tendsto_atTop).eventually (eventually_ge_atTop 0)).mono fun k hk =>
      hxy (τ (φ k)) hk)⟩

/-- Every upper accumulation point dominates a lower accumulation point along common times. -/
theorem omega_lower_witness (hxy : ∀ t ≥ 0, x t ≤ y t)
    (hx : Bornology.IsBounded (x '' Ici 0)) {q : State n} (hq : q ∈ trajectoryOmega y) :
    ∃ p ∈ trajectoryOmega x, p ≤ q := by
  obtain ⟨τ, hqτ, hτ⟩ := (mem_omega.mp hq).exists_seq_tendsto
  obtain ⟨p, hp, φ, hφ, hxφ⟩ := extract_omega hx hτ
  exact ⟨p, hp, le_of_tendsto_of_tendsto hxφ (hqτ.comp hφ.tendsto_atTop)
    (((hτ.comp hφ.tendsto_atTop).eventually (eventually_ge_atTop 0)).mono fun k hk =>
      hxy (τ (φ k)) hk)⟩

private theorem omega_nonempty (hx : Bornology.IsBounded (x '' Ici 0)) :
    (trajectoryOmega x).Nonempty := by
  obtain ⟨p, hp, _⟩ := extract_omega hx tendsto_natCast_atTop_atTop
  exact ⟨p, hp⟩

private theorem omega_subset_closure : trajectoryOmega x ⊆ closure (x '' Ici 0) := by
  intro p hp
  exact isClosed_closure.mem_of_mapClusterPt (mem_omega.mp hp)
    ((eventually_ge_atTop 0).mono fun t ht => subset_closure (mem_image_of_mem x ht))

/-- For bounded ordered trajectories both the lower and the upper coordinate extrema of
their omega-limits are ordered. The extrema can be attained at different points. -/
theorem omega_coordinate_extrema (hxy : ∀ t ≥ 0, x t ≤ y t)
    (hx : Bornology.IsBounded (x '' Ici 0)) (hy : Bornology.IsBounded (y '' Ici 0)) (i : Fin n) :
    sInf ((fun z => z i) '' trajectoryOmega x) ≤ sInf ((fun z => z i) '' trajectoryOmega y) ∧
    sSup ((fun z => z i) '' trajectoryOmega x) ≤ sSup ((fun z => z i) '' trajectoryOmega y) := by
  have hb := (hx.isCompact_closure.bddBelow_image (continuous_apply i).continuousOn).mono
    (image_mono (omega_subset_closure (x := x)))
  have ha := (hy.isCompact_closure.bddAbove_image (continuous_apply i).continuousOn).mono
    (image_mono (omega_subset_closure (x := y)))
  constructor
  · apply le_csInf ((omega_nonempty hy).image _)
    rintro _ ⟨q, hq, rfl⟩
    obtain ⟨p, hp, hpq⟩ := omega_lower_witness hxy hx hq
    exact (csInf_le hb (mem_image_of_mem _ hp)).trans (hpq i)
  · apply csSup_le ((omega_nonempty hx).image _)
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨q, hq, hpq⟩ := omega_upper_witness hxy hy hp
    exact (hpq i).trans (le_csSup ha (mem_image_of_mem _ hq))

private theorem omega_of_tendsto {p : State n} (hp : Tendsto x atTop (𝓝 p)) :
    trajectoryOmega x = {p} := by
  ext z
  constructor
  · intro hz
    obtain ⟨τ, hzτ, hτ⟩ := (mem_omega.mp hz).exists_seq_tendsto
    exact tendsto_nhds_unique hzτ (hp.comp hτ)
  · rintro rfl
    exact mem_omega.mpr hp.mapClusterPt

/-- In the convergent case, including convergence to equilibria, even the upper extremum
of the lower trajectory is bounded by the lower extremum of the upper trajectory. -/
theorem omega_sup_le_inf_of_convergence {p q : State n} (hxy : ∀ t ≥ 0, x t ≤ y t)
    (hp : Tendsto x atTop (𝓝 p)) (hq : Tendsto y atTop (𝓝 q)) (i : Fin n) :
    sSup ((fun z => z i) '' trajectoryOmega x) ≤ sInf ((fun z => z i) '' trajectoryOmega y) := by
  simpa [omega_of_tendsto hp, omega_of_tendsto hq] using limits_ordered hxy hp hq i

end FormalChem.Dynamics.KamkeComparison
