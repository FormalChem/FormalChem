module

public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.Analysis.Matrix.PosDef
public import Chemlib.Foundations.CourantFischer

/-! # Weyl inequalities for Hermitian eigenvalue perturbation

Eigenvalues are indexed from zero in decreasing order. All norms on vectors and
operators refer to the Euclidean inner product. The index type of the matrix may
be any finite type, including the empty type.

Reference: R. Bhatia, *Matrix Analysis* (1997), Chapter 3.

## Physical Scope
- Quantities use the units and types declared by this module.
- Positivity and regularity hypotheses mark its admissible regime.
- Equations follow the stated coordinates and constitutive conventions.
- Results cover the finite or asymptotic regime in their hypotheses.
- Behavior outside those hypotheses is not inferred by these results.
-/

@[expose] public section

noncomputable section

namespace FormalChem.Foundations.WeylInequalities

open Matrix Module Chemlib.Foundations.CourantFischer
open scoped InnerProductSpace

variable {K n : Type*} [RCLike K] [Fintype n] [DecidableEq n]
local notation "E" => EuclideanSpace K n
local notation "d" => Fintype.card n
local notation "I" => Fin (Fintype.card n)

variable {A B : Matrix n n K} (hA : A.IsHermitian) (hB : B.IsHermitian)

private theorem rayleigh_add (x : E) :
    rayleigh (A + B) x = rayleigh A x + rayleigh B x := by
  change RCLike.re (inner K ((toLpLin 2 2 (A + B)) x) x) / _ = _ + _
  rw [map_add, LinearMap.add_apply, inner_add_left, map_add, add_div]
  rfl

private theorem rayleigh_neg (x : E) : rayleigh (-A) x = -rayleigh A x := by
  change RCLike.re (inner K ((toLpLin 2 2 (-A)) x) x) / _ = -_
  rw [map_neg, LinearMap.neg_apply, inner_neg_left, map_neg, neg_div]
  rfl

private theorem minimizing_space (i : I) :
    ∃ U : Submodule K E, finrank K U = d - i.val ∧
      ∀ x ∈ U, x ≠ 0 → rayleigh A x ≤ hA.eigenvalues₀ i := by
  obtain ⟨U, hdim, hsup⟩ := (courant_fischer_min_max hA i).1
  refine ⟨U, hdim, fun x hx hx0 => hsup ▸ ?_⟩
  exact (subspace_extrema (A := A) U (fun hz => hx0 (by simpa [hz] using hx))).1.2
    ⟨x, hx, hx0, rfl⟩

/-- Weyl's upper sum inequality, with ordinary natural-number index addition. -/
theorem weyl_upper (i j : I) (h : i.val + j.val < d) :
    (hA.add hB).eigenvalues₀ ⟨i.val + j.val, h⟩ ≤ hA.eigenvalues₀ i + hB.eigenvalues₀ j := by
  obtain ⟨U, hU, hu⟩ := minimizing_space hA i
  obtain ⟨V, hV, hv⟩ := minimizing_space hB j
  -- The two minimizing spaces lose at most i + j dimensions in their intersection.
  have hd := Submodule.finrank_sup_add_finrank_inf_eq U V
  have hsup := (U ⊔ V).finrank_le
  rw [finrank_euclideanSpace] at hsup
  obtain ⟨_, ⟨x, hx, hx0, rfl⟩, he⟩ :=
    exists_rayleigh_ge (hA.add hB) ⟨i.val + j.val, h⟩ (U ⊓ V) (by dsimp; omega)
  rw [rayleigh_add] at he
  exact he.trans (add_le_add (hu x hx.1 hx0) (hv x hx.2 hx0))

/-- Negation reverses the decreasing spectral order, including repeated eigenvalues. -/
theorem eigenvalue_neg (i : I) : hA.neg.eigenvalues₀ i = -hA.eigenvalues₀ i.rev := by
  obtain ⟨U, hdim, hu⟩ := minimizing_space hA.neg i
  obtain ⟨_, ⟨x, hx, hx0, rfl⟩, hle⟩ := exists_rayleigh_le hA i.rev U (by
    rw [hdim, Fin.val_rev]; omega)
  have hx' := hu x hx hx0
  rw [rayleigh_neg] at hx'
  obtain ⟨V, hvdim, hinf⟩ := (courant_fischer_max_min hA i.rev).1
  obtain ⟨_, ⟨y, hy, hy0, rfl⟩, hge⟩ := exists_rayleigh_ge hA.neg i V (by
    rw [hvdim, Fin.val_rev]; omega)
  have hy' := (subspace_extrema (A := A) V (fun hz => hy0 (by simpa [hz] using hy))).2.2
    (show rayleigh A y ∈ values A V from ⟨y, hy, hy0, rfl⟩)
  rw [hinf] at hy'
  rw [rayleigh_neg] at hge
  linarith

/-- Weyl's lower sum inequality with zero-based decreasing indices. -/
theorem weyl_lower (i j : I) (h : d - 1 ≤ i.val + j.val) :
    hA.eigenvalues₀ i + hB.eigenvalues₀ j ≤
      (hA.add hB).eigenvalues₀ ⟨i.val + j.val - (d - 1), by omega⟩ := by
  have hij : i.rev.val + j.rev.val < d := by simp only [Fin.val_rev]; omega
  have he := weyl_upper hA.neg hB.neg i.rev j.rev hij
  have hm : -A + -B = -(A + B) := (neg_add A B).symm
  simp only [hm] at he
  rw [eigenvalue_neg (hA.add hB), eigenvalue_neg hA, eigenvalue_neg hB,
    Fin.rev_rev, Fin.rev_rev] at he
  have hk : (⟨i.rev.val + j.rev.val, hij⟩ : I).rev =
      ⟨i.val + j.val - (d - 1), by omega⟩ := by
    apply Fin.ext; simp only [Fin.val_rev]; omega
  rw [hk] at he
  linarith

/-- Every ordered eigenvalue shifts by at least the smallest and at most the largest
eigenvalue of the perturbation. -/
theorem weyl_perturbation_bounds (k : I) :
    hA.eigenvalues₀ k + hB.eigenvalues₀ ⟨d - 1, by have := k.isLt; omega⟩ ≤
        (hA.add hB).eigenvalues₀ k ∧
    (hA.add hB).eigenvalues₀ k ≤ hA.eigenvalues₀ k + hB.eigenvalues₀ ⟨0, by
        have := k.isLt; omega⟩ := by
  constructor
  · simpa using weyl_lower hA hB k ⟨d - 1, by have := k.isLt; omega⟩ (by dsimp; omega)
  · simpa using weyl_upper hA hB k ⟨0, by have := k.isLt; omega⟩ (by dsimp; omega)

open scoped ComplexOrder in
/-- Adding a positive semidefinite perturbation increases each ordered eigenvalue. -/
theorem weyl_monotone (hP : B.PosSemidef) (k : I) :
    hA.eigenvalues₀ k ≤ (hA.add hP.isHermitian).eigenvalues₀ k := by
  let j : I := ⟨d - 1, by have := k.isLt; omega⟩
  have hj : 0 ≤ hP.isHermitian.eigenvalues₀ j := by
    simpa [IsHermitian.eigenvalues] using hP.eigenvalues_nonneg
      ((Fintype.equivOfCardEq (Fintype.card_fin d)) j)
  exact (le_add_of_nonneg_right hj).trans (weyl_perturbation_bounds hA hP.isHermitian k).1

private theorem eigenvalue_abs_le_norm (i : I) :
    |hA.eigenvalues₀ i| ≤ ‖A.toEuclideanLin.toContinuousLinearMap‖ := by
  let b := sortedBasis hA
  have he : A.toEuclideanLin (b i) = (hA.eigenvalues₀ i : K) • b i :=
    (isSymmetric_toEuclideanLin_iff.mpr hA).apply_eigenvectorBasis finrank_euclideanSpace i
  have hb := A.toEuclideanLin.toContinuousLinearMap.le_opNorm (b i)
  change ‖A.toEuclideanLin (b i)‖ ≤ _ at hb
  simpa [he, norm_smul, b.orthonormal.norm_eq_one] using hb

/-- The ordered eigenvalues are 1-Lipschitz in the Euclidean operator norm. -/
theorem weyl_perturbation_norm (k : I) :
    |(hA.add hB).eigenvalues₀ k - hA.eigenvalues₀ k| ≤
      ‖B.toEuclideanLin.toContinuousLinearMap‖ := by
  obtain ⟨hl, hu⟩ := weyl_perturbation_bounds hA hB k
  have hl' := (abs_le.mp (eigenvalue_abs_le_norm hB ⟨d - 1, by have := k.isLt; omega⟩)).1
  have hu' := (abs_le.mp (eigenvalue_abs_le_norm hB ⟨0, by have := k.isLt; omega⟩)).2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem rayleigh_le_first (hn : 0 < d) {x : E} (hx : x ≠ 0) :
    rayleigh A x ≤ hA.eigenvalues₀ ⟨0, hn⟩ := by
  obtain ⟨U, hdim, hu⟩ := minimizing_space hA ⟨0, hn⟩
  have hU : U = ⊤ := Submodule.eq_top_of_finrank_eq (by simpa using hdim)
  exact hu x (hU ▸ Submodule.mem_top) hx

/-- For a nonempty spectrum the operator norm equals the maximum eigenvalue magnitude. -/
theorem operatorNorm_eq_max_abs_eigenvalue [Nonempty n] :
    ‖A.toEuclideanLin.toContinuousLinearMap‖ =
      Finset.univ.sup' Finset.univ_nonempty (fun i => |hA.eigenvalues₀ i|) := by
  let j : I := ⟨0, Fintype.card_pos⟩
  let M := Finset.univ.sup' Finset.univ_nonempty (fun i => |hA.eigenvalues₀ i|)
  have hm (i : I) : |hA.eigenvalues₀ i| ≤ M :=
    Finset.le_sup' (fun j => |hA.eigenvalues₀ j|) (Finset.mem_univ i)
  apply le_antisymm _ (Finset.sup'_le _ _ fun i _ => eigenvalue_abs_le_norm hA i)
  rw [ContinuousLinearMap.norm_eq_iSup_rayleighQuotient _
    (isSymmetric_toEuclideanLin_iff.mpr hA)]
  apply ciSup_le
  intro x
  by_cases hx : x = 0
  · rw [hx, ContinuousLinearMap.rayleighQuotient_apply_zero, abs_zero]
    exact (abs_nonneg _).trans (hm j)
  change |rayleigh A x| ≤ M
  have hhi := rayleigh_le_first hA Fintype.card_pos hx
  have hlo := rayleigh_le_first hA.neg Fintype.card_pos hx
  rw [rayleigh_neg, eigenvalue_neg hA] at hlo
  have hu := (abs_le.mp (hm j)).2
  have hl := (abs_le.mp (hm j.rev)).1
  change rayleigh A x ≤ hA.eigenvalues₀ j at hhi
  change -rayleigh A x ≤ -hA.eigenvalues₀ j.rev at hlo
  exact abs_le.mpr ⟨by linarith, hhi.trans hu⟩

private theorem sum_eigenvalues_trace :
    ∑ i, hA.eigenvalues₀ i = RCLike.re A.trace := by
  rw [hA.trace_eq_sum_eigenvalues, map_sum]
  simp only [RCLike.ofReal_re, IsHermitian.eigenvalues]
  exact ((Fintype.equivOfCardEq (Fintype.card_fin d)).symm.sum_comp hA.eigenvalues₀).symm

/-- The full ordered eigenvalue sum is additive, by trace invariance. -/
theorem lidskii_trace :
    ∑ i, (hA.add hB).eigenvalues₀ i = ∑ i, (hA.eigenvalues₀ i + hB.eigenvalues₀ i) := by
  rw [Finset.sum_add_distrib, sum_eigenvalues_trace, sum_eigenvalues_trace,
    sum_eigenvalues_trace, trace_add, map_add]

/-- Sum of the first `k` entries of a vector in spectral order. -/
def prefixSum {m k : ℕ} (hk : k ≤ m) (f : Fin m → ℝ) : ℝ :=
  ∑ i : Fin k, f (i.castLE hk)

private theorem frame_le {k : ℕ} (hk : k ≤ d) (u : Fin k → E) (hu : Orthonormal K u) :
    ∑ i, RCLike.re (inner K (u i) (A.toEuclideanLin (u i))) ≤ prefixSum hk hA.eigenvalues₀ := by
  let P : Matrix n (Fin k) K := fun a i => u i a
  have hP : Pᴴ * P = 1 := by
    ext i j
    rw [Matrix.one_apply, ← orthonormal_iff_ite.mp hu i j, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct_comm]
    rfl
  let C := Pᴴ * A * P
  let hC : C.IsHermitian := isHermitian_conjTranspose_mul_mul P hA
  have diag (i : Fin k) : C i i = inner K (u i) (A.toEuclideanLin (u i)) := by
    dsimp [C]
    rw [Matrix.mul_assoc, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    rfl
  -- The frame sum is the trace of the compression, whose eigenvalues interlace those of A.
  have ht : ∑ i, RCLike.re (inner K (u i) (A.toEuclideanLin (u i))) =
      ∑ i, hC.eigenvalues₀ ((finCongr (Fintype.card_fin k).symm) i) := by
    rw [Equiv.sum_comp, sum_eigenvalues_trace]
    simp [Matrix.trace, Matrix.diag, diag]
  rw [ht]
  apply Finset.sum_le_sum
  intro i _
  let j := (finCongr (Fintype.card_fin k).symm) i
  have hc := compression_interlacing hA P hP (show d = Fintype.card (Fin k) +
      (d - k) by rw [Fintype.card_fin]; omega) j.rev
  simpa only [ascendingEigenvalue, Fin.rev_rev] using hc.2.trans_eq
    (congrArg hA.eigenvalues₀ (show (⟨j.rev.val + (d - k), _⟩ : I).rev = i.castLE hk by
      apply Fin.ext
      simp only [Fin.val_rev, Fin.val_castLE, Fintype.card_fin, j, finCongr_apply_coe]
      omega))

/-- Ky Fan's maximum principle for orthonormal frames, including the empty frame. -/
theorem ky_fan_maximum {k : ℕ} (hk : k ≤ d) :
    IsGreatest {r | ∃ u : Fin k → E, Orthonormal K u ∧
      ∑ i, RCLike.re (inner K (u i) (A.toEuclideanLin (u i))) = r}
      (prefixSum hk hA.eigenvalues₀) := by
  let b := sortedBasis hA
  constructor
  · refine ⟨fun i => b (i.castLE hk), b.orthonormal.comp _ (Fin.castLE_injective hk), ?_⟩
    apply Finset.sum_congr rfl
    intro i _
    have he := (isSymmetric_toEuclideanLin_iff.mpr hA).apply_eigenvectorBasis
      finrank_euclideanSpace (i.castLE hk)
    change A.toEuclideanLin (b _) = (hA.eigenvalues₀ _ : K) • b _ at he
    rw [he, inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.norm_eq_one]
    simp
  · rintro _ ⟨u, hu, rfl⟩
    exact frame_le hA hk u hu

/-- Ky Fan's eigenvalue sum inequality. -/
theorem ky_fan_sum_le {k : ℕ} (hk : k ≤ d) :
    prefixSum hk (hA.add hB).eigenvalues₀ ≤
      prefixSum hk hA.eigenvalues₀ + prefixSum hk hB.eigenvalues₀ := by
  obtain ⟨u, hu, he⟩ := (ky_fan_maximum (hA.add hB) hk).1
  rw [← he]
  change ∑ i, RCLike.re (inner K (u i) (toLpLin 2 2 (A + B) (u i))) ≤ _
  simp only [map_add, LinearMap.add_apply, inner_add_right, Finset.sum_add_distrib]
  exact add_le_add (frame_le hA hk u hu) (frame_le hB hk u hu)

/-- Lidskii's upper prefix inequalities together with equality of total sums. -/
theorem lidskii_upper_majorization :
    (∀ k (hk : k ≤ d), prefixSum hk (hA.add hB).eigenvalues₀ ≤
      prefixSum hk (fun i => hA.eigenvalues₀ i + hB.eigenvalues₀ i)) ∧
    ∑ i, (hA.add hB).eigenvalues₀ i = ∑ i, (hA.eigenvalues₀ i + hB.eigenvalues₀ i) :=
  ⟨fun _ hk => by simpa [prefixSum, Finset.sum_add_distrib] using ky_fan_sum_le hA hB hk,
    lidskii_trace hA hB⟩

private theorem eigenvalue_mem_spectrum (i : I) : hA.eigenvalues₀ i ∈ spectrum ℝ A := by
  simpa [IsHermitian.eigenvalues] using hA.eigenvalues_mem_spectrum_real
    ((Fintype.equivOfCardEq (Fintype.card_fin d)) i)

private theorem trace_cfc (f : ℝ → ℝ) :
    RCLike.re (cfc f A).trace = ∑ i, f (hA.eigenvalues₀ i) := by
  rw [hA.cfc_eq, IsHermitian.cfc, Unitary.conjStarAlgAut_apply, trace_mul_cycle,
    Unitary.coe_star_mul_self, one_mul, trace_diagonal, map_sum]
  simp only [Function.comp_apply, RCLike.ofReal_re, IsHermitian.eigenvalues]
  exact (Fintype.equivOfCardEq (Fintype.card_fin d)).symm.sum_comp (fun i => f (hA.eigenvalues₀ i))

private theorem clipped_sum {m k : ℕ} (hk : k ≤ m) (hk0 : 0 < k)
    (f : Fin m → ℝ) (hf : Antitone f) :
    let t := f ⟨k - 1, by omega⟩
    (∑ i, max (f i - t) 0) + k * t = prefixSum hk f := by
  intro t
  let s := Finset.univ.map (Fin.castLEEmb hk)
  have outside (i : Fin m) (hi : i ∉ s) : f i ≤ t := by
    have h : k ≤ i.val := by
      by_contra! h
      exact hi (Finset.mem_map.mpr ⟨⟨i.val, h⟩, Finset.mem_univ _, rfl⟩)
    exact hf (show (⟨k - 1, by omega⟩ : Fin m) ≤ i from Fin.le_iff_val_le_val.mpr (by dsimp; omega))
  rw [← Finset.sum_subset (Finset.subset_univ s) (fun i _ hi =>
    max_eq_right (sub_nonpos.mpr (outside i hi))), Finset.sum_map]
  have hin (i : Fin k) : t ≤ f (i.castLE hk) :=
    hf (Fin.le_iff_val_le_val.mpr (by dsimp; omega))
  simp only [Fin.castLEEmb_apply, max_eq_left (sub_nonneg.mpr (hin _)), Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, prefixSum, sub_add_cancel]

private theorem spectral_split (t : ℝ) :
    ∃ (P R : Matrix n n K) (hP : P.IsHermitian) (hR : R.IsHermitian),
      P + R = B ∧ (∀ i, 0 ≤ hP.eigenvalues₀ i) ∧ (∀ i, hR.eigenvalues₀ i ≤ t) ∧
      RCLike.re P.trace = ∑ i, max (hB.eigenvalues₀ i - t) 0 := by
  let p := fun x : ℝ => max (x - t) 0
  let r := fun x : ℝ => min x t
  let P := cfc p B
  let R := cfc r B
  have hp : Continuous p := (continuous_id.sub continuous_const).max continuous_const
  have hr : Continuous r := continuous_id.min continuous_const
  have hP : P.IsHermitian := cfc_predicate p B
  have hR : R.IsHermitian := cfc_predicate r B
  have split : P + R = B := by
    have eqid : (fun x => p x + r x) = id := by
      funext x
      rcases le_total x t with h | h
      · simp [p, r, min_eq_left h, max_eq_right (sub_nonpos.mpr h)]
      · simp [p, r, min_eq_right h, max_eq_left (sub_nonneg.mpr h)]
    rw [show P + R = cfc (fun x => p x + r x) B from
      (cfc_add B p r hp.continuousOn hr.continuousOn).symm, eqid, cfc_id ℝ B hB.isSelfAdjoint]
  have pos (i : I) : 0 ≤ hP.eigenvalues₀ i := by
    have hm := eigenvalue_mem_spectrum hP i
    change _ ∈ spectrum ℝ (cfc p B) at hm
    rw [cfc_map_spectrum p B hB.isSelfAdjoint hp.continuousOn] at hm
    obtain ⟨x, _, hx⟩ := hm
    exact hx ▸ le_max_right (x - t) 0
  have cap (i : I) : hR.eigenvalues₀ i ≤ t := by
    have hm := eigenvalue_mem_spectrum hR i
    change _ ∈ spectrum ℝ (cfc r B) at hm
    rw [cfc_map_spectrum r B hB.isSelfAdjoint hr.continuousOn] at hm
    obtain ⟨x, _, hx⟩ := hm
    exact hx ▸ min_le_right x t
  exact ⟨P, R, hP, hR, split, pos, cap, trace_cfc hB p⟩

/-- Wielandt's selected-index perturbation bound. The indices on the left and on the
first summand on the right are the same arbitrary set, with no consecutiveness assumption. -/
theorem wielandt_sum_le (s : Finset I) :
    ∑ i ∈ s, (hA.add hB).eigenvalues₀ i ≤
      ∑ i ∈ s, hA.eigenvalues₀ i +
        prefixSum (k := s.card) (by simpa using s.card_le_univ) hB.eigenvalues₀ := by
  classical
  by_cases hs : s = ∅
  · subst s
    change (∑ i ∈ (∅ : Finset I), _) ≤ (∑ i ∈ (∅ : Finset I), _) + ∑ i : Fin 0, _
    simp
  have hk : s.card ≤ d := by simpa using s.card_le_univ
  have hk0 := Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp hs)
  -- Cap the spectrum at the smallest of the top s.card eigenvalues. The excess has nonnegative
  -- spectrum.
  let t := hB.eigenvalues₀ ⟨s.card - 1, by omega⟩
  obtain ⟨P, R, hP, hR, split, pos, cap, htrace⟩ := spectral_split hB t
  let μ := (hA.add hP).eigenvalues₀
  have hpos (i : I) : 0 ≤ μ i - hA.eigenvalues₀ i := by
    have lo := (weyl_perturbation_bounds hA hP i).1
    have := pos ⟨d - 1, by have := i.isLt; omega⟩
    exact sub_nonneg.mpr ((le_add_of_nonneg_right this).trans lo)
  have hcap (i : I) : (hA.add hB).eigenvalues₀ i ≤ μ i + t := by
    have hi := (weyl_perturbation_bounds (hA.add hP) hR i).2
    have he : A + P + R = A + B := by rw [add_assoc, split]
    simp only [he] at hi
    let j : I := ⟨0, by have := i.isLt; omega⟩
    calc
      _ ≤ μ i + hR.eigenvalues₀ j := hi
      _ ≤ μ i + t := add_le_add le_rfl (cap j)
  -- Each eigenvalue increases under P, so any selected increases sum to at most tr(P).
  have growth : ∑ i ∈ s, (μ i - hA.eigenvalues₀ i) ≤ RCLike.re P.trace := calc
    _ ≤ ∑ i, (μ i - hA.eigenvalues₀ i) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s) fun i _ _ => hpos i
    _ = _ := by
      rw [Finset.sum_sub_distrib, sum_eigenvalues_trace (hA.add hP), sum_eigenvalues_trace hA,
        trace_add, map_add]; abel
  have htotal := clipped_sum hk hk0 hB.eigenvalues₀ hB.eigenvalues₀_antitone
  rw [htrace] at growth
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ s) => hcap i)
  simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hsum
  rw [Finset.sum_sub_distrib] at growth
  change (∑ i, max (hB.eigenvalues₀ i - t) 0) + s.card * t = _ at htotal
  linarith only [hsum, growth, htotal]

/-- The lower Lidskii majorization in subset form. Taking every subset of a fixed
size also handles the decreasing rearrangement of the oppositely paired sums. -/
theorem lidskii_lower_majorization :
    (∀ s : Finset I, ∑ i ∈ s, (hA.eigenvalues₀ i + hB.eigenvalues₀ i.rev) ≤
      prefixSum (k := s.card) (by simpa using s.card_le_univ) (hA.add hB).eigenvalues₀) ∧
    ∑ i, (hA.eigenvalues₀ i + hB.eigenvalues₀ i.rev) = ∑ i, (hA.add hB).eigenvalues₀ i := by
  constructor
  · intro s
    have he := wielandt_sum_le hB.neg (hA.add hB) s
    have hm : -B + (A + B) = A := by abel
    simp only [hm] at he
    simp_rw [eigenvalue_neg hB] at he
    rw [Finset.sum_neg_distrib] at he
    rw [Finset.sum_add_distrib]
    linarith
  · rw [lidskii_trace hA hB, Finset.sum_add_distrib, Finset.sum_add_distrib]
    exact congrArg (_ + ·) (Equiv.sum_comp Fin.revPerm hB.eigenvalues₀)

/-- Lower partial-sum inequality for the first `k` oppositely paired eigenvalues. -/
theorem lidskii_lower_prefix {k : ℕ} (hk : k ≤ d) :
    prefixSum hk (fun i => hA.eigenvalues₀ i + hB.eigenvalues₀ i.rev) ≤
      prefixSum hk (hA.add hB).eigenvalues₀ := by
  have he := (lidskii_lower_majorization hA hB).1 (Finset.univ.map (Fin.castLEEmb hk))
  have transport {l : ℕ} (hl : l ≤ d) (eq : l = k) :
      prefixSum hl (hA.add hB).eigenvalues₀ = prefixSum hk (hA.add hB).eigenvalues₀ := by
    subst l; rfl
  rw [transport _ (by simp)] at he
  simpa only [Finset.sum_map, Fin.castLEEmb_apply, prefixSum] using he

end FormalChem.Foundations.WeylInequalities
