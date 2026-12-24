/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Gershgorin
public import Mathlib.Topology.LocallyConstant.Algebra

/-!
# Counting eigenvalues in separated Gershgorin discs

Scaling the off-diagonal entries keeps the roots in the original discs. The root
count on a separated union is continuous and hence constant along this path.
-/

public section

namespace Matrix.Gershgorin

noncomputable section

open Polynomial
open scoped Classical

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Sum of the moduli of the off-diagonal entries of row `i`. -/
def rowRadius {K : Type*} [Norm K] (A : Matrix n n K) (i : n) : ℝ :=
  ∑ j ∈ Finset.univ.erase i, ‖A i j‖

/-- Row discs indexed by a chosen subset. -/
def rowDiscs (A : Matrix n n ℂ) (S : Finset n) : Set ℂ :=
  ⋃ i ∈ S, Metric.closedBall (A i i) (rowRadius A i)

/-- Keep the diagonal fixed and scale every off-diagonal entry by the real parameter. -/
private def discHomotopy (A : Matrix n n ℂ) (t : unitInterval) : Matrix n n ℂ :=
  Matrix.of fun i j => if i = j then A i i else (t : ℝ) * A i j

/-- Each moving row disc stays inside the corresponding original disc. -/
private theorem homotopy_disc_subset (A : Matrix n n ℂ) (t : unitInterval) (i : n) :
    Metric.closedBall (discHomotopy A t i i) (rowRadius (discHomotopy A t) i) ⊆
      Metric.closedBall (A i i) (rowRadius A i) := by
  have hr : rowRadius (discHomotopy A t) i ≤ rowRadius A i := by
    apply Finset.sum_le_sum
    intro j hj
    simp only [discHomotopy, Matrix.of_apply, ite_eq_right (Finset.ne_of_mem_erase hj).symm,
      norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg t.property.1]
    exact mul_le_of_le_one_left (norm_nonneg _) t.property.2
  simpa [discHomotopy] using Metric.closedBall_subset_closedBall (x := A i i) hr

private theorem enumerate_roots {m : ℕ} (s : Multiset ℂ) (h : s.card = m) :
    ∃ f : Fin m → ℂ, Finset.univ.val.map f = s := by
  obtain ⟨l, rfl⟩ := Quotient.exists_rep s
  change l.length = m at h
  subst m
  exact ⟨l.get, by rw [Fin.univ_val_map, List.ofFn_get]; rfl⟩

omit [DecidableEq n] in
private theorem roots_linear_product (f : n → ℂ) :
    (∏ i, (X - C (f i))).roots = Finset.univ.val.map f := by
  rw [Polynomial.roots_prod _ _ (Finset.prod_ne_zero_iff.mpr fun i _ => X_sub_C_ne_zero _)]
  simp only [roots_X_sub_C, Multiset.bind_singleton]

/-- Integer counts on two disjoint compact sets containing all roots of a monic family. -/
private theorem continuous_root_count {m : ℕ} (p : unitInterval → ℂ[X])
    (hm : ∀ t, (p t).Monic) (hd : ∀ t, (p t).natDegree = m)
    (hp : ∀ z, Continuous fun t => (p t).eval z)
    {U V : Set ℂ} (hU : IsCompact U) (hV : IsCompact V) (hdis : Disjoint U V)
    (hloc : ∀ t z, z ∈ (p t).roots → z ∈ U ∪ V) :
    Continuous fun t => ((p t).roots.filter (· ∈ U)).card := by
  let K := ↥(U ∪ V)
  let : CompactSpace K := isCompact_iff_compactSpace.mp (hU.union hV)
  let E : Set (unitInterval × (Fin m → K)) :=
    {q | ∀ z : ℂ, (p q.1).eval z = ∏ i, (z - (q.2 i : ℂ))}
  have hE : IsClosed E := by
    simp only [E, Set.ofPred_forall]
    apply isClosed_iInter
    intro z
    apply isClosed_eq ((hp z).comp continuous_fst)
    apply continuous_finsetProd
    intro i _
    exact continuous_const.sub
      (continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd))
  let : CompactSpace E := isCompact_iff_compactSpace.mp hE.isCompact
  let proj : E → unitInterval := fun e => e.val.1
  have heq (e : E) : p (proj e) = ∏ i, (X - C (e.val.2 i : ℂ)) := by
    apply Polynomial.funext
    intro z
    simpa [proj, Polynomial.eval_prod] using e.property z
  have hsurj : Function.Surjective proj := by
    intro t
    obtain ⟨f, hf⟩ := enumerate_roots (p t).roots
      (((IsAlgClosed.splits (p t)).natDegree_eq_card_roots).symm.trans (hd t))
    have hfK (i : Fin m) : f i ∈ U ∪ V := by
      apply hloc t
      rw [← hf]
      exact Multiset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩
    refine ⟨⟨(t, fun i => ⟨f i, hfK i⟩), ?_⟩, rfl⟩
    intro z
    rw [(IsAlgClosed.splits (p t)).eval_eq_prod_roots_of_monic (hm t), ← hf]
    rw [Multiset.map_map]
    rfl
  have hquot := Topology.IsQuotientMap.of_surjective_continuous hsurj
    (show Continuous proj from continuous_fst.comp continuous_subtype_val)
  let W : Set K := Subtype.val ⁻¹' U
  have hw : IsClopen W := by
    refine ⟨hU.isClosed.preimage continuous_subtype_val, ?_⟩
    have hc : Wᶜ = Subtype.val ⁻¹' V := by
      ext x
      exact ⟨fun hx => x.property.resolve_left hx, fun hx hu => Set.disjoint_left.mp hdis hu hx⟩
    rw [← isClosed_compl_iff, hc]
    exact hV.isClosed.preimage continuous_subtype_val
  apply hquot.continuous_iff.mpr
  have he (e : E) : ((p (proj e)).roots.filter (· ∈ U)).card =
      ∑ i, LocallyConstant.charFn ℕ hw (e.val.2 i) := by
    rw [heq, roots_linear_product, Multiset.filter_map, Multiset.card_map]
    simp only [LocallyConstant.coe_charFn, Set.indicator_apply, Pi.one_apply, Finset.sum_boole]
    rfl
  change Continuous (fun e : E => ((p (proj e)).roots.filter (· ∈ U)).card)
  simp_rw [he]
  exact continuous_finsetSum _ fun i _ =>
    (LocallyConstant.charFn ℕ hw).continuous.comp
      ((continuous_apply i).comp (continuous_snd.comp continuous_subtype_val))

private theorem center_mem_disc (A : Matrix n n ℂ) (i : n) :
    A i i ∈ Metric.closedBall (A i i) (rowRadius A i) :=
  Metric.mem_closedBall_self (Finset.sum_nonneg fun _ _ => norm_nonneg _)

/-- A separated union of row discs contains one characteristic root per selected
index, with roots counted at their full algebraic multiplicities. -/
theorem separated_row_discs_count (A : Matrix n n ℂ) (S : Finset n)
    (hdis : Disjoint (rowDiscs A S) (rowDiscs A Sᶜ)) :
    (A.charpoly.roots.filter (· ∈ rowDiscs A S)).card = S.card := by
  let p := fun t => (discHomotopy A t).charpoly
  have hc (T : Finset n) : IsCompact (rowDiscs A T) :=
    T.isCompact_biUnion fun i _ => isCompact_closedBall _ _
  have hp (z : ℂ) : Continuous fun t => (p t).eval z := by
    simp only [p, Matrix.eval_charpoly]
    apply Continuous.matrix_det
    apply continuous_const.sub
    apply continuous_matrix
    intro i j
    by_cases hij : i = j <;> simp [discHomotopy, hij] <;> fun_prop
  have hl (t : unitInterval) (z : ℂ) (hz : z ∈ (p t).roots) :
      z ∈ rowDiscs A S ∪ rowDiscs A Sᶜ := by
    obtain ⟨i, hi⟩ := eigenvalue_mem_ball (A := discHomotopy A t) (μ := z) (by
      rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_toLin']
      exact Polynomial.isRoot_of_mem_roots hz)
    have hi' := homotopy_disc_subset A t i hi
    by_cases h : i ∈ S
    · exact Or.inl (Set.mem_iUnion₂.mpr ⟨i, h, hi'⟩)
    · exact Or.inr (Set.mem_iUnion₂.mpr ⟨i, Finset.mem_compl.mpr h, hi'⟩)
  have hcont := continuous_root_count (m := Fintype.card n) p (fun t => (discHomotopy A t).charpoly_monic)
    (fun t => by simp [p]) hp (hc S) (hc Sᶜ) hdis hl
  have he := TotallyDisconnectedSpace.eq_of_continuous _ hcont 1 0
  have hone : discHomotopy A 1 = A := by
    ext i j
    by_cases h : i = j <;> simp [discHomotopy, h]
  have hzero : discHomotopy A 0 = diagonal (fun i => A i i) := by
    ext i j
    by_cases h : i = j <;> simp [discHomotopy, diagonal, h]
  change ((discHomotopy A 1).charpoly.roots.filter _).card =
    ((discHomotopy A 0).charpoly.roots.filter _).card at he
  rw [hone, hzero, Matrix.charpoly_diagonal, roots_linear_product,
    Multiset.filter_map, Multiset.card_map] at he
  rw [he]
  change (Finset.univ.filter (fun i => A i i ∈ rowDiscs A S)).card = S.card
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h
    by_contra hn
    exact Set.disjoint_left.mp hdis h (Set.mem_iUnion₂.mpr
      ⟨i, Finset.mem_compl.mpr hn, center_mem_disc A i⟩)
  · exact fun hi => Set.mem_iUnion₂.mpr ⟨i, hi, center_mem_disc A i⟩

/-- The same multiplicity count for the column discs, viewed as row discs of the transpose. -/
theorem separated_col_discs_count (A : Matrix n n ℂ) (S : Finset n)
    (hdis : Disjoint (rowDiscs Aᵀ S) (rowDiscs Aᵀ Sᶜ)) :
    (A.charpoly.roots.filter (· ∈ rowDiscs Aᵀ S)).card = S.card := by
  simpa using separated_row_discs_count Aᵀ S hdis

/-- Strict row dominance and a positive diagonal put every real eigenvalue above zero. -/
theorem real_symm_posDef_of_strict_dominant {A : Matrix n n ℝ} (hs : A.IsSymm)
    (hdiag : ∀ i, 0 < A i i) (hdom : ∀ i, rowRadius A i < |A i i|) : A.PosDef := by
  have hA := isHermitian_iff_isSymm.mpr hs
  apply hA.posDef_iff_eigenvalues_pos.mpr
  intro i
  have hroot : hA.eigenvalues i ∈ A.charpoly.roots := by
    rw [hA.roots_charpoly_eq_eigenvalues]
    exact Multiset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩
  obtain ⟨j, hj⟩ := eigenvalue_mem_ball (A := A) (μ := hA.eigenvalues i) (by
    rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_toLin']
    exact Polynomial.isRoot_of_mem_roots hroot)
  have h := (Metric.mem_closedBall.mp hj).trans_lt (hdom j)
  rw [Real.dist_eq, abs_of_pos (hdiag j)] at h
  simpa using (lt_sub_iff_add_lt.mp (abs_lt.mp h).1)

end

end Matrix.Gershgorin
