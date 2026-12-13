/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
import ChemPaperLib.Foundations.Farkas
import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.Analysis.Convex.Cone.Dual

/-! # Strict alternatives for finite real matrices

The obstruction to a strictly positive steady flux for a stoichiometric matrix
`S` is a nonzero nonnegative reaction vector `Sᵀ y`. A positive conservation
law satisfies `Sᵀ y = 0` and can coexist with a positive steady flux, as in
the reversible two-species example below.

## ModelAssumptions

- **Premise structure**: `ModelAssumptions` (2 local fields — `nonnegative`, `strict`; no parent).
- **Physical idealizations**: A finite real stoichiometric matrix describes homogeneous flux
  balance.
- **Validity regime**: The certificate has nonnegative components in `Sᵀ y` with at least one
  strictly positive entry. Flux scale is arbitrary.
- **Failure modes**: If all entries vanish, the certificate is compatible with strictly positive
  steady flux.
- **Regime-independent results**: The transpose pairing identity holds for arbitrary real matrices
  and vectors.
-/

namespace ChemPaperLib.Foundations.MotzkinTransposition

open Matrix
open scoped BigOperators Topology

variable {I J K L : Type*} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

/-- Farkas' inequality alternative with unrestricted unknowns. -/
theorem free_farkas (D : Matrix I J ℝ) (b : I → ℝ) :
    (∃ x, b ≤ D *ᵥ x) ↔
      ∀ y : I → ℝ, (∀ i, 0 ≤ y i) → Dᵀ *ᵥ y = 0 → y ⬝ᵥ b ≤ 0 := by
  classical
  let M := fromCols (-D) D
  have primal : (∃ x, b ≤ D *ᵥ x) ↔
      ∃ z : J ⊕ J → ℝ, (∀ j, 0 ≤ z j) ∧ M *ᵥ z ≤ -b := by
    constructor
    · rintro ⟨x, hx⟩
      let p (j : J) := max (x j) 0
      let n (j : J) := max (-x j) 0
      have hd : p - n = x := by ext j; change max (x j) 0 - max (-x j) 0 = x j; grind
      refine ⟨Sum.elim p n, ?_, ?_⟩
      · rintro (j|j) <;> exact le_max_right ..
      · rw [← hd, mulVec_sub] at hx
        simp only [M, fromCols_mulVec_sumElim, neg_mulVec]
        intro i
        have := hx i
        simp_all only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply]
        linarith
    · rintro ⟨z, _, hz⟩
      refine ⟨z ∘ Sum.inl - z ∘ Sum.inr, ?_⟩
      rw [mulVec_sub]
      simp only [M, fromCols_mulVec, neg_mulVec] at hz
      intro i
      have := hz i
      simp_all only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply]
      linarith
  rw [primal, Farkas.farkas_le]
  simp only [M, transpose_fromCols, fromRows_mulVec, Sum.forall, Sum.elim_inl,
    Sum.elim_inr, transpose_neg, neg_mulVec, Pi.neg_apply, dotProduct_neg, neg_nonneg]
  constructor
  · intro h y hy he
    apply h y hy
    simp [he]
  · intro h y hy ⟨hu, hl⟩
    apply h y hy
    ext j
    exact le_antisymm (hu j) (hl j)

/-- Unrestricted equality multipliers and nonnegative inequality multipliers
whose weighted sum of strict-row multipliers is positive. -/
def Certificate (A : Matrix I J ℝ) (B : Matrix K J ℝ) (C : Matrix L J ℝ) : Prop :=
  ∃ u v w, (∀ i, 0 ≤ u i) ∧ (∀ k, 0 ≤ v k) ∧ (∃ i, 0 < u i) ∧
    Aᵀ *ᵥ u + Bᵀ *ᵥ v + Cᵀ *ᵥ w = 0

omit [Fintype I] [Fintype K] [Fintype L] in
/-- Homogeneity lets one normalize every strict row to a lower bound of one,
including the case of an empty family of strict rows. -/
theorem normalize_strict [Finite I] (A : Matrix I J ℝ) (B : Matrix K J ℝ) (C : Matrix L J ℝ) :
    (∃ x, (∀ i, 0 < (A *ᵥ x) i) ∧ (∀ k, 0 ≤ (B *ᵥ x) k) ∧ C *ᵥ x = 0) ↔
    ∃ x, (∀ i, 1 ≤ (A *ᵥ x) i) ∧ (∀ k, 0 ≤ (B *ᵥ x) k) ∧ C *ᵥ x = 0 := by
  let := Fintype.ofFinite I
  classical
  constructor
  · rintro ⟨x, ha, hb, hc⟩
    let t := ∑ i, ((A *ᵥ x) i)⁻¹
    have ht : 0 ≤ t := Finset.sum_nonneg fun i _ => (inv_pos.mpr (ha i)).le
    refine ⟨t • x, ?_, ?_, by simp [mulVec_smul, hc]⟩
    · intro i
      simp only [mulVec_smul, Pi.smul_apply, smul_eq_mul]
      exact (inv_le_iff_one_le_mul₀ (ha i)).1 (Finset.single_le_sum
        (fun k _ => (inv_pos.mpr (ha k)).le) (Finset.mem_univ i))
    · intro k
      simpa [mulVec_smul] using mul_nonneg ht (hb k)
  · rintro ⟨x, ha, hb, hc⟩
    exact ⟨x, fun i => zero_lt_one.trans_le (ha i), hb, hc⟩

/-- Motzkin's transposition theorem. Exactly one of the homogeneous mixed
system and its transposed certificate is feasible. -/
theorem motzkin_transposition (A : Matrix I J ℝ) (B : Matrix K J ℝ) (C : Matrix L J ℝ) :
    (∃ x, (∀ i, 0 < (A *ᵥ x) i) ∧ (∀ k, 0 ≤ (B *ᵥ x) k) ∧ C *ᵥ x = 0) ↔
      ¬ Certificate A B C := by
  classical
  let D := fromRows A (fromRows B (fromRows C (-C)))
  let b : I ⊕ K ⊕ L ⊕ L → ℝ := Sum.elim 1 0
  have primal (x : J → ℝ) : b ≤ D *ᵥ x ↔
      (∀ i, 1 ≤ (A *ᵥ x) i) ∧ (∀ k, 0 ≤ (B *ᵥ x) k) ∧ C *ᵥ x = 0 := by
    change (∀ i, b i ≤ (D *ᵥ x) i) ↔ _
    simp [b, D, fromRows_mulVec, Sum.forall, funext_iff, neg_mulVec]
    grind
  rw [normalize_strict]
  simp_rw [← primal]
  rw [free_farkas]
  have split (u : I → ℝ) (v : K → ℝ) (p n : L → ℝ) :
      Dᵀ *ᵥ Sum.elim u (Sum.elim v (Sum.elim p n)) =
      Aᵀ *ᵥ u + Bᵀ *ᵥ v + Cᵀ *ᵥ (p - n) := by
    simp [D, transpose_fromRows, mulVec_sub, transpose_neg, neg_mulVec]
    abel
  have eval (y : I ⊕ K ⊕ L ⊕ L → ℝ) : y ⬝ᵥ b = ∑ i, y (.inl i) := by
    simp [dotProduct, b, Fintype.sum_sum_type]
  constructor
  · intro h ⟨u,v,w,hu,hv,⟨i,hi⟩,he⟩
    let p (l : L) := max (w l) 0
    let n (l : L) := max (-w l) 0
    have hd : p - n = w := by ext l; change max (w l) 0 - max (-w l) 0 = w l; grind
    let y := Sum.elim u (Sum.elim v (Sum.elim p n))
    have hh := h y (by rintro (i|k|l|l); exacts [hu i, hv k, le_max_right .., le_max_right ..])
      (by rw [show y = _ from rfl, split, hd]; exact he)
    rw [eval] at hh
    exact (not_lt_of_ge hh) (Finset.sum_pos' (fun j _ => hu j) ⟨i, Finset.mem_univ _, hi⟩)
  · intro h y hy he
    rw [eval]
    by_contra! hp
    apply h
    let u := y ∘ Sum.inl
    let v := y ∘ Sum.inr ∘ Sum.inl
    let p := y ∘ Sum.inr ∘ Sum.inr ∘ Sum.inl
    let n := y ∘ Sum.inr ∘ Sum.inr ∘ Sum.inr
    refine ⟨u,v,p-n,fun i => hy _,fun k => hy _, ?_, ?_⟩
    · by_contra! hn
      exact hp.not_ge (Finset.sum_nonpos fun i _ => hn i)
    · rw [← split]
      convert he using 2
      ext (i|k|l|l) <;> rfl

/-- Gordan's alternative over the reals. -/
theorem gordan (A : Matrix I J ℝ) :
    (∃ x, ∀ i, 0 < (A *ᵥ x) i) ↔
      ¬ ∃ u, (∀ i, 0 ≤ u i) ∧ (∃ i, 0 < u i) ∧ Aᵀ *ᵥ u = 0 := by
  simpa [Certificate] using
    motzkin_transposition A (0 : Matrix Empty J ℝ) (0 : Matrix Empty J ℝ)

/-- A kernel vector can cover a specified coordinate exactly when no
nonnegative row-space vector is positive there. -/
theorem coordinate_alternative (A : Matrix I J ℝ) (j : J) :
    (∃ x, (∀ k, 0 ≤ x k) ∧ 0 < x j ∧ A *ᵥ x = 0) ↔
      ¬ ∃ y, (∀ k, 0 ≤ (Aᵀ *ᵥ y) k) ∧ 0 < (Aᵀ *ᵥ y) j := by
  classical
  constructor
  · rintro ⟨x,hx,hj,he⟩ ⟨y,hy,hp⟩
    have h : 0 < (Aᵀ *ᵥ y) ⬝ᵥ x := Finset.sum_pos'
      (fun k _ => mul_nonneg (hy k) (hx k)) ⟨j, Finset.mem_univ _, mul_pos hp hj⟩
    simp [mulVec_transpose, ← dotProduct_mulVec, he] at h
  · intro h
    let E := replicateRow Unit (Pi.single j (1 : ℝ))
    obtain ⟨x, hstrict, hweak, hker⟩ :=
      (motzkin_transposition E (1 : Matrix J J ℝ) A).2 (by
        rintro ⟨u, v, w, _, hv, ⟨i, hi⟩, he⟩
        have row (k : J) : (Aᵀ *ᵥ (-w)) k = ((Pi.single j (1 : ℝ) : J → ℝ) k) * u () + v k := by
          have hk := congrFun he k
          simp [E, mulVec, dotProduct, replicateRow] at hk ⊢
          linarith
        apply h
        refine ⟨-w, fun k => ?_, ?_⟩
        · rw [row]
          by_cases hk : k = j <;> simp [hk, hv, add_nonneg hi.le (hv j)]
        · rw [row, Pi.single_eq_same, one_mul]
          exact add_pos_of_pos_of_nonneg hi (hv j))
    exact ⟨x, by simpa using hweak, by simpa [E, mulVec, replicateRow] using hstrict (), hker⟩

/-- Tucker strict complementarity: nonnegative orthogonal vectors in the
kernel and row space together cover every coordinate. -/
theorem tucker (A : Matrix I J ℝ) :
    ∃ x y, A *ᵥ x = 0 ∧ (∀ j, 0 ≤ x j) ∧ (∀ j, 0 ≤ (Aᵀ *ᵥ y) j) ∧
      ∀ j, 0 < x j + (Aᵀ *ᵥ y) j ∧ x j * (Aᵀ *ᵥ y) j = 0 := by
  classical
  have localPair (j : J) : ∃ x y, A *ᵥ x = 0 ∧ (∀ k, 0 ≤ x k) ∧
      (∀ k, 0 ≤ (Aᵀ *ᵥ y) k) ∧ 0 < x j + (Aᵀ *ᵥ y) j := by
    by_cases hd : ∃ y, (∀ k, 0 ≤ (Aᵀ *ᵥ y) k) ∧ 0 < (Aᵀ *ᵥ y) j
    · obtain ⟨y,hy,hj⟩ := hd
      exact ⟨0,y,by simp,fun _ => le_rfl,hy,by simpa using hj⟩
    · obtain ⟨x,hx,hj,he⟩ := (coordinate_alternative A j).2 hd
      exact ⟨x,0,he,hx,by simp,by simpa using hj⟩
  choose x y he hx hy hp using localPair
  let X := ∑ j, x j
  let Y := ∑ j, y j
  have he' : A *ᵥ X = 0 := by simp [X, mulVec_sum, he]
  have hx' (j) : 0 ≤ X j := by
    simpa [X, Finset.sum_apply] using Finset.sum_nonneg (s := Finset.univ) (fun k _ => hx k j)
  have hy' (j) : 0 ≤ (Aᵀ *ᵥ Y) j := by
    simpa [Y, mulVec_sum, Finset.sum_apply] using
      Finset.sum_nonneg (s := Finset.univ) (fun k _ => hy k j)
  have horth : X ⬝ᵥ (Aᵀ *ᵥ Y) = 0 := by
    rw [dotProduct_comm, mulVec_transpose, ← dotProduct_mulVec, he', dotProduct_zero]
  refine ⟨X,Y,he',hx',hy',fun j => ⟨?_, ?_⟩⟩
  · simpa [X,Y,mulVec_sum,Finset.sum_apply,Finset.sum_add_distrib] using
      Finset.sum_pos' (fun k (_ : k ∈ Finset.univ) => add_nonneg (hx k j) (hy k j))
        ⟨j, Finset.mem_univ _, hp j⟩
  · exact (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => mul_nonneg (hx' k) (hy' k))).1
      horth j (Finset.mem_univ _)

/-- Stiemke's alternative for strictly positive real kernel vectors. -/
theorem stiemke (A : Matrix I J ℝ) :
    (∃ x, (∀ j, 0 < x j) ∧ A *ᵥ x = 0) ↔
      ¬ ∃ y, (∀ k, 0 ≤ (Aᵀ *ᵥ y) k) ∧ ∃ j, 0 < (Aᵀ *ᵥ y) j := by
  constructor
  · rintro ⟨x,hx,he⟩ ⟨y,hy,j,hj⟩
    exact (coordinate_alternative A j).1 ⟨x, fun k => (hx k).le, hx j, he⟩ ⟨y,hy,hj⟩
  · intro h
    obtain ⟨x,y,he,_,hy,hp⟩ := tucker A
    refine ⟨x,fun j => ?_,he⟩
    have hz := le_of_not_gt fun hj => h ⟨y,hy,j,hj⟩
    linarith [(hp j).1]

/-- A strictly positive steady flux exists iff every nonnegative reaction
potential difference vanishes. -/
theorem positive_flux_iff (S : Matrix I J ℝ) :
    (∃ v, (∀ j, 0 < v j) ∧ S *ᵥ v = 0) ↔
      ∀ y, (∀ j, 0 ≤ (Sᵀ *ᵥ y) j) → Sᵀ *ᵥ y = 0 := by
  rw [stiemke]
  simp [funext_iff]
  grind

/-- The species-side alternative characterizes positive conservation laws. -/
theorem positive_conservation_iff (S : Matrix I J ℝ) :
    (∃ m, (∀ i, 0 < m i) ∧ Sᵀ *ᵥ m = 0) ↔
      ∀ v, (∀ i, 0 ≤ (S *ᵥ v) i) → S *ᵥ v = 0 := by
  simpa using positive_flux_iff Sᵀ

/-- The reversible network X ⇌ Y conserves total mass and admits a
strictly positive steady flux in both directions. -/
theorem reversible_coexistence :
    ∃ S : Matrix (Fin 2) (Fin 2) ℝ, S ≠ 0 ∧
      (∃ m, (∀ i, 0 < m i) ∧ Sᵀ *ᵥ m = 0) ∧
      (∃ v, (∀ j, 0 < v j) ∧ S *ᵥ v = 0) := by
  let S : Matrix (Fin 2) (Fin 2) ℝ := fun i j => if i = j then -1 else 1
  have h : S *ᵥ 1 = 0 := by
    ext i
    fin_cases i <;> norm_num [S,mulVec,dotProduct,Fin.sum_univ_two]
  have ht : Sᵀ = S := by
    ext i j
    change (if j = i then (-1 : ℝ) else 1) = (if i = j then -1 else 1)
    grind
  exact ⟨S, fun he => by
    have := congrFun (congrFun he 0) 0
    norm_num [S] at this, ⟨1,fun _ => zero_lt_one,ht ▸ h⟩,1,fun _ => zero_lt_one,h⟩

/-- Conditions on a proposed potential that obstruct positive steady flux. -/
structure ModelAssumptions (S : Matrix I J ℝ) (y : I → ℝ) : Prop where
  nonnegative : ∀ j, 0 ≤ (Sᵀ *ᵥ y) j
  strict : ∃ j, 0 < (Sᵀ *ᵥ y) j

/-- Both sign conditions on the observed potential exclude a positive flux. -/
theorem modelAssumptions_bridge (S : Matrix I J ℝ) (y : I → ℝ) (h : ModelAssumptions S y) :
    ¬ ∃ v, (∀ j, 0 < v j) ∧ S *ᵥ v = 0 :=
  fun hv => (stiemke S).1 hv ⟨y,h.nonnegative,h.strict⟩

/-- Unit production with unit potential satisfies both model assumptions. -/
theorem modelAssumptions_satisfiable :
    ∃ (S : Matrix Unit Unit ℝ) (y : Unit → ℝ), ModelAssumptions S y :=
  ⟨1,1,by constructor <;> simp⟩

omit [Fintype I] in
/-- A closed convex cone separates each exterior point by a continuous
linear functional strictly negative at that point. -/
theorem closed_cone_separation (C : ProperCone ℝ (I → ℝ)) (b : I → ℝ) :
    b ∉ C ↔ ∃ f : StrongDual ℝ (I → ℝ), (∀ x ∈ C, 0 ≤ f x) ∧ f b < 0 :=
  ⟨C.hyperplane_separation_point, fun ⟨_,hf,hb⟩ h => hb.not_ge (hf b h)⟩

/-- For a generator matrix the separating functionals are precisely the
solutions of the strict transposed system. -/
theorem cone_separation (A : Matrix I J ℝ) (b : I → ℝ) :
    (¬ ∃ x, (∀ j, 0 ≤ x j) ∧ A *ᵥ x = b) ↔
      ∃ y, (∀ j, 0 ≤ (Aᵀ *ᵥ y) j) ∧ y ⬝ᵥ b < 0 := by
  rw [Farkas.farkas_eq]
  push Not
  rfl

/-- Cone generated by the columns, with no independence or rank assumption. -/
def columnCone (A : Matrix I J ℝ) : Set (I → ℝ) :=
  {b | ∃ x, (∀ j, 0 ≤ x j) ∧ A *ᵥ x = b}

omit [Fintype I] in
/-- Relative interior is taken in the actual affine span, also for
rank-deficient generators and the zero cone. -/
theorem relative_interior_iff (A : Matrix I J ℝ) (b : I → ℝ) :
    b ∈ intrinsicInterior ℝ (columnCone A) ↔ ∃ x, (∀ j, 0 < x j) ∧ A *ᵥ x = b := by
  classical
  let H := affineSpan ℝ (columnCone A)
  constructor
  · rintro ⟨q,hq,rfl⟩
    have h0 : (0 : I → ℝ) ∈ H := subset_affineSpan ℝ _ (show 0 ∈ columnCone A from
      ⟨0,fun _ => le_rfl,by simp⟩)
    have h1 : A *ᵥ 1 ∈ H := subset_affineSpan ℝ _ (show A *ᵥ 1 ∈ columnCone A from
      ⟨1,fun _ => zero_le_one,rfl⟩)
    let f (t : ℝ) : H := ⟨(-t) • (A *ᵥ 1) + q.val, by
      simpa using H.smul_vsub_vadd_mem (-t) h1 h0 q.property⟩
    have hf : Continuous f := Continuous.subtype_mk (by fun_prop) _
    have hf0 : f 0 = q := Subtype.ext (by simp [f])
    have hev : ∀ᶠ t in 𝓝 (0:ℝ), (f t).val ∈ columnCone A :=
      (hf.continuousAt.tendsto) (by rw [hf0]; exact mem_interior_iff_mem_nhds.1 hq)
    obtain ⟨t,ht,x,hx,he⟩ := ((frequently_gt_nhds (0:ℝ)).and_eventually hev).exists
    refine ⟨x + t • (1 : J → ℝ),fun j => ?_, ?_⟩
    · simpa using add_pos_of_nonneg_of_pos (hx j) ht
    · rw [mulVec_add, mulVec_smul, he]
      change (-t) • (A *ᵥ 1) + q.val + t • (A *ᵥ 1) = _
      simp [neg_smul,add_comm,add_left_comm]
  · rintro ⟨x,hx,rfl⟩
    let F := A.mulVecLin
    have hH : H ≤ (LinearMap.range F).toAffineSubspace := by
      apply affineSpan_le.mpr
      rintro _ ⟨z,_,rfl⟩
      exact ⟨z,rfl⟩
    let g (q : H) : LinearMap.range F := ⟨q.val,hH q.property⟩
    have hg : Continuous g := continuous_subtype_val.subtype_mk _
    let U := {z : J → ℝ | ∀ j, 0 < z j}
    have hU : IsOpen U := by
      change IsOpen {z : J → ℝ | ∀ j, 0 < z j}
      simp_rw [Set.ofPred_forall]
      exact isOpen_iInter_of_finite fun j => isOpen_lt continuous_const (continuous_apply j)
    have ho := F.rangeRestrict.isOpenMap_of_finiteDimensional F.surjective_rangeRestrict U hU
    let q : H := ⟨A *ᵥ x,subset_affineSpan ℝ _ (show A *ᵥ x ∈ columnCone A from
      ⟨x,fun j => (hx j).le,rfl⟩)⟩
    refine ⟨q, mem_interior_iff_mem_nhds.2 ?_,rfl⟩
    apply Filter.mem_of_superset ((ho.preimage hg).mem_nhds
      (show g q ∈ F.rangeRestrict '' U from ⟨x,hx,rfl⟩))
    rintro a ⟨z,hz,he⟩
    exact ⟨z,fun j => (hz j).le,congrArg Subtype.val he⟩

/-- Strict Farkas characterization of relative interior. A dual functional
nonnegative on all generators can vanish at the point only if it vanishes on
every generator. -/
theorem strict_farkas_relative_interior (A : Matrix I J ℝ) (b : I → ℝ) :
    b ∈ intrinsicInterior ℝ (columnCone A) ↔
      ∀ y, (∀ j, 0 ≤ (Aᵀ *ᵥ y) j) → y ⬝ᵥ b ≤ 0 →
        Aᵀ *ᵥ y = 0 ∧ y ⬝ᵥ b = 0 := by
  classical
  let N := replicateCol Unit (-b)
  let M := fromCols A N
  have nb (z : Unit → ℝ) : N *ᵥ z = -(z () • b) := by
    ext i
    simp [N,mulVec,dotProduct,replicateCol,mul_comm]
  have nt (y : I → ℝ) : (Nᵀ *ᵥ y) () = -(y ⬝ᵥ b) := by
    simp [N,mulVec,dotProduct,replicateCol,Finset.sum_neg_distrib,mul_comm]
  rw [relative_interior_iff]
  have eqv : (∃ x, (∀ j, 0 < x j) ∧ A *ᵥ x = b) ↔
      ∃ z, (∀ j, 0 < z j) ∧ M *ᵥ z = 0 := by
    constructor
    · rintro ⟨x,hx,he⟩
      refine ⟨Sum.elim x 1, ?_, ?_⟩
      · rintro (j|_); exacts [hx j,zero_lt_one]
      · simp [M, nb, he]
    · rintro ⟨z,hz,he⟩
      let t := z (.inr ())
      have ht : 0 < t := hz _
      have hb : A *ᵥ (z ∘ Sum.inl) = t • b := by
        apply eq_of_sub_eq_zero
        simpa [M,fromCols_mulVec,nb,sub_eq_add_neg,t] using he
      exact ⟨t⁻¹ • (z ∘ Sum.inl),fun j => mul_pos (inv_pos.mpr ht) (hz _),
        by simp [mulVec_smul,hb,smul_smul,ht.ne']⟩
  rw [eqv,positive_flux_iff]
  simp [M,transpose_fromCols,fromRows_mulVec,Sum.forall,funext_iff,nt]
end ChemPaperLib.Foundations.MotzkinTransposition
