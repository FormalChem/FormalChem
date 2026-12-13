/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
import ChemPaperLib.Structure.AdjacencySpectrum
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Hamiltonian.Perm
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Matching

/-! # The Sachs coefficient theorem and the Coulson integral for molecular graphs

For the adjacency polynomial `det(XI − A)`, `sachs_coeff` expresses the coefficient of
`X^(n-k)` as the sum of `(-1)^p * 2^c` over elementary figures on all k-vertex subsets.
Here `p` counts components and `c` counts polygon components of length at least three.

A cyclic permutation describes a polygon up to cyclic rotation. The set `{c, c⁻¹}` also
forgets its orientation. For a two-vertex component both directions give the same transposition.
`mem_sachsFigures_iff` characterizes the figures by disjoint supports, coverage and adjacency.
`orientationEquiv` reconstructs every supported Leibniz permutation from the independent
direction choices. Its fiber cardinality and the permutation sign give the coefficient formula.

The first four coefficients count empty figures, loops, edges and triangles. On bipartite
skeletons every supported permutation exchanges the two color classes. In a forest all
components of a figure are edges, and the coefficients count matchings. The constant term
on an even-order graph separates the contribution of perfect matchings (Kekulé structures)
from figures containing cycles. The examples compute the polynomials of the triangle,
butadiene, cyclobutadiene and benzene, and enumerate benzene's two perfect matchings.

`coulson_integral_sachsPolynomial` computes graph energy from the logarithmic derivative
of the Sachs polynomial on the imaginary axis. The real spectral factorization and bipartite
pairing use `ChemPaperLib.Structure.AdjacencySpectrum`.

Reference: H. Sachs, *Beziehungen zwischen den in einem Graphen enthaltenen Kreisen und seinem
charakteristischen Polynom*, Publ. Math. Debrecen 11 (1964), 119–134; C. A. Coulson,
*On the calculation of the energy in unsaturated hydrocarbon molecules*, Proc. Cambridge Philos.
Soc. 36 (1940), 201–203.
-/

namespace ChemPaperLib.Structure.SachsTheorem

open Finset Matrix SimpleGraph
open ChemPaperLib.Structure.AdjacencySpectrum

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-! ## The characteristic polynomial of a molecular graph -/

/-- The characteristic polynomial `χ_G(λ) = det(λ • 1 − A(G))` of the molecular graph `G`. -/
def charPoly : Polynomial ℝ := (G.adjMatrix ℝ).charpoly

theorem charPoly_monic : (charPoly G).Monic := Matrix.charpoly_monic _

@[simp] theorem charPoly_natDegree : (charPoly G).natDegree = Fintype.card V :=
  Matrix.charpoly_natDegree_eq_dim _

/-! ## The Sachs coefficient theorem

Expanding `χ_G(λ) = det(λ • 1 − A(G))` along Leibniz's permutation formula gives, coefficient by
coefficient, the signed principal-minor sum below. Each principal minor is in turn a sum over the
permutations of its vertex set; because the adjacency matrix has zero diagonal, every permutation
with a fixed point contributes `0`, so only fixed-point-free permutations survive. The disjoint
cycles of such a permutation (all of length `≥ 2`) are exactly the connected components of a Sachs
elementary figure: a `2`-cycle is an isolated edge `K₂` and an `m`-cycle (`m ≥ 3`) is a cycle `Cₘ`
carried by its two orientations. -/

/-- **Sachs coefficient theorem (principal-minor form).** The coefficient `aₖ` of `λ^(n−k)` in the
characteristic polynomial equals `(−1)^k` times the sum of all `k × k` principal minors of the
adjacency matrix. Each principal minor is, by `principalMinor_eq_leibniz`, a signed count of the
Sachs elementary figures spanning the corresponding `k` vertices. -/
theorem sachs_coeff_eq_sum_principalMinor (k : ℕ) (hk : k ≤ Fintype.card V) :
    (charPoly G).coeff (Fintype.card V - k) =
      (-1 : ℝ) ^ k * ∑ s ∈ (univ : Finset V).powersetCard k,
        ((G.adjMatrix ℝ).submatrix (Subtype.val : s → V) (Subtype.val : s → V)).det :=
  Matrix.charpoly_coeff_eq_sum_minors _ k hk

omit [Fintype V] in
/-- **Leibniz expansion of a principal minor.** The `k × k` principal minor on a vertex set `s` is
the signed sum, over all permutations `σ` of `s`, of the products `∏_v A(G)_{σ(v), v}`. -/
theorem principalMinor_eq_leibniz (s : Finset V) :
    ((G.adjMatrix ℝ).submatrix (Subtype.val : s → V) (Subtype.val : s → V)).det =
      ∑ σ : Equiv.Perm s, (Equiv.Perm.sign σ : ℝ) *
        ∏ v : s, (G.adjMatrix ℝ) (σ v : V) (v : V) := by
  rw [Matrix.det_apply']
  simp only [Matrix.submatrix_apply]

omit [Fintype V] in
/-- A permutation with a fixed point contributes zero to the Leibniz expansion of a principal
minor: the adjacency matrix has zero diagonal. Hence only fixed-point-free permutations — the
Sachs elementary figures — survive. -/
theorem leibniz_fixedPoint_term_zero (s : Finset V) {σ : Equiv.Perm s} {v : s} (hv : σ v = v) :
    (Equiv.Perm.sign σ : ℝ) * ∏ w : s, (G.adjMatrix ℝ) (σ w : V) (w : V) = 0 := by
  apply mul_eq_zero_of_right
  refine Finset.prod_eq_zero (Finset.mem_univ v) ?_
  rw [hv]
  simp

/-- **Sachs sign rule.** The sign of a fixed-point-free permutation on `k = card α` points with
`p = #cycles` cycles equals `(−1)^(k − p)`. Combined with the global `(−1)^k` factor of
`sachs_coeff_eq_sum_principalMinor`, this yields the Sachs weight `(−1)^p` of an elementary figure
with `p` components. -/
theorem sign_eq_of_fixedPointFree {α : Type*} [Fintype α] [DecidableEq α] {σ : Equiv.Perm α}
    (hσ : ∀ x, σ x ≠ x) :
    Equiv.Perm.sign σ = (-1 : ℤˣ) ^ (Fintype.card α - Multiset.card σ.cycleType) := by
  have hsupp : σ.support = Finset.univ :=
    Finset.eq_univ_iff_forall.mpr fun x => Equiv.Perm.mem_support.mpr (hσ x)
  have hsum : σ.cycleType.sum = Fintype.card α := by
    rw [Equiv.Perm.sum_cycleType, hsupp, Finset.card_univ]
  have hp : Multiset.card σ.cycleType ≤ Fintype.card α := by
    rw [← hsum]
    simpa using Multiset.card_nsmul_le_sum (s := σ.cycleType) (a := 1)
      (fun x hx => le_trans one_le_two (Equiv.Perm.two_le_of_mem_cycleType hx))
  have hk2 : Fintype.card α + Multiset.card σ.cycleType
      = (Fintype.card α - Multiset.card σ.cycleType) + 2 * Multiset.card σ.cycleType := by omega
  rw [Equiv.Perm.sign_of_cycleType, hsum, hk2, pow_add, pow_mul]
  simp

section Decomposition

open Equiv Equiv.Perm

/-- A component without a preferred direction. The two directions of a transposition coincide. -/
def directions (c : Perm V) : Finset (Perm V) := {c, c⁻¹}

/-- Disjoint cycle factors with the orientation on each factor forgotten. -/
def components (p : Perm V) : Finset (Finset (Perm V)) :=
  p.cycleFactorsFinset.image directions

/-- An edge-supported permutation. Looplessness forces every vertex to move. -/
def orientedFigures : Finset (Perm V) :=
  univ.filter fun p => ∀ x, G.Adj (p x) x

/-- Elementary spanning figures, represented by their unordered cycle components. -/
def sachsFigures : Finset (Finset (Finset (Perm V))) :=
  (orientedFigures G).image components

/-- Number of components with two distinct orientations. -/
def cycleCount (F : Finset (Finset (Perm V))) : ℕ := (F.filter fun t => t.card = 2).card

@[simp] private theorem directions_inv (c : Perm V) : directions c⁻¹ = directions c := by
  simp [directions, Finset.pair_comm]

private theorem directions_eq_of_mem {c d : Perm V} (h : d ∈ directions c) :
    directions d = directions c := by
  rcases (show d = c ∨ d = c⁻¹ by simpa [directions] using h) with rfl | rfl <;> simp

private theorem factor_unique {p c d : Perm V} (hc : c ∈ p.cycleFactorsFinset)
    (hd : d ∈ p.cycleFactorsFinset) (h : directions c = directions d) : c = d := by
  by_contra hne
  have hdis := (p.cycleFactorsFinset_pairwise_disjoint hc hd hne).disjoint_support
  have hmem : c ∈ directions d := h ▸ (by simp [directions])
  rcases (show c = d ∨ c = d⁻¹ by simpa [directions] using hmem) with eq | eq
  · exact hne eq
  · rw [eq, support_inv] at hdis
    obtain ⟨x, hx⟩ := (mem_cycleFactorsFinset_iff.mp hd).1.nonempty_support
    exact Finset.disjoint_left.mp hdis hx hx

private def factorAt (p : Perm V) (t : Finset (Perm V)) (ht : t ∈ components p) : Perm V :=
  (Finset.mem_image.mp ht).choose

private theorem factorAt_spec (p : Perm V) (t : Finset (Perm V)) (ht : t ∈ components p) :
    factorAt p t ht ∈ p.cycleFactorsFinset ∧ directions (factorAt p t ht) = t :=
  (Finset.mem_image.mp ht).choose_spec

private theorem supported_of_components_eq {p q : Perm V} (h : components q = components p)
    (hp : p ∈ orientedFigures G) : q ∈ orientedFigures G := by
  have he := (Finset.mem_filter.mp hp).2
  apply Finset.mem_filter.mpr ⟨mem_univ _, ?_⟩
  intro x
  have hx : x ∈ p.support := Equiv.Perm.mem_support.mpr (he x).ne
  obtain ⟨c, hc, hxc⟩ := mem_support_iff_mem_support_of_mem_cycleFactorsFinset.mp hx
  have ht : directions c ∈ components q := h ▸ Finset.mem_image_of_mem _ hc
  obtain ⟨d, hd, heq⟩ := Finset.mem_image.mp ht
  have hm : d ∈ directions c := heq ▸ (by simp [directions])
  have hca := (mem_cycleFactorsFinset_iff.mp hc).2
  have hda := (mem_cycleFactorsFinset_iff.mp hd).2
  rcases (show d = c ∨ d = c⁻¹ by simpa [directions] using hm) with rfl | rfl
  · rw [← hda x hxc, hca x hxc]
    exact he x
  · have hx' : x ∈ c⁻¹.support := by simpa using hxc
    rw [← hda x hx']
    apply Adj.symm
    have hh := he (c⁻¹ x)
    rw [← hca _ (by simpa using (apply_mem_support (f := c⁻¹)).mpr hx')] at hh
    simpa using hh

/-- Choose one direction independently in each component. -/
abbrev Orientations (F : Finset (Finset (Perm V))) := (t : F) → ↥t.val

private def readDirections (p : Perm V) {F : Finset (Finset (Perm V))}
    (h : components p = F) : Orientations F :=
  fun t => ⟨factorAt p t.val (h ▸ t.prop), by
    have hh := (factorAt_spec p t.val (h ▸ t.prop)).2
    exact (congrArg (fun D =>
        factorAt p t.val (h ▸ t.prop) ∈ D) hh).mp (Finset.mem_insert_self _ _)⟩

private theorem chosen_directions {F : Finset (Finset (Perm V))} {p : Perm V}
    (h : components p = F) (o : Orientations F) (t : F) :
    directions (o t).val = t.val := by
  obtain ⟨c, _, hct⟩ := Finset.mem_image.mp (show t.val ∈ components p from h ▸ t.prop)
  exact (directions_eq_of_mem (show (o t).val ∈ directions c from (congrArg (fun D =>
      (o t).val ∈ D) hct).mpr (o t).prop)).trans hct

private theorem reconstruct {p : Perm V} (o : Orientations (components p)) :
    ∃ q : Perm V, q.cycleFactorsFinset = univ.image (fun t => (o t).val) := by
  let D := univ.image fun t => (o t).val
  have alt (t : components p) : ∃ c ∈ p.cycleFactorsFinset, directions c = t.val ∧
      ((o t).val = c ∨ (o t).val = c⁻¹) := by
    obtain ⟨c, hc, he⟩ := Finset.mem_image.mp t.prop
    exact ⟨c, hc, he, by simpa [← he, directions] using (o t).prop⟩
  have hdis : (D : Set (Perm V)).Pairwise Equiv.Perm.Disjoint := by
    intro a ha b hb hab
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨c, hc, hct, hco⟩ := alt t
    obtain ⟨d, hd, hdu, hdo⟩ := alt u
    have hne : c ≠ d := by
      rintro rfl
      have : t = u := Subtype.ext (hct.symm.trans hdu)
      exact hab (this ▸ rfl)
    have hh := p.cycleFactorsFinset_pairwise_disjoint hc hd hne
    rcases hco with h1 | h1 <;> rcases hdo with h2 | h2 <;>
      rw [h1, h2] <;> simp_all only [disjoint_inv_left_iff, disjoint_inv_right_iff]
  refine ⟨D.noncommProd id (hdis.mono' fun _ _ => Equiv.Perm.Disjoint.commute),
    cycleFactorsFinset_eq_finset.mpr ⟨?_, hdis, rfl⟩⟩
  rintro _ hm
  obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hm
  obtain ⟨c, hc, _, h | h⟩ := alt t <;> rw [h] <;>
    simpa only [isCycle_inv] using (mem_cycleFactorsFinset_iff.mp hc).1

/-- The fiber of forgetting all directions is the product of the local orientation choices. -/
def orientationEquiv (F : ↥(sachsFigures G)) :
    {p : ↥(orientedFigures G) // components p.val = F.val} ≃ Orientations F.val := by
  classical
  apply Equiv.ofBijective (fun p => readDirections p.val.val p.prop)
  constructor
  · intro a b he
    apply Subtype.ext
    apply Subtype.ext
    apply cycleFactorsFinset_injective
    have covered (p : {p : ↥(orientedFigures G) // components p.val = F.val}) :
        p.val.val.cycleFactorsFinset = univ.image (fun t =>
            (readDirections p.val.val p.prop t).val) := by
      ext c
      constructor
      · intro hc
        let t : F.val := ⟨directions c, p.prop ▸ mem_image_of_mem _ hc⟩
        refine mem_image.mpr ⟨t, mem_univ _, ?_⟩
        have hs := factorAt_spec p.val.val t.val (by rw [p.prop]; exact t.prop)
        exact factor_unique hs.1 hc hs.2
      · intro hc
        obtain ⟨t, _, rfl⟩ := mem_image.mp hc
        exact (factorAt_spec p.val.val t.val (by rw [p.prop]; exact t.prop)).1
    rw [covered a, covered b]
    exact congrArg (fun f : Orientations F.val => univ.image fun t => (f t).val) he
  · intro o
    rcases F with ⟨F, hF⟩
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hF
    obtain ⟨q, hq'⟩ := reconstruct (p := p) o
    have hf : components q = components p := by
      rw [components, hq', image_image]
      ext t
      simp only [mem_image, mem_univ, true_and, Function.comp_apply,
          chosen_directions (p := p) rfl o]
      exact ⟨fun ⟨u, hu⟩ => hu ▸ u.prop, fun ht => ⟨⟨t, ht⟩, rfl⟩⟩
    refine ⟨⟨⟨q, supported_of_components_eq G hf hp⟩, hf⟩, ?_⟩
    funext t
    apply Subtype.ext
    have hs := factorAt_spec q t.val (by rw [hf]; exact t.prop)
    exact factor_unique hs.1 (hq' ▸ mem_image_of_mem _ (mem_univ t))
      (hs.2.trans (chosen_directions (p := p) rfl o t).symm)

theorem components_card (p : Perm V) : (components p).card = Multiset.card p.cycleType := by
  rw [components, card_image_of_injOn (fun _ hc _ hd he => factor_unique hc hd he),
    cycleType_def, Multiset.card_map, card_val]

/-- Intrinsic characterization: choose a cyclic permutation for each edge or polygon.
Their supports partition the vertex set, and every step follows an edge. -/
theorem mem_sachsFigures_iff (F : Finset (Finset (Perm V))) :
    F ∈ sachsFigures G ↔ ∃ D : Finset (Perm V), D.image directions = F ∧
      (∀ c ∈ D, c.IsCycle) ∧ (D : Set (Perm V)).Pairwise Equiv.Perm.Disjoint ∧
      (∀ x, ∃ c ∈ D, x ∈ c.support) ∧ (∀ c ∈ D, ∀ x ∈ c.support, G.Adj (c x) x) := by
  constructor
  · intro hF
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hF
    have he := (mem_filter.mp hp).2
    refine ⟨_, rfl, fun _ hc => (mem_cycleFactorsFinset_iff.mp hc).1,
      p.cycleFactorsFinset_pairwise_disjoint, fun x => ?_, fun c hc x hx => ?_⟩
    · exact mem_support_iff_mem_support_of_mem_cycleFactorsFinset.mp
        (Equiv.Perm.mem_support.mpr (he x).ne)
    · rw [(mem_cycleFactorsFinset_iff.mp hc).2 x hx]
      exact he x
  · rintro ⟨D, rfl, hcycles, hdis, hcover, hedge⟩
    let p := D.noncommProd id (hdis.mono' fun _ _ => Equiv.Perm.Disjoint.commute)
    have hp : p.cycleFactorsFinset = D :=
      cycleFactorsFinset_eq_finset.mpr ⟨hcycles, hdis, rfl⟩
    refine mem_image.mpr ⟨p, mem_filter.mpr ⟨mem_univ _, ?_⟩, by simp [components, hp]⟩
    intro x
    obtain ⟨c, hc, hx⟩ := hcover x
    rw [← (mem_cycleFactorsFinset_iff.mp (hp ▸ hc)).2 x hx]
    exact hedge c hc x hx

/-- A long cycle contributes exactly two directions, a single edge exactly one. -/
theorem directions_card_of_cycle {c : Perm V} (hc : c.IsCycle) :
    (directions c).card = if c.support.card = 2 then 1 else 2 := by
  have hpos := orderOf_pos c
  have hn := hc.ne_one
  have hiff : c = c⁻¹ ↔ c.support.card = 2 := by
    rw [← hc.orderOf]
    constructor
    · intro h
      have hh : c ^ 2 = 1 := by calc
        c ^ 2 = c * c := sq c
        _ = c * c⁻¹ := congrArg (c * ·) h
        _ = 1 := mul_inv_cancel _
      have hd := Nat.le_of_dvd (by decide : 0 < 2) (orderOf_dvd_of_pow_eq_one hh)
      have hne : orderOf c ≠ 1 := fun hh => hn (orderOf_eq_one_iff.mp hh)
      omega
    · intro h
      have hh := pow_orderOf_eq_one c
      rw [h, sq] at hh
      exact eq_inv_of_mul_eq_one_left hh
  by_cases h : c = c⁻¹
  · simp [directions, hiff.mp h, ← h]
  · simp [directions, h, hiff.not.mp h]

theorem orientation_count (F : ↥(sachsFigures G)) :
    Fintype.card (Orientations F.val) = 2 ^ cycleCount F.val := by
  classical
  change Fintype.card ((t : F.val) → ↥t.val) = _
  rw [Fintype.card_pi]
  simp only [Fintype.card_coe, prod_coe_sort]
  have hh : ∀ t ∈ F.val, t.card = if t.card = 2 then 2 else 1 := by
    obtain ⟨p, _, hp⟩ := mem_image.mp F.prop
    intro t ht
    obtain ⟨c, hc, rfl⟩ := mem_image.mp (show t ∈ components p from hp ▸ ht)
    rw [directions_card_of_cycle (mem_cycleFactorsFinset_iff.mp hc).1]
    split <;> decide
  calc
    _ = ∏ t ∈ F.val, (if t.card = 2 then 2 else 1 : ℕ) := prod_congr rfl hh
    _ = _ := by rw [← prod_filter]; simp [cycleCount]

theorem orientation_fiber_card (F : ↥(sachsFigures G)) :
    ((orientedFigures G).filter (fun p => components p = F.val)).card = 2 ^ cycleCount F.val := by
  let e : ↥((orientedFigures G).filter (fun p => components p = F.val)) ≃
      {p : ↥(orientedFigures G) // components p.val = F.val} :=
    { toFun := fun x => ⟨⟨x.val, (mem_filter.mp x.prop).1⟩, (mem_filter.mp x.prop).2⟩
      invFun := fun x => ⟨x.val.val, mem_filter.mpr ⟨x.val.prop, x.prop⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact (Fintype.card_coe _).symm.trans
    ((Fintype.card_congr (e.trans (orientationEquiv G F))).trans (orientation_count G F))

private theorem signed_term {p : Perm V} (hp : p ∈ orientedFigures G) :
    (-1 : ℝ) ^ Fintype.card V * (sign p : ℝ) = (-1) ^ (components p).card := by
  have hs : p.support = univ := eq_univ_iff_forall.mpr fun x =>
    Equiv.Perm.mem_support.mpr ((mem_filter.mp hp).2 x).ne
  have hsg := sign_of_cycleType p
  rw [sum_cycleType, hs, card_univ] at hsg
  rw [hsg, components_card]
  push_cast
  rw [pow_add, ← mul_assoc, ← mul_pow]
  norm_num

/-- Signed count of the oriented spanning figures on one vertex set. -/
theorem signed_det_eq_oriented :
    (-1 : ℝ) ^ Fintype.card V * (G.adjMatrix ℝ).det =
      ∑ p ∈ orientedFigures G, (-1 : ℝ) ^ (components p).card := by
  classical
  rw [Matrix.det_apply', mul_sum, orientedFigures, sum_filter]
  apply sum_congr rfl
  intro p _
  split_ifs with hp
  · simp only [adjMatrix_apply, hp, ite_true, prod_const_one, mul_one]
    exact signed_term G (mem_filter.mpr ⟨mem_univ _, hp⟩)
  · obtain ⟨x, hx⟩ := not_forall.mp hp
    rw [prod_eq_zero (mem_univ x) (by simp [adjMatrix_apply, hx]), mul_zero, mul_zero]

theorem signed_det_eq_figures :
    (-1 : ℝ) ^ Fintype.card V * (G.adjMatrix ℝ).det =
      ∑ F ∈ sachsFigures G, (-1 : ℝ) ^ F.card * 2 ^ cycleCount F := by
  classical
  rw [signed_det_eq_oriented, ← sum_fiberwise_of_maps_to'
    (t := sachsFigures G) (g := components) (fun _ hp => mem_image_of_mem _ hp)
    (fun F => (-1 : ℝ) ^ F.card)]
  apply sum_congr rfl
  intro F hF
  simp only [sum_const, nsmul_eq_mul, orientation_fiber_card G ⟨F, hF⟩, Nat.cast_pow,
    Nat.cast_ofNat, mul_comm]

/-- Sachs's coefficient theorem. On each subset the sum runs over distinct undirected figures. -/
theorem sachs_coeff (k : ℕ) (hk : k ≤ Fintype.card V) :
    (charPoly G).coeff (Fintype.card V - k) =
      ∑ s ∈ (univ : Finset V).powersetCard k,
        ∑ F ∈ sachsFigures (G.induce (s : Set V)), (-1 : ℝ) ^ F.card * 2 ^ cycleCount F := by
  rw [sachs_coeff_eq_sum_principalMinor G k hk, mul_sum]
  refine sum_congr rfl fun s hs => ?_
  have hc : Fintype.card s = k := (Fintype.card_coe _).trans (mem_powersetCard.mp hs).2
  rw [← hc]
  exact signed_det_eq_figures (G.induce (s : Set V))

open Polynomial in
/-- Polynomial assembled entirely from the elementary figures of the graph. -/
def sachsPolynomial : Polynomial ℝ :=
  ∑ k ∈ range (Fintype.card V + 1),
    C (∑ s ∈ (univ : Finset V).powersetCard k,
      ∑ F ∈ sachsFigures (G.induce (s : Set V)), (-1 : ℝ) ^ F.card * 2 ^ cycleCount F) *
      X ^ (Fintype.card V - k)

theorem sachsPolynomial_eq_charPoly : sachsPolynomial G = charPoly G := by
  unfold sachsPolynomial
  conv_rhs => rw [(charPoly G).as_sum_range_C_mul_X_pow, charPoly_natDegree,
    ← Finset.sum_range_reflect]
  refine sum_congr rfl fun k hk => ?_
  rw [← sachs_coeff G k (by simpa using mem_range.mp hk)]
  simp

theorem cycleCount_zero_iff_square (p : Perm V) : cycleCount (components p) = 0 ↔ p ^ 2 = 1 := by
  rw [cycleCount, card_eq_zero, eq_empty_iff_forall_notMem, pow_prime_eq_one_iff]
  simp only [components, mem_filter, mem_image, cycleType_def, Multiset.mem_map,
    ← Finset.mem_def, Function.comp_apply]
  constructor
  · intro h n hn
    obtain ⟨c, hc, rfl⟩ := hn
    by_contra hne
    exact h _ ⟨⟨c, hc, rfl⟩, by simp [directions_card_of_cycle
      (mem_cycleFactorsFinset_iff.mp hc).1, hne]⟩
  · rintro h _ ⟨⟨c, hc, rfl⟩, hcard⟩
    have ht := h _ ⟨c, hc, rfl⟩
    simp [directions_card_of_cycle (mem_cycleFactorsFinset_iff.mp hc).1, ht] at hcard

private abbrev MatePerm := {p : ↥(orientedFigures G) // p.val ^ 2 = 1}

private def mateSubgraph (p : MatePerm G) : G.Subgraph where
  verts := Set.univ
  Adj x y := p.val.val x = y
  adj_sub {x y} h := h ▸ ((mem_filter.mp p.val.prop).2 x).symm
  edge_vert _ := Set.mem_univ _
  symm := ⟨fun x y h => by
    rw [← h]
    exact congrArg (fun q : Perm V => q x) p.prop⟩

private theorem mateSubgraph_perfect (p : MatePerm G) : (mateSubgraph G p).IsPerfectMatching :=
  Subgraph.isPerfectMatching_iff.mpr fun x => ⟨p.val.val x, rfl, fun _ h => Eq.symm h⟩

private def matesEquivMatchings : MatePerm G ≃ {M : G.Subgraph // M.IsPerfectMatching} := by
  apply Equiv.ofBijective (fun p => ⟨mateSubgraph G p, mateSubgraph_perfect G p⟩)
  constructor
  · intro p q h
    apply Subtype.ext
    apply Subtype.ext
    apply Equiv.ext
    intro x
    have hsub : mateSubgraph G p = mateSubgraph G q := congrArg Subtype.val h
    have hh : (mateSubgraph G q).Adj x (p.val.val x) := by rw [← hsub]; rfl
    exact Eq.symm hh
  · rintro ⟨M, hM⟩
    have hu := Subgraph.isPerfectMatching_iff.mp hM
    let mate (x : V) := (hu x).choose
    have ha (x : V) : M.Adj x (mate x) := (hu x).choose_spec.1
    have hinv (x : V) : mate (mate x) = x := ((hu (mate x)).choose_spec.2 x (ha x).symm).symm
    let p : Perm V := ⟨mate, mate, hinv, hinv⟩
    let u : MatePerm G := ⟨⟨p, mem_filter.mpr ⟨mem_univ _, fun x => M.adj_sub (ha x).symm⟩⟩,
      Equiv.ext hinv⟩
    refine ⟨u, Subtype.ext (Subgraph.ext hM.2.verts_eq_univ.symm ?_)⟩
    exact funext₂ fun x y => propext ⟨fun (h : mate x = y) => h ▸ ha x,
      fun h => ((hu x).choose_spec.2 y h).symm⟩

private def matesEquivFigures : MatePerm G ≃
    ↥((sachsFigures G).filter (fun F => cycleCount F = 0)) := by
  apply Equiv.ofBijective (fun p => ⟨components p.val.val, mem_filter.mpr
    ⟨mem_image_of_mem _ p.val.prop, (cycleCount_zero_iff_square p.val.val).mpr p.prop⟩⟩)
  constructor
  · intro p q he
    have h := congrArg Subtype.val he
    let F : ↥(sachsFigures G) := ⟨components q.val.val, mem_image_of_mem _ q.val.prop⟩
    have hz := (cycleCount_zero_iff_square q.val.val).mpr q.prop
    let fiber := (orientedFigures G).filter (fun a => components a = F.val)
    have hcard : fiber.card = 1 := by
      rw [show fiber.card = _ from orientation_fiber_card G F]
      simp [F, hz]
    apply Subtype.ext
    apply Subtype.ext
    exact card_le_one.mp hcard.le _ (mem_filter.mpr ⟨p.val.prop,
        h⟩) _ (mem_filter.mpr ⟨q.val.prop, rfl⟩)
  · rintro ⟨F, hF⟩
    obtain ⟨hs, hz⟩ := mem_filter.mp hF
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hs
    exact ⟨⟨⟨p, hp⟩, (cycleCount_zero_iff_square p).mp hz⟩, rfl⟩

/-- Counting the partner involutions enumerates perfect matchings without an orientation factor. -/
theorem perfect_matching_count :
    Nat.card {M : G.Subgraph // M.IsPerfectMatching} =
      (univ.filter fun p : Perm V => (∀ x, G.Adj (p x) x) ∧ ∀ x, p (p x) = x).card := by
  let e : MatePerm G ≃ ↥(univ.filter fun p : Perm V =>
      (∀ x, G.Adj (p x) x) ∧ ∀ x, p (p x) = x) :=
    { toFun := fun p => ⟨p.val.val, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp p.val.prop).2,
        fun x => congrArg (fun q : Perm V => q x) p.prop⟩⟩
      invFun := fun p => ⟨⟨p.val, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp p.prop).2.1⟩⟩,
        Equiv.ext (mem_filter.mp p.prop).2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact (Nat.card_congr ((matesEquivMatchings G).symm.trans e)).trans
    (Nat.card_eq_fintype_card.trans (Fintype.card_coe _))

/-- Edge-only spanning figures are in bijection with perfect matchings as graph subgraphs. -/
def perfectMatchingEquiv : ↥((sachsFigures G).filter (fun F => cycleCount F = 0)) ≃
    {M : G.Subgraph // M.IsPerfectMatching} :=
  (matesEquivFigures G).symm.trans (matesEquivMatchings G)

/-- A matching is an elementary figure consisting entirely of disjoint single edges.
The outer sum specifies its covered vertices, so each matching occurs exactly once. -/
def matchingCount (j : ℕ) : ℕ :=
  ∑ s ∈ (univ : Finset V).powersetCard (2 * j),
    ((sachsFigures (G.induce (s : Set V))).filter (fun F => cycleCount F = 0)).card

private theorem matching_vertex_count {F : Finset (Finset (Perm V))}
    (hF : F ∈ sachsFigures G) (hz : cycleCount F = 0) : Fintype.card V = 2 * F.card := by
  obtain ⟨p, hp, rfl⟩ := mem_image.mp hF
  have ht := cycleType_of_pow_prime_eq_one ((cycleCount_zero_iff_square p).mp hz)
  have hs : p.support = univ := eq_univ_iff_forall.mpr fun x =>
    Equiv.Perm.mem_support.mpr ((mem_filter.mp hp).2 x).ne
  have hv := sum_cycleType p
  rw [hs, card_univ] at hv
  conv_lhs at hv => rw [ht, Multiset.sum_replicate]
  rw [components_card, ← hv]
  simp [mul_comm]

theorem acyclic_figure {F : Finset (Finset (Perm V))} (ha : G.IsAcyclic)
    (hF : F ∈ sachsFigures G) : cycleCount F = 0 ∧ Fintype.card V = 2 * F.card := by
  classical
  obtain ⟨p, hp, rfl⟩ := mem_image.mp hF
  have he := (mem_filter.mp hp).2
  have htwo (c : Perm V) (hc : c ∈ p.cycleFactorsFinset) : c.support.card = 2 := by
    have hle := (mem_cycleFactorsFinset_iff.mp hc).1.two_le_card_support
    have hcopy := cycleGraph_isContained_of_isCycleOn
        (isCycleOn_support_of_mem_cycleFactorsFinset hc)
      (fun x => (he x).symm)
    by_contra! h
    exact isAcyclic_iff_free_cycleGraph.mp ha _ (by omega) hcopy
  have hz : cycleCount (components p) = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro t ht
    obtain ⟨ht, hcard⟩ := mem_filter.mp ht
    obtain ⟨c, hc, rfl⟩ := mem_image.mp ht
    simp [directions_card_of_cycle (mem_cycleFactorsFinset_iff.mp hc).1, htwo c hc] at hcard
  exact ⟨hz, matching_vertex_count G (mem_image_of_mem _ hp) hz⟩

theorem forest_coeff_even (ha : G.IsAcyclic) (j : ℕ) (hj : 2 * j ≤ Fintype.card V) :
    (charPoly G).coeff (Fintype.card V - 2 * j) = (-1 : ℝ) ^ j * matchingCount G j := by
  classical
  rw [sachs_coeff G _ hj, matchingCount, Nat.cast_sum, mul_sum]
  apply sum_congr rfl
  intro s hs
  have hcard := (mem_powersetCard.mp hs).2
  let H := G.induce (s : Set V)
  have hh (F) (hF : F ∈ sachsFigures H) := acyclic_figure H (ha.induce _) hF
  have he : (sachsFigures H).filter (fun F => cycleCount F = 0) = sachsFigures H :=
    filter_true_of_mem fun F hF => (hh F hF).1
  change (∑ F ∈ sachsFigures H, _) = _ * (((sachsFigures H).filter _).card : ℝ)
  rw [he]
  calc
    _ = ∑ _F ∈ sachsFigures H, (-1 : ℝ) ^ j := by
      refine sum_congr rfl fun F hF => ?_
      obtain ⟨hz, hn⟩ := hh F hF
      have hN : Fintype.card ↥(s : Set V) = 2 * j := (Fintype.card_coe _).trans hcard
      rw [hz, pow_zero, mul_one, show F.card = j by omega]
    _ = _ := by simp [mul_comm]

theorem forest_coeff_odd (ha : G.IsAcyclic) {k : ℕ} (hk : k ≤ Fintype.card V) (ho : Odd k) :
    (charPoly G).coeff (Fintype.card V - k) = 0 := by
  rw [sachs_coeff G _ hk]
  apply sum_eq_zero
  intro s hs
  apply sum_eq_zero
  intro F hF
  have hh := (acyclic_figure _ (ha.induce _) hF).2
  have hc : Fintype.card ↥(s : Set V) = k := (Fintype.card_coe _).trans (mem_powersetCard.mp hs).2
  obtain ⟨j, hj⟩ := ho
  omega

theorem constant_coeff_eq_det_neg : (charPoly G).coeff 0 = (-(G.adjMatrix ℝ)).det := by
  rw [Matrix.det_neg, Matrix.det_eq_sign_charpoly_coeff, ← mul_assoc, ← mul_pow]
  simp [charPoly]

/-- On an even-order skeleton, each Kekulé structure contributes the same sign.
The remaining terms enumerate spanning figures containing a polygon. -/
theorem det_neg_eq_perfect_matchings_add_cycles {j : ℕ} (hn : Fintype.card V = 2 * j) :
    (-(G.adjMatrix ℝ)).det =
      (-1 : ℝ) ^ j * Nat.card {M : G.Subgraph // M.IsPerfectMatching} +
      ∑ F ∈ (sachsFigures G).filter (fun F => cycleCount F ≠ 0),
        (-1 : ℝ) ^ F.card * 2 ^ cycleCount F := by
  classical
  rw [Matrix.det_neg, signed_det_eq_figures,
    ← sum_filter_add_sum_filter_not (sachsFigures G) (fun F => cycleCount F = 0)]
  congr 1
  let E := (sachsFigures G).filter (fun F => cycleCount F = 0)
  have hc : E.card = Nat.card {M : G.Subgraph // M.IsPerfectMatching} :=
    (Fintype.card_coe _).symm.trans ((Nat.card_eq_fintype_card (α := ↥E)).symm.trans
      (Nat.card_congr (perfectMatchingEquiv G)))
  calc
    _ = ∑ _F ∈ E, (-1 : ℝ) ^ j := by
      refine sum_congr rfl fun F hF => ?_
      obtain ⟨hs, hz⟩ := mem_filter.mp hF
      have hsize := matching_vertex_count G hs hz
      rw [hz, pow_zero, mul_one, show F.card = j by omega]
    _ = _ := by simp [hc, mul_comm]

/-- On an even-order forest, the full-size matchings counted here are the Kekulé structures. -/
theorem forest_det_neg_eq_perfect_matchings (ha : G.IsAcyclic) {j : ℕ}
    (hn : Fintype.card V = 2 * j) :
    (-(G.adjMatrix ℝ)).det = (-1 : ℝ) ^ j * matchingCount G j := by
  rw [← constant_coeff_eq_det_neg]
  simpa [hn] using forest_coeff_even G ha j hn.ge

end Decomposition

/-! ## Low-order coefficients and chemical corollaries -/

/-- `a₀ = 1`: the leading coefficient of `χ_G` is `1` (there is a unique empty Sachs subgraph). -/
theorem coeff_leading_eq_one : (charPoly G).coeff (Fintype.card V) = 1 := by
  have h := sachs_coeff G 0 (Nat.zero_le _)
  simpa [← signed_det_eq_figures] using h

/-- `a₁ = 0`: the `λ^(n−1)` coefficient vanishes because a simple graph has no loops, so the
adjacency matrix has zero trace and there is no Sachs subgraph on one vertex. -/
theorem coeff_sub_one_eq_zero [Nonempty V] : (charPoly G).coeff (Fintype.card V - 1) = 0 := by
  rw [sachs_coeff G 1 Fintype.card_pos]
  apply sum_eq_zero
  intro s hs
  apply sum_eq_zero
  intro F hF
  obtain ⟨p, hp, _⟩ := mem_image.mp hF
  have hc : Fintype.card s = 1 := (Fintype.card_coe _).trans (mem_powersetCard.mp hs).2
  obtain ⟨x⟩ := Fintype.card_pos_iff.mp (hc ▸ Nat.zero_lt_one)
  have : Subsingleton s := Fintype.card_le_one_iff_subsingleton.mp hc.le
  exact False.elim (((mem_filter.mp hp).2 x).ne (Subsingleton.elim _ _))

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private theorem clique_on_indices {n : ℕ} (s : Finset V) (hs : s.card = n)
    (e : Fin n ≃ s) : G.IsNClique n s ↔
      ∀ i j, i ≠ j → G.Adj (e i).val (e j).val := by
  constructor
  · intro h i j hij
    exact h.isClique (e i).prop (e j).prop (fun he => hij (e.injective (Subtype.ext he)))
  · intro h
    refine ⟨?_, hs⟩
    intro x hx y hy hxy
    obtain ⟨i, hi⟩ := e.surjective ⟨x, hx⟩
    obtain ⟨j, hj⟩ := e.surjective ⟨y, hy⟩
    have hh := h i j (fun hij => hxy (congrArg Subtype.val (hi.symm.trans (hij ▸ hj))))
    simpa [hi, hj] using hh

omit [Fintype V] in
private theorem small_minor_2 (s : Finset V) (hs : s.card = 2) :
    ((G.induce (s : Set V)).adjMatrix ℝ).det = if G.IsNClique 2 s then -1 else 0 := by
  let e := (Fintype.equivFinOfCardEq ((Fintype.card_coe s).trans hs)).symm
  have he : G.IsNClique 2 s ↔ G.Adj (e 0).val (e 1).val := by
    rw [clique_on_indices G s hs e]
    constructor
    · intro h
      exact h 0 1 (by decide)
    · intro h i j hij
      fin_cases i <;> fin_cases j <;> simp_all [adj_comm]
  rw [← det_submatrix_equiv_self e, det_fin_two, if_congr he rfl rfl]
  simp only [submatrix_apply, adjMatrix_apply, induce_adj, SimpleGraph.irrefl, ite_false]
  by_cases h01 : G.Adj (e 0).val (e 1).val <;> simp_all [adj_comm]

omit [Fintype V] in
private theorem small_minor_3 (s : Finset V) (hs : s.card = 3) :
    ((G.induce (s : Set V)).adjMatrix ℝ).det = if G.IsNClique 3 s then 2 else 0 := by
  let e := (Fintype.equivFinOfCardEq ((Fintype.card_coe s).trans hs)).symm
  have he : G.IsNClique 3 s ↔ G.Adj (e 0).val (e 1).val ∧
      G.Adj (e 0).val (e 2).val ∧ G.Adj (e 1).val (e 2).val := by
    rw [clique_on_indices G s hs e]
    constructor
    · intro h
      exact ⟨h 0 1 (by decide), h 0 2 (by decide), h 1 2 (by decide)⟩
    · intro h i j hij
      obtain ⟨h01, h02, h12⟩ := h
      fin_cases i <;> fin_cases j <;> simp_all [h01.symm, adj_comm]
  rw [← det_submatrix_equiv_self e, det_fin_three, if_congr he rfl rfl]
  simp only [submatrix_apply, adjMatrix_apply, induce_adj, SimpleGraph.irrefl, ite_false]
  by_cases h01 : G.Adj (e 0).val (e 1).val <;>
    by_cases h02 : G.Adj (e 0).val (e 2).val <;>
    by_cases h12 : G.Adj (e 1).val (e 2).val <;> simp_all [adj_comm]
  norm_num

private theorem clique_indicator_sum (k : ℕ) (a : ℝ) :
    (∑ s ∈ (univ : Finset V).powersetCard k, if G.IsNClique k s then a else 0) =
      (G.cliqueFinset k).card * a := by
  rw [← sum_filter]
  have he : ((univ : Finset V).powersetCard k).filter (G.IsNClique k) = G.cliqueFinset k := by
    ext s
    simp only [mem_filter, mem_powersetCard_univ, mem_cliqueFinset_iff]
    exact ⟨And.right, fun h => ⟨h.card_eq, h⟩⟩
  simp [he]

private theorem card_two_cliques :
    (G.cliqueFinset 2).card = G.edgeFinset.card := by
  have he : G.edgeFinset.image Sym2.toFinset = G.cliqueFinset 2 := by
    ext s
    rw [mem_image, mem_cliqueFinset_iff]
    constructor
    · rintro ⟨z, hz, rfl⟩
      induction z using Sym2.ind with
      | _ x y =>
        have ha : G.Adj x y := by simpa using hz
        simp [Sym2.toFinset_mk_eq, isNClique_iff, ha.ne, ha]
    · intro h
      obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp h.card_eq
      have ha : G.Adj x y := (G.isClique_pair.mp (by simpa using h.isClique)) hxy
      exact ⟨s(x,y), by simpa using ha, Sym2.toFinset_mk_eq⟩
  rw [← he]
  apply card_image_of_injective
  intro a b hab
  exact Sym2.ext fun x => by simp only [← Sym2.mem_toFinset, hab]

theorem coeff_sub_two_eq_neg_card_edges (hn : 2 ≤ Fintype.card V) :
    (charPoly G).coeff (Fintype.card V - 2) = -(G.edgeFinset.card : ℝ) := by
  rw [sachs_coeff G 2 hn]
  calc
    _ = ∑ s ∈ (univ : Finset V).powersetCard 2, if G.IsNClique 2 s then -1 else (0 : ℝ) := by
      refine sum_congr rfl fun s hs => ?_
      have hc := (mem_powersetCard.mp hs).2
      rw [← signed_det_eq_figures,
          show Fintype.card ↥(s : Set V) = 2 from (Fintype.card_coe _).trans hc,
        small_minor_2 G s hc]
      split <;> norm_num
    _ = _ := by rw [clique_indicator_sum, card_two_cliques]; ring

theorem coeff_sub_three_eq_neg_twice_triangles (hn : 3 ≤ Fintype.card V) :
    (charPoly G).coeff (Fintype.card V - 3) = -2 * (G.cliqueFinset 3).card := by
  rw [sachs_coeff G 3 hn]
  calc
    _ = ∑ s ∈ (univ : Finset V).powersetCard 3, if G.IsNClique 3 s then -2 else (0 : ℝ) := by
      refine sum_congr rfl fun s hs => ?_
      have hc := (mem_powersetCard.mp hs).2
      rw [← signed_det_eq_figures,
          show Fintype.card ↥(s : Set V) = 3 from (Fintype.card_coe _).trans hc,
        small_minor_3 G s hc]
      split <;> norm_num
    _ = _ := by rw [clique_indicator_sum]; ring

/-! ## Bipartite graphs and spectral pairing

An alternant hydrocarbon has a bipartite molecular skeleton. Such a graph has no odd cycles, so
every Sachs subgraph on an odd number of vertices would need an odd cycle and therefore does not
exist. The proof counts the two color classes exchanged by an oriented figure. The sign
conjugation `D A(G) D = −A(G)` from `AdjacencySpectrum` gives the companion spectral identity. -/

/-- The sign-conjugation of a bipartite graph makes the adjacency matrix similar to its negative,
hence their characteristic polynomials agree. -/
theorem charpoly_neg_eq (hb : G.IsBipartite) :
    (-(G.adjMatrix ℝ)).charpoly = (G.adjMatrix ℝ).charpoly := by
  obtain ⟨d, hd, hc⟩ := exists_sign_conjugation G hb
  rw [← hc, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hd, one_mul]

/-- **Odd coefficients vanish for bipartite (alternant) graphs.** For bipartite `G` and odd `k`,
`aₖ = 0`: there is no Sachs subgraph with an odd total vertex count. -/
theorem bipartite_coeff_odd_eq_zero (hb : G.IsBipartite) {k : ℕ} (hk : k ≤ Fintype.card V)
    (hodd : Odd k) : (charPoly G).coeff (Fintype.card V - k) = 0 := by
  classical
  rw [sachs_coeff G _ hk]
  obtain ⟨c⟩ := hb
  apply sum_eq_zero
  intro s hs
  apply sum_eq_zero
  intro F hF
  obtain ⟨p, hp, _⟩ := mem_image.mp hF
  let red (x : s) := c x.val = 0
  have he (x : s) : red x ↔ ¬red (p x) := by
    have hc : c (p x).val ≠ c x.val := c.valid ((mem_filter.mp hp).2 x)
    dsimp [red]
    omega
  have hh := Fintype.card_congr (p.subtypeEquiv (p := red) (q := fun x => ¬red x) he)
  rw [Fintype.card_subtype, Fintype.card_subtype] at hh
  have hsum := (univ : Finset s).card_filter_add_card_filter_not red
  rw [card_univ, Fintype.card_coe, (mem_powersetCard.mp hs).2] at hsum
  rw [← hh] at hsum
  change (univ.filter red).card + (univ.filter red).card = k at hsum
  obtain ⟨j, hj⟩ := hodd
  omega

/-- The spectral pairing symmetry of a bipartite (alternant) graph: the multiset of adjacency
eigenvalues is symmetric under negation. This is `AdjacencySpectrum.roots_symmetric_of_bipartite`,
re-exported here as the companion of `bipartite_coeff_odd_eq_zero`. -/
theorem bipartite_roots_symmetric (hb : G.IsBipartite) :
    (G.adjMatrix ℝ).charpoly.roots.map Neg.neg = (G.adjMatrix ℝ).charpoly.roots :=
  roots_symmetric_of_bipartite G hb

open Polynomial in
/-- The three-membered ring has one triangle and three edges. -/
theorem triangle_charPoly : charPoly (cycleGraph 3) = X ^ 3 - 3 * X - 2 := by
  rw [charPoly, Matrix.charpoly, det_fin_three]
  simp [adjMatrix_apply, cycleGraph_three_eq_top]
  ring

open Polynomial in
/-- Butadiene's four-vertex path has three edges and one perfect matching. -/
theorem butadiene_charPoly : charPoly (pathGraph 4) = X ^ 4 - 3 * X ^ 2 + 1 := by
  rw [charPoly, Matrix.charpoly, Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_four, Matrix.det_fin_three, submatrix_apply, charmatrix_apply,
    adjMatrix_apply, pathGraph_adj]
  norm_num [Fin.succAbove]
  ring

open Polynomial in
/-- The four-cycle adds one long cycle to the two perfect matchings on four vertices. -/
theorem cyclobutadiene_charPoly : charPoly (cycleGraph 4) = X ^ 4 - 4 * X ^ 2 := by
  rw [charPoly, Matrix.charpoly, Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_four, Matrix.det_fin_three, submatrix_apply, charmatrix_apply,
    adjMatrix_apply, cycleGraph_adj']
  norm_num [Fin.succAbove]
  simp (config := { decide := true })
  ring

open Polynomial in
/-- The benzene ring has coefficients 1, 0, -6, 0, 9, 0, -4 in descending order. -/
theorem benzene_charPoly : charPoly (cycleGraph 6) = X ^ 6 - 6 * X ^ 4 + 9 * X ^ 2 - 4 := by
  rw [charPoly, Matrix.charpoly, Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, sum_empty, add_zero]
  simp (config := {decide := true}) only [charmatrix_apply, diagonal_apply, adjMatrix_apply,
    ite_true, ite_false, map_zero, map_one, sub_zero, zero_sub, zero_mul, mul_zero, zero_add]
  simp only [Matrix.det_succ_row_zero (n := 4), Fin.sum_univ_succ, submatrix_apply]
  simp (config := {decide := true}) only [charmatrix_apply, diagonal_apply, adjMatrix_apply,
    ite_true, ite_false, map_zero, map_one, sub_zero, zero_sub, zero_mul, mul_zero, zero_add]
  simp only [Matrix.det_succ_row_zero (n := 3), Fin.sum_univ_succ,
      submatrix_apply, Matrix.det_fin_three]
  norm_num (config := {decide := true})
    [charmatrix_apply, diagonal_apply, adjMatrix_apply, Fin.succAbove, submatrix_apply]
  ring

set_option maxRecDepth 10000 in
set_option maxHeartbeats 900000 in
-- Enumerating all partner involutions on six vertices by reduction needs extra resources.
/-- The two alternating sets of three benzene bonds are its two Kekulé structures.
The kernel enumerates the partner involutions on the six carbon atoms. -/
theorem benzene_perfect_matchings : Nat.card {M :
    (cycleGraph 6).Subgraph // M.IsPerfectMatching} = 2 := by
  rw [perfect_matching_count]
  decide

/-! ## Total `π`-electron energy and the Coulson integral

The dimensionless graph energy is the sum of the absolute adjacency eigenvalues. In the
half-filled alternant Hückel model it gives the magnitude of the π-electron energy relative
to the on-site term, in units of the resonance integral. Coulson's integral recovers this
quantity because each eigenvalue contributes a real integral of value `π |λ|`. -/

open MeasureTheory

/-- The adjacency eigenvalues of the molecular graph in reduced Hückel units. -/
def eigenvalue : V → ℝ := (adjacency_hermitian G).eigenvalues

/-- Reduced graph energy in the Hückel convention, `E(G) = ∑ᵢ |λᵢ|`. -/
def piEnergy : ℝ := ∑ i, |eigenvalue G i|

/-- Each Coulson summand integrates to `π |λ|`: `∫_{-∞}^{∞} λ² / (y² + λ²) dy = π |λ|`. For `λ = 0`
the integrand vanishes; for `λ ≠ 0` the substitution `y ↦ y/λ` turns it into the standard Cauchy
integrand `(1 + (y/λ)²)⁻¹` with integral `π`. -/
theorem integral_sq_div_sq_add_sq (a : ℝ) :
    ∫ y : ℝ, a ^ 2 / (y ^ 2 + a ^ 2) = Real.pi * |a| := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  · have hfun : (fun y : ℝ => a ^ 2 / (y ^ 2 + a ^ 2))
        = fun y : ℝ => (1 + (a⁻¹ * y) ^ 2)⁻¹ := by
      funext y
      have hy : (0 : ℝ) < y ^ 2 + a ^ 2 := by positivity
      have hden : (0 : ℝ) < 1 + (a⁻¹ * y) ^ 2 := by positivity
      rw [inv_eq_one_div, div_eq_div_iff hy.ne' hden.ne']
      field_simp
      ring
    rw [hfun, Measure.integral_comp_mul_left (fun u => (1 + u ^ 2)⁻¹) a⁻¹,
      integral_univ_inv_one_add_sq, inv_inv, smul_eq_mul, mul_comm]

/-- Each Coulson summand `y ↦ λ² / (y² + λ²)` is integrable over `ℝ`. -/
theorem integrable_sq_div_sq_add_sq (a : ℝ) :
    Integrable (fun y : ℝ => a ^ 2 / (y ^ 2 + a ^ 2)) := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  · have hfun : (fun y : ℝ => a ^ 2 / (y ^ 2 + a ^ 2))
        = fun y : ℝ => (1 + (a⁻¹ * y) ^ 2)⁻¹ := by
      funext y
      have hy : (0 : ℝ) < y ^ 2 + a ^ 2 := by positivity
      have hden : (0 : ℝ) < 1 + (a⁻¹ * y) ^ 2 := by positivity
      rw [inv_eq_one_div, div_eq_div_iff hy.ne' hden.ne']
      field_simp
      ring
    rw [hfun]
    exact integrable_inv_one_add_sq.comp_mul_left' (inv_ne_zero ha)

/-- **Coulson integral formula.** The total `π`-electron energy is recovered from the spectrum by
`E_π(G) = (1/π) ∫_{-∞}^{∞} ∑ⱼ λⱼ² / (y² + λⱼ²) dy`. -/
theorem coulson_integral_identity :
    piEnergy G = (1 / Real.pi) *
      ∫ y : ℝ, ∑ i, (eigenvalue G i) ^ 2 / (y ^ 2 + (eigenvalue G i) ^ 2) := by
  rw [integral_finsetSum Finset.univ (fun i _ => integrable_sq_div_sq_add_sq (eigenvalue G i))]
  simp_rw [integral_sq_div_sq_add_sq]
  rw [← Finset.mul_sum, piEnergy, one_div, ← mul_assoc, inv_mul_cancel₀ Real.pi_ne_zero, one_mul]

/-- Real-part / logarithmic-derivative form of a single Coulson summand. Writing
`χ'/χ = ∑ⱼ 1/(z−λⱼ)`
for the characteristic polynomial, the term `1 − (iy)/(iy − λ)` has real part `λ²/(y² + λ²)`, so
the Coulson integrand `∑ⱼ λⱼ²/(y² + λⱼ²)` equals `Re(n − iy·χ'(iy)/χ(iy))`. -/
theorem coulson_summand_re {a y : ℝ} (hy : y ≠ 0) :
    (1 - Complex.I * (y : ℂ) / (Complex.I * y - a)).re = a ^ 2 / (y ^ 2 + a ^ 2) := by
  have hsq : Complex.normSq (Complex.I * (y : ℂ) - a) = y ^ 2 + a ^ 2 := by
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
      Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hne : (0 : ℝ) < y ^ 2 + a ^ 2 := by positivity
  rw [Complex.sub_re, Complex.one_re, Complex.div_re, hsq]
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
    Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
  field_simp [hne.ne']
  ring

/-- **Resolvent (logarithmic-derivative) form of the Coulson integrand.** For `y ≠ 0` the Coulson
integrand equals the real part of `n − ∑ⱼ iy/(iy − λⱼ) = n − iy · χ_G'(iy)/χ_G(iy)`. -/
theorem coulson_logDeriv_re {y : ℝ} (hy : y ≠ 0) :
    ((Fintype.card V : ℂ) -
        ∑ i, Complex.I * (y : ℂ) / (Complex.I * y - (eigenvalue G i))).re
      = ∑ i, (eigenvalue G i) ^ 2 / (y ^ 2 + (eigenvalue G i) ^ 2) := by
  rw [Complex.sub_re, Complex.natCast_re, Complex.re_sum,
    show (Fintype.card V : ℝ) = ∑ _ : V, (1 : ℝ) by simp, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := coulson_summand_re (a := eigenvalue G i) hy
  rw [Complex.sub_re, Complex.one_re] at h
  simpa using h

/-- Coulson's characteristic-polynomial integral with coefficients evaluated by Sachs's sum. -/
theorem coulson_integral_sachsPolynomial :
    let P := (sachsPolynomial G).map Complex.ofRealHom
    piEnergy G = (1 / Real.pi) * ∫ y : ℝ,
      ((Fintype.card V : ℂ) - (Complex.I * y) *
        (P.derivative.eval (Complex.I * y) / P.eval (Complex.I * y))).re := by
  rw [sachsPolynomial_eq_charPoly G]
  dsimp only
  rw [coulson_integral_identity]
  congr 1
  apply integral_congr_ae
  filter_upwards [volume.ae_ne (0 : ℝ)] with y hy
  rw [← coulson_logDeriv_re G hy]
  let z := Complex.I * (y : ℂ)
  let P := (charPoly G).map Complex.ofRealHom
  have hs : (charPoly G).Splits := (adjacency_hermitian G).splits_charpoly
  have hroots : P.roots = univ.val.map (fun i => (eigenvalue G i : ℂ)) := by
    rw [hs.roots_map]
    simp [charPoly, (adjacency_hermitian G).roots_charpoly_eq_eigenvalues,
      Multiset.map_map, eigenvalue]
  have hn : P.eval z ≠ 0 := by
    intro hz
    have hm := (Polynomial.mem_roots (show P ≠ 0 from ((charPoly_monic G).map _).ne_zero)).mpr hz
    rw [hroots, Multiset.mem_map] at hm
    obtain ⟨i, _, hi⟩ := hm
    exact hy (by simpa [z] using (congrArg Complex.im hi).symm)
  change ((Fintype.card V : ℂ) - ∑ i, z / (z - eigenvalue G i)).re =
    ((Fintype.card V : ℂ) - z * (P.derivative.eval z / P.eval z)).re
  rw [(hs.map Complex.ofRealHom).eval_derivative_div_eval_of_ne_zero hn, hroots]
  apply congrArg (fun w : ℂ => ((Fintype.card V : ℂ) - w).re)
  simp [Multiset.map_map, Finset.mul_sum, div_eq_mul_inv]

end

end ChemPaperLib.Structure.SachsTheorem
