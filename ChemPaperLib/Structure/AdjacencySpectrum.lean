/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
import ChemPaperLib.Foundations.PerronFrobenius
import ChemPaperLib.Structure.MolecularGraph
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.Combinatorics.SimpleGraph.Bipartite

/-! # Spectral radius bounds for molecular adjacency matrices

The vertices represent atoms and each edge contributes one unit to the real adjacency
matrix. Walk counts connect graph connectivity to Perron–Frobenius irreducibility.
The row sums bound the Perron root from above, while the all-ones Rayleigh quotient
bounds it from below. At the negative spectral endpoint the signs of an eigenvector
give a molecular two-coloring.

Reference: D. Cvetković, M. Doob and H. Sachs, *Spectra of Graphs: Theory and
Application* (1980), Ch. 3.
-/

namespace ChemPaperLib.Structure.AdjacencySpectrum

open Finset Matrix SimpleGraph
open ChemPaperLib.Foundations.PerronFrobenius
open ChemPaperLib.Structure.MolecularGraph
open scoped Matrix ENNReal

noncomputable section

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

omit [Fintype V] in
theorem adjacency_hermitian : (G.adjMatrix ℝ).IsHermitian := by simp

/-- Mean of the vertex degrees of the molecular skeleton. -/
def averageDegree : ℝ := (∑ i, (G.degree i : ℝ)) / Fintype.card V

/-- Rayleigh quotient of the real adjacency operator. -/
def rayleigh (x : V → ℝ) : ℝ := (x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x)) / (x ⬝ᵥ x)

theorem rayleigh_one : rayleigh G 1 = averageDegree G := by
  simp [rayleigh, averageDegree, dotProduct]

variable [DecidableEq V]

/-- The usual spectral radius of the complexified adjacency matrix, in real units. -/
def radius : ℝ := (spectralRadius ℂ ((G.adjMatrix ℝ).map Complex.ofReal)).toReal

omit [Fintype V] [DecidableEq V] in
private theorem adjacency_nonneg (i j : V) : 0 ≤ G.adjMatrix ℝ i j := by
  simp only [adjMatrix_apply]; split <;> norm_num

theorem adjacency_irreducible (hc : G.Connected) :
    Foundations.PerronFrobenius.Irreducible (G.adjMatrix ℝ) := by
  intro i j
  obtain ⟨p⟩ := hc.preconnected i j
  refine ⟨p.length, ?_⟩
  rw [adjMatrix_pow_apply_eq_card_walk]
  exact Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨⟨p, rfl⟩⟩)

variable [Nonempty V]

omit [DecidableEq V] in
private theorem perron_data :
    0 ≤ radius G ∧ ∃ v : V → ℝ, 0 ≤ v ∧ v ≠ 0 ∧ G.adjMatrix ℝ *ᵥ v = radius G • v ∧
      spectralRadius ℂ ((G.adjMatrix ℝ).map Complex.ofReal) = ENNReal.ofReal (radius G) := by
  classical
  obtain ⟨r, v, hr, hv, hn, he, hs⟩ := exists_spectral_radius (adjacency_nonneg G)
  have h : radius G = r := by simp [radius, hs, hr]
  exact h.symm ▸ ⟨hr, v, hv, hn, he, hs⟩

/-- The Perron root is a real adjacency eigenvalue. -/
theorem radius_mem_spectrum : radius G ∈ spectrum ℝ (G.adjMatrix ℝ) := by
  obtain ⟨_, v, _, hn, he, _⟩ := perron_data G
  rw [← Matrix.spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum]
  exact Module.End.hasEigenvalue_of_hasEigenvector (x := v)
    ⟨Module.End.mem_eigenspace_iff.mpr he, hn⟩

omit [DecidableEq V] in
theorem norm_eigenvalue_le_radius {z : ℂ} (hz : ComplexEigenvalue (G.adjMatrix ℝ) z) :
    ‖z‖ ≤ radius G := by
  classical
  obtain ⟨hr, _, _, _, _, hs⟩ := perron_data G
  rw [spectralRadius_eq_of_unital] at hs
  have h := le_iSup₂ (f := fun (w : ℂ) (_ : w ∈ spectrum ℂ ((G.adjMatrix ℝ).map Complex.ofReal)) =>
    (‖w‖₊ : ℝ≥0∞)) z (complexEigenvalue_iff.mp hz)
  rw [hs, ← ENNReal.ofReal_coe_nnreal, coe_nnNorm] at h
  exact (ENNReal.ofReal_le_ofReal_iff hr).mp h

private theorem real_eigenvalue_le {t : ℝ}
    (ht : t ∈ spectrum ℝ (G.adjMatrix ℝ)) : t ≤ radius G := by
  rw [← Matrix.spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum] at ht
  obtain ⟨x, hx⟩ := ht.exists_hasEigenvector
  have he : G.adjMatrix ℝ *ᵥ x = t • x := hx.apply_eq_smul
  have hz : ComplexEigenvalue (G.adjMatrix ℝ) (t : ℂ) := by
    refine ⟨Complex.ofReal ∘ x, fun h => hx.2 (funext fun i => Complex.ofReal_injective
      (congrFun h i)), funext fun i => ?_⟩
    change ((G.adjMatrix ℝ).map Complex.ofRealHom *ᵥ (Complex.ofRealHom ∘ x)) i = _
    rw [← RingHom.map_mulVec, he]
    simp
  exact (le_abs_self t).trans (by simpa using norm_eigenvalue_le_radius G hz)

omit [DecidableEq V] [Nonempty V] in
private theorem perron_pairing {v : V → ℝ} (he : G.adjMatrix ℝ *ᵥ v = radius G • v)
    (x : V → ℝ) : v ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) = v ⬝ᵥ (radius G • x) := by
  rw [dotProduct_mulVec, ← mulVec_transpose, transpose_adjMatrix, he, smul_dotProduct,
    dotProduct_smul]

omit [DecidableEq V] [Nonempty V] in
private theorem weighted_degrees {v : V → ℝ} (he : G.adjMatrix ℝ *ᵥ v = radius G • v) :
    ∑ i, v i * (G.degree i : ℝ) = ∑ i, v i * radius G := by
  simpa [dotProduct] using perron_pairing G he 1

omit [DecidableEq V] in
theorem radius_le_maxDegree : radius G ≤ G.maxDegree := by
  classical
  obtain ⟨_, v, hv, hn, he, _⟩ := perron_data G
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hn
  have hs : 0 < ∑ j, v j := sum_pos' (fun j _ => hv j)
    ⟨i, mem_univ _, lt_of_le_of_ne (hv i) (Ne.symm hi)⟩
  apply le_of_mul_le_mul_left _ hs
  simpa only [sum_mul] using (weighted_degrees G he).symm.le.trans
    (sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (G.degree_le_maxDegree j)) (hv j))

omit [DecidableEq V] in
theorem norm_eigenvalue_le_maxDegree {z : ℂ} (hz : ComplexEigenvalue (G.adjMatrix ℝ) z) :
    ‖z‖ ≤ G.maxDegree := (norm_eigenvalue_le_radius G hz).trans (radius_le_maxDegree G)

omit [DecidableEq V] in
/-- For a connected graph the positive Perron weights detect every deficient degree. -/
theorem radius_eq_maxDegree_iff (hc : G.Connected) :
    radius G = G.maxDegree ↔ G.IsRegularOfDegree G.maxDegree := by
  classical
  obtain ⟨_, v, hv, hn, he, _⟩ := perron_data G
  have hp := irreducible_vector_pos (adjacency_nonneg G) (adjacency_irreducible G hc) hv hn he
  have h := weighted_degrees G he
  constructor
  · intro hr i
    rw [hr] at h
    have hi := (sum_eq_sum_iff_of_le (fun j (_ : j ∈ univ) =>
      mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ).mpr (G.degree_le_maxDegree j)) (hp j).le)).mp
      h i (mem_univ _)
    exact_mod_cast mul_left_cancel₀ (hp i).ne' hi
  · intro hreg
    simp only [hreg.degree_eq, ← sum_mul] at h
    exact (mul_left_cancel₀ (sum_pos (fun j _ => hp j) univ_nonempty).ne' h).symm

/-- The maximum degree itself occurs in the spectrum precisely in the regular case. -/
theorem maxDegree_mem_spectrum_iff (hc : G.Connected) :
    (G.maxDegree : ℝ) ∈ spectrum ℝ (G.adjMatrix ℝ) ↔ G.IsRegularOfDegree G.maxDegree := by
  rw [← radius_eq_maxDegree_iff G hc]
  exact ⟨fun h => le_antisymm (radius_le_maxDegree G) (real_eigenvalue_le G h),
    fun h => h ▸ radius_mem_spectrum G⟩

private theorem shifted_posSemidef :
    ((algebraMap ℝ (Matrix V V ℝ) (radius G)) - G.adjMatrix ℝ).PosSemidef := by
  let B := algebraMap ℝ (Matrix V V ℝ) (radius G) - G.adjMatrix ℝ
  have hB : B.IsHermitian := by
    simp [B, Algebra.algebraMap_eq_smul_one, isHermitian_iff_isSymm, Matrix.IsSymm]
  apply hB.posSemidef_iff_eigenvalues_nonneg.mpr
  intro i
  have hi := hB.eigenvalues_mem_spectrum_real i
  change hB.eigenvalues i ∈ spectrum ℝ (algebraMap ℝ
      (Matrix V V ℝ) (radius G) - G.adjMatrix ℝ) at hi
  rw [← spectrum.singleton_sub_eq] at hi
  obtain ⟨r, hr, t, ht, he⟩ := hi
  obtain rfl : r = radius G := hr
  exact he ▸ sub_nonneg.mpr (real_eigenvalue_le G ht)

omit [Nonempty V] in
private theorem shifted_mulVec (x : V → ℝ) :
    (algebraMap ℝ (Matrix V V ℝ) (radius G) - G.adjMatrix ℝ) *ᵥ x =
      radius G • x - G.adjMatrix ℝ *ᵥ x := by
  rw [Algebra.algebraMap_eq_smul_one, sub_mulVec, smul_mulVec, one_mulVec]

omit [DecidableEq V] [Nonempty V] in
private theorem denominator_pos {x : V → ℝ} (hx : x ≠ 0) : 0 < x ⬝ᵥ x := by
  simpa using (dotProduct_self_star_pos_iff.mpr hx)

omit [DecidableEq V] in
theorem rayleigh_le_radius {x : V → ℝ} (hx : x ≠ 0) : rayleigh G x ≤ radius G := by
  classical
  apply (div_le_iff₀ (denominator_pos hx)).mpr
  have h := (shifted_posSemidef G).dotProduct_mulVec_nonneg x
  simpa [shifted_mulVec, dotProduct_sub, dotProduct_smul] using h

omit [DecidableEq V] in
theorem rayleigh_eq_radius_iff {x : V → ℝ} (hx : x ≠ 0) :
    rayleigh G x = radius G ↔ G.adjMatrix ℝ *ᵥ x = radius G • x := by
  classical
  rw [rayleigh, div_eq_iff (denominator_pos hx).ne']
  have h := (shifted_posSemidef G).dotProduct_mulVec_zero_iff (x := x)
  simp only [star_trivial, shifted_mulVec, dotProduct_sub, dotProduct_smul, sub_eq_zero,
    smul_eq_mul] at h
  exact eq_comm.trans (h.trans eq_comm)

omit [DecidableEq V] in
theorem averageDegree_le_radius : averageDegree G ≤ radius G := by
  rw [← rayleigh_one]
  exact rayleigh_le_radius G one_ne_zero

omit [DecidableEq V] in
theorem averageDegree_lt_radius_of_nonregular (hn : ¬ G.IsRegularOfDegree G.maxDegree) :
    averageDegree G < radius G := by
  classical
  refine lt_of_le_of_ne (averageDegree_le_radius G) fun he => hn ?_
  rw [← rayleigh_one] at he
  have h := (rayleigh_eq_radius_iff G one_ne_zero).mp he
  obtain ⟨m, hm⟩ := G.exists_maximal_degree_vertex
  have hd (i : V) : (G.degree i : ℝ) = radius G := by simpa using congrFun h i
  intro i
  rw [hm]
  exact_mod_cast (hd i).trans (hd m).symm

omit [DecidableEq V] in
private theorem abs_eigenvector (hc : G.Connected) {x : V → ℝ}
    (hx : G.adjMatrix ℝ *ᵥ x = -(radius G) • x) :
    G.adjMatrix ℝ *ᵥ (fun i => |x i|) = radius G • (fun i => |x i|) := by
  classical
  obtain ⟨hr, v, hv, hn, he, _⟩ := perron_data G
  have hp := irreducible_vector_pos (adjacency_nonneg G) (adjacency_irreducible G hc) hv hn he
  let y := fun i => |x i|
  have hle : radius G • y ≤ G.adjMatrix ℝ *ᵥ y := by
    intro i
    have hi := congrArg abs (congrFun hx i)
    simp [abs_mul, abs_of_nonneg hr] at hi
    simpa only [y, Pi.smul_apply, smul_eq_mul, adjMatrix_mulVec_apply, ← hi] using
      abs_sum_le_sum_abs x (G.neighborFinset i)
  have hsum := (perron_pairing G he y).symm
  have hcoord := (sum_eq_sum_iff_of_le (fun i (_ : i ∈ univ) =>
    mul_le_mul_of_nonneg_left (hle i) (hp i).le)).mp hsum
  exact funext fun i => (mul_left_cancel₀ (hp i).ne' (hcoord i (mem_univ i))).symm

/-- At the negative endpoint every edge joins opposite signs of a nonvanishing eigenvector. -/
theorem bipartite_of_neg_radius_mem_spectrum (hc : G.Connected)
    (ht : -(radius G) ∈ spectrum ℝ (G.adjMatrix ℝ)) : G.IsBipartite := by
  rw [← Matrix.spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum] at ht
  obtain ⟨x, hx⟩ := ht.exists_hasEigenvector
  have he : G.adjMatrix ℝ *ᵥ x = -(radius G) • x := hx.apply_eq_smul
  have ha := abs_eigenvector G hc he
  have hn : (fun i => |x i|) ≠ 0 := fun h => hx.2 (funext fun i => abs_eq_zero.mp (congrFun h i))
  have hp := irreducible_vector_pos (adjacency_nonneg G) (adjacency_irreducible G hc)
    (v := fun i => |x i|) (fun i => abs_nonneg _) hn ha
  refine ⟨fun i => if 0 < x i then 0 else 1, fun {i j} hij => ?_⟩
  have hsum := congrFun he i
  have habs := congrFun ha i
  simp only [adjMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul] at hsum habs
  have hj := (G.mem_neighborFinset i j).mpr hij
  by_cases hi : 0 < x i
  · rw [abs_of_pos hi] at habs
    have h : ∑ k ∈ G.neighborFinset i, -x k = ∑ k ∈ G.neighborFinset i, |x k| := by
      rw [sum_neg_distrib, hsum, habs]; ring
    have heq := (sum_eq_sum_iff_of_le (fun k (_ : k ∈ G.neighborFinset i) =>
      neg_le_abs (x k))).mp h j hj
    have hj' : ¬0 < x j := by
      intro hpos
      rw [abs_of_pos hpos] at heq
      linarith
    simp [hi, hj']
  · rw [abs_of_nonpos (le_of_not_gt hi)] at habs
    have h : ∑ k ∈ G.neighborFinset i, x k = ∑ k ∈ G.neighborFinset i, |x k| := by
      rw [hsum, habs]; ring
    have heq := (sum_eq_sum_iff_of_le (fun k (_ : k ∈ G.neighborFinset i) =>
      le_abs_self (x k))).mp h j hj
    have hj' : 0 < x j := heq ▸ hp j
    simp [hi, hj']

section Bipartition
omit [Nonempty V]

/-- Diagonal involution implementing the change of sign on one color class. -/
theorem exists_sign_conjugation (hb : G.IsBipartite) :
    ∃ d : V → ℝ, diagonal d * diagonal d = 1 ∧
      diagonal d * G.adjMatrix ℝ * diagonal d = -G.adjMatrix ℝ := by
  obtain ⟨c⟩ := hb
  let d (i : V) : ℝ := if c i = 0 then 1 else -1
  refine ⟨d, ?_, ?_⟩
  · rw [diagonal_mul_diagonal]
    have hh : (fun i => d i * d i) = (1 : V → ℝ) := by
      funext i; by_cases h : c i = 0 <;> simp [d, h]
    rw [hh]
    exact diagonal_one
  · ext i j
    simp only [mul_diagonal, diagonal_mul, adjMatrix_apply]
    split_ifs with h
    · have hc := c.valid h
      have : c i = 0 ∧ c j ≠ 0 ∨ c i ≠ 0 ∧ c j = 0 := by omega
      rcases this with ⟨hi, hj⟩ | ⟨hi, hj⟩ <;> simp [d, hi, hj, h]
    · simp [h]

/-- Spectral symmetry as equality of multisets of characteristic roots. -/
theorem roots_symmetric_of_bipartite (hb : G.IsBipartite) :
    (G.adjMatrix ℝ).charpoly.roots.map Neg.neg = (G.adjMatrix ℝ).charpoly.roots := by
  obtain ⟨d, hd, hc⟩ := exists_sign_conjugation G hb
  have hchar : (-G.adjMatrix ℝ).charpoly = (G.adjMatrix ℝ).charpoly := by
    rw [← hc, charpoly_mul_comm, ← Matrix.mul_assoc, hd, one_mul]
  let H := adjacency_hermitian G
  let U := H.eigenvectorUnitary
  let L := H.eigenvalues
  have hdiag : -G.adjMatrix ℝ = Unitary.conjStarAlgAut ℝ _ U (diagonal (-L)) := by
    rw [show diagonal (-L) = -diagonal L from (diagonal_neg _).symm, map_neg]
    exact congrArg Neg.neg H.spectral_theorem
  calc
    _ = univ.val.map (fun i => -L i) := by rw [H.roots_charpoly_eq_eigenvalues]; simp [L]
    _ = (-G.adjMatrix ℝ).charpoly.roots := by
      rw [hdiag, Unitary.conjStarAlgAut_apply, charpoly_mul_comm, ← Matrix.mul_assoc]
      simp only [Unitary.coe_star_mul_self, one_mul, charpoly_diagonal]
      rw [Polynomial.roots_prod]
      · simp
      · exact prod_ne_zero_iff.mpr fun _ _ => Polynomial.X_sub_C_ne_zero _
    _ = _ := congrArg Polynomial.roots hchar

end Bipartition

theorem bipartite_iff_symmetric_spectrum (hc : G.Connected) :
    G.IsBipartite ↔ (G.adjMatrix ℝ).charpoly.roots.map Neg.neg =
        (G.adjMatrix ℝ).charpoly.roots := by
  refine ⟨roots_symmetric_of_bipartite G, fun h => bipartite_of_neg_radius_mem_spectrum G hc ?_⟩
  have hmem (t : ℝ) : t ∈ spectrum ℝ (G.adjMatrix ℝ) ↔ t ∈ (G.adjMatrix ℝ).charpoly.roots := by
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly,
        Polynomial.mem_roots (G.adjMatrix ℝ).charpoly_monic.ne_zero]
  exact (hmem _).mpr (h ▸ Multiset.mem_map_of_mem Neg.neg ((hmem _).mp (radius_mem_spectrum G)))

theorem even_closed_walk_of_neg_radius_mem_spectrum (hc : G.Connected)
    (ht : -(radius G) ∈ spectrum ℝ (G.adjMatrix ℝ)) {i : V} (p : G.Walk i i) : Even p.length := by
  obtain ⟨c⟩ := bipartite_of_neg_radius_mem_spectrum G hc ht
  apply even_closed_walk G (c := fun v => (c v : ZMod 2)) _ p
  intro v w hvw
  have h := c.valid hvw
  change c w = c v + 1
  omega

section Moments
omit [Nonempty V]

theorem sum_eigenvalues_eq_zero : ∑ i, (adjacency_hermitian G).eigenvalues i = 0 := by
  simpa using (adjacency_hermitian G).trace_eq_sum_eigenvalues.symm

theorem sum_sq_eigenvalues_eq_trace_sq :
    ∑ i, (adjacency_hermitian G).eigenvalues i ^ 2 = ((G.adjMatrix ℝ) ^ 2).trace := by
  let H := adjacency_hermitian G
  conv_rhs => rw [H.spectral_theorem, ← map_pow, Unitary.conjStarAlgAut_apply, trace_mul_cycle]
  simp [diagonal_pow, trace_diagonal]

theorem trace_sq_eq_twice_card_edges :
    ((G.adjMatrix ℝ) ^ 2).trace = 2 * G.edgeFinset.card := by
  simp only [sq, trace, diag_apply, adjMatrix_mul_self_apply_self]
  exact_mod_cast G.sum_degrees_eq_twice_card_edges

end Moments

end
end ChemPaperLib.Structure.AdjacencySpectrum
