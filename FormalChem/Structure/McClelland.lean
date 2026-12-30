module

public import Chemlib.Structure.AdjacencySpectrum
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-! # McClelland bounds for total π-electron energy

## Model assumptions

For the real, unweighted adjacency matrix of a finite simple graph, graph energy is the
sum of the absolute eigenvalues with multiplicity. In half-filled alternant Hückel systems
this counts the positive bonding levels twice, in units of the resonance integral.

* Scope note: The sharp upper bound is `√(2mn)`. The catalog's
  `2√(mn)` is a weaker consequence.
* Scope note: Equality means that the absolute eigenvalues are constant.
  The graph is edgeless or 1-regular. The acyclic path on three vertices has energy
  `2√2 < √12`, whereas ethylene attains the bound.

Reference: B. J. McClelland, “Properties of the Latent Roots of a Matrix: The Estimation
of π-Electron Energies”, J. Chem. Phys. 54 (1971), 640–643.

## Physical Scope
- Quantities use the units and types declared by this module.
- Positivity and regularity hypotheses mark its admissible regime.
- Equations follow the stated coordinates and constitutive conventions.
- Results cover the finite or asymptotic regime in their hypotheses.
- Behavior outside those hypotheses is not inferred by these results.
-/

@[expose] public section

namespace FormalChem.Structure.McClelland

open Finset Matrix SimpleGraph
open Chemlib.Structure.AdjacencySpectrum

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Total graph energy in units of the absolute Hückel resonance integral. -/
def energy : ℝ := ∑ i, |(adjacency_hermitian G).eigenvalues i|

/-- The sharp upper bound for a graph with `m` edges and `n` vertices. -/
def upperBound (m n : ℕ) : ℝ := Real.sqrt (2 * (m : ℝ) * n)

private theorem energy_nonneg : 0 ≤ energy G := sum_nonneg fun _ _ => abs_nonneg _

private theorem secondMoment :
    ∑ i, |(adjacency_hermitian G).eigenvalues i| ^ 2 = 2 * G.edgeFinset.card := by
  simp only [sq_abs]
  exact (sum_sq_eigenvalues_eq_trace_sq G).trans (trace_sq_eq_twice_card_edges G)

/-- The zero adjacency trace yields the bonding-level sum, in particular for every
bipartite graph. Zero-energy levels contribute zero at any occupancy. -/
theorem energy_eq_twice_positive_sum :
    energy G = 2 * ∑ i with 0 < (adjacency_hermitian G).eigenvalues i,
      (adjacency_hermitian G).eigenvalues i := by
  let l := (adjacency_hermitian G).eigenvalues
  have term (i : V) : |l i| = 2 * (if 0 < l i then l i else 0) - l i := by
    by_cases h : 0 < l i
    · simp [h, abs_of_pos h, two_mul]
    · simp [h, abs_of_nonpos (le_of_not_gt h)]
  change ∑ i, |l i| = _
  simp_rw [term]
  rw [sum_sub_distrib, ← mul_sum, sum_eigenvalues_eq_zero G, sub_zero, sum_filter]

/-- Cauchy–Schwarz for the absolute eigenvalues and the all-ones vector. -/
theorem energy_le_upperBound : energy G ≤ upperBound G.edgeFinset.card (Fintype.card V) := by
  apply Real.le_sqrt_of_sq_le
  rw [← secondMoment G]
  simpa only [energy, mul_one, one_pow, sum_const, card_univ, nsmul_eq_mul] using
    sum_mul_sq_le_sq_mul_sq univ (fun i => |(adjacency_hermitian G).eigenvalues i|)
      (fun _ => (1 : ℝ))

/-- Comparison with the square-root bound. -/
theorem upperBound_le_twice_sqrt (m n : ℕ) :
    upperBound m n ≤ 2 * Real.sqrt ((m : ℝ) * n) := by
  apply Real.sqrt_le_iff.mpr
  constructor
  · positivity
  · nlinarith [Real.sq_sqrt (show 0 ≤ (m : ℝ) * n by positivity),
      show 0 ≤ (m : ℝ) * n by positivity]

/-- Strict growth of the bound with edge count. -/
theorem upperBound_strictMono_edges {n : ℕ} (hn : 0 < n) :
    StrictMono (fun m => upperBound m n) := by
  intro a b h
  apply Real.sqrt_lt_sqrt (by positivity)
  gcongr

/-- Strict growth of the bound with vertex count. -/
theorem upperBound_strictMono_vertices {m : ℕ} (hm : 0 < m) :
    StrictMono (upperBound m) := by
  intro a b h
  apply Real.sqrt_lt_sqrt (by positivity)
  gcongr

/-- Equality in Cauchy–Schwarz, including the graph on zero vertices. -/
theorem energy_eq_upperBound_iff_abs :
    energy G = upperBound G.edgeFinset.card (Fintype.card V) ↔
      ∀ i j, |(adjacency_hermitian G).eigenvalues i| = |(adjacency_hermitian G).eigenvalues j| := by
  let x := fun i => |(adjacency_hermitian G).eigenvalues i|
  let n : ℝ := Fintype.card V
  let s := energy G
  have hs : ∑ i, x i = s := rfl
  have hq := secondMoment G
  change ∑ i, x i ^ 2 = _ at hq
  rw [eq_comm, upperBound, Real.sqrt_eq_iff_eq_sq (by positivity) (energy_nonneg G)]
  change 2 * (G.edgeFinset.card : ℝ) * n = s ^ 2 ↔ ∀ i j, x i = x j
  rw [← hq]
  cases isEmpty_or_nonempty V with
  | inl he => simp [n, s, energy]
  | inr he =>
    have hn : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
    constructor
    · intro h
      let a := s / n
      have ha : a * n = s := div_mul_cancel₀ _ hn.ne'
      have hv : ∑ i, (x i - a) ^ 2 = 0 := by
        simp_rw [sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, hs]
        simp only [sum_const, card_univ, nsmul_eq_mul]
        change _ + n * a ^ 2 = 0
        apply (mul_eq_zero.mp (show (_ + n * a ^ 2) * n = 0 by
          nlinarith only [h, ha, congrArg (fun t : ℝ => t^2) ha])).resolve_right hn.ne'
      have heach := (sum_sq_eq_zero_iff univ (fun i => x i - a)).mp hv
      intro i j
      linarith [heach i (mem_univ i), heach j (mem_univ j)]
    · intro h
      obtain ⟨k⟩ := he
      rw [← hs]
      simp only [h _ k, sum_const, card_univ, nsmul_eq_mul]
      change n * x k ^ 2 * n = (n * x k) ^ 2
      ring

/-- At equality each eigenvalue magnitude is the root-mean-square adjacency eigenvalue. -/
theorem energy_eq_upperBound_iff_magnitude :
    energy G = upperBound G.edgeFinset.card (Fintype.card V) ↔
      ∀ i, |(adjacency_hermitian G).eigenvalues i| =
        Real.sqrt (2 * (G.edgeFinset.card : ℝ) / Fintype.card V) := by
  rw [energy_eq_upperBound_iff_abs]
  constructor
  · intro h i
    let _ : Nonempty V := ⟨i⟩
    have hn : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hm := secondMoment G
    simp only [h _ i, sum_const, card_univ, nsmul_eq_mul] at hm
    apply Eq.symm
    apply (Real.sqrt_eq_iff_eq_sq (by positivity) (abs_nonneg _)).mpr
    rw [div_eq_iff hn, mul_comm (_ ^ 2)]
    exact hm.symm
  · exact fun h i j => (h i).trans (h j).symm

private theorem square_eq_scalar_iff (c : ℝ) :
    G.adjMatrix ℝ ^ 2 = c • (1 : Matrix V V ℝ) ↔
      ∀ i, (adjacency_hermitian G).eigenvalues i ^ 2 = c := by
  let H := adjacency_hermitian G
  let U := Unitary.conjStarAlgAut ℝ _ H.eigenvectorUnitary
  have hdiag : G.adjMatrix ℝ = U (diagonal H.eigenvalues) := H.spectral_theorem
  have hc : U (diagonal (fun _ => c)) = c • (1 : Matrix V V ℝ) := by
    have h : diagonal (fun _ : V => c) = c • (1 : Matrix V V ℝ) := by
      ext i j
      by_cases h : i = j <;> simp [h]
    rw [h, map_smul, map_one]
  conv_lhs => lhs; rw [hdiag]
  rw [← map_pow, diagonal_pow, ← hc]
  exact (EquivLike.injective U).eq_iff.trans (diagonal_injective.eq_iff.trans funext_iff)

private theorem abs_const_iff_scalar :
    (∀ i j, |(adjacency_hermitian G).eigenvalues i| = |(adjacency_hermitian G).eigenvalues j|) ↔
      ∃ c : ℝ, G.adjMatrix ℝ ^ 2 = c • (1 : Matrix V V ℝ) := by
  simp_rw [square_eq_scalar_iff]
  constructor
  · intro h
    cases isEmpty_or_nonempty V with
    | inl he => exact ⟨0, isEmptyElim⟩
    | inr he =>
      obtain ⟨k⟩ := he
      exact ⟨(adjacency_hermitian G).eigenvalues k ^ 2, fun i => by rw [← sq_abs, h i k, sq_abs]⟩
  · rintro ⟨c, hc⟩ i j
    simpa only [Real.sqrt_sq_eq_abs] using congrArg Real.sqrt ((hc i).trans (hc j).symm)

private theorem regular_of_scalar {c : ℝ} (h : G.adjMatrix ℝ ^ 2 = c • (1 : Matrix V V ℝ)) :
    G.IsRegularOfDegree 0 ∨ G.IsRegularOfDegree 1 := by
  have hd (i : V) : (G.degree i : ℝ) = c := by
    simpa only [sq, adjMatrix_mul_self_apply_self, Matrix.smul_apply, one_apply_eq, smul_eq_mul,
      mul_one] using congrArg (fun M : Matrix V V ℝ => M i i) h
  cases isEmpty_or_nonempty V with
  | inl he => exact Or.inl isEmptyElim
  | inr he =>
    obtain ⟨k⟩ := he
    have hone : G.adjMatrix ℝ *ᵥ 1 = fun _ => c := funext fun i => by simpa using hd i
    have hr := congrArg (fun M : Matrix V V ℝ => (M *ᵥ 1) k) h
    simp only [sq, ← mulVec_mulVec, hone, adjMatrix_mulVec_apply, sum_const,
      card_neighborFinset_eq_degree, nsmul_eq_mul, hd, smul_mulVec, one_mulVec,
      Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one] at hr
    have hc : c = 0 ∨ c = 1 := by
      have : c * (c - 1) = 0 := by nlinarith
      exact (mul_eq_zero.mp this).imp_right sub_eq_zero.mp
    rcases hc with rfl | rfl
    · exact Or.inl (fun i => by exact_mod_cast hd i)
    · exact Or.inr (fun i => by exact_mod_cast hd i)

private theorem square_of_regular_zero (h : G.IsRegularOfDegree 0) :
    G.adjMatrix ℝ ^ 2 = 0 := by
  ext i j
  have hi : G.neighborFinset i = ∅ := card_eq_zero.mp (h i)
  rw [sq, adjMatrix_mul_apply, hi, sum_empty, Matrix.zero_apply]

private theorem square_of_regular_one (h : G.IsRegularOfDegree 1) :
    G.adjMatrix ℝ ^ 2 = 1 := by
  ext i j
  obtain rfl | hij := eq_or_ne i j
  · simp only [sq, adjMatrix_mul_self_apply_self, h i, Nat.cast_one, one_apply_eq]
  rw [sq, adjMatrix_mul_apply, one_apply_ne hij]
  apply sum_eq_zero
  intro k hk
  have hki := (G.mem_neighborFinset i k).mp hk |>.symm
  obtain ⟨w, _, hw⟩ := degree_eq_one_iff_existsUnique_adj.mp (h k)
  have hkj : ¬ G.Adj k j := fun hj => hij ((hw i hki).trans (hw j hj).symm)
  simp [adjMatrix_apply, hkj]

/-- The only simple graphs attaining the bound are edgeless graphs and perfect matchings. -/
theorem energy_eq_upperBound_iff_regular :
    energy G = upperBound G.edgeFinset.card (Fintype.card V) ↔
      G.IsRegularOfDegree 0 ∨ G.IsRegularOfDegree 1 := by
  rw [energy_eq_upperBound_iff_abs, abs_const_iff_scalar]
  constructor
  · rintro ⟨c, h⟩
    exact regular_of_scalar G h
  · rintro (h | h)
    · exact ⟨0, by simpa using square_of_regular_zero G h⟩
    · exact ⟨1, by simpa using square_of_regular_one G h⟩

/-- Equality criterion using the squared adjacency matrix. -/
theorem energy_eq_upperBound_iff_square :
    energy G = upperBound G.edgeFinset.card (Fintype.card V) ↔
      G.adjMatrix ℝ ^ 2 = 0 ∨ G.adjMatrix ℝ ^ 2 = 1 := by
  constructor
  · exact fun h => ((energy_eq_upperBound_iff_regular G).mp h).imp
      (square_of_regular_zero G) (square_of_regular_one G)
  · rw [energy_eq_upperBound_iff_abs, abs_const_iff_scalar]
    rintro (h | h)
    · exact ⟨0, by simpa using h⟩
    · exact ⟨1, by simpa using h⟩

omit [DecidableEq V] in
/-- Each vertex index occurs in each coordinate of the ordered off-diagonal
exactly `n - 1` times. This identity also allows zero factors. -/
private theorem offDiag_product (x : V → ℝ) :
    ∏ p ∈ (univ : Finset V).offDiag, (x p.1 * x p.2) =
      (∏ i, x i) ^ (2 * (Fintype.card V - 1)) := by
  classical
  have hf : (univ : Finset V).offDiag = (univ : Finset (V × V)).filter (fun p => p.1 ≠ p.2) := by
    ext p
    simp [mem_offDiag]
  have row (i : V) : (∏ j : V, if i ≠ j then x i else 1) = x i ^ (Fintype.card V - 1) := by
    rw [← prod_filter, filter_ne]
    simp
  have col (j : V) : (∏ i : V, if i ≠ j then x j else 1) = x j ^ (Fintype.card V - 1) := by
    rw [← prod_filter, filter_ne']
    simp
  rw [prod_mul_distrib, hf]
  simp only [prod_filter, Fintype.prod_prod_type]
  conv_lhs => rhs; rw [prod_comm]
  simp_rw [row, col, prod_pow]
  ring

/-- McClelland's determinant lower bound. The arithmetic mean is taken over the
`n(n−1)` ordered products of absolute eigenvalues with distinct indices. -/
theorem lowerBound_le_energy :
    Real.sqrt (2 * (G.edgeFinset.card : ℝ) +
      Fintype.card V * ((Fintype.card V : ℝ) - 1) *
        |(G.adjMatrix ℝ).det| ^ (2 / (Fintype.card V : ℝ))) ≤ energy G := by
  let x := fun i => |(adjacency_hermitian G).eigenvalues i|
  let pairs := (univ : Finset V).offDiag
  let z := fun p : V × V => x p.1 * x p.2
  let n : ℝ := Fintype.card V
  have hx (i : V) : 0 ≤ x i := abs_nonneg _
  have hz (p : V × V) : 0 ≤ z p := mul_nonneg (hx _) (hx _)
  have splitSum : energy G ^ 2 = (∑ i, x i ^ 2) + ∑ p ∈ pairs, z p := by
    change (∑ i, x i) ^ 2 = _
    rw [sq, sum_mul_sum, ← sum_product', ← diag_union_offDiag, sum_union (disjoint_diag_offDiag _),
      sum_diag]
    simp [z, pairs, sq]
  apply Real.sqrt_le_iff.mpr
  refine ⟨energy_nonneg G, ?_⟩
  rw [splitSum, ← secondMoment G]
  apply add_le_add_right
  change n * (n - 1) * _ ≤ _
  by_cases hn : 1 < Fintype.card V
  · have hn' : 1 < n := by dsimp [n]; exact_mod_cast hn
    have hcard : (pairs.card : ℝ) = n * (n - 1) := by
      dsimp [pairs, n]
      rw [offDiag_card, card_univ, ← Nat.mul_sub_one, Nat.cast_mul, Nat.cast_sub (by omega)]
      simp
    have hp : 0 < n * (n - 1) := by nlinarith
    have hmean := Real.geom_mean_le_arith_mean pairs (fun _ => 1) z
      (fun _ _ => zero_le_one) (by simpa [hcard] using hp) (fun p _ => hz p)
    simp only [Real.rpow_one, one_mul, sum_const, nsmul_eq_mul, mul_one, hcard] at hmean
    have hd : ∏ i, x i = |(G.adjMatrix ℝ).det| := by
      rw [(adjacency_hermitian G).det_eq_prod_eigenvalues, abs_prod]
      rfl
    have hprod : ∏ p ∈ pairs, z p = |(G.adjMatrix ℝ).det| ^ (2 * (Fintype.card V - 1)) :=
      (offDiag_product x).trans (by rw [hd])
    rw [hprod, ← Real.rpow_natCast_mul (abs_nonneg _)] at hmean
    have hexp : ((2 * (Fintype.card V - 1) : ℕ) : ℝ) * (n * (n - 1))⁻¹ = 2 / n := by
      rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one, Nat.cast_ofNat]
      change 2 * (n - 1) * (n * (n - 1))⁻¹ = 2 / n
      field_simp
    rw [hexp] at hmean
    simpa only [mul_comm (n * (n - 1))] using (le_div_iff₀ hp).mp hmean
  · have hsmall : n = 0 ∨ n = 1 := by
      rcases (show Fintype.card V = 0 ∨ Fintype.card V = 1 by omega) with h | h <;> simp [n, h]
    rcases hsmall with h | h <;> simp [h, sum_nonneg fun p (_ : p ∈ pairs) => hz p]

/-- The ethylene skeleton is a single edge; its graph energy attains the bound. -/
theorem ethylene_energy :
    energy (⊤ : SimpleGraph (Fin 2)) = 2 ∧
      energy (⊤ : SimpleGraph (Fin 2)) = upperBound 1 2 := by
  let K := (⊤ : SimpleGraph (Fin 2))
  have hr : K.IsRegularOfDegree 1 := by
    intro i
    rw [← card_neighborFinset_eq_degree, neighborFinset_top]
    fin_cases i <;> decide
  have h := (energy_eq_upperBound_iff_regular K).mpr (Or.inr hr)
  have he : K.edgeFinset.card = 1 := by
    rw [card_edgeFinset_top_eq_card_choose_two]
    decide
  rw [he, Fintype.card_fin] at h
  exact ⟨h.trans (by apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by norm_num)).mpr; norm_num), h⟩

open Polynomial in
/-- Roots with multiplicities for the three-site allyl skeleton. -/
theorem allyl_spectrum :
    ((pathGraph 3).adjMatrix ℝ).charpoly.roots =
      {0} + {Real.sqrt 2} + {-Real.sqrt 2} := by
  have hpoly : ((pathGraph 3).adjMatrix ℝ).charpoly =
      X * (X - C (Real.sqrt 2)) * (X - C (-Real.sqrt 2)) := by
    have hs : (C (Real.sqrt 2) : ℝ[X]) ^ 2 = 2 := by
      rw [← map_pow, Real.sq_sqrt (by norm_num), map_ofNat]
    norm_num [charpoly, det_fin_three, charmatrix_apply, diagonal_apply, adjMatrix_apply,
      pathGraph_adj]
    linear_combination (norm := ring) X * hs
  rw [hpoly, roots_mul, roots_mul, roots_X, roots_X_sub_C, roots_X_sub_C]
  · exact mul_ne_zero X_ne_zero (X_sub_C_ne_zero _)
  · exact mul_ne_zero (mul_ne_zero X_ne_zero (X_sub_C_ne_zero _)) (X_sub_C_ne_zero _)

/-- An acyclic skeleton with strict inequality: the two-edge path has energy `2√2`. -/
theorem allyl_acyclic_strict :
    (pathGraph 3).IsAcyclic ∧ (pathGraph 3).edgeFinset.card = 2 ∧
      energy (pathGraph 3) = 2 * Real.sqrt 2 ∧ energy (pathGraph 3) < upperBound 2 3 := by
  have he : (pathGraph 3).edgeFinset.card = 2 := by decide
  have h := congrArg (fun s : Multiset ℝ => (s.map abs).sum) allyl_spectrum
  rw [(adjacency_hermitian (pathGraph 3)).roots_charpoly_eq_eigenvalues] at h
  have ha : energy (pathGraph 3) = 2 * Real.sqrt 2 := by
    simpa [energy, Finset.sum, two_mul, abs_of_nonneg (Real.sqrt_nonneg _)] using h
  refine ⟨isAcyclic_pathGraph 3, he, ha, ?_⟩
  rw [ha]
  apply (Real.lt_sqrt (by positivity)).mpr
  norm_num
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

end
end FormalChem.Structure.McClelland
