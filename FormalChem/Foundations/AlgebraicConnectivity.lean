module

public import Chemlib.Foundations.MatrixTree
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Algebra.Order.Star.Real

/-! # Algebraic connectivity

Edge labels and the incidence Laplacian are those of `MatrixTree`. Each label
counts once in the energy, including when several labels have the same endpoints.
The spectral order in Mathlib is decreasing, so index |V| − 2 gives λ₂.

References: M. Fiedler, *Algebraic connectivity of graphs* (1973), and
*A property of eigenvectors of nonnegative symmetric matrices and its application
to graph theory* (1975).

## Physical Scope
- Quantities use the units and types declared by this module.
- Positivity and regularity hypotheses mark its admissible regime.
- Equations follow the stated coordinates and constitutive conventions.
- Results cover the finite or asymptotic regime in their hypotheses.
- Behavior outside those hypotheses is not inferred by these results.
-/

@[expose] public section

namespace FormalChem.Foundations.AlgebraicConnectivity

open Matrix Finset Chemlib.Foundations.MatrixTree
open scoped BigOperators
noncomputable section

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] (G : Graph V E)

omit [Fintype V] in
/-- The graph Laplacian is positive semidefinite. -/
theorem laplacian_posSemidef : G.laplacian.PosSemidef := by
  simpa only [Graph.laplacian, conjTranspose_eq_transpose_of_trivial] using
    posSemidef_self_mul_conjTranspose G.incidence

/-- The constant vector belongs to the Laplacian kernel. -/
theorem laplacian_one : G.laplacian *ᵥ (1 : V → ℝ) = 0 :=
  (laplacian_kernel_iff G _).2 fun _ => rfl

/-- Sum over both orientations of each undirected edge label. -/
theorem laplacian_energy (x : V → ℝ) :
    x ⬝ᵥ (G.laplacian *ᵥ x) = (∑ e, ((x (G.tail e) - x (G.head e)) ^ 2 +
      (x (G.head e) - x (G.tail e)) ^ 2)) / 2 := by
  rw [laplacian_quadratic_form, eq_div_iff (by norm_num), sum_mul]
  exact sum_congr rfl fun _ _ => by ring

/-- The multiplicity of zero counts the connected components. -/
theorem zero_multiplicity :
    Module.finrank ℝ (LinearMap.ker G.laplacian.mulVecLin) = Nat.card G.Component :=
  kernel_finrank G

/-- Spectral multiplicity counts repeated occurrences in the Hermitian spectrum. -/
theorem zero_eigenvalue_count :
    Fintype.card {v // (laplacian_posSemidef G).1.eigenvalues v = 0} = Nat.card G.Component := by
  classical
  let ev := (laplacian_posSemidef G).1.eigenvalues
  have h := G.laplacian.mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_range_mulVecLin] at h
  rw [(laplacian_posSemidef G).1.rank_eq_card_non_zero_eigs, kernel_finrank, Module.finrank_pi] at h
  change Fintype.card {v // ev v ≠ 0} + Nat.card G.Component = _ at h
  change Fintype.card {v // ev v = 0} = _
  rw [Fintype.card_subtype_compl (fun v => ev v = 0)] at h
  have hc := Fintype.card_subtype_le (fun v => ev v = 0)
  omega

private theorem symmetric_form (x y : V → ℝ) :
    x ⬝ᵥ (G.laplacian *ᵥ y) = y ⬝ᵥ (G.laplacian *ᵥ x) := by
  have h := (laplacian_posSemidef G).1.eq
  rw [conjTranspose_eq_transpose_of_trivial] at h
  exact IsSymm.dotProduct_mulVec_comm h

omit [DecidableEq V] in
private theorem norm_pos {x : V → ℝ} (hx : x ≠ 0) : 0 < x ⬝ᵥ x := by
  simpa using (dotProduct_star_self_pos_iff (v := x)).2 hx

private abbrev spectrumAt := (laplacian_posSemidef G).1.eigenvalues₀
private abbrev basis := (isSymmetric_toEuclideanLin_iff.mpr
  (laplacian_posSemidef G).1).eigenvectorBasis finrank_euclideanSpace
private abbrev vec (i : Fin (Fintype.card V)) : V → ℝ := ⇑(basis G i)

private theorem basis_eigen (i : Fin (Fintype.card V)) :
    G.laplacian *ᵥ vec G i = spectrumAt G i • vec G i := by
  simpa only [vec, basis, toLpLin_apply] using!
    congr(⇑$((isSymmetric_toEuclideanLin_iff.mpr (laplacian_posSemidef G).1).apply_eigenvectorBasis
      finrank_euclideanSpace i))

private theorem basis_dot (i j : Fin (Fintype.card V)) :
    vec G i ⬝ᵥ vec G j = if i = j then 1 else 0 := by
  simpa [EuclideanSpace.inner_eq_star_dotProduct, vec, eq_comm] using
    (orthonormal_iff_ite.mp (basis G).orthonormal j i)

private theorem parseval (x y : V → ℝ) :
    ∑ i, (vec G i ⬝ᵥ x) * (vec G i ⬝ᵥ y) = x ⬝ᵥ y := by
  simpa only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    WithLp.ofLp_toLp, vec, dotProduct_comm y] using
    (basis G).sum_inner_mul_inner (WithLp.toLp 2 x) (WithLp.toLp 2 y)

private theorem coeff_eigen (i : Fin (Fintype.card V)) (x : V → ℝ) :
    vec G i ⬝ᵥ (G.laplacian *ᵥ x) = spectrumAt G i * (vec G i ⬝ᵥ x) := by
  rw [symmetric_form, basis_eigen, dotProduct_smul, dotProduct_comm x]
  rfl

private theorem spectrum_nonneg (i : Fin (Fintype.card V)) : 0 ≤ spectrumAt G i := by
  have h := laplacian_quadratic_nonneg G (vec G i)
  simpa [coeff_eigen, basis_dot] using h

private theorem coeff_one (i : Fin (Fintype.card V)) (hi : spectrumAt G i ≠ 0) :
    vec G i ⬝ᵥ 1 = 0 := by
  have h := coeff_eigen G i 1
  rw [laplacian_one, dotProduct_zero] at h
  exact (mul_eq_zero.mp h.symm).resolve_left hi

variable [Nontrivial V]

/-- Zero is a Laplacian eigenvalue. -/
theorem zero_is_eigenvalue : Module.End.HasEigenvalue G.laplacian.mulVecLin 0 :=
  Module.End.hasEigenvalue_of_hasEigenvector (x := (1 : V → ℝ))
    ⟨by
      change 1 ∈ Module.End.eigenspace G.laplacian.mulVecLin 0
      rw [Module.End.eigenspace_zero]
      exact laplacian_one G, one_ne_zero⟩

private abbrev second (V : Type*) [Fintype V] [Nontrivial V] : Fin (Fintype.card V) :=
  ⟨Fintype.card V - 2, by have := Fintype.one_lt_card (α := V); omega⟩

private abbrev lastIdx (V : Type*) [Fintype V] [Nontrivial V] : Fin (Fintype.card V) :=
  ⟨Fintype.card V - 1, by have := Fintype.one_lt_card (α := V); omega⟩

/-- Second smallest eigenvalue, counting multiplicities. -/
@[no_expose] def lambdaTwo := spectrumAt G (second V)

private theorem above_second {i : Fin (Fintype.card V)} (hi : i ≠ lastIdx V) :
    lambdaTwo G ≤ spectrumAt G i := by
  apply (laplacian_posSemidef G).1.eigenvalues₀_antitone
  have hn := Fintype.one_lt_card (α := V)
  have h := i.isLt
  have hne : i.val ≠ Fintype.card V - 1 := fun he => hi (Fin.ext he)
  change i.val ≤ Fintype.card V - 2
  omega

private theorem last_coeff_zero {x : V → ℝ} (hx : ∑ v, x v = 0) (hp : 0 < lambdaTwo G) :
    vec G (lastIdx V) ⬝ᵥ x = 0 := by
  have h (i) (hi : i ≠ lastIdx V) := coeff_one G i (hp.trans_le (above_second G hi)).ne'
  have hp1 := parseval G 1 1
  rw [Fintype.sum_eq_single (lastIdx V) (fun i hi => by rw [h i hi, zero_mul]),
    one_dotProduct_one] at hp1
  have hn : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hlast : vec G (lastIdx V) ⬝ᵥ 1 ≠ 0 := fun hz => hn (by simpa [hz] using hp1.symm)
  have hpx := parseval G x 1
  rw [Fintype.sum_eq_single (lastIdx V) (fun i hi => by rw [h i hi, mul_zero]),
    dotProduct_one x, hx] at hpx
  exact (mul_eq_zero.mp hpx).resolve_right hlast

private theorem gap_expansion (x : V → ℝ) :
    ∑ i, (spectrumAt G i - lambdaTwo G) * (vec G i ⬝ᵥ x)^2 =
      x ⬝ᵥ (G.laplacian *ᵥ x) - lambdaTwo G * (x ⬝ᵥ x) := by
  rw [← parseval G x (G.laplacian *ᵥ x), ← parseval G x x, mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by rw [coeff_eigen]; ring

private theorem gap_term_nonneg {x : V → ℝ} (hx : ∑ v, x v = 0) (i) :
    0 ≤ (spectrumAt G i - lambdaTwo G) * (vec G i ⬝ᵥ x)^2 := by
  by_cases h : i = lastIdx V ∧ 0 < lambdaTwo G
  · obtain ⟨rfl, hp⟩ := h
    simp [last_coeff_zero G hx hp]
  · apply mul_nonneg _ (sq_nonneg _)
    by_cases hi : i = lastIdx V
    · exact sub_nonneg.mpr ((le_of_not_gt (fun hp => h ⟨hi,hp⟩)).trans (spectrum_nonneg G i))
    · exact sub_nonneg.mpr (above_second G hi)

/-- Algebraic connectivity bounds the energy of a mean-zero vector from below. -/
theorem poincare {x : V → ℝ} (hx : ∑ v, x v = 0) :
    lambdaTwo G * (x ⬝ᵥ x) ≤ x ⬝ᵥ (G.laplacian *ᵥ x) := by
  exact sub_nonneg.mp (gap_expansion G x ▸ sum_nonneg fun i _ => gap_term_nonneg G hx i)

private theorem equality_eigen {x : V → ℝ} (hx : ∑ v, x v = 0)
    (he : x ⬝ᵥ (G.laplacian *ᵥ x) = lambdaTwo G * (x ⬝ᵥ x)) :
    G.laplacian *ᵥ x = lambdaTwo G • x := by
  have hz := gap_expansion G x
  rw [he, sub_self] at hz
  have hall := (Fintype.sum_eq_zero_iff_of_nonneg (gap_term_nonneg G hx)).1 hz
  let d := G.laplacian *ᵥ x - lambdaTwo G • x
  suffices d = 0 from sub_eq_zero.mp this
  apply dotProduct_self_eq_zero.mp
  rw [← parseval G d d]
  apply sum_eq_zero
  intro i _
  have hi := congrFun hall i
  change (_ - _) * (_ ^ 2) = 0 at hi
  have hd : vec G i ⬝ᵥ d = 0 := by
    simp only [d, dotProduct_sub, dotProduct_smul, smul_eq_mul, coeff_eigen, ← sub_mul]
    rcases mul_eq_zero.mp hi with h|h
    · rw [h, zero_mul]
    · rw [pow_eq_zero_iff (by decide : 2 ≠ 0) |>.mp h, mul_zero]
  simp [hd]

/-- Orthogonality to the constants selects the Fiedler space also when zero
is a repeated eigenvalue. -/
def IsFiedler (x : V → ℝ) : Prop :=
  x ≠ 0 ∧ ∑ v, x v = 0 ∧ G.laplacian *ᵥ x = lambdaTwo G • x

/-- A Fiedler vector exists. -/
theorem exists_fiedler : ∃ x, IsFiedler G x := by
  let k := second V
  let j := lastIdx V
  have hkj : k ≠ j := by
    have hn := Fintype.one_lt_card (α := V)
    intro h
    have : Fintype.card V - 2 = Fintype.card V - 1 := congrArg Fin.val h
    omega
  have hn (i) : vec G i ≠ 0 := fun h => by simpa [h] using basis_dot G i i
  by_cases hk : vec G k ⬝ᵥ 1 = 0
  · exact ⟨_, hn k, (dotProduct_one (vec G k)).symm.trans hk, basis_eigen G k⟩
  have hz : lambdaTwo G = 0 := by
    by_contra h
    exact hk (coeff_one G k h)
  have hj : spectrumAt G j = 0 := le_antisymm (by
    rw [← hz]
    apply (laplacian_posSemidef G).1.eigenvalues₀_antitone
    change Fintype.card V - 2 ≤ Fintype.card V - 1
    omega) (spectrum_nonneg G j)
  let x := (vec G j ⬝ᵥ 1) • vec G k - (vec G k ⬝ᵥ 1) • vec G j
  refine ⟨x, ?_, ?_, ?_⟩
  · intro h
    have he := congrArg (fun z => vec G j ⬝ᵥ z) h
    apply hk
    simpa [x, dotProduct_sub, dotProduct_smul, basis_dot, hkj.symm] using he
  · rw [← dotProduct_one]
    simp [x, sub_dotProduct, smul_dotProduct, mul_comm]
  · have hk0 : spectrumAt G k = 0 := hz
    simp [x, mulVec_sub, mulVec_smul, basis_eigen, hk0, hj, hz]

/-- Rayleigh quotient of the graph Laplacian. -/
def rayleigh (x : V → ℝ) := (x ⬝ᵥ (G.laplacian *ᵥ x)) / (x ⬝ᵥ x)

/-- A Fiedler vector attains the second eigenvalue in the Rayleigh quotient. -/
theorem rayleigh_fiedler {x : V → ℝ} (hx : IsFiedler G x) :
    rayleigh G x = lambdaTwo G := by
  rw [rayleigh, hx.2.2, dotProduct_smul, smul_eq_mul, mul_div_cancel_right₀ _ (norm_pos hx.1).ne']

/-- Equality in the Rayleigh bound characterizes Fiedler vectors. -/
theorem rayleigh_eq_iff_fiedler {x : V → ℝ} (hn : x ≠ 0) (hs : ∑ v, x v = 0) :
    rayleigh G x = lambdaTwo G ↔ IsFiedler G x :=
  ⟨fun h => ⟨hn, hs, equality_eigen G hs ((div_eq_iff (norm_pos hn).ne').1 h)⟩,
    rayleigh_fiedler G⟩

/-- The second eigenvalue minimizes the quotient over nonzero mean-zero vectors. -/
theorem rayleigh_minimum : IsLeast
    {r | ∃ x : V → ℝ, x ≠ 0 ∧ ∑ v, x v = 0 ∧ rayleigh G x = r} (lambdaTwo G) := by
  obtain ⟨x, hx⟩ := exists_fiedler G
  refine ⟨⟨x, hx.1, hx.2.1, rayleigh_fiedler G hx⟩, ?_⟩
  rintro _ ⟨y, hy, hs, rfl⟩
  exact (le_div_iff₀ (norm_pos hy)).2 (poincare G hs)

/-- Algebraic connectivity is the infimum of the mean-zero Rayleigh quotients. -/
theorem lambdaTwo_eq_inf : lambdaTwo G = sInf
    {r | ∃ x : V → ℝ, x ≠ 0 ∧ ∑ v, x v = 0 ∧ rayleigh G x = r} :=
  (rayleigh_minimum G).csInf_eq.symm

/-- A graph is connected exactly when its algebraic connectivity is positive. -/
theorem connected_iff_lambdaTwo_pos : G.Connected ↔ 0 < lambdaTwo G := by
  constructor
  · intro hc
    by_contra! h
    have hz := le_antisymm h (spectrum_nonneg G (second V))
    obtain ⟨x, hn, hs, he⟩ := exists_fiedler G
    rw [hz, zero_smul] at he
    have hd := (laplacian_kernel_iff G x).1 he
    let f : G.Component → ℝ := Quot.lift x (by rintro _ _ ⟨e,rfl,rfl⟩; exact hd e)
    let r : V := Classical.arbitrary V
    have hconst (v) : x v = x r := congrArg f (hc v r)
    simp_rw [hconst] at hs
    simp only [sum_const, card_univ, nsmul_eq_mul] at hs
    have hz' := (mul_eq_zero.mp hs).resolve_left (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    exact hn (funext fun v => (hconst v).trans hz')
  · intro hp u v
    classical
    let f := G.componentIndicator (G.component u)
    let a := (∑ w, f w) / Fintype.card V
    let x (w : V) := f w - a
    have hn : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hs : ∑ w, x w = 0 := by simp [x, a, sum_sub_distrib, mul_div_cancel₀ _ hn]
    have he : G.laplacian *ᵥ x = 0 := (laplacian_kernel_iff G x).2 fun e => by
      have h : G.component (G.tail e) = G.component (G.head e) := Quot.sound ⟨e,rfl,rfl⟩
      simp [x, f, Graph.componentIndicator, h]
    have h := poincare G hs
    rw [he, dotProduct_zero] at h
    have hx : x = 0 := by
      by_contra hx
      exact (mul_pos hp (norm_pos hx)).not_ge h
    by_contra huv
    have hu := congrFun hx u
    have hv := congrFun hx v
    simp [x, f, Graph.componentIndicator, Ne.symm huv] at hu hv
    linarith

/-- Counting preserved edge labels allows parallel edges and arbitrary
reorientation of each embedded edge. -/
theorem lambdaTwo_mono {F : Type*} [Fintype F] (H : Graph V F) (ι : E ↪ F)
    (h : ∀ e, (H.tail (ι e) = G.tail e ∧ H.head (ι e) = G.head e) ∨
      (H.tail (ι e) = G.head e ∧ H.head (ι e) = G.tail e)) :
    lambdaTwo G ≤ lambdaTwo H := by
  classical
  obtain ⟨x, hx⟩ := exists_fiedler H
  apply le_trans ((rayleigh_minimum G).2 ⟨x, hx.1, hx.2.1, rfl⟩)
  rw [← rayleigh_fiedler H hx]
  apply div_le_div_of_nonneg_right _ (norm_pos hx.1).le
  rw [laplacian_quadratic_form, laplacian_quadratic_form]
  let w (e : F) := (x (H.tail e) - x (H.head e))^2
  calc _ = ∑ e ∈ univ.map ι, w e := by
         rw [sum_map]
         exact sum_congr rfl fun e _ => by
           rcases h e with ⟨ht,hh⟩|⟨ht,hh⟩ <;> simp [w,ht,hh]; ring
       _ ≤ ∑ e, w e := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _

/-- Number of edges crossing the cut defined by a vertex subset. -/
def cutSize (s : Finset V) : ℕ :=
  (univ.filter fun e => ¬ (G.tail e ∈ s ↔ G.head e ∈ s)).card

omit [Nontrivial V] in
private theorem two_values_sum (s : Finset V) (a b : ℝ) :
    (∑ v, if v ∈ s then a else b) = s.card * a + sᶜ.card * b := by
  rw [← sum_add_sum_compl s]
  simp [sum_ite, filter_true_of_mem, filter_false_of_mem]

/-- A cut yields an upper bound on algebraic connectivity. -/
theorem spectral_cut_bound (s : Finset V) (hs : s.Nonempty) (ht : sᶜ.Nonempty) :
    lambdaTwo G ≤ Fintype.card V / ((s.card : ℝ) * sᶜ.card) * cutSize G s := by
  let a : ℝ := s.card
  let b : ℝ := sᶜ.card
  let x (v : V) := if v ∈ s then b else -a
  have ha : 0 < a := by dsimp [a]; exact_mod_cast hs.card_pos
  have hb : 0 < b := by dsimp [b]; exact_mod_cast ht.card_pos
  have hn : a + b = Fintype.card V := by dsimp [a,b]; exact_mod_cast card_add_card_compl s
  have hsum : ∑ v, x v = 0 := by
    rw [show (∑ v, x v) = _ from two_values_sum s b (-a)]
    dsimp [a,b]
    ring
  have hden : x ⬝ᵥ x = a * b * (a + b) := by
    change ∑ v, x v * x v = _
    simp only [x, ite_mul, mul_ite, neg_mul_neg]
    convert two_values_sum s (b*b) (a*a) using 1
    · apply sum_congr rfl
      intro i _
      split_ifs <;> rfl
    · dsimp [a,b]; ring
  have hnum : x ⬝ᵥ (G.laplacian *ᵥ x) = cutSize G s * (a+b)^2 := by
    rw [laplacian_quadratic_form]
    calc _ = ∑ e : E, if ¬ (G.tail e ∈ s ↔ G.head e ∈ s) then (a+b)^2 else 0 := by
           apply sum_congr rfl
           intro e _
           by_cases h : G.tail e ∈ s <;> by_cases k : G.head e ∈ s <;> simp [x,h,k] <;> ring
         _ = _ := by simp [sum_ite, cutSize]
  have h := poincare G hsum
  rw [hden, hnum] at h
  rw [← hn, div_mul_eq_mul_div, le_div_iff₀ (mul_pos ha hb)]
  exact le_of_mul_le_mul_right (show lambdaTwo G * (a*b) * (a+b) ≤
    ((a+b) * cutSize G s) * (a+b) by linarith only [h]) (add_pos ha hb)

/-- A nonzero vector orthogonal to the constants takes both strict signs. -/
theorem fiedler_signs {x : V → ℝ} (hx : IsFiedler G x) :
    (∃ u, 0 < x u) ∧ ∃ v, x v < 0 := by
  have hp {y : V → ℝ} (h : ∑ v, y v = 0) (hn : y ≠ 0) : ∃ v, y v < 0 := by
    by_contra! hneg
    exact hn ((Fintype.sum_eq_zero_iff_of_nonneg hneg).1 h)
  refine ⟨?_, hp hx.2.1 hx.1⟩
  obtain ⟨u,hu⟩ := hp (y := -x) (by simpa using congrArg Neg.neg hx.2.1) (neg_ne_zero.mpr hx.1)
  exact ⟨u, by simpa using hu⟩

/-- Keep exactly those vertices satisfying `p` and all labels between them. -/
def induced (p : V → Prop) : Graph {v // p v} {e // p (G.tail e) ∧ p (G.head e)} :=
  ⟨fun e => ⟨G.tail e, e.property.1⟩, fun e => ⟨G.head e, e.property.2⟩⟩

omit [Nontrivial V] in
private theorem bilinear_energy (w x : V → ℝ) :
    w ⬝ᵥ (G.laplacian *ᵥ x) =
      ∑ e, (w (G.tail e) - w (G.head e)) * (x (G.tail e) - x (G.head e)) := by
  rw [Graph.laplacian, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
  simp [dotProduct, incidence_transpose_mulVec]

omit [Fintype V] [DecidableEq V] in
private theorem exists_shift [Finite V] (x : V → ℝ) :
    ∃ t : ℝ, 0 < t ∧ ∀ v, x v < 0 → x v + t ≤ 0 := by
  classical
  let := Fintype.ofFinite V
  let d (v : V) := if x v < 0 then -x v else 1
  let s := univ.image d
  have hs : s.Nonempty := univ_nonempty.image d
  refine ⟨s.min' hs, ?_, ?_⟩
  · obtain ⟨v, _, hv⟩ := mem_image.mp (s.min'_mem hs)
    rw [← hv]
    dsimp [d]
    split_ifs with h <;> linarith
  · intro v hv
    have h := s.min'_le (d v) (mem_image_of_mem d (mem_univ v))
    simp [d, hv] at h
    linarith

/-- Edgewise comparison for a multiplier constant along retained edges,
and zero on the negative vertices of the shifted vector. -/
private theorem weighted_edge (z₁ z₂ c₁ c₂ : ℝ)
    (ha : c₁ ≠ 0 → 0 ≤ z₁) (hb : c₂ ≠ 0 → 0 ≤ z₂)
    (hc : c₁ ≠ c₂ → (c₁ = 0 ∧ z₁ ≤ 0) ∨ (c₂ = 0 ∧ z₂ ≤ 0)) :
    (c₁*z₁ - c₂*z₂)^2 ≤ (c₁^2*z₁ - c₂^2*z₂)*(z₁-z₂) := by
  by_cases he : c₁ = c₂
  · subst c₂; apply le_of_eq; ring
  · rcases hc he with ⟨rfl, hz⟩|⟨rfl, hz⟩
    · have := mul_nonpos_of_nonpos_of_nonneg hz (hb (Ne.symm he))
      nlinarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg c₂) this]
    · have := mul_nonpos_of_nonneg_of_nonpos (ha he) hz
      nlinarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg c₁) this]

/-- Shift the vector upwards just enough to make every retained vertex positive.
If the induced graph splits, weight one component and its complement so that
the resulting vector has zero sum. Edgewise comparison bounds its energy by
λ₂ times its squared norm minus the strictly positive shift contribution. -/
private theorem nodal_connected (hc : G.Connected) {x : V → ℝ} (hx : IsFiedler G x)
    (p : V → Prop) (hp : ∀ v, p v ↔ 0 ≤ x v) : (induced G p).Connected := by
  classical
  intro u v
  by_contra huv
  obtain ⟨t, ht, hneg⟩ := exists_shift x
  let z (i : V) := x i + t
  let H := induced G p
  let A (i : V) : Prop := ∃ h : p i, H.component ⟨i,h⟩ = H.component u
  let B (i : V) : Prop := p i ∧ ¬ A i
  have hA (i) (hi : A i) : 0 < z i := add_pos_of_nonneg_of_pos ((hp i).1 hi.choose) ht
  have hB (i) (hi : B i) : 0 < z i := add_pos_of_nonneg_of_pos ((hp i).1 hi.1) ht
  let a := ∑ i, if A i then z i else 0
  let b := ∑ i, if B i then z i else 0
  have hu : A u.val := ⟨u.property,rfl⟩
  have hv : B v.val := ⟨v.property, fun ⟨_,h⟩ => huv h.symm⟩
  have hb : 0 < b := by
    apply sum_pos' (f := fun i => if B i then z i else 0) (fun i _ => by
      split_ifs with h
      · exact (hB i h).le
      · exact le_rfl)
    exact ⟨v.val, mem_univ _, by simpa [hv] using hB v.val hv⟩
  let c (i : V) : ℝ := if A i then b else if B i then -a else 0
  let y (i : V) := c i * z i
  let w (i : V) := (c i)^2 * z i
  have hsum : ∑ i, y i = 0 := by
    calc ∑ i, y i = ∑ i, (b * (if A i then z i else 0) - a * (if B i then z i else 0)) := by
           apply sum_congr rfl
           intro i _
           by_cases hi : A i
           · have hn : ¬ B i := fun h => h.2 hi
             simp [y,c,hi,hn]
           · by_cases hj : B i <;> simp [y,c,hi,hj]
         _ = 0 := by rw [sum_sub_distrib, ← mul_sum, ← mul_sum]; change b*a-a*b=0; ring
  have hout (i) (hi : ¬ p i) : c i = 0 := by
    have h₁ : ¬ A i := fun h => hi h.choose
    have h₂ : ¬ B i := fun h => hi h.1
    simp [c,h₁,h₂]
  have hcin (i) (hi : c i ≠ 0) : 0 ≤ z i := by
    have hin : p i := Classical.byContradiction fun h => hi (hout i h)
    exact add_nonneg ((hp i).1 hin) ht.le
  have hw (i) : 0 ≤ w i := by
    by_cases hi : c i = 0
    · simp [w,hi]
    · exact mul_nonneg (sq_nonneg _) (hcin i hi)
  have hws : 0 < ∑ i, w i := by
    apply sum_pos' (fun i _ => hw i)
    exact ⟨u.val, mem_univ _, by simpa [w,c,hu] using mul_pos (sq_pos_of_pos hb) (hA _ hu)⟩
  have hedge (e : E) (htl : p (G.tail e)) (hhd : p (G.head e)) :
      c (G.tail e) = c (G.head e) := by
    have he : H.component ⟨G.tail e,htl⟩ = H.component ⟨G.head e,hhd⟩ :=
      Quot.sound ⟨⟨e,htl,hhd⟩,rfl,rfl⟩
    have he' : A (G.tail e) ↔ A (G.head e) :=
      ⟨fun ⟨_,h⟩ => ⟨hhd, he.symm.trans h⟩, fun ⟨_,h⟩ => ⟨htl, he.trans h⟩⟩
    simp only [c,B,he',htl,hhd,true_and]
  -- Along a retained edge both multipliers agree. At a boundary the outside value is nonpositive.
  have henergy : y ⬝ᵥ (G.laplacian *ᵥ y) ≤ w ⬝ᵥ (G.laplacian *ᵥ x) := by
    rw [laplacian_quadratic_form, bilinear_energy]
    apply sum_le_sum
    intro e _
    have hdiff : x (G.tail e) - x (G.head e) = z (G.tail e) - z (G.head e) := by simp [z]
    rw [hdiff]
    apply weighted_edge _ _ _ _ (ha := hcin _) (hb := hcin _)
    intro hne
    by_cases htl : p (G.tail e)
    · have hhd : ¬ p (G.head e) := fun h => hne (hedge e htl h)
      exact Or.inr ⟨hout _ hhd, hneg _ (lt_of_not_ge fun h => hhd ((hp _).2 h))⟩
    · exact Or.inl ⟨hout _ htl, hneg _ (lt_of_not_ge fun h => htl ((hp _).2 h))⟩
  have hid : w ⬝ᵥ x = y ⬝ᵥ y - t * ∑ i, w i := by
    simp only [dotProduct, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by dsimp [w,y,z]; ring
  rw [hx.2.2, dotProduct_smul, smul_eq_mul, hid] at henergy
  have hgap := (poincare G hsum).trans henergy
  have hpos := mul_pos ((connected_iff_lambdaTwo_pos G).1 hc) (mul_pos ht hws)
  linarith

/-- The two weak nodal sets overlap at the zero entries. -/
theorem fiedler_nodal_domains (hc : G.Connected) {x : V → ℝ} (hx : IsFiedler G x) :
    (induced G fun v => 0 ≤ x v).Connected ∧ (induced G fun v => x v ≤ 0).Connected := by
  have hn : IsFiedler G (-x) :=
    ⟨neg_ne_zero.mpr hx.1, by simpa using congrArg Neg.neg hx.2.1, by
        rw [mulVec_neg, hx.2.2, smul_neg]⟩
  exact ⟨nodal_connected G hc hx _ (fun _ => Iff.rfl),
    nodal_connected G hc hn _ (fun _ => by simp)⟩

/-- In a connected graph the eigen-equation itself forces orthogonality. -/
theorem isFiedler_of_eigen (hc : G.Connected) {x : V → ℝ} (hx : x ≠ 0)
    (he : G.laplacian *ᵥ x = lambdaTwo G • x) : IsFiedler G x := by
  have h := symmetric_form G 1 x
  rw [laplacian_one, dotProduct_zero, he, dotProduct_smul, smul_eq_mul, one_dotProduct] at h
  exact ⟨hx, (mul_eq_zero.mp h).resolve_left ((connected_iff_lambdaTwo_pos G).1 hc).ne', he⟩

/-- The three-vertex path, with its edges oriented in increasing order. -/
def pathThree : Graph (Fin 3) (Fin 2) := ⟨Fin.castSucc, Fin.succ⟩

/-- Antisymmetric test vector on the three-vertex path. -/
def pathVector : Fin 3 → ℝ := ![1,0,-1]

private theorem path_energy (x : Fin 3 → ℝ) : x ⬝ᵥ (pathThree.laplacian *ᵥ x) =
    (x 0 - x 1)^2 + (x 1 - x 2)^2 := by
  rw [laplacian_quadratic_form]
  simp [pathThree, Fin.sum_univ_two]

/-- The three-vertex path has algebraic connectivity one. -/
theorem pathThree_lambdaTwo : lambdaTwo pathThree = 1 := by
  apply le_antisymm
  · have h := poincare pathThree (x := pathVector) (by norm_num [pathVector, Fin.sum_univ_three])
    rw [path_energy] at h
    norm_num [pathVector, dotProduct, Fin.sum_univ_three] at h
    linarith
  · obtain ⟨x, hx⟩ := exists_fiedler pathThree
    rw [← rayleigh_fiedler pathThree hx, rayleigh, le_div_iff₀ (norm_pos hx.1), path_energy]
    have hs := hx.2.1
    simp only [dotProduct, Fin.sum_univ_three, one_mul] at hs ⊢
    nlinarith [sq_nonneg (x 1), show (x 0 + x 1 + x 2) * x 1 = 0 by rw [hs, zero_mul]]

/-- The antisymmetric Fiedler vector vanishes at the middle vertex. -/
theorem pathThree_fiedler_zero : IsFiedler pathThree pathVector ∧ pathVector 1 = 0 := by
  refine ⟨⟨fun h => one_ne_zero (congrFun h 0), by
      norm_num [pathVector, Fin.sum_univ_three], ?_⟩, rfl⟩
  rw [pathThree_lambdaTwo, one_smul, Graph.laplacian, ← mulVec_mulVec]
  funext i
  fin_cases i <;>
    norm_num [mulVec, dotProduct, Graph.incidence, pathThree, pathVector,
      Fin.sum_univ_two, Fin.sum_univ_three]

/-- Every Fiedler vector of the three-vertex path vanishes in the middle. -/
theorem pathThree_middle_zero {x : Fin 3 → ℝ} (hx : IsFiedler pathThree x) : x 1 = 0 := by
  have he := hx.2.2
  rw [pathThree_lambdaTwo, one_smul, Graph.laplacian, ← mulVec_mulVec] at he
  have h := congrFun he 1
  norm_num [mulVec, dotProduct, Graph.incidence, pathThree, Fin.sum_univ_two,
      Fin.sum_univ_three] at h
  have hs := hx.2.1
  rw [Fin.sum_univ_three] at hs
  linarith

/-- Every nontrivial cut of the three-vertex path has ratio at least 3/2.
An endpoint singleton attains 3/2. -/
theorem pathThree_cut_gap :
    IsLeast {r : ℝ | ∃ s : Finset (Fin 3), s.Nonempty ∧ sᶜ.Nonempty ∧
      3 / ((s.card : ℝ) * sᶜ.card) * cutSize pathThree s = r} (3/2) ∧
      lambdaTwo pathThree < 3/2 := by
  constructor
  · constructor
    · refine ⟨{0}, by decide, by decide, ?_⟩
      have h : cutSize pathThree {0} = 1 := by decide
      have h' : ({0}ᶜ : Finset (Fin 3)).card = 2 := by decide
      norm_num [h,h']
    · rintro _ ⟨s,hs,ht,rfl⟩
      have allCuts : ∀ s : Finset (Fin 3), s.Nonempty → sᶜ.Nonempty →
          s.card * sᶜ.card = 2 ∧ 1 ≤ cutSize pathThree s := by decide
      obtain ⟨hd,he⟩ := allCuts s hs ht
      have hd' : (s.card : ℝ) * sᶜ.card = 2 := by exact_mod_cast hd
      rw [hd']
      have he' : (1 : ℝ) ≤ cutSize pathThree s := by exact_mod_cast he
      linarith
  · rw [pathThree_lambdaTwo]; norm_num

end
end FormalChem.Foundations.AlgebraicConnectivity
