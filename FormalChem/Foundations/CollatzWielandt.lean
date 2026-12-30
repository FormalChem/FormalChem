module

public import Chemlib.Foundations.PerronFrobenius

/-! # Collatz–Wielandt formulas for positive-order finite nonnegative square matrices

For positive-order (`Nonempty` index set) finite nonnegative square matrices,
on strictly positive test vectors the upper quotient has infimum equal to the
spectral radius. The dual maximum uses all nonzero nonnegative vectors and
takes the minimum on their positive support. For an irreducible matrix the
Perron vector attains both bounds in the interior of the cone.

Reference: A. Berman and R. J. Plemmons, *Nonnegative Matrices in the
Mathematical Sciences* (1994), Chapter 2, formula (2.11) and exercise (2.12) for the
irreducible case.

## Physical Scope
- Quantities use the units and types declared by this module.
- Positivity and regularity hypotheses mark its admissible regime.
- Equations follow the stated coordinates and constitutive conventions.
- Results cover the finite or asymptotic regime in their hypotheses.
- Behavior outside those hypotheses is not inferred by these results.
-/

@[expose] public section

namespace FormalChem.Foundations.CollatzWielandt

open Matrix Finset Filter Topology Chemlib.Foundations.PerronFrobenius
open scoped Matrix ENNReal

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- The real value of the spectral radius of the complexification. -/
noncomputable def radius (A : Matrix ι ι ℝ) : ℝ :=
  (spectralRadius ℂ (A.map Complex.ofReal)).toReal

/-- The minimum of the coordinate ratios, used for strictly positive vectors. -/
noncomputable def minQuotient (A : Matrix ι ι ℝ) (x : ι → ℝ) : ℝ :=
  ⨅ i, (A *ᵥ x) i / x i

/-- The maximum of the coordinate ratios, used for strictly positive vectors. -/
noncomputable def maxQuotient (A : Matrix ι ι ℝ) (x : ι → ℝ) : ℝ :=
  ⨆ i, (A *ᵥ x) i / x i

/-- The minimum on the positive support of a nonzero nonnegative vector. -/
noncomputable def supportMinQuotient (A : Matrix ι ι ℝ) (x : ι → ℝ) : ℝ :=
  ⨅ i : {i // 0 < x i}, (A *ᵥ x) i / x i

omit [DecidableEq ι] in
private theorem perronVector {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j) :
    ∃ v : ι → ℝ, 0 ≤ v ∧ v ≠ 0 ∧ A *ᵥ v = radius A • v := by
  obtain ⟨r, v, hr, hv, hn, he, hs⟩ := exists_spectral_radius hA
  exact ⟨v, hv, hn, by simpa [radius, hs, ENNReal.toReal_ofReal hr] using he⟩

omit [DecidableEq ι] in
private theorem realEigenvalue_le_radius {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j)
    {r : ℝ} (hr : 0 ≤ r) {v : ι → ℝ} (hn : v ≠ 0) (he : A *ᵥ v = r • v) :
    r ≤ radius A := by
  classical
  have hz : ComplexEigenvalue A (r : ℂ) := by
    refine ⟨Complex.ofReal ∘ v, fun h => hn (funext fun i => Complex.ofReal_injective
      (congrFun h i)), funext fun i => ?_⟩
    change (A.map Complex.ofRealHom *ᵥ (Complex.ofRealHom ∘ v)) i = _
    rw [← RingHom.map_mulVec, he]
    simp
  obtain ⟨s, _, hs, _, _, _, hrad⟩ := exists_spectral_radius hA
  have h := le_iSup₂ (f := fun (z : ℂ) (_ : z ∈ spectrum ℂ (A.map Complex.ofReal)) =>
    (‖z‖₊ : ℝ≥0∞)) (r : ℂ) (complexEigenvalue_iff.mp hz)
  have hspectral : (⨆ z ∈ spectrum ℂ (A.map Complex.ofReal), (‖z‖₊ : ℝ≥0∞)) =
      spectralRadius ℂ (A.map Complex.ofReal) := by
    simpa only [eNorm_eq_nnNorm] using (spectralRadius_eq_of_unital (A.map Complex.ofReal)).symm
  have hnorm : ENNReal.ofReal r = (‖(r : ℂ)‖₊ : ℝ≥0∞) := by
    calc
      ENNReal.ofReal r = ENNReal.ofReal ‖r‖ := by
        rw [Real.norm_eq_abs, abs_of_nonneg hr]
      _ = (‖r‖₊ : ℝ≥0∞) := ENNReal.ofReal_eq_coe_nnreal (norm_nonneg r)
      _ = (‖(r : ℂ)‖₊ : ℝ≥0∞) := by norm_num [Complex.norm_real, abs_of_nonneg hr]
  have h' : ENNReal.ofReal r ≤ spectralRadius ℂ (A.map Complex.ofReal) := by
    rw [hnorm, ← hspectral]
    exact h
  rw [hrad] at h'
  have hreal : r ≤ s := by
    simpa [ENNReal.toReal_ofReal hr, ENNReal.toReal_ofReal hs] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top h'
  simpa [radius, hrad, ENNReal.toReal_ofReal hs] using hreal

omit [Fintype ι] [DecidableEq ι] [Nonempty ι] in
private theorem positive_coord {x : ι → ℝ} (hx : 0 ≤ x) (hn : x ≠ 0) : ∃ i, 0 < x i := by
  by_contra! h
  exact hn (funext fun i => le_antisymm (h i) (hx i))

omit [DecidableEq ι] in
/-- Compare a nonnegative subeigenvector with a strictly positive supereigenvector
at a coordinate maximizing their ratio. -/
private theorem compare_growth {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j)
    {x y : ι → ℝ} (hx : 0 ≤ x) (hn : x ≠ 0) (hy : ∀ i, 0 < y i)
    {a b : ℝ} (ha : a • x ≤ A *ᵥ x) (hb : A *ᵥ y ≤ b • y) : a ≤ b := by
  obtain ⟨i, _, hi⟩ := exists_max_image univ (fun j => x j / y j) univ_nonempty
  let c := x i / y i
  have below (j : ι) : x j ≤ c * y j := (div_le_iff₀ (hy j)).mp (hi j (mem_univ _))
  obtain ⟨k, hk⟩ := positive_coord hx hn
  have hc : 0 < c := (div_pos hk (hy k)).trans_le (hi k (mem_univ _))
  have touch : c * y i = x i := div_mul_cancel₀ _ (hy i).ne'
  apply le_of_mul_le_mul_right _ (touch ▸ mul_pos hc (hy i) : 0 < x i)
  calc
    a * x i ≤ (A *ᵥ x) i := ha i
    _ ≤ (A *ᵥ (c • y)) i := sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (below j) (hA i j)
    _ = c * (A *ᵥ y) i := by rw [mulVec_smul]; rfl
    _ ≤ c * (b * y i) := mul_le_mul_of_nonneg_left (hb i) hc.le
    _ = b * x i := by rw [mul_left_comm, touch]

omit [DecidableEq ι] [Nonempty ι] in
private theorem max_super (A : Matrix ι ι ℝ) {x : ι → ℝ} (hx : ∀ i, 0 < x i) :
    A *ᵥ x ≤ maxQuotient A x • x := fun i =>
  (div_le_iff₀ (hx i)).mp (le_ciSup (Set.finite_range (fun j => (A *ᵥ x) j / x j)).bddAbove i)

omit [DecidableEq ι] in
private theorem radius_le_max {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j)
    {x : ι → ℝ} (hx : ∀ i, 0 < x i) : radius A ≤ maxQuotient A x := by
  obtain ⟨v, hv, hn, he⟩ := perronVector hA
  exact compare_growth hA hv hn hx he.ge (max_super A hx)

omit [DecidableEq ι] in
/-- Positive perturbations have positive normalized eigenvectors. Along a
subsequence these converge, and the limiting eigenvalue bounds the infimum. -/
private theorem inf_max_le_radius {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j) :
    sInf {q | ∃ x : ι → ℝ, (∀ i, 0 < x i) ∧ maxQuotient A x = q} ≤ radius A := by
  classical
  let B (k : ℕ) : Matrix ι ι ℝ := fun i j => A i j + 1 / ((k : ℝ) + 1)
  have hp (k : ℕ) (i j : ι) : 0 < B k i j :=
    add_pos_of_nonneg_of_pos (hA i j) (by positivity)
  choose r x hr hx hsum he _ using fun k => exists_perron (fun i j => (hp k i j).le)
  have hn (k : ℕ) : x k ≠ 0 := by
    intro h
    simpa [h] using hsum k
  have hpos (k : ℕ) : ∀ i, 0 < x k i := irreducible_vector_pos (fun i j => (hp k i j).le)
    (fun i j => ⟨1, by simpa using hp k i j⟩) (hx k) (hn k) (he k)
  have hbox (k : ℕ) : x k ∈ Set.Icc (0 : ι → ℝ) 1 := ⟨hx k, fun i =>
    (single_le_sum (fun j _ => hx k j) (mem_univ i)).trans_eq (hsum k)⟩
  obtain ⟨v, _, φ, hφ, hlim⟩ := isCompact_Icc.tendsto_subseq hbox
  have hv (i : ι) : Tendsto (fun k => x (φ k) i) atTop (𝓝 (v i)) := tendsto_pi_nhds.mp hlim i
  have hB (i j : ι) : Tendsto (fun k => B (φ k) i j) atTop (𝓝 (A i j)) := by
    simpa [B] using (tendsto_const_nhds (x := A i j)).add
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ.tendsto_atTop)
  have hAx (i : ι) : Tendsto (fun k => (B (φ k) *ᵥ x (φ k)) i) atTop (𝓝 ((A *ᵥ v) i)) :=
    tendsto_finsetSum _ fun j _ => (hB i j).mul (hv j)
  let s := ∑ i, (A *ᵥ v) i
  have sum_image (k : ℕ) : ∑ i, (B k *ᵥ x k) i = r k := by
    simp [he, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hsum]
  have hs : Tendsto (fun k => r (φ k)) atTop (𝓝 s) := by
    simpa only [sum_image] using tendsto_finsetSum univ (fun i _ => hAx i)
  have hsumv : ∑ i, v i = 1 := tendsto_nhds_unique (tendsto_finsetSum univ (fun i _ => hv i))
    (by simpa only [Function.comp_apply, hsum] using (tendsto_const_nhds :
      Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)))
  have hnv : v ≠ 0 := by
    intro h
    simp [h] at hsumv
  have hev : A *ᵥ v = s • v := funext fun i => tendsto_nhds_unique (hAx i)
    (by simpa only [he, Pi.smul_apply, smul_eq_mul] using hs.mul (hv i))
  apply le_trans _ (realEigenvalue_le_radius hA (ge_of_tendsto' hs fun k => hr _) hnv hev)
  apply ge_of_tendsto' hs
  intro k
  apply le_trans (b := maxQuotient A (x (φ k)))
  · exact csInf_le ⟨radius A, by rintro _ ⟨y, hy, rfl⟩; exact radius_le_max hA hy⟩
      ⟨x (φ k), hpos _, rfl⟩
  unfold maxQuotient
  apply ciSup_le
  intro i
  apply (div_le_iff₀ (hpos _ i)).mpr
  calc
    (A *ᵥ x (φ k)) i ≤ (B (φ k) *ᵥ x (φ k)) i := sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (hx _ j)
    _ = r (φ k) * x (φ k) i := congrFun (he _) i

set_option linter.unusedDecidableInType false in
omit [DecidableEq ι] [Nonempty ι] in
/-- For every nonnegative matrix the infimum of upper quotients on the open
positive cone is the spectral radius. -/
@[nolint unusedArguments]
theorem inf_maxQuotient_eq_radius [DecidableEq ι] [Nonempty ι]
    {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j) :
    sInf {q | ∃ x : ι → ℝ, (∀ i, 0 < x i) ∧ maxQuotient A x = q} = radius A := by
  apply le_antisymm (inf_max_le_radius hA)
  exact le_csInf ⟨_, 1, fun _ => zero_lt_one, rfl⟩ fun _ ⟨_, hy, eq⟩ => eq ▸ radius_le_max hA hy

omit [DecidableEq ι] in
private theorem sub_le_radius {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j)
    {x : ι → ℝ} (hx : 0 ≤ x) (hn : x ≠ 0) {a : ℝ} (ha : a • x ≤ A *ᵥ x) :
    a ≤ radius A := by
  classical
  rw [← inf_maxQuotient_eq_radius hA]
  exact le_csInf ⟨_, 1, fun _ => zero_lt_one, rfl⟩ fun _ ⟨y, hy, eq⟩ =>
    eq ▸ compare_growth hA hx hn hy ha (max_super A hy)

set_option linter.unusedDecidableInType false in
omit [DecidableEq ι] [Nonempty ι] in
/-- Bilateral spectral-radius bounds for every strictly positive test vector. -/
@[nolint unusedArguments]
theorem quotient_bounds [DecidableEq ι] [Nonempty ι]
    {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j)
    {x : ι → ℝ} (hx : ∀ i, 0 < x i) :
    minQuotient A x ≤ radius A ∧ radius A ≤ maxQuotient A x := by
  refine ⟨sub_le_radius hA (fun i => (hx i).le)
    (fun h => (hx (Classical.arbitrary ι)).ne' (congrFun h _)) (fun i => ?_), radius_le_max hA hx⟩
  exact (le_div_iff₀ (hx i)).mp (ciInf_le (Set.finite_range (fun j => (A *ᵥ x) j / x j)).bddBelow i)

set_option linter.unusedDecidableInType false in
omit [DecidableEq ι] [Nonempty ι] in
/-- The support minimum attains its global maximum at a nonnegative Perron vector. -/
@[nolint unusedArguments]
theorem isGreatest_supportMinQuotient [DecidableEq ι] [Nonempty ι]
    {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j) :
    IsGreatest {q | ∃ x : ι → ℝ, 0 ≤ x ∧ x ≠ 0 ∧ supportMinQuotient A x = q} (radius A) := by
  constructor
  · obtain ⟨v, hv, hn, he⟩ := perronVector hA
    obtain ⟨i, hi⟩ := positive_coord hv hn
    have : Nonempty {j // 0 < v j} := ⟨⟨i, hi⟩⟩
    refine ⟨v, hv, hn, ?_⟩
    simp [supportMinQuotient, he, Pi.smul_apply, smul_eq_mul, fun j : {j // 0 < v j} => j.prop.ne']
  · rintro _ ⟨x, hx, hn, rfl⟩
    apply sub_le_radius hA hx hn
    intro i
    by_cases hi : 0 < x i
    · exact (le_div_iff₀ hi).mp (ciInf_le
        (Set.finite_range (fun j : {j // 0 < x j} => (A *ᵥ x) j / x j)).bddBelow ⟨i, hi⟩)
    · have hz := le_antisymm (le_of_not_gt hi) (hx i)
      change supportMinQuotient A x * x i ≤ _
      rw [hz, mul_zero]
      exact sum_nonneg fun j _ => mul_nonneg (hA i j) (hx j)

set_option linter.unusedDecidableInType false in
/-- The general lower Collatz–Wielandt formula, including reducible matrices. -/
theorem sup_supportMinQuotient_eq_radius {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j) :
    sSup {q | ∃ x : ι → ℝ, 0 ≤ x ∧ x ≠ 0 ∧ supportMinQuotient A x = q} = radius A :=
  (isGreatest_supportMinQuotient hA).csSup_eq

set_option linter.unusedDecidableInType false in
/-- A positive eigenvector makes both quotients equal to its eigenvalue,
which is the spectral radius even for a reducible matrix. -/
theorem positive_eigenvector_eq_radius {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j)
    {v : ι → ℝ} {r : ℝ} (hv : ∀ i, 0 < v i) (he : A *ᵥ v = r • v) :
    minQuotient A v = r ∧ maxQuotient A v = r ∧ r = radius A := by
  have ratio (i : ι) : (A *ᵥ v) i / v i = r := by simp [he, (hv i).ne']
  have lo : minQuotient A v = r := by simp [minQuotient, ratio]
  have hi : maxQuotient A v = r := by simp [maxQuotient, ratio]
  exact ⟨lo, hi, le_antisymm (lo ▸ (quotient_bounds hA hv).1) (hi ▸ (quotient_bounds hA hv).2)⟩

set_option linter.unusedDecidableInType false in
/-- A positive eigenvector suffices for attainment of both extrema on the open cone. -/
theorem positive_eigenvector_extrema {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j)
    {v : ι → ℝ} {r : ℝ} (hv : ∀ i, 0 < v i) (he : A *ᵥ v = r • v) :
    IsGreatest {q | ∃ x : ι → ℝ, (∀ i, 0 < x i) ∧ minQuotient A x = q} (radius A) ∧
    IsLeast {q | ∃ x : ι → ℝ, (∀ i, 0 < x i) ∧ maxQuotient A x = q} (radius A) := by
  obtain ⟨lo, hi, hr⟩ := positive_eigenvector_eq_radius hA hv he
  exact ⟨⟨⟨v, hv, lo.trans hr⟩, fun _ ⟨_, hx, eq⟩ => eq ▸ (quotient_bounds hA hx).1⟩,
    ⟨⟨v, hv, hi.trans hr⟩, fun _ ⟨_, hx, eq⟩ => eq ▸ radius_le_max hA hx⟩⟩

/-- For an irreducible matrix one positive Perron vector attains the maximum
of the lower quotients and the minimum of the upper quotients. -/
theorem irreducible_attainment {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j)
    (hI : Chemlib.Foundations.PerronFrobenius.Irreducible A) :
    (∃ v : ι → ℝ, (∀ i, 0 < v i) ∧ A *ᵥ v = radius A • v ∧
      minQuotient A v = radius A ∧ maxQuotient A v = radius A) ∧
    IsGreatest {q | ∃ x : ι → ℝ, (∀ i, 0 < x i) ∧ minQuotient A x = q} (radius A) ∧
    IsLeast {q | ∃ x : ι → ℝ, (∀ i, 0 < x i) ∧ maxQuotient A x = q} (radius A) := by
  obtain ⟨v, hv, hn, he⟩ := perronVector hA
  have hp := irreducible_vector_pos hA hI hv hn he
  obtain ⟨lo, hi, _⟩ := positive_eigenvector_eq_radius hA hp he
  exact ⟨⟨v, hp, he, lo, hi⟩, positive_eigenvector_extrema hA hp he⟩

/-- The two strict-positive variational formulas for an irreducible matrix. -/
theorem irreducible_quotient_formulas {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j)
    (hI : Chemlib.Foundations.PerronFrobenius.Irreducible A) :
    sSup {q | ∃ x : ι → ℝ, (∀ i, 0 < x i) ∧ minQuotient A x = q} = radius A ∧
    sInf {q | ∃ x : ι → ℝ, (∀ i, 0 < x i) ∧ maxQuotient A x = q} = radius A :=
  ⟨(irreducible_attainment hA hI).2.1.csSup_eq, inf_maxQuotient_eq_radius hA⟩

/-- For diag(1,0) every strictly positive vector has lower quotient zero,
although the spectral radius is one. -/
theorem diagonal_counterexample :
    let A := diagonal (![1, 0] : Fin 2 → ℝ)
    (∀ i j, 0 ≤ A i j) ∧ ¬ Chemlib.Foundations.PerronFrobenius.Irreducible A ∧ radius A = 1 ∧
    (∀ x : Fin 2 → ℝ, (∀ i, 0 < x i) → minQuotient A x = 0) ∧
    sSup {q | ∃ x : Fin 2 → ℝ, (∀ i, 0 < x i) ∧ minQuotient A x = q} = 0 := by
  dsimp only
  let A := diagonal (![1, 0] : Fin 2 → ℝ)
  have hA : ∀ i j, 0 ≤ A i j := by simp [A, Fin.forall_fin_two, diagonal_apply]
  have ratios {x : Fin 2 → ℝ} (hx : ∀ i, 0 < x i) (i : Fin 2) :
      (A *ᵥ x) i / x i = ![1, (0 : ℝ)] i := by
    simp [A, mulVec_diagonal, (hx i).ne']
  have lo (x : Fin 2 → ℝ) (hx : ∀ i, 0 < x i) : minQuotient A x = 0 := by
    simp only [minQuotient, ratios hx]
    apply le_antisymm (ciInf_le (Set.finite_range (![1, 0] : Fin 2 → ℝ)).bddBelow 1)
    exact le_ciInf (by simp [Fin.forall_fin_two])
  refine ⟨hA, ?_, ?_, lo, IsGreatest.csSup_eq ⟨⟨1, fun _ => zero_lt_one,
      lo _ (fun _ => zero_lt_one)⟩,
    fun _ ⟨x, hx, eq⟩ => eq ▸ (lo x hx).le⟩⟩
  · intro h
    obtain ⟨k, hk⟩ := h 0 1
    simp [diagonal_pow] at hk
  · have hi (x : Fin 2 → ℝ) (hx : ∀ i, 0 < x i) : maxQuotient A x = 1 := by
      simp only [maxQuotient, ratios hx]
      exact le_antisymm (ciSup_le (by simp [Fin.forall_fin_two]))
        (le_ciSup (Set.finite_range (![1, 0] : Fin 2 → ℝ)).bddAbove 0)
    rw [← inf_maxQuotient_eq_radius hA]
    exact IsLeast.csInf_eq ⟨⟨1, fun _ => zero_lt_one, hi _ (fun _ => zero_lt_one)⟩,
      fun _ ⟨x, hx, eq⟩ => eq ▸ (hi x hx).ge⟩

end FormalChem.Foundations.CollatzWielandt
