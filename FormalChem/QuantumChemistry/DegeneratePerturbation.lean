import Chemlib.QuantumChemistry.PerturbationSeries

/-!
# Degenerate Rayleigh–Schrödinger perturbation theory

For a real coupling parameter on a finite-dimensional complex inner-product
space: given a symmetric unperturbed operator `H` and a supplied eigenbranch
whose energy and state are differentiable at `0` with nonzero initial state
(`secular_eigenvector`, without requiring `V` symmetric or `C¹` continuity),
the first derivative of the branch energy solves the secular problem in the
unperturbed eigenspace. For symmetric `H`, `complementary_basis` constructs a
finite orthogonal-complement eigenbasis without an eigenbranch premise. When
both `H` and `V` are symmetric, the branch energy is differentiable at `0`, the
state is `C¹` (`ContDiffAt ℝ 1`) at `0`, and `‖state 0‖ = 1`, the second-order
quadratic coefficient (`second_order`) involves only the orthogonal complement
of that space.
Reference: Szabo and Ostlund, Modern Quantum Chemistry (1996), Chapter 6.
-/

namespace FormalChem.QuantumChemistry.DegeneratePerturbation

open Filter Module.End
open scoped Topology InnerProductSpace BigOperators ComplexConjugate

noncomputable section

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [FiniteDimensional ℂ X]
variable {H V : X →L[ℂ] X} {base shift : ℝ}
variable {energy : ℝ → ℝ} {state : ℝ → X} {velocity : X}

/-- The eigenvalue equation holds on a neighborhood of zero coupling. -/
def Eigenbranch (H V : X →L[ℂ] X) (energy : ℝ → ℝ) (state : ℝ → X) : Prop :=
  ∀ᶠ t in 𝓝 0, H (state t) + (t : ℂ) • V (state t) = (energy t : ℂ) • state t

/-- Compression of the perturbation by the orthogonal projection onto a subspace. -/
def compression (D : Submodule ℂ X) (V : X →L[ℂ] X) : Module.End ℂ D :=
  D.orthogonalProjectionOnto.toLinearMap.comp (V.toLinearMap.comp D.subtype)

theorem compression_symmetric (D : Submodule ℂ X) (hV : V.toLinearMap.IsSymmetric) :
    (compression D V).IsSymmetric := by
  intro x y
  change ⟪D.orthogonalProjectionOnto (V x), y⟫_ℂ = ⟪x, D.orthogonalProjectionOnto (V y)⟫_ℂ
  rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right,
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
  exact hV x y

omit [FiniteDimensional ℂ X] in
private theorem map_derivative (T : X →L[ℂ] X) (hs : HasDerivAt state velocity 0) :
    HasDerivAt (fun t => T (state t)) (T velocity) 0 :=
  (T.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 hs

omit [FiniteDimensional ℂ X] in
/-- Product rule on the two sides of the eigenvalue equation at zero coupling. -/
theorem differentiated_eigenbranch (hb : Eigenbranch H V energy state) (h0 : energy 0 = base)
    (he : HasDerivAt energy shift 0) (hs : HasDerivAt state velocity 0) :
    H velocity + V (state 0) = (shift : ℂ) • state 0 + (base : ℂ) • velocity := by
  have ht : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 0 := Complex.ofRealCLM.hasDerivAt
  have hE : HasDerivAt (fun t => (energy t : ℂ)) (shift : ℂ) 0 :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 he
  have hl := (map_derivative H hs).add (ht.smul (map_derivative V hs))
  have hr := hE.smul hs
  have eqn : (fun t : ℝ => H (state t) + (t : ℂ) • V (state t)) =ᶠ[𝓝 0]
      (fun t => (energy t : ℂ) • state t) := hb
  simpa [h0, add_comm] using (hl.congr_of_eventuallyEq eqn.symm).unique hr

private theorem projected_unperturbed (hH : H.toLinearMap.IsSymmetric) (x : X) :
    let D := eigenspace H.toLinearMap (base : ℂ)
    D.orthogonalProjectionOnto (H x) = (base : ℂ) • D.orthogonalProjectionOnto x := by
  dsimp only
  apply ext_inner_left ℂ
  intro u
  rw [inner_smul_right, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left,
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
  rw [show ⟪(u : X), H x⟫_ℂ = ⟪H u, x⟫_ℂ from (hH u x).symm]
  have hu := mem_eigenspace_iff.mp u.property
  change H (u : X) = _ at hu
  rw [hu, inner_smul_left]
  simp

/-- The nonzero initial state is an eigenvector of the compression, with
eigenvalue equal to the derivative of the branch energy. -/
theorem secular_eigenvector (hH : H.toLinearMap.IsSymmetric)
    (hb : Eigenbranch H V energy state) (h0 : energy 0 = base)
    (he : HasDerivAt energy shift 0) (hs : HasDerivAt state velocity 0)
    (hx : state 0 ∈ eigenspace H.toLinearMap (base : ℂ)) (hn : state 0 ≠ 0) :
    (compression _ V).HasEigenvector (shift : ℂ) (⟨state 0, hx⟩ : eigenspace H.toLinearMap (base : ℂ)) := by
  let D := eigenspace H.toLinearMap (base : ℂ)
  let x : D := ⟨state 0, hx⟩
  have h := congrArg D.orthogonalProjectionOnto (differentiated_eigenbranch hb h0 he hs)
  have hp : D.orthogonalProjectionOnto (state 0) = x :=
    D.orthogonalProjectionOnto_mem_subspace_eq_self x
  simp only [map_add, map_smul, hp] at h
  rw [show D.orthogonalProjectionOnto (H velocity) = _ from
    projected_unperturbed (base := base) hH velocity] at h
  refine ⟨mem_eigenspace_iff.mpr ?_, fun hz => hn (congrArg Subtype.val hz)⟩
  change D.orthogonalProjectionOnto (V (state 0)) = (shift : ℂ) • x
  exact add_left_cancel (h.trans (add_comm _ _))

/-- The first-order wavefunction equation projected onto the complementary space. -/
theorem complementary_equation (hH : H.toLinearMap.IsSymmetric)
    (hb : Eigenbranch H V energy state) (h0 : energy 0 = base)
    (he : HasDerivAt energy shift 0) (hs : HasDerivAt state velocity 0)
    (hx : state 0 ∈ eigenspace H.toLinearMap (base : ℂ)) (hn : state 0 ≠ 0) :
    let Q := (eigenspace H.toLinearMap (base : ℂ))ᗮ.starProjection
    H (Q velocity) - (base : ℂ) • Q velocity = -Q (V (state 0)) := by
  let D := eigenspace H.toLinearMap (base : ℂ)
  have hv := secular_eigenvector hH hb h0 he hs hx hn
  have hp := congrArg Subtype.val (mem_eigenspace_iff.mp hv.1)
  change D.starProjection (V (state 0)) = (shift : ℂ) • state 0 at hp
  have hu := mem_eigenspace_iff.mp (D.starProjection_apply_mem velocity)
  change H (D.starProjection velocity) = (base : ℂ) • D.starProjection velocity at hu
  change H (Dᗮ.starProjection velocity) - _ = -Dᗮ.starProjection _
  simp only [Submodule.starProjection_orthogonal_val, map_sub, smul_sub, hu, hp]
  have h := differentiated_eigenbranch hb h0 he hs
  linear_combination (norm := abel) h

section Basis

variable {D : Submodule ℂ X} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Secular matrix in any orthonormal basis of the degenerate space. -/
def secularMatrix (b : OrthonormalBasis ι ℂ D) (V : X →L[ℂ] X) : Matrix ι ι ℂ :=
  fun j k => ⟪(b j : X), V (b k)⟫_ℂ

private theorem secularMatrix_eq (b : OrthonormalBasis ι ℂ D) :
    secularMatrix b V = LinearMap.toMatrix b.toBasis b.toBasis (compression D V) := by
  ext i j
  rw [LinearMap.toMatrix_apply, b.coe_toBasis_repr_apply, b.repr_apply_apply]
  exact (Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left (b i) (V (b j))).symm

/-- The finite-dimensional spectral theorem supplies both the adapted states
and the real shifts; their matrix entries are diagonal. -/
theorem adapted_basis (D : Submodule ℂ X) (hV : V.toLinearMap.IsSymmetric) :
    ∃ (b : OrthonormalBasis (Fin (Module.finrank ℂ D)) ℂ D)
      (s : Fin (Module.finrank ℂ D) → ℝ),
      (∀ k, compression D V (b k) = (s k : ℂ) • b k) ∧
      secularMatrix b V = Matrix.diagonal (fun k => (s k : ℂ)) := by
  let h := compression_symmetric D hV
  exact ⟨h.eigenvectorBasis rfl, h.eigenvalues rfl, h.apply_eigenvectorBasis rfl,
    (secularMatrix_eq _).trans (h.toMatrix_eigenvectorBasis rfl)⟩

private theorem secular_det (b : OrthonormalBasis ι ℂ D) (z : ℂ) :
    (secularMatrix b V - z • 1).det = LinearMap.det (compression D V - z • 1) := by
  rw [secularMatrix_eq, ← LinearMap.det_toMatrix b.toBasis]
  simp

/-- Roots of the secular determinant are exactly the compression's eigenvalues. -/
theorem secular_determinant (b : OrthonormalBasis ι ℂ D) (z : ℂ) :
    (secularMatrix b V - z • 1).det = 0 ↔ (compression D V).HasEigenvalue z := by
  rw [secular_det, LinearMap.det_eq_zero_iff_ker_ne_bot, hasEigenvalue_iff, eigenspace_def]

/-- Equality of the whole secular determinant under an orthonormal basis change. -/
theorem secular_basis_invariance {κ : Type*} [Fintype κ] [DecidableEq κ]
    (b : OrthonormalBasis ι ℂ D) (c : OrthonormalBasis κ ℂ D) (z : ℂ) :
    (secularMatrix b V - z • 1).det = (secularMatrix c V - z • 1).det := by
  rw [secular_det, secular_det]

omit [DecidableEq ι] in
/-- A normalized state at a simple shift differs from its adapted basis vector
by a unit complex scalar. -/
theorem simple_shift_phase (b : OrthonormalBasis ι ℂ D) (s : ι → ℝ)
    (hb : ∀ i, compression D V (b i) = (s i : ℂ) • b i) (hinj : Function.Injective s)
    (hV : V.toLinearMap.IsSymmetric) (k : ι) (x : D) (hx : ‖x‖ = 1)
    (he : compression D V x = (s k : ℂ) • x) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ x = c • b k := by
  classical
  have hoff (i : ι) (hi : i ≠ k) : b.repr x i = 0 := by
    have h := compression_symmetric D hV (b i) x
    rw [hb, he, inner_smul_left, inner_smul_right] at h
    simp only [Complex.conj_ofReal] at h
    rw [b.repr_apply_apply]
    by_contra hn
    exact hinj.ne hi (Complex.ofReal_injective (mul_right_cancel₀ hn h))
  have hv : x = b.repr x k • b k := by
    calc
      x = _ := (b.sum_repr x).symm
      _ = _ := Finset.sum_eq_single k (fun i _ hi => by rw [hoff i hi, zero_smul]) (by simp)
  exact ⟨_, by simpa only [norm_smul, b.norm_eq_one, mul_one] using (congrArg (fun y : D => ‖y‖) hv).symm.trans hx, hv⟩

end Basis

/-- The complement admits a full orthonormal unperturbed energy basis with
nonzero denominators, even when some other levels are degenerate. -/
theorem complementary_basis (hH : H.toLinearMap.IsSymmetric) (base : ℝ) :
    let C := (eigenspace H.toLinearMap (base : ℂ))ᗮ
    ∃ (b : OrthonormalBasis (Fin (Module.finrank ℂ C)) ℂ C)
      (level : Fin (Module.finrank ℂ C) → ℝ), ∀ i,
      H (b i : X) = (level i : ℂ) • (b i : X) ∧ level i ≠ base := by
  let D := eigenspace H.toLinearMap (base : ℂ)
  let C := Dᗮ
  let inv := hH.invariant_orthogonalComplement_eigenspace (base : ℂ)
  let T : Module.End ℂ C := H.toLinearMap.restrict inv
  have ht : T.IsSymmetric := hH.restrict_invariant inv
  let b := ht.eigenvectorBasis rfl
  let level := ht.eigenvalues rfl
  refine ⟨b, level, fun i => ?_⟩
  have hi : H (b i : X) = (level i : ℂ) • (b i : X) :=
    congrArg Subtype.val (ht.apply_eigenvectorBasis rfl i)
  refine ⟨hi, fun heq => ?_⟩
  rw [heq] at hi
  have hm : (b i : X) ∈ D := mem_eigenspace_iff.mpr hi
  have hz := (D.mem_orthogonal _).mp (b i).property _ hm
  exact (b.toBasis.ne_zero i) (Subtype.ext (inner_self_eq_zero.mp hz))

/-- Real part of the fixed bra as a real continuous linear functional. -/
private def bra (x : X) : X →L[ℝ] ℝ :=
  Complex.reCLM.comp ((innerSL ℂ x).restrictScalars ℝ)

omit [FiniteDimensional ℂ X] in
private theorem bra_apply (x y : X) : bra x y = (⟪x, y⟫_ℂ).re := rfl

/-- A C¹ factor suffices: the slope at zero of `t * r' t` tends to `r' 0`. -/
private theorem quadratic_product (r : ℝ → ℝ) (hr : ContDiffAt ℝ 1 r 0) :
    iteratedDeriv 2 (fun t : ℝ => t * r t) 0 / 2 = deriv r 0 := by
  have hd := (hr.differentiableAt one_ne_zero).hasDerivAt
  have hc : ContinuousAt (deriv r) 0 := (hr.derivWithin (m := 0) (by simp)).continuousAt
  have ht : HasDerivAt (fun t => t * deriv r t) (deriv r 0) 0 := by
    apply hasDerivAt_iff_tendsto_slope_zero.mpr
    apply (hc.tendsto.mono_left nhdsWithin_le_nhds).congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hne : t ≠ 0 := ht
    simp [hne]
  have hlocal : deriv (fun t : ℝ => t * r t) =ᶠ[𝓝 0] fun t => r t + t * deriv r t := by
    filter_upwards [hr.eventually (by simp)] with t h
    simpa using ((hasDerivAt_id t).fun_mul (h.differentiableAt one_ne_zero).hasDerivAt).deriv
  rw [show (2 : ℕ) = 1 + 1 by decide, iteratedDeriv_succ, iteratedDeriv_one,
    ((hd.add ht).congr_of_eventuallyEq hlocal).deriv]
  ring

/-- The reference row of the exact eigenbranch gives the quadratic coefficient,
independently of the derivative of the branch's normalization or phase. -/
private theorem second_order_row (hH : H.toLinearMap.IsSymmetric) (hV : V.toLinearMap.IsSymmetric)
    (hb : Eigenbranch H V energy state) (h0 : energy 0 = base)
    (he : HasDerivAt energy shift 0) (hs : HasDerivAt state velocity 0)
    (hregular : ContDiffAt ℝ 1 state 0) (hx : state 0 ∈ eigenspace H.toLinearMap (base : ℂ))
    (hn : ‖state 0‖ = 1) :
    let C := (eigenspace H.toLinearMap (base : ℂ))ᗮ
    iteratedDeriv 2 energy 0 / 2 = (⟪C.orthogonalProjectionOnto (V (state 0)),
      C.orthogonalProjectionOnto velocity⟫_ℂ).re := by
  let x := state 0
  let D := eigenspace H.toLinearMap (base : ℂ)
  let C := Dᗮ
  have hxn : state 0 ≠ 0 := by intro h; simp [h] at hn
  have hv := secular_eigenvector hH hb h0 he hs hx hxn
  have hp := congrArg Subtype.val (mem_eigenspace_iff.mp hv.1)
  change D.starProjection (V x) = (shift : ℂ) • x at hp
  have hq : C.starProjection (V x) = V x - (shift : ℂ) • x := by
    rw [Submodule.starProjection_orthogonal_val, hp]
  have hxx : ⟪x, x⟫_ℂ = 1 := by simp [inner_self_eq_norm_sq_to_K, x, hn]
  have hxH : H x = (base : ℂ) • x := mem_eigenspace_iff.mp hx
  have hxV : ⟪x, V x⟫_ℂ = shift := by
    let u : D := ⟨x, hx⟩
    have h := congrArg (fun y : D => ⟪u, y⟫_ℂ) (mem_eigenspace_iff.mp hv.1)
    change ⟪u, D.orthogonalProjectionOnto (V x)⟫_ℂ = ⟪u, (shift : ℂ) • u⟫_ℂ at h
    rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left, inner_smul_right] at h
    simpa only [show ⟪u, u⟫_ℂ = 1 from hxx, mul_one] using h
  let f (t : ℝ) := bra x (state t)
  let g (t : ℝ) := bra (V x) (state t)
  have f0 : f 0 = 1 := congrArg Complex.re hxx
  have g0 : g 0 = shift := congrArg Complex.re ((hV x x).trans hxV)
  have df : HasDerivAt f (bra x velocity) 0 := (bra x).hasFDerivAt.comp_hasDerivAt 0 hs
  have dg : HasDerivAt g (bra (V x) velocity) 0 :=
    (bra (V x)).hasFDerivAt.comp_hasDerivAt 0 hs
  have fnz : f 0 ≠ 0 := f0 ▸ one_ne_zero
  have hr := dg.fun_div df fnz
  have row : energy =ᶠ[𝓝 0] fun t => base + t * (g t / f t) := by
    filter_upwards [hb, df.continuousAt.eventually_ne fnz] with t ht hne
    have h := congrArg (fun y : X => ⟪x, y⟫_ℂ) ht
    change ⟪x, H (state t) + (t : ℂ) • V (state t)⟫_ℂ = ⟪x, (energy t : ℂ) • state t⟫_ℂ at h
    rw [inner_add_right, inner_smul_right, inner_smul_right,
      ← show ⟪H x, state t⟫_ℂ = ⟪x, H (state t)⟫_ℂ from hH x _,
      ← show ⟪V x, state t⟫_ℂ = ⟪x, V (state t)⟫_ℂ from hV x _,
      hxH, inner_smul_left, Complex.conj_ofReal] at h
    have hh := congrArg Complex.re h
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hh
    change base * f t + t * g t = energy t * f t at hh
    field_simp [hne]
    linarith
  have hf : ContDiffAt ℝ 1 f 0 := (bra x).contDiff.contDiffAt.comp 0 hregular
  have hg : ContDiffAt ℝ 1 g 0 := (bra (V x)).contDiff.contDiffAt.comp 0 hregular
  rw [row.iteratedDeriv_eq 2, iteratedDeriv_const_add (by decide : 0 < 2)]
  rw [quadratic_product (fun t => g t / f t) (hg.div hf fnz)]
  have hder : deriv (fun t => g t / f t) 0 = bra (V x) velocity - shift * bra x velocity := by
    simpa [f0, g0] using hr.deriv
  change _ = (⟪C.orthogonalProjectionOnto (V x), C.orthogonalProjectionOnto velocity⟫_ℂ).re
  rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
  change _ = (⟪C.starProjection (V x), velocity⟫_ℂ).re
  rw [hder, hq, inner_sub_left, inner_smul_left, Complex.conj_ofReal]
  simp [bra_apply, Complex.mul_re]

/-- The quadratic Taylor coefficient in a complementary energy eigenbasis.
The basis is supplied by `complementary_basis`. No separation among the
complementary levels is required. -/
theorem second_order {ι : Type*} [Fintype ι]
    (hH : H.toLinearMap.IsSymmetric) (hV : V.toLinearMap.IsSymmetric)
    (hb : Eigenbranch H V energy state) (h0 : energy 0 = base)
    (he : HasDerivAt energy shift 0) (hs : HasDerivAt state velocity 0)
    (hregular : ContDiffAt ℝ 1 state 0) (hx : state 0 ∈ eigenspace H.toLinearMap (base : ℂ))
    (hn : ‖state 0‖ = 1) (b : OrthonormalBasis ι ℂ (eigenspace H.toLinearMap (base : ℂ))ᗮ)
    (level : ι → ℝ) (hbasis : ∀ i, H (b i : X) = (level i : ℂ) • (b i : X))
    (gap : ∀ i, level i ≠ base) :
    iteratedDeriv 2 energy 0 / 2 =
      ∑ i, Complex.normSq ⟪(b i : X), V (state 0)⟫_ℂ / (base - level i) := by
  let C := (eigenspace H.toLinearMap (base : ℂ))ᗮ
  let v := V (state 0)
  have hxn : state 0 ≠ 0 := by intro h; simp [h] at hn
  have hq := complementary_equation hH hb h0 he hs hx hxn
  change H (C.starProjection velocity) - (base : ℂ) • C.starProjection velocity =
    -C.starProjection v at hq
  have amp (i : ι) : ⟪b i, C.orthogonalProjectionOnto velocity⟫_ℂ =
      ⟪(b i : X), v⟫_ℂ / ((base : ℂ) - level i) := by
    have h := congrArg (fun y : X => ⟪(b i : X), y⟫_ℂ) hq
    change ⟪(b i : X), H (C.starProjection velocity) - _⟫_ℂ =
      ⟪(b i : X), -C.starProjection v⟫_ℂ at h
    rw [inner_sub_right, inner_smul_right, inner_neg_right,
      ← show ⟪H (b i), C.starProjection velocity⟫_ℂ =
        ⟪(b i : X), H (C.starProjection velocity)⟫_ℂ from hH _ _,
      hbasis, inner_smul_left, Complex.conj_ofReal] at h
    change (level i : ℂ) * ⟪b i, C.orthogonalProjectionOnto velocity⟫_ℂ -
      (base : ℂ) * ⟪b i, C.orthogonalProjectionOnto velocity⟫_ℂ =
      -⟪b i, C.orthogonalProjectionOnto v⟫_ℂ at h
    rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left (K := C) (b i) v] at h
    apply (eq_div_iff (sub_ne_zero.mpr (Complex.ofReal_injective.ne (gap i).symm))).mpr
    linear_combination -h
  rw [second_order_row hH hV hb h0 he hs hregular hx hn]
  change (⟪C.orthogonalProjectionOnto v, C.orthogonalProjectionOnto velocity⟫_ℂ).re = _
  rw [← b.sum_inner_mul_inner, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [amp, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right,
    ← inner_conj_symm v (b i : X), ← mul_div_assoc, Complex.normSq_eq_conj_mul_self.symm,
    ← Complex.ofReal_sub, Complex.div_ofReal_re]
  rfl

/-- Remove the other zeroth-order states in the degenerate space. The surviving
reference row and the complementary block are precisely the data of the
nondegenerate model. -/
def splitModel {n : ℕ} {D : Submodule ℂ X} (x : D) (b : OrthonormalBasis (Fin n) ℂ Dᗮ)
    (base : ℝ) (level : Fin n → ℝ) (gap : ∀ i, level i ≠ base)
    (V : X →L[ℂ] X) (hV : V.toLinearMap.IsSymmetric) :
    Chemlib.QuantumChemistry.PerturbationSeries.ModelAssumptions n where
  base := base
  level := level
  simple := gap
  diagonal := (⟪(x : X), V x⟫_ℂ).re
  coupling i := ⟪(b i : X), V x⟫_ℂ
  block := secularMatrix b V
  hermitian := by
    apply Matrix.IsHermitian.ext
    intro i j
    change star ⟪(b j : X), V (b i)⟫_ℂ = ⟪(b i : X), V (b j)⟫_ℂ
    rw [Complex.star_def, inner_conj_symm]
    exact hV _ _

/-- The upstream nondegenerate analytic branch of the compressed model
has the same first-order shift as the normalized adapted state. -/
theorem split_first_order {n : ℕ} {D : Submodule ℂ X} (x : D) (hn : ‖x‖ = 1)
    (b : OrthonormalBasis (Fin n) ℂ Dᗮ) (base : ℝ) (level : Fin n → ℝ)
    (gap : ∀ i, level i ≠ base) (hV : V.toLinearMap.IsSymmetric)
    (hx : compression D V x = (shift : ℂ) • x) :
    let M := splitModel x b base level gap V hV
    ∃ (e : ℂ → ℂ) (w : ℂ → Fin n → ℂ), AnalyticAt ℂ e 0 ∧ AnalyticAt ℂ w 0 ∧
      e 0 = base ∧ w 0 = 0 ∧ (∀ᶠ t in 𝓝 0, M.Eigenpair t (e t) (w t)) ∧
      HasDerivAt e (shift : ℂ) 0 := by
  let M := splitModel x b base level gap V hV
  obtain ⟨e, w, ha, hw, e0, w0, hb⟩ := M.analytic_eigenpair
  have h := congrArg (fun y : D => ⟪x, y⟫_ℂ) hx
  change ⟪x, D.orthogonalProjectionOnto (V x)⟫_ℂ = ⟪x, (shift : ℂ) • x⟫_ℂ at h
  rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left, inner_smul_right,
    inner_self_eq_norm_sq_to_K, hn] at h
  have hd : M.diagonal = shift := congrArg Complex.re (by simpa using h : ⟪(x : X), V x⟫_ℂ = shift)
  exact ⟨e, w, ha, hw, e0, w0, hb, hd ▸ M.first_order hw w0 hb⟩

/-- A symmetric coupling between two degenerate orbitals, in the original
orbital coordinates. -/
def twoOrbitalHamiltonian (base delta t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (base : ℂ) • 1 + ((t * delta : ℝ) : ℂ) • Chemlib.QuantumChemistry.SpinHalf.sigma1

/-- The symmetric and antisymmetric combinations, with relative sign ±1. -/
def orbitalState (sign : ℝ) : Fin 2 → ℂ :=
  ((Real.sqrt 2 : ℂ)⁻¹) • ![1, (sign : ℂ)]

theorem two_orbital_states :
    Chemlib.QuantumChemistry.SpinHalf.IsPureState (orbitalState 1) ∧ Chemlib.QuantumChemistry.SpinHalf.IsPureState (orbitalState (-1)) ∧
      dotProduct (star (orbitalState 1)) (orbitalState (-1)) = 0 := by
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  constructor
  · norm_num [Chemlib.QuantumChemistry.SpinHalf.IsPureState, orbitalState, Fin.sum_univ_two,
      Complex.normSq_ofReal, ← sq, hs]
  constructor
  · norm_num [Chemlib.QuantumChemistry.SpinHalf.IsPureState, orbitalState, Fin.sum_univ_two,
      Complex.normSq_ofReal, ← sq, hs]
  · simp [dotProduct, orbitalState, Fin.sum_univ_two]

/-- At zero coupling the entire two-dimensional space has energy `base`.
The secular determinant factors into the two exact energy branches. -/
theorem two_orbital_determinant (base delta t : ℝ) (z : ℂ) :
    twoOrbitalHamiltonian base delta 0 = (base : ℂ) • 1 ∧
    (twoOrbitalHamiltonian base delta t - z • 1).det =
      (((base + t * delta : ℝ) : ℂ) - z) * (((base - t * delta : ℝ) : ℂ) - z) := by
  constructor
  · simp [twoOrbitalHamiltonian]
  · simp [Matrix.det_fin_two, twoOrbitalHamiltonian, Chemlib.QuantumChemistry.SpinHalf.sigma1]
    ring

/-- Both exact eigenbranches. Nonzero coupling splits their energies. -/
theorem two_orbital_splitting (base delta t : ℝ) :
    (twoOrbitalHamiltonian base delta t).mulVec (orbitalState 1) =
      ((base + t * delta : ℝ) : ℂ) • orbitalState 1 ∧
    (twoOrbitalHamiltonian base delta t).mulVec (orbitalState (-1)) =
      ((base - t * delta : ℝ) : ℂ) • orbitalState (-1) ∧
    (t * delta ≠ 0 → base + t * delta ≠ base - t * delta) := by
  refine ⟨?_, ?_, fun h e => h (by linarith)⟩
  all_goals
    funext i
    fin_cases i <;>
      simp [twoOrbitalHamiltonian, orbitalState, Chemlib.QuantumChemistry.SpinHalf.sigma1,
        Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.one_apply] <;> ring

end
end FormalChem.QuantumChemistry.DegeneratePerturbation
