module

public import Chemlib.QuantumChemistry.VariationalPrinciple
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Restricted Hartree–Fock in a finite real atomic-orbital basis

## HartreeFockSCFModel

The overlap is positive definite (linearly independent AOs). The one-spin density is
`P = C Cᵀ`, so that the restricted Fock matrix is `h + 2 J(P) - K(P)`.
The AO integrals enter through their linear Coulomb and exchange contractions, with trace
reciprocity and equality of their self-integrals on a single orbital. These hypotheses
also apply to integrals evaluated in a finite Gaussian basis.

Stationarity tests the differential on the tangent space of the metric Stiefel constraint.
The occupied multiplier and its canonical eigenvalues are derived. The many-electron
statements use an explicit compatibility hypothesis identifying determinant expectation
values with the integral energy. Frozen removal keeps the opposite-spin partner occupied.

## Physical Scope
- Quantities use the units and types declared by this module.
- Positivity and regularity hypotheses mark its admissible regime.
- Equations follow the stated coordinates and constitutive conventions.
- Results cover the finite or asymptotic regime in their hypotheses.
- Behavior outside those hypotheses is not inferred by these results.
-/

@[expose] public section

noncomputable section

namespace FormalChem.ComputationalChemistry.HartreeFockSCF

open Matrix
open scoped MatrixOrder Matrix.Norms.Elementwise

/-- Rectangular real matrix of orbital coefficients. -/
abbrev Mat (n k : ℕ) := Matrix (Fin n) (Fin k) ℝ
/-- Square real matrix in the orbital basis. -/
abbrev Sq (n : ℕ) := Mat n n

variable {n k l : ℕ}

/-- Trace reciprocity of an integral contraction (interchange of electron pairs). -/
def Reciprocal (L : Sq n →ₗ[ℝ] Sq n) : Prop :=
  ∀ A B, ((L A) * B).trace = ((L B) * A).trace

/-- Overlap, core and two-electron data for the SCF problem. -/
structure HartreeFockSCFModel (n : ℕ) where
  /-- Orbital overlap matrix. -/
  S : Sq n
  overlap : S.PosDef
  /-- Core Hamiltonian. -/
  h : Sq n
  core_symm : hᵀ = h
  /-- Coulomb operator. -/
  J : Sq n →ₗ[ℝ] Sq n
  /-- Exchange operator. -/
  K : Sq n →ₗ[ℝ] Sq n
  coulomb_recip : Reciprocal J
  exchange_recip : Reciprocal K
  coulomb_symm : ∀ A, Aᵀ = A → (J A)ᵀ = J A
  exchange_symm : ∀ A, Aᵀ = A → (K A)ᵀ = K A
  self_integral : ∀ c : Mat n 1,
    ((J (c * cᵀ)) * (c * cᵀ)).trace = ((K (c * cᵀ)) * (c * cᵀ)).trace

variable (M : HartreeFockSCFModel n)

/-- Density matrix formed from occupied orbitals. -/
def density (C : Mat n k) : Sq n := C * Cᵀ

/-- Mean-field interaction from the density. -/
def interaction : Sq n →ₗ[ℝ] Sq n := (2 : ℝ) • M.J - M.K

/-- Fock matrix for a specified density. -/
def fock (P : Sq n) : Sq n := M.h + interaction M P

/-- Hartree–Fock energy functional. -/
def energy (C : Mat n k) : ℝ :=
  2 * (M.h * density C).trace + (interaction M (density C) * density C).trace

/-- Energy with independent alpha and beta densities, including same-spin exchange only. -/
def spinEnergy (A B : Sq n) : ℝ :=
  (M.h * (A + B)).trace + ((M.J (A + B) * (A + B)).trace -
    (M.K A * A).trace - (M.K B * B).trace) / 2

private theorem reciprocity (A B : Sq n) :
    (interaction M A * B).trace = (interaction M B * A).trace := by
  simp [interaction, sub_mul, trace_smul, M.coulomb_recip A B, M.exchange_recip A B]

private theorem fock_symm (C : Mat n k) : (fock M (density C))ᵀ = fock M (density C) := by
  have hd : (density C)ᵀ = density C := by simp [density, transpose_mul]
  simp [fock, interaction, M.core_symm, M.coulomb_symm _ hd, M.exchange_symm _ hd]

private theorem transpose_deriv {A : ℝ → Mat n k} {V : Mat n k} {x : ℝ}
    (ha : HasDerivAt A V x) : HasDerivAt (fun t => (A t)ᵀ) Vᵀ x :=
  (transposeLinearEquiv (Fin n) (Fin k) ℝ
    ℝ).toLinearMap.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x ha

private theorem product_deriv {A : ℝ → Mat n k} {B : ℝ → Mat k l}
    {U : Mat n k} {V : Mat k l} {x : ℝ} (ha : HasDerivAt A U x) (hb : HasDerivAt B V x) :
    HasDerivAt (fun t => A t * B t) (U * B x + A x * V) x := by
  apply hasDerivAt_pi.mpr
  intro i
  apply hasDerivAt_pi.mpr
  intro j
  simpa only [Matrix.mul_apply, Matrix.add_apply, Pi.mul_apply, ← Finset.sum_add_distrib] using
    (HasDerivAt.fun_sum (u := Finset.univ) fun a _ =>
      ((hasDerivAt_pi.mp (hasDerivAt_pi.mp ha i) a).mul
        (hasDerivAt_pi.mp (hasDerivAt_pi.mp hb a) j)))

private theorem trace_deriv {A : ℝ → Sq n} {V : Sq n} {x : ℝ} (ha : HasDerivAt A V x) :
    HasDerivAt (fun t => (A t).trace) V.trace x :=
  (Matrix.traceLinearMap (Fin n) ℝ ℝ).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x ha

private theorem trace_density_diff (F : Sq n) (hf : Fᵀ = F) (C V : Mat n k) :
    (F * (V * Cᵀ + C * Vᵀ)).trace = 2 * (Vᵀ * (F * C)).trace := by
  have hh : (F * (V * Cᵀ)).trace = (Vᵀ * (F * C)).trace := by
    rw [← trace_transpose, transpose_mul, transpose_mul, transpose_transpose, hf,
      trace_mul_cycle, trace_mul_comm (F * C)]
  rw [mul_add, trace_add, hh, ← Matrix.mul_assoc F C, trace_mul_comm (F * C)]
  ring

/-- Differential of the quartic RHF energy along any differentiable coefficient path. -/
theorem energy_hasDerivAt {A : ℝ → Mat n k} {V : Mat n k} {x : ℝ} (ha : HasDerivAt A V x) :
    HasDerivAt (fun t => energy M (A t)) (4 * (Vᵀ * (fock M (density (A x)) * A x)).trace) x := by
  let P := density (A x)
  let D := V * (A x)ᵀ + A x * Vᵀ
  have hp : HasDerivAt (fun t => density (A t)) D x := product_deriv ha (transpose_deriv ha)
  have hg := (interaction M).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x hp
  have h₁ := trace_deriv (product_deriv (hasDerivAt_const x M.h) hp)
  have h₂ := trace_deriv (product_deriv hg hp)
  apply ((h₁.const_mul 2).add h₂).congr_deriv
  change 2 * (0 * P + M.h * D).trace +
    (interaction M D * P + interaction M P * D).trace = _
  have hD := trace_density_diff (fock M P) (fock_symm M (A x)) (A x) V
  change (fock M P * D).trace = _ at hD
  simp only [fock, add_mul, trace_add] at hD
  simp only [Matrix.zero_mul, zero_add, trace_add, reciprocity M D P]
  change _ = 4 * (Vᵀ * ((M.h + interaction M P) * A x)).trace
  linarith

/-- Differential stationarity on the linearized orthonormality constraint. -/
def Stationary (C : Mat n k) : Prop :=
  ∀ V : Mat n k, Vᵀ * M.S * C + Cᵀ * M.S * V = 0 →
    deriv (fun t : ℝ => energy M (C + t • V)) 0 = 0

private theorem line_deriv (C V : Mat n k) :
    deriv (fun t : ℝ => energy M (C + t • V)) 0 =
      4 * (Vᵀ * (fock M (density C) * C)).trace := by
  have hd := (hasDerivAt_const (0 : ℝ) C).add ((hasDerivAt_id 0).smul_const V)
  simpa using (energy_hasDerivAt M hd).deriv

private theorem overlap_symm : M.Sᵀ = M.S := M.overlap.isHermitian.eq

private theorem compressed_symm (C : Mat n k) :
    (Cᵀ * fock M (density C) * C)ᵀ = Cᵀ * fock M (density C) * C := by
  simp only [transpose_mul, transpose_transpose, fock_symm, Matrix.mul_assoc]

/-- Tangential stationarity is equivalent to the occupied Roothaan–Hall equation.
Testing the horizontal projection of each free variation constructs the multiplier. -/
theorem roothaanHall_iff_stationary (C : Mat n k) (hc : Cᵀ * M.S * C = 1) :
    Stationary M C ↔ fock M (density C) * C = M.S * C * (Cᵀ * fock M (density C) * C) := by
  let F := fock M (density C)
  let L := Cᵀ * F * C
  change Stationary M C ↔ F * C = M.S * C * L
  constructor
  · intro hs
    apply Matrix.ext_iff_trace_mul_left.mpr
    intro Z
    let V := Zᵀ - C * (Cᵀ * M.S * Zᵀ)
    have hh : Cᵀ * M.S * V = 0 := by
      unfold V
      rw [Matrix.mul_sub, ← Matrix.mul_assoc (Cᵀ * M.S) C, hc, Matrix.one_mul, sub_self]
    have hh' := congrArg Matrix.transpose hh
    have ht : Vᵀ * M.S * C = 0 := by
      simpa only [transpose_mul, transpose_transpose, overlap_symm, Matrix.mul_assoc,
        transpose_zero]
        using hh'
    have hd := hs V (by rw [ht, hh, add_zero])
    rw [line_deriv] at hd
    change 4 * (Vᵀ * (F * C)).trace = 0 at hd
    have hproj : Vᵀ = Z - Z * M.S * C * Cᵀ := by
      simp [V, transpose_mul, overlap_symm, Matrix.mul_assoc]
    simp only [hproj, Matrix.sub_mul, trace_sub, Matrix.mul_assoc] at hd
    simp only [L, Matrix.mul_assoc]
    linarith
  · intro he V ht
    rw [line_deriv]
    change 4 * (Vᵀ * (F * C)).trace = 0
    rw [he]
    let B := Vᵀ * M.S * C
    have hb : Bᵀ = Cᵀ * M.S * V := by simp [B, transpose_mul, overlap_symm, Matrix.mul_assoc]
    have hsk : Bᵀ = -B := by
      change B + Cᵀ * M.S * V = 0 at ht
      rw [← hb] at ht
      exact eq_neg_of_add_eq_zero_right ht
    have hL : Lᵀ = L := compressed_symm M C
    have hh := Matrix.trace_transpose_mul B L
    rw [hsk, hL, Matrix.neg_mul, trace_neg] at hh
    change 4 * (Vᵀ * (M.S * C * L)).trace = 0
    have hhB : Vᵀ * (M.S * C * L) = B * L := by simp only [B, Matrix.mul_assoc]
    rw [hhB]
    linarith

/-- Occupied rotations preserve the density, including the Fock operator built from it. -/
private theorem density_rotation (C : Mat n k) (U : Sq k) (hu : U * Uᵀ = 1) :
    density (C * U) = density C := by
  simp only [density, transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc U Uᵀ, hu, Matrix.one_mul]

/-- Diagonalizing the derived multiplier gives canonical occupied orbitals. -/
theorem canonical_roothaanHall (C : Mat n k) (hc : Cᵀ * M.S * C = 1) (hs : Stationary M C) :
    ∃ (U : Sq k) (ε : Fin k → ℝ), Uᵀ * U = 1 ∧
      (C * U)ᵀ * M.S * (C * U) = 1 ∧ density (C * U) = density C ∧
      fock M (density (C * U)) * (C * U) = M.S * (C * U) * diagonal ε := by
  let L := Cᵀ * fock M (density C) * C
  have hL : L.IsHermitian := compressed_symm M C
  let U : Sq k := hL.eigenvectorUnitary
  have hu : Uᵀ * U = 1 := Unitary.coe_star_mul_self hL.eigenvectorUnitary
  have hu' : U * Uᵀ = 1 := Unitary.coe_mul_star_self hL.eigenvectorUnitary
  have he : L * U = U * diagonal hL.eigenvalues := by
    conv_lhs => lhs; rw [hL.spectral_theorem]
    change U * diagonal hL.eigenvalues * Uᵀ * U = _
    rw [Matrix.mul_assoc _ Uᵀ, hu, Matrix.mul_one]
  have hd := density_rotation C U hu'
  refine ⟨U, hL.eigenvalues, hu, ?_, hd, ?_⟩
  · calc
      _ = Uᵀ * (Cᵀ * M.S * C) * U := by simp only [transpose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hc, Matrix.mul_one, hu]
  · rw [hd, ← Matrix.mul_assoc, (roothaanHall_iff_stationary M C hc).mp hs]
    change M.S * C * L * U = _
    rw [Matrix.mul_assoc _ L, he]
    simp only [Matrix.mul_assoc]

section Lowdin
open scoped Matrix.Norms.L2Operator

/-- Symmetric Löwdin transformation, the inverse of the principal positive square root. -/
def lowdin (S : Sq n) : Sq n := (CFC.sqrt S)⁻¹

/-- Löwdin transformation orthogonalizes the overlap matrix. -/
theorem lowdin_orthogonalizes {S : Sq n} (hs : S.PosDef) :
    (lowdin S)ᵀ = lowdin S ∧ IsUnit (lowdin S) ∧ (lowdin S)ᵀ * S * lowdin S = 1 := by
  let B := CFC.sqrt S
  have hsq : B * B = S := by simpa only [← sq] using CFC.sq_sqrt S hs.posSemidef.nonneg
  have hunit : IsUnit B := (isUnit_pow_iff (by decide : 2 ≠ 0)).mp
    (show IsUnit (B ^ 2) by rw [sq, hsq]; exact hs.isUnit)
  have hd := B.isUnit_iff_isUnit_det.mp hunit
  have hbt : Bᵀ = B := (CFC.sqrt_nonneg S).posSemidef.isHermitian.eq
  have ht : (lowdin S)ᵀ = lowdin S := by
    change B⁻¹ᵀ = B⁻¹
    rw [transpose_nonsing_inv, hbt]
  refine ⟨ht, B⁻¹.isUnit_iff_isUnit_det.mpr (B.isUnit_nonsing_inv_det hd), ?_⟩
  rw [ht]
  change B⁻¹ * S * B⁻¹ = 1
  rw [← hsq, ← Matrix.mul_assoc, B.nonsing_inv_mul hd, Matrix.one_mul, B.mul_nonsing_inv hd]

/-- Equivalence of the generalized and ordinary eigenproblems, with C = X Y. -/
theorem lowdin_reduction {S : Sq n} (hs : S.PosDef) (F : Sq n) (Y : Mat n k) (E : Sq k) :
    F * (lowdin S * Y) = S * (lowdin S * Y) * E ↔
    ((lowdin S)ᵀ * F * lowdin S) * Y = Y * E := by
  let X := lowdin S
  obtain ⟨ht, hu, hw⟩ := lowdin_orthogonalizes hs
  have hw' : X * S * X = 1 := by simpa only [ht] using hw
  have lhs : X * (F * (X * Y)) = (Xᵀ * F * X) * Y := by simp only [X, ht, Matrix.mul_assoc]
  have rhs : X * (S * (X * Y) * E) = Y * E := by
    calc
      _ = (X * S * X) * (Y * E) := by simp only [Matrix.mul_assoc]
      _ = Y * E := by rw [hw', Matrix.one_mul]
  rw [← lhs, ← rhs]
  constructor
  · intro h
    exact congrArg (fun Z : Mat n k => X * Z) h
  · intro h
    have hh := congrArg (fun Z : Mat n k => X⁻¹ * Z) h
    simpa only [← Matrix.mul_assoc X⁻¹ X, X.nonsing_inv_mul (X.isUnit_iff_isUnit_det.mp hu),
      Matrix.one_mul] using hh
end Lowdin

/-- Occupied–virtual Fock block for any collection of S-orthogonal virtual orbitals. -/
theorem brillouin_fock_block (C : Mat n k) (A : Mat n l) (hc : Cᵀ * M.S * C = 1)
    (hs : Stationary M C) (ha : Aᵀ * M.S * C = 0) :
    Aᵀ * fock M (density C) * C = 0 := by
  rw [Matrix.mul_assoc, (roothaanHall_iff_stationary M C hc).mp hs]
  simp only [← Matrix.mul_assoc, ha, Matrix.zero_mul]

/-- Exact finite change from changing just the alpha density by D. -/
theorem spin_energy_increment (C : Mat n k) (D : Sq n) :
    spinEnergy M (density C + D) (density C) = energy M C +
      (fock M (density C) * D).trace + ((M.J D * D).trace - (M.K D * D).trace) / 2 := by
  simp only [spinEnergy, energy, fock, interaction, map_add, LinearMap.sub_apply,
    LinearMap.smul_apply, Matrix.smul_mul, Matrix.sub_mul, trace_smul, smul_eq_mul,
    Matrix.mul_add, Matrix.add_mul, trace_add, trace_sub,
    M.coulomb_recip D (density C), M.exchange_recip D (density C)]
  ring

/-- Removing one electron in a normalized occupied canonical spin orbital. -/
theorem koopmans_frozen_removal (C : Mat n k) (i : Fin k) (ε : ℝ)
    (hc : Cᵀ * M.S * C = 1)
    (he : let c := C * (single i 0 1 : Mat k 1)
          fock M (density C) * c = ε • (M.S * c)) :
    spinEnergy M (density C - density (C * (single i 0 1 : Mat k 1))) (density C) -
      energy M C = -ε := by
  let e : Mat k 1 := single i 0 1
  let c := C * e
  let D := density c
  have hn : cᵀ * M.S * c = 1 := by
    calc
      _ = eᵀ * (Cᵀ * M.S * C) * e := by simp only [c, transpose_mul, Matrix.mul_assoc]
      _ = 1 := by
        rw [hc, Matrix.mul_one]
        ext a b
        fin_cases a
        fin_cases b
        simp [e, Matrix.mul_apply, single, Function.swap]
  have hf : (fock M (density C) * D).trace = ε := by
    change (fock M (density C) * (c * cᵀ)).trace = ε
    rw [← Matrix.mul_assoc, he, Matrix.smul_mul, trace_smul, trace_mul_comm (M.S * c),
      ← Matrix.mul_assoc, hn]
    simp
  have hi := spin_energy_increment M C (-D)
  change spinEnergy M (density C - D) (density C) - energy M C = -ε
  rw [sub_eq_add_neg (density C) D, hi]
  simp only [map_neg, Matrix.mul_neg, Matrix.neg_mul, neg_neg, trace_neg, hf]
  rw [show (M.J D * D).trace = (M.K D * D).trace from M.self_integral c]
  ring

private theorem spin_increment_deriv (C : Mat n k) {D : ℝ → Sq n} {W : Sq n}
    (hD : HasDerivAt D W 0) (h₀ : D 0 = 0) :
    HasDerivAt (fun t => spinEnergy M (density C + D t) (density C))
      (fock M (density C) * W).trace 0 := by
  let F := fock M (density C)
  have lin := trace_deriv (product_deriv (hasDerivAt_const 0 F) hD)
  have quad (L : Sq n →ₗ[ℝ] Sq n) :
      HasDerivAt (fun t => (L (D t) * D t).trace) 0 0 := by
    have h := trace_deriv (product_deriv (L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
      0 hD) hD)
    simpa [Function.comp_def, h₀] using h
  have h := ((hasDerivAt_const 0 (energy M C)).add lin).add (((quad M.J).sub
    (quad M.K)).div_const 2)
  simpa only [spin_energy_increment, Pi.add_apply, Pi.sub_apply, Matrix.zero_mul, zero_add,
    sub_zero, zero_div, add_zero] using! h

/-- Brillouin's determinant statement. Multilinearity in one alpha orbital makes the
rotated determinant cos(t) Φ + sin(t) Φᵢᵃ. H is the electronic Hamiltonian compressed to
this signed orthonormal pair. Its quadratic expectation is matched to the spin energy
along the rotation; no off-diagonal Slater–Condon rule is assumed. -/
theorem brillouin_single_excitation (C : Mat n k) (i : Fin k) (a : Mat n 1)
    (hc : Cᵀ * M.S * C = 1) (hs : Stationary M C)
    (ha : aᵀ * M.S * C = 0) (_hna : aᵀ * M.S * a = 1)
    (H : Sq 2) (hH : Hᵀ = H)
    (hexpect : ∀ t : ℝ, let c := C * (single i 0 1 : Mat k 1)
      spinEnergy M (density C + (density (Real.cos t • c + Real.sin t • a) - density c))
        (density C) =
        Real.cos t * Real.cos t * H 0 0 + Real.cos t * Real.sin t * H 0 1 +
        Real.sin t * Real.cos t * H 1 0 + Real.sin t * Real.sin t * H 1 1) : H 0 1 = 0 := by
  let e : Mat k 1 := single i 0 1
  let c := C * e
  let b (t : ℝ) := Real.cos t • c + Real.sin t • a
  have hb : HasDerivAt b a 0 := by
    simpa [b] using! ((Real.hasDerivAt_cos 0).smul_const c).add ((Real.hasDerivAt_sin 0).smul_const
      a)
  have h₀ : b 0 = c := by simp [b]
  let D (t : ℝ) := density (b t) - density c
  have hD : HasDerivAt D (a * cᵀ + c * aᵀ) 0 := by
    simpa only [D, density, h₀, sub_zero] using!
      (product_deriv hb (transpose_deriv hb)).sub_const (density c)
  have hspin := spin_increment_deriv M C hD (by simp [D, h₀])
  let F := fock M (density C)
  have hv : aᵀ * (F * c) = 0 := by
    have hh := brillouin_fock_block M C a hc hs ha
    calc
      _ = (aᵀ * F * C) * e := by simp [c, Matrix.mul_assoc]
      _ = 0 := by rw [show aᵀ * F * C = 0 from hh, Matrix.zero_mul]
  rw [trace_density_diff _ (fock_symm M C), hv, trace_zero, mul_zero] at hspin
  have hcos := Real.hasDerivAt_cos 0
  have hsin := Real.hasDerivAt_sin 0
  have hquad := ((((hcos.mul hcos).mul_const (H 0 0)).add
    ((hcos.mul hsin).mul_const (H 0 1))).add ((hsin.mul hcos).mul_const (H 1 0))).add
      ((hsin.mul hsin).mul_const (H 1 1))
  have hEq := hspin.unique (hquad.congr_of_eventuallyEq (Filter.Eventually.of_forall hexpect))
  have hsym := congrFun (congrFun hH 0) 1
  change H 1 0 = H 0 1 at hsym
  simp [hsym] at hEq
  linarith

open Chemlib.QuantumChemistry.VariationalPrinciple in
/-- Ritz bounds for the exact variational infimum, the finite CI ground energy, and
the trial determinant. The type T indexes normalized states in the exact form domain;
compression preserves their electronic quadratic form on the finite CI subspace. -/
theorem determinant_variational_bound {d : ℕ} [Nonempty (Fin d)] (C : Mat n k)
    (H : Matrix (Fin d) (Fin d) ℂ) (hH : H.IsHermitian) (Φ : EuclideanSpace ℂ (Fin d))
    (hn : ‖Φ‖ = 1) (hrep : energy M C = (inner ℂ Φ (hermOp H Φ)).re)
    {T : Type*} (form : T → ℝ) (hbelow : BddBelow (Set.range form))
    (embed : {ψ : EuclideanSpace ℂ (Fin d) // ‖ψ‖ = 1} → T)
    (hform : ∀ ψ, form (embed ψ) = (inner ℂ ψ.val (hermOp H ψ.val)).re) :
    sInf (Set.range form) ≤ groundEnergy H hH ∧ groundEnergy H hH ≤ energy M C := by
  obtain ⟨ψ, hu, hg⟩ := groundEnergy_attained H hH
  have hex := hform ⟨ψ, hu⟩
  have hritz := csInf_le hbelow (Set.mem_range_self (embed ⟨ψ, hu⟩) : _ ∈ Set.range form)
  have hΦ : Φ ≠ 0 := norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero)
  constructor
  · rw [hex] at hritz
    rw [← hg]
    simpa [rayleigh, hu] using hritz
  · simpa [rayleigh, hn, hrep] using rayleigh_ge_groundEnergy H hH Φ hΦ

/-- Orbital second derivative on a twice differentiable path. W is its acceleration,
including the curvature of the orthonormality constraint for an orbital rotation. -/
theorem energy_second_variation (A V : ℝ → Mat n k) (W : Mat n k)
    (hA : ∀ t, HasDerivAt A (V t) t) (hV : HasDerivAt V W 0) :
    let C := A 0
    let U := V 0
    let F := fock M (density C)
    let D := U * Cᵀ + C * Uᵀ
    deriv (deriv (fun t => energy M (A t))) 0 =
      4 * (Wᵀ * (F * C) + Uᵀ * (interaction M D * C + F * U)).trace := by
  have hd := product_deriv (hA 0) (transpose_deriv (hA 0))
  have hg := (interaction M).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 hd
  have hf := (hasDerivAt_const 0 M.h).add hg
  have hh := (trace_deriv (product_deriv (transpose_deriv hV) (product_deriv hf
    (hA 0)))).const_mul 4
  rw [show deriv (fun t => energy M (A t)) =
    fun t => 4 * ((V t)ᵀ * (fock M (density (A t)) * A t)).trace from
      funext fun t => (energy_hasDerivAt M (hA t)).deriv]
  simpa only [Pi.add_apply, Function.comp_apply, zero_add] using! hh.deriv

/-- Nonnegative curvature in every independent orbital-rotation coordinate is equivalent
to nonnegative Hessian spectrum. The assumption identifies the quadratic form with the
actual directional second derivatives in that chart. -/
theorem stability_iff_hessian_spectrum {d : ℕ} (chart : (Fin d → ℝ) → Mat n k)
    (H : Sq d) (hH : H.IsHermitian)
    (hessian : ∀ v : Fin d → ℝ, deriv (deriv (fun t : ℝ => energy M (chart (t • v)))) 0 =
      v ⬝ᵥ (H *ᵥ v)) :
    (∀ v : Fin d → ℝ, 0 ≤ deriv (deriv (fun t : ℝ => energy M (chart (t • v)))) 0) ↔
      ∀ i, 0 ≤ hH.eigenvalues i := by
  simp only [hessian]
  change _ ↔ 0 ≤ hH.eigenvalues
  rw [← hH.posSemidef_iff_eigenvalues_nonneg]
  exact ⟨fun h => PosSemidef.of_dotProduct_mulVec_nonneg hH (fun v => by
    simpa using h v), fun h v => by
    simpa using h.dotProduct_mulVec_nonneg v⟩

/- A two-AO integral tensor with the single nonzero electron repulsion integral
(00|00) = 1. Both Coulomb and exchange contract to P₀₀ times the first AO projector. -/
private def onsite : Sq 2 →ₗ[ℝ] Sq 2 :=
  (entryLinearMap ℝ ℝ 0 0).smulRight (single 0 0 1)

private theorem onsite_recip : Reciprocal onsite := by
  intro A B
  simp [onsite, trace_single_mul, mul_comm]

private theorem onsite_symm (A : Sq 2) : (onsite A)ᵀ = onsite A := by
  simp [onsite, transpose_single]

private def twoAO : HartreeFockSCFModel 2 where
  S := diagonal (fun _ => 1 / 2)
  overlap := posDef_diagonal_iff.mpr fun _ => by norm_num
  h := !![-3 / 2, 1 / 2; 1 / 2, -1 / 2]
  core_symm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  J := onsite
  K := onsite
  coulomb_recip := onsite_recip
  exchange_recip := onsite_recip
  coulomb_symm := fun A _ => onsite_symm A
  exchange_symm := fun A _ => onsite_symm A
  self_integral := fun _ => rfl

private def pair (u v : ℝ) : Mat 2 1 := !![u; v]

private theorem pair_energy (u v : ℝ) :
    energy twoAO (pair u v) = -3 * u ^ 2 + 2 * u * v - v ^ 2 + u ^ 4 := by
  simp [energy, density, twoAO, pair, interaction, onsite, Matrix.trace, Matrix.mul_apply,
    Fin.sum_univ_two, single, diag, vecHead, vecTail, Function.swap, Pi.smul_apply]
  ring

private theorem pair_overlap (u v w z : ℝ) :
    (pair u v)ᵀ * twoAO.S * pair w z = !![(u * w + v * z) / 2] := by
  ext i j
  fin_cases i
  fin_cases j
  simp [pair, twoAO, Matrix.mul_apply, Fin.sum_univ_two, diagonal_apply, Function.swap]
  ring

private theorem pair_stationary : Stationary twoAO (pair 1 1) := by
  have hc : (pair 1 1)ᵀ * twoAO.S * pair 1 1 = 1 := by
    rw [pair_overlap]
    ext i j
    fin_cases i
    fin_cases j
    norm_num
  apply (roothaanHall_iff_stationary twoAO _ hc).mpr
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [twoAO, pair, fock, interaction, onsite, density, Matrix.mul_apply,
      Fin.sum_univ_two, single, diagonal_apply, vecHead, vecTail, Function.swap, Pi.smul_apply]

/-- An interacting two-AO closed shell with a populated and a virtual orbital, a
nonidentity overlap, exact stationarity, and electronic energy −1. -/
theorem model_exists : ∃ (N : HartreeFockSCFModel 2) (C A : Mat 2 1),
    N.S ≠ 1 ∧ N.J (density C) ≠ 0 ∧ Cᵀ * N.S * C = 1 ∧ Aᵀ * N.S * A = 1 ∧
      Aᵀ * N.S * C = 0 ∧ Stationary N C ∧ energy N C = -1 := by
  refine ⟨twoAO, pair 1 1, pair 1 (-1), ?_, ?_, ?_, ?_, ?_, pair_stationary, ?_⟩
  · intro h
    have hh := congrFun (congrFun h 0) 0
    norm_num [twoAO] at hh
  · intro h
    have hh := congrFun (congrFun h 0) 0
    norm_num [twoAO, onsite, pair, density, Matrix.mul_apply, single, vecHead, Function.swap] at hh
  · rw [pair_overlap]
    ext i j
    fin_cases i
    fin_cases j
    norm_num
  · rw [pair_overlap]
    ext i j
    fin_cases i
    fin_cases j
    norm_num
  · rw [pair_overlap]
    ext i j
    fin_cases i
    fin_cases j
    norm_num
  · norm_num [pair_energy]

/-- Even for square coefficient matrices the AO Fock matrix can differ numerically
from the Euler multiplier in a metric-orthonormal stationary frame. -/
theorem fock_ne_multiplier_example : ∃ (N : HartreeFockSCFModel 2) (C : Sq 2),
    Cᵀ * N.S * C = 1 ∧ Stationary N C ∧ fock N (density C) ≠ Cᵀ * fock N (density C) * C := by
  let C : Sq 2 := !![1, 1; 1, -1]
  have hc : Cᵀ * twoAO.S * C = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [C, twoAO, Matrix.mul_apply, Fin.sum_univ_two, diagonal_apply, vecHead,
        vecTail, Function.swap, Pi.smul_apply]
  refine ⟨twoAO, C, hc, (roothaanHall_iff_stationary twoAO C hc).mpr ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [C, twoAO, fock, density, interaction, onsite, Matrix.mul_apply, single,
        Fin.sum_univ_two, diagonal_apply, vecHead, vecTail, Function.swap, Pi.smul_apply]
  · intro h
    have hh := congrFun (congrFun h 0) 0
    norm_num [C, twoAO, fock, density, interaction, onsite, Matrix.mul_apply, single,
      Fin.sum_univ_two, vecHead, vecTail, Function.swap, Pi.smul_apply] at hh

/-- A stationary closed shell with a flat orbital Hessian and a true fourth-order
descent. The one-dimensional rotation spans all independent variations for this model. -/
theorem zero_curvature_descent : ∃ (N : HartreeFockSCFModel 2) (A : ℝ → Mat 2 1),
    (∀ t, (A t)ᵀ * N.S * A t = 1) ∧ Stationary N (A 0) ∧
    (∃ V, HasDerivAt A V 0 ∧ Vᵀ * N.S * V = 1) ∧
    (∀ t, energy N (A t) = -1 - 4 * Real.sin t ^ 4) ∧
    deriv (deriv (fun t => energy N (A t))) 0 = 0 ∧
    ∀ δ > 0, ∃ t ∈ Set.Ioo 0 δ, energy N (A t) < energy N (A 0) := by
  let A (t : ℝ) := pair (Real.cos t + Real.sin t) (Real.cos t - Real.sin t)
  have hE (t : ℝ) : energy twoAO (A t) = -1 - 4 * Real.sin t ^ 4 := by
    dsimp only [A]
    rw [pair_energy]
    have h := Real.sin_sq_add_cos_sq t
    linear_combination (Real.cos t ^ 2 + 4 * Real.cos t * Real.sin t + 5 * Real.sin t ^ 2 - 1) * h
  have hd (t : ℝ) : HasDerivAt (fun x => energy twoAO (A x))
      (-16 * Real.sin t ^ 3 * Real.cos t) t := by
    simp_rw [hE]
    apply ((hasDerivAt_const t (-1 : ℝ)).sub (((Real.hasDerivAt_sin t).pow 4).const_mul
      4)).congr_deriv
    ring
  refine ⟨twoAO, A, ?_, by simpa [A] using pair_stationary, ?_, hE, ?_, ?_⟩
  · intro t
    dsimp only [A]
    rw [pair_overlap]
    have h : ((Real.cos t + Real.sin t) * (Real.cos t + Real.sin t) +
        (Real.cos t - Real.sin t) * (Real.cos t - Real.sin t)) / 2 = 1 := by
      nlinarith [Real.sin_sq_add_cos_sq t]
    rw [h]
    ext i j
    fin_cases i
    fin_cases j
    norm_num
  · refine ⟨pair 1 (-1), ?_, ?_⟩
    · have hpath : A = fun t => Real.cos t • pair 1 1 + Real.sin t • pair 1 (-1) := by
        funext t
        ext i j
        fin_cases i <;> fin_cases j <;> simp [A, pair]
        ring
      rw [hpath]
      simpa using! ((Real.hasDerivAt_cos 0).smul_const (pair 1 1)).add
        ((Real.hasDerivAt_sin 0).smul_const (pair 1 (-1)))
    · rw [pair_overlap]
      ext i j
      fin_cases i
      fin_cases j
      norm_num
  · rw [show deriv (fun t => energy twoAO (A t)) = _ from funext fun t => (hd t).deriv]
    have h := ((((Real.hasDerivAt_sin 0).pow 3).const_mul (-16)).mul (Real.hasDerivAt_cos 0)).deriv
    change deriv (fun t : ℝ => -16 * Real.sin t ^ 3 * Real.cos t) 0 = _ at h
    simpa using h
  · intro δ hδ
    obtain ⟨t, ht, ht'⟩ := exists_between (lt_min hδ Real.pi_pos)
    refine ⟨t, ⟨ht, lt_of_lt_of_le ht' (min_le_left ..)⟩, ?_⟩
    have hp := Real.sin_pos_of_pos_of_lt_pi ht (lt_of_lt_of_le ht' (min_le_right ..))
    rw [hE, hE]
    simp only [Real.sin_zero, zero_pow (by decide : 4 ≠ 0), mul_zero, sub_zero]
    linarith [pow_pos hp 4]

/-- Stationarity is equivalent to a self-consistent ordinary eigenproblem after
Löwdin transformation and occupied canonicalization. The reverse implication applies
to any exact SCF fixed point, independently of how it was obtained. -/
theorem HartreeFockSCFModel_bridge (C : Mat n k) (hc : Cᵀ * M.S * C = 1) :
    let X := lowdin M.S
    Stationary M C ↔ ∃ (U : Sq k) (Y : Mat n k) (ε : Fin k → ℝ),
      U * Uᵀ = 1 ∧ X * Y = C * U ∧ Yᵀ * Y = 1 ∧ density (X * Y) = density C ∧
      (Xᵀ * fock M (density (X * Y)) * X) * Y = Y * diagonal ε := by
  let X := lowdin M.S
  constructor
  · intro hs
    obtain ⟨U, ε, hU, hn, hd, he⟩ := canonical_roothaanHall M C hc hs
    obtain ⟨_, hu, hw⟩ := lowdin_orthogonalizes M.overlap
    let Y := X⁻¹ * (C * U)
    have hxy : X * Y = C * U := X.mul_nonsing_inv_cancel_left _ (X.isUnit_iff_isUnit_det.mp hu)
    refine ⟨U, Y, ε, mul_eq_one_comm.mp hU, hxy, ?_, hxy ▸ hd, ?_⟩
    · calc
        _ = Yᵀ * (Xᵀ * M.S * X) * Y := by rw [show Xᵀ * M.S * X = 1 from hw, Matrix.mul_one]
        _ = (X * Y)ᵀ * M.S * (X * Y) := by simp only [transpose_mul, Matrix.mul_assoc]
        _ = 1 := by rw [hxy, hn]
    · apply (lowdin_reduction M.overlap _ Y (diagonal ε)).mp
      change fock M (density (X * Y)) * (X * Y) = M.S * (X * Y) * diagonal ε
      rwa [hxy]
  · rintro ⟨U, Y, ε, hu, hxy, _, hd, he⟩
    have hg := (lowdin_reduction M.overlap _ Y (diagonal ε)).mpr he
    change fock M (density (X * Y)) * (X * Y) = M.S * (X * Y) * diagonal ε at hg
    rw [hd, hxy] at hg
    let L := U * diagonal ε * Uᵀ
    let F := fock M (density C)
    have heq : F * C = M.S * C * L := by
      calc
        _ = (F * (C * U)) * Uᵀ := by simp only [Matrix.mul_assoc, hu, Matrix.mul_one]
        _ = _ := by rw [show F * (C * U) = _ from hg]; simp only [L, Matrix.mul_assoc]
    have hL : Cᵀ * F * C = L := by
      rw [Matrix.mul_assoc, heq, ← Matrix.mul_assoc Cᵀ (M.S * C) L,
        ← Matrix.mul_assoc Cᵀ M.S C, hc, Matrix.one_mul]
    apply (roothaanHall_iff_stationary M C hc).mpr
    change F * C = M.S * C * (Cᵀ * F * C)
    rwa [hL]

end FormalChem.ComputationalChemistry.HartreeFockSCF
