import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Discrete Hohenberg–Kohn theory and Hückel orbitals

## ModelAssumptions

The one-particle Hilbert space consists of complex-valued functions on a
finite lattice with the usual Hermitian inner product. The kinetic matrix
is Hermitian and the diagonal external potential is real. States have unit
norm, with site density given by the squared modulus. The Hohenberg–Kohn
theorems in `Hermitian` use `RCLike` so that complex and real amplitudes
share the same variational argument.

Equal densities of variational ground states give a common ground state.
Full support allows recovery of the potential up to an additive constant.
A simple ground eigenvalue fixes the state up to a global phase. A reference
site can fix both ambiguities. Separate examples show the roles of support
and nondegeneracy. The Levy–Lieb search ranges over pure states of prescribed
density and assumes representability and unit total mass.

On two sites the hopping amplitudes in opposite directions are complex
conjugates. For nonzero hopping, every ground state has the same density,
which depends on the hopping only through its modulus and varies strictly
monotonically with the site energy difference. The real construction uses
positive hopping.

The Hückel ring (at least three sites) and open chain
use orthonormal site orbitals, a common site energy and nearest-neighbor hopping
for independent π electrons. For the ring, `hueckel_eigen` constructs the real
cosine modes `cos(2πki/N)`, which coincide for `k` and `N - k`. Consequently the
candidate energy sum `hueckel_trace` does not establish degeneracy multiplicity
or full spectral completeness. For the open chain, `openChain_eigen` verifies the
matrix-vector action on each sine mode without constructing a full eigenbasis.
-/

noncomputable section
open scoped BigOperators

namespace FormalChem.QuantumChemistry.HohenbergKohnAndHuckel

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The real lattice Hamiltonian in an external potential. -/
def hamiltonian (T : Matrix ι ι ℝ) (v : ι → ℝ) : Matrix ι ι ℝ :=
  T + Matrix.diagonal v

/-- The site density of a real state. -/
def density (ψ : ι → ℝ) : ι → ℝ := fun i => ψ i ^ 2

/-- The energy expectation of a real state. -/
def energy (T : Matrix ι ι ℝ) (v : ι → ℝ) (ψ : ι → ℝ) : ℝ :=
  ∑ i, ψ i * ((hamiltonian T v).mulVec ψ) i

/-- The real Levy–Lieb constrained search at a prescribed density. -/
def levyLieb (T : Matrix ι ι ℝ) (ρ : ι → ℝ) : ℝ :=
  sInf {e : ℝ | ∃ ψ : ι → ℝ, (∀ i, ψ i ^ 2 = ρ i) ∧ e = ∑ i, ψ i * (T.mulVec ψ) i}

/-- The real two-site tight-binding Hamiltonian. -/
def twoSiteH (t v1 v2 : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![v1, t; t, v2]

/-- First-site occupation in the two-site model. -/
def twoSiteN1 (t Δ : ℝ) : ℝ :=
  (1 - Δ / Real.sqrt (Δ ^ 2 + 4 * t ^ 2)) / 2

namespace Hermitian

open Matrix
open scoped ComplexOrder

variable {𝕜 : Type*} [RCLike 𝕜]

/-- The site density of a real or complex lattice state. -/
def density (ψ : ι → 𝕜) (i : ι) : ℝ := ‖ψ i‖ ^ 2

/-- A kinetic matrix with a real external potential on the diagonal. -/
def hamiltonian (T : Matrix ι ι 𝕜) (v : ι → ℝ) : Matrix ι ι 𝕜 :=
  T + diagonal (fun i => (v i : 𝕜))

/-- The real part of the quadratic form, equal to the full expectation for Hermitian matrices. -/
def expectation (H : Matrix ι ι 𝕜) (ψ : ι → 𝕜) : ℝ :=
  RCLike.re (star ψ ⬝ᵥ H *ᵥ ψ)

/-- The energy of a lattice state in the external potential `v`. -/
def energy (T : Matrix ι ι 𝕜) (v : ι → ℝ) (ψ : ι → 𝕜) : ℝ :=
  expectation (hamiltonian T v) ψ

/-- The infimum of the kinetic energy over pure states of density `ρ`. -/
def levyLieb (T : Matrix ι ι 𝕜) (ρ : ι → ℝ) : ℝ :=
  sInf {e : ℝ | ∃ ψ : ι → 𝕜, (∀ i, density ψ i = ρ i) ∧ e = expectation T ψ}

omit [Fintype ι] in
private theorem diagonal_real (v : ι → ℝ) :
    (diagonal (fun i => (v i : 𝕜))).IsHermitian := by
  exact isHermitian_diagonal_iff.mpr fun i => RCLike.conj_ofReal (v i)

omit [Fintype ι] in
/-- A real diagonal potential preserves Hermiticity. -/
theorem hamiltonian_isHermitian {T : Matrix ι ι 𝕜} (hT : T.IsHermitian) (v : ι → ℝ) :
    (hamiltonian T v).IsHermitian :=
  hT.add (diagonal_real v)

/-- The potential energy depends on the state only through its site density. -/
theorem energy_split (T : Matrix ι ι 𝕜) (v : ι → ℝ) (ψ : ι → 𝕜) :
    energy T v ψ = expectation T ψ + ∑ i, v i * density ψ i := by
  unfold energy expectation hamiltonian
  rw [add_mulVec, dotProduct_add, map_add]
  congr 1
  simp only [dotProduct, map_sum, Pi.star_apply, mulVec_diagonal]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_left_comm, RCLike.star_def, RCLike.conj_mul, ← RCLike.ofReal_pow,
    RCLike.re_ofReal_mul, RCLike.ofReal_re]
  rfl

omit [DecidableEq ι] in
private theorem self_dot (x : ι → 𝕜) :
    star x ⬝ᵥ x = ((∑ i, density x i : ℝ) : 𝕜) := by
  simp only [dotProduct, Pi.star_apply, RCLike.star_def, RCLike.conj_mul, density,
    RCLike.ofReal_sum, RCLike.ofReal_pow]

private theorem eigen_energy (T : Matrix ι ι 𝕜) (v : ι → ℝ) (x : ι → 𝕜) (E : ℝ)
    (hx : ∑ i, density x i = 1) (he : (hamiltonian T v) *ᵥ x = (E : 𝕜) • x) :
    energy T v x = E := by
  unfold energy expectation
  rw [he, dotProduct_smul, self_dot, hx, RCLike.ofReal_one, smul_eq_mul, mul_one,
    RCLike.ofReal_re]

omit [DecidableEq ι] in
private theorem mass_smul (c : 𝕜) (x : ι → 𝕜) :
    ∑ i, density (c • x) i = ‖c‖ ^ 2 * ∑ i, density x i := by
  simp only [density, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

omit [DecidableEq ι] in
private theorem expectation_smul (H : Matrix ι ι 𝕜) (c : 𝕜) (x : ι → 𝕜) :
    expectation H (c • x) = ‖c‖ ^ 2 * expectation H x := by
  unfold expectation
  rw [mulVec_smul, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    ← mul_assoc, RCLike.star_def, RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.re_ofReal_mul]

/-- A normalized minimizer lies in the kernel of the shifted Hamiltonian. -/
private theorem ground_kernel (H : Matrix ι ι 𝕜) (hH : H.IsHermitian) (E : ℝ)
    (hg : ∀ y : ι → 𝕜, ∑ i, density y i = 1 → E ≤ expectation H y)
    (x : ι → 𝕜) (hx : ∑ i, density x i = 1) (he : expectation H x = E) :
    H *ᵥ x = (E : 𝕜) • x := by
  let A := H - diagonal (fun _ => (E : 𝕜))
  have hA : A.IsHermitian := hH.sub (diagonal_real fun _ => E)
  have action (y : ι → 𝕜) : A *ᵥ y = H *ᵥ y - (E : 𝕜) • y := by
    funext i
    simp [A, sub_mulVec]
  have shift (y : ι → 𝕜) (hy : ∑ i, density y i = 1) :
      expectation A y = expectation H y - E := by
    unfold expectation
    rw [action, dotProduct_sub, dotProduct_smul, self_dot, hy, RCLike.ofReal_one,
      smul_eq_mul, mul_one, map_sub, RCLike.ofReal_re]
  have psd : A.PosSemidef := by
    apply PosSemidef.of_dotProduct_mulVec_nonneg hA
    intro y
    refine RCLike.nonneg_iff.mpr ⟨?_, hA.im_star_dotProduct_mulVec_self y⟩
    by_cases hy : y = 0
    · simp [hy]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
    have hp : 0 < ∑ j, density y j :=
      Finset.sum_pos' (fun j _ => sq_nonneg _) ⟨i, Finset.mem_univ i,
        sq_pos_of_pos (norm_pos_iff.mpr hi)⟩
    let r := Real.sqrt (∑ j, density y j)
    have hr : 0 < r := Real.sqrt_pos.2 hp
    have hr2 : r ^ 2 = ∑ j, density y j := Real.sq_sqrt hp.le
    have hn : ∑ j, density ((r : 𝕜)⁻¹ • y) j = 1 := by
      rw [mass_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hr, ← hr2, inv_pow,
        inv_mul_cancel₀ (by positivity)]
    have h : 0 ≤ expectation A ((r : 𝕜)⁻¹ • y) := by
      rw [shift _ hn]
      exact sub_nonneg.mpr (hg _ hn)
    rw [expectation_smul] at h
    exact nonneg_of_mul_nonneg_right h (sq_pos_of_pos (norm_pos_iff.mpr
      (inv_ne_zero (RCLike.ofReal_ne_zero.mpr hr.ne'))))
  have hz : star x ⬝ᵥ A *ᵥ x = 0 := by
    apply RCLike.ext
    · rw [map_zero]
      exact (shift x hx).trans (sub_eq_zero.mpr he)
    · rw [hA.im_star_dotProduct_mulVec_self, map_zero]
  have hk := psd.dotProduct_mulVec_zero_iff.mp hz
  rw [action] at hk
  exact sub_eq_zero.mp hk

/-- A normalized eigenstate with a variational lower bound over the whole unit sphere. -/
def IsGroundState (T : Matrix ι ι 𝕜) (v : ι → ℝ) (ψ : ι → 𝕜) (E : ℝ) : Prop :=
  (∑ i, density ψ i = 1) ∧ (hamiltonian T v) *ᵥ ψ = (E : 𝕜) • ψ ∧
    ∀ φ : ι → 𝕜, ∑ i, density φ i = 1 → E ≤ energy T v φ

variable {T : Matrix ι ι 𝕜} {v v' : ι → ℝ} {ψ ψ' : ι → 𝕜} {E E' : ℝ}

/-- Equal ground densities yield a common ground state, even for a degenerate eigenvalue. -/
theorem hk_first_shared (hT : T.IsHermitian) (hψ : IsGroundState T v ψ E)
    (hψ' : IsGroundState T v' ψ' E') (hρ : ∀ i, density ψ i = density ψ' i) :
    (hamiltonian T v) *ᵥ ψ' = (E : 𝕜) • ψ' := by
  have e := eigen_energy T v ψ E hψ.1 hψ.2.1
  have e' := eigen_energy T v' ψ' E' hψ'.1 hψ'.2.1
  have g := hψ.2.2 ψ' hψ'.1
  have g' := hψ'.2.2 ψ hψ.1
  have eq : energy T v ψ' = E := by
    rw [energy_split] at e e' g g' ⊢
    simp only [← hρ] at e' g ⊢
    linarith
  exact ground_kernel _ (hamiltonian_isHermitian hT v) E hψ.2.2 ψ' hψ'.1 eq

/-- For a simple ground eigenvalue, the density determines the state up to a global phase. -/
theorem hk_first (hT : T.IsHermitian) (hψ : IsGroundState T v ψ E)
    (hψ' : IsGroundState T v' ψ' E') (hρ : ∀ i, density ψ i = density ψ' i)
    (hnd : ∀ φ, (hamiltonian T v) *ᵥ φ = (E : 𝕜) • φ → ∃ c : 𝕜, φ = c • ψ) :
    (hamiltonian T v) *ᵥ ψ' = (E : 𝕜) • ψ' ∧ ∃ c : 𝕜, ‖c‖ = 1 ∧ ψ' = c • ψ := by
  have shared := hk_first_shared hT hψ hψ' hρ
  obtain ⟨c, hc⟩ := hnd _ shared
  refine ⟨shared, c, ?_, hc⟩
  have hn := hψ'.1
  rw [hc, mass_smul, hψ.1, mul_one] at hn
  exact (sq_eq_one_iff.mp hn).resolve_right (by linarith [norm_nonneg c])

/-- A shared eigenstate with full support determines the potential difference everywhere. -/
theorem hk_first_const (heig : (hamiltonian T v) *ᵥ ψ = (E : 𝕜) • ψ)
    (heig' : (hamiltonian T v') *ᵥ ψ = (E' : 𝕜) • ψ)
    (hsupp : ∀ i, ψ i ≠ 0) : ∀ i, v i - v' i = E - E' := by
  intro i
  have a := congrFun heig i
  have b := congrFun heig' i
  simp only [hamiltonian, add_mulVec, Pi.add_apply, mulVec_diagonal,
    Pi.smul_apply, smul_eq_mul] at a b
  apply RCLike.ofReal_injective (K := 𝕜)
  rw [RCLike.ofReal_sub, RCLike.ofReal_sub]
  apply mul_right_cancel₀ (hsupp i)
  linear_combination a - b

/-- A ground density of full support determines the potential up to the ground energy shift. -/
theorem hk_first_potential (hT : T.IsHermitian) (hψ : IsGroundState T v ψ E)
    (hψ' : IsGroundState T v' ψ' E') (hρ : ∀ i, density ψ i = density ψ' i)
    (hsupp : ∀ i, ψ' i ≠ 0) : ∀ i, v i - v' i = E - E' :=
  hk_first_const (hk_first_shared hT hψ hψ' hρ) hψ'.2.1 hsupp

/-- Fixing the potential and the phase at a reference site gives literal uniqueness. -/
theorem hk_first_normalized (hT : T.IsHermitian) (hψ : IsGroundState T v ψ E)
    (hψ' : IsGroundState T v' ψ' E') (hρ : ∀ i, density ψ i = density ψ' i)
    (hnd : ∀ φ, (hamiltonian T v) *ᵥ φ = (E : 𝕜) • φ → ∃ c : 𝕜, φ = c • ψ)
    (hsupp : ∀ i, ψ' i ≠ 0) (i₀ : ι) (hv : v i₀ = v' i₀) (hp : ψ i₀ = ψ' i₀) :
    v = v' ∧ E = E' ∧ ψ = ψ' := by
  have diff := hk_first_potential hT hψ hψ' hρ hsupp
  have hE : E = E' := sub_eq_zero.mp ((diff i₀).symm.trans (sub_eq_zero.mpr hv))
  refine ⟨funext fun i => sub_eq_zero.mp ((diff i).trans (sub_eq_zero.mpr hE)), hE, ?_⟩
  obtain ⟨_, c, _, hc⟩ := hk_first hT hψ hψ' hρ hnd
  have hc' : c = 1 := by
    apply mul_right_cancel₀ (hsupp i₀)
    rw [one_mul, ← hp]
    exact (congrFun hc i₀).symm.trans hp.symm
  simpa [hc'] using hc.symm

/-- The Levy–Lieb variational principle for representable densities of unit mass.
The variational bound in `IsGroundState` suffices for the constrained search. -/
theorem hk_second (hψ : IsGroundState T v ψ E) (ρ : ι → ℝ) (hρsum : ∑ i, ρ i = 1)
    (hρne : ∃ φ : ι → 𝕜, ∀ i, density φ i = ρ i) :
    E ≤ levyLieb T ρ + ∑ i, v i * ρ i ∧
      levyLieb T (density ψ) + ∑ i, v i * density ψ i = E := by
  have lower (r : ι → ℝ) (hr : ∑ i, r i = 1) :
      ∀ e ∈ {e : ℝ | ∃ x : ι → 𝕜, (∀ i, density x i = r i) ∧ e = expectation T x},
        E - ∑ i, v i * r i ≤ e := by
    rintro _ ⟨x, hx, rfl⟩
    have g := hψ.2.2 x (by simpa only [hx] using hr)
    rw [energy_split] at g
    exact sub_le_iff_le_add.mpr (by simpa only [hx] using g)
  have bound (r : ι → ℝ) (hr : ∑ i, r i = 1) (x : ι → 𝕜) (hx : ∀ i, density x i = r i) :
      E ≤ levyLieb T r + ∑ i, v i * r i :=
    sub_le_iff_le_add.mp (le_csInf ⟨_, x, hx, rfl⟩ (lower r hr))
  obtain ⟨φ, hφ⟩ := hρne
  refine ⟨bound ρ hρsum φ hφ, le_antisymm ?_ (bound _ hψ.1 ψ (fun _ => rfl))⟩
  have mem : levyLieb T (density ψ) ≤ expectation T ψ :=
    csInf_le ⟨_, lower _ hψ.1⟩ ⟨ψ, fun _ => rfl, rfl⟩
  have he := eigen_energy T v ψ E hψ.1 hψ.2.1
  rw [energy_split] at he
  exact (add_le_add_left mem _).trans_eq he

/-- A vanishing component leaves the potential at that site undetermined.
The same normalized ground state minimizes both diagonal Hamiltonians. -/
theorem hk_counterexample (𝕜 : Type*) [RCLike 𝕜] :
    let D := diagonal (![0, 1] : Fin 2 → 𝕜)
    let x := (![1, 0] : Fin 2 → 𝕜)
    D.IsHermitian ∧ IsGroundState D (fun _ => 0) x 0 ∧ IsGroundState D ![0, 5] x 0 ∧
      ¬∃ c : ℝ, ∀ i, (fun _ => 0 : Fin 2 → ℝ) i - (![0, 5] : Fin 2 → ℝ) i = c := by
  intro D x
  have hD : D.IsHermitian := by
    apply isHermitian_diagonal_iff.mpr
    intro i
    fin_cases i <;> simp [IsSelfAdjoint]
  have ground (v : Fin 2 → ℝ) (hv : v 0 = 0) (hv' : 0 ≤ v 1) : IsGroundState D v x 0 := by
    refine ⟨by simp [x, density, Fin.sum_univ_two], ?_, ?_⟩
    · funext i
      fin_cases i <;> simp [hamiltonian, D, x, mulVec_diagonal, hv]
    · intro φ _
      rw [energy_split]
      have kin : expectation D φ = density φ 1 := by
        simp only [expectation, D, dotProduct, Fin.sum_univ_two, mulVec_diagonal, Pi.star_apply]
        change RCLike.re (star (φ 0) * (0 * φ 0) + star (φ 1) * (1 * φ 1)) = _
        rw [zero_mul, mul_zero, zero_add, one_mul, RCLike.star_def, RCLike.conj_mul,
          ← RCLike.ofReal_pow, RCLike.ofReal_re]
        rfl
      rw [kin, Fin.sum_univ_two, hv, zero_mul, zero_add]
      exact add_nonneg (sq_nonneg _) (mul_nonneg hv' (sq_nonneg _))
  refine ⟨hD, ground _ rfl le_rfl, ground _ rfl (by norm_num), ?_⟩
  rintro ⟨c, hc⟩
  have h := hc 0
  have h' := hc 1
  norm_num at h h'
  linarith

/-- With a degenerate ground level, even a strictly positive density can arise
from ground states that are not related by any global phase. -/
theorem hk_degenerate :
    ∃ ψ ψ' : Fin 2 → ℂ, IsGroundState 0 0 ψ 0 ∧ IsGroundState 0 0 ψ' 0 ∧
      (∀ i, density ψ i = density ψ' i) ∧ (∀ i, ψ i ≠ 0) ∧ ¬∃ c : ℂ, ψ' = c • ψ := by
  let z : ℂ := (1 + Complex.I) / 2
  have hz : ‖z‖ ^ 2 = 1 / 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    norm_num [z, Complex.div_re, Complex.div_im]
  have hn : z ≠ 0 := by
    intro h
    norm_num [h] at hz
  have ground (x : Fin 2 → ℂ) (hx : ∀ i, density x i = 1 / 2) : IsGroundState 0 0 x 0 := by
    refine ⟨by norm_num [Fin.sum_univ_two, hx], ?_, ?_⟩
    · simp [hamiltonian]
    · intro φ _
      simp [energy, expectation, hamiltonian]
  have h₁ (i : Fin 2) : density ![z, z] i = 1 / 2 := by fin_cases i <;> simp [density, hz]
  have h₂ (i : Fin 2) : density ![z, Complex.I * z] i = 1 / 2 := by
    fin_cases i <;> simp [density, hz]
  refine ⟨_, _, ground _ h₁, ground _ h₂, fun i => (h₁ i).trans (h₂ i).symm, ?_, ?_⟩
  · intro i
    fin_cases i <;> exact hn
  · rintro ⟨c, hc⟩
    have a : z = c * z := congrFun hc 0
    have b : Complex.I * z = c * z := congrFun hc 1
    have hi : Complex.I = 1 := mul_right_cancel₀ hn (by rw [b, ← a, one_mul])
    have := congrArg Complex.re hi
    norm_num at this

end Hermitian

private theorem real_ground {T : Matrix ι ι ℝ} {v ψ : ι → ℝ} {E : ℝ}
    (hψ : ∑ i, ψ i ^ 2 = 1) (heig : (hamiltonian T v).mulVec ψ = E • ψ)
    (hgnd : ∀ φ : ι → ℝ, ∑ i, φ i ^ 2 = 1 → E ≤ energy T v φ) :
    Hermitian.IsGroundState T v ψ E := by
  refine ⟨?_, heig, fun φ hφ => hgnd φ ?_⟩
  · simpa only [Hermitian.density, Real.norm_eq_abs, sq_abs] using hψ
  · simpa only [Hermitian.density, Real.norm_eq_abs, sq_abs] using hφ

/-- In the real case the global phase reduces to a sign. -/
theorem hk_first (T : Matrix ι ι ℝ) (v v' : ι → ℝ) (ψ ψ' : ι → ℝ) (E E' : ℝ)
    (hT : Matrix.transpose T = T) (hψ : ∑ i, ψ i ^ 2 = 1) (hρ : ∀ i, ψ i ^ 2 = ψ' i ^ 2)
    (heig : (hamiltonian T v).mulVec ψ = E • ψ)
    (heig' : (hamiltonian T v').mulVec ψ' = E' • ψ')
    (hgnd : ∀ φ : ι → ℝ, ∑ i, φ i ^ 2 = 1 → E ≤ energy T v φ)
    (hgnd' : ∀ φ : ι → ℝ, ∑ i, φ i ^ 2 = 1 → E' ≤ energy T v' φ)
    (hnd : ∀ φ : ι → ℝ, (hamiltonian T v).mulVec φ = E • φ → ∃ c : ℝ, φ = c • ψ) :
    (hamiltonian T v).mulVec ψ' = E • ψ' ∧ (ψ' = ψ ∨ ψ' = -ψ) := by
  have hn : ∑ i, ψ' i ^ 2 = 1 := by simpa only [← hρ] using hψ
  have hH : T.IsHermitian := by simpa [Matrix.IsHermitian] using hT
  obtain ⟨shared, c, hc, h⟩ := Hermitian.hk_first hH (real_ground hψ heig hgnd)
    (real_ground hn heig' hgnd') (by simpa only [Hermitian.density, Real.norm_eq_abs, sq_abs]
      using hρ) hnd
  refine ⟨shared, ?_⟩
  rw [Real.norm_eq_abs] at hc
  rcases eq_or_eq_neg_of_abs_eq (hc.trans (abs_one.symm)) with h' | h' <;> simp [h, h']

theorem hk_first_const (T : Matrix ι ι ℝ) (v v' : ι → ℝ) (ψ : ι → ℝ) (E E' : ℝ)
    (heig : (hamiltonian T v).mulVec ψ = E • ψ)
    (heig' : (hamiltonian T v').mulVec ψ = E' • ψ)
    (hsupp : ∀ i, ψ i ≠ 0) : ∀ i, v i - v' i = E - E' := by
  exact Hermitian.hk_first_const (T := T) (v := v) (v' := v') (E := E) (E' := E') heig heig' hsupp

/-- The diagonal kinetic matrix used in the support counterexample. -/
def diag01 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal (![0, 1] : Fin 2 → ℝ)

/-- A site with zero amplitude can carry different potentials for the same eigenstate. -/
theorem hk_counterexample :
    Matrix.transpose diag01 = diag01 ∧
      (hamiltonian diag01 (fun _ => 0)).mulVec (![1, 0] : Fin 2 → ℝ) =
        (0 : ℝ) • (![1, 0] : Fin 2 → ℝ) ∧
      (hamiltonian diag01 (![0, 5] : Fin 2 → ℝ)).mulVec (![1, 0] : Fin 2 → ℝ) =
        (0 : ℝ) • (![1, 0] : Fin 2 → ℝ) ∧
      ¬∃ c : ℝ, ∀ i, (fun _ => 0 : Fin 2 → ℝ) i - (![0, 5] : Fin 2 → ℝ) i = c := by
  obtain ⟨hD, h, h', hv⟩ := Hermitian.hk_counterexample ℝ
  change diag01.IsHermitian at hD
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at hD
  exact ⟨hD, h.2.1, h'.2.1, hv⟩

theorem hk_second (T : Matrix ι ι ℝ) (v : ι → ℝ) (ψ : ι → ℝ) (E : ℝ)
    (hT : Matrix.transpose T = T) (hψ : ∑ i, ψ i ^ 2 = 1)
    (heig : (hamiltonian T v).mulVec ψ = E • ψ)
    (hgnd : ∀ φ : ι → ℝ, ∑ i, φ i ^ 2 = 1 → E ≤ energy T v φ)
    (ρ : ι → ℝ) (hρsum : ∑ i, ρ i = 1) (hρne : ∃ φ : ι → ℝ, ∀ i, φ i ^ 2 = ρ i) :
    E ≤ levyLieb T ρ + ∑ i, v i * ρ i ∧
      levyLieb T (fun i => ψ i ^ 2) + ∑ i, v i * ψ i ^ 2 = E := by
  have _ := hT
  have hρ : ∃ φ : ι → ℝ, ∀ i, Hermitian.density φ i = ρ i := by
    simpa only [Hermitian.density, Real.norm_eq_abs, sq_abs] using hρne
  simpa only [Hermitian.levyLieb, Hermitian.density, Real.norm_eq_abs, sq_abs, levyLieb]
    using! Hermitian.hk_second (real_ground hψ heig hgnd) ρ hρsum hρ

theorem twoSiteN1_strictAnti (t : ℝ) (ht : t ≠ 0) : StrictAntiOn (twoSiteN1 t) Set.univ := by
  apply StrictAnti.strictAntiOn
  apply strictAnti_of_deriv_neg
  intro x
  have hp : 0 < x ^ 2 + 4 * t ^ 2 := by positivity
  have hr := Real.sqrt_pos.2 hp
  have hs := Real.sq_sqrt hp.le
  have hd := ((((hasDerivAt_id x).pow 2).add_const (4 * t ^ 2)).sqrt hp.ne')
  have hq := ((hasDerivAt_id x).div hd hr.ne').const_sub 1
  rw [(hq.div_const 2).deriv (f := twoSiteN1 t)]
  norm_num only [Pi.pow_apply, id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one, one_mul]
  apply div_neg_of_neg_of_pos _ (by norm_num)
  apply neg_neg_of_pos
  apply div_pos _ (sq_pos_of_pos hr)
  apply sub_pos.mpr
  field_simp
  nlinarith [sq_pos_of_ne_zero ht]

theorem twoSite_density_injective (t : ℝ) (ht : t ≠ 0) (Δ Δ' : ℝ)
    (h : twoSiteN1 t Δ = twoSiteN1 t Δ') : Δ = Δ' := by
  exact (twoSiteN1_strictAnti t ht).injOn (Set.mem_univ Δ) (Set.mem_univ Δ') h

theorem twoSite_degenerate : ¬ Function.Injective (twoSiteN1 0) := by
  intro hinj
  have h : twoSiteN1 0 1 = twoSiteN1 0 2 := by
    have h4 : Real.sqrt 4 = 2 := (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2 (by norm_num)
    norm_num [twoSiteN1, h4]
  exact (by norm_num : (1 : ℝ) ≠ 2) (hinj h)

theorem twoSiteN1_ground_density (t Δ : ℝ) (ht : 0 < t) :
    ∃ ψ : Fin 2 → ℝ, (∀ i, ψ i * ψ i = if i = 0 then twoSiteN1 t Δ else 1 - twoSiteN1 t Δ) ∧
      ∑ i, ψ i ^ 2 = 1 ∧
      (twoSiteH t (Δ / 2) (-(Δ / 2))).mulVec ψ = (-(Real.sqrt (Δ ^ 2 + 4 * t ^ 2) / 2)) • ψ ∧
      ∀ φ : Fin 2 → ℝ, ∑ i, φ i ^ 2 = 1 →
        -(Real.sqrt (Δ ^ 2 + 4 * t ^ 2) / 2) ≤
          ∑ i, φ i * ((twoSiteH t (Δ / 2) (-(Δ / 2))).mulVec φ) i := by
  let r := Real.sqrt (Δ ^ 2 + 4 * t ^ 2)
  have hr : 0 < r := Real.sqrt_pos.2 (by positivity)
  have hr2 : r ^ 2 = Δ ^ 2 + 4 * t ^ 2 := Real.sq_sqrt (by positivity)
  have habs : |Δ| < r := by
    rw [← abs_of_pos hr]
    exact sq_lt_sq.mp (by nlinarith [sq_pos_of_pos ht])
  obtain ⟨hlo, hhi⟩ := abs_lt.mp habs
  have hplus : 0 < r + Δ := by linarith
  have hminus : 0 < r - Δ := by linarith
  have hprod : (r + Δ) * (r - Δ) = 4 * t ^ 2 := by nlinarith
  let x := Real.sqrt ((r - Δ) / (2 * r))
  let y := -(r + Δ) * x / (2 * t)
  have hx : x ^ 2 = (r - Δ) / (2 * r) := Real.sq_sqrt (by positivity)
  have hy : y ^ 2 = (r + Δ) / (2 * r) := by
    dsimp only [y]
    rw [div_pow, mul_pow, hx]
    field_simp
    nlinarith only [hprod]
  have hd : twoSiteN1 t Δ = (r - Δ) / (2 * r) := by
    change (1 - Δ / r) / 2 = _
    field_simp
  refine ⟨![x, y], ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp [hd, ← sq, hx, hy]
    field_simp
    ring
  · simp [Fin.sum_univ_two, hx, hy]
    field_simp
    ring
  · ext i
    change (twoSiteH t (Δ / 2) (-(Δ / 2))).mulVec ![x, y] i = -(r / 2) * (![x, y] i)
    fin_cases i <;> simp [twoSiteH, Matrix.mulVec, dotProduct, Fin.sum_univ_two, y] <;> field_simp
    · ring
    · linear_combination -x * hr2
  · intro φ hn
    simp only [Fin.sum_univ_two] at hn
    change -(r / 2) ≤ _
    simp [twoSiteH, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    apply (le_of_mul_le_mul_left _ hplus)
    nlinarith only [sq_nonneg ((r + Δ) * φ 0 + 2 * t * φ 1),
      show (r + Δ) * (r - Δ) * φ 1 ^ 2 = 4 * t ^ 2 * φ 1 ^ 2 by rw [hprod],
      show (r + Δ) * r * (φ 0 ^ 2 + φ 1 ^ 2) = (r + Δ) * r by rw [hn, mul_one]]

namespace Hermitian

open Matrix
open scoped ComplexConjugate

/-- Hopping in opposite directions has conjugate amplitudes. -/
def twoSiteKinetic (t : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, t; conj t, 0]

/-- The two-site kinetic matrix is Hermitian for every hopping amplitude. -/
theorem twoSiteKinetic_isHermitian (t : ℂ) : (twoSiteKinetic t).IsHermitian := by
  apply IsHermitian.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [twoSiteKinetic]

/-- First-site occupation as a function of the complex hopping and site energy difference. -/
def twoSiteN1 (t : ℂ) : ℝ → ℝ := HohenbergKohnAndHuckel.twoSiteN1 ‖t‖

/-- For nonzero hopping, increasing the first site energy decreases its occupation. -/
theorem twoSiteN1_strictAnti (t : ℂ) (ht : t ≠ 0) : StrictAntiOn (twoSiteN1 t) Set.univ :=
  HohenbergKohnAndHuckel.twoSiteN1_strictAnti ‖t‖ (norm_ne_zero_iff.mpr ht)

/-- The first-site density determines the site energy difference for fixed nonzero hopping. -/
theorem twoSite_density_injective (t : ℂ) (ht : t ≠ 0) (Δ Δ' : ℝ)
    (h : twoSiteN1 t Δ = twoSiteN1 t Δ') : Δ = Δ' :=
  (twoSiteN1_strictAnti t ht).injOn (Set.mem_univ Δ) (Set.mem_univ Δ') h

/-- At zero hopping, distinct energy differences can produce the same occupation. -/
theorem twoSite_degenerate : ¬ Function.Injective (twoSiteN1 0) := by
  simpa only [twoSiteN1, norm_zero] using HohenbergKohnAndHuckel.twoSite_degenerate

/-- Real hopping of magnitude `‖t‖` with opposite real signs bounds the energy from below. -/
private theorem twoSite_lower (t : ℂ) (Δ : ℝ) (φ : Fin 2 → ℂ) :
    let y := ![‖φ 0‖, -‖φ 1‖]
    ∑ i, y i * ((twoSiteH ‖t‖ (Δ / 2) (-(Δ / 2))).mulVec y) i ≤
      energy (twoSiteKinetic t) ![Δ / 2, -(Δ / 2)] φ := by
  intro y
  have cross (x a z : ℂ) : -(‖x‖ * (‖a‖ * ‖z‖)) ≤ (conj x * (a * z)).re := by
    simpa only [norm_mul, Complex.norm_conj] using
      (abs_le.mp (Complex.abs_re_le_norm (conj x * (a * z)))).1
  have h₀ := cross (φ 0) t (φ 1)
  have h₁ := cross (φ 1) (conj t) (φ 0)
  rw [Complex.norm_conj] at h₁
  have kin : expectation (twoSiteKinetic t) φ =
      (conj (φ 0) * (t * φ 1)).re + (conj (φ 1) * (conj t * φ 0)).re := by
    simp only [expectation, dotProduct, Fin.sum_univ_two, Pi.star_apply, mulVec, twoSiteKinetic,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.of_apply, zero_mul, zero_add, add_zero,
      map_add, RCLike.re_to_complex, Complex.star_def]
  rw [energy_split, kin]
  simp only [y, Fin.sum_univ_two, twoSiteH, mulVec, dotProduct, density,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.of_apply]
  linarith only [h₀, h₁]

/-- A phase rotation of the first amplitude gives a ground state for complex hopping.
The variational inequality holds for all normalized complex trial states. -/
theorem twoSiteN1_ground_density (t : ℂ) (Δ : ℝ) (ht : t ≠ 0) :
    ∃ ψ : Fin 2 → ℂ, (∀ i, density ψ i = if i = 0 then twoSiteN1 t Δ else 1 - twoSiteN1 t Δ) ∧
      IsGroundState (twoSiteKinetic t) ![Δ / 2, -(Δ / 2)] ψ
        (-(Real.sqrt (Δ ^ 2 + 4 * ‖t‖ ^ 2) / 2)) := by
  have hp := norm_pos_iff.mpr ht
  obtain ⟨x, hd, hn, he, hg⟩ :=
    HohenbergKohnAndHuckel.twoSiteN1_ground_density ‖t‖ Δ hp
  let u := t / (‖t‖ : ℂ)
  have hu : ‖u‖ = 1 := by
    dsimp only [u]
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hp, div_self hp.ne']
  have hut : u * (‖t‖ : ℂ) = t := div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hp.ne')
  have hct : conj t * u = (‖t‖ : ℂ) := by
    dsimp only [u]
    rw [← mul_div_assoc, Complex.conj_mul', sq, mul_div_cancel_right₀ _
      (Complex.ofReal_ne_zero.mpr hp.ne')]
  let ψ : Fin 2 → ℂ := ![u * (x 0 : ℂ), (x 1 : ℂ)]
  have hψ (i : Fin 2) : density ψ i = x i ^ 2 := by
    fin_cases i <;> simp [density, ψ, hu, Real.norm_eq_abs]
  refine ⟨ψ, ?_, ?_, ?_, ?_⟩
  · intro i
    rw [hψ, sq]
    exact hd i
  · simpa only [hψ] using hn
  · let E := -(Real.sqrt (Δ ^ 2 + 4 * ‖t‖ ^ 2) / 2)
    have h₀ : (Δ / 2) * x 0 + ‖t‖ * x 1 = E * x 0 := by
      simpa [twoSiteH, mulVec, dotProduct, Fin.sum_univ_two, E] using congrFun he 0
    have h₁ : ‖t‖ * x 0 + -(Δ / 2) * x 1 = E * x 1 := by
      simpa [twoSiteH, mulVec, dotProduct, Fin.sum_univ_two, E] using congrFun he 1
    have a := congrArg Complex.ofReal h₀
    have b := congrArg Complex.ofReal h₁
    push_cast at a b
    change _ = (E : ℂ) • ψ
    funext i
    rw [hamiltonian, add_mulVec, Pi.add_apply, mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
    fin_cases i <;> simp [ψ, twoSiteKinetic, mulVec, dotProduct, Fin.sum_univ_two]
    · linear_combination u * a - (x 1 : ℂ) * hut
    · linear_combination b + (x 0 : ℂ) * hct
  · intro φ hφ
    apply le_trans _ (twoSite_lower t Δ φ)
    apply hg
    simpa [density, Fin.sum_univ_two] using hφ

/-- Every normalized ground state has the stated first-site occupation.
Nonzero hopping makes the second amplitude a function of the first. -/
theorem twoSiteN1_eq_of_ground {t : ℂ} {Δ E : ℝ} {ψ : Fin 2 → ℂ} (ht : t ≠ 0)
    (hψ : IsGroundState (twoSiteKinetic t) ![Δ / 2, -(Δ / 2)] ψ E) :
    density ψ 0 = twoSiteN1 t Δ := by
  obtain ⟨x, hd, hx⟩ := twoSiteN1_ground_density t Δ ht
  let v := ![Δ / 2, -(Δ / 2)]
  let H := hamiltonian (twoSiteKinetic t) v
  have hE : E = -(Real.sqrt (Δ ^ 2 + 4 * ‖t‖ ^ 2) / 2) :=
    le_antisymm ((hψ.2.2 x hx.1).trans_eq (eigen_energy _ _ _ _ hx.1 hx.2.1))
      ((hx.2.2 ψ hψ.1).trans_eq (eigen_energy _ _ _ _ hψ.1 hψ.2.1))
  have row (y : Fin 2 → ℂ) (hy : H *ᵥ y = (E : ℂ) • y) :
      t * y 1 = ((E : ℂ) - (v 0 : ℂ)) * y 0 := by
    have h := congrFun hy 0
    simp only [H, hamiltonian, add_mulVec, Pi.add_apply, mulVec_diagonal] at h
    simp [twoSiteKinetic, mulVec, dotProduct, Fin.sum_univ_two] at h
    rw [sub_mul]
    exact eq_sub_of_add_eq h
  have hrow := row x (by rw [hE]; exact hx.2.1)
  have hx₀ : x 0 ≠ 0 := by
    intro hz
    have hz' : x 1 = 0 := (mul_eq_zero.mp (by simpa [hz] using hrow)).resolve_left ht
    have := hx.1
    simp [Fin.sum_univ_two, density, hz, hz'] at this
  let c := ψ 0 / x 0
  have hc : ψ = c • x := by
    have h₀ : ψ 0 = c * x 0 := (div_mul_cancel₀ _ hx₀).symm
    funext i
    fin_cases i
    · exact h₀
    · change ψ 1 = c * x 1
      apply mul_left_cancel₀ ht
      rw [row ψ hψ.2.1, h₀, mul_left_comm t, hrow, mul_left_comm]
  have hn := hψ.1
  rw [hc, mass_smul, hx.1, mul_one] at hn
  rw [hc, density, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, hn, one_mul]
  simpa [density] using hd 0

end Hermitian

/-- Nearest-neighbor adjacency on a ring of `N` sites. -/
def cycAdj (N : ℕ) (i j : Fin N) : Prop :=
  (i.val + 1) % N = j.val ∨ (j.val + 1) % N = i.val

/-- The Hückel Hamiltonian on a ring. -/
def hueckelRing (N : ℕ) (α β : ℝ) : Matrix (Fin N) (Fin N) ℝ := by
  classical
  exact Matrix.of fun i j => if i = j then α else if cycAdj N i j then β else 0

/-- Energy of the `k`th Hückel mode on a ring. -/
def hueckelEnergy (N : ℕ) (α β : ℝ) (k : ℕ) : ℝ :=
  α + 2 * β * Real.cos (2 * Real.pi * k / N)

/-- Real cosine coefficient of the `k`th mode on a ring. -/
def hueckelCoeff (N k : ℕ) (i : Fin N) : ℝ :=
  Real.cos (2 * Real.pi * k * i.val / N)

private def nextSite {N : ℕ} (i : Fin N) : Fin N :=
  ⟨if i.val + 1 < N then i.val + 1 else 0, by split <;> omega⟩

private def prevSite {N : ℕ} (i : Fin N) : Fin N :=
  ⟨if i.val = 0 then N - 1 else i.val - 1, by split <;> omega⟩

private theorem nextSite_val {N : ℕ} (i : Fin N) :
    (i.val + 1) % N = (nextSite i).val := by
  unfold nextSite
  split
  · exact Nat.mod_eq_of_lt ‹_›
  · change (i.val + 1) % N = 0
    rw [show i.val + 1 = N by omega, Nat.mod_self]

private theorem cycle_neighbors {N : ℕ} (i j : Fin N) :
    cycAdj N i j ↔ nextSite i = j ∨ prevSite i = j := by
  simp only [cycAdj, nextSite_val, Fin.ext_iff, nextSite, prevSite]
  split_ifs <;> omega

private theorem ring_action {N : ℕ} (hN : 3 ≤ N) (α β : ℝ) (i : Fin N) (u : Fin N → ℝ) :
    (hueckelRing N α β).mulVec u i =
      α * u i + β * u (nextSite i) + β * u (prevSite i) := by
  classical
  have dist : i ≠ nextSite i ∧ i ≠ prevSite i ∧ nextSite i ≠ prevSite i := by
    simp only [ne_eq, Fin.ext_iff, nextSite, prevSite]
    split_ifs <;> omega
  have row (j : Fin N) : hueckelRing N α β i j * u j =
      ((if i = j then α * u j else 0) + (if nextSite i = j then β * u j else 0) +
        (if prevSite i = j then β * u j else 0)) := by
    simp only [hueckelRing, Matrix.of_apply, cycle_neighbors]
    split_ifs <;> simp_all
  simp [Matrix.mulVec, dotProduct, row, Finset.sum_add_distrib]

theorem hueckel_eigen (N : ℕ) (hN : 3 ≤ N) (α β : ℝ) (k : ℕ) (hk : k ≤ N) :
    (hueckelRing N α β).mulVec (fun i => hueckelCoeff N k i) =
      fun i => hueckelEnergy N α β k * hueckelCoeff N k i := by
  -- The cyclic recurrence holds for every integer mode.
  have _ := hk
  funext i
  let θ := 2 * Real.pi * k / N
  have hpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have period : θ * N = k * (2 * Real.pi) := by dsimp [θ]; field_simp
  have coeff (j : Fin N) : hueckelCoeff N k j = Real.cos (θ * j.val) := by
    unfold hueckelCoeff θ
    congr 1
    ring
  have right : hueckelCoeff N k (nextSite i) = Real.cos (θ * i.val + θ) := by
    rw [coeff]
    change Real.cos (θ * ((if i.val + 1 < N then i.val + 1 else 0 : ℕ) : ℝ)) = _
    split_ifs with hi
    · push_cast
      ring_nf
    · have hend : (i.val : ℝ) + 1 = N := by exact_mod_cast (show i.val + 1 = N by omega)
      rw [← mul_add_one, hend, period, Real.cos_nat_mul_two_pi]
      simp
  have left : hueckelCoeff N k (prevSite i) = Real.cos (θ * i.val - θ) := by
    rw [coeff]
    change Real.cos (θ * ((if i.val = 0 then N - 1 else i.val - 1 : ℕ) : ℝ)) = _
    split_ifs with hi
    · rw [Nat.cast_sub (by omega), Nat.cast_one, mul_sub, period, mul_one,
        Real.cos_nat_mul_two_pi_sub, hi]
      simp
    · rw [Nat.cast_sub (by omega), Nat.cast_one, mul_sub, mul_one]
  rw [ring_action hN, right, left, coeff]
  change _ = (α + 2 * β * Real.cos θ) * Real.cos (θ * i.val)
  rw [Real.cos_add, Real.cos_sub]
  ring

theorem hueckelCoeff_zero (N k : ℕ) (hN : 0 < N) : hueckelCoeff N k ⟨0, hN⟩ = 1 := by
  simp [hueckelCoeff]

theorem hueckel_pairing (N : ℕ) (hN : 1 ≤ N) (α β : ℝ) (k : ℕ) (hk : k ≤ N) :
    hueckelEnergy N α β k = hueckelEnergy N α β (N - k) := by
  have hp : (0 : ℝ) < N := by exact_mod_cast hN
  unfold hueckelEnergy
  rw [Nat.cast_sub hk, show 2 * Real.pi * ((N : ℝ) - k) / N =
    2 * Real.pi - 2 * Real.pi * k / N by field_simp, Real.cos_two_pi_sub]

theorem hueckel_cos_sum_zero (N : ℕ) (hN : 2 ≤ N) :
    ∑ k : Fin N, Real.cos (2 * Real.pi * k.val / N) = 0 := by
  have h := (Complex.isPrimitiveRoot_exp N (by omega)).geom_sum_eq_zero hN
  have hre := congrArg Complex.re h
  rw [Complex.re_sum] at hre
  rw [Fin.sum_univ_eq_sum_range (fun j => Real.cos (2 * Real.pi * j / N))]
  convert hre using 1
  apply Finset.sum_congr rfl
  intro j _
  rw [← Complex.exp_nat_mul, ← Complex.exp_ofReal_mul_I_re]
  congr 2
  push_cast
  ring

theorem hueckel_trace (N : ℕ) (hN : 3 ≤ N) (α β : ℝ) :
    ∑ k : Fin N, hueckelEnergy N α β k.val = N * α := by
  simp [hueckelEnergy, Finset.sum_add_distrib, ← Finset.mul_sum,
    hueckel_cos_sum_zero N (by omega)]

theorem hueckelEnergy_not_const (N : ℕ) (hN : 2 ≤ N) (β : ℝ) (hβ : β ≠ 0) :
    ∃ k l : ℕ, hueckelEnergy N 0 β k ≠ hueckelEnergy N 0 β l := by
  refine ⟨0, 1, ?_⟩
  have hp : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hpos : 0 < 2 * Real.pi / N := by positivity
  have hlt : 2 * Real.pi / N < 2 * Real.pi := by
    apply (div_lt_iff₀ (by positivity : (0 : ℝ) < N)).2
    nlinarith [Real.pi_pos, mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hp)]
  have hcos : Real.cos (2 * Real.pi / N) ≠ 1 := fun h =>
    hpos.ne' ((Real.cos_eq_one_iff_of_lt_of_lt (by linarith [Real.pi_pos]) hlt).mp h)
  intro he
  simp only [hueckelEnergy, Nat.cast_zero, Nat.cast_one, mul_zero, zero_div, Real.cos_zero,
    mul_one, zero_add] at he
  apply hcos
  apply mul_left_cancel₀ (show 2 * β ≠ 0 by positivity)
  linarith

theorem hueckel_totalPiEnergy (N : ℕ) (α β : ℝ) (S : Finset (Fin N)) :
    ∑ k ∈ S, 2 * hueckelEnergy N α β k.val =
      2 * (S.card : ℝ) * α + 4 * β * ∑ k ∈ S, Real.cos (2 * Real.pi * k.val / N) := by
  simp only [hueckelEnergy, mul_add, Finset.sum_add_distrib, ← mul_assoc,
    ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
  ring

/-- The tridiagonal Hückel Hamiltonian of an open conjugated chain. -/
def openChainH (N : ℕ) (α β : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j => if i = j then α else if i.val + 1 = j.val ∨ j.val + 1 = i.val then β else 0

/-- Open-chain sine coefficients for sites `0, …, N - 1` and modes `1, …, N`. -/
def openCoeff (N k : ℕ) (i : Fin N) : ℝ :=
  Real.sin (Real.pi * (k : ℝ) * ((i.val : ℝ) + 1) / ((N : ℝ) + 1))

/-- Open-chain orbital energy. -/
def openEnergy (N : ℕ) (α β : ℝ) (k : ℕ) : ℝ :=
  α + 2 * β * Real.cos (Real.pi * k / ((N : ℝ) + 1))

theorem openChain_eigen (N : ℕ) (hN : 1 ≤ N) (α β : ℝ) (k : ℕ) (hk : 1 ≤ k) (hkN : k ≤ N) :
    (openChainH N α β).mulVec (fun i => openCoeff N k i) =
      fun i => openEnergy N α β k * openCoeff N k i := by
  classical
  -- The zero boundary values also hold outside the physical mode range.
  have _ := And.intro hN (And.intro hk hkN)
  funext i
  let θ := Real.pi * k / ((N : ℝ) + 1)
  let u (j : ℕ) := Real.sin (θ * (j + 1))
  have coeff (j : Fin N) : openCoeff N k j = u j.val := by
    unfold openCoeff u θ
    congr 1
    ring
  have rightEnd : u N = 0 := by
    unfold u θ
    rw [div_mul_cancel₀ _ (by positivity), mul_comm, Real.sin_nat_mul_pi]
  let left := Real.sin (θ * i.val)
  have row (j : Fin N) : openChainH N α β i j * u j.val =
      (if i.val = j.val then α * u i.val else 0) +
      (if i.val + 1 = j.val then β * u (i.val + 1) else 0) +
      (if i.val ≠ 0 ∧ i.val - 1 = j.val then β * left else 0) := by
    simp only [openChainH, Matrix.of_apply, Fin.ext_iff]
    split_ifs <;> first | omega | simp_all
    have hj : (j.val : ℝ) + 1 = i.val := by exact_mod_cast (show j.val + 1 = i.val by omega)
    simp [u, left, hj]
  have action : (openChainH N α β).mulVec (fun j => openCoeff N k j) i =
      α * u i.val + β * u (i.val + 1) + β * left := by
    simp only [Matrix.mulVec, dotProduct, coeff, row, Finset.sum_add_distrib]
    have pick (m : ℕ) (b : ℝ) : (∑ j : Fin N, if m = j.val then b else 0) =
        if m < N then b else 0 := by
      rw [Fin.sum_univ_eq_sum_range (fun j => if m = j then b else 0)]
      simp
    rw [pick, pick, ite_eq_left i.isLt]
    have rightTerm : (if i.val + 1 < N then β * u (i.val + 1) else 0) =
        β * u (i.val + 1) := by
      split_ifs with h
      · rfl
      · simp [show i.val + 1 = N by omega, rightEnd]
    rw [rightTerm]
    by_cases hi : i.val = 0
    · simp [hi, left]
    · simp [hi, pick, show i.val - 1 < N by omega]
  rw [action, coeff]
  let a := θ * ((i.val : ℝ) + 1)
  have hl : left = Real.sin (a - θ) := by unfold left a; congr 1; ring
  have hr : u (i.val + 1) = Real.sin (a + θ) := by unfold u a; push_cast; congr 1; ring
  rw [hl, hr, Real.sin_add, Real.sin_sub]
  change _ = (α + 2 * β * Real.cos θ) * Real.sin a
  change α * Real.sin a + _ + _ = _
  ring

end FormalChem.QuantumChemistry.HohenbergKohnAndHuckel
