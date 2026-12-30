module

public import Chemlib.QuantumChemistry.VariationalPrinciple
public import Mathlib.Tactic.LinearCombination

/-!
# Second-order Møller–Plesset perturbation theory

We use a finite real determinant basis in intermediate normalization. The Fock
operator is diagonal; the reference-to-excited column of the fluctuation
potential is zero outside the doubles (Brillouin and Slater–Condon selection
rules). Each double is counted once, with both spin-orbital pairs increasing.
Orbital energies and Coulomb integrals are input data of a canonical reference.
The Rayleigh–Schrödinger construction below matches the eigenvalue equation
through degree two and makes no assertion of convergence at unit coupling.

For dispersion we consider only the fluctuation interaction between fragments.
Its dipole matrix elements have a specified leading inverse-cube limit. Permanent
electrostatics, induction and exchange are outside this dispersion coefficient.

## MollerPlessetPerturbationModel

Each occupied orbital lies below every virtual orbital (`ordered`), so each
double excitation has a positive gap. The MP2 correction is then nonpositive
and is strictly negative exactly when some double has nonzero coupling.
Simultaneously swapping the occupied and virtual indices preserves the Coulomb
integral (`exchange`), so swapping the occupied indices alone negates the
antisymmetrised integral.

## Physical Scope
- Quantities use the units and types declared by this module.
- Positivity and regularity hypotheses mark its admissible regime.
- Equations follow the stated coordinates and constitutive conventions.
- Results cover the finite or asymptotic regime in their hypotheses.
- Behavior outside those hypotheses is not inferred by these results.
-/

@[expose] public section

namespace FormalChem.ComputationalChemistry.MollerPlessetPerturbation

open scoped BigOperators Topology
open Filter
open Chemlib.QuantumChemistry.VariationalPrinciple (linVar2 secRootMinus secular_two)

noncomputable section

variable {ι κ : Type*}

/-- First-order determinant coefficient in intermediate normalization. -/
def amplitude (gap coupling : ℝ) : ℝ := -coupling / gap

/-- The reference projection of the fluctuation potential on the first-order state. -/
def secondOrder [Fintype ι] (gap coupling : ι → ℝ) : ℝ :=
  ∑ i, coupling i * amplitude (gap i) (coupling i)

/-- In the occupied spin-orbital basis h gives one-electron diagonal elements
and g the antisymmetrised pair interactions. Summing the diagonal Fock elements
counts each electron pair twice; the fluctuation correction removes one copy. -/
theorem firstOrder_hartreeFock [Fintype ι] (h : ι → ℝ) (g : ι → ι → ℝ) :
    (∑ i, (h i + ∑ j, g i j)) + (-(∑ i, ∑ j, g i j) / 2) =
      (∑ i, h i) + (∑ i, ∑ j, g i j) / 2 := by
  rw [Finset.sum_add_distrib]
  ring

/-- The first-order projected Schrödinger equation has a unique solution. -/
theorem firstOrder_amplitude_iff {d v c : ℝ} (hd : d ≠ 0) :
    d * c + v = 0 ↔ c = amplitude d v := by
  rw [amplitude, eq_div_iff hd]
  constructor <;> intro h <;> linarith

private theorem sum_formula [Fintype ι] (d v : ι → ℝ) :
    secondOrder d v = ∑ i, -(v i ^ 2) / d i := by
  unfold secondOrder amplitude
  exact Finset.sum_congr rfl fun i _ => by ring

/-- Elimination of first-order coefficients from the reference projection. -/
theorem secondOrder_energy_formula [Fintype ι] {d v c : ι → ℝ}
    (hd : ∀ i, d i ≠ 0) (hc : ∀ i, d i * c i + v i = 0) :
    (∑ i, v i * c i) = secondOrder d v ∧
      secondOrder d v = ∑ i, -(v i ^ 2) / d i := by
  constructor
  · exact Finset.sum_congr rfl fun i _ => congrArg (v i * ·)
      ((firstOrder_amplitude_iff (hd i)).mp (hc i))
  · exact sum_formula d v

/-- Contraction of one Hamiltonian row with the excited part of a state. -/
def contract [Fintype ι] (row x : ι → ℝ) : ℝ := ∑ i, row i * x i

private theorem contract_quadratic [Fintype ι] (row a b : ι → ℝ) (t : ℝ) :
    contract row (fun i => t * a i + t ^ 2 * b i) =
      t * contract row a + t ^ 2 * contract row b := by
  simp only [contract, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- With reference component fixed at one, both rows of (F+tV−E(t))ψ(t)
have explicit residuals divisible by t³. B is the excited block of V. -/
theorem rayleighSchrodinger_secondOrder [Fintype ι] (e₀ w : ℝ) (d v : ι → ℝ)
    (B : ι → ι → ℝ) (hd : ∀ i, d i ≠ 0) :
    let a := fun i => amplitude (d i) (v i)
    let b := fun i => (w * a i - contract (B i) a) / d i
    let x := fun (t : ℝ) i => t * a i + t ^ 2 * b i
    let e₂ := secondOrder d v
    let E := fun t => e₀ + t * w + t ^ 2 * e₂
    ∀ t : ℝ,
      e₀ + t * (w + contract v (x t)) - E t = t ^ 3 * contract v b ∧
      ∀ i, (e₀ + d i) * x t i + t * (v i + contract (B i) (x t)) - E t * x t i =
        t ^ 3 * (contract (B i) b - w * b i - e₂ * a i - t * e₂ * b i) := by
  intro a b x e₂ E t
  have href : contract v a = e₂ := rfl
  have hx (row : ι → ℝ) := contract_quadratic row a b t
  constructor
  · dsimp only [x, E]
    rw [hx, href]
    ring
  · intro i
    have h₁ : d i * a i + v i = 0 := (firstOrder_amplitude_iff (hd i)).mpr rfl
    have h₂ : b i * d i = w * a i - contract (B i) a :=
      (div_mul_cancel₀ _ (hd i))
    dsimp only [x, E]
    rw [hx]
    linear_combination t * h₁ + t ^ 2 * h₂

/-- An increasing pair of distinct spin orbitals. -/
abbrev OrbitalPair (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}

/-- Pair of occupied and pair of virtual orbital indices. -/
abbrev DoubleExcitation (n m : ℕ) := OrbitalPair n × OrbitalPair m

/-- Real canonical spin-orbital data. Simultaneous electron exchange preserves
the direct integral ⟨ij|ab⟩. The strict occupied–virtual ordering is explicit. -/
structure MollerPlessetPerturbationModel (n m : ℕ) where
  /-- Occupied orbital energies. -/
  occupied : Fin n → ℝ
  /-- Virtual orbital energies. -/
  virtual : Fin m → ℝ
  /-- Two-electron integrals. -/
  integral : Fin n → Fin n → Fin m → Fin m → ℝ
  exchange : ∀ i j a b, integral i j a b = integral j i b a
  ordered : ∀ i a, occupied i < virtual a

variable {n m : ℕ}

/-- Excitation energy gap. -/
def orbitalGap (M : MollerPlessetPerturbationModel n m) (q : DoubleExcitation n m) : ℝ :=
  M.virtual q.2.val.1 + M.virtual q.2.val.2 - M.occupied q.1.val.1 - M.occupied q.1.val.2

/-- Antisymmetrized two-electron integral. -/
def antisymIntegral (M : MollerPlessetPerturbationModel n m) (q : DoubleExcitation n m) : ℝ :=
  M.integral q.1.val.1 q.1.val.2 q.2.val.1 q.2.val.2 -
    M.integral q.1.val.1 q.1.val.2 q.2.val.2 q.2.val.1

/-- Other determinants have zero reference coupling. Summing over increasing
pairs absorbs the factor 1/4 of the unrestricted spin-orbital sum. -/
theorem mp2_orbital_pair_sum [Fintype ι] (M : MollerPlessetPerturbationModel n m) (otherGap : ι
  → ℝ) :
    secondOrder (Sum.elim otherGap (orbitalGap M))
      (Sum.elim (fun _ : ι => 0) (antisymIntegral M)) =
      ∑ q : DoubleExcitation n m, antisymIntegral M q ^ 2 /
        (M.occupied q.1.val.1 + M.occupied q.1.val.2 -
          M.virtual q.2.val.1 - M.virtual q.2.val.2) := by
  rw [sum_formula, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, zero_pow (by decide : 2 ≠ 0), neg_zero, zero_div,
    Finset.sum_const_zero, zero_add]
  apply Finset.sum_congr rfl
  intro q _
  rw [neg_div, ← div_neg, orbitalGap]
  congr 1
  ring

/-- Each MP2 contribution is nonpositive. -/
theorem mp2_term_nonpos {d : ℝ} (hd : 0 < d) (v : ℝ) :
    -(v ^ 2) / d ≤ 0 := div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg v)) hd.le

/-- The second-order energy correction is nonpositive. -/
theorem mp2_energy_nonpos [Fintype ι] {d : ι → ℝ} (hd : ∀ i, 0 < d i) (v : ι → ℝ) :
    secondOrder d v ≤ 0 := by
  rw [sum_formula]
  exact Finset.sum_nonpos fun i _ => mp2_term_nonpos (hd i) (v i)

/-- A nonzero coupling characterizes strict energy lowering. -/
theorem mp2_energy_neg_iff [Fintype ι] {d : ι → ℝ} (hd : ∀ i, 0 < d i) (v : ι → ℝ) :
    secondOrder d v < 0 ↔ ∃ i, v i ≠ 0 := by
  rw [sum_formula, Finset.sum_neg_iff_of_nonpos (fun i _ => mp2_term_nonpos (hd i) (v i))]
  simp only [Finset.mem_univ, true_and]
  apply exists_congr
  intro i
  rw [div_lt_iff₀ (hd i), zero_mul, neg_lt_zero, sq_pos_iff]

/-- Product-basis labels, excluding the reference/reference determinant. -/
def productLabels : ((ι ⊕ κ) ⊕ (ι × κ)) → Option ι × Option κ
  | .inl (.inl i) => (some i, none)
  | .inl (.inr j) => (none, some j)
  | .inr (i, j) => (some i, some j)

/-- Reference column of the identity in an orthonormal fragment basis. -/
def refOverlap {α : Type*} : Option α → ℝ
  | none => 1
  | some _ => 0

/-- The reference column of V_A ⊗ I + I ⊗ V_B in the product basis. -/
def productCoupling (wA wB : ℝ) (vA : ι → ℝ) (vB : κ → ℝ) (q : Option ι × Option κ) : ℝ :=
  q.1.elim wA vA * refOverlap q.2 + refOverlap q.1 * q.2.elim wB vB

/-- Starting from product-basis matrix elements, local excitations retain their
fragment corrections and simultaneous excitations have zero matrix element. -/
theorem mp2_size_additive [Fintype ι] [Fintype κ] (eA eB wA wB : ℝ)
    (dA vA : ι → ℝ) (dB vB : κ → ℝ) :
    (eA + eB) + secondOrder
      (fun q => (productLabels q).1.elim 0 dA + (productLabels q).2.elim 0 dB)
      (fun q => productCoupling wA wB vA vB (productLabels q)) =
      (eA + secondOrder dA vA) + (eB + secondOrder dB vB) := by
  simp [secondOrder, Fintype.sum_sum_type, productLabels, productCoupling, refOverlap]
  ring

/-- Dipole–dipole dispersion coefficient for positive excitation gaps. -/
def dispersionC6 [Fintype ι] (d μ : ι → ℝ) : ℝ := ∑ i, μ i ^ 2 / d i

/-- Inverting a gap reverses the sign. With a positive gap but no transition
matrix element, both the MP2 correction and its dispersion coefficient vanish. -/
theorem gap_and_coupling_counterexamples :
    secondOrder (fun _ : Unit => -1) (fun _ => 1) = 1 ∧
      secondOrder (fun _ : Unit => 1) (fun _ => 0) = 0 ∧
      dispersionC6 (fun _ : Unit => 1) (fun _ => 0) = 0 := by
  norm_num [secondOrder, amplitude, dispersionC6]

private theorem secondOrder_eq_neg_C6 [Fintype ι] (d μ : ι → ℝ) :
    secondOrder d μ = -dispersionC6 d μ := by
  simp [sum_formula, dispersionC6, neg_div, Finset.sum_neg_distrib]

/-- Criterion for a positive dispersion coefficient. -/
theorem dispersionC6_pos_iff [Fintype ι] {d : ι → ℝ} (hd : ∀ i, 0 < d i) (μ : ι → ℝ) :
    0 < dispersionC6 d μ ↔ ∃ i, μ i ≠ 0 := by
  simpa [secondOrder_eq_neg_C6] using mp2_energy_neg_iff hd μ

private theorem inverse_sixth [Fintype ι] (d μ : ι → ℝ) (R : ℝ) :
    secondOrder d (fun i => μ i / R ^ 3) = -dispersionC6 d μ / R ^ 6 := by
  rw [sum_formula, dispersionC6, ← Finset.sum_neg_distrib, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  rw [div_pow]
  ring

/-- The dipole tensor contracted with two fragment transition dipoles. -/
def dipoleElement (T : Fin 3 → Fin 3 → ℝ) (u v : Fin 3 → ℝ) : ℝ :=
  ∑ i, ∑ j, T i j * u i * v j

/-- For fragments without permanent dipoles, the product reference expectation
of the dipole interaction vanishes. Only simultaneous excitations contribute,
with energy denominator d_A+d_B and dipole coupling proportional to R⁻³. -/
theorem dispersion_dipole_energy [Fintype ι] [Fintype κ]
    (T : Fin 3 → Fin 3 → ℝ) (u : Option ι → Fin 3 → ℝ) (v : Option κ → Fin 3 → ℝ)
    (hu : u none = 0) (hv : v none = 0) (dA : ι → ℝ) (dB : κ → ℝ) {R : ℝ} (_hR : 0 < R) :
    let interaction := fun q : Option ι × Option κ => dipoleElement T (u q.1) (v q.2) / R ^ 3
    interaction (none, none) = 0 ∧
      secondOrder (fun q => (productLabels q).1.elim 0 dA + (productLabels q).2.elim 0 dB)
        (fun q => interaction (productLabels q)) =
        -dispersionC6 (fun q : ι × κ => dA q.1 + dB q.2)
          (fun q => dipoleElement T (u (some q.1)) (v (some q.2))) / R ^ 6 := by
  intro interaction
  constructor
  · simp [interaction, hu, dipoleElement]
  · rw [← inverse_sixth]
    simp [secondOrder, Fintype.sum_sum_type, productLabels, interaction, hu, hv, dipoleElement]

/-- Higher multipoles may contribute to each coupling: only the limit of R³V
is prescribed. The conclusion is the leading attraction when C₆ is positive. -/
theorem dispersion_asymptotic [Fintype ι] (d μ : ι → ℝ) (v : ℝ → ι → ℝ)
    (hv : ∀ i, Tendsto (fun R : ℝ => R ^ 3 * v R i) atTop (𝓝 (μ i))) :
    Tendsto (fun R : ℝ => R ^ 6 * secondOrder d (v R)) atTop (𝓝 (-dispersionC6 d μ)) := by
  rw [dispersionC6, ← Finset.sum_neg_distrib]
  apply Filter.Tendsto.congr (f₁ := fun R : ℝ => ∑ i, -((R ^ 3 * v R i) ^ 2 / d i))
  · intro R
    rw [sum_formula, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  · exact tendsto_finsetSum _ fun i _ => (((hv i).pow 2).div_const (d i)).neg

/-- A closed-shell spin pair and a virtual spin pair. Their unique double
excitation has gap 3 and antisymmetrised coupling 2. -/
theorem model_exists :
    ∃ (M : MollerPlessetPerturbationModel 2 2) (q : DoubleExcitation 2 2),
      orbitalGap M q = 3 ∧ antisymIntegral M q = 2 ∧
      secondOrder (orbitalGap M) (antisymIntegral M) = -(4/3 : ℝ) := by
  let M : MollerPlessetPerturbationModel 2 2 :=
    { occupied := fun _ => 0, virtual := fun _ => 3/2
      integral := fun i j a b => if i = a ∧ j = b then 2 else 0
      exchange := fun i j a b => by simp [and_comm]
      ordered := fun _ _ => by norm_num }
  let p : OrbitalPair 2 := ⟨(0, 1), by decide⟩
  have gap : orbitalGap M (p, p) = 3 := by norm_num [orbitalGap, M]
  have coupling : antisymIntegral M (p, p) = 2 := by norm_num [antisymIntegral, M, p]
  have uniquePair : ∀ q : DoubleExcitation 2 2, q = (p, p) := by decide
  refine ⟨M, (p, p), gap, coupling, ?_⟩
  rw [sum_formula, Finset.sum_eq_single (p, p), gap, coupling]
  · norm_num
  · intro q _ hq
    exact (hq (uniquePair q)).elim
  · simp

/-- The two-state truncated Hamiltonian has diagonal (0,3) and off-diagonal 2t.
At unit coupling its exact ground-state energy is −1, the attained minimum over
all normalized complex states in this two-state space. Its MP2 energy is −4/3. -/
theorem mp2_nonvariational :
    ∃ (M : MollerPlessetPerturbationModel 2 2) (q : DoubleExcitation 2 2),
      secondOrder (orbitalGap M) (antisymIntegral M) = -(4/3 : ℝ) ∧
      secondOrder (orbitalGap M) (antisymIntegral M) < -1 ∧
      (∃ s t : ℂ, ‖s‖ ^ 2 + ‖t‖ ^ 2 = 1 ∧
        linVar2 0 (orbitalGap M q) (antisymIntegral M q) s t = -1 ∧
        ∀ x y : ℂ, ‖x‖ ^ 2 + ‖y‖ ^ 2 = 1 →
          -1 ≤ linVar2 0 (orbitalGap M q) (antisymIntegral M q) x y) := by
  obtain ⟨M, q, hd, hv, he⟩ := model_exists
  refine ⟨M, q, he, by rw [he]; norm_num, ?_⟩
  have hroot : secRootMinus 0 3 2 = -1 := by
    unfold secRootMinus
    rw [show ‖(2 : ℂ)‖ = 2 by norm_num,
      show (((0 : ℝ) - 3) / 2) ^ 2 + 2 ^ 2 = (5 / 2 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
    norm_num
  rw [hd, hv]
  simpa only [hroot, Complex.ofReal_ofNat] using (secular_two 0 3 2).2

/-- Energy signs and excitation gaps under the orbital assumptions. -/
theorem MollerPlessetPerturbationModel_bridge (M : MollerPlessetPerturbationModel n m) :
    (∀ q, 0 < orbitalGap M q) ∧ secondOrder (orbitalGap M) (antisymIntegral M) ≤ 0 ∧
      (secondOrder (orbitalGap M) (antisymIntegral M) < 0 ↔ ∃ q, antisymIntegral M q ≠ 0) ∧
      (∀ i j a b, M.integral j i a b - M.integral j i b a =
        -(M.integral i j a b - M.integral i j b a)) := by
  have hd (q : DoubleExcitation n m) : 0 < orbitalGap M q := by
    unfold orbitalGap
    linarith [M.ordered q.1.val.1 q.2.val.1, M.ordered q.1.val.2 q.2.val.2]
  refine ⟨hd, mp2_energy_nonpos hd _, mp2_energy_neg_iff hd _, ?_⟩
  intro i j a b
  rw [M.exchange j i a b, M.exchange j i b a, neg_sub]

end

end FormalChem.ComputationalChemistry.MollerPlessetPerturbation
