import Chemlib.SpectroscopyAndPhotochemistry.FranckCondon
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Kasha exciton coupling in a molecular dimer

The one-excitation site basis gives a real symmetric two-level Hamiltonian.
Its eigenvector coefficients act on the two monomer transition dipoles in
Euclidean three-space. Band strengths are squared dipole norms, before any
transition-frequency weighting. The slip angle is measured from the separation
axis; folding it to the acute quadrant gives a unique magic angle.

Reference: M. Kasha, *Energy Transfer Mechanisms and the Molecular Exciton Model
for Molecular Aggregates*, Radiation Research 20 (1963), 55–70.
-/

namespace FormalChem.SpectroscopyAndPhotochemistry.ExcitonCoupling

open Matrix Real InnerProductGeometry MeasureTheory Chemlib.SpectroscopyAndPhotochemistry
open scoped Matrix InnerProductSpace ComplexConjugate

noncomputable section

abbrev Dipole := EuclideanSpace ℝ (Fin 3)

def hamiltonian (E₁ E₂ J : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![E₁, J; J, E₂]

private def c : ℝ := (√2)⁻¹

private theorem c_sq : c ^ 2 = 1 / 2 := by
  norm_num [c, inv_pow, Real.sq_sqrt]

/-- Symmetric and antisymmetric one-excitation states in the site basis. -/
def plusState : Fin 2 → ℝ := ![c, c]

def minusState : Fin 2 → ℝ := ![c, -c]

theorem homodimer_eigenstates (E J : ℝ) :
    (hamiltonian E E J) *ᵥ plusState = (E + J) • plusState ∧
    (hamiltonian E E J) *ᵥ minusState = (E - J) • minusState := by
  constructor <;> funext i <;> fin_cases i <;>
    simp [hamiltonian, plusState, minusState, mulVec, dotProduct, Fin.sum_univ_two] <;> ring

theorem exciton_orthonormal :
    plusState ⬝ᵥ plusState = 1 ∧ minusState ⬝ᵥ minusState = 1 ∧
    plusState ⬝ᵥ minusState = 0 := by
  simp [dotProduct, Fin.sum_univ_two, plusState, minusState]
  nlinarith [c_sq]

theorem davydov_splitting (E J : ℝ) : |(E + J) - (E - J)| = 2 * |J| := by
  rw [show E + J - (E - J) = 2 * J by ring, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]

def gap (E₁ E₂ J : ℝ) : ℝ := √((E₁ - E₂) ^ 2 + 4 * J ^ 2)

private theorem gap_sq (E₁ E₂ J : ℝ) :
    gap E₁ E₂ J ^ 2 = (E₁ - E₂) ^ 2 + 4 * J ^ 2 := Real.sq_sqrt (by positivity)

theorem heterodimer_spectrum (E₁ E₂ J x : ℝ) :
    x ∈ spectrum ℝ (hamiltonian E₁ E₂ J) ↔
      x = (E₁ + E₂ + gap E₁ E₂ J) / 2 ∨ x = (E₁ + E₂ - gap E₁ E₂ J) / 2 := by
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot, Matrix.eval_charpoly,
    Matrix.det_fin_two]
  simp [hamiltonian, Matrix.scalar_apply]
  have hf : (x - E₁) * (x - E₂) - J * J =
      (x - (E₁ + E₂ + gap E₁ E₂ J) / 2) * (x - (E₁ + E₂ - gap E₁ E₂ J) / 2) := by
    nlinarith [gap_sq E₁ E₂ J]
  simp [hf, mul_eq_zero, sub_eq_zero]

theorem heterodimer_splitting (E₁ E₂ J : ℝ) :
    (E₁ + E₂ + gap E₁ E₂ J) / 2 - (E₁ + E₂ - gap E₁ E₂ J) / 2 = gap E₁ E₂ J ∧
      2 * |J| ≤ gap E₁ E₂ J := by
  refine ⟨by ring, ?_⟩
  apply (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt (by positivity), mul_pow, sq_abs]
  nlinarith [sq_nonneg (E₁ - E₂)]

/-- Electronic transition amplitude for arbitrary site coefficients. -/
def transition (a b : Dipole) (v : Fin 2 → ℝ) : Dipole := v 0 • a + v 1 • b

theorem transition_dipoles (a b : Dipole) :
    transition a b plusState = (√2)⁻¹ • (a + b) ∧
    transition a b minusState = (√2)⁻¹ • (a - b) := by
  simp [transition, plusState, minusState, c, smul_add, sub_eq_add_neg]

private theorem normalized_strength (v : Dipole) :
    ‖(√2 : ℝ)⁻¹ • v‖ ^ 2 = (1 / 2 : ℝ) * ‖v‖ ^ 2 := by
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, ← c, c_sq]

theorem dipole_strengths (a b : Dipole) (h : ‖b‖ = ‖a‖) :
    ‖transition a b plusState‖ ^ 2 = ‖a‖ ^ 2 * (1 + cos (angle a b)) ∧
    ‖transition a b minusState‖ ^ 2 = ‖a‖ ^ 2 * (1 - cos (angle a b)) := by
  obtain ⟨hp, hm⟩ := transition_dipoles a b
  rw [hp, hm, normalized_strength, normalized_strength, norm_add_sq_real, norm_sub_sq_real,
    ← cos_angle_mul_norm_mul_norm, h]
  constructor <;> ring

/-- Unweighted electronic dipole strength is conserved under exciton mixing. -/
theorem dipole_strength_sum (a b : Dipole) (h : ‖b‖ = ‖a‖) :
    ‖transition a b plusState‖ ^ 2 + ‖transition a b minusState‖ ^ 2 = 2 * ‖a‖ ^ 2 := by
  rw [(dipole_strengths a b h).1, (dipole_strengths a b h).2]
  ring

theorem parallel_selection (a : Dipole) :
    ‖transition a a plusState‖ ^ 2 = 2 * ‖a‖ ^ 2 ∧ transition a a minusState = 0 := by
  obtain ⟨hp, hm⟩ := transition_dipoles a a
  rw [hp, hm, normalized_strength, norm_add_sq_real, real_inner_self_eq_norm_sq]
  exact ⟨by ring, by simp⟩

def pointCoupling (ε R : ℝ) (a b axis : Dipole) : ℝ :=
  (inner ℝ a b - 3 * inner ℝ a axis * inner ℝ b axis) / (4 * π * ε * R ^ 3)

def couplingScale (ε R : ℝ) (a : Dipole) : ℝ := ‖a‖ ^ 2 / (4 * π * ε * R ^ 3)

private theorem scale_pos {ε R : ℝ} {a : Dipole} (he : 0 < ε) (hr : 0 < R) (ha : a ≠ 0) :
    0 < couplingScale ε R a := by
  unfold couplingScale
  have := norm_pos_iff.mpr ha
  positivity

theorem slip_coupling (ε R : ℝ) (a axis : Dipole) (hu : ‖axis‖ = 1) :
    pointCoupling ε R a a axis =
      couplingScale ε R a * (1 - 3 * cos (angle a axis) ^ 2) := by
  rw [pointCoupling, couplingScale, real_inner_self_eq_norm_sq, ← cos_angle_mul_norm_mul_norm, hu]
  ring

/-- Acute magic angle in radians (about 54.7 degrees). -/
def magicAngle : ℝ := arccos (1 / √3)

private theorem magic_cos : cos magicAngle = 1 / √3 := by
  apply cos_arccos
  · have : 0 < (1 / √3 : ℝ) := by positivity
    linarith
  · rw [div_le_iff₀ (by positivity)]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3]

theorem magic_angle_cos_sq : cos magicAngle ^ 2 = 1 / 3 := by
  rw [magic_cos, div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

/-- In degrees the exact magic angle rounds to 54.7 to one decimal place. -/
theorem magic_angle_degrees :
    54.65 < magicAngle * 180 / π ∧ magicAngle * 180 / π < 54.75 := by
  have hm₀ : 0 ≤ magicAngle := arccos_nonneg _
  have hm₁ : magicAngle ≤ π / 2 := arccos_le_pi_div_two.mpr (by positivity)
  let d := π / 3 - magicAngle
  have hd : d ∈ Set.Icc (-(π / 2)) (π / 2) := by
    dsimp [d]
    constructor <;> linarith [pi_pos]
  have hs := sin_nonneg_of_nonneg_of_le_pi hm₀ (show magicAngle ≤ π by linarith [pi_pos])
  have hs₂ := sin_sq_add_cos_sq magicAngle
  rw [magic_angle_cos_sq] at hs₂
  have hslo : 0.8164 < sin magicAngle := (sq_lt_sq₀ (by norm_num) hs).mp (by linarith)
  have hshi : sin magicAngle < 0.8166 := (sq_lt_sq₀ hs (by norm_num)).mp (by linarith)
  have hsd : sin d = 1 / 2 - sin magicAngle / 2 := by
    rw [show d = π / 3 - magicAngle from rfl, sin_sub, sin_pi_div_three, cos_pi_div_three, magic_cos]
    field_simp
  have hmem (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) : x ∈ Set.Icc (-(π / 2)) (π / 2) :=
    ⟨by linarith [pi_gt_d2], by linarith [pi_gt_d2]⟩
  have hlo : 0.0917 < d := (strictMonoOn_sin.lt_iff_lt (hmem _ (by norm_num) (by norm_num)) hd).mp
    (by linarith [sin_le (x := 0.0917) (by norm_num)])
  have hhi : d < 0.092 := (strictMonoOn_sin.lt_iff_lt hd (hmem _ (by norm_num) (by norm_num))).mp
    (by linarith [sin_ge_sub_cube (x := 0.092) (by norm_num)])
  dsimp [d] at hlo hhi
  rw [lt_div_iff₀ pi_pos, div_lt_iff₀ pi_pos]
  constructor <;> linarith [pi_gt_d4, pi_lt_d4]

theorem zero_coupling_iff {ε R : ℝ} (he : 0 < ε) (hr : 0 < R) {a axis : Dipole}
    (ha : a ≠ 0) (hu : ‖axis‖ = 1) :
    pointCoupling ε R a a axis = 0 ↔ cos (angle a axis) ^ 2 = 1 / 3 := by
  rw [slip_coupling ε R a axis hu, mul_eq_zero]
  have hk := (scale_pos he hr ha).ne'
  simp only [hk, false_or]
  constructor <;> intro h <;> linarith

/-- Sign classification on the physical acute slip-angle interval. -/
theorem slip_selection {ε R : ℝ} (he : 0 < ε) (hr : 0 < R) {a axis : Dipole}
    (ha : a ≠ 0) (hu : ‖axis‖ = 1) (hacute : angle a axis ≤ π / 2) :
    (0 < pointCoupling ε R a a axis ↔ magicAngle < angle a axis) ∧
    (pointCoupling ε R a a axis < 0 ↔ angle a axis < magicAngle) ∧
    (pointCoupling ε R a a axis = 0 ↔ angle a axis = magicAngle) := by
  have hα := angle_nonneg a axis
  have hαπ := angle_le_pi a axis
  have hm : magicAngle ∈ Set.Icc 0 π := ⟨arccos_nonneg _, arccos_le_pi _⟩
  have hc := cos_nonneg_of_mem_Icc (show angle a axis ∈ Set.Icc (-(π / 2)) (π / 2) from
    ⟨by linarith [pi_pos], hacute⟩)
  have hmc : 0 ≤ cos magicAngle := by rw [magic_cos]; positivity
  have hlt := strictAntiOn_cos.lt_iff_gt (a := angle a axis) (b := magicAngle) ⟨hα, hαπ⟩ hm
  have hgt := strictAntiOn_cos.lt_iff_gt (a := magicAngle) (b := angle a axis) hm ⟨hα, hαπ⟩
  have heq := strictAntiOn_cos.injOn.eq_iff (x := angle a axis) (y := magicAngle) ⟨hα, hαπ⟩ hm
  rw [slip_coupling ε R a axis hu]
  have hk := scale_pos he hr ha
  simp only [mul_pos_iff_of_pos_left hk, mul_neg_iff, hk, hk.not_gt, false_and, true_and,
    or_false, mul_eq_zero, hk.ne', false_or]
  rw [← hlt, ← hgt, ← heq, ← sq_lt_sq₀ hc hmc, ← sq_lt_sq₀ hmc hc,
    ← sq_eq_sq₀ hc hmc, magic_angle_cos_sq]
  exact ⟨by constructor <;> intro h <;> linarith,
    by constructor <;> intro h <;> linarith, by constructor <;> intro h <;> linarith⟩

theorem h_aggregate {ε R : ℝ} (he : 0 < ε) (hr : 0 < R) (E : ℝ) {a axis : Dipole}
    (ha : a ≠ 0) (hu : ‖axis‖ = 1) (hface : angle a axis = π / 2) :
    let J := pointCoupling ε R a a axis
    J = couplingScale ε R a ∧ 0 < J ∧ E - J < E ∧ E < E + J ∧
      ‖transition a a plusState‖ ^ 2 = 2 * ‖a‖ ^ 2 ∧ transition a a minusState = 0 := by
  dsimp only
  rw [slip_coupling ε R a axis hu, hface, cos_pi_div_two]
  simpa using And.intro (scale_pos he hr ha) (parallel_selection a)

theorem j_aggregate {ε R : ℝ} (he : 0 < ε) (hr : 0 < R) (E : ℝ) {a axis : Dipole}
    (ha : a ≠ 0) (hu : ‖axis‖ = 1) (hhead : angle a axis = 0) :
    let J := pointCoupling ε R a a axis
    J = -2 * couplingScale ε R a ∧ J < 0 ∧ E + J = E - 2 * couplingScale ε R a ∧
      E + J < E ∧ E < E - J ∧ ‖transition a a plusState‖ ^ 2 = 2 * ‖a‖ ^ 2 ∧
      transition a a minusState = 0 := by
  dsimp only
  rw [slip_coupling ε R a axis hu, hhead, cos_zero]
  have hk := scale_pos he hr ha
  exact ⟨by ring, by linarith, by ring, by linarith, by linarith, parallel_selection a⟩

theorem oblique_selection {a b : Dipole} (ha : a ≠ 0) (h : ‖b‖ = ‖a‖) :
    (0 < ‖transition a b plusState‖ ^ 2 ∧ 0 < ‖transition a b minusState‖ ^ 2) ↔
      0 < angle a b ∧ angle a b < π := by
  obtain ⟨hp, hm⟩ := dipole_strengths a b h
  have hk := sq_pos_of_pos (norm_pos_iff.mpr ha)
  have hθ : angle a b ∈ Set.Icc 0 π := ⟨angle_nonneg _ _, angle_le_pi _ _⟩
  have hl := strictAntiOn_cos.lt_iff_gt hθ (Set.left_mem_Icc.mpr pi_pos.le)
  have hu := strictAntiOn_cos.lt_iff_gt (Set.right_mem_Icc.mpr pi_pos.le) hθ
  rw [cos_zero] at hl
  rw [cos_pi] at hu
  rw [hp, hm, mul_pos_iff_of_pos_left hk, mul_pos_iff_of_pos_left hk, ← hl, ← hu]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

theorem oblique_selection_sine {a b : Dipole} (ha : a ≠ 0) (h : ‖b‖ = ‖a‖) :
    (0 < ‖transition a b plusState‖ ^ 2 ∧ 0 < ‖transition a b minusState‖ ^ 2) ↔
      sin (angle a b) ≠ 0 := by
  rw [oblique_selection ha h]
  constructor
  · exact fun ⟨hl, hu⟩ => (sin_pos_of_pos_of_lt_pi hl hu).ne'
  · intro hs
    exact ⟨lt_of_le_of_ne (angle_nonneg _ _) (fun e => hs (by rw [← e, sin_zero])),
      lt_of_le_of_ne (angle_le_pi _ _) (fun e => hs (by rw [e, sin_pi]))⟩

theorem oblique_intensity_ratio {a b : Dipole} (ha : a ≠ 0) (h : ‖b‖ = ‖a‖)
    (hl : 0 < angle a b) (hu : angle a b < π) :
    ‖transition a b plusState‖ ^ 2 / ‖transition a b minusState‖ ^ 2 =
      cot (angle a b / 2) ^ 2 := by
  obtain ⟨hp, hm⟩ := dipole_strengths a b h
  let t := angle a b / 2
  have ht : 2 * t = angle a b := by dsimp [t]; ring
  have hs : sin t ≠ 0 := (sin_pos_of_pos_of_lt_pi (by dsimp [t]; linarith)
    (by dsimp [t]; linarith [pi_pos])).ne'
  have hp' : 1 + cos (angle a b) = 2 * cos t ^ 2 := by rw [← ht, cos_two_mul]; ring
  have hm' : 1 - cos (angle a b) = 2 * sin t ^ 2 := by
    rw [← ht, cos_two_mul]
    linarith [sin_sq_add_cos_sq t]
  rw [hp, hm, hp', hm', cot_eq_cos_div_sin]
  change _ = (cos t / sin t) ^ 2
  field_simp [hs, (norm_ne_zero_iff.mpr ha)]

/-- Vibronic line strength in the Condon approximation. -/
def vibronicStrength {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (m : Dipole) (f i : H) : ℝ := ‖m‖ ^ 2 * FranckCondon.factor f i

/-- Given the Cartesian matrix elements of the two site excitations, coherently
combine their electronic wavefunctions inside the Condon transition integral.
The polarization sum is the exciton strength times the vibrational overlap. -/
theorem condon_transition_strength {X Q : Type*} [MeasurableSpace X] [MeasurableSpace Q]
    (ρ : Measure X) (ν : Measure Q) [SFinite ρ] [SFinite ν]
    (site : Fin 2 → X → ℂ) (ground : X → ℂ) (dip : Fin 3 → X → ℂ)
    (moment : Fin 2 → Dipole) (v : Fin 2 → ℝ) (f i : Lp ℂ 2 ν)
    (hint : ∀ j k, Integrable (fun x => conj (site j x) * dip k x * ground x) ρ)
    (hsite : ∀ j k, (∫ x, conj (site j x) * dip k x * ground x ∂ρ) = (moment j k : ℂ)) :
    (∑ k : Fin 3, ‖FranckCondon.transitionDipole ρ ν
      (fun x => (v 0 : ℂ) * site 0 x + (v 1 : ℂ) * site 1 x) ground (dip k) f i‖ ^ 2) =
      vibronicStrength (transition (moment 0) (moment 1) v) f i := by
  let line (j : Fin 2) (k : Fin 3) (x : X) := conj (site j x) * dip k x * ground x
  have hel (k : Fin 3) :
      (∫ x, conj ((v 0 : ℂ) * site 0 x + (v 1 : ℂ) * site 1 x) * dip k x * ground x ∂ρ) =
        (transition (moment 0) (moment 1) v k : ℂ) := by
    calc
      _ = ∫ x, (v 0 : ℂ) * line 0 k x + (v 1 : ℂ) * line 1 k x ∂ρ := by
        apply integral_congr_ae
        filter_upwards with x
        simp only [line, map_add, map_mul, Complex.conj_ofReal]
        ring
      _ = _ := by
        rw [integral_add ((hint 0 k).const_mul _) ((hint 1 k).const_mul _),
          integral_const_mul, integral_const_mul]
        simp only [hsite]
        change _ = ((v 0 * moment 0 k + v 1 * moment 1 k : ℝ) : ℂ)
        push_cast
        rfl
  simp only [FranckCondon.condon_probability, hel, Complex.norm_real, Real.norm_eq_abs,
    sq_abs, vibronicStrength, EuclideanSpace.real_norm_sq_eq, Finset.sum_mul]

/-- Summing the two exciton bands over a complete final vibrational basis
recovers the full electronic dipole strength. -/
theorem vibronic_strength_sum {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (basis : HilbertBasis ι ℂ H) (i : H) (hi : ‖i‖ = 1) (a b : Dipole) (h : ‖b‖ = ‖a‖) :
    (∑' j, vibronicStrength (transition a b plusState) (basis j) i) +
    (∑' j, vibronicStrength (transition a b minusState) (basis j) i) = 2 * ‖a‖ ^ 2 := by
  simpa only [vibronicStrength, tsum_mul_left, FranckCondon.factor_sum_rule basis i hi, mul_one]
    using dipole_strength_sum a b h

end
end FormalChem.SpectroscopyAndPhotochemistry.ExcitonCoupling
