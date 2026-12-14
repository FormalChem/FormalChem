import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import Chemlib.SpectroscopyAndPhotochemistry.VibrationalNormalModes

/-!
# Franck-Condon factors, vertical transitions and harmonic turning-point bounds

We integrate separated Born-Oppenheimer states against an electronic dipole;
`condon_factorization` requires explicit integrability of the electronic
transition-dipole integrand (together with `L²` nuclear wavefunctions), while
`condon_probability` records the unconditional totalized Bochner norm-squared
identity whose physical probability interpretation pairs with that integrability
hypothesis. For
two equal-frequency harmonic wells we use the number basis of the final well.
In this representation the initial vacuum is killed by the translated lowering
operator. Solving its coefficient recurrence and normalizing in ℓ² determines
the line strengths. The vertical energy is measured from the final potential
minimum. The turning point of a discrete eigenlevel includes its zero-point
energy; the geometric theorems establish classical turning-radius bounds near
the discrete intensity mode rather than mapping initial position probability
density to a continuum spectral envelope.

References: Atkins and Friedman, *Molecular Quantum Mechanics*, 5th ed. (2011),
Ch. 11; Herzberg, *Molecular Spectra and Molecular Structure I*, 2nd ed., Ch. IV.
-/

namespace FormalChem.SpectroscopyAndPhotochemistry.FranckCondon

open MeasureTheory
open scoped InnerProductSpace ComplexConjugate

noncomputable section

/-- Squared overlap of a final vibrational state with an initial state. -/
def factor {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (f i : H) : ℝ :=
  ‖inner ℂ f i‖ ^ 2

section Condon

variable {R Q : Type*} [MeasurableSpace R] [MeasurableSpace Q]
  (ρ : Measure R) (ν : Measure Q) [SFinite ρ] [SFinite ν]
  (φf φi μ : R → ℂ) (χf χi : Lp ℂ 2 ν)

/-- Matrix element of the electronic multiplication operator on separated states. -/
def transitionDipole : ℂ :=
  ∫ z, conj (φf z.1 * χf z.2) * μ z.1 * (φi z.1 * χi z.2) ∂ρ.prod ν

omit [SFinite ρ] [SFinite ν] in
private theorem transitionDipole_separated :
    transitionDipole ρ ν φf φi μ χf χi =
      ∫ z, (conj (φf z.1) * μ z.1 * φi z.1) * inner ℂ (χf z.2) (χi z.2) ∂ρ.prod ν := by
  apply integral_congr_ae
  filter_upwards with z
  simp only [map_mul, RCLike.inner_apply']
  ring

/-- Condon factorization of the Born-Oppenheimer transition dipole matrix element:
given explicit integrability of the electronic transition-dipole integrand
`fun r => conj (φf r) * μ r * φi r` (together with `L²` nuclear wavefunctions),
Fubini's theorem separates `transitionDipole` into the electronic matrix element
times the nuclear overlap `inner ℂ χf χi`. -/
theorem condon_factorization (hel : Integrable (fun r => conj (φf r) * μ r * φi r) ρ) :
    transitionDipole ρ ν φf φi μ χf χi =
      (∫ r, conj (φf r) * μ r * φi r ∂ρ) * inner ℂ χf χi := by
  rw [transitionDipole_separated, MeasureTheory.L2.inner_def,
    integral_prod _ (hel.mul_prod (MeasureTheory.L2.integrable_inner (𝕜 := ℂ) χf χi))]
  simp_rw [integral_const_mul, integral_mul_const]

/-- Unconditional Bochner-integral norm-squared factorization identity for
`transitionDipole` (valid for arbitrary `φf, φi, μ`, including the totalized `0 = 0`
case when the electronic integrand is non-integrable). Physical transition-probability
interpretations combine this identity with the electronic integrability hypothesis
of `condon_factorization`. -/
theorem condon_probability :
    ‖transitionDipole ρ ν φf φi μ χf χi‖ ^ 2 =
      ‖∫ r, conj (φf r) * μ r * φi r ∂ρ‖ ^ 2 * factor χf χi := by
  have hfac : transitionDipole ρ ν φf φi μ χf χi =
      (∫ r, conj (φf r) * μ r * φi r ∂ρ) * inner ℂ χf χi := by
    rw [transitionDipole_separated, MeasureTheory.L2.inner_def, ← integral_prod_mul]
  rw [hfac, norm_mul, mul_pow, factor]

end Condon

theorem factor_sum_rule {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (b : HilbertBasis ι ℂ H) (χ : H) (hχ : ‖χ‖ = 1) :
    ∑' j, factor (b j) χ = 1 := by
  have h := lp.hasSum_norm (p := 2) (by norm_num) (b.repr χ)
  simpa [factor, b.repr_apply_apply, hχ] using h.tsum_eq

/-- Positive parameters shared by the two harmonic wells. -/
structure Oscillator where
  mass : ℝ
  frequency : ℝ
  hbar : ℝ
  mass_pos : 0 < mass
  frequency_pos : 0 < frequency
  hbar_pos : 0 < hbar

/-- The initial center lies at coordinate `-d` relative to the final center. -/
def displacement (o : Oscillator) (d : ℝ) : ℝ :=
  -Real.sqrt (o.frequency / (2 * o.hbar)) *
    Chemlib.SpectroscopyAndPhotochemistry.VibrationalNormalModes.massWeight (ι := Fin 1) (m := fun _ => o.mass)
      (fun _ => o.mass_pos) (fun _ => d) 0

def huangRhys (o : Oscillator) (d : ℝ) : ℝ :=
  o.mass * o.frequency * d ^ 2 / (2 * o.hbar)

theorem displacement_sq (o : Oscillator) (d : ℝ) :
    displacement o d ^ 2 = huangRhys o d := by
  change (-√(o.frequency / (2 * o.hbar)) * (√o.mass * d)) ^ 2 = _
  rw [mul_pow, neg_sq, Real.sq_sqrt (div_nonneg o.frequency_pos.le (by linarith [o.hbar_pos])),
    mul_pow, Real.sq_sqrt o.mass_pos.le, huangRhys]
  ring

theorem huangRhys_nonneg (o : Oscillator) (d : ℝ) : 0 ≤ huangRhys o d := by
  rw [← displacement_sq]
  exact sq_nonneg _

/-- Number-basis coefficients obtained successively from
`√(n+1) c(n+1) = α c(n)`, initially fixing the vacuum coefficient to one. -/
def ladderCoeff (α : ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => α * ladderCoeff α n / √((n : ℝ) + 1)

theorem ladderCoeff_eq (α : ℝ) (n : ℕ) :
    ladderCoeff α n = α ^ n / √(n.factorial : ℝ) := by
  induction n with
  | zero => simp [ladderCoeff]
  | succ n ih =>
    rw [ladderCoeff, ih, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ,
      Real.sqrt_mul (by positivity), pow_succ]
    ring

private theorem ladderCoeff_sq (α : ℝ) (n : ℕ) :
    ladderCoeff α n ^ 2 = (α ^ 2) ^ n / n.factorial := by
  rw [ladderCoeff_eq, div_pow, Real.sq_sqrt (by positivity), ← pow_mul, ← pow_mul, Nat.mul_comm n]

private theorem ladder_norm_series (α : ℝ) :
    HasSum (fun n => ladderCoeff α n ^ 2) (Real.exp (α ^ 2)) := by
  simpa only [ladderCoeff_sq, Real.exp_eq_exp_ℝ] using
    NormedSpace.expSeries_div_hasSum_exp (α ^ 2)

abbrev NumberSpace := lp (fun _ : ℕ => ℂ) 2

private def ladderVector (α : ℝ) : NumberSpace :=
  ⟨fun n => (ladderCoeff α n : ℂ), memℓp_gen (by
    simpa [Complex.norm_real, Real.norm_eq_abs] using (ladder_norm_series α).summable)⟩

private theorem ladderVector_norm (α : ℝ) :
    ‖ladderVector α‖ = Real.exp (α ^ 2 / 2) := by
  have hs := lp.hasSum_norm (p := 2) (by norm_num) (ladderVector α)
  have he : ‖ladderVector α‖ ^ 2 = Real.exp (α ^ 2) := by
    apply HasSum.unique _ (ladder_norm_series α)
    simpa [ladderVector, Complex.norm_real, Real.norm_eq_abs] using hs
  have hx : Real.exp (α ^ 2 / 2) ^ 2 = Real.exp (α ^ 2) := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  nlinarith [Real.exp_pos (α ^ 2 / 2), norm_nonneg (ladderVector α)]

/-- Normalize the recursively constructed vacuum of the shifted well in ℓ². -/
def displacedVacuum (α : ℝ) : NumberSpace :=
  (‖ladderVector α‖⁻¹ : ℝ) • ladderVector α

theorem displacedVacuum_norm (α : ℝ) : ‖displacedVacuum α‖ = 1 := by
  simp [displacedVacuum, norm_smul, ladderVector_norm, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]

theorem displacedVacuum_coeff (α : ℝ) (n : ℕ) :
    displacedVacuum α n =
      ((Real.exp (-(α ^ 2 / 2)) * (α ^ n / √(n.factorial : ℝ)) : ℝ) : ℂ) := by
  simp only [displacedVacuum, lp.coeFn_smul, Pi.smul_apply, ladderVector_norm, Real.exp_neg]
  change ((Real.exp (α ^ 2 / 2))⁻¹ : ℝ) • (ladderCoeff α n : ℂ) = _
  simp [ladderCoeff_eq, Complex.real_smul]

/-- Coefficient action of the annihilation operator in the final number basis.
The equation states that the initial state is in the kernel of `a - α`. -/
theorem displacedVacuum_lowering (α : ℝ) (n : ℕ) :
    (√((n : ℝ) + 1) : ℂ) * displacedVacuum α (n + 1) = α * displacedVacuum α n := by
  simp only [displacedVacuum_coeff, ← Complex.ofReal_mul, Complex.ofReal_inj,
    ← ladderCoeff_eq, ladderCoeff]
  field_simp

/-- In the final number basis, the lowering and raising operators act on
coefficient sequences. Their sum represents position relative to the final
center and their difference represents the coordinate derivative. -/
def lower (c : ℕ → ℂ) (n : ℕ) : ℂ := (√((n : ℝ) + 1) : ℂ) * c (n + 1)

def raise (c : ℕ → ℂ) : ℕ → ℂ
  | 0 => 0
  | n + 1 => (√((n : ℝ) + 1) : ℂ) * c n

def numberState (k : ℕ) : NumberSpace := lp.single 2 k 1

/-- Vibrational eigenenergy measured from the potential minimum. -/
def levelEnergy (o : Oscillator) (k : ℕ) : ℝ :=
  o.hbar * o.frequency * (k + 1 / 2)

theorem numberState_norm (k : ℕ) : ‖numberState k‖ = 1 := by
  simp [numberState, lp.norm_single]

/-- The final Hamiltonian ℏω(a†a + 1/2) acts diagonally on the number states. -/
theorem numberState_eigenenergy (o : Oscillator) (k n : ℕ) :
    ((o.hbar * o.frequency : ℝ) : ℂ) *
      (raise (lower (numberState k)) n + numberState k n / 2) =
    (levelEnergy o k : ℂ) * numberState k n := by
  have hnumber (c : ℕ → ℂ) (j : ℕ) : raise (lower c) j = (j : ℂ) * c j := by
    cases j with
    | zero => simp [raise]
    | succ j =>
      rw [raise, lower, ← mul_assoc, ← Complex.ofReal_mul,
        Real.mul_self_sqrt (by positivity), Nat.cast_succ]
      push_cast
      rfl
  rw [hnumber]
  by_cases heq : n = k
  · subst n
    simp [numberState, levelEnergy]
  · simp [numberState, Pi.single_eq_of_ne heq]

/-- Initial-well annihilator in the basis centered at `d`. With
`s = √(mω/(2ℏ))`, it acts as `s Q + (1/(2s)) ∂/∂Q`.
Here `Q = d + (a+a†)/(2s)` and `∂/∂Q = s(a-a†)`. -/
def initialLowering (o : Oscillator) (d : ℝ) (c : ℕ → ℂ) (n : ℕ) : ℂ :=
  let s : ℂ := ↑(√(o.frequency / (2 * o.hbar)) * √o.mass)
  s * (d * c n + (lower c n + raise c n) / (2 * s)) +
    (s * (lower c n - raise c n)) / (2 * s)

theorem initialLowering_eq (o : Oscillator) (d : ℝ) (c : ℕ → ℂ) (n : ℕ) :
    initialLowering o d c n = lower c n - displacement o d * c n := by
  let s := √(o.frequency / (2 * o.hbar)) * √o.mass
  have hs : 0 < s := mul_pos (Real.sqrt_pos.mpr
    (div_pos o.frequency_pos (mul_pos (by norm_num) o.hbar_pos))) (Real.sqrt_pos.mpr o.mass_pos)
  have hdis : displacement o d = -(s * d) := by
    change -√(o.frequency / (2 * o.hbar)) * (√o.mass * d) = -(s * d)
    dsimp [s]
    ring
  change (s : ℂ) * (d * c n + (lower c n + raise c n) / (2 * (s : ℂ))) +
    ((s : ℂ) * (lower c n - raise c n)) / (2 * (s : ℂ)) = _
  simp only [hdis, Complex.ofReal_neg, Complex.ofReal_mul]
  have hn : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  generalize (s : ℂ) = t at hn ⊢
  field_simp [hn]
  ring

/-- The constructed unit vector is the ground state at the initial center. -/
theorem initialLowering_vacuum (o : Oscillator) (d : ℝ) (n : ℕ) :
    initialLowering o d (displacedVacuum (displacement o d)) n = 0 := by
  rw [initialLowering_eq, lower, displacedVacuum_lowering, sub_self]

/-- Franck-Condon factor between the displaced vacuum and the final number state. -/
def groundFactor (α : ℝ) (n : ℕ) : ℝ :=
  factor (numberState n) (displacedVacuum α)

private theorem groundFactor_eq (α : ℝ) (n : ℕ) :
    groundFactor α n = Real.exp (-(α ^ 2)) * (α ^ 2) ^ n / n.factorial := by
  rw [groundFactor, factor, numberState, lp.inner_single_left, RCLike.inner_apply, displacedVacuum_coeff]
  simp only [map_one, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow,
    div_pow, Real.sq_sqrt (by positivity : 0 ≤ (n.factorial : ℝ))]
  rw [sq (Real.exp _), ← Real.exp_add, show -(α ^ 2 / 2) + -(α ^ 2 / 2) = -(α ^ 2) by ring,
    ← pow_mul, ← pow_mul α 2 n, Nat.mul_comm n]
  ring

theorem displaced_oscillator_poisson (o : Oscillator) (d : ℝ) (n : ℕ) :
    groundFactor (displacement o d) n =
      Real.exp (-huangRhys o d) * huangRhys o d ^ n / n.factorial := by
  rw [groundFactor_eq, displacement_sq]

private theorem factor_series (α : ℝ) : HasSum (groundFactor α) 1 := by
  have hs := (ladder_norm_series α).mul_left (Real.exp (-(α ^ 2)))
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hs
  exact hs.congr_fun fun n => by rw [groundFactor_eq, ladderCoeff_sq]; ring

theorem groundFactor_sum (α : ℝ) : ∑' n, groundFactor α n = 1 :=
  (factor_series α).tsum_eq

private theorem factor_step (α : ℝ) (n : ℕ) :
    ((n : ℝ) + 1) * groundFactor α (n + 1) = α ^ 2 * groundFactor α n := by
  rw [groundFactor_eq, groundFactor_eq, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ]
  field_simp
  ring

private theorem mean_series (α : ℝ) :
    HasSum (fun n : ℕ => n * groundFactor α n) (α ^ 2) := by
  rw [← hasSum_nat_add_iff' 1]
  simpa [factor_step] using (factor_series α).mul_left (α ^ 2)

theorem groundFactor_mean (α : ℝ) : ∑' n : ℕ, n * groundFactor α n = α ^ 2 :=
  (mean_series α).tsum_eq

theorem groundFactor_variance (α : ℝ) :
    ∑' n : ℕ, ((n : ℝ) - α ^ 2) ^ 2 * groundFactor α n = α ^ 2 := by
  have h₂ : HasSum (fun n : ℕ => ((n : ℝ) - 1) * (n * groundFactor α n)) ((α ^ 2) ^ 2) := by
    rw [← hasSum_nat_add_iff' 1]
    simpa [factor_step, sq (α ^ 2), mul_left_comm] using (mean_series α).mul_left (α ^ 2)
  have h := (h₂.add ((mean_series α).mul_left (1 - 2 * α ^ 2))).add
    ((factor_series α).mul_left ((α ^ 2) ^ 2))
  convert! h.tsum_eq using 1
  · apply tsum_congr
    intro n
    ring
  · ring

private theorem adjacent_order {α : ℝ} (h : 0 < α ^ 2) (n : ℕ) :
    (groundFactor α n ≤ groundFactor α (n + 1) ↔ (n : ℝ) + 1 ≤ α ^ 2) ∧
    (groundFactor α (n + 1) ≤ groundFactor α n ↔ α ^ 2 ≤ (n : ℝ) + 1) := by
  have hp : 0 < groundFactor α n := by rw [groundFactor_eq]; positivity
  have hn : 0 < (n : ℝ) + 1 := by positivity
  constructor <;>
    rw [← mul_le_mul_iff_right₀ hn, factor_step, mul_le_mul_iff_left₀ hp]

/-- All global modes, including the two adjacent modes at positive integral S. -/
theorem mode_iff {α : ℝ} (h : 0 < α ^ 2) (k : ℕ) :
    (∀ n, groundFactor α n ≤ groundFactor α k) ↔
      (k : ℝ) ≤ α ^ 2 ∧ α ^ 2 ≤ (k : ℝ) + 1 := by
  constructor
  · intro hk
    refine ⟨?_, (adjacent_order h k).2.mp (hk (k + 1))⟩
    cases k with
    | zero => simpa using h.le
    | succ k => exact_mod_cast (adjacent_order h k).1.mp (hk k)
  · rintro ⟨hk, hk'⟩ n
    rcases le_total n k with hnk | hkn
    · have hm : MonotoneOn (groundFactor α) (Set.Iic k) := by
        apply monotoneOn_of_le_succ Set.ordConnected_Iic
        intro i _ _ hi
        apply (adjacent_order h i).1.mpr
        exact le_trans (by exact_mod_cast (show i + 1 ≤ k from hi)) hk
      exact hm hnk (Set.mem_Iic.mpr (le_refl k)) hnk
    · have hm := antitoneOn_nat_Ici_of_succ_le (f := groundFactor α) (k := k) fun i hi =>
        (adjacent_order h i).2.mpr (hk'.trans (by exact_mod_cast Nat.succ_le_succ hi))
      exact hm (Set.mem_Ici.mpr (le_refl k)) hkn hkn

theorem floor_is_mode {α : ℝ} (h : 0 < α ^ 2) (n : ℕ) :
    groundFactor α n ≤ groundFactor α ⌊α ^ 2⌋₊ :=
  (mode_iff h _).mpr ⟨Nat.floor_le h.le, (Nat.lt_floor_add_one _).le⟩ n

theorem integer_modes {α : ℝ} (j : ℕ) (hj : α ^ 2 = (j : ℝ) + 1) (k : ℕ) :
    (∀ n, groundFactor α n ≤ groundFactor α k) ↔ k = j ∨ k = j + 1 := by
  rw [mode_iff (by rw [hj]; positivity), hj]
  norm_cast
  omega

/-- Vertical excitation energy above the final potential minimum at the initial center. -/
theorem vertical_energy (o : Oscillator) (d : ℝ) :
    o.hbar * o.frequency * huangRhys o d = (1 / 2) * o.mass * o.frequency ^ 2 * d ^ 2 := by
  unfold huangRhys
  field_simp [o.hbar_pos.ne']

def turningRadius (o : Oscillator) (E : ℝ) : ℝ :=
  √(2 * E / (o.mass * o.frequency ^ 2))

theorem vertical_turning_radius (o : Oscillator) (d : ℝ) :
    turningRadius o (o.hbar * o.frequency * huangRhys o d) = |d| := by
  rw [turningRadius, vertical_energy, ← Real.sqrt_sq_eq_abs]
  congr 1
  field_simp [o.mass_pos.ne', o.frequency_pos.ne']

/-- Turning radius of a most probable discrete level. Its squared radius differs
from the squared equilibrium shift by at most one oscillator length squared. -/
theorem modal_turning_radius_bound (o : Oscillator) (d : ℝ) (hd : 0 < huangRhys o d)
    (k : ℕ) (hk : ∀ n, groundFactor (displacement o d) n ≤ groundFactor (displacement o d) k) :
    |turningRadius o (levelEnergy o k) ^ 2 - d ^ 2| ≤
      o.hbar / (o.mass * o.frequency) := by
  have hα : 0 < displacement o d ^ 2 := by rwa [displacement_sq]
  have hm := (mode_iff hα k).mp hk
  rw [displacement_sq] at hm
  have hscale : 0 < o.hbar / (o.mass * o.frequency) :=
    div_pos o.hbar_pos (mul_pos o.mass_pos o.frequency_pos)
  have hE : 0 ≤ 2 * (o.hbar * o.frequency * ((k : ℝ) + 1 / 2)) /
      (o.mass * o.frequency ^ 2) := by
    have := o.hbar_pos
    have := o.frequency_pos
    have := o.mass_pos
    positivity
  rw [turningRadius, levelEnergy, Real.sq_sqrt hE]
  have hshift : d ^ 2 = 2 * (o.hbar / (o.mass * o.frequency)) * huangRhys o d := by
    unfold huangRhys
    field_simp [o.mass_pos.ne', o.frequency_pos.ne', o.hbar_pos.ne']
  calc
    _ = o.hbar / (o.mass * o.frequency) * |2 * ((k : ℝ) - huangRhys o d) + 1| := by
      rw [← abs_of_pos hscale, ← abs_mul, hshift]
      congr 1
      field_simp [o.mass_pos.ne', o.frequency_pos.ne']
      ring
    _ ≤ _ := by
      apply mul_le_of_le_one_right hscale.le
      exact abs_le.mpr ⟨by linarith [hm.2], by linarith [hm.1]⟩

end
end FormalChem.SpectroscopyAndPhotochemistry.FranckCondon
