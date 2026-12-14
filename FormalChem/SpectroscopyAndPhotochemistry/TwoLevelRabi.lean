import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Notation
import Chemlib.SpectroscopyAndPhotochemistry.EinsteinCoefficients

/-!
# Two-level Rabi oscillation and the rotating wave approximation

In the rotating frame, a classical monochromatic field drives a closed two-level
system with constant real coupling. We use angular frequencies and set ℏ = 1.
The basis is ordered ground, excited. The drive detuning is laser minus transition
frequency. Removing the laser phase from the excited amplitude shifts its energy
by −ω_L, giving the rotating-frame splitting ω₀ − ω_L = −Δ. Subtracting the mean
energy gives diagonal entries Δ/2 and −Δ/2. The rotating wave approximation
drops the counter-rotating terms.

Reference: M. O. Scully and M. S. Zubairy, *Quantum Optics* (1997), Ch. 5.
See also L. Allen and J. H. Eberly, *Optical Resonance and Two-Level Atoms* (1975), Ch. 2.
-/

namespace FormalChem.SpectroscopyAndPhotochemistry.TwoLevelRabi

noncomputable section

open Complex Matrix

/-- Convert the Einstein model's ordinary transition frequency to angular frequency. -/
def detuning (m : Chemlib.SpectroscopyAndPhotochemistry.EinsteinCoefficients.ModelAssumptions) (laser : ℝ) : ℝ :=
  laser - 2 * Real.pi * m.nu

/-- Generalized angular Rabi frequency. -/
def effectiveFrequency (Ω Δ : ℝ) : ℝ := Real.sqrt (Ω ^ 2 + Δ ^ 2)

/-- Rotating-frame Hamiltonian in units ℏ = 1. -/
def hamiltonian (Ω Δ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![↑(Δ / 2), ↑(Ω / 2); ↑(Ω / 2), ↑(-Δ / 2)]

theorem hamiltonian_isHermitian (Ω Δ : ℝ) : (hamiltonian Ω Δ).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [hamiltonian]

abbrev State := Fin 2 → ℂ

/-- The two component equations of the rotating-frame Schrödinger equation. -/
def IsSolution (Ω Δ : ℝ) (c : ℝ → State) : Prop :=
  ∀ t i, HasDerivAt (fun s => c s i) (-I * ((hamiltonian Ω Δ) *ᵥ c t) i) t

/-- Initial value problem for a system prepared in the ground state. -/
def GroundIVP (Ω Δ : ℝ) (c : ℝ → State) : Prop :=
  IsSolution Ω Δ c ∧ c 0 = ![1, 0]

/-- Sum of the two Born probabilities. -/
def totalProbability (v : State) : ℝ := normSq (v 0) + normSq (v 1)

private theorem normSq_derivative {f : ℝ → ℂ} {v : ℂ} {t : ℝ} (hf : HasDerivAt f v t) :
    HasDerivAt (fun s => normSq (f s)) (2 * (star (f t) * v).re) t := by
  have hr := reCLM.hasFDerivAt.comp_hasDerivAt t hf
  have hi := imCLM.hasFDerivAt.comp_hasDerivAt t hf
  apply ((hr.mul hr).add (hi.mul hi)).congr_deriv
  simp [Complex.mul_re]
  ring

variable {Ω Δ : ℝ} {c : ℝ → State}

/-- Hermiticity makes the expectation of H real, so the probability derivative vanishes. -/
theorem totalProbability_hasDerivAt (hc : IsSolution Ω Δ c) (t : ℝ) :
    HasDerivAt (fun s => totalProbability (c s)) 0 t := by
  let H := hamiltonian Ω Δ
  have hreal := congrArg Complex.im
    ((hamiltonian_isHermitian Ω Δ).star_dotProduct_mulVec_comm (c t) (c t))
  change (star (star (c t) ⬝ᵥ H *ᵥ c t)).im = (star (c t) ⬝ᵥ H *ᵥ c t).im at hreal
  simp only [dotProduct, Fin.sum_univ_two, Pi.star_apply, Complex.star_def, conj_im,
    add_im] at hreal
  apply ((normSq_derivative (hc t 0)).add (normSq_derivative (hc t 1))).congr_deriv
  dsimp only [H] at hreal
  simp only [Complex.star_def, mul_re, mul_im, neg_re, neg_im, I_re, I_im] at *
  linarith

/-- Conservation holds for arbitrary initial amplitudes and any two times. -/
theorem totalProbability_conserved (hc : IsSolution Ω Δ c) (t s : ℝ) :
    totalProbability (c t) = totalProbability (c s) :=
  is_const_of_deriv_eq_zero (fun x => (totalProbability_hasDerivAt hc x).differentiableAt)
    (fun x => (totalProbability_hasDerivAt hc x).deriv) t s

theorem totalProbability_eq_one_of_normalized (hc : IsSolution Ω Δ c)
    (h₀ : totalProbability (c 0) = 1) (t : ℝ) : totalProbability (c t) = 1 :=
  (totalProbability_conserved hc t 0).trans h₀

theorem totalProbability_eq_one (hc : GroundIVP Ω Δ c) (t : ℝ) :
    totalProbability (c t) = 1 := by
  exact totalProbability_eq_one_of_normalized hc.1 (by simp [hc.2, totalProbability]) t

/-- Conservation for the difference of two solutions implies uniqueness. -/
theorem solution_unique {d : ℝ → State} (hc : IsSolution Ω Δ c) (hd : IsSolution Ω Δ d)
    (h₀ : c 0 = d 0) : c = d := by
  have hsub : IsSolution Ω Δ (fun t => c t - d t) := by
    intro t i
    apply ((hc t i).sub (hd t i)).congr_deriv
    simp [Matrix.mulVec_sub, mul_sub]
  funext t
  have hzero := totalProbability_conserved hsub t 0
  simp [h₀, totalProbability] at hzero
  obtain ⟨hg, he⟩ := (add_eq_zero_iff_of_nonneg (normSq_nonneg _) (normSq_nonneg _)).mp hzero
  funext i
  fin_cases i
  · exact sub_eq_zero.mp (normSq_eq_zero.mp hg)
  · exact sub_eq_zero.mp (normSq_eq_zero.mp he)

/-- Ground-initialized amplitudes, including the stationary case Ω = Δ = 0. -/
def rabiState (Ω Δ t : ℝ) : State :=
  let r := effectiveFrequency Ω Δ
  ![(Real.cos (r * t / 2) : ℂ) - I * ↑(Δ / r) * ↑(Real.sin (r * t / 2)),
    -I * ↑(Ω / r) * ↑(Real.sin (r * t / 2))]

private theorem effectiveFrequency_sq (Ω Δ : ℝ) :
    effectiveFrequency Ω Δ ^ 2 = Ω ^ 2 + Δ ^ 2 :=
  Real.sq_sqrt (by positivity)

private theorem ground_derivative_eq (Ω Δ r C S : ℝ) (hr : r ^ 2 = Ω ^ 2 + Δ ^ 2)
    (hz : r ≠ 0) :
    ↑(-S * (r / 2)) - I * ↑(Δ / r) * ↑(C * (r / 2)) =
      -I * (↑(Δ / 2) * ((C : ℂ) - I * ↑(Δ / r) * ↑S) +
        ↑(Ω / 2) * (-I * ↑(Ω / r) * ↑S)) := by
  apply Complex.ext <;>
    simp [mul_re, mul_im] <;> field_simp
  nlinarith [congrArg (· * S) hr]

private theorem excited_derivative_eq (Ω Δ r C S : ℝ) (hz : r ≠ 0) :
    -I * ↑(Ω / r) * ↑(C * (r / 2)) =
      -I * (↑(Ω / 2) * ((C : ℂ) - I * ↑(Δ / r) * ↑S) +
        ↑(-Δ / 2) * (-I * ↑(Ω / r) * ↑S)) := by
  apply Complex.ext <;> simp [mul_re, mul_im] <;> field_simp
  ring

/-- Differentiate both amplitudes and verify the coupled equations and initial condition. -/
theorem rabiState_groundIVP (Ω Δ : ℝ) : GroundIVP Ω Δ (rabiState Ω Δ) := by
  constructor
  · intro t i
    let r := effectiveFrequency Ω Δ
    have hr : r ^ 2 = Ω ^ 2 + Δ ^ 2 := effectiveFrequency_sq Ω Δ
    by_cases hz : r = 0
    · have hΩ : Ω = 0 := by rw [hz] at hr; nlinarith [sq_nonneg Δ, sq_nonneg Ω]
      have hΔ : Δ = 0 := by rw [hz] at hr; nlinarith [sq_nonneg Ω, sq_nonneg Δ]
      subst Ω Δ
      fin_cases i <;> simp [rabiState, effectiveFrequency, hamiltonian, Matrix.mulVec,
        dotProduct, Fin.sum_univ_two, hasDerivAt_const]
    · have hp : HasDerivAt (fun s : ℝ => r * s / 2) (r / 2) t := by
        simpa using ((hasDerivAt_id t).const_mul r).div_const 2
      have hcos := hp.cos.ofReal_comp
      have hsin := hp.sin.ofReal_comp
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      fin_cases i
      · apply (hcos.sub (hsin.const_mul (I * ↑(Δ / r)))).congr_deriv
        exact ground_derivative_eq Ω Δ r _ _ hr hz
      · apply (hsin.const_mul (-I * ↑(Ω / r))).congr_deriv
        exact excited_derivative_eq Ω Δ r _ _ hz
  · simp [rabiState]

/-- The explicitly differentiated trajectory characterizes every solution of the IVP. -/
theorem groundIVP_iff_eq_rabiState : GroundIVP Ω Δ c ↔ c = rabiState Ω Δ := by
  have h := rabiState_groundIVP Ω Δ
  exact ⟨fun hc => solution_unique hc.1 h.1 (hc.2.trans h.2.symm), fun he => he ▸ h⟩

/-- The excited population is measured from the second amplitude. -/
def excitedPopulation (c : ℝ → State) (t : ℝ) : ℝ := normSq (c t 1)

/-- Population oscillations for any solution starting in the ground state. -/
theorem excitedPopulation_eq (hc : GroundIVP Ω Δ c) (t : ℝ) :
    excitedPopulation c t = (Ω / effectiveFrequency Ω Δ) ^ 2 *
      Real.sin (effectiveFrequency Ω Δ * t / 2) ^ 2 := by
  rw [groundIVP_iff_eq_rabiState.mp hc]
  change normSq (-I * ↑(Ω / effectiveFrequency Ω Δ) *
    ↑(Real.sin (effectiveFrequency Ω Δ * t / 2))) = _
  rw [map_mul, map_mul, Complex.normSq_neg, normSq_I, one_mul, normSq_ofReal, normSq_ofReal]
  ring

/-- On resonance the generalized frequency equals the positive drive frequency. -/
theorem resonance_frequency (hΩ : 0 < Ω) : effectiveFrequency Ω 0 = Ω := by
  simp [effectiveFrequency, Real.sqrt_sq hΩ.le]

theorem resonance_population (hΩ : 0 < Ω) (hc : GroundIVP Ω 0 c) (t : ℝ) :
    excitedPopulation c t = Real.sin (Ω * t / 2) ^ 2 := by
  simp [excitedPopulation_eq hc, resonance_frequency hΩ, hΩ.ne']

/-- A π-pulse gives complete inversion, and a 2π-pulse restores ground population one. -/
theorem resonance_pulses (hΩ : 0 < Ω) (hc : GroundIVP Ω 0 c) :
    excitedPopulation c (Real.pi / Ω) = 1 ∧
    excitedPopulation c (2 * Real.pi / Ω) = 0 ∧
    normSq (c (2 * Real.pi / Ω) 0) = 1 := by
  have hπ : Ω * (Real.pi / Ω) = Real.pi := by field_simp
  have h₂π : Ω * (2 * Real.pi / Ω) / 2 = Real.pi := by field_simp
  have hret : excitedPopulation c (2 * Real.pi / Ω) = 0 := by
    simp [resonance_population hΩ hc, h₂π]
  refine ⟨by simp [resonance_population hΩ hc, hπ], hret, ?_⟩
  unfold excitedPopulation at hret
  simpa [totalProbability, hret] using
    totalProbability_eq_one hc (2 * Real.pi / Ω)

theorem resonance_maximum (hΩ : 0 < Ω) (hc : GroundIVP Ω 0 c) :
    IsGreatest (Set.range (excitedPopulation c)) 1 := by
  refine ⟨⟨Real.pi / Ω, (resonance_pulses hΩ hc).1⟩, ?_⟩
  rintro _ ⟨t, rfl⟩
  rw [resonance_population hΩ hc]
  exact Real.sin_sq_le_one _

/-- Lorentzian envelope as a function of detuning. -/
def amplitude (Ω Δ : ℝ) : ℝ := Ω ^ 2 / (Ω ^ 2 + Δ ^ 2)

theorem amplitude_eq_ratio_sq (Ω Δ : ℝ) :
    amplitude Ω Δ = (Ω / effectiveFrequency Ω Δ) ^ 2 := by
  rw [div_pow, effectiveFrequency_sq, amplitude]

theorem frequency_lt_of_abs_detuning_lt {Δ₁ Δ₂ : ℝ} (h : |Δ₁| < |Δ₂|) :
    effectiveFrequency Ω Δ₁ < effectiveFrequency Ω Δ₂ :=
  Real.sqrt_lt_sqrt (by positivity) (add_lt_add_right (sq_lt_sq.mpr h) _)

theorem amplitude_lt_of_abs_detuning_lt (hΩ : 0 < Ω) {Δ₁ Δ₂ : ℝ} (h : |Δ₁| < |Δ₂|) :
    amplitude Ω Δ₂ < amplitude Ω Δ₁ :=
  div_lt_div_of_pos_left (sq_pos_of_pos hΩ) (by positivity)
    (add_lt_add_right (sq_lt_sq.mpr h) _)

theorem off_resonance_bounds (hΩ : 0 < Ω) (hΔ : Δ ≠ 0) :
    Ω < effectiveFrequency Ω Δ ∧ amplitude Ω Δ < 1 := by
  have h : |(0 : ℝ)| < |Δ| := by simpa using abs_pos.mpr hΔ
  exact ⟨by simpa [resonance_frequency hΩ] using frequency_lt_of_abs_detuning_lt (Ω := Ω) h,
    by simpa [amplitude, hΩ.ne'] using amplitude_lt_of_abs_detuning_lt hΩ h⟩

theorem amplitude_at_half_width (hΩ : 0 < Ω) :
    amplitude Ω Ω = 1 / 2 ∧ amplitude Ω (-Ω) = 1 / 2 := by
  have h : Ω ^ 2 + Ω ^ 2 ≠ 0 := by positivity
  constructor <;> simp only [amplitude, neg_sq] <;> field_simp <;> ring

/-- The detuning envelope bounds the population and is attained at an effective π-pulse. -/
theorem population_envelope (hc : GroundIVP Ω Δ c) (t : ℝ) :
    excitedPopulation c t ≤ amplitude Ω Δ ∧
    (effectiveFrequency Ω Δ * t = Real.pi → excitedPopulation c t = amplitude Ω Δ) := by
  rw [excitedPopulation_eq hc, amplitude_eq_ratio_sq]
  constructor
  · exact mul_le_of_le_one_right (sq_nonneg _) (Real.sin_sq_le_one _)
  · intro hπ
    simp [hπ]

theorem detuned_maximum (hΩ : 0 < Ω) (hc : GroundIVP Ω Δ c) :
    IsGreatest (Set.range (excitedPopulation c)) (amplitude Ω Δ) := by
  have hr : 0 < effectiveFrequency Ω Δ := Real.sqrt_pos.2 (by positivity)
  refine ⟨⟨Real.pi / effectiveFrequency Ω Δ, (population_envelope hc _).2 ?_⟩, ?_⟩
  · field_simp
  · rintro _ ⟨t, rfl⟩
    exact (population_envelope hc t).1

/-- Full inversion identifies the transition frequency ν of the Einstein model:
the laser angular frequency must equal 2πν. -/
theorem full_inversion_iff_resonant_laser (m : Chemlib.SpectroscopyAndPhotochemistry.EinsteinCoefficients.ModelAssumptions)
    (laser : ℝ) (hΩ : 0 < Ω) (hc : GroundIVP Ω (detuning m laser) c) :
    (∃ t, excitedPopulation c t = 1) ↔ laser = 2 * Real.pi * m.nu := by
  constructor
  · rintro ⟨t, ht⟩
    by_contra h
    have hΔ : detuning m laser ≠ 0 := sub_ne_zero.mpr h
    exact ((population_envelope hc t).1.trans_lt (off_resonance_bounds hΩ hΔ).2).ne ht
  · rintro rfl
    have hres : GroundIVP Ω 0 c := by simpa [detuning] using hc
    exact ⟨Real.pi / Ω, (resonance_pulses hΩ hres).1⟩

end

end FormalChem.SpectroscopyAndPhotochemistry.TwoLevelRabi
