module

public import Chemlib.StatisticalMechanics.MicrocanonicalEnsemble
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.NumberTheory.ZetaValues

/-!
# The ideal Fermi gas at and near zero temperature

Non-interacting spin-degenerate fermions in a three-dimensional box. From the
free-particle dispersion `ε(k) = ħ²k²/(2m)` the density of states is
`g(ε) = C₃ √ε` with `C₃ = g_s V /(4π²) (2m/ħ²)^{3/2}`. Filling every level up to
the Fermi energy fixes `ε_F` through the exact interval integral
`N = ∫₀^{ε_F} g = (2/3) C₃ ε_F^{3/2}`, inverted to
`ε_F = (ħ²/2m)(6π² n / g_s)^{2/3}` (for `g_s = 2`, `(3π² n)^{2/3}`).

The zero-temperature mean energy `U₀ = ∫₀^{ε_F} ε g(ε) = (2/5) C₃ ε_F^{5/2}`
equals `(3/5) N ε_F`. Treated as a function of volume at fixed `N` it scales as
`V^{-2/3}`, so the degeneracy pressure `P₀ = -∂U₀/∂V = (2/3) U₀/V = (2/5) n ε_F`
is positive, and the bulk modulus `B₀ = -V ∂P₀/∂V = (5/3) P₀` is positive.

The Fermi–Dirac occupation `f(ε) = (exp((ε-μ)/(k_B T)) + 1)⁻¹` lies in `(0,1)`,
strictly decreases in `ε`, satisfies `f(μ+x) + f(μ-x) = 1`, and tends to the
step function as `T → 0⁺`. The Sommerfeld integral `∫₀^∞ x/(eˣ+1) = π²/12`
follows from the alternating zeta value, and matches the coefficient `π²/3`
in the standard leading-order Sommerfeld linear ansatz
`heatCapacityLowT = (π²/3) k_B² g(ε_F) T = (π²/2) N k_B (k_B T / ε_F)`
(adopted directly as a closed-form leading term rather than derived as
`lim_{T → 0⁺} C_V(T)/T` from a fixed-`N` finite-temperature energy `U(T)`).

Reference: Pathria and Beale, *Statistical Mechanics*, 3rd ed. (2011), Ch. 8.

## Physical Scope
- Quantities use the units and types declared by this module.
- Positivity and regularity hypotheses mark its admissible regime.
- Equations follow the stated coordinates and constitutive conventions.
- Results cover the finite or asymptotic regime in their hypotheses.
- Behavior outside those hypotheses is not inferred by these results.
-/

@[expose] public section

namespace FormalChem.StatisticalMechanics.FermiGas

noncomputable section

open Real MeasureTheory Set Filter
open scoped Topology
open Chemlib.StatisticalMechanics.MicrocanonicalEnsemble (shellEntropy boltzmann_entropy)

/-- Energy-independent coefficient of the 3D free-fermion density of states,
`C₃ = g_s V /(4π²) (2m/ħ²)^{3/2}`. -/
def dosCoeff (gs V hbar m : ℝ) : ℝ :=
  gs * V / (4 * π ^ 2) * (2 * m / hbar ^ 2) ^ (3 / 2 : ℝ)

/-- 3D free-fermion density of states `g(ε) = C₃ √ε` (written with `ε^{1/2}`). -/
def dos (gs V hbar m ε : ℝ) : ℝ := dosCoeff gs V hbar m * ε ^ (1 / 2 : ℝ)

/-- Number of one-particle states with energy below `εF`, `∫₀^{εF} g(ε) dε`. -/
def numberBelow (gs V hbar m εF : ℝ) : ℝ := ∫ ε in (0 : ℝ)..εF, dos gs V hbar m ε

/-- Zero-temperature Fermi energy `ε_F = (ħ²/2m)(6π² n / g_s)^{2/3}`. -/
def fermiEnergy (gs hbar m n : ℝ) : ℝ :=
  hbar ^ 2 / (2 * m) * (6 * π ^ 2 * n / gs) ^ (2 / 3 : ℝ)

/-- The density-of-states coefficient is positive. -/
theorem dosCoeff_pos {gs V hbar m : ℝ} (hgs : 0 < gs) (hV : 0 < V) (hhbar : 0 < hbar)
    (hm : 0 < m) : 0 < dosCoeff gs V hbar m := by
  unfold dosCoeff
  have _hπ : 0 < π := pi_pos
  positivity

/-- Square-root energy dependence of the density of states. -/
theorem dos_eq_sqrt (gs V hbar m ε : ℝ) :
    dos gs V hbar m ε = dosCoeff gs V hbar m * Real.sqrt ε := by
  rw [dos, Real.sqrt_eq_rpow]

/-- The cumulative count is `(2/3) C₃ ε_F^{3/2}`, computed by a genuine interval
integral of `C₃ ε^{1/2}`. -/
theorem numberBelow_eq (gs V hbar m εF : ℝ) :
    numberBelow gs V hbar m εF = 2 / 3 * dosCoeff gs V hbar m * εF ^ (3 / 2 : ℝ) := by
  unfold numberBelow dos
  rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by norm_num))]
  have h0 : (0 : ℝ) ^ (1 / 2 + 1 : ℝ) = 0 := Real.zero_rpow (by norm_num)
  have hexp : (1 / 2 + 1 : ℝ) = 3 / 2 := by norm_num
  rw [h0, hexp, sub_zero]
  ring

/-- Inversion: at `εF = ε_F` the count equals `N = n V`. This is the defining
relation of the Fermi energy, obtained from the genuine integral above. -/
theorem numberBelow_fermiEnergy (gs V hbar m n : ℝ) (hgs : 0 < gs) (hhbar : 0 < hbar)
    (hm : 0 < m) (hn : 0 < n) :
    numberBelow gs V hbar m (fermiEnergy gs hbar m n) = n * V := by
  have hbase : (0 : ℝ) ≤ 6 * π ^ 2 * n / gs := by positivity
  have hpow : (hbar ^ 2 / (2 * m) * (6 * π ^ 2 * n / gs) ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ) =
      (hbar ^ 2 / (2 * m)) ^ (3 / 2 : ℝ) * (6 * π ^ 2 * n / gs) := by
    rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hbase _), ← Real.rpow_mul hbase,
      show (2 / 3 * (3 / 2) : ℝ) = 1 by norm_num, Real.rpow_one]
  have hcombine :
      (2 * m / hbar ^ 2) ^ (3 / 2 : ℝ) * (hbar ^ 2 / (2 * m)) ^ (3 / 2 : ℝ) = 1 := by
    rw [← Real.mul_rpow (by positivity) (by positivity),
      show 2 * m / hbar ^ 2 * (hbar ^ 2 / (2 * m)) = 1 by field_simp, Real.one_rpow]
  rw [numberBelow_eq gs V hbar m (fermiEnergy gs hbar m n), dosCoeff, fermiEnergy, hpow]
  rw [show 2 / 3 * (gs * V / (4 * π ^ 2) * (2 * m / hbar ^ 2) ^ (3 / 2 : ℝ)) *
        ((hbar ^ 2 / (2 * m)) ^ (3 / 2 : ℝ) * (6 * π ^ 2 * n / gs)) =
      2 / 3 * (gs * V / (4 * π ^ 2)) * (6 * π ^ 2 * n / gs) *
        ((2 * m / hbar ^ 2) ^ (3 / 2 : ℝ) * (hbar ^ 2 / (2 * m)) ^ (3 / 2 : ℝ)) by ring,
    hcombine, mul_one]
  have _hπ : (π : ℝ) ^ 2 ≠ 0 := by positivity
  field_simp
  ring

/-- The Fermi energy is positive. -/
theorem fermiEnergy_pos {gs hbar m n : ℝ} (hgs : 0 < gs) (hhbar : 0 < hbar) (hm : 0 < m)
    (hn : 0 < n) : 0 < fermiEnergy gs hbar m n := by
  unfold fermiEnergy; positivity

/-- For spin-1/2 fermions (`g_s = 2`) the Fermi energy is `(ħ²/2m)(3π² n)^{2/3}`. -/
theorem fermiEnergy_gs_two (hbar m n : ℝ) :
    fermiEnergy 2 hbar m n = hbar ^ 2 / (2 * m) * (3 * π ^ 2 * n) ^ (2 / 3 : ℝ) := by
  rw [fermiEnergy, show (6 * π ^ 2 * n / 2 : ℝ) = 3 * π ^ 2 * n by ring]

/-- The Fermi energy strictly increases with number density. -/
theorem fermiEnergy_strictMonoOn {gs hbar m : ℝ} (hgs : 0 < gs) (hhbar : 0 < hbar) (hm : 0 < m) :
    StrictMonoOn (fermiEnergy gs hbar m) (Set.Ioi 0) := by
  intro a ha b _ hab
  have ha0 : (0 : ℝ) ≤ a := (mem_Ioi.mp ha).le
  have h6 : (0 : ℝ) < 6 * π ^ 2 := by positivity
  have hbase_lt : 6 * π ^ 2 * a / gs < 6 * π ^ 2 * b / gs :=
    (div_lt_div_iff_of_pos_right hgs).mpr (mul_lt_mul_of_pos_left hab h6)
  unfold fermiEnergy
  refine mul_lt_mul_of_pos_left ?_ (show (0 : ℝ) < hbar ^ 2 / (2 * m) by positivity)
  exact Real.rpow_lt_rpow (by positivity) hbase_lt (by norm_num)

/-- Connection to the microcanonical ensemble: any given singleton microcanonical
shell `{x}` (modeling a non-degenerate Fermi-sphere ground state once uniqueness
is supplied) has zero Gibbs entropy. -/
theorem groundState_shellEntropy_zero {α : Type*} (k : ℝ) (x : α) :
    shellEntropy k ({x} : Finset α) = 0 := by
  rw [boltzmann_entropy (Finset.singleton_nonempty x) k, Finset.card_singleton]
  simp

/-! ## Zero-temperature mean energy, degeneracy pressure and bulk modulus -/

/-- Zero-temperature mean energy `U₀ = ∫₀^{εF} ε g(ε) dε`. -/
def groundEnergy (gs V hbar m εF : ℝ) : ℝ := ∫ ε in (0 : ℝ)..εF, ε * dos gs V hbar m ε

private theorem rpow_three_halves (ε : ℝ) (hε : 0 ≤ ε) :
    ε * ε ^ (1 / 2 : ℝ) = ε ^ (3 / 2 : ℝ) := by
  rcases eq_or_lt_of_le hε with h | h
  · rw [← h, Real.zero_rpow (by norm_num), Real.zero_rpow (by norm_num), mul_zero]
  · rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add h, Real.rpow_one]

/-- The zero-temperature mean energy is `(2/5) C₃ ε_F^{5/2}`, by a genuine interval
integral of `ε · C₃ ε^{1/2}`. -/
theorem groundEnergy_eq (gs V hbar m : ℝ) {εF : ℝ} (hεF : 0 ≤ εF) :
    groundEnergy gs V hbar m εF = 2 / 5 * dosCoeff gs V hbar m * εF ^ (5 / 2 : ℝ) := by
  have hcongr : (∫ ε in (0 : ℝ)..εF, ε * dos gs V hbar m ε)
      = ∫ ε in (0 : ℝ)..εF, dosCoeff gs V hbar m * ε ^ (3 / 2 : ℝ) := by
    apply intervalIntegral.integral_congr
    intro ε hε
    rw [uIcc_of_le hεF] at hε
    simp only [dos]
    rw [← rpow_three_halves ε hε.1]
    ring
  rw [groundEnergy, hcongr, intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl (by norm_num))]
  have h0 : (0 : ℝ) ^ (3 / 2 + 1 : ℝ) = 0 := Real.zero_rpow (by norm_num)
  rw [h0, show (3 / 2 + 1 : ℝ) = 5 / 2 by norm_num, sub_zero]
  ring

/-- `U₀ = (3/5) N ε_F`: the ground-state energy per particle is `3/5` of the Fermi energy. -/
theorem groundEnergy_eq_three_fifths (gs V hbar m n : ℝ) (hgs : 0 < gs) (hhbar : 0 < hbar)
    (hm : 0 < m) (hn : 0 < n) :
    groundEnergy gs V hbar m (fermiEnergy gs hbar m n)
      = 3 / 5 * (n * V) * fermiEnergy gs hbar m n := by
  have hfe : 0 ≤ fermiEnergy gs hbar m n := (fermiEnergy_pos hgs hhbar hm hn).le
  have hN : 2 / 3 * dosCoeff gs V hbar m * fermiEnergy gs hbar m n ^ (3 / 2 : ℝ) = n * V := by
    rw [← numberBelow_eq]; exact numberBelow_fermiEnergy gs V hbar m n hgs hhbar hm hn
  have h52 : fermiEnergy gs hbar m n ^ (5 / 2 : ℝ)
      = fermiEnergy gs hbar m n ^ (3 / 2 : ℝ) * fermiEnergy gs hbar m n := by
    rw [show (5 / 2 : ℝ) = 3 / 2 + 1 by norm_num, Real.rpow_add' hfe (by norm_num), Real.rpow_one]
  rw [groundEnergy_eq gs V hbar m hfe, h52, ← hN]
  ring

/-- The volume-independent amplitude of `U₀(V)` at fixed particle number `N`. -/
def pressureAmp (gs hbar m N : ℝ) : ℝ :=
  3 / 5 * N * (hbar ^ 2 / (2 * m)) * (6 * π ^ 2 * N / gs) ^ (2 / 3 : ℝ)

/-- Fermi energy of `N` particles in volume `V` (density `n = N/V`). -/
def fermiEnergyOfVol (gs hbar m N V : ℝ) : ℝ := fermiEnergy gs hbar m (N / V)

/-- Zero-temperature energy `U₀ = (3/5) N ε_F` as a function of volume at fixed `N`. -/
def groundEnergyOfVol (gs hbar m N V : ℝ) : ℝ := 3 / 5 * N * fermiEnergyOfVol gs hbar m N V

/-- Zero-temperature degeneracy pressure `P₀ = -∂U₀/∂V`. -/
def degeneracyPressure (gs hbar m N V : ℝ) : ℝ := -deriv (groundEnergyOfVol gs hbar m N) V

/-- Zero-temperature bulk modulus `B₀ = -V ∂P₀/∂V`. -/
def bulkModulus (gs hbar m N V : ℝ) : ℝ := -V * deriv (degeneracyPressure gs hbar m N) V

/-- Positive amplitude of the pressure law. -/
theorem pressureAmp_pos {gs hbar m N : ℝ} (hgs : 0 < gs) (hhbar : 0 < hbar) (hm : 0 < m)
    (hN : 0 < N) : 0 < pressureAmp gs hbar m N := by
  unfold pressureAmp; positivity

/-- `U₀(V) = A · V^{-2/3}`: the zero-temperature energy scales as `V^{-2/3}` at fixed `N`. -/
theorem groundEnergyOfVol_eq {gs hbar m N V : ℝ} (hgs : 0 < gs) (hN : 0 < N) (hV : 0 < V) :
    groundEnergyOfVol gs hbar m N V = pressureAmp gs hbar m N * V ^ (-(2 / 3) : ℝ) := by
  unfold groundEnergyOfVol fermiEnergyOfVol fermiEnergy pressureAmp
  rw [show 6 * π ^ 2 * (N / V) / gs = 6 * π ^ 2 * N / gs * V⁻¹ by ring,
    Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow hV.le, ← Real.rpow_neg hV.le]
  ring

private theorem groundEnergyOfVol_hasDerivAt {gs hbar m N : ℝ} (hgs : 0 < gs) (hN : 0 < N)
    {V : ℝ} (hV : 0 < V) :
    HasDerivAt (groundEnergyOfVol gs hbar m N)
      (pressureAmp gs hbar m N * (-(2 / 3)) * V ^ (-(2 / 3) - 1 : ℝ)) V := by
  have key : HasDerivAt (fun v => pressureAmp gs hbar m N * v ^ (-(2 / 3) : ℝ))
      (pressureAmp gs hbar m N * (-(2 / 3)) * V ^ (-(2 / 3) - 1 : ℝ)) V := by
    have h := (Real.hasDerivAt_rpow_const (x := V) (p := (-(2 / 3) : ℝ))
      (Or.inl hV.ne')).const_mul (pressureAmp gs hbar m N)
    convert h using 1
    ring
  refine key.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds hV] with v hv using groundEnergyOfVol_eq hgs hN hv

private theorem degeneracyPressure_closed {gs hbar m N : ℝ} (hgs : 0 < gs) (hN : 0 < N)
    {V : ℝ} (hV : 0 < V) :
    degeneracyPressure gs hbar m N V =
      pressureAmp gs hbar m N * (2 / 3) * V ^ (-(2 / 3) - 1 : ℝ) := by
  rw [degeneracyPressure, (groundEnergyOfVol_hasDerivAt hgs hN hV).deriv]; ring

/-- `P₀ = (2/3) U₀ / V`: the degeneracy pressure is two-thirds of the energy density. -/
theorem degeneracyPressure_eq {gs hbar m N : ℝ} (hgs : 0 < gs) (hN : 0 < N) {V : ℝ} (hV : 0 < V) :
    degeneracyPressure gs hbar m N V = 2 / 3 * groundEnergyOfVol gs hbar m N V / V := by
  rw [degeneracyPressure_closed hgs hN hV, groundEnergyOfVol_eq hgs hN hV]
  have hVV : V ^ (-(2 / 3) - 1 : ℝ) = V ^ (-(2 / 3) : ℝ) * V⁻¹ := by
    rw [show (-(2 / 3) - 1 : ℝ) = -(2 / 3) + (-1) by ring, Real.rpow_add hV]
    congr 1
    rw [show (-1 : ℝ) = -(1 : ℝ) by norm_num, Real.rpow_neg hV.le, Real.rpow_one]
  rw [hVV]; field_simp

/-- Positivity of degeneracy pressure. -/
theorem degeneracyPressure_pos {gs hbar m N : ℝ} (hgs : 0 < gs) (hhbar : 0 < hbar) (hm : 0 < m)
    (hN : 0 < N) {V : ℝ} (hV : 0 < V) : 0 < degeneracyPressure gs hbar m N V := by
  rw [degeneracyPressure_closed hgs hN hV]
  have hA := pressureAmp_pos hgs hhbar hm hN
  positivity

/-- `P₀ = (2/5) n ε_F` with `n = N/V`: the degeneracy pressure in terms of density. -/
theorem degeneracyPressure_eq_density {gs hbar m N : ℝ} (hgs : 0 < gs) (hN : 0 < N) {V : ℝ}
    (hV : 0 < V) : degeneracyPressure gs hbar m N V
      = 2 / 5 * (N / V) * fermiEnergy gs hbar m (N / V) := by
  rw [degeneracyPressure_eq hgs hN hV, groundEnergyOfVol, fermiEnergyOfVol]
  field_simp

private theorem degeneracyPressure_eventuallyEq {gs hbar m N : ℝ} (hgs : 0 < gs) (hN : 0 < N)
    {V : ℝ} (hV : 0 < V) : degeneracyPressure gs hbar m N =ᶠ[𝓝 V]
      fun v => pressureAmp gs hbar m N * (2 / 3) * v ^ (-(2 / 3) - 1 : ℝ) := by
  filter_upwards [lt_mem_nhds hV] with v hv using degeneracyPressure_closed hgs hN hv

private theorem degeneracyPressure_hasDerivAt {gs hbar m N : ℝ} (hgs : 0 < gs) (hN : 0 < N)
    {V : ℝ} (hV : 0 < V) :
    HasDerivAt (degeneracyPressure gs hbar m N)
      (pressureAmp gs hbar m N * (2 / 3) * (-(2 / 3) - 1) * V ^ (-(2 / 3) - 1 - 1 : ℝ)) V := by
  have h := (Real.hasDerivAt_rpow_const (x := V) (p := (-(2 / 3) - 1 : ℝ))
    (Or.inl hV.ne')).const_mul (pressureAmp gs hbar m N * (2 / 3))
  have h2 := h.congr_of_eventuallyEq (degeneracyPressure_eventuallyEq hgs hN hV)
  convert h2 using 1
  ring

/-- `B₀ = (5/3) P₀`: the bulk modulus is five-thirds of the degeneracy pressure. -/
theorem bulkModulus_eq {gs hbar m N : ℝ} (hgs : 0 < gs) (hN : 0 < N) {V : ℝ} (hV : 0 < V) :
    bulkModulus gs hbar m N V = 5 / 3 * degeneracyPressure gs hbar m N V := by
  rw [bulkModulus, (degeneracyPressure_hasDerivAt hgs hN hV).deriv,
    degeneracyPressure_closed hgs hN hV]
  have hVV : V * V ^ (-(2 / 3) - 1 - 1 : ℝ) = V ^ (-(2 / 3) - 1 : ℝ) := by
    rw [mul_comm, ← Real.rpow_add_one hV.ne', show (-(2 / 3) - 1 - 1 + 1 : ℝ) =
      -(2 / 3) - 1 by ring]
  rw [show -V * (pressureAmp gs hbar m N * (2 / 3) * (-(2 / 3) - 1) * V ^ (-(2 / 3) - 1 - 1 : ℝ))
      = pressureAmp gs hbar m N * (2 / 3) * (5 / 3) * (V * V ^ (-(2 / 3) - 1 - 1 : ℝ)) by ring, hVV]
  ring

/-- Positivity of the bulk modulus. -/
theorem bulkModulus_pos {gs hbar m N : ℝ} (hgs : 0 < gs) (hhbar : 0 < hbar) (hm : 0 < m)
    (hN : 0 < N) {V : ℝ} (hV : 0 < V) : 0 < bulkModulus gs hbar m N V := by
  rw [bulkModulus_eq hgs hN hV]
  have := degeneracyPressure_pos hgs hhbar hm hN hV
  linarith

/-! ## Fermi–Dirac distribution -/

/-- Fermi–Dirac occupation `f(ε) = (exp((ε-μ)/(k_B T)) + 1)⁻¹`. -/
def fermiDirac (μ kB T ε : ℝ) : ℝ := (Real.exp ((ε - μ) / (kB * T)) + 1)⁻¹

/-- The Fermi–Dirac occupation is positive. -/
theorem fermiDirac_pos (μ kB T ε : ℝ) : 0 < fermiDirac μ kB T ε := by
  unfold fermiDirac
  have := Real.exp_pos ((ε - μ) / (kB * T))
  positivity

/-- The Fermi–Dirac occupation is less than one. -/
theorem fermiDirac_lt_one (μ kB T ε : ℝ) : fermiDirac μ kB T ε < 1 := by
  unfold fermiDirac
  have hx := Real.exp_pos ((ε - μ) / (kB * T))
  have h := inv_strictAntiOn (Set.mem_Ioi.mpr one_pos)
    (Set.mem_Ioi.mpr (by linarith : (0 : ℝ) < Real.exp ((ε - μ) / (kB * T)) + 1))
    (by linarith : (1 : ℝ) < Real.exp ((ε - μ) / (kB * T)) + 1)
  simpa using h

/-- The occupation lies strictly between empty and full. -/
theorem fermiDirac_mem_Ioo (μ kB T ε : ℝ) : fermiDirac μ kB T ε ∈ Set.Ioo 0 1 :=
  ⟨fermiDirac_pos μ kB T ε, fermiDirac_lt_one μ kB T ε⟩

/-- At the chemical potential the level is half filled. -/
theorem fermiDirac_apply_mu (μ kB T : ℝ) : fermiDirac μ kB T μ = 1 / 2 := by
  unfold fermiDirac
  rw [sub_self, zero_div, Real.exp_zero]
  norm_num

/-- Particle–hole symmetry: `f(μ+x) + f(μ-x) = 1`. -/
theorem fermiDirac_symm (μ kB T x : ℝ) :
    fermiDirac μ kB T (μ + x) + fermiDirac μ kB T (μ - x) = 1 := by
  unfold fermiDirac
  rw [show (μ + x - μ) / (kB * T) = x / (kB * T) by ring,
    show (μ - x - μ) / (kB * T) = -(x / (kB * T)) by ring, Real.exp_neg]
  have _hu : 0 < Real.exp (x / (kB * T)) := Real.exp_pos _
  have h3 : Real.exp (x / (kB * T)) + 1 ≠ 0 := by positivity
  have _h4 : (Real.exp (x / (kB * T)))⁻¹ + 1 ≠ 0 := by positivity
  field_simp
  ring

/-- The occupation strictly decreases with energy (at positive temperature). -/
theorem fermiDirac_strictAnti {kB T : ℝ} (hkB : 0 < kB) (hT : 0 < T) (μ : ℝ) :
    StrictAnti (fermiDirac μ kB T) := by
  intro a b hab
  have hkT : 0 < kB * T := mul_pos hkB hT
  have hmono : (a - μ) / (kB * T) < (b - μ) / (kB * T) :=
    (div_lt_div_iff_of_pos_right hkT).mpr (by linarith)
  unfold fermiDirac
  have ha0 : (0 : ℝ) < Real.exp ((a - μ) / (kB * T)) + 1 := by positivity
  have hlt : Real.exp ((a - μ) / (kB * T)) + 1 < Real.exp ((b - μ) / (kB * T)) + 1 := by
    have := Real.exp_lt_exp.mpr hmono; linarith
  exact inv_strictAntiOn (Set.mem_Ioi.mpr ha0)
    (Set.mem_Ioi.mpr (by linarith)) hlt

private theorem arg_tendsto_atBot {kB μ ε : ℝ} (hkB : 0 < kB) (hε : ε < μ) :
    Tendsto (fun T : ℝ => (ε - μ) / (kB * T)) (𝓝[>] 0) atBot := by
  have hc : (ε - μ) / kB < 0 := div_neg_of_neg_of_pos (by linarith) hkB
  refine ((tendsto_const_mul_atBot_of_neg hc).mpr tendsto_inv_nhdsGT_zero).congr fun T => ?_
  rw [← div_eq_mul_inv, div_div]

private theorem arg_tendsto_atTop {kB μ ε : ℝ} (hkB : 0 < kB) (hε : μ < ε) :
    Tendsto (fun T : ℝ => (ε - μ) / (kB * T)) (𝓝[>] 0) atTop := by
  have hc : 0 < (ε - μ) / kB := div_pos (by linarith) hkB
  refine (Tendsto.const_mul_atTop hc tendsto_inv_nhdsGT_zero).congr fun T => ?_
  rw [← div_eq_mul_inv, div_div]

/-- As `T → 0⁺`, levels below the chemical potential become fully occupied. -/
theorem fermiDirac_tendsto_one_of_lt {kB : ℝ} (hkB : 0 < kB) (μ ε : ℝ) (hε : ε < μ) :
    Tendsto (fun T => fermiDirac μ kB T ε) (𝓝[>] 0) (𝓝 1) := by
  have hexp : Tendsto (fun T : ℝ => Real.exp ((ε - μ) / (kB * T)) + 1) (𝓝[>] 0) (𝓝 (0 + 1)) :=
    (Real.tendsto_exp_atBot.comp (arg_tendsto_atBot hkB hε)).add_const 1
  have h := hexp.inv₀ (by norm_num)
  simpa [fermiDirac] using h

/-- As `T → 0⁺`, levels above the chemical potential become empty. -/
theorem fermiDirac_tendsto_zero_of_gt {kB : ℝ} (hkB : 0 < kB) (μ ε : ℝ) (hε : μ < ε) :
    Tendsto (fun T => fermiDirac μ kB T ε) (𝓝[>] 0) (𝓝 0) := by
  have hexp : Tendsto (fun T : ℝ => Real.exp ((ε - μ) / (kB * T)) + 1) (𝓝[>] 0) atTop :=
    tendsto_atTop_add_const_right _ 1 (Real.tendsto_exp_atTop.comp (arg_tendsto_atTop hkB hε))
  have h := tendsto_inv_atTop_zero.comp hexp
  simpa [fermiDirac, Function.comp_def] using h

/-! ## Sommerfeld integral and the low-temperature heat capacity -/

/-- Basel's problem shifted to start at `n = 1`: `∑ 1/(n+1)² = π²/6`. -/
private theorem hasSum_zeta_two' : HasSum (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2) (π ^ 2 / 6) := by
  have key : HasSum (fun n : ℕ => 1 / (n : ℝ) ^ 2)
      (π ^ 2 / 6 + ∑ i ∈ Finset.range 1, 1 / (i : ℝ) ^ 2) := by
    simpa using hasSum_zeta_two
  have h := (hasSum_nat_add_iff (f := fun n : ℕ => 1 / (n : ℝ) ^ 2) 1).mpr key
  have hfun : (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2)
      = fun n : ℕ => 1 / ((n + 1 : ℕ) : ℝ) ^ 2 := by
    funext n; push_cast; ring
  rw [hfun]; exact h

/-- The alternating zeta value `∑ (-1)ⁿ/(n+1)² = π²/12`, from Basel's `ζ(2) = π²/6`. -/
private theorem hasSum_alt_zeta_two :
    HasSum (fun n : ℕ => (-1 : ℝ) ^ n / ((n : ℝ) + 1) ^ 2) (π ^ 2 / 12) := by
  have hc := hasSum_zeta_two'
  have hodd : HasSum (fun k : ℕ =>
      (1 - (-1 : ℝ) ^ (2 * k + 1)) / (((2 * k + 1 : ℕ) : ℝ) + 1) ^ 2) (π ^ 2 / 12) := by
    have h := hc.mul_left (1 / 2 : ℝ)
    rw [show (1 / 2 : ℝ) * (π ^ 2 / 6) = π ^ 2 / 12 by ring] at h
    have hfun : (fun k : ℕ => (1 - (-1 : ℝ) ^ (2 * k + 1)) / (((2 * k + 1 : ℕ) : ℝ) + 1) ^ 2)
        = fun k : ℕ => (1 / 2 : ℝ) * (1 / ((k : ℝ) + 1) ^ 2) := by
      funext k
      have hpow : (-1 : ℝ) ^ (2 * k + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
      have _hk : ((k : ℝ) + 1) ^ 2 ≠ 0 := by positivity
      rw [hpow]; push_cast
      rw [show (2 * (k : ℝ) + 1 + 1) = 2 * ((k : ℝ) + 1) by ring, mul_pow]
      field_simp
      ring
    rw [hfun]; exact h
  have heven : HasSum (fun k : ℕ =>
      (1 - (-1 : ℝ) ^ (2 * k)) / (((2 * k : ℕ) : ℝ) + 1) ^ 2) 0 := by
    have hfun : (fun k : ℕ => (1 - (-1 : ℝ) ^ (2 * k)) / (((2 * k : ℕ) : ℝ) + 1) ^ 2)
        = fun _ : ℕ => (0 : ℝ) := by
      funext k
      have hpow : (-1 : ℝ) ^ (2 * k) = 1 := by rw [pow_mul]; norm_num
      rw [hpow]; simp
    rw [hfun]; exact hasSum_zero
  have hd : HasSum (fun n : ℕ => (1 - (-1 : ℝ) ^ n) / ((n : ℝ) + 1) ^ 2) (0 + π ^ 2 / 12) :=
    HasSum.even_add_odd heven hodd
  have hb := hc.sub hd
  rw [show π ^ 2 / 6 - (0 + π ^ 2 / 12) = π ^ 2 / 12 by ring] at hb
  have hfun : (fun n : ℕ =>
      1 / ((n : ℝ) + 1) ^ 2 - (1 - (-1 : ℝ) ^ n) / ((n : ℝ) + 1) ^ 2)
      = fun n : ℕ => (-1 : ℝ) ^ n / ((n : ℝ) + 1) ^ 2 := by
    funext n
    have _hk : ((n : ℝ) + 1) ^ 2 ≠ 0 := by positivity
    field_simp
    ring
  rw [hfun] at hb
  exact hb

/-- The `n`-th Laplace moment `∫₀^∞ x e^{-(n+1)x} dx = 1/(n+1)²`, via the Gamma integral. -/
private theorem term_base_integral (n : ℕ) :
    ∫ x in Ioi (0 : ℝ), x * Real.exp (-(((n : ℝ) + 1) * x)) = 1 / ((n : ℝ) + 1) ^ 2 := by
  have hr : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hint : (∫ x in Ioi (0 : ℝ), x * Real.exp (-(((n : ℝ) + 1) * x)))
      = ∫ x in Ioi (0 : ℝ), x ^ ((2 : ℝ) - 1) * Real.exp (-(((n : ℝ) + 1) * x)) := by
    refine setIntegral_congr_fun measurableSet_Ioi (fun x _hx => ?_)
    rw [show ((2 : ℝ) - 1) = 1 by norm_num, Real.rpow_one]
  rw [hint, integral_rpow_mul_exp_neg_mul_Ioi (by norm_num) hr, Real.Gamma_two, mul_one,
    show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, div_pow, one_pow]

private theorem term_integrableOn (n : ℕ) :
    IntegrableOn (fun x : ℝ => x * Real.exp (-(((n : ℝ) + 1) * x))) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := 1) (b := (n : ℝ) + 1)
    (by norm_num) one_pos (by positivity)
  refine h.congr_fun (fun x _hx => ?_) measurableSet_Ioi
  simp only [Real.rpow_one, neg_mul]

/-- The signed per-term integral `∫₀^∞ (-1)ⁿ x e^{-(n+1)x} dx = (-1)ⁿ/(n+1)²`. -/
private theorem term_integral (n : ℕ) :
    ∫ x in Ioi (0 : ℝ), (-1 : ℝ) ^ n * (x * Real.exp (-(((n : ℝ) + 1) * x)))
      = (-1 : ℝ) ^ n / ((n : ℝ) + 1) ^ 2 := by
  rw [integral_const_mul, term_base_integral n, mul_one_div]

private theorem term_norm_integral (n : ℕ) :
    ∫ x in Ioi (0 : ℝ), ‖(-1 : ℝ) ^ n * (x * Real.exp (-(((n : ℝ) + 1) * x)))‖
      = 1 / ((n : ℝ) + 1) ^ 2 := by
  rw [← term_base_integral n]
  refine setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
  have hx0 : (0 : ℝ) < x := hx
  rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Real.norm_eq_abs,
    abs_of_nonneg (by positivity)]

/-- Geometric expansion: for `x > 0` the integrand sums to `x/(eˣ+1)`. -/
private theorem term_tsum (x : ℝ) (hx : 0 < x) :
    ∑' n : ℕ, (-1 : ℝ) ^ n * (x * Real.exp (-(((n : ℝ) + 1) * x))) = x / (Real.exp x + 1) := by
  have hξ : ‖(-Real.exp (-x))‖ < 1 := by
    rw [norm_neg, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_lt_one_iff.mpr (by linarith)
  have hterm : ∀ n : ℕ, (-1 : ℝ) ^ n * (x * Real.exp (-(((n : ℝ) + 1) * x)))
      = x * Real.exp (-x) * (-Real.exp (-x)) ^ n := by
    intro n
    have he : Real.exp (-(((n : ℝ) + 1) * x)) = Real.exp (-x) * Real.exp (-x) ^ n := by
      rw [← Real.exp_natCast_mul, ← Real.exp_add]
      congr 1; ring
    rw [he, show (-Real.exp (-x)) ^ n = (-1 : ℝ) ^ n * Real.exp (-x) ^ n by
      rw [← neg_one_mul, mul_pow]]
    ring
  rw [tsum_congr hterm, tsum_mul_left, tsum_geometric_of_norm_lt_one hξ, sub_neg_eq_add,
    Real.exp_neg]
  have _hE : (0 : ℝ) < Real.exp x := Real.exp_pos x
  have hE1 : Real.exp x + 1 ≠ 0 := by positivity
  field_simp

/-- **Sommerfeld integral.** `∫₀^∞ x/(eˣ+1) dx = π²/12`, by termwise integration of the
geometric expansion `1/(eˣ+1) = ∑ (-1)ⁿ e^{-(n+1)x}` against the alternating zeta value. -/
theorem sommerfeld_integral :
    ∫ x in Ioi (0 : ℝ), x / (Real.exp x + 1) = π ^ 2 / 12 := by
  have hswap := integral_tsum_of_summable_integral_norm
    (F := fun (n : ℕ) (x : ℝ) => (-1 : ℝ) ^ n * (x * Real.exp (-(((n : ℝ) + 1) * x))))
    (μ := volume.restrict (Ioi 0))
    (fun n => (term_integrableOn n).const_mul ((-1 : ℝ) ^ n))
    (by
      have hfun : (fun n : ℕ => ∫ x, ‖(-1 : ℝ) ^ n * (x * Real.exp (-(((n : ℝ) + 1) * x)))‖
          ∂volume.restrict (Ioi 0)) = fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2 :=
        funext term_norm_integral
      rw [hfun]; exact hasSum_zeta_two'.summable)
  have hpt : (∫ x in Ioi (0 : ℝ), x / (Real.exp x + 1))
      = ∫ x in Ioi (0 : ℝ), ∑' n : ℕ, (-1 : ℝ) ^ n * (x * Real.exp (-(((n : ℝ) + 1) * x))) :=
    setIntegral_congr_fun measurableSet_Ioi (fun x hx => (term_tsum x hx).symm)
  rw [hpt, ← hswap, tsum_congr (fun n => term_integral n)]
  exact hasSum_alt_zeta_two.tsum_eq

/-- The density of states is positive at positive energies. -/
theorem dos_pos {gs V hbar m εF : ℝ} (hgs : 0 < gs) (hV : 0 < V) (hhbar : 0 < hbar) (hm : 0 < m)
    (hεF : 0 < εF) : 0 < dos gs V hbar m εF := by
  rw [dos]
  have := dosCoeff_pos hgs hV hhbar hm
  positivity

/-- Standard leading-order Sommerfeld linear heat-capacity ansatz
`C_lin(T) = (π²/3) k_B² g(ε_F) T` (taken directly as a closed-form definition
rather than derived from a fixed-`N` finite-temperature energy `U(T)`). -/
def heatCapacityLowT (gs V hbar m kB εF T : ℝ) : ℝ :=
  π ^ 2 / 3 * kB ^ 2 * dos gs V hbar m εF * T

/-- The predefined linear ansatz `heatCapacityLowT` has constant temperature derivative
`(π²/3) k_B² g(ε_F)`, proportional to the density of states at the Fermi level. -/
theorem heatCapacityLowT_hasDerivAt (gs V hbar m kB εF T : ℝ) :
    HasDerivAt (fun t => heatCapacityLowT gs V hbar m kB εF t)
      (π ^ 2 / 3 * kB ^ 2 * dos gs V hbar m εF) T := by
  have h := (hasDerivAt_id T).const_mul (π ^ 2 / 3 * kB ^ 2 * dos gs V hbar m εF)
  simpa [heatCapacityLowT] using h

/-- The Sommerfeld heat capacity strictly increases with temperature. -/
theorem heatCapacityLowT_strictMono {gs V hbar m kB εF : ℝ} (hgs : 0 < gs) (hV : 0 < V)
    (hhbar : 0 < hbar) (hm : 0 < m) (hkB : 0 < kB) (hεF : 0 < εF) :
    StrictMono (fun T => heatCapacityLowT gs V hbar m kB εF T) := by
  have hd := dos_pos hgs hV hhbar hm hεF
  have hC : 0 < π ^ 2 / 3 * kB ^ 2 * dos gs V hbar m εF := by positivity
  intro a b hab
  simp only [heatCapacityLowT]
  exact mul_lt_mul_of_pos_left hab hC

/-- Equivalent form `C_V = (π²/2) N k_B (k_B T / ε_F)` with `N = ∫₀^{ε_F} g`. -/
theorem heatCapacityLowT_eq_number_form {gs V hbar m kB εF : ℝ} (hεF : 0 < εF) (T : ℝ) :
    heatCapacityLowT gs V hbar m kB εF T
      = π ^ 2 / 2 * numberBelow gs V hbar m εF * kB * (kB * T / εF) := by
  rw [heatCapacityLowT, numberBelow_eq, dos]
  have h32 : εF ^ (3 / 2 : ℝ) = εF ^ (1 / 2 : ℝ) * εF := by
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.rpow_add' hεF.le (by norm_num),
      Real.rpow_one]
  rw [h32]
  have hεF' : εF ≠ 0 := hεF.ne'
  field_simp

/-- The Sommerfeld coefficient `π²/3` in `heatCapacityLowT` equals
`4 · ∫₀^∞ x/(eˣ+1) dx`, verified from the exact Sommerfeld integral. -/
theorem heatCapacityLowT_coeff_eq_sommerfeld :
    (π ^ 2 / 3 : ℝ) = 4 * ∫ x in Ioi (0 : ℝ), x / (Real.exp x + 1) := by
  rw [sommerfeld_integral]; ring

end

end FormalChem.StatisticalMechanics.FermiGas
