module

public import Chemlib.Foundations.QuantityBridge
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Beta decay and electron capture

Masses are rest energies (c = 1). Atomic bookkeeping neglects electronic
binding, vacancy energies and nuclear excitation. Neutrinos are massless.
An open channel has strictly positive available kinetic energy.

The endpoint energy balance uses the recoil at the endpoint. For a parent
at rest the two-body mass shell gives that recoil explicitly. Spectral means
below neglect recoil and Coulomb distortion. In scaled lepton momentum u,
the allowed phase space is proportional to u^2 du times the squared neutrino
energy. Linear and quadratic kinetic energy dispersions describe the
ultrarelativistic and nonrelativistic approximations, respectively.

## BetaDecayEnergeticsModel

- **Premise structure**: `BetaDecayEnergeticsModel` carries a positive light speed in SI
  coordinates.
- **Physical idealizations**: Atomic masses omit binding corrections and neutrinos are massless.
- **Validity regime**: Use rest masses and a common inertial frame for the energy balance.
- **Failure modes**: Zero light speed loses the sign of a mass defect.
- **Regime-independent results**: The conversion is linear for signed mass differences.

## Physical Scope
- Quantities use the units and types declared by this module.
- Positivity and regularity hypotheses mark its admissible regime.
- Equations follow the stated coordinates and constitutive conventions.
- Results cover the finite or asymptotic regime in their hypotheses.
- Behavior outside those hypotheses is not inferred by these results.
-/

@[expose] public section

noncomputable section

namespace FormalChem.NuclearAndRadiochemistry.BetaDecayEnergetics

/-- Neutral atom assembled from a nucleus and its electrons. -/
def atom (nucleus electron : ℝ) (charge : ℕ) : ℝ :=
  nucleus + charge * electron

/-- Rest energy released from the initial and final massive particles. -/
def release (initial final : ℝ) : ℝ := initial - final

/-- Atomic mass difference for beta-minus decay. -/
theorem betaMinus_atomic (p d m : ℝ) (z : ℕ) :
    release p (d + m) = atom p m z - atom d m (z + 1) := by
  simp [release, atom, Nat.cast_add]
  ring

/-- Subtract two electron masses from the atomic mass difference for positron emission. -/
theorem betaPlus_atomic (p d m : ℝ) (z : ℕ) :
    release p (d + m) = atom p m (z + 1) - atom d m z - 2 * m := by
  simp [release, atom, Nat.cast_add]
  ring

/-- Capture energy equals the atomic mass difference. -/
theorem capture_atomic (p d m : ℝ) (z : ℕ) :
    release (p + m) d = atom p m (z + 1) - atom d m z := by
  simp [release, atom, Nat.cast_add]
  ring

/-- Beta-minus decay requires a lighter daughter atom. -/
theorem betaMinus_open_iff (p d m : ℝ) (z : ℕ) :
    0 < release p (d + m) ↔ atom d m (z + 1) < atom p m z := by
  rw [betaMinus_atomic p d m z, sub_pos]

/-- Capture requires a lighter daughter atom. -/
theorem capture_open_iff (p d m : ℝ) (z : ℕ) :
    0 < release (p + m) d ↔ atom d m z < atom p m (z + 1) := by
  rw [capture_atomic p d m z, sub_pos]

/-- Positron emission requires a mass excess above two electron masses. -/
theorem betaPlus_open_iff (p d m : ℝ) (z : ℕ) :
    0 < release p (d + m) ↔ 2 * m < atom p m (z + 1) - atom d m z := by
  rw [betaPlus_atomic p d m z, sub_pos]

/-- Mass window allowing capture alone. -/
theorem capture_only_iff (p d m : ℝ) (z : ℕ) :
    (0 < release (p + m) d ∧ ¬ 0 < release p (d + m)) ↔
      atom p m (z + 1) - atom d m z ∈ Set.Ioc 0 (2 * m) := by
  rw [capture_atomic p d m z, betaPlus_open_iff p d m z, not_lt]
  rfl

/-- An open positron channel implies an open capture channel. -/
theorem betaPlus_implies_capture {p d m : ℝ} (hm : 0 < m)
    (hp : 0 < release p (d + m)) : 0 < release (p + m) d := by
  unfold release at *
  linarith

/-- Energy allocations with a specified daughter recoil and a massless neutrino. -/
def energiesAtRecoil (q recoil : ℝ) : Set ℝ :=
  {t | 0 ≤ t ∧ ∃ nu : ℝ, 0 ≤ nu ∧ t + nu + recoil = q}

/-- Allowed energy interval at fixed recoil. -/
theorem energiesAtRecoil_interval (q recoil : ℝ) :
    energiesAtRecoil q recoil = Set.Icc 0 (q - recoil) := by
  ext t
  constructor
  · rintro ⟨ht, nu, hn, h⟩
    exact ⟨ht, by linarith⟩
  · rintro ⟨ht, hu⟩
    exact ⟨ht, q - recoil - t, by linarith, by ring⟩

/-- Recoil reduces the endpoint by its energy. -/
theorem endpoint_at_recoil {q recoil : ℝ} (hr : recoil ≤ q) :
    IsGreatest (energiesAtRecoil q recoil) (q - recoil) := by
  rw [energiesAtRecoil_interval]
  exact ⟨⟨sub_nonneg.mpr hr, le_rfl⟩, fun _ h => h.2⟩

/-- In the parent rest frame the unobserved daughter-neutrino system has
nonnegative energy and invariant mass at least the daughter mass. The
subtracted momentum squared follows from the charged lepton mass shell. -/
def restFrameEnergies (p d m : ℝ) : Set ℝ :=
  {t | 0 ≤ t ∧ 0 ≤ p - (m + t) ∧
    d^2 ≤ (p - (m + t))^2 - ((m + t)^2 - m^2)}

/-- The largest kinetic energy saturates the daughter mass shell, so the
neutrino can have zero energy there. The recoil is q*(q+2*m)/(2*p). -/
theorem endpoint_recoil_mass_shell {p d m : ℝ} (hp : 0 < p) (hd : 0 ≤ d)
    (hm : 0 ≤ m) (hq : d + m ≤ p) :
    let q := release p (d + m)
    let r := q * (q + 2 * m) / (2 * p)
    IsGreatest (restFrameEnergies p d m) (q - r) ∧
      (d + r)^2 - d^2 = (m + (q - r))^2 - m^2 := by
  let q := release p (d + m)
  let r := q * (q + 2 * m) / (2 * p)
  change IsGreatest (restFrameEnergies p d m) (q - r) ∧ _
  have balance : q = p - (d + m) := rfl
  have q0 : 0 ≤ q := by linarith
  have r0 : 0 ≤ r := by dsimp only [r]; positivity
  have eqr : r * (2 * p) = q * (q + 2 * m) := by
    exact div_mul_cancel₀ _ (by positivity)
  have nonneg : 0 ≤ (q - r) * (2 * p) := by
    nlinarith only [eqr, mul_nonneg q0 (show 0 ≤ 2*p - q - 2*m by linarith)]
  have shell : (d + r)^2 - d^2 = (m + (q - r))^2 - m^2 := by
    rw [balance] at eqr ⊢
    nlinarith only [eqr]
  refine ⟨⟨⟨nonneg_of_mul_nonneg_left nonneg (by positivity : 0 < 2*p), ?_, ?_⟩, ?_⟩, shell⟩
  · linarith
  · rw [show p - (m + (q - r)) = d + r by linarith]
    linarith only [shell]
  · rintro t ⟨_, _, ht⟩
    apply le_of_mul_le_mul_right (a := 2*p) _ (by positivity)
    rw [balance] at eqr ⊢
    nlinarith only [ht, eqr]

/-- Expectation of kinetic energy in the dimensionless momentum variable. -/
def meanEnergy (kinetic density : ℝ → ℝ) : ℝ :=
  (∫ u in (0:ℝ)..1, kinetic u * density u) / (∫ u in (0:ℝ)..1, density u)

/-- Scaling kinetic energies at fixed normalized spectral shape scales their mean. -/
theorem meanEnergy_fixed_shape (e : ℝ) (fraction density : ℝ → ℝ) :
    meanEnergy (fun u => e * fraction u) density = e * meanEnergy fraction density := by
  simp only [meanEnergy, mul_assoc, intervalIntegral.integral_const_mul]
  ring

/-- With kinetic fraction u^n the neutrino carries fraction 1-u^n.
The constant a absorbs momentum and energy scales and the matrix element. -/
def phaseWeight (n : ℕ) (a u : ℝ) : ℝ := a * (u^2 * (1 - u^n)^2)

private theorem phaseMoment (k n : ℕ) :
    (∫ u in (0:ℝ)..1, u^k * (1 - u^n)^2) =
      1 / ((k : ℝ) + 1) - 2 / ((k : ℝ) + n + 1) +
      1 / ((k : ℝ) + n + n + 1) := by
  have expand (u : ℝ) : u^k * (1 - u^n)^2 =
      (u^k - 2 * u^(k+n)) + u^(k+n+n) := by simp only [pow_add]; ring
  simp_rw [expand]
  have hi (j : ℕ) : IntervalIntegrable (fun u : ℝ => u^j)
      MeasureTheory.volume 0 1 := (continuous_id.pow j).intervalIntegrable ..
  rw [intervalIntegral.integral_add ((hi k).sub ((hi (k+n)).const_mul 2)) (hi _),
    intervalIntegral.integral_sub (hi k) ((hi (k+n)).const_mul 2),
    intervalIntegral.integral_const_mul]
  simp [integral_pow, div_eq_mul_inv]

private theorem phaseMean {a : ℝ} (ha : 0 < a) (e : ℝ) (n : ℕ) :
    meanEnergy (fun u => e * u^n) (phaseWeight n a) =
      e * ((∫ u in (0:ℝ)..1, u^(n+2) * (1-u^n)^2) /
        (∫ u in (0:ℝ)..1, u^2 * (1-u^n)^2)) := by
  rw [meanEnergy_fixed_shape]
  unfold meanEnergy phaseWeight
  have factor (u : ℝ) : u^n * (a * (u^2 * (1-u^n)^2)) =
      a * (u^(n+2) * (1-u^n)^2) := by rw [pow_add]; ring
  simp_rw [factor]
  simp only [intervalIntegral.integral_const_mul, mul_div_mul_left _ _ ha.ne']

/-- The ultrarelativistic mean is half the endpoint. -/
theorem ultrarelativistic_mean {a : ℝ} (ha : 0 < a) (e : ℝ) :
    meanEnergy (fun u => e * u^1) (phaseWeight 1 a) = e / 2 := by
  rw [phaseMean ha, phaseMoment, phaseMoment]
  norm_num
  ring

/-- The nonrelativistic mean is one third of the endpoint. -/
theorem nonrelativistic_mean {a : ℝ} (ha : 0 < a) (e : ℝ) :
    meanEnergy (fun u => e * u^2) (phaseWeight 2 a) = e / 3 := by
  rw [phaseMean ha, phaseMoment, phaseMoment]
  norm_num
  ring

/-- The two limits admit no common mean-to-endpoint ratio. -/
theorem no_common_mean_fraction {e a : ℝ} (he : 0 < e) (ha : 0 < a) :
    ¬ ∃ c : ℝ, meanEnergy (fun u => e * u^1) (phaseWeight 1 a) = c * e ∧
      meanEnergy (fun u => e * u^2) (phaseWeight 2 a) = c * e := by
  rw [ultrarelativistic_mean ha, nonrelativistic_mean ha]
  rintro ⟨c, h₁, h₂⟩
  linarith

open Chemlib.Foundations.Units Chemlib.Foundations.QuantityBridge

/-- Speed converting a rest mass into its rest energy. -/
structure BetaDecayEnergeticsModel where
  /-- Speed of light. -/
  c : Quantity Velocity
  /-- The speed of light is positive. -/
  c_pos : 0 < c.value

/-- The SI speed of light in metres per second. -/
theorem BetaDecayEnergeticsModel_nonempty : Nonempty BetaDecayEnergeticsModel :=
  ⟨⟨⟨299792458⟩, by norm_num⟩⟩

/-- Signed mass defect converted to energy in joules. -/
def massEnergy (s : BetaDecayEnergeticsModel) (m : Quantity (base .mass)) : Quantity Energy :=
  Quantity.cast (by dim_eq) (m * s.c.pow 2)

/-- SI coordinate of the mass-energy conversion. -/
@[chemlib_simp] theorem massEnergy_value (s : BetaDecayEnergeticsModel) (m : Quantity (base
  .mass)) :
    (massEnergy s m).value = m.value * s.c.value ^ 2 := rfl

/-- Energy release computed before or after taking the mass difference. -/
theorem mass_defect_release (s : BetaDecayEnergeticsModel) (p d : Quantity (base .mass)) :
    massEnergy s (p - d) = massEnergy s p - massEnergy s d := by
  quantity_bridge sub_mul p.value d.value (s.c.value ^ 2)

/-- A positron channel opens precisely above the two-electron atomic mass threshold. -/
theorem betaPlus_SI_iff (s : BetaDecayEnergeticsModel) (p d m : Quantity (base .mass)) (z : ℕ) :
    0 < (massEnergy s (p - (d + m))).value ↔
      2 * m.value < atom p.value m.value (z + 1) - atom d.value m.value z := by
  rw [massEnergy_value, mul_pos_iff_of_pos_right (sq_pos_of_pos s.c_pos)]
  exact betaPlus_open_iff p.value d.value m.value z

/-- Rest-energy ratios reduce to mass ratios, independently of light speed. -/
theorem restEnergy_ratio (s : BetaDecayEnergeticsModel) (p d : Quantity (base .mass)) :
    sameDimRatio (massEnergy s p) (massEnergy s d) = sameDimRatio p d := by
  quantity_bridge mul_div_mul_right p.value d.value (sq_pos_of_pos s.c_pos).ne'

end FormalChem.NuclearAndRadiochemistry.BetaDecayEnergetics

end
