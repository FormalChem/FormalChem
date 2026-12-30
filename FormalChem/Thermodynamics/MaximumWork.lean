module

public import FormalChem.Thermodynamics.CarnotTheorems
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Maximum useful work, availability and exergy

For a closed system of fixed composition, heat is positive inward and work is
positive outward. The environment absorbs displacement work at its constant
pressure. Its only heat contact is at its positive absolute temperature.
The primitive process laws are energy balance and the single-bath Clausius
inequality. Reversibility is characterized by zero total entropy production.

Scope note: availability is nonincreasing
when useful work output is nonnegative, including spontaneous relaxation with
zero useful work. An external useful work input can increase availability.
The work port measures output in excess of environmental displacement work.
For heat exergy the closed system comprises the hot reservoir and a cyclic
engine, so its endpoint changes are exactly those of the hot reservoir.

Reference: H. B. Callen, *Thermodynamics and an Introduction to Thermostatistics*,
2nd ed. (1985), Ch. 4.

## Physical Scope
- Quantities use the units and types declared by this module.
- Positivity and regularity hypotheses mark its admissible regime.
- Equations follow the stated coordinates and constitutive conventions.
- Results cover the finite or asymptotic regime in their hypotheses.
- Behavior outside those hypotheses is not inferred by these results.
-/

@[expose] public section

namespace FormalChem.Thermodynamics.MaximumWork

open Chemlib.Thermodynamics

noncomputable section

/-- State variables of the closed system. -/
structure State where
  /-- Internal energy. -/
  energy : ℝ
  /-- System entropy. -/
  entropy : ℝ
  /-- System volume. -/
  volume : ℝ

/-- Temperature and pressure of the environment. -/
structure Environment where
  /-- Ambient temperature. -/
  temperature : ℝ
  /-- Ambient pressure. -/
  pressure : ℝ
  /-- Positive ambient temperature. -/
  temperature_pos : 0 < temperature

variable (e : Environment) (a b : State)

/-- Keenan availability at the given environmental temperature and pressure. -/
def availability (x : State) : ℝ :=
  x.energy - e.temperature * x.entropy + e.pressure * x.volume

/-- Exergy relative to the equilibrium dead state at the same composition. -/
def exergy (dead x : State) : ℝ := availability e x - availability e dead

/-- Exergy as a sum of state differences. -/
theorem exergy_eq_differences (dead x : State) :
    exergy e dead x = (x.energy - dead.energy) - e.temperature * (x.entropy - dead.entropy) +
      e.pressure * (x.volume - dead.volume) := by
  unfold exergy availability
  ring

/-- Exergy vanishes at the dead state. -/
theorem exergy_at_dead_state (dead : State) : exergy e dead dead = 0 :=
  sub_self _

/-- A supporting plane to the energy surface at the dead state supplies Gibbs stability. -/
theorem exergy_nonneg_of_support (dead x : State)
    (hs : e.temperature * (x.entropy - dead.entropy) - e.pressure * (x.volume - dead.volume) ≤
      x.energy - dead.energy) : 0 ≤ exergy e dead x := by
  rw [exergy_eq_differences]
  linarith only [hs]

/-- Integrated transfers for a closed system with a single environmental heat contact. -/
structure Process where
  /-- Heat supplied to the system. -/
  heat : ℝ
  /-- Total work delivered. -/
  totalWork : ℝ
  /-- Energy balance. -/
  firstLaw : b.energy - a.energy = heat - totalWork
  /-- Clausius inequality. -/
  clausius : heat / e.temperature ≤ b.entropy - a.entropy

variable {e a b}

/-- A measured path in the upstream cyclic first-law model induces the endpoint
energy balance. Entropy and volume may be any state functions satisfying the
single-bath Clausius inequality on this path. -/
def ofFirstLawPath {X : Type*} {D : FirstLawCycle.ProcessData X}
    (M : FirstLawCycle.CyclicProcessLaw D) (ref : X) (S V : X → ℝ)
    (e : Environment) {x y : X} (p : D.Path x y)
    (hs : D.heat p / e.temperature ≤ S y - S x) :
    Process e ⟨FirstLawCycle.internalEnergy D M ref x, S x, V x⟩
      ⟨FirstLawCycle.internalEnergy D M ref y, S y, V y⟩ where
  heat := D.heat p
  totalWork := D.workBy p
  firstLaw := FirstLawCycle.internalEnergy_difference D M ref p
  clausius := hs

variable (p : Process e a b)

/-- Work delivered through the useful work port. -/
def usefulWork : ℝ := p.totalWork - e.pressure * (b.volume - a.volume)

/-- Sum of system entropy change and environmental entropy change. -/
def entropyGeneration : ℝ := (b.entropy - a.entropy) - p.heat / e.temperature

/-- Shortfall of delivered useful work from the availability decrease. -/
def lostWork : ℝ := (availability e a - availability e b) - usefulWork p

/-- Nonnegative entropy generation. -/
theorem entropyGeneration_nonneg : 0 ≤ entropyGeneration p := sub_nonneg.mpr p.clausius

/-- Gouy–Stodola identity for work loss. -/
theorem gouy_stodola :
    usefulWork p =
      -(availability e b - availability e a) - e.temperature * entropyGeneration p := by
  unfold usefulWork availability entropyGeneration
  have hq := div_mul_cancel₀ p.heat e.temperature_pos.ne'
  linear_combination p.firstLaw - hq

/-- Lost work expressed through entropy generation. -/
theorem lostWork_eq : lostWork p = e.temperature * entropyGeneration p := by
  unfold lostWork
  rw [gouy_stodola]
  ring

/-- Lost work is nonnegative. -/
theorem lostWork_nonneg : 0 ≤ lostWork p := by
  rw [lostWork_eq]
  exact mul_nonneg e.temperature_pos.le (entropyGeneration_nonneg p)

/-- Bound on useful work. -/
theorem maximum_useful_work : usefulWork p ≤ availability e a - availability e b :=
  sub_nonneg.mp (lostWork_nonneg p)

/-- Equality criterion for maximum work. -/
theorem maximum_work_eq_iff :
    usefulWork p = availability e a - availability e b ↔ entropyGeneration p = 0 := by
  rw [gouy_stodola, neg_sub, sub_eq_self, mul_eq_zero]
  simp [e.temperature_pos.ne']

/-- Criterion for a strict loss of useful work. -/
theorem work_lt_maximum_iff :
    usefulWork p < availability e a - availability e b ↔ 0 < entropyGeneration p := by
  rw [gouy_stodola, neg_sub, sub_lt_self_iff, mul_pos_iff_of_pos_left e.temperature_pos]

/-- Availability cannot increase under the stated work condition. -/
theorem availability_nonincreasing (hw : 0 ≤ usefulWork p) :
    availability e b - availability e a ≤ 0 := by
  linarith only [hw, maximum_useful_work p]

/-- Strict decrease of availability. -/
theorem availability_strictly_decreases (hw : 0 ≤ usefulWork p)
    (h : 0 < entropyGeneration p ∨ 0 < usefulWork p) : availability e b - availability e a < 0 := by
  rcases h with hs | hw'
  · linarith only [hw, (work_lt_maximum_iff p).2 hs]
  · linarith only [hw', maximum_useful_work p]

/-- Work required to restore the system. -/
theorem restoration_work_bound : availability e b - availability e a ≤ -usefulWork p := by
  linarith only [maximum_useful_work p]

/-- Equality criterion for restoration work. -/
theorem restoration_work_eq_iff :
    -usefulWork p = availability e b - availability e a ↔ entropyGeneration p = 0 := by
  rw [← maximum_work_eq_iff p]
  constructor <;> intro h <;> linarith only [h]

/-- Helmholtz free energy of an equilibrium endpoint at temperature T. -/
def helmholtz (T : ℝ) (x : State) : ℝ := x.energy - T * x.entropy

/-- Gibbs free energy of an equilibrium endpoint at temperature T and pressure P. -/
def gibbs (T P : ℝ) (x : State) : ℝ := helmholtz T x + P * x.volume

/-- At common temperature T₀ and unchanged volume the displacement terms cancel. -/
theorem isochoric_isothermal_maximum (hv : b.volume = a.volume) :
    usefulWork p ≤ helmholtz e.temperature a - helmholtz e.temperature b ∧
    (usefulWork p = helmholtz e.temperature a - helmholtz e.temperature b ↔
      entropyGeneration p = 0) := by
  have h : availability e a - availability e b = helmholtz e.temperature a - helmholtz e.temperature
      b := by
    unfold availability helmholtz
    rw [hv]
    ring
  rw [← h]
  exact ⟨maximum_useful_work p, maximum_work_eq_iff p⟩

/-- At common temperature T₀ and pressure p₀ the endpoint availabilities are Gibbs energies. -/
theorem isobaric_isothermal_maximum :
    usefulWork p ≤ gibbs e.temperature e.pressure a - gibbs e.temperature e.pressure b ∧
    (usefulWork p = gibbs e.temperature e.pressure a - gibbs e.temperature e.pressure b ↔
      entropyGeneration p = 0) :=
  ⟨maximum_useful_work p, maximum_work_eq_iff p⟩

/-- Availability drawn from a constant-temperature hot reservoir by a cyclic engine. -/
theorem heat_availability_decrease {T Q : ℝ}
    (hu : b.energy - a.energy = -Q) (hs : b.entropy - a.entropy = -Q / T)
    (hv : b.volume = a.volume) :
    availability e a - availability e b = Q * (1 - e.temperature / T) := by
  change exergy e b a = _
  rw [exergy_eq_differences, ← neg_sub b.energy, hu, ← neg_sub b.entropy, hs, hv]
  ring

/-- In the single-bath balance model the Carnot work is a positive, attained maximum.
The reversible composite rejects Q T₀/T to the environment. -/
theorem maximum_work_from_heat {T Q : ℝ} (hT : e.temperature < T) (hQ : 0 < Q)
    (hu : b.energy - a.energy = -Q) (hs : b.entropy - a.entropy = -Q / T)
    (hv : b.volume = a.volume) :
    IsGreatest (Set.range (usefulWork (e := e) (a := a) (b := b)))
      (Q * CarnotTheorems.carnotEfficiency T e.temperature) ∧
    0 < Q * CarnotTheorems.carnotEfficiency T e.temperature := by
  have hdrop := heat_availability_decrease (e := e) hu hs hv
  let q := (-Q / T) * e.temperature
  have hrev : q / e.temperature = b.entropy - a.entropy := by
    rw [hs]
    exact mul_div_cancel_right₀ _ e.temperature_pos.ne'
  let rev : Process e a b :=
    { heat := q, totalWork := q - (b.energy - a.energy)
      firstLaw := by ring
      clausius := hrev.le }
  have hz : entropyGeneration rev = 0 := sub_eq_zero.mpr hrev.symm
  refine ⟨⟨⟨rev, ((maximum_work_eq_iff rev).2 hz).trans hdrop⟩, ?_⟩, ?_⟩
  · rintro _ ⟨p, rfl⟩
    exact (maximum_useful_work p).trans_eq hdrop
  · exact mul_pos hQ (sub_pos.mpr ((div_lt_one (e.temperature_pos.trans hT)).2 hT))

/-- A measured two-reservoir engine delivers at most the availability withdrawn
from its hot bath, with equality exactly when the upstream cycle generates no entropy. -/
theorem carnot_heat_exergy {X : Type*} {D : FirstLawCycle.ProcessData X} {T : ℝ}
    (M : FirstLawCycle.CyclicProcessLaw D) (C : CarnotTheorems.Cycle D T e.temperature)
    (hq : 0 < C.hotHeat) (hu : b.energy - a.energy = -C.hotHeat)
    (hs : b.entropy - a.entropy = -C.hotHeat / T) (hv : b.volume = a.volume) :
    availability e a - availability e b = C.hotHeat * CarnotTheorems.carnotEfficiency T
      e.temperature ∧
    D.workBy C.path ≤ availability e a - availability e b ∧
    (D.workBy C.path = availability e a - availability e b ↔ CarnotTheorems.entropyProduction C =
      0) := by
  rw [heat_availability_decrease hu hs hv]
  refine ⟨rfl, CarnotTheorems.work_le_carnot C M hq, ?_⟩
  simpa only [CarnotTheorems.efficiency, CarnotTheorems.carnotEfficiency, div_eq_iff hq.ne',
    mul_comm] using
    CarnotTheorems.efficiency_eq_carnot_iff C M hq

/-- A rigid ideal gas with unit total isochoric heat capacity and unit volume.
Energy and entropy use the references U(1) = 1 and S(1) = 0. -/
def rigidIdealGas (T : ℝ) : State := ⟨T, Real.log T, 1⟩

/-- The unit-temperature state minimizes availability on the positive-temperature
rigid-gas curve, by the supporting-line inequality for the logarithm. -/
theorem rigid_ideal_gas_exergy_nonneg {T : ℝ} (hT : 0 < T) :
    0 ≤ exergy ⟨1, 1, by norm_num⟩ (rigidIdealGas 1) (rigidIdealGas T) := by
  apply exergy_nonneg_of_support
  simpa [rigidIdealGas] using Real.log_le_sub_one_of_pos hT

/-- Cooling the rigid ideal gas from 2 to its unit-temperature environment
releases one unit of heat. With zero work, its initial exergy is all destroyed. -/
theorem ideal_gas_thermal_relaxation :
    let bath : Environment := ⟨1, 1, by norm_num⟩
    ∃ p : Process bath (rigidIdealGas 2) (rigidIdealGas 1),
      p.heat = -1 ∧ usefulWork p = 0 ∧ entropyGeneration p = 1 - Real.log 2 ∧
      0 < entropyGeneration p ∧ exergy bath (rigidIdealGas 1) (rigidIdealGas 2) = lostWork p := by
  dsimp only
  have hlog : Real.log 2 < 1 := by
    convert Real.log_lt_sub_one_of_pos (x := 2) (by norm_num) (by norm_num) using 1
    norm_num
  let p : Process ⟨1, 1, by norm_num⟩ (rigidIdealGas 2) (rigidIdealGas 1) :=
    { heat := -1, totalWork := 0, firstLaw := by norm_num [rigidIdealGas]
      clausius := by simpa [rigidIdealGas] using hlog.le }
  refine ⟨p, rfl, ?_, ?_, ?_, ?_⟩
  · norm_num [usefulWork, p, rigidIdealGas]
  · simp [entropyGeneration, p, rigidIdealGas]; ring
  · simp [entropyGeneration, p, rigidIdealGas]; linarith only [hlog]
  · simp [exergy, lostWork, usefulWork, p, rigidIdealGas]

end
end FormalChem.Thermodynamics.MaximumWork
