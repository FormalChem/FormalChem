module

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Chemlib.Thermodynamics.FirstLawCycle
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Algebra.Module.ModuleTopology

/-!
# Carnot bound for cyclic heat engines with arbitrary working substance

Heat is signed into the working substance at both reservoirs. The first law
identifies the total measured heat of the closed path with the work it delivers.
The second law constrains the reservoir entropy changes. No material law is
needed for the efficiency and coefficient-of-performance bounds.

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

namespace FormalChem.Thermodynamics.CarnotTheorems

open Chemlib.Thermodynamics.FirstLawCycle Filter
open scoped Topology
noncomputable section

/-- A measured closed path with two reservoir contacts and the cyclic Clausius inequality. -/
structure Cycle {State : Type*} (P : ProcessData State) (Th Tc : ℝ) where
  /-- Initial and final state. -/
  base : State
  /-- Closed process path. -/
  path : P.Path base base
  /-- Heat exchanged with the hot bath. -/
  hotHeat : ℝ
  /-- Heat exchanged with the cold bath. -/
  coldHeat : ℝ
  /-- Decomposition of net heat. -/
  heat_split : P.heat path = hotHeat + coldHeat
  /-- Positive cold temperature. -/
  cold_pos : 0 < Tc
  /-- Ordering of reservoir temperatures. -/
  cold_lt_hot : Tc < Th
  /-- Two-reservoir Clausius inequality. -/
  clausius : hotHeat / Th + coldHeat / Tc ≤ 0

variable {State : Type*} {P : ProcessData State} {Th Tc : ℝ}
variable (C : Cycle P Th Tc)

/-- Heat delivered to the cold reservoir by the working substance. -/
def rejectedHeat : ℝ := -C.coldHeat

/-- Total reservoir entropy change over the cycle, since the working substance
returns to its initial state. -/
def entropyProduction : ℝ := -(C.hotHeat / Th + C.coldHeat / Tc)

/-- Work delivered per unit heat absorbed at the hot reservoir. -/
def efficiency : ℝ := P.workBy C.path / C.hotHeat

/-- The temperature-dependent Carnot efficiency. -/
def carnotEfficiency (Th Tc : ℝ) : ℝ := 1 - Tc / Th

/-- Entropy production is nonnegative. -/
theorem entropyProduction_nonneg : 0 ≤ entropyProduction C := neg_nonneg.mpr C.clausius

/-- Entropy balance over one cycle. -/
theorem entropy_balance :
    C.hotHeat / Th + C.coldHeat / Tc + entropyProduction C = 0 :=
  add_neg_cancel _

/-- Net heat equals cyclic work. -/
theorem work_eq_net_heat (M : CyclicProcessLaw P) :
    P.workBy C.path = C.hotHeat + C.coldHeat :=
  (M.cycle_balance C.path).symm.trans C.heat_split

/-- Gouy–Stodola decomposition: the cold temperature converts entropy production
to lost work, and division by the hot heat converts lost work to lost efficiency. -/
theorem efficiency_decomposition (M : CyclicProcessLaw P) (hq : 0 < C.hotHeat) :
    efficiency C = carnotEfficiency Th Tc - (Tc / C.hotHeat) * entropyProduction C := by
  unfold efficiency carnotEfficiency entropyProduction
  rw [work_eq_net_heat C M]
  field_simp [hq.ne', C.cold_pos.ne', (C.cold_pos.trans C.cold_lt_hot).ne']
  ring

/-- Carnot upper bound on efficiency. -/
theorem efficiency_le_carnot (M : CyclicProcessLaw P) (hq : 0 < C.hotHeat) :
    efficiency C ≤ carnotEfficiency Th Tc := by
  rw [efficiency_decomposition C M hq]
  exact sub_le_self _ (mul_nonneg (div_pos C.cold_pos hq).le (entropyProduction_nonneg C))

/-- Carnot upper bound on work. -/
theorem work_le_carnot (M : CyclicProcessLaw P) (hq : 0 < C.hotHeat) :
    P.workBy C.path ≤ C.hotHeat * carnotEfficiency Th Tc := by
  rw [mul_comm]
  exact (div_le_iff₀ hq).mp (efficiency_le_carnot C M hq)

/-- Positive heat rejection. -/
theorem rejectedHeat_pos (hq : 0 < C.hotHeat) : 0 < rejectedHeat C := by
  have hh := div_pos hq (C.cold_pos.trans C.cold_lt_hot)
  have hc : C.coldHeat / Tc < 0 := by linarith only [hh, C.clausius]
  exact neg_pos.mpr (neg_of_div_neg_left hc C.cold_pos.le)

/-- Efficiency is strictly below unity. -/
theorem efficiency_lt_one (M : CyclicProcessLaw P) (hq : 0 < C.hotHeat) :
    efficiency C < 1 :=
  (efficiency_le_carnot C M hq).trans_lt
    (sub_lt_self _ (div_pos C.cold_pos (C.cold_pos.trans C.cold_lt_hot)))

/-- Criterion for Carnot efficiency. -/
theorem efficiency_eq_carnot_iff (M : CyclicProcessLaw P) (hq : 0 < C.hotHeat) :
    efficiency C = carnotEfficiency Th Tc ↔ entropyProduction C = 0 := by
  rw [efficiency_decomposition C M hq, sub_eq_self, mul_eq_zero]
  simp [(div_pos C.cold_pos hq).ne']

/-- Criterion for efficiency below the Carnot limit. -/
theorem efficiency_lt_carnot_iff (M : CyclicProcessLaw P) (hq : 0 < C.hotHeat) :
    efficiency C < carnotEfficiency Th Tc ↔ 0 < entropyProduction C := by
  rw [efficiency_decomposition C M hq, sub_lt_self_iff,
    mul_pos_iff_of_pos_left (div_pos C.cold_pos hq)]

/-- Carnot's second theorem permits different state spaces and process data
for the two reversible working substances. -/
theorem reversible_efficiencies_eq {Other : Type*} {D : ProcessData Other}
    (C' : Cycle D Th Tc) (M : CyclicProcessLaw P) (M' : CyclicProcessLaw D)
    (hq : 0 < C.hotHeat) (hq' : 0 < C'.hotHeat)
    (hr : entropyProduction C = 0) (hr' : entropyProduction C' = 0) :
    efficiency C = efficiency C' :=
  ((efficiency_eq_carnot_iff C M hq).2 hr).trans
    ((efficiency_eq_carnot_iff C' M' hq').2 hr').symm

/-- Heat extracted from the cold reservoir per unit of work supplied. -/
def refrigeratorCOP : ℝ := C.coldHeat / workOn P C.path

/-- Heat delivered at the hot reservoir per unit of work supplied. -/
def heatPumpCOP : ℝ := -C.hotHeat / workOn P C.path

private theorem weighted_heat_nonpos :
    C.hotHeat * Tc + C.coldHeat * Th ≤ 0 := by
  have h := C.clausius
  have hh := C.cold_pos.trans C.cold_lt_hot
  rw [div_add_div _ _ hh.ne' C.cold_pos.ne', div_le_iff₀ (mul_pos hh C.cold_pos),
    zero_mul] at h
  linarith only [h]

/-- A cycle extracting heat from the cold bath necessarily consumes work. -/
theorem refrigerator_work_pos (M : CyclicProcessLaw P) (hq : 0 < C.coldHeat) :
    0 < workOn P C.path := by
  have h := weighted_heat_nonpos C
  rw [workOn, work_eq_net_heat C M]
  apply pos_of_mul_pos_left (b := Tc) _ C.cold_pos.le
  nlinarith only [h, mul_pos hq (sub_pos.mpr C.cold_lt_hot)]

/-- Carnot bound on refrigerator performance. -/
theorem refrigeratorCOP_le_carnot (M : CyclicProcessLaw P) (hq : 0 < C.coldHeat) :
    refrigeratorCOP C ≤ Tc / (Th - Tc) := by
  apply (div_le_div_iff₀ (refrigerator_work_pos C M hq) (sub_pos.mpr C.cold_lt_hot)).2
  rw [workOn, work_eq_net_heat C M]
  linarith only [weighted_heat_nonpos C]

/-- Carnot bound on heat pump performance. -/
theorem heatPumpCOP_le_carnot (M : CyclicProcessLaw P) (hq : 0 < C.coldHeat) :
    heatPumpCOP C ≤ Th / (Th - Tc) := by
  apply (div_le_div_iff₀ (refrigerator_work_pos C M hq) (sub_pos.mpr C.cold_lt_hot)).2
  rw [workOn, work_eq_net_heat C M]
  linarith only [weighted_heat_nonpos C]

/-- Efficiency increases with hot reservoir temperature. -/
theorem carnot_strictMonoOn_hot (hc : 0 < Tc) :
    StrictMonoOn (fun t => carnotEfficiency t Tc) (Set.Ioi 0) := by
  intro x hx y _ hxy
  exact sub_lt_sub_left (div_lt_div_of_pos_left hc hx hxy) 1

/-- Efficiency decreases with cold reservoir temperature. -/
theorem carnot_strictAnti_cold (hh : 0 < Th) : StrictAnti (carnotEfficiency Th) := by
  intro x y hxy
  exact sub_lt_sub_left (div_lt_div_of_pos_right hxy hh) 1

/-- Derivative with respect to the hot temperature. -/
theorem carnot_hasDerivAt_hot (hh : 0 < Th) :
    HasDerivAt (fun t => carnotEfficiency t Tc) (Tc / Th ^ 2) Th := by
  simpa [carnotEfficiency, neg_div] using
    (HasDerivAt.const_sub 1 ((hasDerivAt_const Th Tc).div (hasDerivAt_id Th) hh.ne'))

/-- Derivative with respect to the cold temperature. -/
theorem carnot_hasDerivAt_cold :
    HasDerivAt (carnotEfficiency Th) (-1 / Th) Tc := by
  change HasDerivAt (fun t : ℝ => 1 - t / Th) (-1 / Th) Tc
  rw [neg_div]
  exact HasDerivAt.const_sub 1 ((hasDerivAt_id Tc).div_const Th)

/-- Positive hot-temperature derivative. -/
theorem carnot_deriv_hot_pos (hh : 0 < Th) (hc : 0 < Tc) :
    0 < deriv (fun t => carnotEfficiency t Tc) Th := by
  rw [(carnot_hasDerivAt_hot hh).deriv]
  exact div_pos hc (sq_pos_of_pos hh)

/-- Negative cold-temperature derivative. -/
theorem carnot_deriv_cold_neg (hh : 0 < Th) :
    deriv (carnotEfficiency Th) Tc < 0 := by
  rw [carnot_hasDerivAt_cold.deriv]
  exact div_neg_of_neg_of_pos (by norm_num) hh

/-- Limit at unbounded hot temperature. -/
theorem carnot_tendsto_hot_atTop (Tc : ℝ) :
    Tendsto (fun t => carnotEfficiency t Tc) atTop (𝓝 1) := by
  simpa [carnotEfficiency] using (tendsto_const_nhds (x := (1 : ℝ))).sub
    ((tendsto_const_nhds (x := Tc)).div_atTop tendsto_id)

/-- Limit as the cold temperature approaches zero. -/
theorem carnot_tendsto_cold_zero_right (Th : ℝ) :
    Tendsto (carnotEfficiency Th) (𝓝[>] 0) (𝓝 1) := by
  have h : Continuous (carnotEfficiency Th) :=
    continuous_const.sub (continuous_id.div_const Th)
  simpa [carnotEfficiency] using (h.continuousAt (x := 0)).continuousWithinAt.tendsto
    (s := Set.Ioi 0)

section Witness

/-- Coordinates are (temperature, entropy), in units where internal energy equals
temperature. Paths record signed heat, with work obtained by subtracting ΔU. -/
private abbrev exampleProcess : ProcessData (ℝ × ℝ) where
  Path _ _ := ℝ
  append p q := p + q
  heat q := q
  workBy {a b} q := q - (b.1 - a.1)

private theorem exampleLaws : CyclicProcessLaw exampleProcess where
  accessible _ _ := ⟨(0 : ℝ)⟩
  heat_append _ _ := rfl
  workBy_append _ _ := by dsimp [exampleProcess]; ring
  cycle_balance _ := by simp

/-- The four corners are (400,0), (400,1), (300,1), (300,0).
The two isotherms exchange T ΔS and the two isentropes exchange zero heat. -/
private def exampleCycle : Cycle exampleProcess 400 300 where
  base := (400, 0)
  path :=
    let hot : exampleProcess.Path (400, 0) (400, 1) := 400
    let expand : exampleProcess.Path (400, 1) (300, 1) := 0
    let cold : exampleProcess.Path (300, 1) (300, 0) := -300
    let compress : exampleProcess.Path (300, 0) (400, 0) := 0
    exampleProcess.append (exampleProcess.append hot expand) (exampleProcess.append cold compress)
  hotHeat := 400
  coldHeat := -300
  heat_split := by norm_num [exampleProcess]
  cold_pos := by norm_num
  cold_lt_hot := by norm_num
  clausius := by norm_num

/-- A reversible engine with positive work attains the bound between 400 K and 300 K. -/
theorem exists_reversible_carnot_cycle :
    ∃ (D : ProcessData.{0, 0} (ℝ × ℝ)) (_ : CyclicProcessLaw D) (E : Cycle D 400 300),
      E.hotHeat = 400 ∧ rejectedHeat E = 300 ∧ D.workBy E.path = 100 ∧
      entropyProduction E = 0 ∧ efficiency E = 1 / 4 := by
  refine ⟨exampleProcess, exampleLaws, exampleCycle, rfl, ?_, ?_, ?_, ?_⟩
  · norm_num [rejectedHeat, exampleCycle]
  · rw [work_eq_net_heat exampleCycle exampleLaws]
    norm_num [exampleCycle]
  · norm_num [entropyProduction, exampleCycle]
  · rw [efficiency, work_eq_net_heat exampleCycle exampleLaws]
    norm_num [exampleCycle]

end Witness

end
end FormalChem.Thermodynamics.CarnotTheorems
