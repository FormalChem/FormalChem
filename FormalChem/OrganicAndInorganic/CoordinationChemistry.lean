module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.IntervalCases

/-!
# Crystal-field energies and electron counting

## Scope

Ideal octahedral and tetrahedral crystal fields for the whole `d⁰`–`d¹⁰` range: five
d orbitals split into a triplet and a doublet, electrons fill them by the Aufbau rule
within each spin configuration, and the energy is the crystal-field stabilization
energy plus a constant pairing cost `P` per pair. A single splitting parameter `Δ`
(octahedral crystal-field splitting `Δ`, with `Δt` for the tetrahedral case) enters, so
the model is a one-parameter-plus-`P` bookkeeping device rather than a spectral
calculation. `crossover_exists_iff` characterises the ideal octahedral high-spin and
low-spin energy balance exactly: the two configurations differ in energy for `d⁴`
through `d⁷` precisely when `Δ ≠ P`, and are degenerate at `Δ = P`; outside that range
the two occupations coincide and the two energies agree identically. The statement is
about that energy comparison alone, not about tetrahedral spin crossover, and not about
the kinetics of interconversion between the two occupations.

## Physical Scope

An ideal crystal field splits the five d orbitals into a triplet and a doublet.
The octahedral and tetrahedral splitting parameters are independent. The model
uses only the splitting and a constant pairing cost, omitting Racah parameters,
nephelauxetic effects, spin-orbit coupling, and Jahn–Teller distortions.

The d shell holds at most ten electrons. Within each degenerate subshell, electrons
occupy distinct orbitals before pairing. Each pair in either spin configuration
incurs the same cost relative to the free-ion reference. In the ligand count,
each ligand donates two electrons and the metal contributes its d electrons.

## High-spin filling and spin crossover

The high-spin occupations follow the Aufbau rule: the first five electrons occupy all
five orbitals singly, and further electrons pair in the lower triplet before the upper
doublet. The low-spin occupations fill the triplet to capacity first. At d⁶ the sixth
high-spin electron pairs in the triplet. Counting pairs in both configurations gives a
low-spin energy advantage precisely when the splitting exceeds the pairing cost for d⁴
through d⁷.
- Quantities use the units and types declared by this module.
- Positivity and regularity hypotheses mark its admissible regime.
- Equations follow the stated coordinates and constitutive conventions.
- Results cover the finite or asymptotic regime in their hypotheses.
- Behavior outside those hypotheses is not inferred by these results.
-/

@[expose] public section

noncomputable section

namespace FormalChem.OrganicAndInorganic.CoordinationChemistry

/-- Octahedral CFSE for occupations of the lower triplet and upper doublet. -/
def cfseO (Δ : ℝ) (nT2g nEg : ℕ) : ℝ :=
  (nT2g : ℝ) * (-(2 / 5) * Δ) + (nEg : ℝ) * ((3 / 5) * Δ)

/-- Tetrahedral CFSE for occupations of the upper triplet and lower doublet. -/
def cfseT (Δt : ℝ) (nT2 nE : ℕ) : ℝ :=
  (nT2 : ℝ) * ((2 / 5) * Δt) + (nE : ℝ) * (-(3 / 5) * Δt)

/-- High-spin octahedral occupations, with the second pass starting in the triplet. -/
def hsOcc (n : ℕ) : ℕ × ℕ :=
  let t2g := min n 3 + min (n - 5) 3
  (t2g, n - t2g)

/-- Low-spin octahedral occupations, filling the triplet to capacity first. -/
def lsOcc (n : ℕ) : ℕ × ℕ := (min n 6, n - min n 6)

/-- Number of electron pairs, after single occupation within each subshell. -/
def pairCount (nT2g nEg : ℕ) : ℕ := (nT2g - 3) + (nEg - 2)

/-- High-spin energy including the cost of all electron pairs. -/
def energyHS (Δ P : ℝ) (n : ℕ) : ℝ :=
  cfseO Δ (hsOcc n).1 (hsOcc n).2 + (pairCount (hsOcc n).1 (hsOcc n).2 : ℝ) * P

/-- Low-spin energy with the same pairing reference as the high-spin energy. -/
def energyLS (Δ P : ℝ) (n : ℕ) : ℝ :=
  cfseO Δ (lsOcc n).1 (lsOcc n).2 + (pairCount (lsOcc n).1 (lsOcc n).2 : ℝ) * P

/-- Octahedral splitting preserves the barycenter. -/
theorem barycenter_oct (Δ : ℝ) : 3 * (-(2 / 5) * Δ) + 2 * ((3 / 5) * Δ) = 0 := by
  ring

/-- Tetrahedral splitting preserves the barycenter. -/
theorem barycenter_tet (Δt : ℝ) : 2 * (-(3 / 5) * Δt) + 3 * ((2 / 5) * Δt) = 0 := by
  ring

/-- Weighted barycenter identity for two levels. -/
theorem barycenter_general (a b : ℝ) (h : 3 * a + 2 * b = 0) (x y : ℕ) :
    (x : ℝ) * a + (y : ℝ) * b = b * ((y : ℝ) - 2 / 3 * (x : ℝ)) := by
  have ha : a = -(2 / 3) * b := by linarith
  rw [ha]
  ring

/-- Octahedral stabilization in terms of occupations. -/
theorem cfseO_eq (Δ : ℝ) (x y : ℕ) :
    cfseO Δ x y = (3 / 5) * Δ * ((y : ℝ) - 2 / 3 * (x : ℝ)) := by
  exact barycenter_general _ _ (barycenter_oct Δ) x y

/-- High-spin occupations across the d shell. -/
theorem hsOcc_values :
    hsOcc 4 = (3, 1) ∧ hsOcc 5 = (3, 2) ∧ hsOcc 6 = (4, 2) ∧ hsOcc 7 = (5, 2) ∧
      hsOcc 8 = (6, 2) ∧ hsOcc 9 = (6, 3) ∧ hsOcc 10 = (6, 4) := by
  decide

/-- High-spin occupations respect both level capacities. -/
theorem hsOcc_capacity (n : ℕ) (hn : n ≤ 10) :
    (hsOcc n).1 ≤ 6 ∧ (hsOcc n).2 ≤ 4 ∧ (hsOcc n).1 + (hsOcc n).2 = n := by
  interval_cases n <;> decide

/-- Low-spin stability criterion for four d electrons. -/
theorem crossover_d4 (Δ P : ℝ) (_hΔ : 0 < Δ) (_hP : 0 < P) :
    energyLS Δ P 4 < energyHS Δ P 4 ↔ P < Δ := by
  norm_num [energyLS, energyHS, cfseO, hsOcc, lsOcc, pairCount]
  constructor <;> intro h <;> linarith only [h]

/-- Low-spin stability criterion for five d electrons. -/
theorem crossover_d5 (Δ P : ℝ) (_hΔ : 0 < Δ) (_hP : 0 < P) :
    energyLS Δ P 5 < energyHS Δ P 5 ↔ 2 * P - 2 * Δ < 0 := by
  norm_num [energyLS, energyHS, cfseO, hsOcc, lsOcc, pairCount]
  constructor <;> intro h <;> linarith only [h]

/-- Low-spin stability criterion for six d electrons. -/
theorem crossover_d6 (Δ P : ℝ) (_hΔ : 0 < Δ) (_hP : 0 < P) :
    energyLS Δ P 6 < energyHS Δ P 6 ↔ 2 * P - 2 * Δ < 0 := by
  norm_num [energyLS, energyHS, cfseO, hsOcc, lsOcc, pairCount]
  constructor <;> intro h <;> linarith only [h]

/-- Low-spin stability criterion for seven d electrons. -/
theorem crossover_d7 (Δ P : ℝ) (_hΔ : 0 < Δ) (_hP : 0 < P) :
    energyLS Δ P 7 < energyHS Δ P 7 ↔ P < Δ := by
  norm_num [energyLS, energyHS, cfseO, hsOcc, lsOcc, pairCount]
  constructor <;> intro h <;> linarith only [h]

/-- In an ideal octahedral field the high-spin and low-spin occupations of `dⁿ` differ
in energy exactly for `n = 4, 5, 6, 7` with `Δ ≠ P`: the condition compares the two
octahedral crystal-field energies only, and says nothing about tetrahedral spin crossover
or about the kinetics of the interconversion. -/
theorem crossover_exists_iff (Δ P : ℝ) (_hΔ : 0 < Δ) (_hP : 0 < P) (n : ℕ) (hn : n ≤ 10) :
    energyLS Δ P n ≠ energyHS Δ P n ↔ 4 ≤ n ∧ n ≤ 7 ∧ Δ ≠ P := by
  interval_cases n <;> norm_num [energyLS, energyHS, cfseO, hsOcc, lsOcc, pairCount]
  all_goals apply not_congr; constructor <;> intro h <;> linarith only [h]

/-- Sharp high-spin stabilization bound. -/
theorem cfseHS_extremum (Δ : ℝ) (hΔ : 0 < Δ) (n : ℕ) (hn : n ≤ 10) :
    -(6 / 5) * Δ ≤ cfseO Δ (hsOcc n).1 (hsOcc n).2 ∧
      (cfseO Δ (hsOcc n).1 (hsOcc n).2 = -(6 / 5) * Δ ↔ n = 3 ∨ n = 8) := by
  interval_cases n <;> norm_num [hsOcc, cfseO] <;>
    constructor <;> linarith

/-- Sharp low-spin stabilization bound. -/
theorem cfseLS_extremum (Δ : ℝ) (hΔ : 0 < Δ) (n : ℕ) (hn : n ≤ 10) :
    -(12 / 5) * Δ ≤ cfseO Δ (lsOcc n).1 (lsOcc n).2 ∧
      (cfseO Δ (lsOcc n).1 (lsOcc n).2 = -(12 / 5) * Δ ↔ n = 6) := by
  interval_cases n <;> norm_num [lsOcc, cfseO] <;>
    constructor <;> linarith

/-- Electron-count condition for an eighteen-electron complex. -/
theorem eighteen_electron (n L : ℕ) (hn : n ≤ 10) :
    n + 2 * L = 18 ↔ L = (18 - n) / 2 ∧ Even (18 - n) := by
  rw [Nat.even_iff]
  omega

/-- Odd parity rules out an eighteen-electron count. -/
theorem no_eighteen_of_odd (n L : ℕ) (hodd : n % 2 = 1) : n + 2 * L ≠ 18 := by
  omega

/-! The trace fixes the energy origin. Given the multiplicities, only the
relative level coefficients follow from symmetry and the prescribed gap.
The gaps Δ and Δt and the pairing energy P remain empirical inputs. -/

/-- Diagonal octahedral crystal field. -/
def octCrystalField (Δ : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.diagonal fun i => if i.val < 3 then -(2 / 5) * Δ else (3 / 5) * Δ

/-- Diagonal tetrahedral crystal field. -/
def tetCrystalField (Δt : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.diagonal fun i => if i.val < 2 then -(3 / 5) * Δt else (2 / 5) * Δt

/-- The octahedral field is traceless. -/
theorem octCrystalField_trace (Δ : ℝ) : (octCrystalField Δ).trace = 0 := by
  rw [octCrystalField, Matrix.trace_diagonal]
  norm_num [Fin.sum_univ_succ]
  ring

/-- The tetrahedral field is traceless. -/
theorem tetCrystalField_trace (Δt : ℝ) : (tetCrystalField Δt).trace = 0 := by
  rw [tetCrystalField, Matrix.trace_diagonal]
  norm_num [Fin.sum_univ_succ]
  ring

/-- Splitting and barycenter determine the octahedral levels. -/
theorem octahedral_levels_unique {a b Δ : ℝ} (h : 3 * a + 2 * b = 0) (gap : b - a = Δ) :
    a = -(2 / 5) * Δ ∧ b = (3 / 5) * Δ := by
  constructor <;> linarith

/-- Splitting and barycenter determine the tetrahedral levels. -/
theorem tetrahedral_levels_unique {a b Δt : ℝ} (h : 2 * a + 3 * b = 0) (gap : b - a = Δt) :
    a = -(3 / 5) * Δt ∧ b = (2 / 5) * Δt := by
  constructor <;> linarith

/-! For octahedral d⁴ through d⁷ one may take ELS and EHS from energyLS
and energyHS. The two-state canonical ensemble assumes temperature-independent
energies and degeneracies and neglects interactions between complexes. -/

open Filter Topology

/-- High-spin probability after dividing both Boltzmann weights by exp(−EHS/kT). -/
def spinCrossover (ELS EHS gLS gHS k T : ℝ) : ℝ :=
  gHS / (gLS * Real.exp ((EHS - ELS) / k / T) + gHS)

/-- Helmholtz free energy of the high-spin manifold relative to the low-spin one. -/
def spinFreeEnergyDiff (ELS EHS gLS gHS k T : ℝ) : ℝ :=
  (EHS - ELS) - k * T * Real.log (gHS / gLS)

variable {ELS EHS gLS gHS k T : ℝ}

/-- Equal spin populations characterize zero free energy difference. -/
theorem spinCrossover_half_iff (hg : 0 < gLS) (hd : gLS < gHS) (hk : 0 < k)
    (ht : 0 < T) :
    (spinCrossover ELS EHS gLS gHS k T = 1 / 2 ↔
      spinFreeEnergyDiff ELS EHS gLS gHS k T = 0) ∧
    (spinFreeEnergyDiff ELS EHS gLS gHS k T = 0 ↔
      T = (EHS - ELS) / (k * Real.log (gHS / gLS))) := by
  have hh := hg.trans hd
  have hr : 1 < gHS / gLS := (one_lt_div hg).mpr hd
  have hp := Real.log_pos hr
  unfold spinFreeEnergyDiff
  constructor
  · unfold spinCrossover
    rw [div_eq_div_iff (by positivity) (by norm_num : (2 : ℝ) ≠ 0)]
    calc
      _ ↔ Real.exp ((EHS - ELS) / k / T) = gHS / gLS := by
        rw [eq_div_iff hg.ne']
        constructor <;> intro h <;> linarith
      _ ↔ (EHS - ELS) / k / T = Real.log (gHS / gLS) := by
        conv_rhs => rw [← Real.exp_injective.eq_iff, Real.exp_log (zero_lt_one.trans hr)]
      _ ↔ _ := by
        rw [div_eq_iff ht.ne', div_eq_iff hk.ne']
        constructor <;> intro h <;> linarith
  · rw [eq_div_iff (mul_pos hk hp).ne']
    constructor <;> intro h <;> linarith

/-- Temperature monotonicity of the spin population. -/
theorem spinCrossover_strictMono (he : ELS < EHS) (hg : 0 < gLS)
    (hd : gLS < gHS) (hk : 0 < k) :
    StrictMonoOn (spinCrossover ELS EHS gLS gHS k) (Set.Ioi 0) := by
  intro x hx y _hy hxy
  have hh := hg.trans hd
  unfold spinCrossover
  apply div_lt_div_of_pos_left hh (by positivity)
  exact add_lt_add_left (mul_lt_mul_of_pos_left
    (Real.exp_lt_exp.mpr (div_lt_div_of_pos_left (div_pos (sub_pos.mpr he) hk) hx hxy)) hg) _

/-- Low-temperature spin population limit. -/
theorem spinCrossover_tendsto_lowT (he : ELS < EHS) (hg : 0 < gLS)
    (hk : 0 < k) (gHS : ℝ) :
    Tendsto (spinCrossover ELS EHS gLS gHS k) (𝓝[>] 0) (𝓝 0) := by
  have h : Tendsto (fun T : ℝ => (EHS - ELS) / k / T) (𝓝[>] 0) atTop := by
    simp only [div_eq_mul_inv]
    exact tendsto_inv_nhdsGT_zero.const_mul_atTop (mul_pos (sub_pos.mpr he) (inv_pos.mpr hk))
  exact tendsto_const_nhds.div_atTop
    (tendsto_atTop_add_const_right _ gHS ((Real.tendsto_exp_atTop.comp h).const_mul_atTop hg))

/-- High-temperature spin population limit. -/
theorem spinCrossover_tendsto_highT (hg : 0 < gLS) (hd : gLS < gHS) (ELS EHS k : ℝ) :
    Tendsto (spinCrossover ELS EHS gLS gHS k) atTop (𝓝 (gHS / (gLS + gHS))) ∧
      1 / 2 < gHS / (gLS + gHS) := by
  have hh := hg.trans hd
  constructor
  · have h : Tendsto (fun T : ℝ => (EHS - ELS) / k / T) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have hden := (((Real.continuous_exp.tendsto 0).comp h).const_mul gLS).add_const gHS
    rw [Real.exp_zero, mul_one] at hden
    exact tendsto_const_nhds.div hden (add_pos hg hh).ne'
  · rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 2) (add_pos hg hh)]
    linarith

end FormalChem.OrganicAndInorganic.CoordinationChemistry
