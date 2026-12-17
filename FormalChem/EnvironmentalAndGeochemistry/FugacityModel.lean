import Chemlib.ChemicalEngineering.HenryLaw

/-!
# Equilibrium fugacity partitioning among environmental compartments

A closed level-I system contains one conserved solute in homogeneous compartments.
All phases use the same temperature and fugacity standard. Their distinct material
properties enter through the linear capacities (concentration per unit fugacity).
The model describes the final equilibrium, without specifying transfer kinetics.

Reference: D. Mackay, *Multimedia Environmental Models: The Fugacity Approach*,
2nd ed. (2001), Lewis Publishers, Ch. 3.
-/

namespace FormalChem.EnvironmentalAndGeochemistry.FugacityModel

open Chemlib.ChemicalEngineering.HenryLaw Chemlib.Thermodynamics.ChemicalPotential
open scoped BigOperators

variable {ι : Type*} [Fintype ι]

/-- Equilibrium observations and constitutive laws, with a common fugacity standard.
`M` and `n` are amounts of the same solute, so amount and mass fractions coincide. -/
structure EquilibriumState (V Z : ι → ℝ) (M : ℝ) where
  μ₀ : ℝ
  R : ℝ
  T : ℝ
  f₀ : ℝ
  f : ι → ℝ
  C : ι → ℝ
  n : ι → ℝ
  volume_pos : ∀ i, 0 < V i
  capacity_pos : ∀ i, 0 < Z i
  total_pos : 0 < M
  gasConstant_pos : 0 < R
  temperature_pos : 0 < T
  reference_pos : 0 < f₀
  fugacity_pos : ∀ i, 0 < f i
  potential_eq : ∀ i j, chemicalPotential μ₀ R T (f i / f₀) =
    chemicalPotential μ₀ R T (f j / f₀)
  concentration_law : ∀ i, C i = Z i * f i
  amount_law : ∀ i, n i = V i * C i
  balance : ∑ i, n i = M

variable {V Z : ι → ℝ} {M : ℝ}

/-- Injectivity of the logarithmic chemical potential at positive fugacity. -/
theorem fugacity_eq (s : EquilibriumState V Z M) (i j : ι) : s.f i = s.f j := by
  have h := s.potential_eq i j
  unfold chemicalPotential at h
  have hlog := mul_left_cancel₀ (mul_pos s.gasConstant_pos s.temperature_pos).ne'
    (add_left_cancel h)
  have hact := Real.log_injOn_pos (Set.mem_Ioi.2 (div_pos (s.fugacity_pos i) s.reference_pos))
    (Set.mem_Ioi.2 (div_pos (s.fugacity_pos j) s.reference_pos)) hlog
  exact (div_left_inj₀ s.reference_pos.ne').mp hact

/-- Selecting any reference phase gives one common fugacity and all phase amounts. -/
theorem common_fugacity_and_amounts [Nonempty ι] (s : EquilibriumState V Z M) :
    ∃ f > 0, ∀ i, s.f i = f ∧ s.n i = Z i * V i * f := by
  obtain ⟨j⟩ := ‹Nonempty ι›
  refine ⟨s.f j, s.fugacity_pos j, fun i => ⟨fugacity_eq s i j, ?_⟩⟩
  rw [s.amount_law, s.concentration_law, fugacity_eq s i j]
  ring

/-- The concentration partition coefficient is the ratio of the fugacity capacities. -/
theorem partition_coefficient (s : EquilibriumState V Z M) (i j : ι) :
    s.C i / s.C j = Z i / Z j := by
  rw [s.concentration_law, s.concentration_law, fugacity_eq s i j]
  exact mul_div_mul_right _ _ (s.fugacity_pos j).ne'

/-- Air is an ideal gas of partial pressure (fugacity) `p`. Water concentration is
`c * x` at mole fraction `x` and liquid molar density `c`. Thus the concentration-form
Henry constant is the mole-fraction-form constant from HenryLaw divided by `c`. -/
theorem air_water_capacity_ratio {R T pRef gas liq p x c Zair Zwater : ℝ}
    (hR : 0 < R) (hT : 0 < T) (href : 0 < pRef) (hp : 0 < p) (hx : 0 < x)
    (hc : 0 < c) (heq : Equilibrium R T pRef gas liq p x)
    (hair : Zair * p = p / (R * T)) (hwater : Zwater * p = c * x) :
    Zair / Zwater = (henryConstant R T pRef gas liq / c) / (R * T) := by
  have h := pressure_eq_henry_mul_activity hR hT href hp hx heq
  rw [← mul_div_mul_right Zair Zwater hp.ne', hair, hwater, h]
  field_simp

/-- Total amount held at unit common fugacity. -/
def totalCapacity (V Z : ι → ℝ) : ℝ := ∑ i, V i * Z i

/-- Capacity share of a compartment. Its equality to the observed fraction follows below. -/
noncomputable def capacityShare (V Z : ι → ℝ) (i : ι) : ℝ := V i * Z i / totalCapacity V Z

private theorem total_pos [Nonempty ι] (hV : ∀ i, 0 < V i) (hZ : ∀ i, 0 < Z i) :
    0 < totalCapacity V Z :=
  Finset.sum_pos (fun i _ => mul_pos (hV i) (hZ i)) Finset.univ_nonempty

/-- The balance equation admits exactly one common fugacity. -/
theorem unique_balancing_fugacity [Nonempty ι] (hV : ∀ i, 0 < V i) (hZ : ∀ i, 0 < Z i)
    (M : ℝ) : ∃! f : ℝ, ∑ i, V i * Z i * f = M := by
  have h := (total_pos hV hZ).ne'
  refine ⟨M / totalCapacity V Z, ?_, fun f hf => ?_⟩
  · dsimp only
    rw [← Finset.sum_mul]
    exact mul_div_cancel₀ _ h
  · apply (eq_div_iff h).2
    rwa [mul_comm, totalCapacity, Finset.sum_mul]

/-- Solving mass conservation for the measured fugacity of any compartment. -/
theorem fugacity_of_balance (s : EquilibriumState V Z M) (i : ι) :
    s.f i = M / totalCapacity V Z := by
  let _ : Nonempty ι := ⟨i⟩
  apply (eq_div_iff (total_pos s.volume_pos s.capacity_pos).ne').2
  rw [mul_comm, totalCapacity, Finset.sum_mul]
  refine Eq.trans ?_ s.balance
  apply Finset.sum_congr rfl
  intro j _
  rw [s.amount_law, s.concentration_law, fugacity_eq s j i, mul_assoc]

/-- The equilibrium amount from the common fugacity and the constitutive laws. -/
theorem amount_of_balance (s : EquilibriumState V Z M) (i : ι) :
    s.n i = M * (V i * Z i) / totalCapacity V Z := by
  rw [s.amount_law, s.concentration_law, fugacity_of_balance]
  ring

theorem mass_fraction (s : EquilibriumState V Z M) (i : ι) :
    s.n i / M = capacityShare V Z i := by
  rw [amount_of_balance, capacityShare]
  field_simp [s.total_pos.ne']

theorem mass_fraction_pos (s : EquilibriumState V Z M) (i : ι) : 0 < s.n i / M := by
  rw [s.amount_law, s.concentration_law]
  exact div_pos (mul_pos (s.volume_pos i) (mul_pos (s.capacity_pos i) (s.fugacity_pos i)))
    s.total_pos

theorem mass_fractions_sum_one (s : EquilibriumState V Z M) : ∑ i, s.n i / M = 1 := by
  rw [← Finset.sum_div, s.balance, div_self s.total_pos.ne']

/-- Changing the solute load preserves each equilibrium fraction. -/
theorem fraction_independent_of_total {N : ℝ} (s : EquilibriumState V Z M)
    (t : EquilibriumState V Z N) (i : ι) : s.n i / M = t.n i / N :=
  (mass_fraction s i).trans (mass_fraction t i).symm

/-- Two inventories may distribute the solute differently initially. If their totals
agree, every final compartment amount agrees as well. -/
theorem amount_independent_of_initial_distribution (a b : ι → ℝ)
    (s : EquilibriumState V Z (∑ j, a j)) (t : EquilibriumState V Z (∑ j, b j))
    (h : ∑ j, a j = ∑ j, b j) (i : ι) : s.n i = t.n i := by
  rw [amount_of_balance s, amount_of_balance t, h]

section Variation

variable [DecidableEq ι]

/-- Capacity of the system with compartment `i` omitted. -/
def remainingCapacity (V Z : ι → ℝ) (i : ι) : ℝ :=
  ∑ j ∈ Finset.univ.erase i, V j * Z j

private theorem remaining_pos (hV : ∀ j, 0 < V j) (hZ : ∀ j, 0 < Z j)
    (hcard : 2 ≤ Fintype.card ι) (i : ι) : 0 < remainingCapacity V Z i := by
  obtain ⟨j, hj⟩ := Fintype.exists_ne_of_one_lt_card hcard i
  exact Finset.sum_pos (fun k _ => mul_pos (hV k) (hZ k))
    ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩⟩

private theorem total_update (i : ι) (x : ℝ) :
    totalCapacity V (Function.update Z i x) = V i * x + remainingCapacity V Z i := by
  unfold totalCapacity remainingCapacity
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), Function.update_self, add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

private theorem own_share_update (i : ι) (x : ℝ) :
    capacityShare V (Function.update Z i x) i =
      V i * x / (V i * x + remainingCapacity V Z i) := by
  rw [capacityShare, total_update, Function.update_self]

omit [DecidableEq ι] in
private theorem share_swap (V Z : ι → ℝ) (i : ι) : capacityShare V Z i = capacityShare Z V i := by
  simp only [capacityShare, totalCapacity, mul_comm]

/-- Algebraic strict increase when only the focal fugacity capacity varies. -/
theorem strictMonoOn_own_capacity (hV : ∀ j, 0 < V j) (hZ : ∀ j, 0 < Z j)
    (hcard : 2 ≤ Fintype.card ι) (i : ι) :
    StrictMonoOn (fun x => capacityShare V (Function.update Z i x) i) (Set.Ioi 0) := by
  intro x hx y hy hxy
  change 0 < x at hx
  change 0 < y at hy
  simp only [own_share_update]
  have hr := remaining_pos hV hZ hcard i
  apply (div_lt_div_iff₀ (add_pos (mul_pos (hV i) hx) hr) (add_pos (mul_pos (hV i) hy) hr)).2
  nlinarith only [mul_pos (mul_pos (hV i) (sub_pos.mpr hxy)) hr]

/-- Exchanging the two factors of each weight gives strict increase in focal volume. -/
theorem strictMonoOn_own_volume (hV : ∀ j, 0 < V j) (hZ : ∀ j, 0 < Z j)
    (hcard : 2 ≤ Fintype.card ι) (i : ι) :
    StrictMonoOn (fun x => capacityShare (Function.update V i x) Z i) (Set.Ioi 0) := by
  simp_rw [share_swap (Function.update V i _) Z]
  exact strictMonoOn_own_capacity hZ hV hcard i

/-- The capacity partial derivative, evaluated by holding all other entries fixed. -/
theorem own_capacity_hasDerivAt (hV : ∀ j, 0 < V j) (hZ : ∀ j, 0 < Z j)
    (hcard : 2 ≤ Fintype.card ι) (i : ι) {x : ℝ} (hx : 0 < x) :
    let g := fun y => capacityShare V (Function.update Z i y) i
    HasDerivAt g (V i * remainingCapacity V Z i / (V i * x + remainingCapacity V Z i)^2) x ∧
      0 < deriv g x := by
  dsimp only
  simp only [own_share_update]
  have hr := remaining_pos hV hZ hcard i
  have hd := add_pos (mul_pos (hV i) hx) hr
  have hn := (hasDerivAt_id x).const_mul (V i)
  have h : HasDerivAt (fun y => V i * y / (V i * y + remainingCapacity V Z i))
      (V i * remainingCapacity V Z i / (V i * x + remainingCapacity V Z i)^2) x := by
    apply (hn.div (hn.add_const _) hd.ne').congr_deriv
    dsimp
    ring
  exact ⟨h, h.deriv.symm ▸ div_pos (mul_pos (hV i) hr) (sq_pos_of_pos hd)⟩

/-- The volume partial derivative at each positive focal volume. -/
theorem own_volume_hasDerivAt (hV : ∀ j, 0 < V j) (hZ : ∀ j, 0 < Z j)
    (hcard : 2 ≤ Fintype.card ι) (i : ι) {x : ℝ} (hx : 0 < x) :
    let g := fun y => capacityShare (Function.update V i y) Z i
    HasDerivAt g (Z i * remainingCapacity Z V i / (Z i * x + remainingCapacity Z V i)^2) x ∧
      0 < deriv g x := by
  dsimp only
  simp_rw [share_swap (Function.update V i _) Z]
  exact own_capacity_hasDerivAt hZ hV hcard i hx

/-- Raising another compartment's capacity increases the denominator at fixed numerator. -/
theorem strictAntiOn_other_capacity (hV : ∀ j, 0 < V j) (hZ : ∀ j, 0 < Z j)
    {i k : ι} (hik : i ≠ k) :
    StrictAntiOn (fun x => capacityShare V (Function.update Z k x) i) (Set.Ioi 0) := by
  intro x hx y _ hxy
  change 0 < x at hx
  have hr : 0 ≤ remainingCapacity V Z k :=
    Finset.sum_nonneg (fun j _ => (mul_pos (hV j) (hZ j)).le)
  simp only [capacityShare, total_update, Function.update_of_ne hik]
  exact div_lt_div_of_pos_left (mul_pos (hV i) (hZ i))
    (add_pos_of_pos_of_nonneg (mul_pos (hV k) hx) hr)
    (add_lt_add_left (mul_lt_mul_of_pos_left hxy (hV k)) _)

end Variation

end FormalChem.EnvironmentalAndGeochemistry.FugacityModel
