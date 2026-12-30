module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Chemlib.Electrochemistry.ElectrochemicalPotential

/-!
# Ion-selective membrane electrodes at steady state

Skoog, Holler and Crouch, Principles of Instrumental Analysis, 6th ed. (2007),
Ch. 23. Activities are dimensionless. A fixed internal activity and reference
potential are absorbed into the intercept. The Nikolsky–Eisenman mixing rule
supplies an effective activity to the Nernst membrane balance.
The background detection limit is the intersection of extrapolated calibration
branches (IUPAC Recommendations 1994, term 4); it is distinct from a chosen
error tolerance. Drift and response time are outside this steady-state model.

## IonSelectiveElectrodeModel

The binary model treats a single aqueous–membrane boundary at a common
temperature. Both counterions have positive activities and nonzero charge
numbers of the same sign. The gas constant, absolute temperature and Faraday
constant are positive. The response excludes membrane diffusion potentials,
liquid-junction potentials and ion pairing.

The populations `m_i` and `m_j` measure occupancy in dimensionless charge
equivalents. Each ion of species k occupies `|z_k|` unit-charge sites, so
complete occupancy gives `m_i + m_j = c_site`. Constant conversion factors
are absorbed into the membrane standard chemical potentials. The primary
membrane activity is `m_i`. The interferent has membrane activity `b_j`.

Eliminating the common potential step gives the exponent `r = z_i / z_j`.
Site conservation then weights `a_j ^ r` by the transfer constant times
`m_j / b_j ^ r`. The Nikolsky–Eisenman expression with the transfer constant
alone holds exactly under the site activity law `b_j = m_j ^ (1 / r)`.
For ideal ion activities (`b_j = m_j`), the correction is `m_j ^ (1 - r)`.
It cancels for equal valences. For unequal valences the ideal response is
implicit in the site population, as in the phase-boundary treatment of
E. Bakker, J. Electroanal. Chem. 639 (2010), 1–7. The multi-ion mixing rule
in `nikolskyEisenman` remains an empirical input.

## Physical Scope
- Quantities use the units and types declared by this module.
- Positivity and regularity hypotheses mark its admissible regime.
- Equations follow the stated coordinates and constitutive conventions.
- Results cover the finite or asymptotic regime in their hypotheses.
- Behavior outside those hypotheses is not inferred by these results.
-/

@[expose] public section

namespace FormalChem.AnalyticalChemistry.IonSelectiveElectrodeSelectivity

noncomputable section

open Filter
open scoped Topology NNReal

/-- Electrical work balances the chemical potential change at effective activity x. -/
structure IonSelectiveElectrodeModel (potential : ℝ → ℝ) (E₀ R T F : ℝ) (z : ℤ) : Prop where
  gasConstant_pos : 0 < R
  temperature_pos : 0 < T
  faraday_pos : 0 < F
  charge_ne : z ≠ 0
  balance : ∀ x, 0 < x → (z : ℝ) * F * (potential x - E₀) = R * T * Real.log x

/-- The electrode assumptions are satisfiable. -/
theorem IonSelectiveElectrodeModel_nonempty :
    Nonempty (IonSelectiveElectrodeModel Real.log 0 1 1 1 1) := by
  exact ⟨⟨zero_lt_one, zero_lt_one, zero_lt_one, by norm_num, fun _ _ => by simp⟩⟩

/-- Signed thermal voltage for a primary ion of charge number z. -/
def nernstFactor (R T F : ℝ) (z : ℤ) : ℝ := R * T / ((z : ℝ) * F)

section IonExchange

open Chemlib.Electrochemistry.ElectrochemicalPotential
open Chemlib.Thermodynamics.ChemicalPotential

/-- Equal-valence ions equilibrate across the same potential step and fill all membrane sites. -/
structure IonExchangeEquilibrium (R T F : ℝ) (z : ℤ)
    (μ0_i_aq μ0_i_mem μ0_j_aq μ0_j_mem φ_aq φ_mem c_site a_i a_j m_i m_j : ℝ) : Prop where
  gasConstant_pos : 0 < R
  temperature_pos : 0 < T
  faraday_pos : 0 < F
  charge_ne : z ≠ 0
  sites_pos : 0 < c_site
  aq_i_pos : 0 < a_i
  aq_j_pos : 0 < a_j
  mem_i_pos : 0 < m_i
  mem_j_pos : 0 < m_j
  site_balance : m_i + m_j = c_site
  balance_i : idealElectrochem μ0_i_aq R T a_i z F φ_aq =
    idealElectrochem μ0_i_mem R T m_i z F φ_mem
  balance_j : idealElectrochem μ0_j_aq R T a_j z F φ_aq =
    idealElectrochem μ0_j_mem R T m_j z F φ_mem

/-- Relative preference of the membrane for ion j over ion i. -/
def exchangeConstant (R T μ0_i_aq μ0_i_mem μ0_j_aq μ0_j_mem : ℝ) : ℝ :=
  Real.exp (((μ0_i_mem - μ0_i_aq) - (μ0_j_mem - μ0_j_aq)) / (R * T))

/-- Standard transfer and site capacity contributions to the potential step. -/
def phaseBoundaryIntercept (R T F : ℝ) (z : ℤ) (μ0_i_aq μ0_i_mem c_site : ℝ) : ℝ :=
  (μ0_i_aq - μ0_i_mem - R * T * Real.log c_site) / ((z : ℝ) * F)

/-- Two counterions fill the fixed charge capacity and equilibrate across one potential
step. The activity `b_j` is distinguished from the charge-equivalent population `m_j`. -/
structure BinaryIonExchangeEquilibrium (R T F : ℝ) (z_i z_j : ℤ)
    (μ0_i_aq μ0_i_mem μ0_j_aq μ0_j_mem φ_aq φ_mem c_site a_i a_j m_i m_j b_j : ℝ) : Prop where
  gasConstant_pos : 0 < R
  temperature_pos : 0 < T
  faraday_pos : 0 < F
  sameSign : 0 < (z_i : ℝ) / z_j
  sites_pos : 0 < c_site
  aq_i_pos : 0 < a_i
  aq_j_pos : 0 < a_j
  mem_i_pos : 0 < m_i
  mem_j_pos : 0 < m_j
  activity_j_pos : 0 < b_j
  site_balance : m_i + m_j = c_site
  balance_i : idealElectrochem μ0_i_aq R T a_i z_i F φ_aq =
    idealElectrochem μ0_i_mem R T m_i z_i F φ_mem
  balance_j : idealElectrochem μ0_j_aq R T a_j z_j F φ_aq =
    idealElectrochem μ0_j_mem R T b_j z_j F φ_mem

/-- A monovalent and a divalent ion with ideal activities at a nonzero potential step. -/
theorem binaryIonExchangeEquilibrium_nonempty :
    Nonempty (BinaryIonExchangeEquilibrium 1 1 1 1 2 0 0 0 0 0 (Real.log 2)
      (3/2) 2 2 1 (1/2) (1/2)) := by
  refine ⟨?_⟩
  constructor <;> norm_num [idealElectrochem, electrochem, chemicalPotential]
  rw [one_div, Real.log_inv]
  ring

/-- Transfer constant for exchanging one primary ion against `z_i / z_j` interferent ions. -/
def valenceExchangeConstant (R T : ℝ) (z_i z_j : ℤ)
    (μ0_i_aq μ0_i_mem μ0_j_aq μ0_j_mem : ℝ) : ℝ :=
  Real.exp (((μ0_i_mem - μ0_i_aq) - (z_i : ℝ) / z_j * (μ0_j_mem - μ0_j_aq)) / (R * T))

namespace BinaryIonExchangeEquilibrium

variable {R T F : ℝ} {z_i z_j : ℤ}
  {μ0_i_aq μ0_i_mem μ0_j_aq μ0_j_mem φ_aq φ_mem c_site a_i a_j m_i m_j b_j : ℝ}
  (h : BinaryIonExchangeEquilibrium R T F z_i z_j μ0_i_aq μ0_i_mem μ0_j_aq μ0_j_mem
    φ_aq φ_mem c_site a_i a_j m_i m_j b_j)

include h

/-- Scaling the second balance by the charge ratio cancels the electrical work. -/
theorem partition_ratio :
    let r := (z_i : ℝ) / z_j
    b_j ^ r / m_i =
      valenceExchangeConstant R T z_i z_j μ0_i_aq μ0_i_mem μ0_j_aq μ0_j_mem * (a_j ^ r / a_i) := by
  intro r
  have hi := h.balance_i
  have hj := h.balance_j
  unfold idealElectrochem electrochem chemicalPotential at hi hj
  have hz : r * (z_j : ℝ) = z_i := div_mul_cancel₀ _ (div_ne_zero_iff.mp h.sameSign.ne').2
  have hb := Real.rpow_pos_of_pos h.activity_j_pos r
  have ha := Real.rpow_pos_of_pos h.aq_j_pos r
  rw [← Real.exp_log (div_pos hb h.mem_i_pos), valenceExchangeConstant,
    ← Real.exp_log (div_pos ha h.aq_i_pos), ← Real.exp_add]
  apply congrArg Real.exp
  rw [Real.log_div hb.ne' h.mem_i_pos.ne', Real.log_div ha.ne' h.aq_i_pos.ne',
    Real.log_rpow h.activity_j_pos, Real.log_rpow h.aq_j_pos, ← sub_eq_iff_eq_add,
    eq_div_iff (mul_pos h.gasConstant_pos h.temperature_pos).ne']
  linear_combination hi - r * hj + F * (φ_aq - φ_mem) * hz

/-- The activity ratio determines both charge-equivalent populations after normalization
by the fixed site capacity. -/
theorem membrane_fractions :
    let r := (z_i : ℝ) / z_j
    let K := valenceExchangeConstant R T z_i z_j μ0_i_aq μ0_i_mem μ0_j_aq μ0_j_mem
    let B := m_j / b_j ^ r * (K * a_j ^ r)
    m_i = c_site * a_i / (a_i + B) ∧ m_j = c_site * B / (a_i + B) := by
  intro r K B
  have hb := Real.rpow_pos_of_pos h.activity_j_pos r
  have hB : 0 < B := mul_pos (div_pos h.mem_j_pos hb)
    (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos h.aq_j_pos r))
  have hd := (add_pos h.aq_i_pos hB).ne'
  have hr : m_j / m_i = B / a_i := by
    dsimp only [B, K, r]
    rw [mul_div_assoc, mul_div_assoc, ← h.partition_ratio,
      div_mul_div_cancel₀ hb.ne']
  rw [div_eq_div_iff h.mem_i_pos.ne' h.aq_i_pos.ne'] at hr
  rw [← h.site_balance, eq_div_iff hd, eq_div_iff hd]
  constructor
  · linear_combination -hr
  · linear_combination hr

/-- The exact potential step includes the conversion from membrane activity to occupancy. -/
theorem phaseBoundaryPotential :
    let r := (z_i : ℝ) / z_j
    let K := valenceExchangeConstant R T z_i z_j μ0_i_aq μ0_i_mem μ0_j_aq μ0_j_mem
    φ_mem - φ_aq = phaseBoundaryIntercept R T F z_i μ0_i_aq μ0_i_mem c_site +
      nernstFactor R T F z_i * Real.log (a_i + m_j / b_j ^ r * (K * a_j ^ r)) := by
  intro r K
  have hi := h.balance_i
  unfold idealElectrochem electrochem chemicalPotential at hi
  have hB : 0 < m_j / b_j ^ r * (K * a_j ^ r) :=
    mul_pos (div_pos h.mem_j_pos (Real.rpow_pos_of_pos h.activity_j_pos r))
      (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos h.aq_j_pos r))
  rw [h.membrane_fractions.1, Real.log_div (mul_pos h.sites_pos h.aq_i_pos).ne'
      (add_pos h.aq_i_pos hB).ne', Real.log_mul h.sites_pos.ne' h.aq_i_pos.ne'] at hi
  have hz := (div_ne_zero_iff.mp h.sameSign.ne').1
  rw [phaseBoundaryIntercept, nernstFactor, div_mul_eq_mul_div, ← add_div,
    eq_div_iff (mul_ne_zero hz h.faraday_pos.ne')]
  linear_combination -hi

/-- For ideal ion activities, the population of j is the unique nonnegative solution of
the site balance after eliminating the potential and the population of i. -/
theorem ideal_occupancy_iff (hideal : b_j = m_j) {x : ℝ} (hx : 0 ≤ x) :
    let r := (z_i : ℝ) / z_j
    let K := valenceExchangeConstant R T z_i z_j μ0_i_aq μ0_i_mem μ0_j_aq μ0_j_mem
    a_i * x ^ r = K * a_j ^ r * (c_site - x) ↔ x = m_j := by
  intro r K
  have hB : 0 < K * a_j ^ r := mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos h.aq_j_pos r)
  have he : a_i * m_j ^ r = K * a_j ^ r * (c_site - m_j) := by
    have hp : b_j ^ r / m_i = K * (a_j ^ r / a_i) := h.partition_ratio
    rw [hideal, ← mul_div_assoc, div_eq_div_iff h.mem_i_pos.ne' h.aq_i_pos.ne'] at hp
    rw [← h.site_balance, add_sub_cancel_right, mul_comm a_i]
    exact hp
  have hm : StrictMonoOn (fun y => a_i * y ^ r - K * a_j ^ r * (c_site - y)) (Set.Ici 0) := by
    intro y hy w _ hyw
    exact sub_lt_sub (mul_lt_mul_of_pos_left (Real.rpow_lt_rpow hy hyw h.sameSign) h.aq_i_pos)
      (mul_lt_mul_of_pos_left (sub_lt_sub_left hyw c_site) hB)
  rw [← hm.injOn.eq_iff (Set.mem_Ici.mpr hx) (Set.mem_Ici.mpr h.mem_j_pos.le)]
  simp only [he, sub_self, sub_eq_zero]

/-- The ideal binary response retains an occupancy factor for unequal charge numbers. -/
theorem ideal_phaseBoundaryPotential (hideal : b_j = m_j) :
    let r := (z_i : ℝ) / z_j
    let K := valenceExchangeConstant R T z_i z_j μ0_i_aq μ0_i_mem μ0_j_aq μ0_j_mem
    φ_mem - φ_aq = phaseBoundaryIntercept R T F z_i μ0_i_aq μ0_i_mem c_site +
      nernstFactor R T F z_i * Real.log (a_i + m_j ^ (1 - r) * (K * a_j ^ r)) := by
  simpa only [hideal, Real.rpow_sub h.mem_j_pos, Real.rpow_one] using h.phaseBoundaryPotential

/-- The transfer constant alone gives the Nikolsky–Eisenman voltage exactly when the
interferent activity follows the indicated power of its site population. -/
theorem nikolskyEisenman_iff :
    let r := (z_i : ℝ) / z_j
    let K := valenceExchangeConstant R T z_i z_j μ0_i_aq μ0_i_mem μ0_j_aq μ0_j_mem
    φ_mem - φ_aq = phaseBoundaryIntercept R T F z_i μ0_i_aq μ0_i_mem c_site +
      nernstFactor R T F z_i * Real.log (a_i + K * a_j ^ r) ↔ b_j = m_j ^ r⁻¹ := by
  intro r K
  have hB : 0 < K * a_j ^ r := mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos h.aq_j_pos r)
  have hb := Real.rpow_pos_of_pos h.activity_j_pos r
  have hN : nernstFactor R T F z_i ≠ 0 := div_ne_zero
    (mul_pos h.gasConstant_pos h.temperature_pos).ne'
    (mul_ne_zero (div_ne_zero_iff.mp h.sameSign.ne').1 h.faraday_pos.ne')
  have hp := add_pos h.aq_i_pos (mul_pos (div_pos h.mem_j_pos hb) hB)
  rw [h.phaseBoundaryPotential, add_right_inj, mul_right_inj' hN,
    Real.log_injOn_pos.eq_iff (Set.mem_Ioi.mpr hp) (Set.mem_Ioi.mpr (add_pos h.aq_i_pos hB)),
    add_right_inj, mul_eq_right₀ hB.ne', div_eq_one_iff_eq hb.ne',
    Real.eq_rpow_inv h.activity_j_pos.le h.mem_j_pos.le h.sameSign.ne', eq_comm]

/-- Under the site activity law, the two populations have explicit normalized weights. -/
theorem nikolskyEisenman_fractions (hsite : b_j = m_j ^ ((z_i : ℝ) / z_j)⁻¹) :
    let r := (z_i : ℝ) / z_j
    let K := valenceExchangeConstant R T z_i z_j μ0_i_aq μ0_i_mem μ0_j_aq μ0_j_mem
    m_i = c_site * a_i / (a_i + K * a_j ^ r) ∧
    m_j = c_site * (K * a_j ^ r) / (a_i + K * a_j ^ r) := by
  have hb := (Real.eq_rpow_inv h.activity_j_pos.le h.mem_j_pos.le h.sameSign.ne').mp hsite
  simpa only [hb, div_self h.mem_j_pos.ne', one_mul] using h.membrane_fractions

end BinaryIonExchangeEquilibrium

variable {R T F : ℝ} {z : ℤ}
  {μ0_i_aq μ0_i_mem μ0_j_aq μ0_j_mem φ_aq φ_mem c_site a_i a_j m_i m_j : ℝ}
  (h : IonExchangeEquilibrium R T F z μ0_i_aq μ0_i_mem μ0_j_aq μ0_j_mem
    φ_aq φ_mem c_site a_i a_j m_i m_j)

include h in
/-- The equal-valence model is the ideal binary model with a common charge number. -/
theorem IonExchangeEquilibrium.toBinary :
    BinaryIonExchangeEquilibrium R T F z z μ0_i_aq μ0_i_mem μ0_j_aq μ0_j_mem
      φ_aq φ_mem c_site a_i a_j m_i m_j m_j := by
  have hz : (z : ℝ) ≠ 0 := by exact_mod_cast h.charge_ne
  exact ⟨h.gasConstant_pos, h.temperature_pos, h.faraday_pos, by rw [div_self hz]; exact one_pos,
    h.sites_pos, h.aq_i_pos, h.aq_j_pos, h.mem_i_pos, h.mem_j_pos, h.mem_j_pos,
    h.site_balance, h.balance_i, h.balance_j⟩

include h in
/-- Equal charge numbers cancel the electrical work in the difference of balances. -/
theorem ionExchange_partition_ratio :
    m_j / m_i = exchangeConstant R T μ0_i_aq μ0_i_mem μ0_j_aq μ0_j_mem * (a_j / a_i) := by
  have hz : (z : ℝ) ≠ 0 := by exact_mod_cast h.charge_ne
  simpa only [valenceExchangeConstant, div_self hz, Real.rpow_one, one_mul, exchangeConstant]
    using h.toBinary.partition_ratio

include h in
/-- Site conservation normalizes the two weighted activities. -/
theorem ionExchange_membrane_fractions :
    let K_ex := exchangeConstant R T μ0_i_aq μ0_i_mem μ0_j_aq μ0_j_mem
    m_i = c_site * a_i / (a_i + K_ex * a_j) ∧
    m_j = c_site * (K_ex * a_j) / (a_i + K_ex * a_j) := by
  have hz : (z : ℝ) ≠ 0 := by exact_mod_cast h.charge_ne
  simpa only [valenceExchangeConstant, div_self hz, Real.rpow_one, one_mul, exchangeConstant,
    div_self h.mem_j_pos.ne'] using h.toBinary.membrane_fractions

include h in
/-- The binary phase boundary obeys the signed Nernst law for either charge sign. -/
theorem ionExchange_phaseBoundaryPotential :
    φ_mem - φ_aq = phaseBoundaryIntercept R T F z μ0_i_aq μ0_i_mem c_site +
      nernstFactor R T F z * Real.log
        (a_i + exchangeConstant R T μ0_i_aq μ0_i_mem μ0_j_aq μ0_j_mem * a_j) := by
  have hz : (z : ℝ) ≠ 0 := by exact_mod_cast h.charge_ne
  simpa only [valenceExchangeConstant, div_self hz, Real.rpow_one, one_mul, exchangeConstant,
    div_self h.mem_j_pos.ne'] using h.toBinary.phaseBoundaryPotential

/-- Reversing the exchange reverses the sign of the transfer free energy. -/
theorem ionExchange_reciprocity (R T μ0_i_aq μ0_i_mem μ0_j_aq μ0_j_mem : ℝ) :
    exchangeConstant R T μ0_i_aq μ0_i_mem μ0_j_aq μ0_j_mem *
      exchangeConstant R T μ0_j_aq μ0_j_mem μ0_i_aq μ0_i_mem = 1 := by
  unfold exchangeConstant
  rw [← Real.exp_add, ← add_div, sub_add_sub_cancel, sub_self, zero_div, Real.exp_zero]

/-- Identical transfer energies and aqueous activities give equal site populations. -/
theorem ionExchangeEquilibrium_nonempty :
    Nonempty (IonExchangeEquilibrium 1 1 1 1 0 0 0 0 0 (Real.log 2) 1 1 1 (1/2) (1/2)) := by
  refine ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_⟩⟩ <;>
    simp [idealElectrochem, electrochem, chemicalPotential, Real.log_inv]

end IonExchange

/-- Each interfering ion has the same charge sign as the primary ion. -/
structure Interferent (z : ℤ) where
  /-- Charge number of the interfering ion. -/
  charge : ℤ
  sameSign : 0 < (z : ℝ) / charge
  /-- Activity of the interfering ion. -/
  activity : ℝ≥0
  /-- Potentiometric selectivity coefficient. -/
  coefficient : ℝ≥0

/-- Empirical activity contribution in primary-ion units. -/
def contribution {z : ℤ} (j : Interferent z) : ℝ :=
  (j.coefficient : ℝ) * (j.activity : ℝ) ^ ((z : ℝ) / j.charge)

variable {potential : ℝ → ℝ} {E₀ R T F : ℝ} {z : ℤ}

/-- The assumptions give a nonzero Nernst factor and logarithmic response. -/
theorem IonSelectiveElectrodeModel_bridge (h : IonSelectiveElectrodeModel potential E₀ R T F z) :
    nernstFactor R T F z ≠ 0 ∧
      ∀ x, 0 < x → potential x = E₀ + nernstFactor R T F z * Real.log x := by
  have hz : (z : ℝ) ≠ 0 := by exact_mod_cast h.charge_ne
  have hd := mul_ne_zero hz h.faraday_pos.ne'
  refine ⟨div_ne_zero (mul_pos h.gasConstant_pos h.temperature_pos).ne' hd, ?_⟩
  intro x hx
  have hb := h.balance x hx
  unfold nernstFactor
  field_simp [hd, hz, h.faraday_pos.ne']
  linear_combination hb

variable (h : IonSelectiveElectrodeModel potential E₀ R T F z)
include h

/-- The reference potential cancels between two equilibrium measurements. -/
theorem nernstPotentialDifference {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    potential x - potential y = nernstFactor R T F z * Real.log (x / y) := by
  obtain ⟨_, he⟩ := IonSelectiveElectrodeModel_bridge h
  rw [he x hx, he y hy, Real.log_div hx.ne' hy.ne']
  ring

/-- Substituting the empirical mixing rule in the membrane balance gives the emf. -/
theorem nikolskyEisenman {ι : Type*} (ions : Finset ι) (j : ι → Interferent z)
    {a effective : ℝ} (ha : 0 < a)
    (mixing : effective = a + ∑ i ∈ ions, contribution (j i)) :
    potential effective = E₀ + nernstFactor R T F z *
      Real.log (a + ∑ i ∈ ions, ((j i).coefficient : ℝ) *
        ((j i).activity : ℝ) ^ ((z : ℝ) / (j i).charge)) := by
  subst effective
  have hb : 0 ≤ ∑ i ∈ ions, contribution (j i) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (j i).coefficient.coe_nonneg
      (Real.rpow_nonneg (j i).activity.coe_nonneg _)
  exact (IonSelectiveElectrodeModel_bridge h).2 _ (add_pos_of_pos_of_nonneg ha hb)

/-- Inverting the primary-only calibration gives the effective activity. -/
theorem apparentActivity_eq {apparent effective : ℝ} (hx : 0 < apparent) (hm : 0 < effective)
    (reading : potential apparent = potential effective) : apparent = effective := by
  obtain ⟨hs, he⟩ := IonSelectiveElectrodeModel_bridge h
  rw [he _ hx, he _ hm] at reading
  exact Real.log_injOn_pos hx hm (mul_left_cancel₀ hs (add_left_cancel reading))

/-- Equal pure-solution readings identify the selectivity coefficient. -/
theorem selectivityCoefficient_equalPotential (j : Interferent z) {a : ℝ}
    (ha : 0 < a) (hb : 0 < j.activity) (hk : 0 < j.coefficient)
    (reading : potential a = potential (contribution j)) :
    (j.coefficient : ℝ) = a / (j.activity : ℝ) ^ ((z : ℝ) / j.charge) := by
  have hp := Real.rpow_pos_of_pos (show 0 < (j.activity : ℝ) from hb) ((z : ℝ) / j.charge)
  have hc : 0 < contribution j := mul_pos (show 0 < (j.coefficient : ℝ) from hk) hp
  exact (eq_div_iff hp.ne').2 (apparentActivity_eq h ha hc reading).symm

/-- Exact threshold for relative activity error on primary-only calibration. -/
theorem relativeActivityError_le_iff {apparent a B tolerance : ℝ} (ha : 0 < a)
    (hB : 0 ≤ B) (hx : 0 < apparent) (reading : potential apparent = potential (a + B)) :
    |(apparent - a) / a| ≤ tolerance ↔ B ≤ tolerance * a := by
  rw [apparentActivity_eq h hx (by linarith) reading, add_sub_cancel_left,
    abs_of_nonneg (div_nonneg hB ha.le), div_le_iff₀ ha]

/-- Signed potential bias from a fixed interfering background. -/
theorem interferencePotentialError {a B : ℝ} (ha : 0 < a) (hm : 0 < a + B) :
    potential (a + B) - potential a = nernstFactor R T F z * Real.log (1 + B / a) := by
  rw [nernstPotentialDifference h hm ha, add_div, div_self ha.ne']

/-- A voltage tolerance expressed in thermal-voltage units gives a relative activity cutoff. -/
theorem potentialError_le_iff {a B t : ℝ} (ha : 0 < a) (hB : 0 ≤ B) :
    |potential (a + B) - potential a| ≤ |nernstFactor R T F z| * t ↔
      B ≤ (Real.exp t - 1) * a := by
  have hq := div_nonneg hB ha.le
  have hp : 0 < 1 + B / a := by linarith
  rw [interferencePotentialError h ha (by linarith), abs_mul,
    abs_of_nonneg (Real.log_nonneg (by linarith)), mul_le_mul_iff_right₀
      (abs_pos.mpr (IonSelectiveElectrodeModel_bridge h).1), Real.log_le_iff_le_exp hp,
    ← div_le_iff₀ ha]
  constructor <;> intro hh <;> linarith

/-- At vanishing primary activity the response tends to the background plateau. -/
theorem backgroundPlateau {B : ℝ} (hB : 0 < B) :
    Tendsto (fun a => potential (a + B)) (𝓝[>] 0) (𝓝 (potential B)) := by
  obtain ⟨_, he⟩ := IonSelectiveElectrodeModel_bridge h
  rw [he B hB]
  have hc : ContinuousAt (fun a : ℝ => E₀ + nernstFactor R T F z * Real.log (a + B)) 0 := by
    fun_prop (disch := simpa using hB.ne')
  have ht := hc.continuousWithinAt (s := Set.Ioi 0) |>.tendsto
  simp only [zero_add] at ht
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with a ha
  exact (he _ (add_pos (show 0 < a from ha) hB)).symm

/-- At high primary activity the voltage approaches the primary-only calibration line. -/
theorem highActivityAsymptote {B : ℝ} (hB : 0 ≤ B) :
    Tendsto (fun a => potential (a + B) - potential a) atTop (𝓝 0) := by
  have hq : Tendsto (fun a : ℝ => B / a) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using tendsto_const_nhds (x := B) |>.mul
      (tendsto_inv_atTop_zero : Tendsto (fun a : ℝ => a⁻¹) atTop (𝓝 0))
  have hl := (tendsto_const_nhds (x := (1 : ℝ))).add hq
  have hg := (tendsto_const_nhds (x := nernstFactor R T F z)).mul (hl.log (by norm_num))
  apply (show Tendsto (fun a : ℝ => nernstFactor R T F z * Real.log (1 + B / a))
    atTop (𝓝 0) by simpa using hg).congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
  exact (interferencePotentialError h ha (by linarith)).symm

/-- The extrapolated line and plateau intersect exactly at the background activity. -/
theorem detectionLimit_iff {ι : Type*} (ions : Finset ι) (j : ι → Interferent z)
    {a : ℝ} (ha : 0 < a) (hB : 0 < ∑ i ∈ ions, contribution (j i)) :
    potential a = potential (∑ i ∈ ions, contribution (j i)) ↔
      a = ∑ i ∈ ions, contribution (j i) :=
  ⟨apparentActivity_eq h ha hB, congrArg potential⟩

/-- The change over one decade has the sign of the primary charge. -/
theorem decadeSlope {a : ℝ} (ha : 0 < a) :
    potential (10 * a) - potential a = nernstFactor R T F z * Real.log 10 := by
  rw [nernstPotentialDifference h (by positivity) ha, mul_div_cancel_right₀ _ ha.ne']

omit h in
/-- With SI constants at 298.15 K, the signed slope in mV/dec is within
0.005 / |z| of 59.16 / z. The quoted decimal is rounded. -/
theorem roomTemperatureSlope
    (model : IonSelectiveElectrodeModel potential E₀ 8.31446261815324 298.15 96485.3321233100184 z)
    {a : ℝ} (ha : 0 < a) :
    |1000 * (potential (10 * a) - potential a) - 59.16 / (z : ℝ)| < 0.005 / |(z : ℝ)| := by
  have hz : (z : ℝ) ≠ 0 := by exact_mod_cast model.charge_ne
  rw [decadeSlope model ha]
  let c : ℝ := 1000 * (8.31446261815324 * 298.15 / 96485.3321233100184)
  have he : 1000 * (nernstFactor 8.31446261815324 298.15 96485.3321233100184 z *
      Real.log 10) - 59.16 / (z : ℝ) = (c * Real.log 10 - 59.16) / (z : ℝ) := by
    dsimp [c, nernstFactor]
    ring
  rw [he, abs_div, div_lt_div_iff_of_pos_right (abs_pos.mpr hz), abs_lt, Real.log_ten_eq]
  norm_num [c]
  constructor <;> linarith [Real.log_two_gt_d9, Real.log_two_lt_d9,
    Real.log_five_gt_d9, Real.log_five_lt_d9]

/-- A membrane transmitting a fraction of the ideal voltage change has a strictly
smaller decade-slope magnitude, for either sign of primary charge. -/
theorem subNernstianSlope {observed : ℝ → ℝ} {gain a : ℝ} (ha : 0 < a)
    (hg : 0 < gain) (hg' : gain < 1)
    (response : ∀ x, 0 < x → observed x - observed 1 = gain * (potential x - potential 1)) :
    observed (10 * a) - observed a = gain * (nernstFactor R T F z * Real.log 10) ∧
      |observed (10 * a) - observed a| < |potential (10 * a) - potential a| := by
  have eq : observed (10 * a) - observed a = gain * (potential (10 * a) - potential a) := by
    linear_combination response _ (show 0 < 10 * a by positivity) - response _ ha
  rw [eq, decadeSlope h ha, abs_mul gain, abs_of_pos hg]
  exact ⟨rfl, mul_lt_of_lt_one_left (abs_pos.mpr (mul_ne_zero
    (IonSelectiveElectrodeModel_bridge h).1 (Real.log_pos (by norm_num)).ne')) hg'⟩

/-- Local slope per log10 activity unit at primary activity a and fixed background B. -/
theorem mixedDecadeSlope {a B : ℝ} (ha : 0 < a) (hB : 0 ≤ B) :
    HasDerivAt (fun u => potential (a * Real.exp (Real.log 10 * u) + B))
      ((nernstFactor R T F z * Real.log 10) * (a / (a + B))) 0 := by
  have hd := (((hasDerivAt_id (0 : ℝ)).const_mul (Real.log 10)).exp.const_mul a).add_const B
  have hp : 0 < a + B := by linarith
  have hlog := hd.log (by simpa using hp.ne')
  have hs := (hlog.const_mul (nernstFactor R T F z)).const_add E₀
  apply HasDerivAt.congr_of_eventuallyEq (hs.congr_deriv ?_)
  · filter_upwards with u
    rw [(IonSelectiveElectrodeModel_bridge h).2 _ (add_pos_of_pos_of_nonneg (mul_pos ha
  (Real.exp_pos _)) hB)]
    rfl
  · simp
    ring

/-- The derivative in the relative interferent load at zero gives the first-order
voltage error coefficient. -/
theorem firstOrderInterference {a : ℝ} (ha : 0 < a) :
    HasDerivAt (fun q => potential (a + a * q) - potential a) (nernstFactor R T F z) 0 := by
  have hd := ((hasDerivAt_id (0 : ℝ)).const_add 1).log (by norm_num)
  have hs := hd.const_mul (nernstFactor R T F z)
  apply (hs.congr_deriv (by simp)).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds (show (-1 : ℝ) < 0 by norm_num)] with q hq
  rw [interferencePotentialError h ha (by nlinarith [mul_pos ha (show 0 < q + 1 by linarith)])]
  simp [mul_div_cancel_left₀ _ ha.ne', add_comm]

end

end FormalChem.AnalyticalChemistry.IonSelectiveElectrodeSelectivity
