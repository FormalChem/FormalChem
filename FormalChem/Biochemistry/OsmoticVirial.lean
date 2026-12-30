module

public import Chemlib.Foundations.Premises
public import Chemlib.Foundations.Units
public import Chemlib.StatisticalMechanics.BoltzmannGibbs
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Osmotic virial expansion for a dilute protein solution

At fixed solvent chemical potential the connected pair contribution to the
log grand partition function per unit volume is the integral of the Mayer
function, with a factor 1/2 for unordered pairs. Its activity derivative
counts two particles in that term. Eliminating activity between the solvent
chemical potential and the particle count reverses the sign of the cluster
integral. The pressure and density tails below are little-o of activity squared.

The radial pair weight is relative to infinite separation. A zero weight
also permits a hard core. Pair dominance describes the sign of the dilute
pressure correction for an unaggregated neutral solute. The separate ideal
Donnan calculation uses a positive monovalent salt reservoir concentration.
Reference: Cantor and Schimmel, Biophysical Chemistry Part III (1980), Ch. 16.

## OsmoticVirialEquationModel

- **Premise structure**: `OsmoticVirialEquationModel` (`extends PositiveTemperature`; 2
  inherited fields `T`
  [`K`], `T_pos : 0 < T` and 20 local fields: solute molar mass `M` [`kg·mol⁻¹`, `mass_pos`],
  solvent partial molar volume `v` [`m³·mol⁻¹`, `volume_pos`], dimensionless radial pair weight
  `weight : ℝ → ℝ` with `integrable : IntegrableOn (shellDeficit weight) (Ioi 0)`,
  concentration-indexed functions `activity` [`m⁻³`], `mu` [`J·mol⁻¹`], `pressure` [`Pa`],
  `pressureTail`, and `countTail` [`m³`], and an activity-indexed cluster remainder `tail` [`m⁻³`,
  evaluated as `tail (activity c)`], obeying eight dilute-limit hypotheses `activity_zero`,
  `pressureTail_zero`, `countTail_zero`, `tail_value`, `tail_deriv`, `solvent_balance`,
  `solvent_cluster`, and `particle_count` on `𝓝[>] 0`); physical constants
  `boltzmannConstant.value`, `avogadroConstant.value`, and `gasConstant.value` come from
  `Chemlib.Foundations.Units` (giving `secondVirial` in `m³` per particle and `massVirial` in
  `mol·m³·kg⁻²` for mass concentration `c` in `kg·m⁻³`).
- **Physical idealizations**: Encodes the McMillan–Mayer grand-canonical cluster expansion at
  fixed solvent chemical potential up to connected pair interactions (`logGrand`, `pairCluster`,
  `secondVirial`) for an unaggregated neutral solute in an incompressible solvent of constant
  partial molar volume `v`, with spherically symmetric integrable pair deficit (`shellDeficit`,
  `integrable`) and `o(activity^2)` higher-cluster tails; separately formalizes ideal monovalent
  Donnan equilibrium (`donnan_ion_excess`, `donnan_mass_coefficient`) assuming unit ion activity
  coefficients and positive reservoir salt molarity `s`.
- **Validity regime**: Asymptotically valid in the dilute limit `c → 0⁺` (`𝓝[>] 0`, where the
  dimensionless virial correction `|M * massVirial M weight * c| ≪ 1`), yielding
  `osmoticPressure_from_solvent`, `osmoticPressure_expansion`, `reducedPressure_slope`,
  `reducedPressure_dilute`, and `OsmoticVirialEquationModel_bridge`, plus
  `repulsive_pressure_excess` (under
  `attraction m.weight < repulsion m.weight`) and `attractive_pressure_deficit` (under `repulsion
  m.weight < attraction m.weight`); for the truncated quadratic osmotic pressure with `A =
  massVirial M weight < 0`, positive osmotic stiffness `0 < deriv P c` holds if and only if `c <
  (1 / M) / (-(2 * A))` (dimensionless `-2 * M * A * c < 1`, proved in
  `quadratic_osmotic_stability`, without locating a phase transition of the full solution).
- **Failure modes**: Dropping `T_pos`, `mass_pos`, or `volume_pos` removes the hypotheses of
  `osmoticPressure_from_solvent`, `reducedPressure_slope`, `reducedPressure_dilute`,
  `repulsive_pressure_excess`, `attractive_pressure_deficit`, `quadratic_osmotic_stability`, and
  `OsmoticVirialEquationModel_bridge` (e.g., `T ≤ 0` reverses or zeroes the pressure-excess and
  stiffness
  signs, while `v = 0` prevents cancelling `m.v` in `osmoticPressure_from_solvent`); violating
  `integrable` (such as unscreened `1/r` potentials) breaks `secondVirial_split`,
  `secondVirial_pos_iff`, `secondVirial_neg_iff`, `theta_iff`, and
  `OsmoticVirialEquationModel_bridge`;
  violating the `o(activity^2)` tail or activity limits breaks `osmoticPressure_expansion` and
  `reducedPressure_slope`; and taking `s ≤ 0` or `M ≤ 0` breaks `donnan_mass_coefficient` (at `s =
  0` the totalized limit expression `0` disagrees with the diverging `O(1/c)` excess for `z ≠ 0`).
- **Regime-independent results**: `secondVirial_of_meanForce` holds for any finite state space, `0
  < β`, and arbitrary radial energies `E` without integrability or `OsmoticVirialEquationModel`;
  `secondVirial_split`, `secondVirial_pos_iff`, `secondVirial_neg_iff`, and `theta_iff` require
  only `IntegrableOn (shellDeficit g) (Ioi 0)`; `hardSphere_secondVirial` requires only `0 ≤ d`;
  `donnan_ion_excess` and `donnan_mass_coefficient` are independent of
  `OsmoticVirialEquationModel`; and
  `quadratic_osmotic_stability` holds for all `c ≥ 0` using only `m.mass_pos` and `m.T_pos`
  (though `OsmoticVirialEquationModel` bundles the dilute-limit fields).

## Physical Scope
- Quantities use the units and types declared by this module.
- Positivity and regularity hypotheses mark its admissible regime.
- Equations follow the stated coordinates and constitutive conventions.
- Results cover the finite or asymptotic regime in their hypotheses.
- Behavior outside those hypotheses is not inferred by these results.
-/

@[expose] public section

namespace FormalChem.Biochemistry.OsmoticVirial

noncomputable section
open Filter Set MeasureTheory Topology
open Chemlib.Foundations.Units
open Chemlib.StatisticalMechanics.BoltzmannGibbs

/-- Radial shell deficit relative to the uncorrelated pair distribution. -/
def shellDeficit (g : ℝ → ℝ) (r : ℝ) := (1 - g r) * r ^ 2

/-- The connected pair integral: half the solid angle times the radial Mayer integral. -/
def pairCluster (g : ℝ → ℝ) : ℝ :=
  2 * Real.pi * ∫ r in Ioi (0 : ℝ), (g r - 1) * r ^ 2

/-- Molecular second virial coefficient, in volume per particle. -/
def secondVirial (g : ℝ → ℝ) : ℝ :=
  2 * Real.pi * ∫ r in Ioi (0 : ℝ), shellDeficit g r

/-- Positive and negative shell contributions, before angular integration. -/
def repulsion (g : ℝ → ℝ) : ℝ :=
  ∫ r in Ioi (0 : ℝ), (Real.toNNReal (shellDeficit g r) : ℝ)

/-- Attractive contribution to the pair integral. -/
def attraction (g : ℝ → ℝ) : ℝ :=
  ∫ r in Ioi (0 : ℝ), (Real.toNNReal (-shellDeficit g r) : ℝ)

/-- The two configurations in each radial shell have mean-force energy difference W(r).
The canonical probability ratio removes the common partition function. -/
theorem secondVirial_of_meanForce {ι : Type*} [Fintype ι] [Nonempty ι]
    (β : ℝ) (hβ : 0 < β) (E : ℝ → ι → ℝ) (i j : ι) :
    secondVirial (fun r => boltz β (E r) i / boltz β (E r) j) =
      2 * Real.pi * ∫ r in Ioi (0 : ℝ), (1 - Real.exp (-(β * (E r i - E r j)))) * r ^ 2 := by
  simp only [secondVirial, shellDeficit, boltz_ratio β _ hβ]

private theorem cluster_neg (g : ℝ → ℝ) : -pairCluster g = secondVirial g := by
  unfold pairCluster secondVirial shellDeficit
  simp_rw [show ∀ r : ℝ, (g r - 1) * r ^ 2 = -((1 - g r) * r ^ 2) by intro r; ring]
  rw [integral_neg, mul_neg, neg_neg]

/-- Separation of repulsive and attractive contributions. -/
theorem secondVirial_split {g : ℝ → ℝ} (hg : IntegrableOn (shellDeficit g) (Ioi 0)) :
    secondVirial g = 2 * Real.pi * (repulsion g - attraction g) := by
  exact congrArg (2 * Real.pi * ·) (integral_eq_integral_pos_part_sub_integral_neg_part hg)

/-- Criterion for a positive second virial coefficient. -/
theorem secondVirial_pos_iff {g : ℝ → ℝ} (hg : IntegrableOn (shellDeficit g) (Ioi 0)) :
    0 < secondVirial g ↔ attraction g < repulsion g := by
  rw [secondVirial_split hg, mul_pos_iff_of_pos_left (by positivity), sub_pos]

/-- Criterion for a negative second virial coefficient. -/
theorem secondVirial_neg_iff {g : ℝ → ℝ} (hg : IntegrableOn (shellDeficit g) (Ioi 0)) :
    secondVirial g < 0 ↔ repulsion g < attraction g := by
  have hp : 0 < 2 * Real.pi := by positivity
  rw [secondVirial_split hg, mul_neg_iff]
  simp [hp, hp.not_gt, sub_neg]

/-- The theta condition balances attraction and repulsion. -/
theorem theta_iff {g : ℝ → ℝ} (hg : IntegrableOn (shellDeficit g) (Ioi 0)) :
    secondVirial g = 0 ↔ repulsion g = attraction g := by
  rw [secondVirial_split hg, mul_eq_zero, or_iff_right (by positivity), sub_eq_zero]

/-- The hard core excludes relative separations up to the contact diameter. -/
def hardSphereWeight (d r : ℝ) : ℝ := if r ≤ d then 0 else 1

/-- Excluded-volume integral for hard spheres. -/
theorem hardSphere_secondVirial {d : ℝ} (hd : 0 ≤ d) :
    secondVirial (hardSphereWeight d) = 2 * Real.pi * d ^ 3 / 3 := by
  have hfun : shellDeficit (hardSphereWeight d) =
      (Iic d).indicator (fun r : ℝ => r ^ 2) := by
    funext r
    by_cases hr : r ≤ d <;> simp [shellDeficit, hardSphereWeight, hr, indicator, mem_Iic]
  rw [secondVirial, hfun, integral_indicator measurableSet_Iic,
    Measure.restrict_restrict measurableSet_Iic, inter_comm, Ioi_inter_Iic,
    ← intervalIntegral.integral_of_le hd, integral_pow]
  norm_num
  ring

/-- Electroneutrality and salt product equilibrium determine the excess mobile ions. -/
theorem donnan_ion_excess {p n s q : ℝ} (hp : 0 ≤ p) (hn : 0 ≤ n)
    (hcharge : p - n = q) (hsalt : p * n = s ^ 2) :
    p + n - 2 * s = Real.sqrt ((2 * s) ^ 2 + q ^ 2) - 2 * s := by
  congr 1
  have heq : (2 * s) ^ 2 + q ^ 2 = (p + n) ^ 2 := by
    rw [← hcharge]
    nlinarith
  rw [heq, Real.sqrt_sq (add_nonneg hp hn)]

/-- Ideal ionic excess per squared protein mass concentration at infinite dilution.
Here z is the signed protein valence, M the molar mass and s the reservoir salt molarity. -/
theorem donnan_mass_coefficient {s M : ℝ} (hs : 0 < s) (hM : 0 < M) (z : ℝ) :
    Tendsto (fun c : ℝ => (Real.sqrt ((2 * s) ^ 2 + (z * c / M) ^ 2) - 2 * s) / c ^ 2)
      (𝓝[>] 0) (𝓝 (z ^ 2 / (4 * s * M ^ 2))) := by
  have hsqrt : Real.sqrt ((2 * s) ^ 2 + (z * 0 / M) ^ 2) = 2 * s := by
    simp [Real.sqrt_sq (show 0 ≤ 2 * s by positivity)]
  have hlim : ContinuousAt (fun c : ℝ => (z / M) ^ 2 /
      (Real.sqrt ((2 * s) ^ 2 + (z * c / M) ^ 2) + 2 * s)) 0 := by
    fun_prop (disch := positivity)
  have heq : (z / M) ^ 2 / (Real.sqrt ((2 * s) ^ 2 + (z * 0 / M) ^ 2) + 2 * s) =
      z ^ 2 / (4 * s * M ^ 2) := by rw [hsqrt]; ring
  rw [← heq]
  apply hlim.continuousWithinAt.tendsto.congr'
  filter_upwards [self_mem_nhdsWithin] with c hc
  have hc' : c ≠ 0 := ne_of_gt (show 0 < c from hc)
  have hs' : 0 < Real.sqrt ((2 * s) ^ 2 + (z * c / M) ^ 2) + 2 * s := by positivity
  have hsq := Real.sq_sqrt (show 0 ≤ (2 * s) ^ 2 + (z * c / M) ^ 2 by positivity)
  apply (div_eq_div_iff hs'.ne' (pow_ne_zero 2 hc')).2
  linear_combination -hsq

/-- Log grand partition function per unit volume with its connected pair cluster. -/
def logGrand (g : ℝ → ℝ) (tail : ℝ → ℝ) (a : ℝ) : ℝ := a + pairCluster g * a ^ 2 + tail a

/-- Dilute grand-canonical inputs along positive mass concentrations. The two tails
are normalized by activity squared. mu is the solvent chemical potential change
at reservoir pressure, and v is the constant solvent partial molar volume. -/
structure OsmoticVirialEquationModel extends Chemlib.Foundations.Premises.PositiveTemperature where
  /-- Solute molar mass. -/
  M : ℝ
  /-- Solvent partial molar volume. -/
  v : ℝ
  mass_pos : 0 < M
  volume_pos : 0 < v
  /-- Radial pair weight. -/
  weight : ℝ → ℝ
  integrable : IntegrableOn (shellDeficit weight) (Ioi 0)
  /-- Solute activity as a function of concentration. -/
  activity : ℝ → ℝ
  /-- Solvent chemical potential. -/
  mu : ℝ → ℝ
  /-- Osmotic pressure. -/
  pressure : ℝ → ℝ
  /-- Higher-order cluster remainder. -/
  tail : ℝ → ℝ
  /-- Pressure expansion remainder. -/
  pressureTail : ℝ → ℝ
  /-- Particle-count remainder. -/
  countTail : ℝ → ℝ
  activity_zero : Tendsto activity (𝓝[>] 0) (𝓝 0)
  pressureTail_zero : Tendsto pressureTail (𝓝[>] 0) (𝓝 0)
  countTail_zero : Tendsto countTail (𝓝[>] 0) (𝓝 0)
  tail_value : ∀ᶠ c in 𝓝[>] 0, tail (activity c) = pressureTail c * activity c ^ 2
  tail_deriv : ∀ᶠ c in 𝓝[>] 0, HasDerivAt tail (countTail c * activity c) (activity c)
  solvent_balance : ∀ᶠ c in 𝓝[>] 0, mu c + v * pressure c = 0
  solvent_cluster : ∀ᶠ c in 𝓝[>] 0, mu c =
    -(v * (boltzmannConstant.value * T)) * logGrand weight tail (activity c)
  particle_count : ∀ᶠ c in 𝓝[>] 0, avogadroConstant.value / M * c =
    activity c * deriv (logGrand weight tail) (activity c)

/-- Compatibility projection for the shared positivity premise. -/
theorem OsmoticVirialEquationModel.temp_pos (self : OsmoticVirialEquationModel) : 0 < self.T :=
  self.T_pos

/-- Experimental second virial coefficient on the mass concentration scale. -/
def massVirial (M : ℝ) (g : ℝ → ℝ) : ℝ := avogadroConstant.value * secondVirial g / M ^ 2

variable (m : OsmoticVirialEquationModel)

private theorem particle_count_expansion : ∀ᶠ c in 𝓝[>] 0, avogadroConstant.value / m.M * c =
    m.activity c * (1 + (2 * pairCluster m.weight + m.countTail c) * m.activity c) := by
  filter_upwards [m.particle_count, m.tail_deriv] with c hn hd
  have hg := ((hasDerivAt_id (m.activity c)).add
    (((hasDerivAt_id (m.activity c)).pow 2).const_mul (pairCluster m.weight))).add hd
  rw [hn, show deriv (logGrand m.weight m.tail) (m.activity c) = _ from hg.deriv]
  dsimp
  ring

/-- Osmotic pressure from solvent equilibrium. -/
theorem osmoticPressure_from_solvent : ∀ᶠ c in 𝓝[>] 0, m.pressure c =
    boltzmannConstant.value * m.T *
      (m.activity c + (pairCluster m.weight + m.pressureTail c) * m.activity c ^ 2) := by
  filter_upwards [m.solvent_balance, m.solvent_cluster, m.tail_value] with c hb hm ht
  rw [hm, logGrand, ht] at hb
  exact (mul_left_cancel₀ m.volume_pos.ne') (by linear_combination hb :
    m.v * m.pressure c = m.v * _)

private theorem activity_per_mass_limit :
    Tendsto (fun c => m.activity c / c) (𝓝[>] 0) (𝓝 (avogadroConstant.value / m.M)) := by
  let f := fun c => 1 + (2 * pairCluster m.weight + m.countTail c) * m.activity c
  have hf : Tendsto f (𝓝[>] 0) (𝓝 1) := by
    simpa [f] using tendsto_const_nhds.add
      ((tendsto_const_nhds.add m.countTail_zero).mul m.activity_zero)
  have hlim := (tendsto_const_nhds (x := avogadroConstant.value / m.M)).div hf one_ne_zero
  rw [div_one] at hlim
  apply hlim.congr'
  filter_upwards [particle_count_expansion m, self_mem_nhdsWithin,
    hf.eventually_ne one_ne_zero] with c h hc hn
  exact (div_eq_div_iff hn (ne_of_gt (show 0 < c from hc))).2 h

/-- Subtracting the particle-count equation reverses the connected pair term.
The residual is explicit and retains both higher-cluster tails. -/
theorem osmoticPressure_expansion : ∀ᶠ c in 𝓝[>] 0, m.pressure c =
    gasConstant.value * m.T * (c / m.M) + boltzmannConstant.value * m.T *
      (secondVirial m.weight + m.pressureTail c - m.countTail c) * m.activity c ^ 2 := by
  filter_upwards [osmoticPressure_from_solvent m, particle_count_expansion m] with c hp hn
  rw [hp, gasConstant_value_eq, ← cluster_neg]
  linear_combination -(boltzmannConstant.value * m.T) * hn

private theorem reduced_slope_formula : ∀ᶠ c in 𝓝[>] 0,
    (m.pressure c / (gasConstant.value * m.T * c) - 1 / m.M) / c =
      (secondVirial m.weight + m.pressureTail c - m.countTail c) *
        (m.activity c / c) ^ 2 / avogadroConstant.value := by
  filter_upwards [osmoticPressure_expansion m, self_mem_nhdsWithin] with c hp hc
  have hc' : c ≠ 0 := ne_of_gt (show 0 < c from hc)
  rw [hp, gasConstant_value_eq]
  field_simp [avogadroConstant_pos.ne', boltzmannConstant_pos.ne', m.temp_pos.ne',
    m.mass_pos.ne', hc']
  ring

/-- Dilute slope of the reduced pressure. -/
theorem reducedPressure_slope :
    Tendsto (fun c => (m.pressure c / (gasConstant.value * m.T * c) - 1 / m.M) / c)
      (𝓝[>] 0) (𝓝 (massVirial m.M m.weight)) := by
  have h := (((tendsto_const_nhds (x := secondVirial m.weight)).add
    m.pressureTail_zero).sub m.countTail_zero).mul ((activity_per_mass_limit m).pow 2)
  have hv : ((secondVirial m.weight + 0 - 0) * (avogadroConstant.value / m.M) ^ 2) /
      avogadroConstant.value = massVirial m.M m.weight := by
    simp only [add_zero, sub_zero, massVirial]
    field_simp [m.mass_pos.ne', avogadroConstant_pos.ne']
  rw [← hv]
  apply (h.div_const avogadroConstant.value).congr'
  filter_upwards [reduced_slope_formula m] with c hc using hc.symm

/-- Infinite-dilution limit of the reduced pressure. -/
theorem reducedPressure_dilute :
    Tendsto (fun c => m.pressure c / (gasConstant.value * m.T * c))
      (𝓝[>] 0) (𝓝 (1 / m.M)) := by
  have h := tendsto_const_nhds (x := 1 / m.M) |>.add
    ((reducedPressure_slope m).mul (tendsto_id.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)))
  simp only [mul_zero, add_zero] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with c hc
  change 1 / m.M + (_ / c) * c = _
  rw [div_mul_cancel₀ _ (ne_of_gt (show 0 < c from hc))]
  ring

/-- Repulsion raises the dilute pressure above the ideal value. -/
theorem repulsive_pressure_excess (hg : attraction m.weight < repulsion m.weight) :
    ∀ᶠ c in 𝓝[>] 0, gasConstant.value * m.T * c / m.M < m.pressure c := by
  have hb := (secondVirial_pos_iff m.integrable).2 hg
  have hm : 0 < massVirial m.M m.weight :=
    div_pos (mul_pos avogadroConstant_pos hb) (sq_pos_of_pos m.mass_pos)
  filter_upwards [(reducedPressure_slope m).eventually_const_lt hm, self_mem_nhdsWithin] with c h hc
  have hc' : 0 < c := hc
  have ht : 0 < gasConstant.value * m.T * c := mul_pos (mul_pos gasConstant_pos m.temp_pos) hc'
  have h' := (lt_div_iff₀ ht).mp (sub_pos.mp ((div_pos_iff_of_pos_right hc').mp h))
  simpa only [div_eq_mul_inv, one_mul, mul_comm m.M⁻¹] using h'

/-- Attraction lowers the dilute pressure below the ideal value. -/
theorem attractive_pressure_deficit (hg : repulsion m.weight < attraction m.weight) :
    ∀ᶠ c in 𝓝[>] 0, m.pressure c < gasConstant.value * m.T * c / m.M := by
  have hb := (secondVirial_neg_iff m.integrable).2 hg
  have hm : massVirial m.M m.weight < 0 :=
    div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg avogadroConstant_pos hb) (sq_pos_of_pos m.mass_pos)
  filter_upwards [(reducedPressure_slope m).eventually_lt_const hm, self_mem_nhdsWithin] with c h hc
  have hc' : 0 < c := hc
  have ht : 0 < gasConstant.value * m.T * c := mul_pos (mul_pos gasConstant_pos m.temp_pos) hc'
  have h' := (div_lt_iff₀ ht).mp (sub_neg.mp (by
    simpa only [zero_mul] using (div_lt_iff₀ hc').mp h))
  simpa only [div_eq_mul_inv, one_mul, mul_comm m.M⁻¹] using h'

/-- Positive osmotic stiffness for the second-order truncation. A negative pair
coefficient lowers stiffness, with a finite zero of the truncated derivative.
The expansion alone does not locate a phase transition of the full solution. -/
theorem quadratic_osmotic_stability (c : ℝ) (hc : 0 ≤ c) :
    let A := massVirial m.M m.weight
    let P := fun x : ℝ => gasConstant.value * m.T * (x / m.M + A * x ^ 2)
    (0 ≤ A → 0 < deriv P c) ∧
      (A < 0 → (0 < deriv P c ↔ c < (1 / m.M) / (-(2 * A)))) := by
  dsimp only
  let A := massVirial m.M m.weight
  have hd : HasDerivAt (fun x : ℝ => gasConstant.value * m.T * (x / m.M + A * x ^ 2))
      (gasConstant.value * m.T * (1 / m.M + 2 * A * c)) c := by
    convert (((hasDerivAt_id c).div_const m.M).add
      (((hasDerivAt_id c).pow 2).const_mul A)).const_mul (gasConstant.value * m.T) using 1
    · funext x
      dsimp
    · dsimp
      ring
  rw [hd.deriv, mul_pos_iff_of_pos_left (mul_pos gasConstant_pos m.temp_pos)]
  constructor
  · intro ha
    exact add_pos_of_pos_of_nonneg (one_div_pos.mpr m.mass_pos)
      (mul_nonneg (mul_nonneg (by norm_num) ha) hc)
  · intro ha
    rw [lt_div_iff₀ (show 0 < -(2 * A) by dsimp [A]; linarith)]
    change 0 < 1 / m.M + 2 * A * c ↔ c * -(2 * A) < 1 / m.M
    constructor <;> intro h <;> linarith only [h]

/-- The dilute pressure is positive and its reduced slope measures net pair repulsion. -/
theorem OsmoticVirialEquationModel_bridge :
    (∀ᶠ c in 𝓝[>] 0, 0 < m.pressure c) ∧
    Tendsto (fun c => (m.pressure c / (gasConstant.value * m.T * c) - 1 / m.M) / c)
      (𝓝[>] 0) (𝓝 (avogadroConstant.value * (2 * Real.pi *
        (repulsion m.weight - attraction m.weight)) / m.M ^ 2)) := by
  constructor
  · filter_upwards [(reducedPressure_dilute m).eventually_const_lt (one_div_pos.mpr m.mass_pos),
      self_mem_nhdsWithin] with c hp hc
    exact (div_pos_iff_of_pos_right (mul_pos (mul_pos gasConstant_pos m.temp_pos)
      (show 0 < c from hc))).mp hp
  · simpa only [massVirial, secondVirial_split m.integrable] using reducedPressure_slope m

end

open Filter MeasureTheory Chemlib.Foundations.Units in
/-- A realization of the osmotic model. -/
theorem OsmoticVirialEquationModel_nonempty : Nonempty OsmoticVirialEquationModel := by
  have shell : shellDeficit (fun _ => 1) = fun _ => 0 := by
    funext r
    simp [shellDeficit]
  have ideal : logGrand (fun _ => 1) (fun _ => 0) = id := by
    funext a
    simp [logGrand, pairCluster]
  refine ⟨{
    M := avogadroConstant.value
    T := 1
    v := 1
    mass_pos := avogadroConstant_pos
    T_pos := zero_lt_one
    volume_pos := zero_lt_one
    weight := fun _ => 1
    integrable := shell ▸ integrableOn_zero
    activity := id
    mu := fun c => -(boltzmannConstant.value * c)
    pressure := fun c => boltzmannConstant.value * c
    tail := fun _ => 0
    pressureTail := fun _ => 0
    countTail := fun _ => 0
    activity_zero := tendsto_id.mono_left nhdsWithin_le_nhds
    pressureTail_zero := tendsto_const_nhds
    countTail_zero := tendsto_const_nhds
    tail_value := Eventually.of_forall fun _ => by simp
    tail_deriv := Eventually.of_forall fun c => by simpa using hasDerivAt_const c (0 : ℝ)
    solvent_balance := Eventually.of_forall fun _ => by simp
    solvent_cluster := Eventually.of_forall fun _ => by simp [ideal]
    particle_count := Eventually.of_forall fun _ => by simp [ideal, avogadroConstant_pos.ne']
  }⟩

end FormalChem.Biochemistry.OsmoticVirial
