module

public import Chemlib.Foundations.QuantityBridge
public import Chemlib.Thermodynamics.EquationOfStateInterface
public import Chemlib.Foundations.Premises
public import Chemlib.PolymerAndSoftMatter.FloryHuggins
public import FormalChem.PolymerAndSoftMatter.RubberElasticity
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Flory–Rehner swelling equilibrium

## FloryRehnerModel

A homogeneous neutral network swells isotropically in pure solvent. Solvent and
polymer volumes add. The uptake variable is solvent amount in units of the dry
network volume divided by the solvent molar volume. Thus the volume ratio is
`J = 1 + n` and the polymer volume fraction is its reciprocal. Free energies
are in units of RT times that same reference amount. The dry volume, solvent
molar volume and absolute temperature are positive. A connected network has
no independent-chain translational entropy. The elastic free energy comprises
the affine Gaussian strand energy and the Flory–Rehner junction contribution
`-G log J / 2` per dry volume. This volume entropy supplies the linear elastic
term in the solvent chemical potential.

- **Premise structure**: `SwellingAssumptions` adds interaction χ to `FloryRehnerModel`.
- **Physical idealizations**: The network and solvent form a neutral homogeneous phase.
- **Validity regime**: Swollen volume exceeds dry volume. Uniqueness uses χ ≤ 1 / 2.
- **Failure modes**: A dry network lies at the logarithmic singularity.
- **Regime-independent results**: Pressure balance and stationarity agree for any χ.

## Scope

The polymer volume fraction is the reciprocal of the volume ratio and therefore decreases as
solvent enters. For `χ ≤ 1 / 2` the unique equilibrium fraction increases strictly with χ,
while the swelling ratio decreases strictly. A better solvent therefore gives greater
swelling. Uniqueness follows by normalizing the chemical potential by the cube root of the
polymer fraction.

Reference: P. J. Flory and J. Rehner, Jr., J. Chem. Phys. 11 (1943), 521–526.

## Physical Scope
- Quantities use the units and types declared by this module.
- Positivity and regularity hypotheses mark its admissible regime.
- Equations follow the stated coordinates and constitutive conventions.
- Results cover the finite or asymptotic regime in their hypotheses.
- Behavior outside those hypotheses is not inferred by these results.
-/

@[expose] public section

namespace FormalChem.PolymerAndSoftMatter.FloryRehnerSwelling

open Filter Set
open scoped Topology
noncomputable section

/-- Thermal and network parameters for swelling. -/
structure FloryRehnerModel extends toNetwork : RubberElasticity.RubberElasticityModel where
  /-- Volume of dry polymer. -/
  dryVolume : ℝ
  /-- Solvent molar volume. -/
  solventMolarVolume : ℝ
  /-- Absolute temperature. -/
  temperature : ℝ
  /-- The dry volume is positive. -/
  dryVolume_pos : 0 < dryVolume
  /-- The solvent molar volume is positive. -/
  solventMolarVolume_pos : 0 < solventMolarVolume
  /-- The absolute temperature is positive. -/
  temperature_pos : 0 < temperature

/-- Positive temperature data supplied by the swelling model. -/
def FloryRehnerModel.toPositiveTemperature (M : FloryRehnerModel) :
    Chemlib.Foundations.Premises.PositiveTemperature where
  T := M.temperature
  T_pos := M.temperature_pos

/-- The temperature projection retains the original value. -/
theorem FloryRehnerModel.toPositiveTemperature_T (M : FloryRehnerModel) :
    M.toPositiveTemperature.T = M.temperature := rfl

/-- The thermal energy scale is positive. -/
theorem FloryRehnerModel.kBT_pos (M : FloryRehnerModel) :
    0 < M.kB * M.toPositiveTemperature.T :=
  mul_pos M.kB_pos M.toPositiveTemperature.T_pos

/-- Existence of admissible swelling parameters. -/
theorem FloryRehnerModel_nonempty : Nonempty FloryRehnerModel := by
  obtain ⟨M⟩ := RubberElasticity.RubberElasticityModel_nonempty
  exact ⟨⟨M, 1, 1, 1, zero_lt_one, zero_lt_one, zero_lt_one⟩⟩

/-- Uptake and polymer fraction are expressed relative to the dry network. -/
def fraction (n : ℝ) := (1 + n)⁻¹

/-- Dimensionless elastic coupling. -/
def coupling (V rho Mc : ℝ) := V * rho / Mc

/-- A strand of `N` monomers of molar mass `M₀` has molar mass `N * M₀`. -/
theorem coupling_monomer_count (V rho M₀ N : ℝ) :
    coupling V rho (N * M₀) = (V * rho / M₀) / N :=
  div_mul_eq_div_div_swap (V * rho) N M₀

/-- Network mixing density after removing the translational entropy of free chains. -/
def mixingDensity (χ x : ℝ) :=
    Chemlib.PolymerAndSoftMatter.FloryHuggins.mixingFreeEnergy 1 χ x - x * Real.log x

/-- Mixing contribution to network free energy. -/
def mixingEnergy (χ n : ℝ) := (1 + n) * mixingDensity χ (fraction n)

/-- Elastic contribution to network free energy. -/
def elasticEnergy (a n : ℝ) :=
  let J := 1 + n
  let s := J ^ (1 / 3 : ℝ)
  RubberElasticity.neoHookean a s s s - a / 2 * Real.log J

/-- Sum of the mixing and elastic free energies. -/
def totalEnergy (χ a n : ℝ) := mixingEnergy χ n + elasticEnergy a n

/-- Mixing contribution to solvent chemical potential. -/
def mixingPotential (χ x : ℝ) := Real.log (1 - x) + x + χ * x ^ 2

/-- Elastic contribution to solvent chemical potential. -/
def elasticPotential (x : ℝ) := x ^ (1 / 3 : ℝ) - x / 2

/-- Solvent balance as a function of polymer fraction. -/
def residual (χ a x : ℝ) := mixingPotential χ x + a * elasticPotential x

/-- RT-normalized affine energy from the upstream Gaussian endpoint ensemble. -/
theorem affine_energy_from_network (M : RubberElasticity.RubberElasticityModel) (V T n : ℝ)
    (hT : 0 < T) :
    let s := (1 + n) ^ (1 / 3 : ℝ)
    let a := coupling V M.massDensity M.strandMolarMass
    V * RubberElasticity.networkEnergy M T ![s, s, s] /
        (RubberElasticity.gasConstant M * T) - a / 2 * Real.log (1 + n) = elasticEnergy a n := by
  dsimp only
  rw [RubberElasticity.networkEnergy_eq_neoHookean, RubberElasticity.shearModulus_eq_molar]
  unfold elasticEnergy coupling RubberElasticity.neoHookean RubberElasticity.molarModulus
    RubberElasticity.gasConstant
  field_simp [M.avogadro_pos.ne', M.kB_pos.ne', hT.ne', M.strandMolarMass_pos.ne']

private lemma fraction_mem {n : ℝ} (hn : 0 < n) : fraction n ∈ Ioo 0 1 :=
  ⟨inv_pos.mpr (by linarith), inv_lt_one_of_one_lt₀ (by linarith)⟩

/-- Solvent derivative of the mixing energy. -/
theorem mixingEnergy_hasDerivAt (χ : ℝ) {n : ℝ} (hn : 0 < n) :
    HasDerivAt (mixingEnergy χ) (mixingPotential χ (fraction n)) n := by
  let x := fraction n
  have hx := fraction_mem hn
  have hJ := (hasDerivAt_id n).const_add 1
  have hpos : 0 < 1 + n := by linarith
  have hfrac := hJ.inv hpos.ne'
  have hd := (Chemlib.PolymerAndSoftMatter.FloryHuggins.hasDerivAt_fhFreeEnergy (χ :=
    χ) zero_lt_one hx).sub
    ((hasDerivAt_id x).mul ((hasDerivAt_id x).log hx.1.ne'))
  apply (hJ.mul (hd.comp n hfrac)).congr_deriv
  dsimp [Chemlib.PolymerAndSoftMatter.FloryHuggins.fhFreeEnergy,
    Chemlib.PolymerAndSoftMatter.FloryHuggins.fhDeriv1,
    Chemlib.PolymerAndSoftMatter.FloryHuggins.mixingFreeEnergy,
    Chemlib.PolymerAndSoftMatter.FloryHuggins.mixingFreeEnergyDeriv1, mixingPotential, x, fraction]
  field_simp [hpos.ne']
  ring

/-- Solvent derivative of the elastic energy. -/
theorem elasticEnergy_hasDerivAt (a : ℝ) {n : ℝ} (hn : 0 < n) :
    HasDerivAt (elasticEnergy a) (a * elasticPotential (fraction n)) n := by
  have hj : 0 < 1 + n := by linarith
  have hJ := (hasDerivAt_id n).const_add 1
  have hs := (hJ.rpow_const (p := (1 / 3 : ℝ)) (Or.inl hj.ne')).pow 2
  apply ((((hs.add hs).add hs).sub_const 3).const_mul (a / 2) |>.sub
    ((hJ.log hj.ne').const_mul (a / 2))).congr_deriv
  dsimp [elasticPotential, fraction]
  rw [Real.inv_rpow hj.le, ← Real.rpow_neg hj.le]
  ring_nf
  rw [mul_assoc a, ← Real.rpow_add hj]
  norm_num
  ring

/-- At every positive dimensionless solvent uptake, the derivative of the total
dimensionless free energy with respect to uptake equals the normalized solvent
chemical potential difference `residual`. Setting this derivative to zero gives
the equilibrium condition with pure solvent. -/
theorem totalEnergy_hasDerivAt (χ a : ℝ) {n : ℝ} (hn : 0 < n) :
    HasDerivAt (totalEnergy χ a) (residual χ a (fraction n)) n :=
  (mixingEnergy_hasDerivAt χ hn).add (elasticEnergy_hasDerivAt a hn)

/-- Stationarity is equivalent to solvent balance. -/
theorem stationary_iff (χ a : ℝ) {n : ℝ} (hn : 0 < n) :
    deriv (totalEnergy χ a) n = 0 ↔
      Real.log (1 - fraction n) + fraction n + χ * fraction n ^ 2 +
        a * (fraction n ^ (1 / 3 : ℝ) - fraction n / 2) = 0 := by
  rw [(totalEnergy_hasDerivAt χ a hn).deriv]
  rfl

/-- With dry volume D and solvent molar volume V, there are D/V reference
moles of lattice sites and n₁ moles of absorbed solvent. -/
def molarTotalEnergy (RT D V rho Mc χ n₁ : ℝ) :=
  RT * (D / V) * totalEnergy χ (coupling V rho Mc) (n₁ * (V / D))

/-- Derivative of the molar free energy. -/
theorem molarTotalEnergy_hasDerivAt (RT rho Mc χ : ℝ) {D V n₁ : ℝ}
    (hD : 0 < D) (hV : 0 < V) (hn : 0 < n₁) :
    HasDerivAt (molarTotalEnergy RT D V rho Mc χ)
      (RT * residual χ (coupling V rho Mc) (fraction (n₁ * (V / D)))) n₁ := by
  have h := totalEnergy_hasDerivAt χ (coupling V rho Mc) (mul_pos hn (div_pos hV hD))
  apply ((h.comp n₁ ((hasDerivAt_id n₁).mul_const (V / D))).const_mul (RT * (D / V))).congr_deriv
  field_simp

/-- Physical osmotic pressures are minus the corresponding solvent chemical
potentials divided by its molar volume. Their sum vanishes at stationary uptake. -/
theorem model_pressure_balance (M : FloryRehnerModel) (χ : ℝ) {n₁ : ℝ} (hn : 0 < n₁) :
    let V := M.solventMolarVolume
    let RT := RubberElasticity.gasConstant M.toNetwork * M.temperature
    let x := fraction (n₁ * (V / M.dryVolume))
    let a := coupling V M.massDensity M.strandMolarMass
    deriv (molarTotalEnergy RT M.dryVolume V M.massDensity M.strandMolarMass χ) n₁ = 0 ↔
      -(RT / V) * mixingPotential χ x + -(RT / V) * (a * elasticPotential x) = 0 := by
  dsimp only
  rw [(molarTotalEnergy_hasDerivAt _ _ _ _ M.dryVolume_pos M.solventMolarVolume_pos hn).deriv]
  have hRT : 0 < RubberElasticity.gasConstant M.toNetwork * M.temperature :=
    mul_pos (mul_pos M.avogadro_pos M.kB_pos) M.temperature_pos
  rw [mul_eq_zero, or_iff_right hRT.ne', ← mul_add, mul_eq_zero,
    or_iff_right (neg_ne_zero.mpr (div_pos hRT M.solventMolarVolume_pos).ne')]
  rfl

/-- Polymer chains fixed in one network do not translate independently. Removing
that contribution gives the same density for every finite chain length. -/
theorem mixingDensity_from_chains (N χ x : ℝ) :
    Chemlib.PolymerAndSoftMatter.FloryHuggins.mixingFreeEnergy N χ x - (x / N) * Real.log x =
      mixingDensity χ x := by
  unfold mixingDensity Chemlib.PolymerAndSoftMatter.FloryHuggins.mixingFreeEnergy
  ring

/-- Logarithm series with the first k powers removed and the leading power divided out. -/
private def tail (k : ℕ) (x : ℝ) := ∑' n : ℕ, x ^ n / ((n : ℝ) + 1 + k)

private lemma tail_summable (k : ℕ) {x : ℝ} (hx : x ∈ Ioo 0 1) :
    Summable (fun n : ℕ => x ^ n / ((n : ℝ) + 1 + k)) := by
  apply Summable.of_nonneg_of_le (fun n => by have := hx.1; positivity) _
    (summable_geometric_of_lt_one hx.1.le hx.2)
  intro n
  exact div_le_self (pow_nonneg hx.1.le _) (by
    linarith [Nat.cast_nonneg n (α := ℝ), Nat.cast_nonneg k (α := ℝ)])

private lemma tail_step (k : ℕ) {x : ℝ} (hx : x ∈ Ioo 0 1) :
    tail k x = 1 / (1 + (k : ℝ)) + x * tail (k + 1) x := by
  unfold tail
  rw [(tail_summable k hx).tsum_eq_zero_add, ← tsum_mul_left]
  simp only [Nat.cast_zero, zero_add, pow_zero, Nat.cast_succ]
  congr 1
  apply tsum_congr
  intro n
  rw [pow_succ']
  ring

private lemma tail_nonneg (k : ℕ) {x : ℝ} (hx : x ∈ Ioo 0 1) : 0 ≤ tail k x :=
  tsum_nonneg (fun n => by have := hx.1; positivity)

private lemma tail_mono (k : ℕ) : MonotoneOn (tail k) (Ioo 0 1) := by
  intro x hx y hy hxy
  apply (tail_summable k hx).tsum_le_tsum _ (tail_summable k hy)
  intro n
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hx.1.le hxy _) (by positivity)

private lemma mixing_eq_tail (χ : ℝ) {x : ℝ} (hx : x ∈ Ioo 0 1) :
    mixingPotential χ x = -x ^ 2 * (tail 1 x - χ) := by
  have habs : |x| < 1 := by simpa only [abs_of_pos hx.1] using hx.2
  have h := (Real.hasSum_pow_div_log_of_abs_lt_one habs).tsum_eq
  have hlog : x * tail 0 x = -Real.log (1 - x) := by
    rw [← h, tail, ← tsum_mul_left]
    apply tsum_congr
    intro n
    simp [pow_succ', mul_div_assoc]
  rw [tail_step 0 hx] at hlog
  norm_num at hlog
  unfold mixingPotential
  linarith only [hlog]

private lemma dilute_tail (k : ℕ) :
    Tendsto (tail k) (𝓝[>] 0) (𝓝 (1 / (1 + (k : ℝ)))) := by
  have hI : ∀ᶠ x : ℝ in 𝓝[>] 0, x ∈ Ioo 0 1 := Ioo_mem_nhdsGT (by norm_num)
  have hid : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hlim := hid.mul_const (tail (k+1) (1/2))
  have hzero : Tendsto (fun x => x * tail (k+1) x) (𝓝[>] 0) (𝓝 0) := by
    apply squeeze_zero' (g := fun x : ℝ => x * tail (k+1) (1/2)) _ _
      (by simpa only [zero_mul, id_eq] using hlim)
    · filter_upwards [hI] with x hx using mul_nonneg hx.1.le (tail_nonneg _ hx)
    · filter_upwards [hI, Ioo_mem_nhdsGT (show (0 : ℝ) < 1/2 by norm_num)] with x hx hhalf
      have hh : (1/2 : ℝ) ∈ Ioo 0 1 := by constructor <;> norm_num
      exact mul_le_mul_of_nonneg_left (tail_mono _ hx hh hhalf.2.le) hx.1.le
  rw [← add_zero (1 / (1 + (k : ℝ)))]
  apply (tendsto_const_nhds.add hzero).congr'
  filter_upwards [hI] with x hx using (tail_step k hx).symm

private def reducedMix (χ x : ℝ) := mixingPotential χ x / x ^ (1 / 3 : ℝ)

private def junctionFactor (x : ℝ) := 1 - x ^ (2 / 3 : ℝ) / 2

private def normalized (χ a x : ℝ) := reducedMix χ x + a * junctionFactor x

private lemma powers_add {x : ℝ} (hx : 0 < x) (p q r : ℝ) (he : p + q = r) :
    x ^ p * x ^ q = x ^ r := by rw [← Real.rpow_add hx, he]

private lemma reducedMix_eq (χ : ℝ) {x : ℝ} (hx : x ∈ Ioo 0 1) :
    reducedMix χ x = -(x ^ (5 / 3 : ℝ) * (tail 1 x - χ)) := by
  rw [reducedMix, mixing_eq_tail χ hx, div_eq_iff (Real.rpow_pos_of_pos hx.1 _).ne']
  have h := powers_add hx.1 (5/3) (1/3) 2 (by norm_num)
  rw [Real.rpow_two] at h
  rw [← h]
  ring

private lemma residual_factor (χ a : ℝ) {x : ℝ} (hx : 0 < x) :
    residual χ a x = normalized χ a x * x ^ (1/3 : ℝ) := by
  have h := powers_add hx (2/3) (1/3) 1 (by norm_num)
  rw [Real.rpow_one] at h
  unfold residual normalized reducedMix elasticPotential junctionFactor
  rw [add_mul, div_mul_cancel₀ _ (Real.rpow_pos_of_pos hx _).ne']
  linear_combination (a/2) * h

private lemma tail_gt_half {x : ℝ} (hx : x ∈ Ioo 0 1) : 1 / 2 < tail 1 x := by
  have ht : 0 < tail 2 x := by
    rw [tail_step 2 hx]
    positivity [mul_nonneg hx.1.le (tail_nonneg 3 hx)]
  rw [tail_step 1 hx]
  norm_num
  exact mul_pos hx.1 ht

private lemma reducedMix_anti {χ : ℝ} (hc : χ ≤ 1 / 2) :
    AntitoneOn (reducedMix χ) (Ioo 0 1) := by
  intro x hx y hy hxy
  rw [reducedMix_eq χ hx, reducedMix_eq χ hy, neg_le_neg_iff]
  exact mul_le_mul (Real.rpow_le_rpow hx.1.le hxy (by norm_num))
    (sub_le_sub_right (tail_mono 1 hx hy hxy) _) (sub_nonneg.mpr (hc.trans (tail_gt_half hx).le))
    (Real.rpow_pos_of_pos hy.1 _).le

private lemma junction_pos {x : ℝ} (hx : x ∈ Ioo 0 1) : 0 < junctionFactor x := by
  have h := Real.rpow_lt_one hx.1.le hx.2 (show (0 : ℝ) < 2/3 by norm_num)
  unfold junctionFactor
  linarith

private lemma reducedMix_diff (χ : ℝ) {x : ℝ} (hx : x ∈ Ioo 0 1) :
    DifferentiableAt ℝ (reducedMix χ) x := by
  unfold reducedMix mixingPotential
  fun_prop (disch := first | exact (sub_pos.mpr hx.2).ne' | exact hx.1.ne' |
    exact (Real.rpow_pos_of_pos hx.1 _).ne' | positivity)

private lemma normalized_derivative {χ a x : ℝ} (hc : χ ≤ 1 / 2) (ha : 0 < a)
    (hx : x ∈ Ioo 0 1) :
    ∃ d < 0, HasDerivAt (normalized χ a) d x := by
  have hm := (reducedMix_anti hc).derivWithin_nonpos (x := x)
  rw [derivWithin_of_mem_nhds (isOpen_Ioo.mem_nhds hx)] at hm
  have hj := ((Real.hasDerivAt_rpow_const (p :=
    (2/3 : ℝ)) (Or.inl hx.1.ne')).div_const 2).const_sub 1
  refine ⟨_, ?_, (reducedMix_diff χ hx).hasDerivAt.add (hj.const_mul a)⟩
  have hp := Real.rpow_pos_of_pos hx.1 (2 / 3 - 1)
  nlinarith [mul_pos ha hp]

private lemma normalized_anti {χ a : ℝ} (hc : χ ≤ 1 / 2) (ha : 0 < a) :
    StrictAntiOn (normalized χ a) (Ioo 0 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioo ..)
  · intro x hx
    obtain ⟨_, _, hd⟩ := normalized_derivative hc ha hx
    exact hd.continuousAt.continuousWithinAt
  · intro x hx
    obtain ⟨d, hneg, hd⟩ := normalized_derivative hc ha (interior_subset hx)
    rwa [hd.deriv]

/-- The normalized residual decreases with polymer fraction. -/
theorem normalized_residual_strictAntiOn {χ a : ℝ} (hc : χ ≤ 1 / 2) (ha : 0 < a) :
    StrictAntiOn (fun x : ℝ => residual χ a x / x ^ (1/3 : ℝ)) (Ioo 0 1) := by
  intro x hx y hy hxy
  simpa only [residual_factor χ a hx.1, residual_factor χ a hy.1,
    mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos hx.1 _).ne',
    mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos hy.1 _).ne'] using
    normalized_anti hc ha hx hy hxy

private lemma normalized_zero_limit (χ a : ℝ) :
    Tendsto (normalized χ a) (𝓝[>] 0) (𝓝 a) := by
  have hid : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have h₅ := hid.rpow_const_nhds_zero (show (0 : ℝ) < 5/3 by norm_num)
  have h₂ := hid.rpow_const_nhds_zero (show (0 : ℝ) < 2/3 by norm_num)
  have h := ((h₅.mul ((dilute_tail 1).sub_const χ)).neg).add
    (((h₂.div_const 2).const_sub 1).const_mul a)
  simp only [zero_mul, neg_zero, zero_div, sub_zero, mul_one, zero_add] at h
  apply h.congr'
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with x hx
  rw [normalized, reducedMix_eq χ hx]
  rfl

private lemma residual_one_limit (χ a : ℝ) : Tendsto (residual χ a) (𝓝[<] 1) atBot := by
  have hsub : Tendsto (fun x : ℝ => 1 - x) (𝓝[<] 1) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · have hid : Tendsto id (𝓝[<] (1 : ℝ)) (𝓝 1) := nhdsWithin_le_nhds
      simpa only [sub_self, id_eq] using hid.const_sub 1
    · filter_upwards [self_mem_nhdsWithin] with x hx using (show 0 < 1 - x from sub_pos.mpr hx)
  have hlog := Real.tendsto_log_nhdsGT_zero.comp hsub
  have hrest : ContinuousAt (fun x : ℝ => x + χ * x ^ 2 + a * elasticPotential x) 1 := by
    unfold elasticPotential
    fun_prop (disch := norm_num)
  apply (hlog.atBot_add hrest.continuousWithinAt).congr'
  exact Eventually.of_forall fun x => by dsimp [residual, mixingPotential]; ring

/-- Solvent balance has a unique interior solution. -/
theorem existsUnique_equilibrium {χ a : ℝ} (hc : χ ≤ 1 / 2) (ha : 0 < a) :
    ∃! x, x ∈ Ioo 0 1 ∧ residual χ a x = 0 := by
  have hs := ((normalized_zero_limit χ a).eventually_const_lt ha).and
    (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num))
  obtain ⟨s, hspos, hsI⟩ := hs.exists
  have hf : ContinuousOn (residual χ a) (Ioo 0 1) := by
    intro x hx
    apply ContinuousAt.continuousWithinAt
    unfold residual mixingPotential elasticPotential
    fun_prop (disch := first | exact (sub_pos.mpr hx.2).ne' | exact hx.1.ne' | positivity)
  obtain ⟨x, hx, hr⟩ := isPreconnected_Ioo.intermediate_value_Iic hsI
    (le_principal_iff.mpr (Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num))) hf
    (residual_one_limit χ a) (show 0 ≤ residual χ a s by
      rw [residual_factor χ a hsI.1]; exact (mul_pos hspos (Real.rpow_pos_of_pos hsI.1 _)).le)
  refine ⟨x, ⟨hx, hr⟩, ?_⟩
  rintro y ⟨hy, he⟩
  apply (normalized_residual_strictAntiOn hc ha).injOn hy hx
  simp [he, hr]

/-- The physical root, specified for positive coupling and χ at most one half. -/
def equilibrium (χ a : ℝ) : ℝ :=
  open scoped Classical in
  if h : ∃ x, x ∈ Ioo 0 1 ∧ residual χ a x = 0 then h.choose else 0

/-- The equilibrium fraction is interior and solves the balance. -/
theorem equilibrium_spec {χ a : ℝ} (hc : χ ≤ 1 / 2) (ha : 0 < a) :
    equilibrium χ a ∈ Ioo 0 1 ∧ residual χ a (equilibrium χ a) = 0 := by
  have h := (existsUnique_equilibrium hc ha).exists
  simpa only [equilibrium, dite_eq_left h] using h.choose_spec

private lemma normalized_equilibrium {χ a : ℝ} (hc : χ ≤ 1 / 2) (ha : 0 < a) :
    normalized χ a (equilibrium χ a) = 0 := by
  obtain ⟨hm, hr⟩ := equilibrium_spec hc ha
  rw [residual_factor χ a hm.1] at hr
  exact (mul_eq_zero.mp hr).resolve_right (Real.rpow_pos_of_pos hm.1 _).ne'

/-- The balance has negative slope at equilibrium. -/
theorem stable_equilibrium {χ a x : ℝ} (hc : χ ≤ 1 / 2) (ha : 0 < a)
    (hx : x ∈ Ioo 0 1) (hr : residual χ a x = 0) : deriv (residual χ a) x < 0 := by
  obtain ⟨d, hd, hdiff⟩ := normalized_derivative hc ha hx
  rw [residual_factor χ a hx.1] at hr
  have hz := (mul_eq_zero.mp hr).resolve_right (Real.rpow_pos_of_pos hx.1 _).ne'
  have hp := hdiff.mul (Real.hasDerivAt_rpow_const (p := (1/3 : ℝ)) (Or.inl hx.1.ne'))
  have he := hp.congr_of_eventuallyEq (f₁ := residual χ a) (by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy using residual_factor χ a hy.1)
  rw [he.deriv, hz, zero_mul, add_zero]
  exact mul_neg_of_neg_of_pos hd (Real.rpow_pos_of_pos hx.1 _)

/-- Implicit differentiation on any differentiable branch of stable roots.
The sign conclusion uses only local stability and an interior polymer fraction. -/
theorem stable_branch_interaction_derivative {f : ℝ → ℝ} {χ a d : ℝ}
    (hf : HasDerivAt f d χ) (hx : f χ ∈ Ioo 0 1)
    (heq : ∀ᶠ c in 𝓝 χ, residual c a (f c) = 0)
    (hs : deriv (residual χ a) (f χ) < 0) :
    d = -(f χ) ^ 2 / deriv (residual χ a) (f χ) ∧ 0 < d := by
  have hd : DifferentiableAt ℝ (residual χ a) (f χ) := by
    unfold residual mixingPotential elasticPotential
    fun_prop (disch := first | exact (sub_pos.mpr hx.2).ne' | exact hx.1.ne' | positivity)
  have h := (hd.hasDerivAt.comp χ hf).add
    (((hasDerivAt_id χ).sub_const χ).mul (hf.pow 2))
  have hz := h.congr_of_eventuallyEq (f₁ := fun _ => (0 : ℝ)) (by
    filter_upwards [heq] with c hc
    dsimp
    unfold residual mixingPotential at hc ⊢
    linarith only [hc])
  have hv := hz.unique (hasDerivAt_const χ (0 : ℝ))
  have he : d = -(f χ) ^ 2 / deriv (residual χ a) (f χ) := by
    apply (eq_div_iff hs.ne).mpr
    dsimp at hv
    linarith only [hv]
  exact ⟨he, he ▸ div_pos_of_neg_of_neg (neg_neg_of_pos (sq_pos_of_pos hx.1)) hs⟩

/-- Stronger interaction raises the equilibrium fraction. -/
theorem equilibrium_strictMonoOn_interaction {a : ℝ} (ha : 0 < a) :
    StrictMonoOn (fun χ => equilibrium χ a) (Iic (1/2)) := by
  intro c hc b hb hcb
  obtain ⟨hx, hx0⟩ := equilibrium_spec hc ha
  obtain ⟨hy, hy0⟩ := equilibrium_spec hb ha
  apply ((normalized_residual_strictAntiOn hb ha).lt_iff_gt hy hx).mp
  rw [hy0, zero_div]
  apply div_pos _ (Real.rpow_pos_of_pos hx.1 _)
  unfold residual mixingPotential at hx0 ⊢
  nlinarith [mul_pos (sub_pos.mpr hcb) (sq_pos_of_pos hx.1)]

/-- Stronger elastic coupling raises the equilibrium fraction. -/
theorem equilibrium_strictMonoOn_coupling {χ : ℝ} (hc : χ ≤ 1 / 2) :
    StrictMonoOn (equilibrium χ) (Ioi 0) := by
  intro a ha b hb hab
  obtain ⟨hx, _⟩ := equilibrium_spec hc ha
  obtain ⟨hy, _⟩ := equilibrium_spec hc hb
  apply ((normalized_anti hc hb).lt_iff_gt hy hx).mp
  rw [normalized_equilibrium hc hb]
  have h := normalized_equilibrium hc ha
  unfold normalized at h ⊢
  nlinarith [mul_pos (sub_pos.mpr hab) (junction_pos hx)]

/-- Ratio of swollen volume to polymer volume. -/
def swellingRatio (χ a : ℝ) := (equilibrium χ a)⁻¹

/-- Swelling decreases with the interaction parameter. -/
theorem swellingRatio_strictAntiOn_interaction {a : ℝ} (ha : 0 < a) :
    StrictAntiOn (fun χ => swellingRatio χ a) (Iic (1/2)) := by
  intro c hc b hb hcb
  exact inv_lt_inv₀ ((equilibrium_spec hb ha).1.1) ((equilibrium_spec hc ha).1.1) |>.mpr
    (equilibrium_strictMonoOn_interaction ha hc hb hcb)

private lemma strand_dilute {χ : ℝ} (hc : χ ≤ 1 / 2) :
    Tendsto (fun N : ℝ => equilibrium χ N⁻¹) atTop (𝓝[>] 0) := by
  have hpos : ∀ᶠ N : ℝ in atTop, 0 < equilibrium χ N⁻¹ := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with N hN using
      (equilibrium_spec hc (inv_pos.mpr hN)).1.1
  refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_order.mpr ⟨fun b hb => hpos.mono (fun _ => hb.trans),
    ?_⟩,
    hpos⟩
  intro b hb
  let t := min b (1/2)
  have ht : t ∈ Ioo 0 1 := ⟨lt_min hb (by norm_num), (min_le_right ..).trans_lt (by norm_num)⟩
  have hmix : reducedMix χ t < 0 := by
    rw [reducedMix_eq χ ht]
    exact neg_neg_of_pos (mul_pos (Real.rpow_pos_of_pos ht.1 _) (sub_pos.mpr
      (hc.trans_lt (tail_gt_half ht))))
  have hlim : Tendsto (fun N : ℝ => normalized χ N⁻¹ t) atTop (𝓝 (reducedMix χ t)) := by
    simpa only [zero_mul, add_zero, normalized] using
      (tendsto_inv_atTop_zero.mul_const (junctionFactor t)).const_add (reducedMix χ t)
  filter_upwards [eventually_gt_atTop (0 : ℝ), hlim.eventually_lt_const hmix] with N hN hneg
  have ha := inv_pos.mpr hN
  have hx := (equilibrium_spec hc ha).1
  apply lt_of_lt_of_le _ (min_le_left b (1/2))
  apply ((normalized_anti hc ha).lt_iff_gt ht hx).mp
  rwa [normalized_equilibrium hc ha]

/-- Extract a volume-fraction scaling law from the normalized balance
`N x^p B(x) = 1 - x^(2/3)/2` with a positive limiting coefficient. -/
private lemma scaling_of_balance {χ p q c : ℝ} {B : ℝ → ℝ} (hc : χ ≤ 1 / 2)
    (hpq : p * q = 1) (hcpos : 0 < c) (hB : Tendsto B (𝓝[>] 0) (𝓝 c))
    (hbal : ∀ N : ℝ, 0 < N → let x := equilibrium χ N⁻¹
      (x ^ p * N) * B x = junctionFactor x) :
    Tendsto (fun N : ℝ => equilibrium χ N⁻¹ * N ^ q) atTop (𝓝 ((1 / c) ^ q)) := by
  have hsmall := strand_dilute hc
  have hfrac := hsmall.mono_right nhdsWithin_le_nhds
  have hj := ((hfrac.rpow_const_nhds_zero (show (0 : ℝ) < 2/3 by norm_num)).div_const 2).const_sub 1
  have hcoef := hB.comp hsmall
  have hquot := hj.div hcoef hcpos.ne'
  simp only [zero_div, sub_zero] at hquot
  apply (hquot.rpow_const (Or.inl (by positivity : 1 / c ≠ 0))).congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ), hcoef.eventually_const_lt hcpos] with N hN hBN
  let x := equilibrium χ N⁻¹
  have hx : 0 < x := (equilibrium_spec hc (inv_pos.mpr hN)).1.1
  change (junctionFactor x / B x) ^ q = x * N ^ q
  rw [← hbal N hN, mul_div_cancel_right₀ _ (show B x ≠ 0 from hBN.ne'),
    Real.mul_rpow (Real.rpow_pos_of_pos hx _).le hN.le, ← Real.rpow_mul hx.le, hpq, Real.rpow_one]

private lemma strand_balance {χ N : ℝ} (hc : χ ≤ 1 / 2) (hN : 0 < N) :
    let x := equilibrium χ N⁻¹
    (x ^ (5/3 : ℝ) * N) * (tail 1 x - χ) = junctionFactor x := by
  have hx := (equilibrium_spec hc (inv_pos.mpr hN)).1
  have h := normalized_equilibrium hc (inv_pos.mpr hN)
  rw [normalized, reducedMix_eq χ hx] at h
  dsimp only
  field_simp [hN.ne'] at h
  simp only [one_div] at h
  linarith only [h]

/-- Good-solvent asymptotics of the equilibrium fraction. -/
theorem good_solvent_scaling {χ : ℝ} (hc : χ < 1 / 2) :
    Tendsto (fun N : ℝ => equilibrium χ N⁻¹ * N ^ (3/5 : ℝ)) atTop
      (𝓝 ((1 / (1/2 - χ)) ^ (3/5 : ℝ))) := by
  apply scaling_of_balance (p := 5/3) (B := fun x => tail 1 x - χ) hc.le
    (by norm_num) (sub_pos.mpr hc) _ (fun _ h => strand_balance hc.le h)
  convert (dilute_tail 1).sub_const χ using 1
  norm_num

/-- Theta-solvent asymptotics of the equilibrium fraction. -/
theorem theta_solvent_scaling :
    Tendsto (fun N : ℝ => equilibrium (1/2) N⁻¹ * N ^ (3/8 : ℝ)) atTop
      (𝓝 ((3 : ℝ) ^ (3/8 : ℝ))) := by
  have h := scaling_of_balance (χ := 1/2) (p := 8/3) (q := 3/8) (B := tail 2)
    le_rfl (by norm_num) (by norm_num : 0 < 1 / (1 + (2 : ℝ))) (dilute_tail 2)
  norm_num at h
  apply h
  intro N hN
  let x := equilibrium (1/2) N⁻¹
  have hx := (equilibrium_spec (χ := 1/2) le_rfl (inv_pos.mpr hN)).1
  have hb := strand_balance (χ := 1/2) le_rfl hN
  change (x ^ (5/3 : ℝ) * N) * (tail 1 x - 1/2) = junctionFactor x at hb
  rw [tail_step 1 hx] at hb
  have hp := powers_add hx.1 (5/3) 1 (8/3) (by norm_num)
  rw [Real.rpow_one] at hp
  change (x ^ (8/3 : ℝ) * N) * tail 2 x = junctionFactor x
  rw [← hp]
  norm_num at hb
  linarith only [hb]

private lemma scaling_at_monomer_count {χ p L k : ℝ} (hk : 0 < k) (hL : 0 ≤ L)
    (h : Tendsto (fun t : ℝ => equilibrium χ t⁻¹ * t ^ p) atTop (𝓝 (L ^ p))) :
    Tendsto (fun N : ℕ => equilibrium χ (k / N) * (N : ℝ) ^ p) atTop (𝓝 ((L * k) ^ p)) := by
  have ht : Tendsto (fun N : ℕ => (N : ℝ) / k) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_div_const hk
  rw [Real.mul_rpow hL hk.le]
  apply ((h.comp ht).mul_const (k ^ p)).congr
  intro N
  change equilibrium χ ((N : ℝ) / k)⁻¹ * ((N : ℝ) / k) ^ p * k ^ p = _
  rw [inv_div, Real.div_rpow (Nat.cast_nonneg N) hk.le, mul_assoc,
    div_mul_cancel₀ _ (Real.rpow_pos_of_pos hk p).ne']

/-- Good-solvent equilibrium fraction scaled by the physical strand monomer count. -/
theorem good_solvent_scaling_monomer_count {χ V rho M₀ : ℝ} (hc : χ < 1 / 2)
    (hV : 0 < V) (hrho : 0 < rho) (hM : 0 < M₀) :
    Tendsto (fun N : ℕ => equilibrium χ (coupling V rho (N * M₀)) * (N : ℝ) ^ (3/5 : ℝ))
      atTop (𝓝 ((V * rho / (M₀ * (1/2 - χ))) ^ (3/5 : ℝ))) := by
  simp only [coupling_monomer_count]
  rw [div_mul_eq_div_div, div_eq_inv_mul (V * rho / M₀), ← one_div (1/2 - χ)]
  exact scaling_at_monomer_count (div_pos (mul_pos hV hrho) hM)
    (one_div_pos.mpr (sub_pos.mpr hc)).le (good_solvent_scaling hc)

/-- Theta-solvent equilibrium fraction scaled by the physical strand monomer count. -/
theorem theta_solvent_scaling_monomer_count {V rho M₀ : ℝ}
    (hV : 0 < V) (hrho : 0 < rho) (hM : 0 < M₀) :
    Tendsto (fun N : ℕ => equilibrium (1/2) (coupling V rho (N * M₀)) * (N : ℝ) ^ (3/8 : ℝ))
      atTop (𝓝 ((3 * V * rho / M₀) ^ (3/8 : ℝ))) := by
  simp only [coupling_monomer_count]
  rw [show 3 * V * rho / M₀ = 3 * (V * rho / M₀) by ring]
  exact scaling_at_monomer_count (div_pos (mul_pos hV hrho) hM) (by norm_num) theta_solvent_scaling

/-- Good-solvent asymptotics of the volume ratio. -/
theorem good_solvent_swelling_scaling {χ : ℝ} (hc : χ < 1 / 2) :
    Tendsto (fun N : ℝ => swellingRatio χ N⁻¹ / N ^ (3/5 : ℝ)) atTop
      (𝓝 (((1 / (1/2 - χ)) ^ (3/5 : ℝ))⁻¹)) := by
  have h := (good_solvent_scaling hc).inv₀
    (Real.rpow_pos_of_pos (one_div_pos.mpr (sub_pos.mpr hc)) _).ne'
  simpa only [swellingRatio, div_eq_mul_inv, mul_inv_rev, mul_comm] using h

/-- Choose the strand coupling for half polymer and half solvent in an athermal
network. The resulting equilibrium has exactly twice the dry volume. -/
theorem half_fraction_witness :
    ∃ a > 0, equilibrium 0 a = 1/2 ∧ swellingRatio 0 a = 2 ∧
      deriv (totalEnergy 0 a) 1 = 0 := by
  have hx : (1/2 : ℝ) ∈ Ioo 0 1 := by constructor <;> norm_num
  let a := -reducedMix 0 (1/2) / junctionFactor (1/2)
  have hm : reducedMix 0 (1/2) < 0 := by
    rw [reducedMix_eq 0 hx]
    have ht := tail_gt_half hx
    have hp := Real.rpow_pos_of_pos hx.1 (5/3)
    exact neg_neg_of_pos (mul_pos hp (by linarith))
  have ha : 0 < a := div_pos (neg_pos.mpr hm) (junction_pos hx)
  have hr : residual 0 a (1/2) = 0 := by
    rw [residual_factor 0 a hx.1]
    rw [normalized, show a = -reducedMix 0 (1/2) / junctionFactor (1/2) from rfl,
      div_mul_cancel₀ _ (junction_pos hx).ne', add_neg_cancel, zero_mul]
  have he := (existsUnique_equilibrium (χ := 0) (by norm_num) ha).unique
    (equilibrium_spec (by norm_num) ha) ⟨hx, hr⟩
  refine ⟨a, ha, he, ?_, ?_⟩
  · norm_num [swellingRatio, he]
  · rw [(totalEnergy_hasDerivAt 0 a (by norm_num : (0 : ℝ) < 1)).deriv]
    convert hr using 2
    norm_num [fraction]

/-- At unit coupling the athermal network swells more than the theta network. -/
theorem unit_coupling_witness :
    equilibrium 0 1 < equilibrium (1/2) 1 ∧ swellingRatio (1/2) 1 < swellingRatio 0 1 := by
  have hc : (0 : ℝ) ∈ Iic (1/2) := by norm_num
  have ht : (1/2 : ℝ) ∈ Iic (1/2) := by simp
  exact ⟨equilibrium_strictMonoOn_interaction zero_lt_one hc ht (by norm_num),
    swellingRatio_strictAntiOn_interaction zero_lt_one hc ht (by norm_num)⟩

open Chemlib.Foundations.Premises Chemlib.Foundations.Units
open Chemlib.Foundations.QuantityBridge Chemlib.Thermodynamics.EquationOfStateClass

/-- An isotropic gel with a temperature-independent interaction parameter. -/
structure SwellingAssumptions extends toGel : FloryRehnerModel where
  /-- Polymer–solvent interaction parameter. -/
  chi : ℝ

/-- An athermal gel inherits the positive scales of the elastic network. -/
theorem swellingAssumptions_nonempty : Nonempty SwellingAssumptions := by
  obtain ⟨m⟩ := FloryRehnerModel_nonempty
  exact ⟨⟨m, 0⟩⟩

variable (s : SwellingAssumptions)

/-- The gas constant is fixed by the particle-to-mole conversion of the network. -/
def networkGas : GasConstant :=
  ⟨RubberElasticity.gasConstant s.toNetwork, mul_pos s.avogadro_pos s.kB_pos⟩

/-- Thermodynamic state at the specified bath temperature. -/
def bath : ThermalState := ⟨s.toPositiveTemperature, networkGas s⟩

/-- Elastic coupling for the actual solvent molar volume. -/
def strength := coupling s.solventMolarVolume s.massDensity s.strandMolarMass

/-- Swollen volume per reference mole has dry lower bound equal to solvent molar volume. -/
instance : EquationOfState SwellingAssumptions where
  minVolume m := m.solventMolarVolume
  minVolume_nonneg m := m.solventMolarVolume_pos.le
  gasConstant m := (networkGas m).R
  gasConstant_pos m := (networkGas m).R_pos
  pressure m T V := -((networkGas m).R * T / m.solventMolarVolume) *
    residual m.chi (strength m) (m.solventMolarVolume / V)

/-- Solvent chemical potential divided by negative solvent molar volume. -/
def osmoticPressure (x : ℝ) : Quantity Pressure :=
  Quantity.cast molarEnergy_sub_molarVolume
    ((⟨-((bath s).R * (bath s).T) * residual s.chi (strength s) x⟩ : Quantity MolarEnergy) /
      (⟨s.solventMolarVolume⟩ : Quantity MolarVolume))

/-- The osmotic equation of state agrees with the dimensioned solvent potential. -/
theorem osmotic_pressure_eos (V : Quantity MolarVolume) :
    EquationOfState.pressure s (bath s).T V.value =
      (osmoticPressure s (sameDimRatio ⟨s.solventMolarVolume⟩ V).value).value := by
  change -((networkGas s).R * s.temperature / s.solventMolarVolume) *
    residual s.chi (strength s) (s.solventMolarVolume / V.value) =
      (-((networkGas s).R * s.temperature) *
        residual s.chi (strength s) (s.solventMolarVolume / V.value)) / s.solventMolarVolume
  ring

/-- At positive uptake zero osmotic pressure is equivalent to a stationary total energy. -/
theorem osmotic_stationary_iff {n : ℝ} (hn : 0 < n) :
    EquationOfState.pressure s s.temperature (s.solventMolarVolume * (1 + n)) = 0 ↔
      deriv (totalEnergy s.chi (strength s)) n = 0 := by
  change -((networkGas s).R * s.temperature / s.solventMolarVolume) *
    residual s.chi (strength s) (s.solventMolarVolume / (s.solventMolarVolume * (1 + n))) =
      0 ↔ _
  have he : s.solventMolarVolume / (s.solventMolarVolume * (1 + n)) = fraction n := by
    unfold fraction
    field_simp [s.solventMolarVolume_pos.ne']
  rw [he, (totalEnergy_hasDerivAt _ _ hn).deriv, mul_eq_zero,
    or_iff_right (neg_ne_zero.mpr (div_pos (mul_pos (networkGas s).R_pos s.temperature_pos)
      s.solventMolarVolume_pos).ne')]

/-- The unique equilibrium on the physical fraction interval has zero pressure. -/
theorem unique_osmotic_equilibrium (hc : s.chi ≤ 1 / 2) :
    ∃! x, x ∈ Ioo (0 : ℝ) 1 ∧ (osmoticPressure s x).value = 0 := by
  have hs : 0 < strength s :=
    div_pos (mul_pos s.solventMolarVolume_pos s.massDensity_pos) s.strandMolarMass_pos
  have hzero (x : ℝ) : (osmoticPressure s x).value = 0 ↔ residual s.chi (strength s) x = 0 := by
    change -((bath s).R * (bath s).T) * residual s.chi (strength s) x /
      s.solventMolarVolume = 0 ↔ _
    rw [div_eq_zero_iff, or_iff_left s.solventMolarVolume_pos.ne', mul_eq_zero,
      or_iff_right (neg_ne_zero.mpr (mul_pos (bath s).R_pos (bath s).T_pos).ne')]
  simp_rw [hzero]
  exact existsUnique_equilibrium hc hs

end
end FormalChem.PolymerAndSoftMatter.FloryRehnerSwelling
