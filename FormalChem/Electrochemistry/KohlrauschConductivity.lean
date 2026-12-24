module

public import Chemlib.Electrochemistry.DebyeHuckelActivity
public import Chemlib.Foundations.Units
public import Chemlib.PolymerAndSoftMatter.StokesEinstein
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Independent migration and the Debye–Hückel–Onsager conductivity law

Mobilities are unsigned drift speeds per unit field. The limiting-law model
retains two first-order responses to inverse Debye length: solvent backflow
subtracts a mobility increment, and the relaxation field reduces the driving
field by a common fraction. The response coefficients are inputs at fixed
electrolyte composition and solvent conditions. Their hydrodynamic values
are outside the model.

Reference: J. O'M. Bockris and A. K. N. Reddy, *Modern Electrochemistry*,
vol. 1 (1970), ch. 4.

## ModelAssumptions

- **Dimensions and positivity:** Viscosity `eta` (Pa·s), Stokes radius `a` (m), temperature
  (K) and trap stiffness (N/m) are positive. Drift speed divided by field magnitude
  (V/m) gives electrical mobility (m²/(V·s)). Valence is signed and dimensionless.
- **Model choices:** Independent ions experience linear Stokes drag. The Einstein
  relation connects their mechanical mobility to diffusion at thermal equilibrium.
- **Validity window:** The Walden product is viscosity independent at infinite dilution
  for fixed Stokes radii `a`, charges and stoichiometry. The Onsager correction retains
  only terms linear in inverse screening length near infinite dilution.
- **Failure modes:** Changes in solvation can change the radii and hence the Walden
  product. Ion pairing and correlated motion can invalidate independent migration.
- **Premise structure:** The transport identities take positivity and force balance
  as explicit hypotheses. `FirstOrderResponse` supplies the two finite-density corrections.
-/

@[expose] public section

namespace FormalChem.Electrochemistry.KohlrauschConductivity

open Filter Chemlib.Electrochemistry.DebyeHuckelActivity
open scoped Topology

noncomputable section

variable {ι : Type*} [Fintype ι]

/-- Molar conductivity of one ionic species, with signed valence and unsigned mobility. -/
def ionConductivity (F z u : ℝ) : ℝ := |z| * F * u

/-- Conductivity from the ionic currents, with molar concentrations `m`. -/
def conductivity (F : ℝ) (z m u : ι → ℝ) : ℝ :=
  ∑ i, |z i| * F * m i * u i

/-- Sum of single-ion molar conductivities per mole of formula units. -/
def molarSum (F : ℝ) (z ν u : ι → ℝ) : ℝ :=
  ∑ i, ν i * ionConductivity F (z i) (u i)

section

open Chemlib.Foundations.Units Chemlib.PolymerAndSoftMatter.StokesEinstein

/-- Unsigned drift mobility of an ion with charge magnitude `|z| * e`. -/
def electricalMobility (z e eta a : ℝ) : ℝ := |z| * e * mobility eta a

/-- Electric force and Stokes drag determine ionic mobility. -/
theorem electricalMobility_of_force_balance {z e E eta a v : ℝ}
    (heta : 0 < eta) (ha : 0 < a) (hE : 0 < E) (hbal : stokesDrag eta a v = |z| * e * E) :
    v / E = electricalMobility z e eta a := by
  rw [terminalVelocity_eq_mobility_mul_force heta ha hbal, div_eq_iff hE.ne', electricalMobility]
  ring

/-- The Nernst–Einstein relation expresses mobility through diffusivity. -/
theorem nernstEinstein_mobility_eq {z e kB T eta a kappa : ℝ}
    (hkB : 0 < kB) (hT : 0 < T) (heta : 0 < eta) (ha : 0 < a) (hkappa : 0 < kappa) :
    electricalMobility z e eta a =
      |z| * e * diffusionCoefficient kB T eta a kappa / (kB * T) := by
  rw [stokesEinstein hkappa, electricalMobility, mobility, dragCoefficient]
  field_simp

/-- Ionic conductivity in terms of diffusivity and squared charge number. -/
theorem nernstEinstein_ionConductivity {z T eta a kappa : ℝ}
    (hT : 0 < T) (heta : 0 < eta) (ha : 0 < a) (hkappa : 0 < kappa) :
    ionConductivity faradayConstant.value z (electricalMobility z elementaryCharge.value eta a) =
      z ^ 2 * faradayConstant.value ^ 2 *
        diffusionCoefficient boltzmannConstant.value T eta a kappa / (gasConstant.value * T) := by
  rw [ionConductivity, nernstEinstein_mobility_eq boltzmannConstant_pos hT heta ha hkappa,
    gasConstant_value_eq, faradayConstant_value_eq, ← sq_abs z]
  field_simp [avogadroConstant_pos, boltzmannConstant_pos]

/-- The molar conductivity is a weighted sum of ionic diffusivities. -/
theorem nernstEinstein_molarSum {T eta kappa : ℝ}
    (hT : 0 < T) (heta : 0 < eta) (hkappa : 0 < kappa) (z ν a : ι → ℝ) (ha : ∀ i, 0 < a i) :
    molarSum faradayConstant.value z ν (fun i =>
        electricalMobility (z i) elementaryCharge.value eta (a i)) =
      (faradayConstant.value ^ 2 / (gasConstant.value * T)) *
        ∑ i, ν i * z i ^ 2 * diffusionCoefficient boltzmannConstant.value T eta (a i) kappa := by
  rw [molarSum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [nernstEinstein_ionConductivity hT heta (ha i) hkappa]
  ring

/-- At fixed hydrodynamic radii the limiting Walden product is independent of viscosity. -/
theorem walden_product_invariant (F e : ℝ) (z ν a : ι → ℝ) {eta : ℝ}
    (heta : 0 < eta) (ha : ∀ i, 0 < a i) :
    molarSum F z ν (fun i => electricalMobility (z i) e eta (a i)) * eta =
      ∑ i, ν i * z i ^ 2 * F * e / (6 * Real.pi * a i) := by
  rw [molarSum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [ionConductivity, electricalMobility, mobility, dragCoefficient, ← sq_abs (z i)]
  have hai := ha i
  field_simp [hai.ne']

end

/-- Dividing conductivity by concentration gives the molar sum. -/
theorem conductivity_div_concentration (F : ℝ) (z ν u : ι → ℝ) {c : ℝ} (hc : c ≠ 0) :
    conductivity F z (fun i => ν i * c) u / c = molarSum F z ν u := by
  apply (div_eq_iff hc).2
  unfold conductivity molarSum ionConductivity
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- Independent migration requires only the right limits of the individual mobilities. -/
theorem independent_migration (F : ℝ) (z ν u₀ : ι → ℝ) (u : ℝ → ι → ℝ)
    (hu : ∀ i, Tendsto (fun c => u c i) (𝓝[>] 0) (𝓝 (u₀ i))) :
    Tendsto (fun c => conductivity F z (fun i => ν i * c) (u c) / c)
      (𝓝[>] 0) (𝓝 (molarSum F z ν u₀)) := by
  have h : Tendsto (fun c => molarSum F z ν (u c)) (𝓝[>] 0) (𝓝 (molarSum F z ν u₀)) :=
    tendsto_finsetSum _ fun i _ => ((hu i).const_mul (|z i| * F)).const_mul (ν i)
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with c hc
  exact (conductivity_div_concentration F z ν (u c) (Set.mem_Ioi.mp hc).ne').symm

/-- Limiting molar conductivity of a binary electrolyte. -/
def binaryLimit (νp νm lamPlus lamMinus : ℝ) : ℝ := νp * lamPlus + νm * lamMinus

/-- Independent ionic migration gives the binary dilution limit. -/
theorem binary_independent_migration (F : ℝ) (z ν u₀ : Fin 2 → ℝ) (u : ℝ → Fin 2 → ℝ)
    (hu : ∀ i, Tendsto (fun c => u c i) (𝓝[>] 0) (𝓝 (u₀ i))) :
    Tendsto (fun c => conductivity F z (fun i => ν i * c) (u c) / c) (𝓝[>] 0)
      (𝓝 (binaryLimit (ν 0) (ν 1) (ionConductivity F (z 0) (u₀ 0))
        (ionConductivity F (z 1) (u₀ 1)))) := by
  simpa only [molarSum, Fin.sum_univ_two, binaryLimit] using independent_migration F z ν u₀ u hu

/-- The chloride and sodium contributions cancel in HCl + NaA − NaCl. -/
theorem weak_electrolyte_difference (lamH lamCl lamNa lamA : ℝ) :
    binaryLimit 1 1 lamH lamA =
      binaryLimit 1 1 lamH lamCl + binaryLimit 1 1 lamNa lamA - binaryLimit 1 1 lamNa lamCl := by
  unfold binaryLimit
  ring

/-- The ionic current fraction tends to its limiting transport number. Normalizing
both currents by formula concentration makes their limits well defined. -/
theorem transport_number_tendsto (F : ℝ) (z ν u₀ : ι → ℝ) (u : ℝ → ι → ℝ) (i : ι)
    (hu : ∀ j, Tendsto (fun c => u c j) (𝓝[>] 0) (𝓝 (u₀ j))) (hL : molarSum F z ν u₀ ≠ 0) :
    Tendsto (fun c => (|z i| * F * (ν i * c) * u c i) /
      conductivity F z (fun j => ν j * c) (u c)) (𝓝[>] 0)
      (𝓝 (ν i * ionConductivity F (z i) (u₀ i) / molarSum F z ν u₀)) := by
  have h := (((hu i).const_mul (|z i| * F)).const_mul (ν i)).div
    (independent_migration F z ν u₀ u hu) hL
  apply h.congr
  intro c
  simp only [Pi.div_apply, div_div_eq_mul_div]
  ring

/-- Binary limiting transport numbers sum to one whenever the total is nonzero. -/
theorem limiting_transport_numbers_sum {νp νm lamPlus lamMinus : ℝ}
    (h : binaryLimit νp νm lamPlus lamMinus ≠ 0) :
    νp * lamPlus / binaryLimit νp νm lamPlus lamMinus + νm *
        lamMinus / binaryLimit νp νm lamPlus lamMinus = 1 := by
  rw [← add_div]
  exact div_self h

/-- Debye screening per unit square root of concentration. The entries of `n`
are number densities per unit molar concentration (they include the unit conversion). -/
def screeningFactor (eps thermal e : ℝ) (z n : ι → ℝ) : ℝ :=
  screeningScale eps thermal e * Real.sqrt (ionicStrength z n)

/-- The inverse screening length scales with the square root of concentration. -/
theorem screening_along_dilution {eps thermal : ℝ} (heps : 0 < eps) (ht : 0 < thermal)
    (e : ℝ) (z n : ι → ℝ) {c : ℝ} (hc : 0 ≤ c) :
    inverseDebyeLength eps thermal e z (fun i => c * n i) =
      screeningFactor eps thermal e z n * Real.sqrt c := by
  have hI : ionicStrength z (fun i => c * n i) = c * ionicStrength z n := by
    simpa using ionicStrength_linear z n n c 0
  rw [inverseDebyeLength_eq _ _ _ _ _ heps ht, hI, Real.sqrt_mul hc, screeningFactor]
  ring

/-- First-order constitutive assumptions at inverse Debye length k. The fractional
opposing field acts on free-ion drift; solvent backflow is an additive speed
loss per unit applied field. Products of the two perturbations are higher order. -/
structure FirstOrderResponse (u u₀ a : ι → ℝ) (b k : ℝ) where
  /-- Fraction of the applied field opposed by ionic relaxation. -/
  opposingFieldFraction : ℝ
  /-- Solvent backflow correction. -/
  backflow : ι → ℝ
  relaxation : opposingFieldFraction = b * k
  electrophoresis : ∀ i, backflow i = a i * k
  drift : ∀ i, u i = u₀ i * (1 - opposingFieldFraction) - backflow i

/-- The two mobility losses give distinct conductivity decrements. -/
theorem molarSum_corrected (F b k : ℝ) (z ν u u₀ a : ι → ℝ)
    (h : FirstOrderResponse u u₀ a b k) :
    molarSum F z ν u =
      molarSum F z ν u₀ - molarSum F z ν a * k - molarSum F z ν u₀ * (b * k) := by
  unfold molarSum ionConductivity
  simp only [Finset.sum_mul, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [h.drift i, h.relaxation, h.electrophoresis i]
  ring

/-- Square-root concentration coordinate of the limiting law. -/
def onsagerLine (L A B x : ℝ) : ℝ := L - (A + B * L) * x

/-- Onsager molar conductivity as a function of concentration. -/
def onsagerConductivity (L A B c : ℝ) : ℝ := onsagerLine L A B (Real.sqrt c)

/-- From the actual ionic currents to the Onsager line. The two coefficients
are A = (stoichiometric sum of drag responses) K and B = b K, where K is the
Debye screening factor. `N` converts molar concentrations to number densities. -/
theorem debye_huckel_onsager {eps thermal c : ℝ} (heps : 0 < eps) (ht : 0 < thermal)
    (hc : 0 < c) (e N F b : ℝ) (z ν u u₀ a : ι → ℝ)
    (h : FirstOrderResponse u u₀ a b
      (inverseDebyeLength eps thermal e z (fun i => c * (N * ν i)))) :
    let n := fun i => N * ν i
    let K := screeningFactor eps thermal e z n
    conductivity F z (fun i => ν i * c) u / c =
      onsagerConductivity (molarSum F z ν u₀) (molarSum F z ν a * K) (b * K) c := by
  dsimp only
  rw [conductivity_div_concentration _ _ _ _ hc.ne', molarSum_corrected _ _ _ _ _ _ _ _ h,
    screening_along_dilution heps ht _ _ _ hc.le, onsagerConductivity, onsagerLine]
  ring

/-- Slope of the Onsager line in square root coordinates. -/
theorem onsagerLine_hasDerivAt (L A B x : ℝ) :
    HasDerivAt (onsagerLine L A B) (-(A + B * L)) x := by
  unfold onsagerLine
  simpa only [id_eq, mul_one] using (((hasDerivAt_id x).const_mul (A + B * L)).const_sub L)

/-- Derivative of Onsager conductivity at positive concentration. -/
theorem onsagerConductivity_hasDerivAt (L A B : ℝ) {c : ℝ} (hc : 0 < c) :
    HasDerivAt (onsagerConductivity L A B) (-(A + B * L) / (2 * Real.sqrt c)) c := by
  unfold onsagerConductivity
  simpa only [Function.comp_def, div_eq_mul_inv, one_mul] using
    (onsagerLine_hasDerivAt L A B (Real.sqrt c)).comp c (Real.hasDerivAt_sqrt hc.ne')

/-- Both concentration parametrizations have negative slopes. -/
theorem onsager_slopes_neg {L A B c : ℝ} (hL : 0 < L) (hA : 0 < A) (hB : 0 ≤ B)
    (hc : 0 < c) :
    deriv (onsagerLine L A B) (Real.sqrt c) < 0 ∧ deriv (onsagerConductivity L A B) c < 0 := by
  rw [(onsagerLine_hasDerivAt ..).deriv, (onsagerConductivity_hasDerivAt _ _ _ hc).deriv]
  have hs := neg_lt_zero.mpr (add_pos_of_pos_of_nonneg hA (mul_nonneg hB hL.le))
  exact ⟨hs, div_neg_of_neg_of_pos hs (mul_pos (by norm_num) (Real.sqrt_pos.2 hc))⟩

/-- For charged mobile species with positive solvent drag, the coefficients derived
from the current and the Debye atmosphere give a strictly negative Onsager slope. -/
theorem slope_from_ionic_parameters [Nonempty ι] {eps thermal e N F b : ℝ}
    (z ν u₀ a : ι → ℝ) (heps : 0 < eps) (ht : 0 < thermal) (he : 0 < e) (hN : 0 < N)
    (hF : 0 < F) (hb : 0 ≤ b) (hz : ∀ i, z i ≠ 0) (hν : ∀ i, 0 < ν i)
    (hu : ∀ i, 0 < u₀ i) (ha : ∀ i, 0 < a i) :
    let K := screeningFactor eps thermal e z (fun i => N * ν i)
    (-(molarSum F z ν a * K + b * K * molarSum F z ν u₀) < 0) := by
  have hI : 0 < ionicStrength z (fun i => N * ν i) :=
    div_pos (Finset.sum_pos (fun i _ => mul_pos (mul_pos hN (hν i)) (sq_pos_of_ne_zero (hz i)))
      Finset.univ_nonempty) (by norm_num)
  have hK : 0 < screeningFactor eps thermal e z (fun i => N * ν i) := by
    unfold screeningFactor screeningScale
    exact mul_pos (Real.sqrt_pos.2 (by positivity)) (Real.sqrt_pos.2 hI)
  have hsum (v : ι → ℝ) (hv : ∀ i, 0 < v i) : 0 < molarSum F z ν v :=
    Finset.sum_pos (fun i _ => mul_pos (hν i) (mul_pos (mul_pos (abs_pos.2 (hz i)) hF) (hv i)))
      Finset.univ_nonempty
  exact neg_lt_zero.mpr (add_pos_of_pos_of_nonneg (mul_pos (hsum a ha) hK)
    (mul_nonneg (mul_nonneg hb hK.le) (hsum u₀ hu).le))

/-- The upper endpoint is exactly the first positive zero of the limiting-law formula. -/
theorem onsager_physical_bounds {L A B c : ℝ} (hL : 0 < L) (hs : 0 < A + B * L)
    (hc : 0 < c) : 0 < onsagerConductivity L A B c ∧ onsagerConductivity L A B c < L ↔
      c < (L / (A + B * L)) ^ 2 := by
  unfold onsagerConductivity onsagerLine
  rw [and_iff_left (sub_lt_self _ (mul_pos hs (Real.sqrt_pos.2 hc))), sub_pos,
    mul_comm (A + B * L), ← lt_div_iff₀ hs, Real.sqrt_lt' (div_pos hL hs)]

/-- The Onsager line decreases strictly over its physical interval. -/
theorem onsagerLine_strictAntiOn {L A B : ℝ} (hs : 0 < A + B * L) :
    StrictAntiOn (onsagerLine L A B) (Set.Ioo 0 (L / (A + B * L))) := by
  intro x _ y _ hxy
  exact sub_lt_sub_left (mul_lt_mul_of_pos_left hxy hs) L

/-- Onsager conductivity decreases strictly over its physical interval. -/
theorem onsagerConductivity_strictAntiOn {L A B : ℝ} (hs : 0 < A + B * L) :
    StrictAntiOn (onsagerConductivity L A B) (Set.Ioo 0 ((L / (A + B * L)) ^ 2)) := by
  intro x hx y _ hxy
  exact sub_lt_sub_left (mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt hx.1.le hxy) hs) L

/-- Normalized conductivity tends to one at infinite dilution. -/
theorem onsager_ratio_tendsto {L : ℝ} (A B : ℝ) (hL : L ≠ 0) :
    Tendsto (fun c => onsagerConductivity L A B c / L) (𝓝[>] 0) (𝓝 1) := by
  have h : Continuous (fun c => onsagerConductivity L A B c / L) := by
    unfold onsagerConductivity onsagerLine
    fun_prop
  simpa [onsagerConductivity, onsagerLine, hL] using
    (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))

/-- The normalized conductivity decrement obeys the square root law. -/
theorem onsager_normalized_decrement {L c : ℝ} (A B : ℝ) (hL : L ≠ 0) (hc : 0 < c) :
    (1 - onsagerConductivity L A B c / L) / Real.sqrt c = A / L + B := by
  unfold onsagerConductivity onsagerLine
  field_simp [hL, (Real.sqrt_pos.2 hc).ne']
  ring

end

end FormalChem.Electrochemistry.KohlrauschConductivity
