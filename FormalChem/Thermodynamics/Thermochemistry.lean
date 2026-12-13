import Chemlib.Foundations.Stoichiometry
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Thermochemistry at fixed standard pressure

Amounts are in moles. Each species has a standard molar enthalpy at a specified
temperature. Extensive standard-state inventories can be compared without a
mixing term. Elemental composition is expressed in moles of reference substances
per mole of species (for example, one half mole of O2 per mole of oxygen atoms).
Single-phase branches may have distinct enthalpies at a transition temperature.

Reference: Atkins and de Paula, Physical Chemistry, 10th ed. (2014), Ch. 2.

## ModelAssumptions

- **Premise structure**: `ModelAssumptions (H Cp : ℝ → S → ℝ) (a b : ℝ) : Prop` (no parent; 4 local fields: temperature ordering `ordered : a ≤ b`, closed-interval continuity `enthalpyContinuous : ∀ i, ContinuousOn (fun T => H T i) (Icc a b)`, open-interval caloric derivative `molarDerivative : ∀ T ∈ Ioo a b, ∀ i, HasDerivAt (fun u => H u i) (Cp T i) T`, and integrability `capacityIntegrable : ∀ i, IntervalIntegrable (fun T => Cp T i) volume a b`, with temperatures `a`, `b`, `T` in `K`, amounts in `mol`, molar enthalpies `H T i` in `J·mol⁻¹`, and isobaric heat capacities `Cp T i` in `J·mol⁻¹·K⁻¹`).
- **Physical idealizations**: Treats separate pure-substance standard-state inventories at fixed standard pressure with additive extensive enthalpy (`stateEnthalpy`, neglecting enthalpies of mixing), relating reaction enthalpy (`reactionEnthalpy`) to standard formation enthalpies via element-balance cancellation (`formationEnthalpy`, `reactionEnthalpy_eq_formation_difference`); Kirchhoff integration (`kirchhoff_integral`, `kirchhoff_constant_heat_capacity`) assumes each species stays on a single continuous phase branch over `[a, b]` (handling phase transitions piecewise by explicit latent jumps in `kirchhoff_phase_transition`), and `idealGas_reactionEnthalpy_sub_internalEnergy` additionally assumes ideal-gas `p * vᵢ = R * T` with zero net condensed-phase volume change.
- **Validity regime**: Applies on any ordered single-phase temperature interval `[a, b]` (`a ≤ b`) at fixed standard pressure where each species' molar enthalpy is continuous on `[a, b]`, differentiable on `(a, b)` with derivative `Cp T i`, and `Cp` is interval-integrable; no positivity restriction on `a`, `b`, or `Cp` and no small-`ΔT` window is imposed (even in `kirchhoff_constant_heat_capacity`, which only additionally assumes `∀ T ∈ Icc a b, Cp T = c` on any ordered interval `[a, b]`).
- **Failure modes**: Dropping `enthalpyContinuous` across an unmodeled first-order phase transition inside `[a, b]` removes the FTC hypothesis of `kirchhoff_integral`, leaving `reactionEnthalpy ν (H b) - reactionEnthalpy ν (H a)` shifted from `∫ T in a..b, ν ⬝ᵥ Cp T` by the omitted latent term `ν ⬝ᵥ latent` (`kirchhoff_phase_transition`); dropping `ordered`, `molarDerivative`, or `capacityIntegrable` removes the hypotheses of `kirchhoff_integral`, `kirchhoff_constant_heat_capacity`, `kirchhoff_phase_transition`, and `modelAssumptions_bridge` (with non-integrable `Cp` collapsing the Bochner integral to `0`); violating element balance `A *ᵥ products = A *ᵥ reactants` breaks `reactionEnthalpy_eq_formation_difference`, `formation_difference_of_balanced_network`, and `modelAssumptions_bridge`; and gas non-ideality or nonzero condensed volume change invalidates `idealGas_reactionEnthalpy_sub_internalEnergy`.
- **Regime-independent results**: `reactionEnthalpy_eq_state_difference`, `formationEnthalpy_reference`, `reactionEnthalpy_eq_formation_difference`, `formation_difference_of_balanced_network`, `hess_sum`, `hess_path_independence`, `hess_cycle`, and `reactionEnthalpy_reverse` are fixed-temperature linear-algebraic stoichiometric identities completely independent of `ModelAssumptions` and phase continuity; `kirchhoff_hasDerivAt` and `kirchhoff_deriv_products_minus_reactants` require only pointwise `HasDerivAt` at one temperature `t`; and `reactionEnthalpy_sub_internalEnergy` and `idealGas_reactionEnthalpy_sub_internalEnergy` hold at fixed temperature independently of `ModelAssumptions`.
-/

namespace FormalChem.Thermodynamics.Thermochemistry

open Matrix MeasureTheory Set
open scoped BigOperators

noncomputable section

variable {S E : Type*} [Fintype S] [Fintype E]

/-- Extensive enthalpy of an inventory of separate standard-state substances. -/
def stateEnthalpy (amount h : S → ℝ) : ℝ := amount ⬝ᵥ h

/-- Compare the product and reactant inventories of a signed reaction. -/
def reactionEnthalpy (ν h : S → ℝ) : ℝ :=
  stateEnthalpy (fun i => max (ν i) 0) h - stateEnthalpy (fun i => max (-ν i) 0) h

private theorem reactionEnthalpy_eq_dotProduct (ν h : S → ℝ) :
    reactionEnthalpy ν h = ν ⬝ᵥ h := by
  unfold reactionEnthalpy stateEnthalpy
  rw [← sub_dotProduct]
  exact congrArg (fun v => v ⬝ᵥ h) (funext fun i => max_zero_sub_max_neg_zero_eq_self (ν i))

/-- Molar enthalpy relative to the elemental reference inventory for each species. -/
def formationEnthalpy (A : Matrix E S ℝ) (ref : E → ℝ) (h : S → ℝ) : S → ℝ :=
  h - ref ᵥ* A

theorem reactionEnthalpy_eq_state_difference (final initial h : S → ℝ) :
    reactionEnthalpy (final - initial) h = stateEnthalpy final h - stateEnthalpy initial h := by
  rw [reactionEnthalpy_eq_dotProduct, sub_dotProduct]
  rfl

omit [Fintype S] in
/-- A mole of the reference substance in its own standard state has zero formation enthalpy. -/
theorem formationEnthalpy_reference [DecidableEq E] (A : Matrix E S ℝ)
    (ref : E → ℝ) (h : S → ℝ) (e : E) (i : S)
    (hcol : A.col i = Pi.single e 1) (href : h i = ref e) :
    formationEnthalpy A ref h i = 0 := by
  simp [formationEnthalpy, Matrix.vecMul_apply, hcol, href, dotProduct_single]

/-- Element balance cancels reference enthalpies, even when their chosen values are nonzero. -/
theorem reactionEnthalpy_eq_formation_difference (A : Matrix E S ℝ) (ref : E → ℝ)
    (h products reactants : S → ℝ) (hbal : A *ᵥ products = A *ᵥ reactants) :
    reactionEnthalpy (products - reactants) h =
      stateEnthalpy products (formationEnthalpy A ref h) -
      stateEnthalpy reactants (formationEnthalpy A ref h) := by
  have referenceTerm (v : S → ℝ) : v ⬝ᵥ (ref ᵥ* A) = ref ⬝ᵥ (A *ᵥ v) := by
    rw [dotProduct_comm v, ← Matrix.dotProduct_mulVec]
  simp only [reactionEnthalpy_eq_dotProduct, stateEnthalpy, formationEnthalpy, sub_dotProduct,
    dotProduct_sub, referenceTerm, hbal]
  abel

/-- Any displacement generated by an element-balanced network satisfies the same formula. -/
theorem formation_difference_of_balanced_network {J : Type*} [Fintype J]
    (A : Chemlib.Foundations.Stoichiometry.ElementMatrix E S)
    (N : Chemlib.Foundations.Stoichiometry.StoichMatrix S J) (ref : E → ℝ) (h final initial : S → ℝ)
    (hbal : Chemlib.Foundations.Stoichiometry.ElementBalanced A N)
    (hpath : final - initial ∈ Chemlib.Foundations.Stoichiometry.stoichSubspace
      (Chemlib.Foundations.Stoichiometry.castReal N)) :
    reactionEnthalpy (final - initial) h =
      stateEnthalpy final (formationEnthalpy (Chemlib.Foundations.Stoichiometry.castReal A) ref h) -
      stateEnthalpy initial (formationEnthalpy (Chemlib.Foundations.Stoichiometry.castReal A) ref h) :=
  reactionEnthalpy_eq_formation_difference _ _ _ _ _
    (Chemlib.Foundations.Stoichiometry.element_conservation_on_compatClass hbal hpath)

/-- Hess's law for a finite family of steps, with arbitrary signed reaction extents. -/
theorem hess_sum {J : Type*} [Fintype J] (step : J → S → ℝ) (extent : J → ℝ)
    (net h : S → ℝ) (hnet : ∑ j, extent j • step j = net) :
    reactionEnthalpy net h = ∑ j, extent j * reactionEnthalpy (step j) h := by
  simp only [← hnet, reactionEnthalpy_eq_dotProduct, sum_dotProduct, smul_dotProduct, smul_eq_mul]

theorem hess_path_independence {J K : Type*} [Fintype J] [Fintype K]
    (left : J → S → ℝ) (right : K → S → ℝ) (x : J → ℝ) (y : K → ℝ) (h : S → ℝ)
    (hsame : ∑ j, x j • left j = ∑ k, y k • right k) :
    ∑ j, x j * reactionEnthalpy (left j) h = ∑ k, y k * reactionEnthalpy (right k) h :=
  (hess_sum left x _ h hsame).symm.trans (hess_sum right y _ h rfl)

theorem hess_cycle {J : Type*} [Fintype J] (step : J → S → ℝ) (extent : J → ℝ)
    (h : S → ℝ) (hclosed : ∑ j, extent j • step j = 0) :
    ∑ j, extent j * reactionEnthalpy (step j) h = 0 := by
  rw [← hess_sum step extent _ h hclosed]
  rw [reactionEnthalpy_eq_dotProduct, zero_dotProduct]

theorem reactionEnthalpy_reverse (ν h : S → ℝ) :
    reactionEnthalpy (-ν) h = -reactionEnthalpy ν h := by
  simp only [reactionEnthalpy_eq_dotProduct, neg_dotProduct]

variable {H Cp : ℝ → S → ℝ} {a b t : ℝ}

/-- Caloric data for a single phase at fixed pressure on the measured interval. -/
structure ModelAssumptions (H Cp : ℝ → S → ℝ) (a b : ℝ) : Prop where
  ordered : a ≤ b
  enthalpyContinuous : ∀ i, ContinuousOn (fun T => H T i) (Icc a b)
  molarDerivative : ∀ T ∈ Ioo a b, ∀ i, HasDerivAt (fun u => H u i) (Cp T i) T
  capacityIntegrable : ∀ i, IntervalIntegrable (fun T => Cp T i) volume a b

theorem modelAssumptions_nonempty :
    Nonempty (ModelAssumptions (fun T (_ : Fin 2) => T) (fun _ _ => 1) 1 2) :=
  ⟨⟨by norm_num, fun _ => continuous_id.continuousOn,
    fun T _ _ => hasDerivAt_id T, fun _ => intervalIntegrable_const⟩⟩

theorem kirchhoff_hasDerivAt (ν : S → ℝ)
    (hd : ∀ i, HasDerivAt (fun u => H u i) (Cp t i) t) :
    HasDerivAt (fun T => reactionEnthalpy ν (H T)) (ν ⬝ᵥ Cp t) t := by
  simp only [reactionEnthalpy_eq_dotProduct]
  exact HasDerivAt.fun_sum fun i _ => (hd i).const_mul (ν i)

theorem kirchhoff_deriv_products_minus_reactants (products reactants : S → ℝ)
    (hd : ∀ i, HasDerivAt (fun u => H u i) (Cp t i) t) :
    deriv (fun T => reactionEnthalpy (products - reactants) (H T)) t =
      (∑ i, products i * Cp t i) - ∑ i, reactants i * Cp t i := by
  rw [(kirchhoff_hasDerivAt (products - reactants) hd).deriv, sub_dotProduct]
  rfl

/-- The endpoint change follows from the FTC; neither endpoint needs a two-sided derivative. -/
theorem kirchhoff_integral (m : ModelAssumptions H Cp a b) (ν : S → ℝ) :
    reactionEnthalpy ν (H b) - reactionEnthalpy ν (H a) = ∫ T in a..b, ν ⬝ᵥ Cp T := by
  apply Eq.symm
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le m.ordered
  · simp only [reactionEnthalpy_eq_dotProduct]
    exact continuousOn_finsetSum _ fun i _ => continuousOn_const.mul (m.enthalpyContinuous i)
  · exact fun T hT => kirchhoff_hasDerivAt ν (m.molarDerivative T hT)
  · have sum_eq : (fun T => ν ⬝ᵥ Cp T) = ∑ i, fun T => ν i * Cp T i := by
      funext T
      simp [dotProduct]
    rw [sum_eq]
    exact IntervalIntegrable.sum Finset.univ (fun i _ => (m.capacityIntegrable i).const_mul (ν i))

theorem kirchhoff_constant_heat_capacity (m : ModelAssumptions H Cp a b)
    (ν c : S → ℝ) (hc : ∀ T ∈ Icc a b, Cp T = c) :
    reactionEnthalpy ν (H b) = reactionEnthalpy ν (H a) + (b - a) * (ν ⬝ᵥ c) := by
  have h := kirchhoff_integral m ν
  have heq : EqOn (fun T => ν ⬝ᵥ Cp T) (fun _ => ν ⬝ᵥ c) (uIcc a b) := by
    rw [uIcc_of_le m.ordered]
    exact fun T hT => congrArg (dotProduct ν) (hc T hT)
  rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_const, smul_eq_mul] at h
  linarith

/-- The two single-phase integrals omit the latent enthalpies at the transition. -/
theorem kirchhoff_phase_transition {H' Cp' : ℝ → S → ℝ}
    (low : ModelAssumptions H Cp a t) (high : ModelAssumptions H' Cp' t b)
    (ν latent : S → ℝ) (hjump : H' t - H t = latent) :
    reactionEnthalpy ν (H' b) - reactionEnthalpy ν (H a) =
      (∫ T in a..t, ν ⬝ᵥ Cp T) + ν ⬝ᵥ latent + ∫ T in t..b, ν ⬝ᵥ Cp' T := by
  rw [← kirchhoff_integral low ν, ← kirchhoff_integral high ν, ← hjump, dotProduct_sub]
  simp only [reactionEnthalpy_eq_dotProduct]
  abel

/-- Formation data at the two endpoints are linked by measured single-phase heat capacities. -/
theorem modelAssumptions_bridge (m : ModelAssumptions H Cp a b) (A : Matrix E S ℝ)
    (refA refB : E → ℝ) (products reactants : S → ℝ) (hbal : A *ᵥ products = A *ᵥ reactants) :
    let change := fun ref h => stateEnthalpy products (formationEnthalpy A ref h) -
      stateEnthalpy reactants (formationEnthalpy A ref h)
    change refB (H b) - change refA (H a) = ∫ T in a..b, (products - reactants) ⬝ᵥ Cp T := by
  dsimp only
  rw [← reactionEnthalpy_eq_formation_difference A refB _ _ _ hbal,
    ← reactionEnthalpy_eq_formation_difference A refA _ _ _ hbal]
  exact kirchhoff_integral m _

/-- The molar Legendre relation at common pressure gives the reaction pressure-volume term. -/
theorem reactionEnthalpy_sub_internalEnergy (ν h u v : S → ℝ) (p : ℝ)
    (hpv : h = u + p • v) :
    reactionEnthalpy ν h - ν ⬝ᵥ u = p * (ν ⬝ᵥ v) := by
  simp [reactionEnthalpy_eq_dotProduct, hpv, dotProduct_add, dotProduct_smul]

/-- With ideal gases and zero net condensed volume change, only the change in gas moles remains. -/
theorem idealGas_reactionEnthalpy_sub_internalEnergy [DecidableEq S]
    (gas : Finset S) (ν h u v : S → ℝ) (p R T : ℝ)
    (hpv : h = u + p • v) (hgas : ∀ i ∈ gas, p * v i = R * T)
    (hcondensed : ∑ i ∈ gasᶜ, ν i * v i = 0) :
    reactionEnthalpy ν h - ν ⬝ᵥ u = (∑ i ∈ gas, ν i) * R * T := by
  rw [reactionEnthalpy_sub_internalEnergy ν h u v p hpv]
  unfold dotProduct
  rw [← Finset.sum_add_sum_compl gas, hcondensed, add_zero, Finset.mul_sum,
    mul_assoc, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [mul_left_comm, hgas i hi]

end

end FormalChem.Thermodynamics.Thermochemistry
