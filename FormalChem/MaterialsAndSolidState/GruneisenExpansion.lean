import FormalChem.MaterialsAndSolidState.DebyeHeatCapacity
import Chemlib.Thermodynamics.HeatCapacityRelations

/-!
# Quasi-harmonic Grüneisen thermal expansion

## ModelAssumptions

The vibrational Helmholtz energy is `θ(V) g(T / θ(V))`, with one positive
frequency scale for all modes. A temperature-independent static pressure can be
added. The equation of state and the isobar are differentiable at the state of
interest, with positive volume and isothermal bulk modulus. The volumetric
coefficient is `γ Cᵥ / (B V)`. For isotropic dilation, `V = L³` gives the
linear coefficient `γ Cᵥ / (3 B V)`. The formula labeled volumetric in the
catalog with a factor of three in its denominator is the linear coefficient.

The Debye specialization fixes the volume, atom count, Boltzmann constant,
Grüneisen parameter and bulk modulus in the temperature limits. It describes
the lattice contribution alone. The thermal energy is referenced to zero
temperature and the entropy to unit reduced temperature. Zero-point pressure,
if present, is included in the static pressure. A purely harmonic crystal
here has volume-independent frequencies.
-/

namespace FormalChem.MaterialsAndSolidState.GruneisenExpansion

noncomputable section

open Real Set Filter Topology MeasureTheory
open Chemlib.StatisticalMechanics FormalChem.StatisticalMechanics

def freeEnergy (g θ : ℝ → ℝ) (T V : ℝ) : ℝ := θ V * g (T / θ V)

def internalEnergy (g θ : ℝ → ℝ) (T V : ℝ) : ℝ :=
  freeEnergy g θ T V - T * deriv (fun t => freeEnergy g θ t V) T

def thermalPressure (g θ : ℝ → ℝ) (T V : ℝ) : ℝ :=
  -deriv (freeEnergy g θ T) V

def gruneisen (θ : ℝ → ℝ) (V : ℝ) : ℝ := -V * deriv θ V / θ V

def bulkModulus (P : ℝ × ℝ → ℝ) (T V : ℝ) : ℝ :=
  -V * deriv (fun v => P (T, v)) V

/-- Fractional change of volume or length along the specified isobar. -/
def expansion (q : ℝ → ℝ) (T : ℝ) : ℝ := deriv q T / q T

theorem gruneisen_log_derivative {θ : ℝ → ℝ} {V : ℝ} (hV : 0 < V) (hθ : 0 < θ V)
    (hd : DifferentiableAt ℝ θ V) :
    gruneisen θ V = -deriv (fun u => log (θ (exp u))) (log V) := by
  have he := Real.exp_log hV
  have hf := hd.hasDerivAt.comp_of_eq (log V) (Real.hasDerivAt_exp (log V)) he.symm
  have hdlog := hf.log (show (θ ∘ exp) (log V) ≠ 0 by simpa [he] using hθ.ne')
  rw [show deriv (fun u => log (θ (exp u))) (log V) = _ from hdlog.deriv]
  simp only [Function.comp_apply, he, gruneisen]
  ring

theorem internalEnergy_eq {g θ : ℝ → ℝ} {T V : ℝ}
    (hθ : 0 < θ V) (hg : DifferentiableAt ℝ g (T / θ V)) :
    internalEnergy g θ T V = θ V * g (T / θ V) - T * deriv g (T / θ V) := by
  have h := ((hg.hasDerivAt.comp T ((hasDerivAt_id T).div_const (θ V))).const_mul (θ V)).deriv
  unfold internalEnergy freeEnergy
  rw [show deriv (fun t => θ V * g (t / θ V)) T = _ from h]
  field_simp [hθ.ne']

/-- The volume derivative of Helmholtz energy gives the Mie–Grüneisen equation. -/
theorem mie_gruneisen {g θ : ℝ → ℝ} {T V : ℝ} (hV : 0 < V) (hθ : 0 < θ V)
    (hd : DifferentiableAt ℝ θ V) (hg : DifferentiableAt ℝ g (T / θ V)) :
    thermalPressure g θ T V = gruneisen θ V / V * internalEnergy g θ T V := by
  have hr := (hasDerivAt_const V T).div hd.hasDerivAt hθ.ne'
  have hf := (hd.hasDerivAt.mul (hg.hasDerivAt.comp V hr)).deriv
  rw [internalEnergy_eq hθ hg]
  unfold thermalPressure freeEnergy gruneisen
  rw [show deriv (fun v => θ v * g (T / θ v)) V = _ from hf]
  simp only [Function.comp_apply, Pi.div_apply]
  field_simp [hθ.ne', hV.ne']
  ring

theorem thermalPressure_hasDerivAt {g θ : ℝ → ℝ} {T V C : ℝ}
    (hT : 0 < T) (hV : 0 < V) (hθ : 0 < θ V) (hd : DifferentiableAt ℝ θ V)
    (hg : DifferentiableOn ℝ g (Ioi 0))
    (hC : HasDerivAt (fun t => internalEnergy g θ t V) C T) :
    HasDerivAt (fun t => thermalPressure g θ t V) (gruneisen θ V / V * C) T := by
  apply (hC.const_mul (gruneisen θ V / V)).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hT] with t ht
  exact mie_gruneisen hV hθ hd (hg.differentiableAt (Ioi_mem_nhds (div_pos ht hθ)))

/-- Implicit differentiation on an isobar. This form of the cyclic derivative
identity also covers zero thermal pressure slope. -/
theorem isobar_expansion {P : ℝ × ℝ → ℝ} {v : ℝ → ℝ} {T p : ℝ}
    (hP : DifferentiableAt ℝ P (T, v T)) (hv : DifferentiableAt ℝ v T)
    (hp : (fun t => P (t, v t)) =ᶠ[𝓝 T] fun _ => p)
    (hV : 0 < v T) (hB : 0 < bulkModulus P T (v T)) :
    expansion v T = deriv (fun t => P (t, v T)) T / bulkModulus P T (v T) := by
  let D := fderiv ℝ P (T, v T)
  have hpath := hP.hasFDerivAt.comp_hasDerivAt (f := fun t => (t, v t)) T
    ((hasDerivAt_id T).prodMk hv.hasDerivAt)
  have hz : D (1, deriv v T) = 0 :=
    hpath.unique ((hasDerivAt_const T p).congr_of_eventuallyEq hp)
  have hpt := (hP.hasFDerivAt.comp_hasDerivAt (f := fun t => (t, v T)) T
    ((hasDerivAt_id T).prodMk (hasDerivAt_const T (v T)))).deriv
  have hpv := (hP.hasFDerivAt.comp_hasDerivAt (f := fun w => (T, w)) (v T)
    ((hasDerivAt_const (v T) T).prodMk (hasDerivAt_id (v T)))).deriv
  have split : ((1, deriv v T) : ℝ × ℝ) = (1, 0) + deriv v T • (0, 1) := by ext <;> simp
  rw [split, map_add, map_smul, smul_eq_mul] at hz
  apply (eq_div_iff hB.ne').2
  unfold expansion bulkModulus
  rw [show deriv (fun t => P (t, v T)) T = D (1, 0) from hpt,
    show deriv (fun w => P (T, w)) (v T) = D (0, 1) from hpv]
  field_simp [hV.ne']
  linarith

/-- For a differentiable local inverse of the isochore, the product of the
three cyclic slopes is minus one. -/
theorem cyclic_derivative_product {P : ℝ × ℝ → ℝ} {v τ : ℝ → ℝ} {T p : ℝ}
    (hP : DifferentiableAt ℝ P (T, v T)) (hv : DifferentiableAt ℝ v T)
    (hp : (fun t => P (t, v t)) =ᶠ[𝓝 T] fun _ => p)
    (hV : 0 < v T) (hB : 0 < bulkModulus P T (v T))
    (hτ : DifferentiableAt ℝ τ p) (hthrough : τ p = T)
    (hinv : (fun q => P (τ q, v T)) =ᶠ[𝓝 p] id) :
    deriv v T * deriv τ p * deriv (fun w => P (T, w)) (v T) = -1 := by
  have ht := hP.hasFDerivAt.comp_hasDerivAt (f := fun t => (t, v T)) T
    ((hasDerivAt_id T).prodMk (hasDerivAt_const T (v T)))
  have hcomp := ht.differentiableAt.hasDerivAt.comp_of_eq p hτ.hasDerivAt hthrough.symm
  have hi : deriv (fun t => P (t, v T)) T * deriv τ p = 1 :=
    hcomp.unique ((hasDerivAt_id p).congr_of_eventuallyEq hinv)
  have he := (eq_div_iff hB.ne').mp (isobar_expansion hP hv hp hV hB)
  unfold expansion bulkModulus at he
  field_simp [hV.ne'] at he
  have hs : deriv v T * deriv (fun w => P (T, w)) (v T) = -deriv (fun t => P (t, v T)) T := by
    linarith
  calc
    _ = (deriv v T * deriv (fun w => P (T, w)) (v T)) * deriv τ p := by ring
    _ = -1 := by rw [hs, neg_mul, hi]

theorem isotropic_expansion {L : ℝ → ℝ} {T : ℝ}
    (hd : DifferentiableAt ℝ L T) (hL : 0 < L T) :
    expansion L T = expansion (fun t => L t ^ 3) T / 3 := by
  unfold expansion
  rw [show deriv (fun t => L t ^ 3) T = _ from (hd.hasDerivAt.pow 3).deriv]
  field_simp [hL.ne']
  ring

/-- The two coefficients expressed in terms of isochoric heat capacity. -/
def volumetric (γ B V C : ℝ) : ℝ := γ * C / (B * V)

def linear (γ B V C : ℝ) : ℝ := volumetric γ B V C / 3

theorem linear_formula (γ B V C : ℝ) : linear γ B V C = γ * C / (3 * B * V) := by
  unfold linear volumetric
  ring

/-- Along an isobar of the total pressure, the cold pressure contributes no
temperature derivative at fixed volume. -/
theorem volumetric_formula {P : ℝ × ℝ → ℝ} {g θ v : ℝ → ℝ} {T p cold C : ℝ}
    (hP : DifferentiableAt ℝ P (T, v T)) (hv : DifferentiableAt ℝ v T)
    (hp : (fun t => P (t, v t)) =ᶠ[𝓝 T] fun _ => p)
    (heos : (fun t => P (t, v T)) =ᶠ[𝓝 T] fun t => cold + thermalPressure g θ t (v T))
    (hT : 0 < T) (hV : 0 < v T) (hB : 0 < bulkModulus P T (v T))
    (hθ : 0 < θ (v T)) (hd : DifferentiableAt ℝ θ (v T)) (hg : DifferentiableOn ℝ g (Ioi 0))
    (hC : HasDerivAt (fun t => internalEnergy g θ t (v T)) C T) :
    expansion v T = volumetric (gruneisen θ (v T)) (bulkModulus P T (v T)) (v T) C := by
  have ht := thermalPressure_hasDerivAt hT hV hθ hd hg hC
  rw [isobar_expansion hP hv hp hV hB, ((ht.const_add cold).congr_of_eventuallyEq heos).deriv]
  unfold volumetric
  ring

theorem isotropic_linear_formula {L : ℝ → ℝ} {T γ B C : ℝ}
    (hd : DifferentiableAt ℝ L T) (hL : 0 < L T)
    (hv : expansion (fun t => L t ^ 3) T = volumetric γ B (L T ^ 3) C) :
    expansion L T = γ * C / (3 * B * L T ^ 3) := by
  rw [isotropic_expansion hd hL, hv]
  exact linear_formula ..

theorem harmonic_zero {g θ : ℝ → ℝ} {T V : ℝ} (B C : ℝ)
    (hV : 0 < V) (hθ : 0 < θ V) (hd : HasDerivAt θ 0 V)
    (hg : DifferentiableAt ℝ g (T / θ V)) :
    gruneisen θ V = 0 ∧ thermalPressure g θ T V = 0 ∧
      volumetric (gruneisen θ V) B V C = 0 ∧ linear (gruneisen θ V) B V C = 0 := by
  have hz : gruneisen θ V = 0 := by simp [gruneisen, hd.deriv]
  simp [mie_gruneisen hV hθ hd.differentiableAt hg, hz, linear, volumetric]

theorem expansion_ne_zero_iff {γ B V C : ℝ} (hB : 0 < B) (hV : 0 < V) (hC : 0 < C) :
    volumetric γ B V C ≠ 0 ↔ γ ≠ 0 := by
  simp [volumetric, hB.ne', hV.ne', hC.ne']

/-- An inverse-volume frequency scale has unit Grüneisen parameter. -/
theorem inverse_volume_example {V : ℝ} (hV : 0 < V) :
    gruneisen (fun v => v⁻¹) V = 1 := by
  unfold gruneisen
  rw [(hasDerivAt_inv hV.ne').deriv]
  field_simp [hV.ne']

theorem expansion_proportional (γ B V C : ℝ) :
    volumetric γ B V C = (γ / (B * V)) * C ∧
      linear γ B V C = (γ / (3 * B * V)) * C := by
  rw [linear_formula, volumetric]
  constructor <;> ring

theorem expansion_strictMono {γ B V : ℝ} (hγ : 0 < γ) (hB : 0 < B) (hV : 0 < V) :
    StrictMono (volumetric γ B V) ∧ StrictMono (linear γ B V) := by
  constructor
  · intro a b hab
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hab hγ) (mul_pos hB hV)
  · intro a b hab
    rw [linear_formula, linear_formula]
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hab hγ) (by positivity)

theorem capacity_difference {Cp C T B V γ : ℝ} (hB : 0 < B) (hV : 0 < V)
    (h : Cp - C = T * V * B * volumetric γ B V C ^ 2) :
    Cp - C = γ * volumetric γ B V C * T * C := by
  rw [h, volumetric]
  field_simp [hV.ne', hB.ne']

theorem capacity_ratio {Cp C T B V γ : ℝ} (hT : 0 ≤ T) (hC : 0 < C) (hB : 0 < B)
    (hV : 0 < V) (h : Cp - C = T * V * B * volumetric γ B V C ^ 2) :
    Cp / C = 1 + γ * volumetric γ B V C * T ∧ 1 ≤ Cp / C := by
  constructor
  · apply (div_eq_iff hC.ne').2
    linarith [capacity_difference hB hV h]
  · apply (one_le_div hC).2
    have hn : 0 ≤ T * V * B * volumetric γ B V C ^ 2 := by positivity
    linarith

theorem capacity_example :
    volumetric 2 4 3 6 = 1 ∧ linear 2 4 3 6 = 1 / 3 ∧
    (30 : ℝ) - 6 = 2 * 3 * 4 * volumetric 2 4 3 6 ^ 2 ∧
    (30 : ℝ) / 6 = 1 + 2 * volumetric 2 4 3 6 * 2 := by
  norm_num [volumetric, linear]

section Debye

open DebyeHeatCapacity (reducedCapacity)

/-- Dimensionless energy obtained by integrating the universal Debye capacity. -/
def reducedEnergy (y : ℝ) : ℝ := ∫ x in 0..y, reducedCapacity x

/-- Entropy relative to its value at unit reduced temperature. -/
def reducedEntropy (y : ℝ) : ℝ := ∫ x in 1..y, reducedCapacity x / x

/-- Profile in the scaling form of the vibrational Helmholtz energy. -/
def debyeProfile (M : DebyeModel.ModelAssumptions) (y : ℝ) : ℝ :=
  (3 * M.N * M.kB) * (reducedEnergy y - y * reducedEntropy y)

private theorem capacity_continuousAt {y : ℝ} (hy : 0 < y) : ContinuousAt reducedCapacity y := by
  have hi := (intervalIntegral.differentiable_integral_of_continuous
    (a := 0) DebyeModel.kernel_continuous).continuous
  unfold reducedCapacity
  exact (continuousAt_const.mul (continuousAt_id.pow 3)).mul
    (hi.continuousAt.comp (continuousAt_const.div continuousAt_id hy.ne'))

private theorem reducedEnergy_derivative {y : ℝ} (hy : 0 < y) :
    HasDerivAt reducedEnergy (reducedCapacity y) y := by
  have hc : ContinuousOn reducedCapacity (Ici 0) := by
    intro x hx
    rcases (show 0 ≤ x from hx).eq_or_lt with he | hp
    · subst x
      apply continuousWithinAt_Ioi_iff_Ici.mp
      simpa [ContinuousWithinAt, reducedCapacity] using DebyeHeatCapacity.reducedCapacity_tendsto_zero
    · exact (capacity_continuousAt hp).continuousWithinAt
  exact intervalIntegral.integral_hasDerivAt_right
    ((hc.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hy.le)
    ⟨Ici 0, Ici_mem_nhds hy, hc.aestronglyMeasurable measurableSet_Ici⟩ (capacity_continuousAt hy)

private theorem reducedEntropy_derivative {y : ℝ} (hy : 0 < y) :
    HasDerivAt reducedEntropy (reducedCapacity y / y) y := by
  have hc : ContinuousOn (fun x => reducedCapacity x / x) (Ioi 0) :=
    fun x hx => ((capacity_continuousAt hx).div continuousAt_id (ne_of_gt hx)).continuousWithinAt
  have hs : uIcc 1 y ⊆ Ioi 0 := fun x hx => (lt_min zero_lt_one hy).trans_le hx.1
  exact intervalIntegral.integral_hasDerivAt_right (hc.mono hs).intervalIntegrable
    ⟨Ioi 0, Ioi_mem_nhds hy, hc.aestronglyMeasurable measurableSet_Ioi⟩
    (hc.continuousAt (Ioi_mem_nhds hy))

private theorem profile_derivative (M : DebyeModel.ModelAssumptions) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (debyeProfile M) (-(3 * M.N * M.kB) * reducedEntropy y) y := by
  apply ((reducedEnergy_derivative hy).sub
    ((hasDerivAt_id y).mul (reducedEntropy_derivative hy))).const_mul (3 * (M.N : ℝ) * M.kB)
    |>.congr_deriv
  dsimp
  field_simp [hy.ne']
  ring

theorem debye_internalEnergy (M : DebyeModel.ModelAssumptions) {θ : ℝ → ℝ} {T V : ℝ}
    (hT : 0 < T) (hθ : 0 < θ V) :
    internalEnergy (debyeProfile M) θ T V =
      (3 * M.N * M.kB) * θ V * reducedEnergy (T / θ V) := by
  have hg := profile_derivative M (div_pos hT hθ)
  rw [internalEnergy_eq hθ hg.differentiableAt, hg.deriv, debyeProfile]
  field_simp [hθ.ne']
  ring

/-- At the reference volume the caloric derivative of the potential recovers
the integrated Debye heat capacity, with no assumption about this derivative. -/
theorem debye_heatCapacity (M : DebyeModel.ModelAssumptions) {θ : ℝ → ℝ} {T : ℝ}
    (hT : 0 < T) (hθ : 0 < θ M.V) (hmatch : θ M.V = DebyeModel.debyeTemperature M) :
    HasDerivAt (fun t => internalEnergy (debyeProfile M) θ t M.V) (DebyeModel.heatCapacity M T) T := by
  have hy := reducedEnergy_derivative (div_pos hT hθ)
  have hd := (hy.comp T ((hasDerivAt_id T).div_const (θ M.V))).const_mul
    (3 * (M.N : ℝ) * M.kB * θ M.V)
  apply (hd.congr_of_eventuallyEq ?_).congr_deriv
  · rw [hmatch, ← DebyeHeatCapacity.corresponding_states M hT]
    have hn : 0 < (M.N : ℝ) := Nat.cast_pos.mpr M.sites_pos
    have hk := M.kB_pos
    have ht := hmatch ▸ hθ
    field_simp [ne_of_gt hn, ne_of_gt hk, ne_of_gt ht]
  · filter_upwards [Ioi_mem_nhds hT] with t ht using debye_internalEnergy M ht hθ

theorem debye_pressure_derivative (M : DebyeModel.ModelAssumptions) {θ : ℝ → ℝ} {T : ℝ}
    (hT : 0 < T) (hθ : 0 < θ M.V) (hd : DifferentiableAt ℝ θ M.V)
    (hmatch : θ M.V = DebyeModel.debyeTemperature M) :
    HasDerivAt (fun t => thermalPressure (debyeProfile M) θ t M.V)
      (gruneisen θ M.V / M.V * DebyeModel.heatCapacity M T) T :=
  thermalPressure_hasDerivAt hT M.volume_pos hθ hd
    (fun _ hy => (profile_derivative M hy).differentiableAt.differentiableWithinAt)
    (debye_heatCapacity M hT hθ hmatch)

/-- The fractional rates of the isobaric volume and length at a Debye state. -/
theorem debye_isotropic_expansion (M : DebyeModel.ModelAssumptions)
    {P : ℝ × ℝ → ℝ} {L θ : ℝ → ℝ} {T p cold : ℝ}
    (hT : 0 < T) (hL : 0 < L T) (hvol : L T ^ 3 = M.V) (hL' : DifferentiableAt ℝ L T)
    (hP : DifferentiableAt ℝ P (T, M.V)) (hB : 0 < bulkModulus P T M.V)
    (hp : (fun t => P (t, L t ^ 3)) =ᶠ[𝓝 T] fun _ => p)
    (heos : (fun t => P (t, M.V)) =ᶠ[𝓝 T] fun t => cold + thermalPressure (debyeProfile M) θ t M.V)
    (hθ : 0 < θ M.V) (hd : DifferentiableAt ℝ θ M.V) (hmatch : θ M.V = DebyeModel.debyeTemperature M) :
    expansion (fun t => L t ^ 3) T =
        gruneisen θ M.V * DebyeModel.heatCapacity M T / (bulkModulus P T M.V * M.V) ∧
    expansion L T = gruneisen θ M.V * DebyeModel.heatCapacity M T / (3 * bulkModulus P T M.V * M.V) := by
  have hC := debye_heatCapacity M hT hθ hmatch
  have hV := M.volume_pos
  rw [← hvol] at hP hB heos hθ hd hC hV
  have hv := volumetric_formula (v := fun t => L t ^ 3) hP (hL'.pow 3) hp heos hT hV hB hθ hd
    (fun _ hy => (profile_derivative M hy).differentiableAt.differentiableWithinAt) hC
  have hl := isotropic_linear_formula hL' hL hv
  rw [← hvol]
  exact ⟨hv, hl⟩

/-- Both low-temperature coefficients, normalized by absolute temperature cubed. -/
theorem debye_cubic_law (M : DebyeModel.ModelAssumptions) (γ B : ℝ) :
    let A := (12 * π ^ 4 / 5 * M.N * M.kB) / DebyeModel.debyeTemperature M ^ 3
    Tendsto (fun T => volumetric γ B M.V (DebyeModel.heatCapacity M T) / T ^ 3)
      (𝓝[>] 0) (𝓝 (volumetric γ B M.V A)) ∧
    Tendsto (fun T => linear γ B M.V (DebyeModel.heatCapacity M T) / T ^ 3)
      (𝓝[>] 0) (𝓝 (linear γ B M.V A)) := by
  dsimp only
  have hθ : 0 < DebyeModel.debyeTemperature M := by
    rw [DebyeHeatCapacity.debyeTemperature_formula]
    have := M.hbar_pos
    have := M.speed_pos
    have := M.kB_pos
    have := M.volume_pos
    have : 0 < (M.N : ℝ) := Nat.cast_pos.mpr M.sites_pos
    positivity
  have h := (DebyeModel.heatCapacity_cubic_law M).div_const (DebyeModel.debyeTemperature M ^ 3)
  have hc : Tendsto (fun T => DebyeModel.heatCapacity M T / T ^ 3) (𝓝[>] 0)
      (𝓝 ((12 * π ^ 4 / 5 * M.N * M.kB) / DebyeModel.debyeTemperature M ^ 3)) := by
    apply h.congr
    intro T
    simp [div_pow, div_div_eq_mul_div, div_right_comm _ (T ^ 3), hθ.ne']
  constructor
  · convert (hc.const_mul (γ / (B * M.V))) using 1
    · funext T
      unfold volumetric
      ring
    · rw [(expansion_proportional ..).1]
  · convert (hc.const_mul (γ / (3 * B * M.V))) using 1
    · funext T
      rw [linear_formula]
      ring
    · rw [(expansion_proportional ..).2]

theorem debye_dulongPetit (M : DebyeModel.ModelAssumptions) (γ B : ℝ) :
    Tendsto (fun T => volumetric γ B M.V (DebyeModel.heatCapacity M T)) atTop
      (𝓝 (3 * M.N * M.kB * γ / (B * M.V))) ∧
    Tendsto (fun T => linear γ B M.V (DebyeModel.heatCapacity M T)) atTop
      (𝓝 (M.N * M.kB * γ / (B * M.V))) := by
  have h := DebyeModel.heatCapacity_tendsto_dulongPetit M
  constructor
  · convert h.const_mul (γ / (B * M.V)) using 1
    · funext T
      exact (expansion_proportional ..).1
    · congr 1
      ring
  · convert h.const_mul (γ / (3 * B * M.V)) using 1
    · funext T
      exact (expansion_proportional ..).2
    · congr 1
      ring

end Debye

section Helmholtz

open Chemlib.Thermodynamics
open MaxwellRelations (Field State pressure firstPartial_eq_deriv secondPartial_eq_deriv)
open Chemlib.Thermodynamics.HeatCapacityRelations (cv cp toTP VolumeBranch)

/-- Static and vibrational contributions to the same Helmholtz potential. -/
def totalHelmholtz (U₀ g θ : ℝ → ℝ) (x : State) : ℝ :=
  U₀ x.2 + freeEnergy g θ x.1 x.2

variable {U₀ g θ : ℝ → ℝ} {v : Field} {x : State}

local notation "F" => totalHelmholtz U₀ g θ
local notation "B" => bulkModulus (pressure F) (Prod.fst x) (Prod.snd x)
local notation "α" => Chemlib.Thermodynamics.HeatCapacityRelations.expansion F v x
local notation "γ" => gruneisen θ (Prod.snd x)

private theorem pressure_differentiable (hF : ContDiffAt ℝ 2 F x) :
    DifferentiableAt ℝ (pressure F) x :=
  (((ContinuousLinearMap.apply ℝ ℝ (0, 1)).differentiableAt).comp x
    (hF.fderiv_right (m := 1) (by decide)).differentiableAt_one).neg

private theorem total_compressibility (hF : ContDiffAt ℝ 2 F x) (c : VolumeBranch F v x)
    (hV : 0 < x.2) :
    Chemlib.Thermodynamics.HeatCapacityRelations.isothermalCompressibility F v x = 1 / B := by
  rw [Chemlib.Thermodynamics.HeatCapacityRelations.isothermalCompressibility_eq_inverse_slope hF c hV,
    secondPartial_eq_deriv _ _ (pressure_differentiable hF), bulkModulus]
  ring

/-- At fixed volume the static energy has zero caloric derivative. -/
private theorem vibrational_capacity (hF : ContDiffAt ℝ 2 F x) :
    HasDerivAt (fun t => internalEnergy g θ t x.2) (cv F x) x.1 := by
  have hs : DifferentiableAt ℝ (Chemlib.Thermodynamics.HeatCapacityRelations.entropy F) x :=
    (((ContinuousLinearMap.apply ℝ ℝ (1, 0)).differentiableAt).comp x
      (hF.fderiv_right (m := 1) (by decide)).differentiableAt_one).neg
  have he := (hF.differentiableAt (by decide)).add (differentiableAt_fst.mul hs)
  change DifferentiableAt ℝ (Chemlib.Thermodynamics.HeatCapacityRelations.internalEnergy F) x at he
  have hd := he.hasFDerivAt.comp_hasDerivAt (f := fun t => (t, x.2)) x.1
    ((hasDerivAt_id x.1).prodMk (hasDerivAt_const x.1 x.2))
  rw [Chemlib.Thermodynamics.HeatCapacityRelations.cv_eq_internalEnergy_partial hF]
  apply (hd.sub_const (U₀ x.2)).congr_of_eventuallyEq
  have hnear := (continuous_id.prodMk continuous_const).continuousAt
    (hF.eventually (by decide))
  filter_upwards [hnear] with t ht
  change ContDiffAt ℝ 2 F (t, x.2) at ht
  change internalEnergy g θ t x.2 = Chemlib.Thermodynamics.HeatCapacityRelations.internalEnergy F (t, x.2) - U₀ x.2
  simp only [Chemlib.Thermodynamics.HeatCapacityRelations.internalEnergy, Chemlib.Thermodynamics.HeatCapacityRelations.entropy, Pi.neg_apply,
    firstPartial_eq_deriv _ _ (ht.differentiableAt (by decide)), totalHelmholtz, internalEnergy,
    deriv_const_add]
  ring

/-- The pressure chart and the one-dimensional isobar give the same volumetric coefficient. -/
theorem helmholtz_volumetric_formula (hF : ContDiffAt ℝ 2 F x) (c : VolumeBranch F v x)
    (hT : 0 < x.1) (hV : 0 < x.2) (hB : 0 < B) (hθ : 0 < θ x.2)
    (hU : DifferentiableAt ℝ U₀ x.2) (hd : DifferentiableAt ℝ θ x.2)
    (hg : DifferentiableOn ℝ g (Ioi 0)) :
    α = volumetric γ B x.2 (cv F x) := by
  let p := pressure F x
  let q := fun t => v (t, p)
  have hq : q x.1 = x.2 := congrArg Prod.snd c.through
  have hv := c.smooth.snd.differentiableAt (by decide)
  change DifferentiableAt ℝ v (toTP F x) at hv
  have hline : DifferentiableAt ℝ (fun t : ℝ => (t, p)) x.1 :=
    differentiableAt_id.prodMk (differentiableAt_const p)
  have hp : (fun t => pressure F (t, q t)) =ᶠ[𝓝 x.1] fun _ => p := by
    filter_upwards [hline.continuousAt c.solves] with t ht using congrArg Prod.snd ht
  have heos : (fun t => pressure F (t, x.2)) =ᶠ[𝓝 x.1]
      fun t => -deriv U₀ x.2 + thermalPressure g θ t x.2 := by
    have hlineV : ContinuousAt (fun t : ℝ => (t, x.2)) x.1 :=
      continuousAt_id.prodMk continuousAt_const
    filter_upwards [hlineV (hF.eventually (by decide)), Ioi_mem_nhds hT] with t ht hpos
    change ContDiffAt ℝ 2 F (t, x.2) at ht
    have hr := (differentiableAt_const (c := t)).div hd hθ.ne'
    have hvib := hd.mul ((hg.differentiableAt (Ioi_mem_nhds (div_pos hpos hθ))).comp x.2 hr)
    change DifferentiableAt ℝ (freeEnergy g θ t) x.2 at hvib
    change -MaxwellRelations.secondPartial F (t, x.2) = _
    rw [secondPartial_eq_deriv _ _ (ht.differentiableAt (by decide))]
    simp only [totalHelmholtz, thermalPressure, deriv_fun_add hU hvib, neg_add]
  have hα : α = expansion q x.1 := by
    rw [Chemlib.Thermodynamics.HeatCapacityRelations.expansion, firstPartial_eq_deriv _ _ hv, expansion, hq]
  rw [hα]
  have h := volumetric_formula (P := pressure F) (v := q)
    (by simpa only [hq] using pressure_differentiable hF) (hv.comp x.1 hline) hp
    (by simpa only [hq] using heos) hT (hq.symm ▸ hV) (by rwa [hq])
    (by rwa [hq]) (by rwa [hq]) hg (by simpa only [hq] using vibrational_capacity hF)
  simpa only [hq] using h

/-- Mayer's identity for the total potential on its regular isobar. -/
theorem helmholtz_capacity_difference (hF : ContDiffAt ℝ 2 F x) (c : VolumeBranch F v x)
    (hT : 0 < x.1) (hV : 0 < x.2) (hB : 0 < B) (hθ : 0 < θ x.2)
    (hU : DifferentiableAt ℝ U₀ x.2) (hd : DifferentiableAt ℝ θ x.2)
    (hg : DifferentiableOn ℝ g (Ioi 0)) :
    cp F v x - cv F x = γ * α * x.1 * cv F x := by
  have ha := helmholtz_volumetric_formula hF c hT hV hB hθ hU hd hg
  rw [ha]
  apply capacity_difference hB hV
  rw [Chemlib.Thermodynamics.HeatCapacityRelations.mayer_identity hF c hV,
    total_compressibility hF c hV, ha, div_div_eq_mul_div, div_one]
  ring

/-- In a stable state the derivative-defined heat capacity ratio is at least one. -/
theorem helmholtz_capacity_ratio (hF : ContDiffAt ℝ 2 F x) (c : VolumeBranch F v x)
    (hT : 0 < x.1) (hV : 0 < x.2) (hB : 0 < B) (hC : 0 < cv F x) (hθ : 0 < θ x.2)
    (hU : DifferentiableAt ℝ U₀ x.2) (hd : DifferentiableAt ℝ θ x.2)
    (hg : DifferentiableOn ℝ g (Ioi 0)) :
    cp F v x / cv F x = 1 + γ * α * x.1 ∧ 1 ≤ cp F v x / cv F x := by
  constructor
  · apply (div_eq_iff hC.ne').2
    linarith only [helmholtz_capacity_difference hF c hT hV hB hθ hU hd hg]
  · exact Chemlib.Thermodynamics.HeatCapacityRelations.one_le_heatCapacityRatio hF c hT hV hC
      (total_compressibility hF c hV ▸ one_div_pos.mpr hB)

end Helmholtz

section QuadraticExample

open Chemlib.Thermodynamics
open MaxwellRelations (Field State pressure secondPartial_eq_deriv)
open Chemlib.Thermodynamics.HeatCapacityRelations (cp cv VolumeBranch)

/-- For an inverse-volume scale and quadratic profile the isobar is
`v(T,p) = T²/2 - p`. At unit temperature and volume both expansion and
isochoric heat capacity are one, and the isobaric heat capacity is two. -/
theorem quadratic_helmholtz_example :
    let F := totalHelmholtz (fun w => w ^ 2 / 2) (fun y => -(y ^ 2 / 2)) (fun w => w⁻¹)
    let v : Field := fun z => z.1 ^ 2 / 2 - z.2
    let x : State := (1, 1)
    VolumeBranch F v x ∧ Chemlib.Thermodynamics.HeatCapacityRelations.expansion F v x = 1 ∧ cv F x = 1 ∧
      cp F v x - cv F x = 1 ∧ cp F v x / cv F x = 2 := by
  let U₀ := fun w : ℝ => w ^ 2 / 2
  let g := fun y : ℝ => -(y ^ 2 / 2)
  let θ := fun w : ℝ => w⁻¹
  let F := totalHelmholtz U₀ g θ
  let v : Field := fun z => z.1 ^ 2 / 2 - z.2
  let x : State := (1, 1)
  change VolumeBranch F v x ∧ _
  have hpoly : F = fun z => z.2 ^ 2 / 2 - z.1 ^ 2 * z.2 / 2 := by
    funext z
    by_cases hw : z.2 = 0
    · simp [F, totalHelmholtz, freeEnergy, U₀, g, θ, hw]
    · dsimp [F, totalHelmholtz, freeEnergy, U₀, g, θ]
      field_simp [hw]
      ring
  have hF : ContDiff ℝ 2 F := by rw [hpoly]; fun_prop
  have hp (z : State) : pressure F z = z.1 ^ 2 / 2 - z.2 := by
    change -MaxwellRelations.secondPartial F z = _
    rw [secondPartial_eq_deriv _ _ (hF.differentiable (by decide) z), hpoly]
    have hd := (((hasDerivAt_id z.2).pow 2).div_const 2).sub
      (((hasDerivAt_id z.2).const_mul (z.1 ^ 2)).div_const 2)
    rw [show deriv (fun w => w ^ 2 / 2 - z.1 ^ 2 * w / 2) z.2 = _ from hd.deriv]
    simp only [id_eq]
    ring
  have c : VolumeBranch F v x := by
    constructor
    · refine Prod.ext ?_ ?_
      · rfl
      change x.1 ^ 2 / 2 - pressure F x = x.2
      rw [hp]
      ring
    · change ContDiffAt ℝ 2 (fun z : State => (z.1, z.1 ^ 2 / 2 - z.2)) _
      fun_prop
    · apply Filter.Eventually.of_forall
      intro z
      refine Prod.ext ?_ ?_
      · rfl
      change pressure F (z.1, z.1 ^ 2 / 2 - z.2) = z.2
      rw [hp]
      dsimp
      ring
  have hB : bulkModulus (pressure F) x.1 x.2 = 1 := by
    simp only [bulkModulus, hp, x]
    rw [show deriv (fun w : ℝ => 1 ^ 2 / 2 - w) 1 = _ from
      ((hasDerivAt_const (1 : ℝ) ((1 : ℝ) ^ 2 / 2)).sub (hasDerivAt_id 1)).deriv]
    norm_num
  have hg (y : ℝ) : HasDerivAt g (-y) y := by
    apply (((hasDerivAt_id y).pow 2).div_const 2).neg.congr_deriv
    simp only [id_eq]
    ring
  have hC : cv F x = 1 := by
    have hi (t : ℝ) : internalEnergy g θ t 1 = t ^ 2 / 2 := by
      rw [internalEnergy_eq (by norm_num [θ]) (hg _).differentiableAt, (hg _).deriv]
      simp [g, θ]
      ring
    have hc := vibrational_capacity (x := x) (U₀ := U₀) (g := g) (θ := θ) hF.contDiffAt
    change HasDerivAt (fun t => internalEnergy g θ t 1) (cv F x) 1 at hc
    simp only [hi] at hc
    have hd := ((hasDerivAt_id (1 : ℝ)).pow 2).div_const 2
    simpa using hc.unique hd
  have hU : DifferentiableAt ℝ U₀ x.2 := by dsimp [U₀]; fun_prop
  have hdθ : DifferentiableAt ℝ θ x.2 := (hasDerivAt_inv (by norm_num [x] : x.2 ≠ 0)).differentiableAt
  have hg' : DifferentiableOn ℝ g (Ioi 0) := fun y _ => (hg y).differentiableAt.differentiableWithinAt
  have hT : 0 < x.1 := zero_lt_one
  have hV : 0 < x.2 := zero_lt_one
  have hθ : 0 < θ x.2 := by norm_num [θ, x]
  have hBpos := hB.symm ▸ zero_lt_one
  have hγ : gruneisen θ x.2 = 1 := inverse_volume_example hV
  have ha := helmholtz_volumetric_formula hF.contDiffAt c hT hV hBpos hθ hU hdθ hg'
  change Chemlib.Thermodynamics.HeatCapacityRelations.expansion F v x = volumetric (gruneisen θ x.2)
    (bulkModulus (pressure F) x.1 x.2) x.2 (cv F x) at ha
  rw [hγ, hB, hC] at ha
  norm_num [volumetric, x] at ha
  refine ⟨c, ha, hC, ?_, ?_⟩
  · calc
      cp F v x - cv F x = gruneisen θ x.2 * Chemlib.Thermodynamics.HeatCapacityRelations.expansion F v x *
          x.1 * cv F x := helmholtz_capacity_difference hF.contDiffAt c hT hV hBpos hθ hU hdθ hg'
      _ = 1 := by rw [hγ, ha, hC]; norm_num [x]
  · calc
      cp F v x / cv F x = 1 + gruneisen θ x.2 * Chemlib.Thermodynamics.HeatCapacityRelations.expansion F v x * x.1 :=
        (helmholtz_capacity_ratio hF.contDiffAt c hT hV hBpos (hC.symm ▸ zero_lt_one)
          hθ hU hdθ hg').1
      _ = 2 := by rw [hγ, ha]; norm_num [x]

end QuadraticExample

end

end FormalChem.MaterialsAndSolidState.GruneisenExpansion
