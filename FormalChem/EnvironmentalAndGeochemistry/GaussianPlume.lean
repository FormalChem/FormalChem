module

public import FormalChem.EnvironmentalAndGeochemistry.TransientDiffusion
public import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# Gaussian plume from a continuous point source

## GaussianPlumeModel

A passive tracer is emitted at a constant positive rate into a uniform positive wind.
The crosswind and vertical eddy diffusivities are positive constants. Downwind
diffusion is neglected. At positive downwind distances the travel time is positive.
The ground is flat and perfectly reflecting, and the physical source height is
nonnegative. The free-space kernel also admits signed heights for image sources.

Reference: J. M. Stockie, *The mathematics of atmospheric dispersion modeling*
(2011), SIAM Review 53, 349–372.

## Physical Scope
- Quantities use the units and types declared by this module.
- Positivity and regularity hypotheses mark its admissible regime.
- Equations follow the stated coordinates and constitutive conventions.
- Results cover the finite or asymptotic regime in their hypotheses.
- Behavior outside those hypotheses is not inferred by these results.
-/

@[expose] public section

namespace FormalChem.EnvironmentalAndGeochemistry.GaussianPlume

open Real Set MeasureTheory

noncomputable section

/-- Positive source strength, wind speed and transverse diffusivities. -/
structure GaussianPlumeModel (Q u Ky Kz : ℝ) : Prop where
  rate_pos : 0 < Q
  wind_pos : 0 < u
  crosswind_diffusivity_pos : 0 < Ky
  vertical_diffusivity_pos : 0 < Kz

/-- Standard deviation in one transverse direction after travel over distance `x`. -/
def spread (D u x : ℝ) : ℝ := √(2 * D * x / u)

/-- Unit-mass transverse diffusion kernel, centred at offset `a`. -/
def kernel (D a t s : ℝ) : ℝ := TransientDiffusion.concentration 1 D (s - a) t

/-- Concentration from a single source on the full transverse plane. -/
def freePlume (Q u Ky Kz H x y z : ℝ) : ℝ :=
  Q / u * kernel Ky 0 (x / u) y * kernel Kz H (x / u) z

/-- Concentration above reflecting ground, including the source image at `-H`. -/
def reflectedPlume (Q u Ky Kz H x y z : ℝ) : ℝ :=
  Q / u * kernel Ky 0 (x / u) y * (kernel Kz H (x / u) z + kernel Kz (-H) (x / u) z)

variable {Q u Ky Kz H x D t : ℝ}

/-- Plume spread scales with the square root of downwind distance. -/
theorem spread_sqrt_distance (hD : 0 < D) (hu : 0 < u) (x : ℝ) :
    spread D u x = √(2 * D / u) * √x := by
  rw [spread, show 2 * D * x / u = (2 * D / u) * x by ring, Real.sqrt_mul (by positivity)]

private theorem kernel_space (D a t s : ℝ) :
    HasDerivAt (kernel D a t) ((-(s - a) / (2 * D * t)) * kernel D a t s) s := by
  unfold kernel
  simpa [Function.comp_def] using
    (TransientDiffusion.hasDerivAt_space 1 D (s - a) t).comp s ((hasDerivAt_id s).sub_const a)

private theorem kernel_second (D a t s : ℝ) :
    HasDerivAt (deriv (kernel D a t))
      (((s - a) ^ 2 - 2 * D * t) / (4 * D ^ 2 * t ^ 2) * kernel D a t s) s := by
  have h := (TransientDiffusion.hasDerivAt_space_second 1 D (s - a) t).comp s
    ((hasDerivAt_id s).sub_const a)
  rw [show deriv (kernel D a t) = _ from funext
    (deriv_comp_sub_const (fun s => TransientDiffusion.concentration 1 D s t) a)]
  simpa [kernel, Function.comp_def] using h

private theorem kernel_heat (a s : ℝ) (hD : 0 < D) (ht : 0 < t) :
    HasDerivAt (fun r => kernel D a r s) (D * deriv (deriv (kernel D a t)) s) t := by
  rw [(kernel_second D a t s).deriv]
  apply (TransientDiffusion.hasDerivAt_time 1 (s - a) hD ht).congr_deriv
  unfold kernel
  field_simp

/-- The travel-time change of variable and the product rule for two heat kernels. -/
private theorem transport_product (h : GaussianPlumeModel Q u Ky Kz) (hx : 0 < x)
    (y z : ℝ) (v : ℝ → ℝ → ℝ)
    (hv : HasDerivAt (fun t => v t z) (Kz * deriv (deriv (v (x / u))) z) (x / u)) :
    u * deriv (fun w => Q / u * kernel Ky 0 (w / u) y * v (w / u) z) x =
      Ky * deriv (deriv (fun s => Q / u * kernel Ky 0 (x / u) s * v (x / u) z)) y +
      Kz * deriv (deriv (fun s => Q / u * kernel Ky 0 (x / u) y * v (x / u) s)) z := by
  have ht := div_pos hx h.wind_pos
  have hy := kernel_heat 0 y h.crosswind_diffusivity_pos ht
  have hd := (((hy.const_mul (Q / u)).mul hv).comp x ((hasDerivAt_id x).div_const u)).deriv
  rw [show deriv (fun w => Q / u * kernel Ky 0 (w / u) y * v (w / u) z) x = _ from hd]
  simp only [deriv_mul_const_field', deriv_const_mul_field']
  field_simp [h.wind_pos.ne']

/-- Steady advection balances transverse diffusion on the entire plane. -/
theorem freePlume_pde (h : GaussianPlumeModel Q u Ky Kz) (hx : 0 < x) (H y z : ℝ) :
    u * deriv (fun w => freePlume Q u Ky Kz H w y z) x =
      Ky * deriv (deriv (fun s => freePlume Q u Ky Kz H x s z)) y +
      Kz * deriv (deriv (fun s => freePlume Q u Ky Kz H x y s)) z := by
  exact transport_product h hx y z (kernel Kz H)
    (kernel_heat H z h.vertical_diffusivity_pos (div_pos hx h.wind_pos))

private theorem image_deriv (D H t : ℝ) :
    deriv (fun z => kernel D H t z + kernel D (-H) t z) =
      fun z => deriv (kernel D H t) z + deriv (kernel D (-H) t) z := by
  funext z
  exact deriv_fun_add (kernel_space ..).differentiableAt (kernel_space ..).differentiableAt

/-- The reflected field satisfies the same PDE, in particular throughout `z ≥ 0`. -/
theorem reflectedPlume_pde (h : GaussianPlumeModel Q u Ky Kz) (hx : 0 < x) (H y z : ℝ) :
    u * deriv (fun w => reflectedPlume Q u Ky Kz H w y z) x =
      Ky * deriv (deriv (fun s => reflectedPlume Q u Ky Kz H x s z)) y +
      Kz * deriv (deriv (fun s => reflectedPlume Q u Ky Kz H x y s)) z := by
  apply transport_product h hx y z (fun t s => kernel Kz H t s + kernel Kz (-H) t s)
  rw [image_deriv, deriv_fun_add (kernel_second ..).differentiableAt
    (kernel_second ..).differentiableAt, mul_add]
  have ht := div_pos hx h.wind_pos
  exact (kernel_heat H z h.vertical_diffusivity_pos ht).add
    (kernel_heat (-H) z h.vertical_diffusivity_pos ht)

/-- The normal concentration gradient vanishes on the reflecting plane. -/
theorem ground_zero_flux (Q u Ky Kz H x y : ℝ) :
    deriv (fun z => reflectedPlume Q u Ky Kz H x y z) 0 = 0 := by
  unfold reflectedPlume
  rw [deriv_const_mul_field, image_deriv]
  dsimp only
  rw [(kernel_space ..).deriv, (kernel_space ..).deriv]
  simp only [kernel, TransientDiffusion.concentration, zero_sub, neg_neg, neg_sq]
  ring

/-- Travel-time heat kernel in the usual Gaussian standard-deviation parametrization. -/
theorem kernel_eq_gaussian (hD : 0 < D) (hu : 0 < u) (hx : 0 < x) (a s : ℝ) :
    kernel D a (x / u) s =
      1 / (√(2 * π) * spread D u x) * exp (-((s - a) ^ 2) / (2 * spread D u x ^ 2)) := by
  have hs : spread D u x ^ 2 = 2 * D * x / u := Real.sq_sqrt (by positivity)
  have hn : √(2 * π) * spread D u x = 2 * √(π * D * (x / u)) := by
    rw [spread, ← Real.sqrt_mul (by positivity), show 2 * π * (2 * D * x / u) =
      2 ^ 2 * (π * D * (x / u)) by ring, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num)]
  rw [kernel, TransientDiffusion.concentration, hn, hs]
  ring_nf

/-- Centreline concentration at ground level for a source of arbitrary height. -/
theorem centreline_ground (h : GaussianPlumeModel Q u Ky Kz) (hx : 0 < x) (H : ℝ) :
    reflectedPlume Q u Ky Kz H x 0 0 =
      Q / (π * u * spread Ky u x * spread Kz u x) *
        exp (-(H ^ 2) / (2 * spread Kz u x ^ 2)) := by
  simp only [reflectedPlume, kernel_eq_gaussian h.crosswind_diffusivity_pos h.wind_pos hx,
    kernel_eq_gaussian h.vertical_diffusivity_pos h.wind_pos hx, sub_zero, zero_sub, neg_neg,
    neg_sq, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_div,
    exp_zero, mul_one]
  obtain ⟨_, hu, hKy, hKz⟩ := h
  have hy : 0 < spread Ky u x := Real.sqrt_pos.2 (by positivity)
  have hz : 0 < spread Kz u x := Real.sqrt_pos.2 (by positivity)
  field_simp [hu.ne', hy.ne', hz.ne']
  ring_nf
  rw [Real.sq_sqrt (by positivity)]

/-- Ground-level centerline concentration for a ground source. -/
theorem centreline_ground_source (h : GaussianPlumeModel Q u Ky Kz) (hx : 0 < x) :
    reflectedPlume Q u Ky Kz 0 x 0 0 = Q / (π * u * spread Ky u x * spread Kz u x) := by
  simp [centreline_ground h hx]

/-- The centerline concentration is positive. -/
theorem centreline_pos (h : GaussianPlumeModel Q u Ky Kz) (hx : 0 < x) (H : ℝ) :
    0 < reflectedPlume Q u Ky Kz H x 0 0 := by
  rw [centreline_ground h hx, spread, spread]
  obtain ⟨hQ, hu, hy, hz⟩ := h
  positivity

/-- Integrating out the crosswind Gaussian leaves only the vertical profile.
The upstream mass normalization evaluates the real integral with `integral_gaussian`. -/
theorem crosswind_integral (h : GaussianPlumeModel Q u Ky Kz) (hx : 0 < x) (H z : ℝ) :
    (∫ y, reflectedPlume Q u Ky Kz H x y z) =
      Q / u * (kernel Kz H (x / u) z + kernel Kz (-H) (x / u) z) := by
  unfold reflectedPlume
  rw [integral_mul_const, integral_const_mul]
  simp only [kernel, sub_zero, TransientDiffusion.mass_conservation 1 h.crosswind_diffusivity_pos
    (div_pos hx h.wind_pos), mul_one]

/-- Translation invariance and the full-line Gaussian integral normalize a single source. -/
private theorem integral_kernel (hD : 0 < D) (ht : 0 < t) (a : ℝ) :
    (∫ s, kernel D a t s) = 1 := by
  simp only [kernel, sub_eq_add_neg]
  rw [integral_add_right_eq_self (fun s => TransientDiffusion.concentration 1 D s t)]
  exact TransientDiffusion.mass_conservation 1 hD ht

private theorem image_half_mass (hD : 0 < D) (ht : 0 < t) (H : ℝ) :
    (∫ z in Ioi 0, kernel D H t z + kernel D (-H) t z) = 1 := by
  have hi (a : ℝ) : Integrable (kernel D a t) := by
    by_contra hn
    simpa [integral_undef hn] using integral_kernel hD ht a
  have he (z : ℝ) : kernel D (-H) t z = kernel D H t (-z) := by
    simp only [kernel, TransientDiffusion.concentration, sub_neg_eq_add,
      show -z - H = -(z + H) by ring, neg_sq]
  rw [integral_add (hi H).integrableOn (hi (-H)).integrableOn]
  simp_rw [he]
  rw [integral_comp_neg_Ioi, neg_zero, add_comm,
    intervalIntegral.integral_Iic_add_Ioi (hi H).integrableOn (hi H).integrableOn,
    integral_kernel hD ht]

/-- Advective flux through each positive downwind plane equals the source emission rate. -/
theorem plane_flux (h : GaussianPlumeModel Q u Ky Kz) (hx : 0 < x) (H : ℝ) :
    u * (∫ z in Ici 0, ∫ y, reflectedPlume Q u Ky Kz H x y z) = Q := by
  simp_rw [crosswind_integral h hx]
  rw [integral_Ici_eq_integral_Ioi, integral_const_mul,
    image_half_mass h.vertical_diffusivity_pos (div_pos hx h.wind_pos)]
  field_simp [h.wind_pos.ne']

/-- Constant diffusivities give proportional horizontal and vertical spreads. -/
theorem spreads_proportional (hKy : 0 < Ky) (hKz : 0 < Kz) (u x : ℝ) :
    spread Kz u x = √(Kz / Ky) * spread Ky u x := by
  rw [spread, spread, ← Real.sqrt_mul (by positivity)]
  congr 1
  field_simp

/-- Downwind distance of the ground-centreline maximum for an elevated source. -/
def peakDistance (u Kz H : ℝ) : ℝ := H ^ 2 * u / (4 * Kz)

private theorem peak_pos (hu : 0 < u) (hz : 0 < Kz) (hH : 0 < H) :
    0 < peakDistance u Kz H := by unfold peakDistance; positivity

/-- The vertical spread equals the source height divided by `√2` precisely at the peak. -/
theorem peak_spread_iff (hu : 0 < u) (hz : 0 < Kz) (hH : 0 < H) (hx : 0 < x) :
    spread Kz u x = H / √2 ↔ x = peakDistance u Kz H := by
  rw [spread, ← Real.sqrt_sq hH.le, ← Real.sqrt_div (sq_nonneg H),
    Real.sqrt_inj (by positivity) (by positivity), Real.sqrt_sq hH.le, peakDistance]
  constructor <;> intro he <;> field_simp at he ⊢ <;> linarith

/-- Factoring out the constant amplitude exposes the dependence on downwind distance. -/
private theorem centreline_distance (h : GaussianPlumeModel Q u Ky Kz) (hx : 0 < x) (H : ℝ) :
    reflectedPlume Q u Ky Kz H x 0 0 =
      (Q / (π * u * √(2 * Ky / u) * √(2 * Kz / u))) / x *
        exp (-(peakDistance u Kz H / x)) := by
  rw [centreline_ground h hx]
  have hs : spread Kz u x ^ 2 = 2 * Kz * x / u := by
    unfold spread
    exact Real.sq_sqrt (div_nonneg (by
        have := h.vertical_diffusivity_pos; positivity) h.wind_pos.le)
  rw [hs, spread_sqrt_distance h.crosswind_diffusivity_pos h.wind_pos,
    spread_sqrt_distance h.vertical_diffusivity_pos h.wind_pos,
    show π * u * (√(2 * Ky / u) * √x) * (√(2 * Kz / u) * √x) =
      (π * u * √(2 * Ky / u) * √(2 * Kz / u)) * x by
        calc
          _ = (π * u * √(2 * Ky / u) * √(2 * Kz / u)) * (√x ^ 2) := by ring
          _ = _ := by rw [Real.sq_sqrt hx.le]]
  rw [div_mul_eq_div_div]
  congr 2
  unfold peakDistance
  field_simp [h.wind_pos.ne', h.vertical_diffusivity_pos.ne', hx.ne']
  ring

/-- Strict global maximality among all other positive downwind distances. -/
theorem unique_downwind_maximum (h : GaussianPlumeModel Q u Ky Kz) (hH : 0 < H)
    (hx : 0 < x) (hne : x ≠ peakDistance u Kz H) :
    reflectedPlume Q u Ky Kz H x 0 0 <
      reflectedPlume Q u Ky Kz H (peakDistance u Kz H) 0 0 := by
  let p := peakDistance u Kz H
  let A := Q / (π * u * √(2 * Ky / u) * √(2 * Kz / u))
  have hp : 0 < p := peak_pos h.wind_pos h.vertical_diffusivity_pos hH
  have hA : 0 < A := by
    obtain ⟨hQ, hu, hy, hz⟩ := h
    dsimp [A]
    positivity
  have hr : p / x - 1 ≠ 0 := by
    intro he
    exact hne (((div_eq_one_iff_eq hx.ne').mp (sub_eq_zero.mp he)).symm)
  have he : p / x * exp (-(p / x)) < exp (-1) := calc
    _ < exp (p / x - 1) * exp (-(p / x)) := by
      apply mul_lt_mul_of_pos_right _ (exp_pos _)
      linarith only [Real.add_one_lt_exp hr]
    _ = _ := by rw [← exp_add]; congr 1; ring
  rw [centreline_distance h hx, centreline_distance h hp]
  change A / x * exp (-(p / x)) < A / p * exp (-(p / p))
  rw [div_self hp.ne', show A / x = A / p * (p / x) by field_simp, mul_assoc]
  exact mul_lt_mul_of_pos_left he (div_pos hA hp)

/-- Unit emission, wind and diffusivities with height two give a peak at distance one. -/
theorem unit_parameter_witness :
    GaussianPlumeModel 1 1 1 1 ∧ peakDistance 1 1 2 = 1 ∧
      (∀ x : ℝ, 0 < x → x ≠ 1 → reflectedPlume 1 1 1 1 2 x 0 0 <
        reflectedPlume 1 1 1 1 2 1 0 0) ∧
      (∫ z in Ici 0, ∫ y, reflectedPlume 1 1 1 1 2 1 y z) = 1 := by
  have h : GaussianPlumeModel 1 1 1 1 := ⟨one_pos, one_pos, one_pos, one_pos⟩
  have hp : peakDistance 1 1 2 = 1 := by norm_num [peakDistance]
  refine ⟨h, hp, ?_, ?_⟩
  · intro x hx hne
    simpa only [hp] using unique_downwind_maximum h (by norm_num : (0 : ℝ) < 2) hx
      (by rwa [hp])
  · simpa only [one_mul] using plane_flux h one_pos 2

end
end FormalChem.EnvironmentalAndGeochemistry.GaussianPlume
