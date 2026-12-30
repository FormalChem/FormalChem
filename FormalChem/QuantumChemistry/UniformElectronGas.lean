module

public import FormalChem.QuantumChemistry.UniformElectronGas.DiracExchange

/-!
# Uniform electron gas and Dirac exchange

## Physical Scope

Atomic units, two equally populated spin states, and a neutralizing background
are used. The local density approximation retains exchange only. Correlation
energy and gradient corrections are outside the model. Density functions are
identified almost everywhere. Strict curvature concerns positive densities and
directions of finite second variation that are nonzero on a set of positive measure.

Negative exchange curvature gives strict concavity. The exact three-quarters
identity relates the per-particle exchange energy to the local exchange potential. Three quarters of
the classical self-energy of a uniformly charged unit sphere gives a different
coefficient.
- Quantities use the units and types declared by this module.
- Positivity and regularity hypotheses mark its admissible regime.
- Equations follow the stated coordinates and constitutive conventions.
- Results cover the finite or asymptotic regime in their hypotheses.
- Behavior outside those hypotheses is not inferred by these results.
-/

@[expose] public section

namespace FormalChem.QuantumChemistry.UniformElectronGas

noncomputable section

open MeasureTheory Set Filter CoordinateScaling
open VirialTheorem (Space)
open ThomasFermi (fermiMomentum gaussian kinetic potential)
open scoped Topology

/-- Strict concavity of the exchange energy density. -/
theorem energyDensity_strictConcave : StrictConcaveOn ℝ (Ici 0) energyDensity := by
  refine ⟨convex_Ici _, ?_⟩
  intro r hr s hs hne a b ha hb hab
  have h := (strictConvexOn_rpow (by norm_num : 1 < (4/3:ℝ))).2 hr hs hne ha hb hab
  dsimp [energyDensity] at *
  nlinarith only [mul_lt_mul_of_pos_left h exchangeCoefficient_pos]

/-- Strict convexity of the negative exchange density. -/
theorem neg_energyDensity_strictConvex : StrictConvexOn ℝ (Ici 0) (-energyDensity) :=
  energyDensity_strictConcave.neg

/-- The integrated strict Jensen inequality with its physical equality criterion. -/
theorem exchange_strictJensen {r s : Space → ℝ} (hr : ∀ᵐ x ∂volume, 0 ≤ r x)
    (hs : ∀ᵐ x ∂volume, 0 ≤ s x)
    (hir : Integrable (fun x => energyDensity (r x)))
    (his : Integrable (fun x => energyDensity (s x)))
    (hne : ¬ r =ᵐ[volume] s) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    (hm : Integrable (fun x => energyDensity (a * r x + b * s x))) :
    a * exchange r + b * exchange s < exchange (a • r + b • s) := by
  let f := fun x => a * energyDensity (r x) + b * energyDensity (s x)
  let g := fun x => energyDensity (a * r x + b * s x)
  have hi : Integrable f := (hir.const_mul a).add (his.const_mul b)
  have hle : f ≤ᵐ[volume] g := by
    filter_upwards [hr,hs] with x h₁ h₂
    exact energyDensity_strictConcave.concaveOn.2 h₁ h₂ ha.le hb.le hab
  have hlt : (∫ x, f x) < ∫ x, g x := by
    apply lt_of_le_of_ne (integral_mono_ae hi hm hle)
    intro he
    apply hne
    filter_upwards [(integral_eq_iff_of_ae_le hi hm hle).mp he, hr, hs] with x hx h₁ h₂
    by_contra hn
    exact (energyDensity_strictConcave.2 h₁ h₂ hn ha hb hab).ne hx
  simp only [f, integral_add (hir.const_mul a) (his.const_mul b), integral_const_mul] at hlt
  simp only [exchange_integral]
  exact hlt

private theorem mix_ae (r s : DensitySpace) (a b : ℝ) :
    ⇑(a • r + b • s) =ᵐ[volume] (fun x => a*r x + b*s x) := by
  filter_upwards [Lp.coeFn_add (a • r) (b • s), Lp.coeFn_smul a r,
    Lp.coeFn_smul b s] with x hx h₁ h₂
  simpa only [Pi.add_apply, h₁, h₂, Pi.smul_apply, smul_eq_mul] using hx

private theorem density_integrable (r : DensitySpace) (hr : r ∈ densityCone) :
    Integrable (fun x => energyDensity (r x)) := by
  have h := (Lp.memLp r).integrable_norm_rpow (by norm_num) (by simp)
  rw [ENNReal.toReal_ofReal (by norm_num)] at h
  apply (h.const_mul (-exchangeCoefficient)).congr
  filter_upwards [hr] with x hx
  simp [energyDensity, Real.norm_eq_abs, abs_of_nonneg hx]

/-- Strict concavity of exchange on the density cone. -/
theorem exchange_strictConcaveOn :
    StrictConcaveOn ℝ densityCone exchangeOnDensitySpace ∧
    StrictConvexOn ℝ densityCone (-exchangeOnDensitySpace) := by
  have hc : Convex ℝ densityCone := by
    intro r hr s hs a b ha hb _
    filter_upwards [hr, hs, mix_ae r s a b] with x h₁ h₂ hx
    rw [hx]
    exact add_nonneg (mul_nonneg ha h₁) (mul_nonneg hb h₂)
  have h : StrictConcaveOn ℝ densityCone exchangeOnDensitySpace := by
    refine ⟨hc, ?_⟩
    intro r hr s hs hn a b ha hb hab
    have he := mix_ae r s a b
    have hi := density_integrable _ (hc hr hs ha.le hb.le hab)
    have eqn : (fun x => energyDensity ((a • r + b • s : DensitySpace) x)) =ᵐ[volume]
        (fun x => energyDensity (a*r x + b*s x)) := he.mono fun _ hx => congrArg _ hx
    have hj := exchange_strictJensen hr hs (density_integrable r hr) (density_integrable s hs)
      (hn ∘ Lp.ext) ha hb hab (hi.congr eqn)
    change _ < exchange (a • r + b • s : DensitySpace)
    rw [exchange_integral, integral_congr_ae eqn]
    exact hj.trans_eq (exchange_integral _)
  exact ⟨h, h.neg⟩

/-- Negativity of the exchange second variation. -/
theorem secondVariation_neg {r d : Space → ℝ} (hr : ∀ᵐ x ∂volume, 0 < r x)
    (hd : ¬ d =ᵐ[volume] 0) (hi : Integrable (fun x => curvature (r x) * d x ^ 2)) :
    secondVariation r d < 0 := by
  let f := fun x => curvature (r x) * d x ^ 2
  have hle : f ≤ᵐ[volume] 0 := hr.mono fun x hx => mul_nonpos_of_nonpos_of_nonneg
    (curvature_neg hx).le (sq_nonneg (d x))
  apply lt_of_le_of_ne (integral_nonpos_of_ae hle)
  intro he
  apply hd
  have eqn := (integral_eq_iff_of_ae_le hi (integrable_zero Space ℝ volume) hle).mp
    (by simpa [f, secondVariation] using he)
  filter_upwards [eqn, hr] with x hx hpos
  change curvature (r x) * d x ^ 2 = 0 at hx
  simpa using (mul_eq_zero.mp hx).resolve_left (curvature_neg hpos).ne

/-- Linear scaling of exchange under density dilation. -/
theorem exchange_scale {a : ℝ} (ha : 0 < a) {r : Space → ℝ} (hr : 0 ≤ r) :
    exchange (scale a r) = a * exchange r := diracExchange_scale ha _ _ hr

/-- Scale dependence of the Thomas–Fermi–Dirac energy. -/
theorem tfd_scale {a : ℝ} (ha : 0 < a) (Z : ℝ) {r : Space → ℝ} (hr : 0 ≤ r) :
    tfdEnergy Z (scale a r) = a ^ 2 * kinetic r + a * (potential Z r + exchange r) := by
  simp only [tfdEnergy, ThomasFermi.kinetic_scale ha hr, ThomasFermi.potential_scale ha,
    exchange_scale ha hr, mul_add]

/-- Virial relation including Dirac exchange. -/
theorem tfd_virial (Z : ℝ) {r : Space → ℝ} (hr : 0 ≤ r)
    (h : HasDerivAt (fun a => tfdEnergy Z (scale a r)) 0 1) :
    2 * kinetic r + potential Z r + exchange r = 0 ∧ tfdEnergy Z r = -kinetic r := by
  have hd := (((hasDerivAt_id (1:ℝ)).pow 2).mul_const (kinetic r)).add
    ((hasDerivAt_id (1:ℝ)).mul_const (potential Z r + exchange r))
  have he := hd.unique (h.congr_of_eventuallyEq (by
    filter_upwards [lt_mem_nhds (show (0:ℝ) < 1 from one_pos)] with a ha
    exact (tfd_scale ha Z hr).symm))
  simp at he
  unfold tfdEnergy
  constructor <;> linarith

/-- A constrained minimum is stationary along the mass-preserving dilation. -/
theorem tfd_minimizer_virial {A : Set (Space → ℝ)} {Z : ℝ} {r : Space → ℝ}
    (hr : 0 ≤ r) (hA : ∀ a > 0, scale a r ∈ A)
    (hm : IsMinOn (tfdEnergy Z) {s ∈ A | (∫ x, s x) = ∫ x, r x} r) :
    2 * kinetic r + potential Z r + exchange r = 0 ∧ tfdEnergy Z r = -kinetic r := by
  have hl : IsLocalMin (fun a => tfdEnergy Z (scale a r)) 1 := by
    filter_upwards [lt_mem_nhds (show (0:ℝ) < 1 from one_pos)] with a ha
    simpa only [scale_one] using isMinOn_iff.mp hm _ ⟨hA a ha, scale_mass ha r⟩
  have hd := (((hasDerivAt_id (1:ℝ)).pow 2).mul_const (kinetic r)).add
    ((hasDerivAt_id (1:ℝ)).mul_const (potential Z r + exchange r))
  have h := hd.congr_of_eventuallyEq (f₁ := fun a => tfdEnergy Z (scale a r)) (by
    filter_upwards [lt_mem_nhds (show (0:ℝ) < 1 from one_pos)] with a ha
    exact tfd_scale ha Z hr)
  exact tfd_virial Z hr ((hl.hasDerivAt_eq_zero h) ▸ h)

/-- Exchange energy of a Gaussian density. -/
theorem gaussian_exchange : exchange (gaussian 1) =
    -exchangeCoefficient * (3 * Real.pi / 4) ^ (3/2:ℝ) := by
  have eqn (x : Space) : gaussian 1 x ^ (4/3:ℝ) = gaussian (4/3) x := by
    rw [gaussian, ← Real.exp_mul, gaussian]
    congr 1
    ring
  simp only [exchange, diracExchange, eqn, ThomasFermi.gaussian_mass (by norm_num : (0:ℝ)<4/3)]
  congr 2
  ring

/-- Optimal Gaussian scale for the Thomas–Fermi–Dirac energy. -/
theorem gaussian_tfd_minimum :
    let r := gaussian 1
    let Z := (Real.pi / 2) ^ (3/2 : ℝ) + 1
    let V := potential Z r + exchange r
    let a := -V / (2 * kinetic r)
    0 < a ∧ IsMinOn (fun b => tfdEnergy Z (scale b r)) (Ioi 0) a ∧
      tfdEnergy Z (scale a r) = -(V ^ 2) / (4 * kinetic r) := by
  dsimp only
  have ht : 0 < kinetic (gaussian 1) := by
    rw [ThomasFermi.gaussian_kinetic]
    exact mul_pos ThomasFermi.kineticCoefficient_pos (by positivity)
  have hv : potential ((Real.pi / 2) ^ (3/2:ℝ) + 1) (gaussian 1) + exchange (gaussian 1) < 0 := by
    rw [ThomasFermi.gaussian_trial.2.2.2.1, gaussian_exchange]
    exact add_neg (neg_neg_of_pos (by positivity))
      (mul_neg_of_neg_of_pos (neg_neg_of_pos exchangeCoefficient_pos) (by positivity))
  obtain ⟨ha, hm, _, _, he, _⟩ := VirialTheorem.coulomb_scaling_minimum ht hv
  have eqn (a : ℝ) (ha : 0 < a) : tfdEnergy ((Real.pi / 2) ^ (3/2:ℝ) + 1)
      (scale a (gaussian 1)) = VirialTheorem.scaledEnergy (-1) (kinetic (gaussian 1))
      (potential ((Real.pi / 2) ^ (3/2:ℝ) + 1) (gaussian 1) + exchange (gaussian 1)) a := by
    rw [tfd_scale ha _ (show 0 ≤ gaussian 1 from fun x => (Real.exp_pos _).le)]
    simp [VirialTheorem.scaledEnergy]
  exact ⟨ha, isMinOn_iff.mpr (fun b hb => (eqn _ ha).trans_le
    ((isMinOn_iff.mp hm b hb).trans_eq (eqn b hb).symm)), (eqn _ ha).trans he⟩

/-- Differentiation under the integral along a positive density line. Two
integrable bounds control the first and second pointwise derivatives on an
open interval about zero. -/
theorem exchange_second_derivative {r d : Space → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hr : AEMeasurable r volume) (hd : AEMeasurable d volume)
    (hp : ∀ᵐ x ∂volume, ∀ t ∈ Ioo (-ε) ε, 0 < r x + t * d x)
    (hi : ∀ t ∈ Ioo (-ε) ε, Integrable (fun x => energyDensity (r x + t * d x)))
    {B C : Space → ℝ} (hB : Integrable B) (hC : Integrable C)
    (hb : ∀ᵐ x ∂volume, ∀ t ∈ Ioo (-ε) ε, ‖exchangePotential (r x + t * d x) * d x‖ ≤ B x)
    (hc : ∀ᵐ x ∂volume, ∀ t ∈ Ioo (-ε) ε, ‖curvature (r x + t * d x) * d x ^ 2‖ ≤ C x)
    (hne : ¬ d =ᵐ[volume] 0) :
    HasDerivAt (deriv (fun t => exchange (ThomasFermi.line r d t))) (secondVariation r d) 0 ∧
      secondVariation r d < 0 := by
  let F := fun (t : ℝ) (x : Space) => energyDensity (r x + t*d x)
  let G := fun (t : ℝ) (x : Space) => exchangePotential (r x + t*d x) * d x
  let H := fun (t : ℝ) (x : Space) => curvature (r x + t*d x) * d x^2
  have hm (t : ℝ) : AEMeasurable (fun x => r x + t * d x) volume := hr.add (hd.const_mul _)
  have mg (t : ℝ) : AEStronglyMeasurable (G t) volume :=
    (((hm t).pow_const _).const_mul _ |>.mul hd).aestronglyMeasurable
  have mh (t : ℝ) : AEStronglyMeasurable (H t) volume :=
    (((hm t).pow_const _).const_mul _ |>.mul (hd.pow_const (2:ℕ))).aestronglyMeasurable
  have first (t : ℝ) (ht : t ∈ Ioo (-ε) ε) : Integrable (G t) ∧
      HasDerivAt (fun b => exchange (ThomasFermi.line r d b)) (∫ x, G t x) t := by
    obtain ⟨ig,hg⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := G)
      (Ioo_mem_nhds ht.1 ht.2) (Filter.Eventually.mono (Ioo_mem_nhds ht.1 ht.2) fun b h =>
        (hi b h).aestronglyMeasurable)
      (hi t ht) (mg t) hb hB (.of_forall fun x b _ => by
        apply ((energyDensity_derivative _).comp b
          (((hasDerivAt_id b).mul_const (d x)).const_add (r x))).congr_deriv
        simp [G])
    exact ⟨ig, hg.congr_of_eventuallyEq (.of_forall fun b => exchange_integral _)⟩
  have hz : (0:ℝ) ∈ Ioo (-ε) ε := ⟨neg_lt_zero.mpr hε, hε⟩
  obtain ⟨ih,hh⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := G) (F' := H)
    (Ioo_mem_nhds hz.1 hz.2) (.of_forall mg) (first 0 hz).1 (mh 0) hc hC
    (hp.mono fun x hx b h => by
      apply (((exchangePotential_derivative (hx b h)).comp b
        (((hasDerivAt_id b).mul_const (d x)).const_add (r x))).mul_const (d x)).congr_deriv
      simp [H]; ring)
  simp only [H, zero_mul, add_zero] at hh ih
  refine ⟨hh.congr_of_eventuallyEq ?_, secondVariation_neg ?_ hne ih⟩
  · filter_upwards [Ioo_mem_nhds hz.1 hz.2] with t ht
    exact (first t ht).2.deriv
  · filter_upwards [hp] with x hx
    simpa using hx 0 hz

/-- Exchange second variation at a Gaussian. -/
theorem gaussian_secondVariation :
    secondVariation (gaussian 1) (gaussian 1) =
      -(4/9:ℝ) * exchangeCoefficient * (3*Real.pi/4) ^ (3/2:ℝ) ∧
    secondVariation (gaussian 1) (gaussian 1) < 0 := by
  have eqn (x : Space) : curvature (gaussian 1 x) * gaussian 1 x ^ 2 =
      (4/9:ℝ) * energyDensity (gaussian 1 x) := by
    have hx : 0 < gaussian 1 x := Real.exp_pos _
    unfold curvature energyDensity exchangeCoefficient
    rw [mul_assoc (-(1/3:ℝ) * _), ← Real.rpow_natCast (gaussian 1 x) 2,
      ← Real.rpow_add hx]
    norm_num
    ring
  have he : secondVariation (gaussian 1) (gaussian 1) = (4/9:ℝ)*exchange (gaussian 1) := by
    simp only [secondVariation, eqn, integral_const_mul, exchange_integral]
  rw [he, gaussian_exchange]
  constructor
  · ring
  · have h := exchangeCoefficient_pos
    exact mul_neg_of_pos_of_neg (by norm_num) (mul_neg_of_neg_of_pos (by linarith) (by positivity))

/-- Actual second directional derivative at the Gaussian along its amplitude. -/
theorem gaussian_exchange_second_derivative :
    let r := gaussian 1
    HasDerivAt (deriv (fun t => exchange (ThomasFermi.line r r t))) (secondVariation r r) 0 := by
  let r := gaussian 1
  let E := fun t : ℝ => exchange (ThomasFermi.line r r t)
  have curve (t : ℝ) (ht : -1 < t) : E t = (1+t) ^ (4/3:ℝ) * exchange r := by
    have eqn (x : Space) : (ThomasFermi.line r r t x) ^ (4/3:ℝ) =
        (1+t) ^ (4/3:ℝ) * r x ^ (4/3:ℝ) := by
      rw [ThomasFermi.line, ← Real.mul_rpow (by linarith : 0 ≤ 1+t)
        (show 0 ≤ r x from (Real.exp_pos _).le)]
      congr 1
      ring
    simp only [E, exchange, diracExchange, eqn, integral_const_mul]
    ring
  have first (t : ℝ) (ht : -1 < t) : deriv E t = (4/3:ℝ) * (1+t) ^ (1/3:ℝ) * exchange r := by
    have hd := ((((hasDerivAt_id t).const_add 1).rpow_const (Or.inr (by norm_num :
      1 ≤ (4/3:ℝ)))).mul_const
      (exchange r)).congr_of_eventuallyEq ((lt_mem_nhds ht).mono curve)
    rw [hd.deriv]
    norm_num
  have hd := (((((hasDerivAt_id (0:ℝ)).const_add 1).rpow_const
    (p := (1/3:ℝ)) (Or.inl (by norm_num))).const_mul (4/3:ℝ)).mul_const (exchange r))
  have de := hd.congr_of_eventuallyEq ((lt_mem_nhds (by norm_num : (-1:ℝ)<0)).mono first)
  apply de.congr_deriv
  dsimp [r]
  rw [gaussian_secondVariation.1, gaussian_exchange]
  norm_num
  ring

end
end FormalChem.QuantumChemistry.UniformElectronGas
