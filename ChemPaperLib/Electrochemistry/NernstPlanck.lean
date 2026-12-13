import ChemPaperLib.Foundations.Premises
import ChemPaperLib.Electrochemistry.ElectrochemicalPotential
import ChemPaperLib.ChemicalEngineering.FickDiffusion

/-!
# Dilute isothermal ion transport in one dimension

The electric driving variable is the potential slope (the negative electric field).
The Einstein relation fixes the diffusivity. Current is charge times molar flux,
with positive flux directed from the left face to the right face.

## ModelAssumptions

- **Dimensions and positivity**: Inherited from `ThermalState` and `FaradayConstant`: temperature `T` (`K`, `T_pos : 0 < T`, alias `ModelAssumptions.temperature_pos`), molar gas constant `R` (`J·mol⁻¹·K⁻¹`, `R_pos : 0 < R`, alias `ModelAssumptions.gas_pos`), and Faraday constant `F` (`C·mol⁻¹`, `F_pos : 0 < F`, alias `ModelAssumptions.faraday_pos`). Local fields: ionic charge number `z` (dimensionless, `charged : z ≠ 0`) and molar mechanical mobility `u` (`mol·m²·J⁻¹·s⁻¹`, `mobility_pos : 0 < u`), which determine `diffusivity M = M.u * (M.R * M.T)` (`m²·s⁻¹`) and `chargeFactor M = M.z * M.F / (M.R * M.T)` (`V⁻¹`).
- **Model choices**: One-dimensional dilute isothermal ion transport combining Fick diffusion, electromigration, and advection (`flux D k c g p v = -D * g - k * D * c * p + c * v`) with constant mobility/diffusivity, ideal-solution chemical potential `R * T * Real.log (c x)` (`idealPotential`, `flux_from_potential`), and the Nernst–Einstein relation (`diffusivity`). Concentrated-solution Stefan–Maxwell friction, activity-coefficient gradients, and variable permittivity are excluded; `ghk_flux` further assumes a constant potential slope `p` in stagnant fluid, and `zero_field_slab` / `limiting_current` import steady zero-field Fick diffusion (`FickDiffusion.ModelAssumptions`).
- **Validity window**: Controlled by the dimensionless electrostatic-to-thermal drop `k * p * L = z * F * (p * L) / (R * T)` (nonzero in `ghk_flux` so `Real.exp (k * p * L) ≠ 1`), the stagnant zero-flux equilibrium regime (`equilibrium_slope`, `equilibrium_boltzmann`, `equilibrium_nernst` for `c x > 0`), and the electroneutral/uniform-composition conduction regimes (`electroneutral_current`, `uniform_current`, `binary_salt_flux_of_zero_current`).
- **Failure modes**: Violating `mobility_pos` (`u = 0`) makes `diffusivity M = 0` and breaks `equilibrium_slope`, `equilibrium_boltzmann`, and `equilibrium_nernst`; violating `charged` (`z = 0`) breaks `equilibrium_nernst` (collapsing division by `z * F` via Lean's `x / 0 = 0`) and `binary_salt_flux_of_zero_current`; allowing `c x ≤ 0` removes `hpos` from `idealPotential_gradient`, `flux_from_potential`, `equilibrium_boltzmann`, and `equilibrium_nernst`; taking `k * p = 0` or `L ≤ 0` breaks `ghk_flux` (removable `0 / 0` limit); and vanishing total conductivity weight (`∑ i, weight = 0`) breaks `transportNumbers_sum`, `partialConductivity_eq_transportNumber_mul`, and `migrationCurrent_eq_transportNumber_mul` (while `totalMigrationCurrent = 0` breaks `migrationCurrent_fraction` and `uniform_current_fraction`). Outside `ModelAssumptions`, `migrationCurrent_eq`, `totalMigrationCurrent_eq`, and `binary_conductivity` hold unconditionally; `electroneutral_current` and `uniform_current` require only `∑ i, z i * c i = 0`; `transportNumber_nonneg` requires only `0 ≤ D i` and `0 ≤ c i`; `transportNumbers_sum`, `partialConductivity_eq_transportNumber_mul`, and `migrationCurrent_eq_transportNumber_mul` require only `∑ j, weight ≠ 0`; `totalMigrationCurrent_ne_zero_iff` requires only `0 ≤ conductivity`; `migrationCurrent_fraction` requires only `totalMigrationCurrent ≠ 0` (`uniform_current_fraction` adds electroneutrality); `binary_salt_flux` requires only `0 < a`, `0 < b`, and equal ionic fluxes; `ghk_flux` requires only `0 < L`, `k * p ≠ 0`, continuity, and constant stagnant flux; `zero_field_slab` requires `FickDiffusion.ModelAssumptions` and `x ∈ Set.Icc 0 L`; and `limiting_current` additionally requires `0 < q` and `0 ≤ b`.
- **Prerequisite structure**: `ModelAssumptions` (4 local fields; `extends ThermalState, FaradayConstant`).
-/

namespace ChemPaperLib.Electrochemistry.NernstPlanck

open ChemPaperLib.Foundations.Premises

open ElectrochemicalPotential
open ChemPaperLib.ChemicalEngineering
open scoped BigOperators

noncomputable section

structure ModelAssumptions extends ThermalState, FaradayConstant where
  z : ℝ
  u : ℝ
  charged : z ≠ 0
  mobility_pos : 0 < u

/-- Compatibility migration alias for `ThermalState.R_pos`. -/
theorem ModelAssumptions.gas_pos (self : ModelAssumptions) : 0 < self.R := self.R_pos

/-- Compatibility migration alias for `ThermalState.T_pos`. -/
theorem ModelAssumptions.temperature_pos (self : ModelAssumptions) : 0 < self.T := self.T_pos

/-- Compatibility migration alias for `FaradayConstant.F_pos`. -/
theorem ModelAssumptions.faraday_pos (self : ModelAssumptions) : 0 < self.F := self.F_pos

theorem model_nonempty : Nonempty ModelAssumptions :=
  ⟨{ R := 1, T := 1, F := 1, z := 1, u := 1, R_pos := one_pos, T_pos := one_pos,
     F_pos := one_pos, charged := one_ne_zero, mobility_pos := one_pos }⟩

variable (M : ModelAssumptions)

def diffusivity := M.u * (M.R * M.T)
def chargeFactor := M.z * M.F / (M.R * M.T)

def flux (D k c g p v : ℝ) := -D * g - k * D * c * p + c * v

def idealPotential (c phi : ℝ → ℝ) :=
  electrochemFun (fun x => M.R * M.T * Real.log (c x)) phi M.z M.F

theorem idealPotential_gradient {c phi : ℝ → ℝ} {x g p : ℝ}
    (hc : HasDerivAt c g x) (hp : HasDerivAt phi p x) (hpos : 0 < c x) :
    HasDerivAt (idealPotential M c phi)
      (M.R * M.T * (g / c x) + M.z * M.F * p) x :=
  electrochemFun_hasDerivAt ((hc.log hpos.ne').const_mul _) hp _ _

theorem flux_from_potential {c phi : ℝ → ℝ} {x g p : ℝ} (v : ℝ)
    (hc : HasDerivAt c g x) (hp : HasDerivAt phi p x) (hpos : 0 < c x) :
    -M.u * c x * deriv (idealPotential M c phi) x + c x * v =
      flux (diffusivity M) (chargeFactor M) (c x) g p v := by
  rw [(idealPotential_gradient M hc hp hpos).deriv]
  unfold flux diffusivity chargeFactor
  field_simp [M.gas_pos.ne', M.temperature_pos.ne', hpos.ne']
  ring

theorem stagnant_flux (c g p : ℝ) :
    flux (diffusivity M) (chargeFactor M) c g p 0 =
      -(diffusivity M) * g - M.z * M.F / (M.R * M.T) * diffusivity M * c * p := by
  simp [flux, chargeFactor]

/-- Zero convective velocity and zero net flux force the local Boltzmann slope. -/
theorem equilibrium_slope {c g p : ℝ}
    (h : flux (diffusivity M) (chargeFactor M) c g p 0 = 0) :
    g = -(chargeFactor M) * c * p := by
  have hd : 0 < diffusivity M := mul_pos M.mobility_pos (mul_pos M.gas_pos M.temperature_pos)
  apply mul_left_cancel₀ hd.ne'
  unfold flux at h
  linear_combination -h

private theorem equilibrium_potential {c phi : ℝ → ℝ} (hc : Differentiable ℝ c)
    (hp : Differentiable ℝ phi) (hpos : ∀ x, 0 < c x)
    (h : ∀ x, flux (diffusivity M) (chargeFactor M) (c x) (deriv c x) (deriv phi x) 0 = 0)
    (x : ℝ) : idealPotential M c phi x = idealPotential M c phi 0 := by
  have hd t := idealPotential_gradient M (hc t).hasDerivAt (hp t).hasDerivAt (hpos t)
  apply is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) _ x 0
  intro t
  have he := flux_from_potential M 0 (hc t).hasDerivAt (hp t).hasDerivAt (hpos t)
  rw [h t, mul_zero, add_zero] at he
  exact (mul_eq_zero.mp he).resolve_left (mul_ne_zero (neg_ne_zero.mpr M.mobility_pos.ne')
    (hpos t).ne')

variable {c phi : ℝ → ℝ} (hc : Differentiable ℝ c) (hp : Differentiable ℝ phi)
  (hpos : ∀ x, 0 < c x)
  (heq : ∀ x, flux (diffusivity M) (chargeFactor M) (c x) (deriv c x) (deriv phi x) 0 = 0)

include hc hp hpos heq in
theorem equilibrium_boltzmann (x : ℝ) :
    c x = c 0 * Real.exp (-(chargeFactor M) * (phi x - phi 0)) := by
  have h := equilibrium_potential M hc hp hpos heq x
  unfold idealPotential electrochemFun at h
  have hd := donnan_equilibrium_composition M.gas_pos M.temperature_pos (hpos 0) (hpos x)
    (show M.z*M.F*phi 0 + M.R*M.T*Real.log (c 0) =
      M.z*M.F*phi x + M.R*M.T*Real.log (c x) by linarith only [h])
  unfold donnanConcentration donnanRatio at hd
  rw [hd]
  unfold chargeFactor
  congr 2
  ring

include hc hp hpos heq in
theorem equilibrium_nernst (x : ℝ) :
    phi x - phi 0 = M.R * M.T * Real.log (c 0 / c x) / (M.z * M.F) := by
  have h := equilibrium_potential M hc hp hpos heq x
  unfold idealPotential electrochemFun at h
  rw [Real.log_div (hpos 0).ne' (hpos x).ne', eq_div_iff (mul_ne_zero M.charged M.faraday_pos.ne')]
  linear_combination h

/-- For constant potential slope p the reduced slope is b = z F p / (R T). -/
theorem ghk_flux {D k p J L : ℝ} {s : ℝ → ℝ} (hL : 0 < L)
    (hb : k * p ≠ 0) (hs : ContinuousOn s (Set.Icc 0 L))
    (h : ∀ x ∈ Set.Ioo 0 L, ∃ g, HasDerivAt s g x ∧ flux D k (s x) g p 0 = J) :
    J = D * (k*p) * (s 0 - s L * Real.exp (k*p*L)) / (Real.exp (k*p*L) - 1) := by
  let b := k*p
  let f := fun x => (D*b*s x + J) * Real.exp (b*x)
  have hd x (hx : x ∈ Set.Ioo 0 L) : HasDerivAt f 0 x := by
    obtain ⟨g, hg, hj⟩ := h x hx
    have hx' := (((hg.const_mul (D*b)).add_const J).mul
      (((hasDerivAt_id x).const_mul b).exp))
    apply hx'.congr_deriv
    dsimp [b]
    unfold flux at hj
    linear_combination -(k*p*Real.exp (k*p*x)) * hj
  have hcont : ContinuousOn f (Set.Icc 0 L) :=
    ((hs.const_mul _).add continuousOn_const).mul
      ((continuous_const.mul continuous_id).rexp.continuousOn)
  obtain ⟨t, _, ht⟩ := exists_hasDerivAt_eq_slope f (fun _ => 0) hL hcont hd
  have hn : Real.exp (k*p*L) ≠ 1 := by
    intro he
    apply mul_ne_zero hb hL.ne'
    simpa using congrArg Real.log he
  rw [eq_div_iff (sub_ne_zero.mpr hn)]
  have he := (eq_div_iff (sub_ne_zero.mpr hL.ne')).mp ht
  simp [f, b] at he
  linear_combination -he

variable {ι : Type*} [Fintype ι]

def weight (z D c : ℝ) := z^2 * D * c

def transportNumber (z D c : ι → ℝ) (i : ι) :=
  weight (z i) (D i) (c i) / ∑ j, weight (z j) (D j) (c j)

theorem transportNumbers_sum (z D c : ι → ℝ) (h : ∑ i, weight (z i) (D i) (c i) ≠ 0) :
    ∑ i, transportNumber z D c i = 1 := by
  simp only [transportNumber, ← Finset.sum_div, div_self h]

theorem transportNumber_nonneg (z D c : ι → ℝ) (hD : ∀ i, 0 ≤ D i)
    (hc' : ∀ i, 0 ≤ c i) (i : ι) : 0 ≤ transportNumber z D c i := by
  have hw j : 0 ≤ weight (z j) (D j) (c j) :=
    mul_nonneg (mul_nonneg (sq_nonneg _) (hD j)) (hc' j)
  exact div_nonneg (hw i) (Finset.sum_nonneg fun j _ => hw j)

def conductivity (F R T : ℝ) (z D c : ι → ℝ) :=
  F^2 / (R*T) * ∑ i, weight (z i) (D i) (c i)

/-- The migration term of the Nernst–Planck flux, isolated at zero concentration
slope and zero fluid velocity. -/
def migrationFlux (F R T z D c p : ℝ) := flux D (z*F/(R*T)) c 0 p 0

def migrationCurrent (F R T z D c p : ℝ) := z * F * migrationFlux F R T z D c p

def partialConductivity (F R T z D c : ℝ) := F^2 / (R*T) * weight z D c

def totalMigrationCurrent (F R T : ℝ) (z D c : ι → ℝ) (p : ℝ) :=
  ∑ i, migrationCurrent F R T (z i) (D i) (c i) p

theorem migrationCurrent_eq (F R T z D c p : ℝ) :
    migrationCurrent F R T z D c p = -partialConductivity F R T z D c * p := by
  unfold migrationCurrent migrationFlux flux partialConductivity weight
  ring

theorem totalMigrationCurrent_eq (F R T : ℝ) (z D c : ι → ℝ) (p : ℝ) :
    totalMigrationCurrent F R T z D c p = -conductivity F R T z D c * p := by
  simp [totalMigrationCurrent, migrationCurrent_eq, partialConductivity, conductivity,
    ← Finset.sum_mul, ← Finset.mul_sum]

theorem partialConductivity_eq_transportNumber_mul (F R T : ℝ) (z D c : ι → ℝ) (i : ι)
    (h : ∑ j, weight (z j) (D j) (c j) ≠ 0) :
    partialConductivity F R T (z i) (D i) (c i) =
      transportNumber z D c i * conductivity F R T z D c := by
  unfold partialConductivity transportNumber conductivity
  field_simp [h]

theorem migrationCurrent_eq_transportNumber_mul (F R T : ℝ) (z D c : ι → ℝ) (i : ι) (p : ℝ)
    (h : ∑ j, weight (z j) (D j) (c j) ≠ 0) :
    migrationCurrent F R T (z i) (D i) (c i) p =
      transportNumber z D c i * totalMigrationCurrent F R T z D c p := by
  rw [migrationCurrent_eq, partialConductivity_eq_transportNumber_mul F R T z D c i h,
    totalMigrationCurrent_eq]
  ring

theorem totalMigrationCurrent_ne_zero_iff (F R T : ℝ) (z D c : ι → ℝ) (p : ℝ)
    (hκ : 0 ≤ conductivity F R T z D c) :
    totalMigrationCurrent F R T z D c p ≠ 0 ↔ 0 < conductivity F R T z D c ∧ p ≠ 0 := by
  rw [totalMigrationCurrent_eq, mul_ne_zero_iff, neg_ne_zero, hκ.lt_iff_ne']

theorem migrationCurrent_fraction (F R T : ℝ) (z D c : ι → ℝ) (i : ι) (p : ℝ)
    (hI : totalMigrationCurrent F R T z D c p ≠ 0) :
    migrationCurrent F R T (z i) (D i) (c i) p / totalMigrationCurrent F R T z D c p =
      transportNumber z D c i := by
  apply (div_eq_iff hI).2
  apply migrationCurrent_eq_transportNumber_mul
  intro hw
  exact hI (by simp [totalMigrationCurrent_eq, conductivity, hw])

/-- Electroneutrality cancels the convective current even for nonuniform composition. -/
theorem electroneutral_current (z D c g : ι → ℝ) (F R T p v : ℝ)
    (hn : ∑ i, z i * c i = 0) :
    ∑ i, F*z i * flux (D i) (z i*F/(R*T)) (c i) (g i) p v =
      -(∑ i, F*z i*D i*g i) - conductivity F R T z D c * p := by
  calc
    _ = ∑ i, (-(F*z i*D i*g i) - F^2/(R*T)*weight (z i) (D i) (c i)*p
        + F*(z i*c i)*v) := Finset.sum_congr rfl fun i _ => by unfold flux weight; ring
    _ = _ := by simp [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
                        ← Finset.mul_sum, hn, conductivity]

theorem uniform_current (z D c : ι → ℝ) (F R T p v : ℝ)
    (hn : ∑ i, z i * c i = 0) :
    ∑ i, F*z i * flux (D i) (z i*F/(R*T)) (c i) 0 p v =
      -conductivity F R T z D c * p := by
  simpa using electroneutral_current z D c (fun _ => 0) F R T p v hn

/-- In a uniform electroneutral mixture the full current is the migration current,
so the transport number is also the species' migration share of the full current. -/
theorem uniform_current_fraction (z D c : ι → ℝ) (F R T p v : ℝ) (i : ι)
    (hn : ∑ j, z j * c j = 0) (hI : totalMigrationCurrent F R T z D c p ≠ 0) :
    migrationCurrent F R T (z i) (D i) (c i) p /
      (∑ j, F*z j * flux (D j) (z j*F/(R*T)) (c j) 0 p v) = transportNumber z D c i := by
  rw [uniform_current z D c F R T p v hn, ← totalMigrationCurrent_eq]
  exact migrationCurrent_fraction F R T z D c i p hI

theorem binary_conductivity (F R T z a b s : ℝ) :
    conductivity F R T (fun i : Bool => if i then z else -z)
      (fun i => if i then a else b) (fun _ => s) = z^2*F^2*(a+b)*s/(R*T) := by
  simp [conductivity, weight]
  ring

/-- Equal opposite valences: zero electric current imposes equal ionic fluxes.
Eliminating the common migration force gives the harmonic salt diffusivity. -/
theorem binary_salt_flux {a b k s g p : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : flux a k s g p 0 = flux b (-k) s g p 0) :
    flux a k s g p 0 = -(2*a*b/(a+b))*g := by
  field_simp [(add_pos ha hb).ne']
  unfold flux at *
  linear_combination a * h

/-- For opposite valences and stagnant fluid, local electroneutrality equates the
concentrations and their slopes. Zero current then forces both fluxes to equal
the salt flux for any potential slope compatible with that current. -/
theorem binary_salt_flux_of_zero_current {a b x gPlus gMinus p : ℝ}
    {cPlus cMinus : ℝ → ℝ} (ha : 0 < a) (hb : 0 < b)
    (hp' : HasDerivAt cPlus gPlus x) (hm : HasDerivAt cMinus gMinus x)
    (hn : ∀ᶠ y in nhds x, M.z * cPlus y + (-M.z) * cMinus y = 0)
    (hI : M.z * M.F * flux a (chargeFactor M) (cPlus x) gPlus p 0 +
      (-M.z) * M.F * flux b (-(chargeFactor M)) (cMinus x) gMinus p 0 = 0) :
    let JPlus := flux a (chargeFactor M) (cPlus x) gPlus p 0
    let JMinus := flux b (-(chargeFactor M)) (cMinus x) gMinus p 0
    cPlus x = cMinus x ∧ gPlus = gMinus ∧ JPlus = JMinus ∧ JMinus = -(2*a*b/(a+b))*gPlus := by
  have hcLocal : Filter.EventuallyEq (nhds x) cPlus cMinus := by
    filter_upwards [hn] with y hy
    apply mul_left_cancel₀ M.charged
    linear_combination hy
  have hcAt := hcLocal.eq_of_nhds
  have hg := hp'.unique (hm.congr_of_eventuallyEq hcLocal)
  have hflux : flux a (chargeFactor M) (cPlus x) gPlus p 0 =
      flux b (-(chargeFactor M)) (cMinus x) gMinus p 0 := by
    apply mul_left_cancel₀ (mul_ne_zero M.charged M.faraday_pos.ne')
    linear_combination hI
  refine ⟨hcAt, hg, hflux, hflux.symm.trans ?_⟩
  apply binary_salt_flux ha hb
  simpa only [hcAt, hg] using hflux

theorem zero_field_slab {D L a b : ℝ} {s J : ℝ → ℝ}
    (h : FickDiffusion.ModelAssumptions D L a b s J) {x : ℝ} (hx : x ∈ Set.Icc 0 L) :
    J x = D*(a-b)/L := FickDiffusion.steadyFlux_eq h hx

/-- Positive charge equivalent q; equality occurs exactly at surface depletion. -/
theorem limiting_current {D L a b q : ℝ} {s J : ℝ → ℝ}
    (h : FickDiffusion.ModelAssumptions D L a b s J) (hq : 0 < q) (hb : 0 ≤ b)
    {x : ℝ} (hx : x ∈ Set.Icc 0 L) :
    q * J x ≤ q * (D*a/L) ∧ (q * J x = q * (D*a/L) ↔ b = 0) := by
  rw [zero_field_slab h hx]
  have hd := h.diffusivity_pos
  have hl := h.thickness_pos
  constructor
  · gcongr
    linarith
  · simp [hq.ne', hd.ne', hl.ne', mul_sub]

end
end ChemPaperLib.Electrochemistry.NernstPlanck
