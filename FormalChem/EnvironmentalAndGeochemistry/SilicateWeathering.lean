module

public import FormalChem.EnvironmentalAndGeochemistry.MineralDissolution
public import Chemlib.EnvironmentalAndGeochemistry.RadiativeForcing
public import Chemlib.Kinetics.FirstOrderRateLaws
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Silicate weathering thermostat

Walker, Hays and Kasting (1981), JGR 86, 9776–9782. The global flux is the
undersaturated mineral dissolution rate times runoff and a direct CO₂ factor.
The general temperature derivative only needs a positive increasing runoff
law with positive derivative. For the full equilibrium family we use exponential
runoff anchored at a fixed temperature. Its unbounded growth matters when the
direct CO₂ exponent is zero. The logarithmic climate law gives a positive lower
pressure cutoff at zero absolute temperature. The runoff anchor is independent
of the climate reference temperature that represents solar heating.

The steady-state equation reduces to a quadratic in positive temperature.
A physical forward trajectory exists from each physical initial pressure. The squared
displacement from equilibrium decreases outside
equilibrium and forces convergence of both pressure and temperature.

## Physical Scope
- Quantities use the units and types declared by this module.
- Positivity and regularity hypotheses mark its admissible regime.
- Equations follow the stated coordinates and constitutive conventions.
- Results cover the finite or asymptotic regime in their hypotheses.
- Behavior outside those hypotheses is not inferred by these results.
-/

@[expose] public section

namespace FormalChem.EnvironmentalAndGeochemistry.SilicateWeathering

noncomputable section

open Set Filter Topology
open Chemlib.Kinetics.ArrheniusLaw

/-- The fixed saturation ratio sets the effective amplitude of mineral dissolution. -/
structure Model where
  /-- Arrhenius prefactor before saturation correction. -/
  amplitude : ℝ
  /-- Activation energy of dissolution. -/
  energy : ℝ
  /-- Molar gas constant. -/
  gas : ℝ
  /-- Mineral saturation ratio. -/
  saturation : ℝ
  /-- Reference carbon dioxide pressure. -/
  pressureRef : ℝ
  /-- Reference temperature for runoff. -/
  runoffRef : ℝ
  /-- Pressure exponent in the weathering law. -/
  beta : ℝ
  /-- Radiative forcing parameters. -/
  atmosphere : Chemlib.EnvironmentalAndGeochemistry.RadiativeForcing.RadiativeForcingModel
  /-- Temperature response per unit radiative forcing. -/
  sensitivity : ℝ
  amplitude_pos : 0 < amplitude
  energy_pos : 0 < energy
  gas_pos : 0 < gas
  undersaturated : saturation ∈ Ioo 0 1
  pressureRef_pos : 0 < pressureRef
  beta_nonneg : 0 ≤ beta
  sensitivity_pos : 0 < sensitivity

variable (M : Model)

/-- Dissolution prefactor corrected for mineral saturation. -/
def prefactor := M.amplitude * (1 - M.saturation)

private theorem prefactor_pos : 0 < prefactor M :=
  mul_pos M.amplitude_pos (sub_pos.mpr M.undersaturated.2)

/-- Net mineral dissolution rate at temperature `T`. -/
def mineral (T : ℝ) : ℝ :=
  let a := arrhenius M.amplitude M.energy M.gas T
  MineralDissolution.netRate a a M.saturation

/-- The net mineral rate has the corrected Arrhenius prefactor. -/
theorem mineral_eq (T : ℝ) :
    mineral M T = arrhenius (prefactor M) M.energy M.gas T := by
  unfold mineral MineralDissolution.netRate arrhenius prefactor
  ring

/-- Weathering flux combining dissolution, runoff and carbon dioxide pressure. -/
def flux (r : ℝ → ℝ) (T p : ℝ) := mineral M T * r T * (p / M.pressureRef) ^ M.beta

/-- Explicit temperature and pressure dependence of weathering flux. -/
theorem flux_eq (r : ℝ → ℝ) (T p : ℝ) :
    flux M r T p = prefactor M * r T * Real.exp (-(M.energy / (M.gas * T))) *
      (p / M.pressureRef) ^ M.beta := by
  rw [flux, mineral_eq, arrhenius]
  ring

/-- Positive runoff and pressure give positive flux. -/
theorem flux_pos {r : ℝ → ℝ} {T p : ℝ} (hr : 0 < r T) (hp : 0 < p) :
    0 < flux M r T p := by
  unfold flux
  rw [mineral_eq]
  exact mul_pos (mul_pos (arrhenius_pos (prefactor_pos M)) hr)
    (Real.rpow_pos_of_pos (div_pos hp M.pressureRef_pos) _)

/-- Differentiability of the flux in temperature and pressure. -/
theorem flux_differentiableAt {r : ℝ → ℝ} {T p : ℝ} (hT : 0 < T) (hp : 0 < p)
    (hr : DifferentiableAt ℝ r T) :
    DifferentiableAt ℝ (fun z : ℝ × ℝ => flux M r z.1 z.2) (T, p) := by
  have ha := (arrhenius_hasDerivAt (Ea := M.energy) (prefactor_pos M) M.gas_pos hT).differentiableAt
  have hd : DifferentiableAt ℝ (fun u : ℝ => (u / M.pressureRef) ^ M.beta) p :=
    by
      simpa only [Function.comp_def, id_eq] using
        ((Real.hasDerivAt_rpow_const (p := M.beta) (Or.inl
            (div_pos hp M.pressureRef_pos).ne')).comp p
          ((hasDerivAt_id p).div_const M.pressureRef)).differentiableAt
  have hfst : DifferentiableAt ℝ Prod.fst (T, p) := differentiableAt_fst
  have hsnd : DifferentiableAt ℝ Prod.snd (T, p) := differentiableAt_snd
  simpa only [flux, mineral_eq, Function.comp_def, Pi.mul_def] using
    (((ha.comp (T, p) hfst).mul (hr.comp (T, p) hfst)).mul (hd.comp (T, p) hsnd))

/-- Product rule for arbitrary runoff, with both thermal contributions explicit. -/
theorem flux_temperature_response {r : ℝ → ℝ} {T p d : ℝ} (hT : 0 < T) (hp : 0 < p)
    (hr : 0 < r T) (hd : HasDerivAt r d T) (hdpos : 0 < d) :
    ∃ v > 0, HasDerivAt (fun t => flux M r t p) v T := by
  let A := arrhenius (prefactor M) M.energy M.gas
  have ha : 0 < A T := arrhenius_pos (prefactor_pos M)
  have da := arrhenius_hasDerivAt (Ea := M.energy) (prefactor_pos M) M.gas_pos hT
  have h := (da.fun_mul hd).mul_const ((p / M.pressureRef) ^ M.beta)
  refine ⟨_, mul_pos (add_pos (mul_pos (mul_pos ha (div_pos M.energy_pos
    (mul_pos M.gas_pos (sq_pos_of_pos hT)))) hr) (mul_pos ha hdpos))
    (Real.rpow_pos_of_pos (div_pos hp M.pressureRef_pos) M.beta), ?_⟩
  simpa only [flux, mineral_eq] using h

/-- Weathering increases with temperature under increasing runoff. -/
theorem flux_strictMono_temperature {r : ℝ → ℝ} (hr : ∀ t > 0, 0 < r t)
    (hm : StrictMonoOn r (Ioi 0)) {p : ℝ} (hp : 0 < p) :
    StrictMonoOn (fun t => flux M r t p) (Ioi 0) := by
  intro x hx y hy hxy
  apply mul_lt_mul_of_pos_right _ (Real.rpow_pos_of_pos (div_pos hp M.pressureRef_pos) _)
  have hmnr : mineral M x < mineral M y :=
    MineralDissolution.fixedSaturation_strictMonoOn M.amplitude_pos M.energy_pos
      M.gas_pos M.undersaturated hx hy hxy
  have hypos : 0 < mineral M y := by rw [mineral_eq]; exact arrhenius_pos (prefactor_pos M)
  exact (mul_lt_mul_of_pos_right hmnr (hr x hx)).trans
    (mul_lt_mul_of_pos_left (hm hx hy hxy) hypos)

/-- Exponential runoff response relative to the reference temperature. -/
def runoff (k T : ℝ) := Real.exp (k * (T - M.runoffRef))

/-- Temperature resulting from radiative forcing at the given pressure. -/
def climate (b p : ℝ) := b + M.sensitivity *
    Chemlib.EnvironmentalAndGeochemistry.RadiativeForcing.forcing M.atmosphere M.pressureRef p

/-- Temperature response per unit logarithmic pressure change. -/
def gain := M.sensitivity * (M.atmosphere.contrast / M.atmosphere.decay)

private theorem gain_pos : 0 < gain M :=
  mul_pos M.sensitivity_pos (div_pos M.atmosphere.contrast_pos M.atmosphere.decay_pos)

/-- Climate temperature is affine in logarithmic pressure. -/
theorem climate_eq {p : ℝ} (hp : 0 < p) (b : ℝ) :
    climate M b p = b + gain M * Real.log (p / M.pressureRef) := by
  rw [climate, Chemlib.EnvironmentalAndGeochemistry.RadiativeForcing.forcing_log_ratio
      _ M.pressureRef_pos hp, gain, mul_assoc]

/-- Pressure derivative of climate temperature. -/
theorem climate_hasDerivAt {p : ℝ} (hp : 0 < p) (b : ℝ) :
    HasDerivAt (climate M b) (gain M / p) p := by
  apply (((Chemlib.EnvironmentalAndGeochemistry.RadiativeForcing.forcing_hasDerivAt
      _ M.pressureRef_pos hp).const_mul
    M.sensitivity).const_add b).congr_deriv
  simp [gain, mul_div_assoc]

/-- Climate temperature increases with pressure. -/
theorem climate_strictMono (b : ℝ) : StrictMonoOn (climate M b) (Ioi 0) := by
  intro x hx y hy hxy
  exact add_lt_add_right (mul_lt_mul_of_pos_left
    (Chemlib.EnvironmentalAndGeochemistry.RadiativeForcing.forcing_strictMono _
        M.pressureRef_pos hx hy hxy) M.sensitivity_pos) _

/-- Pressures giving positive pressure and absolute temperature. -/
def physical (b : ℝ) := {p : ℝ | 0 < p ∧ 0 < climate M b p}

/-- Weathering flux along the climate and runoff curves. -/
def coupled (b k p : ℝ) := flux M (runoff M k) (climate M b p) p

private theorem runoff_derivative (k T : ℝ) :
    HasDerivAt (runoff M k) (runoff M k T * k) T := by
  change HasDerivAt (fun x : ℝ => Real.exp (k * (x - M.runoffRef))) _ T
  simpa [runoff] using ((((hasDerivAt_id T).sub_const M.runoffRef).const_mul k).exp)

private theorem runoff_mono {k : ℝ} (hk : 0 < k) : StrictMono (runoff M k) :=
  fun _ _ h => Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left (sub_lt_sub_right h _) hk)

/-- Increasing runoff gives a positive coupled pressure derivative. -/
theorem coupled_runoff_response {r : ℝ → ℝ} {b p d : ℝ} (hp : p ∈ physical M b)
    (hr : 0 < r (climate M b p)) (hd : HasDerivAt r d (climate M b p)) (hpos : 0 < d) :
    ∃ v > 0, HasDerivAt (fun u => flux M r (climate M b u) u) v p := by
  obtain ⟨v, hv, h⟩ := flux_temperature_response M hp.2 M.pressureRef_pos hr hd hpos
  have hthermal : HasDerivAt (fun t => mineral M t * r t) v (climate M b p) := by
    simpa only [flux, div_self M.pressureRef_pos.ne', Real.one_rpow, mul_one] using h
  have dt := hthermal.comp p (climate_hasDerivAt M hp.1 b)
  have ratio := div_pos hp.1 M.pressureRef_pos
  have dp := (Real.hasDerivAt_rpow_const (p := M.beta) (Or.inl ratio.ne')).comp p
    ((hasDerivAt_id p).div_const M.pressureRef)
  have hmin : 0 < mineral M (climate M b p) := by
    rw [mineral_eq]; exact arrhenius_pos (prefactor_pos M)
  refine ⟨_, ?_, dt.fun_mul dp⟩
  dsimp only [Function.comp_apply, id_eq]
  exact add_pos_of_pos_of_nonneg
    (mul_pos (mul_pos hv (div_pos (gain_pos M) hp.1)) (Real.rpow_pos_of_pos ratio _))
    (mul_nonneg (mul_pos hmin hr).le
      (mul_nonneg (mul_nonneg M.beta_nonneg (Real.rpow_pos_of_pos ratio _).le)
        (div_nonneg zero_le_one M.pressureRef_pos.le)))

/-- The coupled flux has positive pressure derivative. -/
theorem coupled_response {b k p : ℝ} (hk : 0 < k) (hp : p ∈ physical M b) :
    ∃ v > 0, HasDerivAt (coupled M b k) v p :=
  coupled_runoff_response M (r := runoff M k) hp (Real.exp_pos _) (runoff_derivative M k _)
    (mul_pos (Real.exp_pos _) hk)

private theorem direct_mono {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) :
    (p / M.pressureRef) ^ M.beta ≤ (q / M.pressureRef) ^ M.beta :=
  Real.rpow_le_rpow (div_pos hp M.pressureRef_pos).le
    (div_le_div_of_nonneg_right hpq M.pressureRef_pos.le) M.beta_nonneg

/-- The coupled flux increases for an increasing runoff law. -/
theorem coupled_runoff_strictMono (b : ℝ) {r : ℝ → ℝ} (hr : ∀ t > 0, 0 < r t)
    (hm : StrictMonoOn r (Ioi 0)) :
    StrictMonoOn (fun p => flux M r (climate M b p) p) (physical M b) := by
  intro p hp q hq hpq
  have ht := climate_strictMono M b hp.1 hq.1 hpq
  have h := flux_strictMono_temperature M hr hm hp.1 hp.2 hq.2 ht
  refine h.trans_le (mul_le_mul_of_nonneg_left (direct_mono M hp.1 hpq.le) ?_)
  rw [mineral_eq]
  exact (mul_pos (arrhenius_pos (prefactor_pos M)) (hr _ hq.2)).le

/-- The exponential runoff model gives strictly increasing coupled flux. -/
theorem coupled_strictMono (b : ℝ) {k : ℝ} (hk : 0 < k) :
    StrictMonoOn (coupled M b k) (physical M b) :=
  coupled_runoff_strictMono M b (r := runoff M k) (fun _ _ => Real.exp_pos _)
    ((runoff_mono M hk).strictMonoOn _)

/-- Inverting the logarithmic climate law parametrizes the physical branch by T > 0. -/
def pressureAt (b T : ℝ) := M.pressureRef * Real.exp ((T - b) / gain M)

private theorem pressureAt_pos (b T : ℝ) : 0 < pressureAt M b T :=
  mul_pos M.pressureRef_pos (Real.exp_pos _)

private theorem log_pressureAt (b T : ℝ) :
    Real.log (pressureAt M b T / M.pressureRef) = (T - b) / gain M := by
  simp [pressureAt, M.pressureRef_pos.ne']

/-- The pressure corresponding to a temperature recovers that temperature. -/
theorem climate_pressureAt (b T : ℝ) : climate M b (pressureAt M b T) = T := by
  rw [climate_eq M (pressureAt_pos M b T), log_pressureAt]
  field_simp [(gain_pos M).ne']
  ring

/-- The physical pressures form an interval above a threshold. -/
theorem physical_iff (b p : ℝ) : p ∈ physical M b ↔ pressureAt M b 0 < p := by
  have hc := pressureAt_pos M b 0
  constructor
  · intro hp
    apply (climate_strictMono M b).lt_iff_lt (a := pressureAt M b 0) (b := p) hc hp.1 |>.mp
    simpa only [climate_pressureAt] using hp.2
  · intro h
    refine ⟨hc.trans h, ?_⟩
    simpa only [climate_pressureAt] using climate_strictMono M b (a := pressureAt M b 0) hc
        (hc.trans h) h

/-- The equilibrium equation in temperature coordinates has a positive quadratic root. -/
private theorem exists_temperature {a c : ℝ} (ha : 0 < a) (hc : 0 < c) (y : ℝ) :
    ∃ T > 0, a * T - c / T = y := by
  let s := Real.sqrt (y ^ 2 + 4 * a * c)
  have hdisc : 0 ≤ y ^ 2 + 4 * a * c := by positivity
  have hs : s ^ 2 = y ^ 2 + 4 * a * c := Real.sq_sqrt hdisc
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hsum : 0 < y + s := by
    by_contra! h
    nlinarith [mul_nonneg_of_nonpos_of_nonpos h (show y - s ≤ 0 by linarith),
      mul_pos ha hc]
  let T := (y + s) / (2 * a)
  have ht : 0 < T := div_pos hsum (by positivity)
  have he : T * (2 * a) = y + s := div_mul_cancel₀ _ (by positivity)
  refine ⟨T, ht, ?_⟩
  have he' : s = 2 * a * T - y := by linarith
  rw [he'] at hs
  have hquad : (a * T - y) * T = c := by
    apply mul_left_cancel₀ (show 4 * a ≠ 0 by positivity)
    nlinarith only [hs]
  linarith only [(eq_div_iff ht.ne').2 hquad]

private theorem log_coupled_pressureAt (b k T : ℝ) :
    Real.log (coupled M b k (pressureAt M b T)) =
      Real.log (prefactor M) - M.energy / (M.gas * T) +
        k * (T - M.runoffRef) + ((T - b) / gain M) * M.beta := by
  have hp := div_pos (pressureAt_pos M b T) M.pressureRef_pos
  simp only [coupled, flux, climate_pressureAt, mineral_eq, runoff,
    Real.rpow_def_of_pos hp, Real.log_mul
      (mul_pos (arrhenius_pos (prefactor_pos M)) (Real.exp_pos _)).ne' (Real.exp_pos _).ne',
    Real.log_mul (arrhenius_pos (prefactor_pos M)).ne' (Real.exp_pos _).ne', Real.log_exp,
    log_arrhenius (prefactor_pos M), log_pressureAt]

/-- Physical pressure at which weathering balances degassing. -/
def Steady (b k F p : ℝ) : Prop := p ∈ physical M b ∧ coupled M b k p = F

/-- Every positive degassing flux is attained exactly once on the positive-temperature branch. -/
theorem existsUnique_steady (b : ℝ) {k F : ℝ} (hk : 0 < k) (hF : 0 < F) :
    ∃! p, Steady M b k F p := by
  obtain ⟨T, ht, he⟩ := exists_temperature
    (add_pos_of_pos_of_nonneg hk (div_nonneg M.beta_nonneg (gain_pos M).le))
    (div_pos M.energy_pos M.gas_pos)
    (Real.log F - Real.log (prefactor M) + k * M.runoffRef + (M.beta / gain M) * b)
  let p := pressureAt M b T
  have hp : p ∈ physical M b := ⟨pressureAt_pos M b T, (climate_pressureAt M b T).symm ▸ ht⟩
  have hl : Real.log (coupled M b k p) = Real.log F := by
    rw [log_coupled_pressureAt]
    rw [div_mul_eq_div_div]
    simp only [div_eq_mul_inv] at he ⊢
    linarith only [he]
  have eqn : coupled M b k p = F := Real.log_injOn_pos
    (flux_pos M (r := runoff M k) (Real.exp_pos _) hp.1) hF hl
  exact ⟨p, ⟨hp, eqn⟩, fun q hq => (coupled_strictMono M b hk).injOn hq.1 hp
    (hq.2.trans eqn.symm)⟩

/-- The coupled flux attains every positive value on the physical interval. -/
theorem coupled_image (b : ℝ) {k : ℝ} (hk : 0 < k) :
    coupled M b k '' physical M b = Ioi 0 := by
  ext F
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact flux_pos M (r := runoff M k) (Real.exp_pos _) hp.1
  · intro hF
    obtain ⟨p, hp, _⟩ := existsUnique_steady M b hk hF
    exact ⟨p, hp.1, hp.2⟩

/-- Greater degassing raises steady pressure and temperature. -/
theorem degassing_response {b k F G p q : ℝ} (hk : 0 < k) (hFG : F < G)
    (hp : Steady M b k F p) (hq : Steady M b k G q) :
    p < q ∧ climate M b p < climate M b q := by
  have h := ((coupled_strictMono M b hk).lt_iff_lt hp.1 hq.1).mp
    (show coupled M b k p < coupled M b k q by rwa [hp.2, hq.2])
  exact ⟨h, climate_strictMono M b hp.1.1 hq.1.1 h⟩

/-- Warming the reference climate lowers equilibrium pressure. The temperature
increment lies between zero and the fixed-pressure increment, strictly below the latter. -/
theorem solar_buffering {b c k F p q : ℝ} (hk : 0 < k) (hbc : b < c)
    (hp : Steady M b k F p) (hq : Steady M c k F q) :
    q < p ∧ 0 ≤ climate M c q - climate M b p ∧ climate M c q - climate M b p < c - b := by
  have temp : StrictMonoOn (fun t => flux M (runoff M k) t p) (Ioi 0) :=
    flux_strictMono_temperature M (fun _ _ => Real.exp_pos _)
        ((runoff_mono M hk).strictMonoOn _) hp.1.1
  have hw : climate M b p < climate M c p := by unfold climate; linarith
  have hcp : p ∈ physical M c := ⟨hp.1.1, hp.1.2.trans hw⟩
  have hqp : q < p := ((coupled_strictMono M c hk).lt_iff_lt hq.1 hcp).mp (by
    rw [hq.2, ← hp.2]; exact temp hp.1.2 hcp.2 hw)
  have hle : climate M b p ≤ climate M c q := by
    by_contra! hn
    have ht := temp hq.1.2 hp.1.2 hn
    have hm : flux M (runoff M k) (climate M c q) q ≤ flux M (runoff M k) (climate M c q) p := by
      apply mul_le_mul_of_nonneg_left (direct_mono M hq.1.1 hqp.le)
      rw [mineral_eq]
      exact (mul_pos (arrhenius_pos (prefactor_pos M)) (Real.exp_pos _)).le
    exact (hm.trans_lt ht).ne (hq.2.trans hp.2.symm)
  have hcl := climate_strictMono M c hq.1.1 hp.1.1 hqp
  refine ⟨hqp, sub_nonneg.mpr hle, ?_⟩
  unfold climate at *
  linarith

/-- At fixed reference climate the sign changes exactly at the runoff anchor temperature. -/
theorem sensitivity_threshold {b k l F p q : ℝ} (hkl : k < l) (hl : 0 < l)
    (hp : Steady M b k F p) (hq : Steady M b l F q) :
    (q < p ↔ M.runoffRef < climate M b p) ∧
    (q = p ↔ M.runoffRef = climate M b p) ∧
    (p < q ↔ climate M b p < M.runoffRef) := by
  have hm := coupled_strictMono M b hl
  have hmin : 0 < mineral M (climate M b p) := by
    rw [mineral_eq]; exact arrhenius_pos (prefactor_pos M)
  have hpow := Real.rpow_pos_of_pos (div_pos hp.1.1 M.pressureRef_pos) M.beta
  rw [← hm.lt_iff_lt hq.1 hp.1, ← hm.eq_iff_eq hq.1 hp.1, ← hm.lt_iff_lt hp.1 hq.1,
    hq.2, ← hp.2]
  simp only [coupled, flux, runoff, mul_lt_mul_iff_left₀ hpow,
    mul_lt_mul_iff_right₀ hmin, mul_left_inj' hpow.ne', mul_right_inj' hmin.ne',
    Real.exp_lt_exp, Real.exp_injective.eq_iff]
  rcases lt_trichotomy M.runoffRef (climate M b p) with h | h | h
  · have hh := mul_lt_mul_of_pos_right hkl (sub_pos.mpr h)
    simp [h, h.ne, h.not_gt, hh, hh.ne, hh.not_gt]
  · simp [h]
  · have hh := mul_lt_mul_of_neg_right hkl (sub_neg.mpr h)
    simp [h, h.ne', h.not_gt, hh, hh.ne', hh.not_gt]

/-- Carbon budget for a single atmospheric reservoir. -/
def balance (b k F p : ℝ) := F - coupled M b k p

/-- The carbon balance has a negative derivative at equilibrium. -/
theorem feedback_jacobian {b k F a : ℝ} (hk : 0 < k) (ha : Steady M b k F a) :
    deriv (balance M b k F) a = -deriv (coupled M b k) a ∧
    deriv (balance M b k F) a < 0 := by
  obtain ⟨v, hv, hd⟩ := coupled_response M hk ha.1
  have h : HasDerivAt (balance M b k F) (-v) a := hd.const_sub F
  rw [h.deriv, hd.deriv]
  exact ⟨rfl, neg_lt_zero.mpr hv⟩

/-- Every signed perturbation of the linearized equation decays exponentially. -/
private theorem first_order_trajectory {q : ℝ} {c : ℝ → ℝ}
    (hc : Chemlib.Kinetics.FirstOrderRateLaws.IsSolution q c) (t : ℝ) :
    c t = c 0 * Real.exp (-q * t) := by
  have h (s : ℝ) : HasDerivAt (fun x => c x * Real.exp (q * x)) 0 s := by
    apply ((hc s).fun_mul (((hasDerivAt_id s).const_mul q).exp)).congr_deriv
    ring
  have he := is_const_of_deriv_eq_zero (fun x => (h x).differentiableAt) (fun x => (h x).deriv) t 0
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, eq_div_iff (Real.exp_pos _).ne']
  simpa using he

/-- Every signed perturbation of the linearized equation decays exponentially. -/
theorem linearized_decay {b k F a : ℝ} (hk : 0 < k) (ha : Steady M b k F a)
    {u : ℝ → ℝ} (hu : ∀ t, HasDerivAt u (deriv (balance M b k F) a * u t) t) :
    (∀ t, u t = u 0 * Real.exp (deriv (balance M b k F) a * t)) ∧ Tendsto u atTop (𝓝 0) := by
  let J := deriv (balance M b k F) a
  have hs : Chemlib.Kinetics.FirstOrderRateLaws.IsSolution (-J) u := by
    intro t; simpa only [neg_neg] using hu t
  exact ⟨fun t => by simpa only [neg_neg] using
    first_order_trajectory hs t,
    by
      have hdecay := Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr
          (neg_pos.mpr (feedback_jacobian M hk ha).2)))
      rw [show u = fun t => u 0 * Real.exp (deriv (balance M b k F) a * t) from
        funext fun t => by simpa only [neg_neg] using first_order_trajectory hs t]
      simpa using (tendsto_const_nhds (x := u 0)).mul hdecay⟩

/-- Strict Lyapunov descent at every physical state other than equilibrium. -/
theorem lyapunov_descent {b k F a p : ℝ} (hk : 0 < k) (ha : Steady M b k F a)
    (hp : p ∈ physical M b) (hpa : p ≠ a) : 2 * (p - a) * balance M b k F p < 0 := by
  unfold balance
  rw [← ha.2]
  rcases lt_or_gt_of_ne hpa with h | h
  · exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg zero_lt_two (sub_neg.mpr h))
      (sub_pos.mpr (coupled_strictMono M b hk hp ha.1 h))
  · exact mul_neg_of_pos_of_neg (mul_pos zero_lt_two (sub_pos.mpr h))
      (sub_neg.mpr (coupled_strictMono M b hk ha.1 hp h))

/-- Derivative of squared pressure displacement along a trajectory. -/
theorem lyapunov_hasDerivAt {b k F a t : ℝ} {x : ℝ → ℝ}
    (hx : HasDerivAt x (balance M b k F (x t)) t) :
    HasDerivAt (fun s => (x s - a) ^ 2) (2 * (x t - a) * balance M b k F (x t)) t := by
  simpa [Pi.pow_def] using ((hx.sub_const a).pow 2)

/-- Integrating a positive change of time with speed at least one gives
an invertible clock on the real line. -/
private theorem inverse_time {g : ℝ → ℝ} (hg : Continuous g) (hge : ∀ u, 1 ≤ g u) :
    ∃ u : ℝ ≃o ℝ, u 0 = 0 ∧ ∀ t, HasDerivAt u (g (u t))⁻¹ t := by
  let H := fun s : ℝ => ∫ v in (0 : ℝ)..s, g v
  have hd s : HasDerivAt H (g s) s := intervalIntegral.integral_hasDerivAt_right
    (hg.intervalIntegrable _ _) hg.aestronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
  have h0 : H 0 = 0 := by simp [H]
  have mono := strictMono_of_deriv_pos (f := H) fun s => (hd s).deriv ▸ zero_lt_one.trans_le (hge s)
  have lower {v w : ℝ} (h : v ≤ w) : w - v ≤ H w - H v := by
    simpa only [one_mul] using mul_sub_le_image_sub_of_le_deriv (C := (1 : ℝ))
      (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv ▸ hge s) h
  have sur : Function.Surjective H := by
    intro v
    apply intermediate_value_univ (min 0 v) (max 0 v) (continuous_iff_continuousAt.2
      fun t => (hd t).continuousAt)
    constructor
    · linarith [lower (min_le_left 0 v), min_le_right 0 v]
    · linarith [lower (le_max_left 0 v), le_max_right 0 v]
  let e := mono.orderIsoOfSurjective H sur
  have he (s : ℝ) : H (e.symm s) = s := e.apply_symm_apply s
  refine ⟨e.symm, ?_, fun s => (hd _).of_local_left_inverse e.symm.continuous.continuousAt
    (zero_lt_one.trans_le (hge _)).ne' (Eventually.of_forall he)⟩
  exact (congrArg e.symm h0.symm).trans (e.symm_apply_apply 0)

/-- From every physical starting pressure a forward trajectory stays between
that pressure and equilibrium. Reparametrize this pressure interval by the time integral of
the reciprocal secant slope, extending the slope at equilibrium by the derivative. -/
theorem physical_forward_solution {b k F a z : ℝ} (hk : 0 < k) (ha : Steady M b k F a)
    (hz : z ∈ physical M b) :
    ∃ x : ℝ → ℝ, x 0 = z ∧ ∀ t ≥ 0, x t ∈ uIcc a z ∧ x t ∈ physical M b ∧
      HasDerivAt x (balance M b k F (x t)) t := by
  let W := coupled M b k
  let q := dslope W a
  have sub : uIcc a z ⊆ physical M b := fun s hs => (physical_iff M b s).2
    ((lt_min ((physical_iff M b a).1 ha.1) ((physical_iff M b z).1 hz)).trans_le hs.1)
  obtain ⟨v, hv, hd⟩ := coupled_response M hk ha.1
  have qp {s : ℝ} (hs : s ∈ uIcc a z) : 0 < q s := by
    rcases eq_or_ne s a with rfl | h
    · simpa only [q, W, dslope_same, hd.deriv] using hv
    · change 0 < dslope W a s
      rw [dslope_of_ne W h]
      exact (coupled_strictMono M b hk).slope_pos ha.1 (sub hs) h.symm
  have qc : ContinuousOn q (uIcc a z) := by
    intro s hs
    rcases eq_or_ne s a with rfl | h
    · exact (continuousAt_dslope_same.2 hd.differentiableAt).continuousWithinAt
    · obtain ⟨_, _, dd⟩ := coupled_response M hk (sub hs)
      exact (continuousAt_dslope_of_ne h).2 dd.continuousAt |>.continuousWithinAt
  obtain ⟨w, hw, hmax⟩ := isCompact_uIcc.exists_isMaxOn ⟨a, left_mem_uIcc⟩ qc
  let K := q w
  have hK : 0 < K := qp hw
  let y := fun s : ℝ => Real.exp (-K * s) * (z - a) + a
  have dy s : HasDerivAt y ((y s - a) * (-K)) s := by
    apply (((((hasDerivAt_id s).const_mul (-K)).exp).mul_const (z - a)).add_const a).congr_deriv
    dsimp [y]; ring
  have hy s (hs : 0 ≤ s) : y s ∈ uIcc a z := by
    rw [show y s = AffineMap.lineMap a z (Real.exp (-K * s)) from
      (AffineMap.lineMap_apply_ring' ..).symm]
    exact (convex_uIcc a z).lineMap_mem left_mem_uIcc right_mem_uIcc
      ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (by linarith) hs)⟩
  let Y := fun s : ℝ => y (max 0 s)
  have hY s := hy (max 0 s) (le_max_left ..)
  have cy : Continuous Y := (continuous_iff_continuousAt.mpr fun s => (dy s).continuousAt).comp
    (continuous_const.max continuous_id)
  let g := fun s => K / q (Y s)
  have cg : Continuous g :=
    continuous_const.div (qc.comp_continuous cy hY) (fun s => (qp (hY s)).ne')
  have hg s : 1 ≤ g s := (le_div_iff₀ (qp (hY s))).2 (by simpa using hmax (hY s))
  obtain ⟨u, hu, du⟩ := inverse_time cg hg
  refine ⟨y ∘ u, by simp [y, hu], ?_⟩
  intro t ht
  have hut : 0 ≤ u t := hu ▸ u.monotone ht
  refine ⟨hy _ hut, sub (hy _ hut), ?_⟩
  apply ((dy _).comp t (du t)).congr_deriv
  have he : Y (u t) = y (u t) := by simp [Y, max_eq_right hut]
  have hid : (y (u t) - a) * q (y (u t)) = W (y (u t)) - F := by
    simpa only [q, smul_eq_mul, W, ha.2] using sub_smul_dslope W a (y (u t))
  change (y (u t) - a) * (-K) * (K / q (Y (u t)))⁻¹ = F - W (y (u t))
  rw [he, inv_div, ← neg_sub (W (y (u t))) F, ← hid]
  field_simp

/-- A nonnegative squared displacement cannot decrease at a uniform strictly
negative rate for the whole positive time axis. -/
private theorem reaches_sublevel {V dV : ℝ → ℝ} (hV : ∀ t ≥ 0, HasDerivAt V (dV t) t)
    (hn : ∀ t ≥ 0, 0 ≤ V t) {c m : ℝ} (hm : 0 < m)
    (hdrop : ∀ t ≥ 0, c ≤ V t → dV t ≤ -m) : ∃ t ≥ 0, V t < c := by
  by_contra! h
  have hc : ContinuousOn V (Ici 0) := fun t ht => (hV t ht).continuousAt.continuousWithinAt
  have hd : DifferentiableOn ℝ V (interior (Ici 0)) :=
    fun t ht => (hV t (interior_subset ht)).differentiableAt.differentiableWithinAt
  let t := (V 0 + 1) / m
  have ht : 0 ≤ t := div_nonneg (by linarith [hn 0 le_rfl]) hm.le
  have he := (convex_Ici (0 : ℝ)).image_sub_le_mul_sub_of_deriv_le hc hd
    (fun s hs => (hV s (interior_subset hs)).deriv ▸ hdrop s (interior_subset hs)
      (h s (interior_subset hs))) 0 (mem_Ici.mpr le_rfl) t ht ht
  have ht' : t * m = V 0 + 1 := div_mul_cancel₀ _ hm.ne'
  nlinarith [hn t ht]

/-- A barrier strictly between the zero-temperature cutoff and both the initial
pressure and equilibrium has strictly positive carbon tendency. -/
theorem physical_invariant {b k F a : ℝ} (hk : 0 < k) (ha : Steady M b k F a)
    {x : ℝ → ℝ} (hx : ∀ t ≥ 0, HasDerivAt x (balance M b k F (x t)) t)
    (h0 : x 0 ∈ physical M b) {t : ℝ} (ht : 0 ≤ t) : x t ∈ physical M b := by
  have hcut := lt_min ((physical_iff M b _).1 h0) ((physical_iff M b _).1 ha.1)
  obtain ⟨l, hl, hu⟩ := exists_between hcut
  have hlphys := (physical_iff M b l).2 hl
  have hvel : 0 < balance M b k F l := sub_pos.mpr
    ((coupled_strictMono M b hk hlphys ha.1 (hu.trans_le (min_le_right ..))).trans_eq ha.2)
  have hbound : -x t ≤ -l := by
    apply image_le_of_deriv_right_lt_deriv_boundary (f := fun s => -x s) (a := 0) (b := t)
      (fun s hs => (hx s hs.1).neg.continuousAt.continuousWithinAt)
      (fun s hs => (hx s hs.1).neg.hasDerivWithinAt) (B := fun _ => -l)
      (neg_le_neg (hu.le.trans (min_le_left ..))) (fun s => hasDerivAt_const s (-l)) _ ⟨ht, le_rfl⟩
    intro s _ h
    change -x s = -l at h
    rw [neg_inj.mp h]
    exact neg_lt_zero.mpr hvel
  exact (physical_iff M b _).2 (hl.trans_le (neg_le_neg_iff.mp hbound))

/-- Every forward solution in the physical domain converges in pressure and temperature.
Outside each small neighborhood, monotonicity supplies a uniform rate of Lyapunov descent. -/
theorem global_convergence {b k F a : ℝ} (hk : 0 < k) (ha : Steady M b k F a)
    {x : ℝ → ℝ} (hx : ∀ t ≥ 0, HasDerivAt x (balance M b k F (x t)) t)
    (h0 : x 0 ∈ physical M b) :
    Tendsto x atTop (𝓝 a) ∧ Tendsto (fun t => climate M b (x t)) atTop (𝓝 (climate M b a)) := by
  have hphys (t : ℝ) (ht : 0 ≤ t) := physical_invariant M hk ha hx h0 ht
  let V := fun t => (x t - a) ^ 2
  let dV := fun t => 2 * (x t - a) * balance M b k F (x t)
  have hd (t : ℝ) (ht : 0 ≤ t) : HasDerivAt V (dV t) t := lyapunov_hasDerivAt M (hx t ht)
  have hdec : AntitoneOn V (Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    intro t ht
    rw [(hd t (interior_subset ht)).deriv]
    by_cases h : x t = a
    · simp [dV, h]
    · exact (lyapunov_descent M hk ha (hphys t (interior_subset ht)) h).le
  suffices conv : Tendsto x atTop (𝓝 a) from
    ⟨conv, (climate_hasDerivAt M ha.1.1 b).continuousAt.tendsto.comp conv⟩
  apply Metric.tendsto_nhds.mpr
  intro eps heps
  let d := min eps ((a - pressureAt M b 0) / 2)
  have hc := (physical_iff M b a).mp ha.1
  have hdpos : 0 < d := lt_min heps (half_pos (sub_pos.mpr hc))
  have hlo : a - d ∈ physical M b := (physical_iff M b _).2 (by
    linarith [min_le_right eps ((a - pressureAt M b 0) / 2)])
  have hhi : a + d ∈ physical M b := (physical_iff M b _).2 (by linarith)
  let W := coupled M b k
  have hm : StrictMonoOn W (physical M b) := coupled_strictMono M b hk
  let m := min (F - W (a - d)) (W (a + d) - F)
  have hleft : W (a - d) < F := (hm hlo ha.1 (by linarith)).trans_eq ha.2
  have hright : F < W (a + d) := ha.2 ▸ hm ha.1 hhi (by linarith)
  have hmpos : 0 < m := lt_min (sub_pos.mpr hleft) (sub_pos.mpr hright)
  have drop (t : ℝ) (ht : 0 ≤ t) (hout : d ^ 2 ≤ V t) : dV t ≤ -(2 * d * m) := by
    change d ^ 2 ≤ (x t - a) ^ 2 at hout
    change 2 * (x t - a) * (F - W (x t)) ≤ _
    rcases le_or_gt (x t - a) 0 with hs | hs
    · have hz : d ≤ a - x t := (sq_le_sq₀ hdpos.le (by linarith)).mp (by nlinarith only [hout])
      have hw := hm.monotoneOn (hphys t ht) hlo (by linarith : x t ≤ a - d)
      have hmv : m ≤ F - W (x t) := by linarith [min_le_left (F - W (a - d)) (W (a + d) - F)]
      nlinarith only [mul_le_mul hz hmv hmpos.le (by linarith : 0 ≤ a - x t)]
    · have hz : d ≤ x t - a := (sq_le_sq₀ hdpos.le hs.le).mp hout
      have hw := hm.monotoneOn hhi (hphys t ht) (by linarith : a + d ≤ x t)
      have hmv : m ≤ W (x t) - F := by linarith [min_le_right (F - W (a - d)) (W (a + d) - F)]
      nlinarith only [mul_le_mul hz hmv hmpos.le hs.le]
  obtain ⟨t, ht, hnear⟩ := reaches_sublevel hd (fun s _ => sq_nonneg (x s - a))
    (mul_pos (mul_pos zero_lt_two hdpos) hmpos) drop
  filter_upwards [eventually_ge_atTop t] with s hs
  have hv := (hdec ht (ht.trans hs) hs).trans_lt hnear
  change (x s - a) ^ 2 < d ^ 2 at hv
  rw [Real.dist_eq]
  exact (abs_lt_of_sq_lt_sq hv hdpos.le).trans_le (min_le_left _ _)

end

end FormalChem.EnvironmentalAndGeochemistry.SilicateWeathering
