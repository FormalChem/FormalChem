module

public import Chemlib.Kinetics.ArrheniusLaw
public import Chemlib.Electrochemistry.NernstEquation
public import Chemlib.SurfaceAndCatalysis.LangmuirIsotherm
public import Chemlib.ChemicalEngineering.HenryLaw
public import Chemlib.Thermodynamics.ClapeyronEquation
public import FormalChem.SurfaceAndCatalysis.AdsorptionVanHoff
public import FormalChem.Kinetics.EnzymeInhibition
public import FormalChem.AnalyticalChemistry.ActivityCoefficientsDebyeHuckel
public import FormalChem.SurfaceAndCatalysis.BETIsotherm
public import Mathlib.Topology.Order.IntermediateValue

/-!
# Experimental falsification on a parameter interval

An observation within absolute error `δ` of a prediction lies in the endpoint envelope
enlarged by `δ` on both sides. The order of the endpoints depends on the direction of
monotonicity. If the response is continuous and the model assumptions hold throughout
the interval, every observation in the enlarged envelope can be realized with that error.
Continuity matters: a monotone step from zero to one misses one half at zero tolerance.

The applications bound Arrhenius rates, Nernst potentials, Langmuir and BET coverages,
Henry equilibrium pressures, adsorption equilibrium constants, vapour pressures,
Michaelis–Menten rates and Debye–Hückel log activity coefficients. Each exclusion
concerns the specified model, parameter interval and measurement tolerance.

## Physical Scope
- Quantities use the units and types declared by this module.
- Positivity and regularity hypotheses mark its admissible regime.
- Equations follow the stated coordinates and constitutive conventions.
- Results cover the finite or asymptotic regime in their hypotheses.
- Behavior outside those hypotheses is not inferred by these results.
-/

@[expose] public section

namespace FormalChem.Composition.ExperimentalFalsification

open Set
open Chemlib.Kinetics.ArrheniusLaw (arrhenius arrhenius_strictMonoOn_of_pos)
open Chemlib.Electrochemistry.NernstEquation (nernst nernst_strictAntiOn)
open Chemlib.SurfaceAndCatalysis.LangmuirIsotherm (coverage coverage_strictMonoOn)
open Chemlib.ChemicalEngineering.HenryLaw
  (Equilibrium henryConstant henryConstant_pos pressure_eq_henry_mul_activity)

noncomputable section

/-- The observation `y` differs from the prediction `f` by at most `δ`. -/
def DeviationBound (δ y f : ℝ) : Prop := |y - f| ≤ δ

/-- Response envelope from pointwise lower and upper bounds. -/
theorem forward_envelope_of_bounds {lo hi L U δ y : ℝ} {f : ℝ → ℝ} {P : ℝ → Prop}
    (hbounds : ∀ p ∈ Icc lo hi, P p → L ≤ f p ∧ f p ≤ U)
    {p : ℝ} (hp : p ∈ Icc lo hi) (hP : P p) (hdev : DeviationBound δ y (f p)) :
    L - δ ≤ y ∧ y ≤ U + δ := by
  obtain ⟨hl, hu⟩ := hbounds p hp hP
  obtain ⟨hd₁, hd₂⟩ := abs_le.mp hdev
  constructor <;> linarith

/-- Measurements outside the envelope exclude the model. -/
theorem falsification_of_outside_bounds {lo hi L U δ y : ℝ} {f : ℝ → ℝ} {P : ℝ → Prop}
    (hbounds : ∀ p ∈ Icc lo hi, P p → L ≤ f p ∧ f p ≤ U)
    (hout : y < L - δ ∨ U + δ < y) :
    ¬ ∃ p ∈ Icc lo hi, P p ∧ DeviationBound δ y (f p) := by
  rintro ⟨p, hp, hP, hdev⟩
  obtain ⟨hl, hu⟩ := forward_envelope_of_bounds hbounds hp hP hdev
  exact hout.elim (not_lt_of_ge hl) (not_lt_of_ge hu)

/-- Increasing response on a bounded input interval with observation error. -/
structure MonotoneWindow where
  /-- Lower input bound. -/
  lo : ℝ
  /-- Upper input bound. -/
  hi : ℝ
  lo_le_hi : lo ≤ hi
  /-- Predicted response. -/
  f : ℝ → ℝ
  monotone : MonotoneOn f (Icc lo hi)
  /-- Observation tolerance. -/
  delta : ℝ
  delta_nonneg : 0 ≤ delta
  /-- Physical hypotheses on the input. -/
  assumptions : ℝ → Prop

/-- Decreasing response on a bounded input interval with observation error. -/
structure AntitoneWindow where
  /-- Lower input bound. -/
  lo : ℝ
  /-- Upper input bound. -/
  hi : ℝ
  lo_le_hi : lo ≤ hi
  /-- Predicted response. -/
  f : ℝ → ℝ
  antitone : AntitoneOn f (Icc lo hi)
  /-- Observation tolerance. -/
  delta : ℝ
  delta_nonneg : 0 ≤ delta
  /-- Physical hypotheses on the input. -/
  assumptions : ℝ → Prop

private theorem MonotoneWindow.bounds (W : MonotoneWindow) (p : ℝ) (hp : p ∈ Icc W.lo W.hi) :
    W.f W.lo ≤ W.f p ∧ W.f p ≤ W.f W.hi :=
  ⟨W.monotone (left_mem_Icc.mpr W.lo_le_hi) hp hp.1,
    W.monotone hp (right_mem_Icc.mpr W.lo_le_hi) hp.2⟩

private theorem AntitoneWindow.bounds (W : AntitoneWindow) (p : ℝ) (hp : p ∈ Icc W.lo W.hi) :
    W.f W.hi ≤ W.f p ∧ W.f p ≤ W.f W.lo :=
  ⟨W.antitone hp (right_mem_Icc.mpr W.lo_le_hi) hp.2,
    W.antitone (left_mem_Icc.mpr W.lo_le_hi) hp hp.1⟩

/-- Forward prediction for an increasing response. -/
theorem MonotoneWindow.forward (W : MonotoneWindow) {y p : ℝ}
    (hp : p ∈ Icc W.lo W.hi) (hP : W.assumptions p) (hdev : DeviationBound W.delta y (W.f p)) :
    W.f W.lo - W.delta ≤ y ∧ y ≤ W.f W.hi + W.delta :=
  forward_envelope_of_bounds (fun q hq _ => W.bounds q hq) hp hP hdev

/-- Exclusion criterion for an increasing response. -/
theorem MonotoneWindow.falsification (W : MonotoneWindow) {y : ℝ}
    (hout : y < W.f W.lo - W.delta ∨ W.f W.hi + W.delta < y) :
    ¬ ∃ p ∈ Icc W.lo W.hi, W.assumptions p ∧ DeviationBound W.delta y (W.f p) :=
  falsification_of_outside_bounds (fun q hq _ => W.bounds q hq) hout

/-- Forward prediction for a decreasing response. -/
theorem AntitoneWindow.forward (W : AntitoneWindow) {y p : ℝ}
    (hp : p ∈ Icc W.lo W.hi) (hP : W.assumptions p) (hdev : DeviationBound W.delta y (W.f p)) :
    W.f W.hi - W.delta ≤ y ∧ y ≤ W.f W.lo + W.delta :=
  forward_envelope_of_bounds (fun q hq _ => W.bounds q hq) hp hP hdev

/-- Exclusion criterion for a decreasing response. -/
theorem AntitoneWindow.falsification (W : AntitoneWindow) {y : ℝ}
    (hout : y < W.f W.hi - W.delta ∨ W.f W.lo + W.delta < y) :
    ¬ ∃ p ∈ Icc W.lo W.hi, W.assumptions p ∧ DeviationBound W.delta y (W.f p) :=
  falsification_of_outside_bounds (fun q hq _ => W.bounds q hq) hout

/-- The prediction interval and the error interval around the observation intersect. -/
private theorem realizable_of_image {L U δ y : ℝ} {s : Set ℝ} {f : ℝ → ℝ} {P : ℝ → Prop}
    (hLU : L ≤ U) (hδ : 0 ≤ δ) (himage : Icc L U ⊆ f '' s) (hass : ∀ p ∈ s, P p)
    (hy : y ∈ Icc (L - δ) (U + δ)) : ∃ p ∈ s, P p ∧ DeviationBound δ y (f p) := by
  obtain ⟨hl, hu⟩ := hy
  let z := max L (y - δ)
  have hz : z ∈ Icc L U := ⟨le_max_left .., max_le hLU (by linarith)⟩
  obtain ⟨p, hp, hpz⟩ := himage hz
  refine ⟨p, hp, hass p hp, ?_⟩
  rw [DeviationBound, hpz, abs_le]
  have h₁ : z ≤ y + δ := max_le (by linarith) (by linarith)
  have h₂ : y - δ ≤ z := le_max_right ..
  constructor <;> linarith

/-- Continuity realizes every admissible reading for an increasing response. -/
theorem MonotoneWindow.realizable_of_continuous (W : MonotoneWindow)
    (hcont : ContinuousOn W.f (Icc W.lo W.hi)) (hass : ∀ p ∈ Icc W.lo W.hi, W.assumptions p)
    {y : ℝ} (hy : y ∈ Icc (W.f W.lo - W.delta) (W.f W.hi + W.delta)) :
    ∃ p ∈ Icc W.lo W.hi, W.assumptions p ∧ DeviationBound W.delta y (W.f p) :=
  realizable_of_image (W.bounds _ (right_mem_Icc.mpr W.lo_le_hi)).1 W.delta_nonneg
    (intermediate_value_Icc W.lo_le_hi hcont) hass hy

/-- Continuity realizes every admissible reading for a decreasing response. -/
theorem AntitoneWindow.realizable_of_continuous (W : AntitoneWindow)
    (hcont : ContinuousOn W.f (Icc W.lo W.hi)) (hass : ∀ p ∈ Icc W.lo W.hi, W.assumptions p)
    {y : ℝ} (hy : y ∈ Icc (W.f W.hi - W.delta) (W.f W.lo + W.delta)) :
    ∃ p ∈ Icc W.lo W.hi, W.assumptions p ∧ DeviationBound W.delta y (W.f p) :=
  realizable_of_image (W.bounds _ (left_mem_Icc.mpr W.lo_le_hi)).1 W.delta_nonneg
    (intermediate_value_Icc' W.lo_le_hi hcont) hass hy

/-! ## Arrhenius rate as a function of activation energy or temperature -/

/-- Arrhenius response over an activation-energy interval. -/
def arrheniusEnergyWindow (A R T Ea_lo Ea_hi δ : ℝ)
    (hA : 0 < A) (hR : 0 < R) (hT : 0 < T)
    (hlo : 0 < Ea_lo) (hle : Ea_lo ≤ Ea_hi) (hδ : 0 ≤ δ) : AntitoneWindow where
  lo := Ea_lo
  hi := Ea_hi
  lo_le_hi := hle
  f Ea := arrhenius A Ea R T
  antitone := by
    suffices h : StrictAntiOn (fun Ea => arrhenius A Ea R T) (Ioi 0) from
      h.antitoneOn.mono (fun _ hp => hlo.trans_le hp.1)
    intro a _ b _ hab
    exact mul_lt_mul_of_pos_left
      (Real.exp_lt_exp.mpr (neg_lt_neg (div_lt_div_of_pos_right hab (mul_pos hR hT)))) hA
  delta := δ
  delta_nonneg := hδ
  assumptions Ea := 0 < A ∧ 0 < R ∧ 0 < T ∧ 0 < Ea

/-- Arrhenius response over a temperature interval. -/
def arrheniusTempWindow (A Ea R T_lo T_hi δ : ℝ)
    (hA : 0 < A) (hEa : 0 < Ea) (hR : 0 < R)
    (hlo : 0 < T_lo) (hle : T_lo ≤ T_hi) (hδ : 0 ≤ δ) : MonotoneWindow where
  lo := T_lo
  hi := T_hi
  lo_le_hi := hle
  f := arrhenius A Ea R
  monotone := (arrhenius_strictMonoOn_of_pos hA hEa hR).monotoneOn.mono
    (fun _ hp => hlo.trans_le hp.1)
  delta := δ
  delta_nonneg := hδ
  assumptions T := 0 < A ∧ 0 < Ea ∧ 0 < R ∧ 0 < T

/-- Rate bounds from activation-energy bounds. -/
theorem arrhenius_energy_forward {A R T Ea_lo Ea_hi δ y Ea : ℝ}
    (hA : 0 < A) (hR : 0 < R) (hT : 0 < T)
    (hlo : 0 < Ea_lo) (hle : Ea_lo ≤ Ea_hi) (hδ : 0 ≤ δ)
    (hp : Ea ∈ Icc Ea_lo Ea_hi) (hdev : DeviationBound δ y (arrhenius A Ea R T)) :
    arrhenius A Ea_hi R T - δ ≤ y ∧ y ≤ arrhenius A Ea_lo R T + δ :=
  (arrheniusEnergyWindow A R T Ea_lo Ea_hi δ hA hR hT hlo hle hδ).forward hp
    ⟨hA, hR, hT, hlo.trans_le hp.1⟩ hdev

/-- Exclude activation energies using a rate measurement. -/
theorem arrhenius_energy_falsification {A R T Ea_lo Ea_hi δ y : ℝ}
    (hA : 0 < A) (hR : 0 < R) (hT : 0 < T)
    (hlo : 0 < Ea_lo) (hle : Ea_lo ≤ Ea_hi) (hδ : 0 ≤ δ)
    (hout : y < arrhenius A Ea_hi R T - δ ∨ arrhenius A Ea_lo R T + δ < y) :
    ¬ ∃ Ea ∈ Icc Ea_lo Ea_hi, DeviationBound δ y (arrhenius A Ea R T) := by
  rintro ⟨Ea, hp, hd⟩
  exact (arrheniusEnergyWindow A R T Ea_lo Ea_hi δ hA hR hT hlo hle hδ).falsification hout
    ⟨Ea, hp, ⟨hA, hR, hT, hlo.trans_le hp.1⟩, hd⟩

/-- Rate bounds from temperature bounds. -/
theorem arrhenius_temp_forward {A Ea R T_lo T_hi δ y T : ℝ}
    (hA : 0 < A) (hEa : 0 < Ea) (hR : 0 < R)
    (hlo : 0 < T_lo) (hle : T_lo ≤ T_hi) (hδ : 0 ≤ δ)
    (hp : T ∈ Icc T_lo T_hi) (hdev : DeviationBound δ y (arrhenius A Ea R T)) :
    arrhenius A Ea R T_lo - δ ≤ y ∧ y ≤ arrhenius A Ea R T_hi + δ :=
  (arrheniusTempWindow A Ea R T_lo T_hi δ hA hEa hR hlo hle hδ).forward hp
    ⟨hA, hEa, hR, hlo.trans_le hp.1⟩ hdev

/-- Exclude temperatures using a rate measurement. -/
theorem arrhenius_temp_falsification {A Ea R T_lo T_hi δ y : ℝ}
    (hA : 0 < A) (hEa : 0 < Ea) (hR : 0 < R)
    (hlo : 0 < T_lo) (hle : T_lo ≤ T_hi) (hδ : 0 ≤ δ)
    (hout : y < arrhenius A Ea R T_lo - δ ∨ arrhenius A Ea R T_hi + δ < y) :
    ¬ ∃ T ∈ Icc T_lo T_hi, DeviationBound δ y (arrhenius A Ea R T) := by
  rintro ⟨T, hp, hd⟩
  exact (arrheniusTempWindow A Ea R T_lo T_hi δ hA hEa hR hlo hle hδ).falsification hout
    ⟨T, hp, ⟨hA, hEa, hR, hlo.trans_le hp.1⟩, hd⟩

/-! ## Nernst potential as a function of the reaction quotient -/

/-- Nernst response over a reaction-quotient interval. -/
def nernstQuotientWindow (E0 R T n F qlo qhi δ : ℝ)
    (hR : 0 < R) (hT : 0 < T) (hn : 0 < n) (hF : 0 < F)
    (hlo : 0 < qlo) (hle : qlo ≤ qhi) (hδ : 0 ≤ δ) : AntitoneWindow where
  lo := qlo
  hi := qhi
  lo_le_hi := hle
  f := nernst E0 R T n F
  antitone := (nernst_strictAntiOn hR hT hn hF).antitoneOn.mono
    (fun _ hp => hlo.trans_le hp.1)
  delta := δ
  delta_nonneg := hδ
  assumptions Q := 0 < R ∧ 0 < T ∧ 0 < n ∧ 0 < F ∧ 0 < Q

/-- Potential bounds from reaction-quotient bounds. -/
theorem nernst_forward {E0 R T n F qlo qhi δ y Q : ℝ}
    (hR : 0 < R) (hT : 0 < T) (hn : 0 < n) (hF : 0 < F)
    (hlo : 0 < qlo) (hle : qlo ≤ qhi) (hδ : 0 ≤ δ)
    (hp : Q ∈ Icc qlo qhi) (hdev : DeviationBound δ y (nernst E0 R T n F Q)) :
    nernst E0 R T n F qhi - δ ≤ y ∧ y ≤ nernst E0 R T n F qlo + δ :=
  (nernstQuotientWindow E0 R T n F qlo qhi δ hR hT hn hF hlo hle hδ).forward hp
    ⟨hR, hT, hn, hF, hlo.trans_le hp.1⟩ hdev

/-- Exclude reaction quotients using a potential measurement. -/
theorem nernst_falsification {E0 R T n F qlo qhi δ y : ℝ}
    (hR : 0 < R) (hT : 0 < T) (hn : 0 < n) (hF : 0 < F)
    (hlo : 0 < qlo) (hle : qlo ≤ qhi) (hδ : 0 ≤ δ)
    (hout : y < nernst E0 R T n F qhi - δ ∨ nernst E0 R T n F qlo + δ < y) :
    ¬ ∃ Q ∈ Icc qlo qhi, DeviationBound δ y (nernst E0 R T n F Q) := by
  rintro ⟨Q, hp, hd⟩
  exact (nernstQuotientWindow E0 R T n F qlo qhi δ hR hT hn hF hlo hle hδ).falsification hout
    ⟨Q, hp, ⟨hR, hT, hn, hF, hlo.trans_le hp.1⟩, hd⟩

/-! ## Langmuir coverage as a function of pressure -/

/-- Langmuir response over a pressure interval. -/
def langmuirPressureWindow (K plo phi δ : ℝ)
    (hK : 0 < K) (hlo : 0 < plo) (hle : plo ≤ phi) (hδ : 0 ≤ δ) : MonotoneWindow where
  lo := plo
  hi := phi
  lo_le_hi := hle
  f := coverage K
  monotone := (coverage_strictMonoOn hK).monotoneOn.mono (fun _ hp => hlo.trans_le hp.1)
  delta := δ
  delta_nonneg := hδ
  assumptions p := 0 < K ∧ 0 < p

/-- Coverage bounds from pressure bounds. -/
theorem langmuir_forward {K plo phi δ y p : ℝ}
    (hK : 0 < K) (hlo : 0 < plo) (hle : plo ≤ phi) (hδ : 0 ≤ δ)
    (hp : p ∈ Icc plo phi) (hdev : DeviationBound δ y (coverage K p)) :
    coverage K plo - δ ≤ y ∧ y ≤ coverage K phi + δ :=
  (langmuirPressureWindow K plo phi δ hK hlo hle hδ).forward hp ⟨hK, hlo.trans_le hp.1⟩ hdev

/-- Exclude pressures using a coverage measurement. -/
theorem langmuir_falsification {K plo phi δ y : ℝ}
    (hK : 0 < K) (hlo : 0 < plo) (hle : plo ≤ phi) (hδ : 0 ≤ δ)
    (hout : y < coverage K plo - δ ∨ coverage K phi + δ < y) :
    ¬ ∃ p ∈ Icc plo phi, DeviationBound δ y (coverage K p) := by
  rintro ⟨p, hp, hd⟩
  exact (langmuirPressureWindow K plo phi δ hK hlo hle hδ).falsification hout
    ⟨p, hp, ⟨hK, hlo.trans_le hp.1⟩, hd⟩

/-! ## Henry equilibrium pressure as a function of liquid activity -/

/-- The physical assumptions together with their proof on the full activity interval. -/
private def henryDomain {R T pRef xlo xhi : ℝ}
    (hR : 0 < R) (hT : 0 < T) (hpRef : 0 < pRef) (hlo : 0 < xlo) :
    {P : ℝ → Prop // ∀ x ∈ Icc xlo xhi, P x} :=
  ⟨fun x => 0 < R ∧ 0 < T ∧ 0 < pRef ∧ 0 < x,
    fun _ hx => ⟨hR, hT, hpRef, hlo.trans_le hx.1⟩⟩

/-- Henry-law response over an activity interval. -/
@[no_expose] def henryActivityWindow (R T pRef gas liq xlo xhi δ : ℝ)
    (hR : 0 < R) (hT : 0 < T) (hpRef : 0 < pRef)
    (hlo : 0 < xlo) (hle : xlo ≤ xhi) (hδ : 0 ≤ δ) : MonotoneWindow where
  lo := xlo
  hi := xhi
  lo_le_hi := hle
  f x := henryConstant R T pRef gas liq * x
  monotone := fun _ _ _ _ hxy => mul_le_mul_of_nonneg_left hxy (henryConstant_pos hpRef).le
  delta := δ
  delta_nonneg := hδ
  assumptions := (henryDomain (xhi := xhi) hR hT hpRef hlo).val

/-- Henry-law assumptions hold throughout the input interval. -/
theorem henryActivityWindow_assumptions_on_Icc (R T pRef gas liq xlo xhi δ : ℝ)
    (hR : 0 < R) (hT : 0 < T) (hpRef : 0 < pRef)
    (hlo : 0 < xlo) (hle : xlo ≤ xhi) (hδ : 0 ≤ δ) :
    ∀ x ∈ Icc xlo xhi,
      (henryActivityWindow R T pRef gas liq xlo xhi δ hR hT hpRef hlo hle hδ).assumptions x :=
  (henryDomain hR hT hpRef hlo).property

/-- Equilibrium bounds for Henry’s law. -/
theorem henry_equilibrium_forward {R T pRef gas liq xlo xhi δ y x p : ℝ}
    (hR : 0 < R) (hT : 0 < T) (hpRef : 0 < pRef)
    (hlo : 0 < xlo) (hle : xlo ≤ xhi) (hδ : 0 ≤ δ) (hx : x ∈ Icc xlo xhi)
    (hp : 0 < p) (heq : Equilibrium R T pRef gas liq p x) (hdev : DeviationBound δ y p) :
    henryConstant R T pRef gas liq * xlo - δ ≤ y ∧
      y ≤ henryConstant R T pRef gas liq * xhi + δ := by
  have hdom := henryActivityWindow_assumptions_on_Icc R T pRef gas liq xlo xhi δ hR hT hpRef
    hlo hle hδ x hx
  rw [pressure_eq_henry_mul_activity hR hT hpRef hp hdom.2.2.2 heq] at hdev
  exact (henryActivityWindow R T pRef gas liq xlo xhi δ hR hT hpRef hlo hle hδ).forward hx hdom hdev

/-- Exclude Henry-law equilibria outside the envelope. -/
theorem henry_equilibrium_falsification {R T pRef gas liq xlo xhi δ y : ℝ}
    (hR : 0 < R) (hT : 0 < T) (hpRef : 0 < pRef)
    (hlo : 0 < xlo) (hle : xlo ≤ xhi) (hδ : 0 ≤ δ)
    (hout : y < henryConstant R T pRef gas liq * xlo - δ ∨
            henryConstant R T pRef gas liq * xhi + δ < y) :
    ¬ ∃ (x p : ℝ), x ∈ Icc xlo xhi ∧ 0 < p ∧
        Equilibrium R T pRef gas liq p x ∧ DeviationBound δ y p := by
  rintro ⟨x, p, hx, hp, heq, hd⟩
  obtain ⟨hl, hu⟩ := henry_equilibrium_forward hR hT hpRef hlo hle hδ hx hp heq hd
  exact hout.elim (not_lt_of_ge hl) (not_lt_of_ge hu)

/-- For unit Langmuir affinity and pressure in [1, 3], the error band of radius 1/12
admits a reading of 5/6 at the upper endpoint and rules out a reading of one. -/
theorem langmuir_window_witness :
    (∃ p ∈ Icc (1 : ℝ) 3, DeviationBound (1 / 12) (5 / 6) (coverage 1 p)) ∧
    ¬ ∃ p ∈ Icc (1 : ℝ) 3, DeviationBound (1 / 12) 1 (coverage 1 p) := by
  constructor
  · exact ⟨3, by norm_num, by norm_num [DeviationBound, coverage]⟩
  · apply langmuir_falsification (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    exact Or.inr (by norm_num [coverage])

/-! ## Van 't Hoff adsorption equilibrium at constant enthalpy and entropy

The equilibrium constant decreases with temperature for exothermic adsorption.
The nondecreasing case includes the constant response at zero enthalpy.
-/

section VanTHoff

open FormalChem.SurfaceAndCatalysis.AdsorptionVanHoff
  (equilibriumConstant equilibriumConstant_eq_exp equilibriumConstant_strictAntiOn)

/-- Van ’t Hoff response for nonnegative enthalpy. -/
def vanTHoffNonnegWindow (H S R Tlo Thi δ : ℝ)
    (hH : 0 ≤ H) (hR : 0 < R) (hlo : 0 < Tlo) (hle : Tlo ≤ Thi) (hδ : 0 ≤ δ) :
    MonotoneWindow where
  lo := Tlo
  hi := Thi
  lo_le_hi := hle
  f := equilibriumConstant H S R
  monotone := by
    intro a ha b hb hab
    have ha' := hlo.trans_le ha.1
    rw [equilibriumConstant_eq_exp hR ha', equilibriumConstant_eq_exp hR (hlo.trans_le hb.1),
      Real.exp_le_exp, neg_div, neg_div]
    exact add_le_add_left (neg_le_neg (div_le_div_of_nonneg_left hH (mul_pos hR ha')
      (mul_le_mul_of_nonneg_left hab hR.le))) _
  delta := δ
  delta_nonneg := hδ
  assumptions T := 0 ≤ H ∧ 0 < R ∧ 0 < T

/-- Van ’t Hoff response for exothermic equilibrium. -/
def vanTHoffExothermicWindow (H S R Tlo Thi δ : ℝ)
    (hH : H < 0) (hR : 0 < R) (hlo : 0 < Tlo) (hle : Tlo ≤ Thi) (hδ : 0 ≤ δ) :
    AntitoneWindow where
  lo := Tlo
  hi := Thi
  lo_le_hi := hle
  f := equilibriumConstant H S R
  antitone := (equilibriumConstant_strictAntiOn hR hH).antitoneOn.mono
    (fun _ ht => hlo.trans_le ht.1)
  delta := δ
  delta_nonneg := hδ
  assumptions T := H < 0 ∧ 0 < R ∧ 0 < T

variable {H S R Tlo Thi δ y T : ℝ}

/-- Equilibrium bounds for nonnegative enthalpy. -/
theorem vanTHoff_nonneg_forward
    (hH : 0 ≤ H) (hR : 0 < R) (hlo : 0 < Tlo) (hle : Tlo ≤ Thi) (hδ : 0 ≤ δ)
    (ht : T ∈ Icc Tlo Thi) (hdev : DeviationBound δ y (equilibriumConstant H S R T)) :
    equilibriumConstant H S R Tlo - δ ≤ y ∧ y ≤ equilibriumConstant H S R Thi + δ :=
  (vanTHoffNonnegWindow H S R Tlo Thi δ hH hR hlo hle hδ).forward ht
    ⟨hH, hR, hlo.trans_le ht.1⟩ hdev

/-- Exclusion criterion for nonnegative enthalpy. -/
theorem vanTHoff_nonneg_falsification
    (hH : 0 ≤ H) (hR : 0 < R) (hlo : 0 < Tlo) (hle : Tlo ≤ Thi) (hδ : 0 ≤ δ)
    (hout : y < equilibriumConstant H S R Tlo - δ ∨ equilibriumConstant H S R Thi + δ < y) :
    ¬ ∃ T ∈ Icc Tlo Thi, DeviationBound δ y (equilibriumConstant H S R T) := by
  rintro ⟨T, ht, hd⟩
  exact (vanTHoffNonnegWindow H S R Tlo Thi δ hH hR hlo hle hδ).falsification hout
    ⟨T, ht, ⟨hH, hR, hlo.trans_le ht.1⟩, hd⟩

/-- Equilibrium bounds for exothermic reactions. -/
theorem vanTHoff_exothermic_forward
    (hH : H < 0) (hR : 0 < R) (hlo : 0 < Tlo) (hle : Tlo ≤ Thi) (hδ : 0 ≤ δ)
    (ht : T ∈ Icc Tlo Thi) (hdev : DeviationBound δ y (equilibriumConstant H S R T)) :
    equilibriumConstant H S R Thi - δ ≤ y ∧ y ≤ equilibriumConstant H S R Tlo + δ :=
  (vanTHoffExothermicWindow H S R Tlo Thi δ hH hR hlo hle hδ).forward ht
    ⟨hH, hR, hlo.trans_le ht.1⟩ hdev

/-- Exclusion criterion for exothermic reactions. -/
theorem vanTHoff_exothermic_falsification
    (hH : H < 0) (hR : 0 < R) (hlo : 0 < Tlo) (hle : Tlo ≤ Thi) (hδ : 0 ≤ δ)
    (hout : y < equilibriumConstant H S R Thi - δ ∨ equilibriumConstant H S R Tlo + δ < y) :
    ¬ ∃ T ∈ Icc Tlo Thi, DeviationBound δ y (equilibriumConstant H S R T) := by
  rintro ⟨T, ht, hd⟩
  exact (vanTHoffExothermicWindow H S R Tlo Thi δ hH hR hlo hle hδ).falsification hout
    ⟨T, ht, ⟨hH, hR, hlo.trans_le ht.1⟩, hd⟩

end VanTHoff

/-! ## Clausius–Clapeyron vapour pressure

Ideal vapour coexistence supplies positive absolute temperature, pressure and gas
constant throughout the interval. The molar latent heat may vary with temperature.
-/

section ClausiusClapeyron

open Chemlib.Thermodynamics.PhaseCoexistence (Phases jump molarEnthalpy)
open Chemlib.Thermodynamics.ClapeyronEquation (IdealVapourAt vapour_pressure_strictMonoOn)

/-- Vapor pressure window from the Clausius–Clapeyron law. -/
def clausiusClapeyronWindow (ph : Phases) (p : ℝ → ℝ) (R Tlo Thi δ : ℝ)
    (hle : Tlo ≤ Thi) (hδ : 0 ≤ δ)
    (hv : ∀ t ∈ Icc Tlo Thi, IdealVapourAt ph p R t)
    (hL : ∀ t ∈ Icc Tlo Thi, 0 < jump molarEnthalpy ph (t, p t)) : MonotoneWindow where
  lo := Tlo
  hi := Thi
  lo_le_hi := hle
  f := p
  monotone := (vapour_pressure_strictMonoOn (convex_Icc Tlo Thi)
    (fun t ht => (hv t ht).pressure_diff.continuousAt.continuousWithinAt)
    (fun t ht => hv t (interior_subset ht)) (fun t ht => hL t (interior_subset ht))).monotoneOn
  delta := δ
  delta_nonneg := hδ
  assumptions t := IdealVapourAt ph p R t ∧ 0 < jump molarEnthalpy ph (t, p t)

variable {ph : Phases} {p : ℝ → ℝ} {R Tlo Thi δ y T : ℝ}

/-- Vapor pressure bounds from a temperature interval. -/
theorem clausiusClapeyron_forward (hle : Tlo ≤ Thi) (hδ : 0 ≤ δ)
    (hv : ∀ t ∈ Icc Tlo Thi, IdealVapourAt ph p R t)
    (hL : ∀ t ∈ Icc Tlo Thi, 0 < jump molarEnthalpy ph (t, p t))
    (ht : T ∈ Icc Tlo Thi) (hdev : DeviationBound δ y (p T)) :
    p Tlo - δ ≤ y ∧ y ≤ p Thi + δ :=
  (clausiusClapeyronWindow ph p R Tlo Thi δ hle hδ hv hL).forward ht ⟨hv T ht, hL T ht⟩ hdev

/-- Exclude temperatures using measured vapor pressure. -/
theorem clausiusClapeyron_falsification (hle : Tlo ≤ Thi) (hδ : 0 ≤ δ)
    (hv : ∀ t ∈ Icc Tlo Thi, IdealVapourAt ph p R t)
    (hL : ∀ t ∈ Icc Tlo Thi, 0 < jump molarEnthalpy ph (t, p t))
    (hout : y < p Tlo - δ ∨ p Thi + δ < y) :
    ¬ ∃ T ∈ Icc Tlo Thi, DeviationBound δ y (p T) := by
  rintro ⟨T, ht, hd⟩
  exact (clausiusClapeyronWindow ph p R Tlo Thi δ hle hδ hv hL).falsification hout
    ⟨T, ht, ⟨hv T ht, hL T ht⟩, hd⟩

end ClausiusClapeyron

/-! ## Michaelis–Menten saturation as a function of free substrate

Setting both inhibitor loads to zero recovers the quasi-steady concentration
of the active complex. The turnover rate increases with this concentration.
-/

section MichaelisMenten

open FormalChem.Biochemistry.QSSA (MMParams cQSS cQSS_strictMonoOn)
open FormalChem.Kinetics.EnzymeInhibition
  (rate velocity active_complex_eq populations_equilibrium)

private theorem uninhibited_rate_eq (P : MMParams) {s : ℝ} (hs : 0 ≤ s) :
    rate P s 0 0 = P.k2 * cQSS P s := by
  unfold rate velocity
  rw [active_complex_eq P (populations_equilibrium P hs le_rfl le_rfl) hs le_rfl le_rfl]
  simp [cQSS]

/-- Michaelis–Menten response over a substrate interval. -/
def michaelisMentenWindow (P : MMParams) (slo shi δ : ℝ)
    (hlo : 0 ≤ slo) (hle : slo ≤ shi) (hδ : 0 ≤ δ) : MonotoneWindow where
  lo := slo
  hi := shi
  lo_le_hi := hle
  f s := rate P s 0 0
  monotone := by
    intro a ha b hb hab
    have ha' := hlo.trans ha.1
    have hb' := hlo.trans hb.1
    change rate P a 0 0 ≤ rate P b 0 0
    rw [uninhibited_rate_eq P ha', uninhibited_rate_eq P hb']
    exact mul_le_mul_of_nonneg_left ((cQSS_strictMonoOn P).monotoneOn ha' hb' hab) P.hk2.le
  delta := δ
  delta_nonneg := hδ
  assumptions s := 0 ≤ s

/-- Velocity bounds from a substrate interval. -/
theorem michaelisMenten_forward {P : MMParams} {slo shi δ y s : ℝ}
    (hlo : 0 ≤ slo) (hle : slo ≤ shi) (hδ : 0 ≤ δ)
    (hs : s ∈ Icc slo shi) (hdev : DeviationBound δ y (rate P s 0 0)) :
    rate P slo 0 0 - δ ≤ y ∧ y ≤ rate P shi 0 0 + δ :=
  (michaelisMentenWindow P slo shi δ hlo hle hδ).forward hs (hlo.trans hs.1) hdev

/-- Exclude substrate levels using a velocity measurement. -/
theorem michaelisMenten_falsification {P : MMParams} {slo shi δ y : ℝ}
    (hlo : 0 ≤ slo) (hle : slo ≤ shi) (hδ : 0 ≤ δ)
    (hout : y < rate P slo 0 0 - δ ∨ rate P shi 0 0 + δ < y) :
    ¬ ∃ s ∈ Icc slo shi, DeviationBound δ y (rate P s 0 0) := by
  rintro ⟨s, hs, hd⟩
  exact (michaelisMentenWindow P slo shi δ hlo hle hδ).falsification hout
    ⟨s, hs, hlo.trans hs.1, hd⟩

end MichaelisMenten

/-! ## Debye–Hückel limiting law for the mean activity coefficient

The decimal logarithm of the mean activity coefficient has slope
`-A * |zp * zm|` in the square root of ionic strength. The caller specifies
the upper limit `Imax` of the dilute regime. The window may include zero
ionic strength, where the limiting law gives a log coefficient of zero.
-/

section DebyeHuckel

open FormalChem.AnalyticalChemistry.ActivityCoefficientsDebyeHuckel (limitingLogMean)

/-- Debye–Hückel response over an ionic-strength interval. -/
def debyeHuckelWindow (A zp zm Ilo Ihi Imax δ : ℝ)
    (hA : 0 < A) (hp : 0 < zp) (hm : zm < 0)
    (hlo : 0 ≤ Ilo) (hle : Ilo ≤ Ihi) (hhi : Ihi ≤ Imax) (hδ : 0 ≤ δ) : AntitoneWindow where
  lo := Ilo
  hi := Ihi
  lo_le_hi := hle
  f := limitingLogMean A zp zm
  antitone := by
    suffices h : StrictAntiOn (limitingLogMean A zp zm) (Icc 0 Imax) from
      h.antitoneOn.mono (Icc_subset_Icc hlo hhi)
    intro a ha b _ hab
    have hslope : -A * |zp * zm| < 0 :=
      mul_neg_of_neg_of_pos (neg_lt_zero.mpr hA) (abs_pos.mpr (mul_ne_zero hp.ne' hm.ne))
    exact mul_lt_mul_of_neg_left (Real.sqrt_lt_sqrt ha.1 hab) hslope
  delta := δ
  delta_nonneg := hδ
  assumptions I := 0 < A ∧ 0 < zp ∧ zm < 0 ∧ I ∈ Icc 0 Imax

variable {A zp zm Ilo Ihi Imax δ y I : ℝ}

/-- Activity bounds from ionic-strength bounds. -/
theorem debyeHuckel_forward (hA : 0 < A) (hp : 0 < zp) (hm : zm < 0)
    (hlo : 0 ≤ Ilo) (hle : Ilo ≤ Ihi) (hhi : Ihi ≤ Imax) (hδ : 0 ≤ δ)
    (hI : I ∈ Icc Ilo Ihi) (hdev : DeviationBound δ y (limitingLogMean A zp zm I)) :
    limitingLogMean A zp zm Ihi - δ ≤ y ∧ y ≤ limitingLogMean A zp zm Ilo + δ :=
  (debyeHuckelWindow A zp zm Ilo Ihi Imax δ hA hp hm hlo hle hhi hδ).forward hI
    ⟨hA, hp, hm, hlo.trans hI.1, hI.2.trans hhi⟩ hdev

/-- Exclude ionic strengths using an activity measurement. -/
theorem debyeHuckel_falsification (hA : 0 < A) (hp : 0 < zp) (hm : zm < 0)
    (hlo : 0 ≤ Ilo) (hle : Ilo ≤ Ihi) (hhi : Ihi ≤ Imax) (hδ : 0 ≤ δ)
    (hout : y < limitingLogMean A zp zm Ihi - δ ∨ limitingLogMean A zp zm Ilo + δ < y) :
    ¬ ∃ I ∈ Icc Ilo Ihi, DeviationBound δ y (limitingLogMean A zp zm I) := by
  rintro ⟨I, hI, hd⟩
  exact (debyeHuckelWindow A zp zm Ilo Ihi Imax δ hA hp hm hlo hle hhi hδ).falsification hout
    ⟨I, hI, ⟨hA, hp, hm, hlo.trans hI.1, hI.2.trans hhi⟩, hd⟩

end DebyeHuckel

/-! ## BET coverage on a low-pressure interval

The chosen relative pressures lie strictly between zero and saturation.
Coverage is measured in monolayer units and can exceed one.
-/

section BET

open FormalChem.SurfaceAndCatalysis

/-- BET response over a pressure interval. -/
def betPressureWindow (c xlo xhi δ : ℝ)
    (hc : 0 < c) (hlo : 0 < xlo) (hle : xlo ≤ xhi) (hhi : xhi < 1) (hδ : 0 ≤ δ) :
    MonotoneWindow where
  lo := xlo
  hi := xhi
  lo_le_hi := hle
  f := BETIsotherm.coverage c
  monotone := (BETIsotherm.coverage_strictMonoOn hc).monotoneOn.mono
    (fun _ hx => ⟨hlo.trans_le hx.1, hx.2.trans_lt hhi⟩)
  delta := δ
  delta_nonneg := hδ
  assumptions x := 0 < c ∧ x ∈ Ioo 0 1

/-- BET adsorption bounds from pressure bounds. -/
theorem bet_forward {c xlo xhi δ y x : ℝ}
    (hc : 0 < c) (hlo : 0 < xlo) (hle : xlo ≤ xhi) (hhi : xhi < 1) (hδ : 0 ≤ δ)
    (hx : x ∈ Icc xlo xhi) (hdev : DeviationBound δ y (BETIsotherm.coverage c x)) :
    BETIsotherm.coverage c xlo - δ ≤ y ∧ y ≤ BETIsotherm.coverage c xhi + δ :=
  (betPressureWindow c xlo xhi δ hc hlo hle hhi hδ).forward hx
    ⟨hc, hlo.trans_le hx.1, hx.2.trans_lt hhi⟩ hdev

/-- Exclude BET pressures using an adsorption measurement. -/
theorem bet_falsification {c xlo xhi δ y : ℝ}
    (hc : 0 < c) (hlo : 0 < xlo) (hle : xlo ≤ xhi) (hhi : xhi < 1) (hδ : 0 ≤ δ)
    (hout : y < BETIsotherm.coverage c xlo - δ ∨ BETIsotherm.coverage c xhi + δ < y) :
    ¬ ∃ x ∈ Icc xlo xhi, DeviationBound δ y (BETIsotherm.coverage c x) := by
  rintro ⟨x, hx, hd⟩
  exact (betPressureWindow c xlo xhi δ hc hlo hle hhi hδ).falsification hout
    ⟨x, hx, ⟨hc, hlo.trans_le hx.1, hx.2.trans_lt hhi⟩, hd⟩

end BET

end
end FormalChem.Composition.ExperimentalFalsification
