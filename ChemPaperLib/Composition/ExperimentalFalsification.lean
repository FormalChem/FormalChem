import ChemPaperLib.Kinetics.ArrheniusLaw
import ChemPaperLib.Electrochemistry.NernstEquation
import ChemPaperLib.SurfaceAndCatalysis.LangmuirIsotherm
import ChemPaperLib.ChemicalEngineering.HenryLaw
import Mathlib.Topology.Order.IntermediateValue

/-!
# Experimental falsification on a parameter interval

An observation within absolute error `δ` of a prediction lies in the endpoint envelope
enlarged by `δ` on both sides. The order of the endpoints depends on the direction of
monotonicity. If the response is continuous and the model assumptions hold throughout
the interval, every observation in the enlarged envelope can be realized with that error.
Continuity matters: a monotone step from zero to one misses one half at zero tolerance.
-/

namespace ChemPaperLib.Composition.ExperimentalFalsification

open Set
open ChemPaperLib.Kinetics.ArrheniusLaw (arrhenius arrhenius_strictMonoOn_of_pos)
open ChemPaperLib.Electrochemistry.NernstEquation (nernst nernst_strictAntiOn)
open ChemPaperLib.SurfaceAndCatalysis.LangmuirIsotherm (coverage coverage_strictMonoOn)
open ChemPaperLib.ChemicalEngineering.HenryLaw
  (Equilibrium henryConstant henryConstant_pos pressure_eq_henry_mul_activity)

noncomputable section

/-- The observation `y` differs from the prediction `f` by at most `δ`. -/
def DeviationBound (δ y f : ℝ) : Prop := |y - f| ≤ δ

theorem forward_envelope_of_bounds {lo hi L U δ y : ℝ} {f : ℝ → ℝ} {P : ℝ → Prop}
    (hbounds : ∀ p ∈ Icc lo hi, P p → L ≤ f p ∧ f p ≤ U)
    {p : ℝ} (hp : p ∈ Icc lo hi) (hP : P p) (hdev : DeviationBound δ y (f p)) :
    L - δ ≤ y ∧ y ≤ U + δ := by
  obtain ⟨hl, hu⟩ := hbounds p hp hP
  obtain ⟨hd₁, hd₂⟩ := abs_le.mp hdev
  constructor <;> linarith

theorem falsification_of_outside_bounds {lo hi L U δ y : ℝ} {f : ℝ → ℝ} {P : ℝ → Prop}
    (hbounds : ∀ p ∈ Icc lo hi, P p → L ≤ f p ∧ f p ≤ U)
    (hout : y < L - δ ∨ U + δ < y) :
    ¬ ∃ p ∈ Icc lo hi, P p ∧ DeviationBound δ y (f p) := by
  rintro ⟨p, hp, hP, hdev⟩
  obtain ⟨hl, hu⟩ := forward_envelope_of_bounds hbounds hp hP hdev
  exact hout.elim (not_lt_of_ge hl) (not_lt_of_ge hu)

structure MonotoneWindow where
  lo : ℝ
  hi : ℝ
  lo_le_hi : lo ≤ hi
  f : ℝ → ℝ
  monotone : MonotoneOn f (Icc lo hi)
  delta : ℝ
  delta_nonneg : 0 ≤ delta
  assumptions : ℝ → Prop

structure AntitoneWindow where
  lo : ℝ
  hi : ℝ
  lo_le_hi : lo ≤ hi
  f : ℝ → ℝ
  antitone : AntitoneOn f (Icc lo hi)
  delta : ℝ
  delta_nonneg : 0 ≤ delta
  assumptions : ℝ → Prop

private theorem MonotoneWindow.bounds (W : MonotoneWindow) (p : ℝ) (hp : p ∈ Icc W.lo W.hi) :
    W.f W.lo ≤ W.f p ∧ W.f p ≤ W.f W.hi :=
  ⟨W.monotone (left_mem_Icc.mpr W.lo_le_hi) hp hp.1,
    W.monotone hp (right_mem_Icc.mpr W.lo_le_hi) hp.2⟩

private theorem AntitoneWindow.bounds (W : AntitoneWindow) (p : ℝ) (hp : p ∈ Icc W.lo W.hi) :
    W.f W.hi ≤ W.f p ∧ W.f p ≤ W.f W.lo :=
  ⟨W.antitone hp (right_mem_Icc.mpr W.lo_le_hi) hp.2,
    W.antitone (left_mem_Icc.mpr W.lo_le_hi) hp hp.1⟩

theorem MonotoneWindow.forward (W : MonotoneWindow) {y p : ℝ}
    (hp : p ∈ Icc W.lo W.hi) (hP : W.assumptions p) (hdev : DeviationBound W.delta y (W.f p)) :
    W.f W.lo - W.delta ≤ y ∧ y ≤ W.f W.hi + W.delta :=
  forward_envelope_of_bounds (fun q hq _ => W.bounds q hq) hp hP hdev

theorem MonotoneWindow.falsification (W : MonotoneWindow) {y : ℝ}
    (hout : y < W.f W.lo - W.delta ∨ W.f W.hi + W.delta < y) :
    ¬ ∃ p ∈ Icc W.lo W.hi, W.assumptions p ∧ DeviationBound W.delta y (W.f p) :=
  falsification_of_outside_bounds (fun q hq _ => W.bounds q hq) hout

theorem AntitoneWindow.forward (W : AntitoneWindow) {y p : ℝ}
    (hp : p ∈ Icc W.lo W.hi) (hP : W.assumptions p) (hdev : DeviationBound W.delta y (W.f p)) :
    W.f W.hi - W.delta ≤ y ∧ y ≤ W.f W.lo + W.delta :=
  forward_envelope_of_bounds (fun q hq _ => W.bounds q hq) hp hP hdev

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

theorem MonotoneWindow.realizable_of_continuous (W : MonotoneWindow)
    (hcont : ContinuousOn W.f (Icc W.lo W.hi)) (hass : ∀ p ∈ Icc W.lo W.hi, W.assumptions p)
    {y : ℝ} (hy : y ∈ Icc (W.f W.lo - W.delta) (W.f W.hi + W.delta)) :
    ∃ p ∈ Icc W.lo W.hi, W.assumptions p ∧ DeviationBound W.delta y (W.f p) :=
  realizable_of_image (W.bounds _ (right_mem_Icc.mpr W.lo_le_hi)).1 W.delta_nonneg
    (intermediate_value_Icc W.lo_le_hi hcont) hass hy

theorem AntitoneWindow.realizable_of_continuous (W : AntitoneWindow)
    (hcont : ContinuousOn W.f (Icc W.lo W.hi)) (hass : ∀ p ∈ Icc W.lo W.hi, W.assumptions p)
    {y : ℝ} (hy : y ∈ Icc (W.f W.hi - W.delta) (W.f W.lo + W.delta)) :
    ∃ p ∈ Icc W.lo W.hi, W.assumptions p ∧ DeviationBound W.delta y (W.f p) :=
  realizable_of_image (W.bounds _ (left_mem_Icc.mpr W.lo_le_hi)).1 W.delta_nonneg
    (intermediate_value_Icc' W.lo_le_hi hcont) hass hy

/-! ## Arrhenius rate as a function of activation energy or temperature -/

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

theorem arrhenius_energy_forward {A R T Ea_lo Ea_hi δ y Ea : ℝ}
    (hA : 0 < A) (hR : 0 < R) (hT : 0 < T)
    (hlo : 0 < Ea_lo) (hle : Ea_lo ≤ Ea_hi) (hδ : 0 ≤ δ)
    (hp : Ea ∈ Icc Ea_lo Ea_hi) (hdev : DeviationBound δ y (arrhenius A Ea R T)) :
    arrhenius A Ea_hi R T - δ ≤ y ∧ y ≤ arrhenius A Ea_lo R T + δ :=
  (arrheniusEnergyWindow A R T Ea_lo Ea_hi δ hA hR hT hlo hle hδ).forward hp
    ⟨hA, hR, hT, hlo.trans_le hp.1⟩ hdev

theorem arrhenius_energy_falsification {A R T Ea_lo Ea_hi δ y : ℝ}
    (hA : 0 < A) (hR : 0 < R) (hT : 0 < T)
    (hlo : 0 < Ea_lo) (hle : Ea_lo ≤ Ea_hi) (hδ : 0 ≤ δ)
    (hout : y < arrhenius A Ea_hi R T - δ ∨ arrhenius A Ea_lo R T + δ < y) :
    ¬ ∃ Ea ∈ Icc Ea_lo Ea_hi, DeviationBound δ y (arrhenius A Ea R T) := by
  rintro ⟨Ea, hp, hd⟩
  exact (arrheniusEnergyWindow A R T Ea_lo Ea_hi δ hA hR hT hlo hle hδ).falsification hout
    ⟨Ea, hp, ⟨hA, hR, hT, hlo.trans_le hp.1⟩, hd⟩

theorem arrhenius_temp_forward {A Ea R T_lo T_hi δ y T : ℝ}
    (hA : 0 < A) (hEa : 0 < Ea) (hR : 0 < R)
    (hlo : 0 < T_lo) (hle : T_lo ≤ T_hi) (hδ : 0 ≤ δ)
    (hp : T ∈ Icc T_lo T_hi) (hdev : DeviationBound δ y (arrhenius A Ea R T)) :
    arrhenius A Ea R T_lo - δ ≤ y ∧ y ≤ arrhenius A Ea R T_hi + δ :=
  (arrheniusTempWindow A Ea R T_lo T_hi δ hA hEa hR hlo hle hδ).forward hp
    ⟨hA, hEa, hR, hlo.trans_le hp.1⟩ hdev

theorem arrhenius_temp_falsification {A Ea R T_lo T_hi δ y : ℝ}
    (hA : 0 < A) (hEa : 0 < Ea) (hR : 0 < R)
    (hlo : 0 < T_lo) (hle : T_lo ≤ T_hi) (hδ : 0 ≤ δ)
    (hout : y < arrhenius A Ea R T_lo - δ ∨ arrhenius A Ea R T_hi + δ < y) :
    ¬ ∃ T ∈ Icc T_lo T_hi, DeviationBound δ y (arrhenius A Ea R T) := by
  rintro ⟨T, hp, hd⟩
  exact (arrheniusTempWindow A Ea R T_lo T_hi δ hA hEa hR hlo hle hδ).falsification hout
    ⟨T, hp, ⟨hA, hEa, hR, hlo.trans_le hp.1⟩, hd⟩

/-! ## Nernst potential as a function of the reaction quotient -/

def nernstQuotientWindow (E0 R T n F qlo qhi δ : ℝ)
    (hR : 0 < R) (hT : 0 < T) (hn : 0 < n) (hF : 0 < F)
    (hlo : 0 < qlo) (hle : qlo ≤ qhi) (hδ : 0 ≤ δ) : AntitoneWindow where
  lo := qlo
  hi := qhi
  lo_le_hi := hle
  f := nernst E0 R T n F
  antitone := (nernst_strictAntiOn (mul_pos hR hT) (mul_pos hn hF)).antitoneOn.mono
    (fun _ hp => hlo.trans_le hp.1)
  delta := δ
  delta_nonneg := hδ
  assumptions Q := 0 < R ∧ 0 < T ∧ 0 < n ∧ 0 < F ∧ 0 < Q

theorem nernst_forward {E0 R T n F qlo qhi δ y Q : ℝ}
    (hR : 0 < R) (hT : 0 < T) (hn : 0 < n) (hF : 0 < F)
    (hlo : 0 < qlo) (hle : qlo ≤ qhi) (hδ : 0 ≤ δ)
    (hp : Q ∈ Icc qlo qhi) (hdev : DeviationBound δ y (nernst E0 R T n F Q)) :
    nernst E0 R T n F qhi - δ ≤ y ∧ y ≤ nernst E0 R T n F qlo + δ :=
  (nernstQuotientWindow E0 R T n F qlo qhi δ hR hT hn hF hlo hle hδ).forward hp
    ⟨hR, hT, hn, hF, hlo.trans_le hp.1⟩ hdev

theorem nernst_falsification {E0 R T n F qlo qhi δ y : ℝ}
    (hR : 0 < R) (hT : 0 < T) (hn : 0 < n) (hF : 0 < F)
    (hlo : 0 < qlo) (hle : qlo ≤ qhi) (hδ : 0 ≤ δ)
    (hout : y < nernst E0 R T n F qhi - δ ∨ nernst E0 R T n F qlo + δ < y) :
    ¬ ∃ Q ∈ Icc qlo qhi, DeviationBound δ y (nernst E0 R T n F Q) := by
  rintro ⟨Q, hp, hd⟩
  exact (nernstQuotientWindow E0 R T n F qlo qhi δ hR hT hn hF hlo hle hδ).falsification hout
    ⟨Q, hp, ⟨hR, hT, hn, hF, hlo.trans_le hp.1⟩, hd⟩

/-! ## Langmuir coverage as a function of pressure -/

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

theorem langmuir_forward {K plo phi δ y p : ℝ}
    (hK : 0 < K) (hlo : 0 < plo) (hle : plo ≤ phi) (hδ : 0 ≤ δ)
    (hp : p ∈ Icc plo phi) (hdev : DeviationBound δ y (coverage K p)) :
    coverage K plo - δ ≤ y ∧ y ≤ coverage K phi + δ :=
  (langmuirPressureWindow K plo phi δ hK hlo hle hδ).forward hp ⟨hK, hlo.trans_le hp.1⟩ hdev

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

def henryActivityWindow (R T pRef gas liq xlo xhi δ : ℝ)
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

theorem henryActivityWindow_assumptions_on_Icc (R T pRef gas liq xlo xhi δ : ℝ)
    (hR : 0 < R) (hT : 0 < T) (hpRef : 0 < pRef)
    (hlo : 0 < xlo) (hle : xlo ≤ xhi) (hδ : 0 ≤ δ) :
    ∀ x ∈ Icc xlo xhi,
      (henryActivityWindow R T pRef gas liq xlo xhi δ hR hT hpRef hlo hle hδ).assumptions x :=
  (henryDomain hR hT hpRef hlo).property

theorem henry_equilibrium_forward {R T pRef gas liq xlo xhi δ y x p : ℝ}
    (hR : 0 < R) (hT : 0 < T) (hpRef : 0 < pRef)
    (hlo : 0 < xlo) (hle : xlo ≤ xhi) (hδ : 0 ≤ δ) (hx : x ∈ Icc xlo xhi)
    (hp : 0 < p) (heq : Equilibrium R T pRef gas liq p x) (hdev : DeviationBound δ y p) :
    henryConstant R T pRef gas liq * xlo - δ ≤ y ∧ y ≤ henryConstant R T pRef gas liq * xhi + δ := by
  have hdom := henryActivityWindow_assumptions_on_Icc R T pRef gas liq xlo xhi δ hR hT hpRef
    hlo hle hδ x hx
  rw [pressure_eq_henry_mul_activity hR hT hpRef hp hdom.2.2.2 heq] at hdev
  exact (henryActivityWindow R T pRef gas liq xlo xhi δ hR hT hpRef hlo hle hδ).forward hx hdom hdev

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

end
end ChemPaperLib.Composition.ExperimentalFalsification
