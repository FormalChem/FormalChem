module

public import Chemlib.Electrochemistry.GouyChapman
public import Mathlib.Analysis.RCLike.Sqrt
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Asymptotics.Lemmas

/-!
# Impedance of a blocking cylindrical pore

The uniform electrolyte has axial resistance per length `R = ρ/(πr²)`.
Linearization at the wall bias gives shunt capacitance per length `C = 2πr Cdl`.
The phasor convention is exp(+iωt), and positive current flows towards the
blocking bottom. The finite interval has prescribed mouth voltage and zero
bottom current.

Scope note: The cross section and wetted perimeter enter differently.
Their product in `RC = 2ρ Cdl/r` cancels π, whereas their ratio in
`R/C = ρ/(2π²r³ Cdl)` retains π² and r³. Taking the positive-real-part
square roots gives the propagation constant and characteristic impedance.
The low-frequency pole uses the full wall area 2πrL and the finite real
correction is one third of the axial resistance.

Reference: R. de Levie, On porous electrodes in electrolyte solutions:
I. Capacitance effects, Electrochimica Acta 8 (1963), 751–780.

## Physical Scope
- Quantities use the units and types declared by this module.
- Positivity and regularity hypotheses mark its admissible regime.
- Equations follow the stated coordinates and constitutive conventions.
- Results cover the finite or asymptotic regime in their hypotheses.
- Behavior outside those hypotheses is not inferred by these results.
-/

@[expose] public section

namespace FormalChem.Electrochemistry.PorousElectrodeImpedance

noncomputable section
open Chemlib.Electrochemistry
open Filter Set Complex
open scoped Topology

/-- Cylindrical pore geometry and electrical parameters. -/
structure Pore where
  /-- Internal pore radius. -/
  radius : ℝ
  /-- Distance from the mouth to the blocking end. -/
  length : ℝ
  /-- Electrolyte resistivity. -/
  rho : ℝ
  /-- Double-layer capacitance per unit wall area. -/
  cdl : ℝ
  radius_pos : 0 < radius
  length_pos : 0 < length
  rho_pos : 0 < rho
  cdl_pos : 0 < cdl

variable (p : Pore)

/-- Axial electrolyte resistance per unit length. -/
def resistance : ℝ := p.rho / (Real.pi * p.radius ^ 2)
/-- Double-layer capacitance per unit length. -/
def capacitance : ℝ := 2 * Real.pi * p.radius * p.cdl
/-- Double-layer capacitance of the entire pore wall. -/
def totalCapacitance : ℝ := (2 * Real.pi * p.radius * p.length) * p.cdl

private theorem res_pos : 0 < resistance p :=
  div_pos p.rho_pos (mul_pos Real.pi_pos (sq_pos_of_pos p.radius_pos))

private theorem cap_pos : 0 < capacitance p :=
  mul_pos (mul_pos (mul_pos two_pos Real.pi_pos) p.radius_pos) p.cdl_pos

private def scale : ℝ := √(p.rho * p.cdl / p.radius)

private theorem scale_pos : 0 < scale p :=
  Real.sqrt_pos.2 (div_pos (mul_pos p.rho_pos p.cdl_pos) p.radius_pos)

private def rate (w : ℝ) : ℝ := scale p * √w

private theorem rate_pos {w : ℝ} (hw : 0 < w) : 0 < rate p w :=
  mul_pos (scale_pos p) (Real.sqrt_pos.2 hw)

/-- Complex propagation constant of the transmission line. -/
@[no_expose] def gamma (w : ℝ) : ℂ := (rate p w : ℂ) * (1 + I)
/-- Characteristic impedance of the pore. -/
def characteristic (w : ℝ) : ℂ := resistance p / gamma p w
/-- Complex hyperbolic cotangent. -/
def coth (z : ℂ) : ℂ := cosh z / sinh z
/-- Input impedance of the finite blocking pore. -/
def impedance (w : ℝ) : ℂ := characteristic p w * coth (gamma p w * p.length)
/-- Inverse spatial attenuation rate. -/
def penetrationDepth (w : ℝ) : ℝ := 1 / (gamma p w).re

private theorem gamma_re (w : ℝ) : (gamma p w).re = rate p w := by simp [gamma]

private theorem gamma_ne {w : ℝ} (hw : 0 < w) : gamma p w ≠ 0 := by
  intro h
  exact (rate_pos p hw).ne' (by simpa [gamma_re] using congrArg re h)

/-- The distributed RC product simplifies in terms of the pore radius. -/
theorem line_product : resistance p * capacitance p = 2 * (p.rho * p.cdl / p.radius) := by
  unfold resistance capacitance
  field_simp [p.radius_pos.ne', Real.pi_ne_zero]

/-- The propagation constant satisfies the transmission line dispersion relation. -/
theorem gamma_sq {w : ℝ} (hw : 0 < w) :
    gamma p w ^ 2 = I * w * resistance p * capacitance p := by
  have hs : rate p w ^ 2 = (p.rho * p.cdl / p.radius) * w := by
    rw [rate, scale, mul_pow, Real.sq_sqrt (div_pos (mul_pos p.rho_pos p.cdl_pos) p.radius_pos).le,
      Real.sq_sqrt hw.le]
  rw [gamma, mul_pow, ← ofReal_pow, hs, show ((1 : ℂ) + I)^2 = 2 * I by
    rw [add_sq, I_sq]; ring]
  rw [mul_assoc (I * _), ← ofReal_mul, line_product]
  push_cast
  ring

private theorem sqrt_of_sq_re_pos {z a : ℂ} (h : z ^ 2 = a) (hz : 0 < z.re) :
    z = a.sqrt := by
  have ha : a.sqrt ^ 2 = a := by simp [Complex.sqrt]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (h.trans ha.symm) with e | e
  · exact e
  · have hpos : 0 ≤ a.sqrt.re := by rw [Complex.sqrt, cpow_inv_two_re]; positivity
    rw [e, neg_re] at hz
    linarith

private theorem characteristic_ray {w : ℝ} (hw : 0 < w) :
    characteristic p w = ((resistance p / (2 * rate p w) : ℝ) : ℂ) * (1 - I) := by
  unfold characteristic
  apply (div_eq_iff (gamma_ne p hw)).2
  push_cast
  rw [gamma]
  field_simp [ofReal_ne_zero.mpr (rate_pos p hw).ne']
  ring_nf
  simp [I_sq]
  ring

/-- Propagation constant in terms of pore geometry and material properties. -/
theorem gamma_closed_form {w : ℝ} (hw : 0 < w) :
    gamma p w = Complex.sqrt (2 * I * w * p.rho * p.cdl / p.radius) := by
  apply sqrt_of_sq_re_pos _ (by rw [gamma_re]; exact rate_pos p hw)
  rw [gamma_sq p hw, mul_assoc (I * _), ← ofReal_mul, line_product]
  push_cast
  ring

/-- Characteristic impedance in terms of pore geometry and material properties. -/
theorem characteristic_closed_form {w : ℝ} (hw : 0 < w) :
    characteristic p w = Complex.sqrt ((p.rho : ℂ) /
      (2 * (Real.pi : ℂ)^2 * (p.radius : ℂ)^3 * I * w * p.cdl)) := by
  apply sqrt_of_sq_re_pos
  · rw [characteristic, div_pow, gamma_sq p hw, resistance, capacitance]
    push_cast
    field_simp [ofReal_ne_zero.mpr p.radius_pos.ne', ofReal_ne_zero.mpr Real.pi_ne_zero,
      ofReal_ne_zero.mpr p.rho_pos.ne', ofReal_ne_zero.mpr p.cdl_pos.ne',
      ofReal_ne_zero.mpr hw.ne', I_ne_zero]
  · rw [characteristic_ray p hw, re_ofReal_mul]
    simpa using div_pos (res_pos p) (mul_pos two_pos (rate_pos p hw))

/-- Explicit impedance of a cylindrical pore. -/
theorem impedance_closed_form {w : ℝ} (hw : 0 < w) :
    impedance p w = Complex.sqrt ((p.rho : ℂ) /
      (2 * (Real.pi : ℂ)^2 * (p.radius : ℂ)^3 * I * w * p.cdl)) *
      coth (Complex.sqrt (2 * I * w * p.rho * p.cdl / p.radius) * p.length) := by
  rw [impedance, characteristic_closed_form p hw, gamma_closed_form p hw]

/-- Gouy–Chapman small-signal wall capacitance at the imposed DC bias. -/
def atBias (q : GouyChapman.Parameters) (bias : ℝ) : Pore :=
  { p with
    cdl := GouyChapman.differentialCapacitance q bias
    cdl_pos := by
      rw [GouyChapman.differentialCapacitance_eq]
      exact mul_pos (mul_pos q.ε_pos (GouyChapman.kappa_pos q)) (Real.cosh_pos _) }

/-- Bias dependence of the total Gouy–Chapman capacitance. -/
theorem totalCapacitance_at_bias (q : GouyChapman.Parameters) (bias : ℝ) :
    totalCapacitance (atBias p q bias) = (2 * Real.pi * p.radius * p.length) *
      (q.ε * GouyChapman.kappa q * Real.cosh (q.z * q.F * bias / (2 * q.R * q.T))) := by
  simp [totalCapacitance, atBias, GouyChapman.differentialCapacitance_eq]

/-- Total Gouy–Chapman capacitance at zero bias. -/
theorem totalCapacitance_zero_bias (q : GouyChapman.Parameters) :
    totalCapacitance (atBias p q 0) = (2 * Real.pi * p.radius * p.length) *
      (q.ε * GouyChapman.kappa q) := by
  simp [totalCapacitance, atBias, GouyChapman.differentialCapacitance_zero]

private theorem hyperbolic_ne {z : ℂ} (hz : 0 < z.re) : cosh z ≠ 0 ∧ sinh z ≠ 0 := by
  have hn : ‖exp (-z)‖ < ‖exp z‖ := by
    rw [norm_exp, norm_exp, neg_re]
    exact Real.exp_lt_exp.mpr (by linarith)
  constructor
  · intro h
    have e : exp z = -exp (-z) := eq_neg_of_add_eq_zero_left (by simpa [cosh] using h)
    exact hn.ne' (by rw [e, norm_neg])
  · intro h
    have e : exp z = exp (-z) := by simpa [sinh, sub_eq_zero] using h
    exact hn.ne' (congrArg norm e)

private theorem mouth_ne {w : ℝ} (hw : 0 < w) :
    cosh (gamma p w * p.length) ≠ 0 ∧ sinh (gamma p w * p.length) ≠ 0 := by
  apply hyperbolic_ne
  simpa [mul_re, gamma_re] using mul_pos (rate_pos p hw) p.length_pos

/-- Voltage and axial voltage gradient share the same reflected-wave kernel. -/
def potential (w : ℝ) (v : ℂ) (x : ℝ) : ℂ :=
  (v / cosh (gamma p w * p.length)) * cosh (gamma p w * (p.length - (x : ℂ)))

private def slope (w : ℝ) (v : ℂ) (x : ℝ) : ℂ :=
  -(v / cosh (gamma p w * p.length)) * gamma p w * sinh (gamma p w * (p.length - (x : ℂ)))

/-- Axial current obtained from the gradient of the potential. -/
def current (w : ℝ) (v : ℂ) (x : ℝ) : ℂ := -deriv (potential p w v) x / resistance p

private theorem kernel_derivs (g : ℂ) (a x : ℝ) :
    HasDerivAt (fun t : ℝ => cosh (g * (a - (t : ℂ))))
      (-g * sinh (g * (a - (x : ℂ)))) x ∧
    HasDerivAt (fun t : ℝ => sinh (g * (a - (t : ℂ))))
      (-g * cosh (g * (a - (x : ℂ)))) x := by
  have h : HasDerivAt (fun t : ℂ => g * ((a : ℂ) - t)) (-g) (x : ℂ) := by
    simpa using ((hasDerivAt_id (x : ℂ)).const_sub (a : ℂ)).const_mul g
  exact ⟨by simpa [mul_comm] using ((hasDerivAt_cosh _).comp _ h).comp_ofReal,
    by simpa [mul_comm] using ((hasDerivAt_sinh _).comp _ h).comp_ofReal⟩

private theorem voltage_deriv (w : ℝ) (v : ℂ) (x : ℝ) :
    HasDerivAt (potential p w v) (slope p w v x) x := by
  apply (((kernel_derivs (gamma p w) p.length x).1).const_mul
    (v / cosh (gamma p w * p.length))).congr_deriv
  unfold slope
  ring

private theorem slope_deriv (w : ℝ) (v : ℂ) (x : ℝ) :
    HasDerivAt (slope p w v) (gamma p w ^ 2 * potential p w v x) x := by
  apply (((kernel_derivs (gamma p w) p.length x).2).const_mul
    (-(v / cosh (gamma p w * p.length)) * gamma p w)).congr_deriv
  unfold potential
  ring

/-- Axial Ohm's law and capacitive current conservation. -/
theorem transmission_line {w : ℝ} (hw : 0 < w) (v : ℂ) (x : ℝ) :
    HasDerivAt (potential p w v) (-(resistance p : ℂ) * current p w v x) x ∧
    HasDerivAt (current p w v) (-I * w * capacitance p * potential p w v x) x := by
  have hd : deriv (potential p w v) = slope p w v := funext fun t => (voltage_deriv p w v t).deriv
  have hr := ofReal_ne_zero.mpr (res_pos p).ne'
  constructor
  · apply (voltage_deriv p w v x).congr_deriv
    rw [current, hd]
    field_simp
  · unfold current
    rw [hd]
    apply ((slope_deriv p w v x).neg.div_const _).congr_deriv
    rw [gamma_sq p hw]
    field_simp

/-- Eliminating axial current from the two local balance laws yields the
second-order voltage equation at each interior point. -/
theorem ode_of_transmission_line {w x : ℝ} (hw : 0 < w) {f i : ℝ → ℂ}
    (ohm : ∀ᶠ t in 𝓝 x, HasDerivAt f (-(resistance p : ℂ) * i t) t)
    (charge : HasDerivAt i (-I * w * capacitance p * f x) x) :
    HasDerivAt (deriv f) (gamma p w ^ 2 * f x) x := by
  have he : deriv f =ᶠ[𝓝 x] fun t => -(resistance p : ℂ) * i t :=
    ohm.mono fun _ h => h.deriv
  apply ((charge.const_mul (-(resistance p : ℂ))).congr_of_eventuallyEq he).congr_deriv
  rw [gamma_sq p hw]
  ring

/-- Classical solutions on the closed pore, with the derivative interpreted
using a differentiable extension at each endpoint. -/
structure Solves (w : ℝ) (v : ℂ) (f : ℝ → ℂ) : Prop where
  regular : ∀ x ∈ Icc 0 p.length, DifferentiableAt ℝ f x
  ode : ∀ x ∈ Icc 0 p.length, HasDerivAt (deriv f) (gamma p w ^ 2 * f x) x
  mouth : f 0 = v
  bottom : deriv f p.length = 0

/-- The potential solves the transmission line boundary problem. -/
theorem potential_solves {w : ℝ} (hw : 0 < w) (v : ℂ) :
    Solves p w v (potential p w v) := by
  have hd := funext fun t => (voltage_deriv p w v t).deriv
  refine ⟨fun x _ => (voltage_deriv p w v x).differentiableAt,
    fun x _ => hd.symm ▸ slope_deriv p w v x, ?_, ?_⟩
  · simp [potential, (mouth_ne p hw).1]
  · simp [hd, slope]

/-- Propagation from the blocking end by a conserved linear combination
of voltage and voltage gradient on the physical interval. -/
theorem potential_unique {w : ℝ} (hw : 0 < w) {v : ℂ} {f : ℝ → ℂ}
    (sol : Solves p w v f) : EqOn f (potential p w v) (Icc 0 p.length) := by
  let g := gamma p w
  have hg : g ≠ 0 := gamma_ne p hw
  have fromBottom (y : ℝ) (hy : y ∈ Icc 0 p.length) :
      f y = f p.length * cosh (g * (p.length - (y : ℂ))) := by
    let F := fun t : ℝ => f t * cosh (g * (y - (t : ℂ))) +
      deriv f t / g * sinh (g * (y - (t : ℂ)))
    have hF (t : ℝ) (ht : t ∈ Icc 0 p.length) : HasDerivAt F 0 t := by
      obtain ⟨hc, hs⟩ := kernel_derivs g y t
      apply ((((sol.regular t ht).hasDerivAt.mul hc).add
        (((sol.ode t ht).div_const g).mul hs))).congr_deriv
      change deriv f t * _ + _ * _ + (g^2 * f t / g * _ + _ * _) = 0
      field_simp
      ring
    have hc := constant_of_has_deriv_right_zero (f := F) (a := 0) (b := p.length)
      (fun t ht => (hF t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hF t (mem_Icc_of_Ico ht)).hasDerivWithinAt)
    have e := (hc y hy).trans (hc p.length (right_mem_Icc.mpr p.length_pos.le)).symm
    simpa [F, sol.bottom, show g * ((y : ℂ) - p.length) = -(g * (p.length - y)) by ring] using e
  have h0 := fromBottom 0 (left_mem_Icc.mpr p.length_pos.le)
  simp only [sol.mouth, ofReal_zero, sub_zero] at h0
  intro x hx
  rw [fromBottom x hx, potential, h0]
  simp [g, (mouth_ne p hw).1]

/-- No current flows through the pore bottom. -/
theorem bottom_current (w : ℝ) (v : ℂ) : current p w v p.length = 0 := by
  simp [current, (voltage_deriv p w v p.length).deriv, slope]

/-- The voltage to current ratio at the mouth equals the input impedance. -/
theorem mouth_impedance {w : ℝ} (hw : 0 < w) {v : ℂ} (hv : v ≠ 0) :
    potential p w v 0 / current p w v 0 = impedance p w := by
  rw [(potential_solves p hw v).mouth, current, (voltage_deriv p w v 0).deriv]
  simp only [slope, ofReal_zero, sub_zero, impedance, characteristic, coth]
  field_simp [hv, (mouth_ne p hw).1, (mouth_ne p hw).2, gamma_ne p hw,
    ofReal_ne_zero.mpr (res_pos p).ne']

private def expRemainder (z : ℂ) : ℂ :=
  (exp z - (1 + z + z^2 / 2 + z^3 / 6)) / z^3

private theorem expRemainder_zero : Tendsto expRemainder (𝓝 0) (𝓝 0) := by
  unfold expRemainder
  simpa [Finset.sum_range_succ, Nat.factorial] using
    (Complex.exp_sub_sum_range_succ_isLittleO_pow 3).tendsto_div_nhds_zero

private theorem exp_cubic {z : ℂ} (hz : z ≠ 0) :
    exp z = 1 + z + z^2 / 2 + z^3 / 6 + z^3 * expRemainder z := by
  unfold expRemainder
  field_simp
  ring

/-- The regular part of coth at its simple pole, after division by z. -/
private theorem coth_regular :
    Tendsto (fun z : ℂ => (coth z - 1 / z) / z) (𝓝[≠] 0) (𝓝 (1 / 3)) := by
  let A := fun z => (expRemainder z - expRemainder (-z)) / 2
  let B := fun z => 1 / 6 + (expRemainder z + expRemainder (-z)) / 2
  have hz : Tendsto (fun z : ℂ => z) (𝓝[≠] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hp := expRemainder_zero.comp hz
  have hm := expRemainder_zero.comp (show Tendsto (fun z : ℂ => -z) (𝓝[≠] 0) (𝓝 0) by
    simpa using hz.neg)
  have ha : Tendsto A (𝓝[≠] 0) (𝓝 0) := by simpa [A,
      Function.comp_def] using (hp.sub hm).div_const 2
  have hb : Tendsto B (𝓝[≠] 0) (𝓝 (1 / 6)) := by
    simpa only [B, Function.comp_apply, add_zero,
        zero_div] using ((hp.add hm).div_const 2).const_add (1 / 6)
  have hd : Tendsto (fun z => 1 + z^2 * B z) (𝓝[≠] 0) (𝓝 1) := by
    simpa using (((hz.pow 2).mul hb).const_add 1)
  have hn : Tendsto (fun z => 1 / 2 + z * A z - B z) (𝓝[≠] 0) (𝓝 (1 / 2 - 1 / 6)) := by
    simpa only [mul_zero, add_zero] using (((hz.mul ha).const_add (1 / 2 : ℂ)).sub hb)
  have ht := hn.div hd one_ne_zero
  rw [div_one, show (1 / 2 - 1 / 6 : ℂ) = 1 / 3 by norm_num] at ht
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin, hd.eventually_ne one_ne_zero] with z hz hd
  have hne : z ≠ 0 := hz
  have hc : cosh z = 1 + z^2 / 2 + z^3 * A z := by
    rw [cosh, exp_cubic hne, exp_cubic (neg_ne_zero.mpr hne)]
    unfold A
    ring
  have hs : sinh z = z * (1 + z^2 * B z) := by
    rw [sinh, exp_cubic hne, exp_cubic (neg_ne_zero.mpr hne)]
    unfold B
    ring
  change (1 / 2 + z * A z - B z) / (1 + z^2 * B z) = (coth z - 1 / z) / z
  rw [coth, hc, hs]
  field_simp [hne, hd]
  ring

private theorem total_eq : totalCapacitance p = capacitance p * p.length := by
  unfold totalCapacitance capacitance
  ring

private theorem argument_zero :
    Tendsto (fun w : ℝ => gamma p w * p.length) (𝓝[>] 0) (𝓝[≠] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have h : Continuous (fun w => gamma p w * p.length) := by unfold gamma rate; fun_prop
    simpa [gamma, rate] using (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  · filter_upwards [self_mem_nhdsWithin] with w hw
    exact mul_ne_zero (gamma_ne p hw) (ofReal_ne_zero.mpr p.length_pos.ne')

/-- Subtracting the total wall-capacitance pole leaves one third of the pore resistance. -/
theorem low_frequency_regular :
    Tendsto (fun w : ℝ => impedance p w - 1 / (I * w * totalCapacitance p))
      (𝓝[>] 0) (𝓝 ((resistance p : ℂ) * p.length / 3)) := by
  have h := (coth_regular.comp (argument_zero p)).const_mul ((resistance p : ℂ) * p.length)
  rw [← mul_one_div]
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with w hw
  have hg := gamma_ne p hw
  have hr := ofReal_ne_zero.mpr (res_pos p).ne'
  have hc := ofReal_ne_zero.mpr (cap_pos p).ne'
  have hl := ofReal_ne_zero.mpr p.length_pos.ne'
  have hw' := ofReal_ne_zero.mpr (show 0 < w from hw).ne'
  have hsq := gamma_sq p hw
  simp only [Function.comp_apply, impedance, characteristic, total_eq, ofReal_mul]
  field_simp [hg, hr, hc, hl, hw', I_ne_zero]
  linear_combination hsq

/-- The limiting real impedance is one third of the pore resistance. -/
theorem low_frequency_real :
    Tendsto (fun w => (impedance p w).re) (𝓝[>] 0) (𝓝 (p.rho * p.length / (3 *
        Real.pi * p.radius^2))) := by
  have h := (continuous_re.tendsto _).comp (low_frequency_regular p)
  convert h using 1
  · ext w
    simp [one_div, inv_re, mul_re, mul_im]
  · congr 1
    simp only [div_ofNat_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
    unfold resistance
    ring

/-- The low-frequency response recovers the total capacitance. -/
theorem low_frequency_capacitance :
    Tendsto (fun w : ℝ => I * w * impedance p w) (𝓝[>] 0) (𝓝 (1 / (totalCapacitance p : ℂ))) := by
  have hw0 : Tendsto (fun w : ℝ => (w : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (continuous_ofReal.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have h := ((hw0.const_mul I).mul (low_frequency_regular p)).add_const
      (1 / (totalCapacitance p : ℂ))
  simp only [mul_zero, zero_mul, zero_add] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with w hw
  have hw' := ofReal_ne_zero.mpr (show 0 < w from hw).ne'
  have ht : (totalCapacitance p : ℂ) ≠ 0 := ofReal_ne_zero.mpr
    (by rw [total_eq]; exact (mul_pos (cap_pos p) p.length_pos).ne')
  field_simp [I_ne_zero, hw', ht]
  ring

/-- The low-frequency limit incorporates the bias-dependent diffuse capacitance. -/
theorem low_frequency_gouyChapman (q : GouyChapman.Parameters) (bias : ℝ) :
    Tendsto (fun w : ℝ => I * w * impedance (atBias p q bias) w) (𝓝[>] 0)
      (𝓝 (1 / (((2 * Real.pi * p.radius * p.length) *
        (q.ε * GouyChapman.kappa q * Real.cosh (q.z * q.F * bias / (2 * q.R *
            q.T))) : ℝ) : ℂ))) := by
  rw [← totalCapacitance_at_bias]
  exact low_frequency_capacitance _

private def reflection (z : ℂ) := exp (-(2 * z))

private theorem wave_factors (z : ℂ) :
    cosh z = exp z / 2 * (1 + reflection z) ∧ sinh z = exp z / 2 * (1 - reflection z) := by
  have h : exp z * reflection z = exp (-z) := by
    rw [reflection, ← exp_add]
    congr 1
    ring
  constructor
  · unfold cosh
    linear_combination -h / 2
  · unfold sinh
    linear_combination h / 2

private theorem coth_reflection (z : ℂ) : coth z = (1 + reflection z) / (1 - reflection z) := by
  rw [coth, (wave_factors z).1, (wave_factors z).2, mul_div_mul_left _ _ (by simp [exp_ne_zero])]

private theorem rate_atTop : Tendsto (rate p) atTop atTop :=
  Real.tendsto_sqrt_atTop.const_mul_atTop (scale_pos p)

private theorem reflection_zero {a : ℝ} (ha : 0 < a) :
    Tendsto (fun w => reflection (gamma p w * a)) atTop (𝓝 0) := by
  apply tendsto_exp_nhds_zero_iff.mpr
  simpa [Function.comp_def, mul_re, gamma_re, mul_assoc, mul_left_comm, mul_comm] using
    (tendsto_neg_atTop_atBot.comp ((rate_atTop p).const_mul_atTop (mul_pos two_pos ha)))

/-- The finite-length correction tends to one at high frequency. -/
theorem high_frequency_coth :
    Tendsto (fun w => coth (gamma p w * p.length)) atTop (𝓝 1) := by
  have h := reflection_zero p p.length_pos
  simpa [coth_reflection, Pi.div_def] using (h.const_add 1).div (h.const_sub 1) (by norm_num)

/-- The impedance approaches the characteristic impedance in relative terms. -/
theorem high_frequency_normalized :
    Tendsto (fun w => impedance p w / characteristic p w) atTop (𝓝 1) := by
  apply (high_frequency_coth p).congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with w hw
  have hn := div_ne_zero (ofReal_ne_zero.mpr (res_pos p).ne') (gamma_ne p hw)
  simp [impedance, characteristic, hn]

private def direction (w : ℝ) : ℂ := (1 - I) * coth (gamma p w * p.length)

private theorem direction_limit : Tendsto (direction p) atTop (𝓝 (1 - I)) := by
  unfold direction
  simpa using (high_frequency_coth p).const_mul (1 - I)

private theorem impedance_ray {w : ℝ} (hw : 0 < w) :
    impedance p w = ((resistance p / (2 * rate p w) : ℝ) : ℂ) * direction p w := by
  rw [impedance, characteristic_ray p hw, direction, mul_assoc]

/-- Real and negative imaginary components become asymptotically equal. -/
theorem high_frequency_components :
    Tendsto (fun w => (impedance p w).re / -(impedance p w).im) atTop (𝓝 1) := by
  have h := direction_limit p
  have hr := (continuous_re.tendsto _).comp h
  have hi := (continuous_im.tendsto _).comp h
  have ht := hr.div hi.neg (by simp)
  simp only [sub_re, one_re, I_re, sub_zero, sub_im, one_im, I_im, zero_sub, neg_neg, div_one] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with w hw
  rw [impedance_ray p hw, re_ofReal_mul, im_ofReal_mul, ← mul_neg]
  exact (mul_div_mul_left _ _ (div_pos (res_pos p) (mul_pos two_pos (rate_pos p hw))).ne').symm

/-- Principal square root of the imaginary unit. -/
theorem sqrt_imaginary_unit : Complex.sqrt I = (1 + I) / (√2 : ℝ) := by
  rw [Complex.sqrt_I, Real.sqrt_inv, ofReal_inv, div_eq_mul_inv, mul_comm]

private theorem ray_arg : arg (1 - I) = -(Real.pi / 4) := by
  have ha : |arg (1 - I)| < Real.pi / 2 := abs_arg_lt_pi_div_two_iff.mpr (Or.inl (by simp))
  apply Real.tan_inj_of_lt_of_lt_pi_div_two (abs_lt.mp ha).1 (abs_lt.mp ha).2
    (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  simp [tan_arg, Real.tan_pi_div_four]

/-- The high-frequency phase approaches minus one eighth of a turn. -/
theorem high_frequency_phase :
    Tendsto (fun w => arg (impedance p w)) atTop (𝓝 (-(Real.pi / 4))) := by
  rw [← ray_arg]
  apply ((continuousAt_arg (x := 1 - I) (Or.inl (by simp))).tendsto.comp (direction_limit p)).congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with w hw
  rw [impedance_ray p hw, arg_ofReal_mul (div_pos (res_pos p) (mul_pos two_pos (rate_pos p hw)))]
  rfl

/-- Penetration depth follows an inverse square root law. -/
theorem penetration_inverse_sqrt (w : ℝ) :
    penetrationDepth p w = √(p.radius / (p.rho * p.cdl)) / √w := by
  rw [penetrationDepth, gamma_re, rate, scale,
    show p.radius / (p.rho * p.cdl) = (p.rho * p.cdl / p.radius)⁻¹ by rw [inv_div], Real.sqrt_inv]
  ring

/-- Penetration depth in terms of frequency and pore parameters. -/
theorem penetration_closed_form {w : ℝ} (hw : 0 < w) :
    penetrationDepth p w = √(p.radius / (w * p.rho * p.cdl)) := by
  rw [penetration_inverse_sqrt, ← Real.sqrt_div' _ hw.le]
  congr 1
  ring

/-- Penetration depth decreases strictly with positive frequency. -/
theorem penetration_strictAnti : StrictAntiOn (penetrationDepth p) (Ioi 0) := by
  intro a ha b _hb hab
  rw [penetrationDepth, penetrationDepth, gamma_re, gamma_re]
  exact one_div_lt_one_div_of_lt (rate_pos p ha)
    (mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt ha.le hab) (scale_pos p))

/-- Penetration depth vanishes at high frequency. -/
theorem penetration_tendsto_zero : Tendsto (penetrationDepth p) atTop (𝓝 0) := by
  unfold penetrationDepth
  simpa [gamma_re] using
    (tendsto_const_nhds (x := (1 : ℝ))).div_atTop (rate_atTop p)

private theorem reflected_voltage {w : ℝ} (hw : 0 < w) (v : ℂ) (x : ℝ) :
    exp (gamma p w * x) * potential p w v x =
      v * (1 + reflection (gamma p w * ((p.length - x : ℝ) : ℂ))) /
        (1 + reflection (gamma p w * p.length)) := by
  let g := gamma p w
  have hd : 1 + reflection (g * p.length) ≠ 0 := by
    intro h
    apply (mouth_ne p hw).1
    rw [(wave_factors _).1]
    change exp (g * p.length) / 2 * (1 + reflection (g * p.length)) = 0
    rw [h, mul_zero]
  have he : exp (g * x) * exp (g * ((p.length : ℂ) - x)) = exp (g * p.length) := by
    rw [← exp_add]
    congr 1
    ring
  change exp (g * x) * (v / cosh (g * p.length) * cosh (g * (p.length - (x : ℂ)))) = _
  rw [(wave_factors _).1, (wave_factors _).1, ofReal_sub]
  change _ = v * (1 + reflection (g * (p.length - (x : ℂ)))) / (1 + reflection (g * p.length))
  field_simp [hd, exp_ne_zero]
  linear_combination v * (1 + reflection (g * (p.length - (x : ℂ)))) * he

/-- At every fixed depth strictly before the bottom, removing the incident
exponential leaves the mouth amplitude. At the bottom the reflected wave
has equal amplitude; the prefactor there tends to twice the mouth amplitude. -/
theorem high_frequency_voltage (v : ℂ) {x : ℝ} (_hx : 0 ≤ x) (hxL : x < p.length) :
    Tendsto (fun w => exp (gamma p w * x) * potential p w v x) atTop (𝓝 v) := by
  have hn := reflection_zero p (sub_pos.mpr hxL)
  have hd := reflection_zero p p.length_pos
  have h := ((hn.const_add 1).const_mul v).div (hd.const_add 1) (by simp)
  simp only [add_zero, mul_one, div_one] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with w hw
  exact (reflected_voltage p hw v x).symm

/-- High-frequency limit of the rescaled potential at the pore bottom. -/
theorem high_frequency_at_bottom (v : ℂ) :
    Tendsto (fun w => exp (gamma p w * p.length) * potential p w v p.length)
      atTop (𝓝 (2 * v)) := by
  have h := (tendsto_const_nhds (x := 2 * v)).div ((reflection_zero p p.length_pos).const_add 1)
      (by simp)
  simp only [add_zero, div_one] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with w hw
  rw [reflected_voltage p hw]
  simp [reflection, one_add_one_eq_two, mul_comm]

/-- The voltage magnitude has envelope |v| exp(-x/λ) at high frequency. -/
theorem voltage_exponential_depth (v : ℂ) {x : ℝ} (hx : 0 ≤ x) (hxL : x < p.length) :
    Tendsto (fun w => ‖potential p w v x‖ / Real.exp (-x / penetrationDepth p w)) atTop
        (𝓝 ‖v‖) := by
  apply (high_frequency_voltage p v hx hxL).norm.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with w _hw
  simp only [norm_mul, norm_exp, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero,
    penetrationDepth, div_div_eq_mul_div, div_one, neg_mul, Real.exp_neg, div_inv_eq_mul]
  rw [mul_comm (gamma p w).re x, mul_comm]

end
end FormalChem.Electrochemistry.PorousElectrodeImpedance
