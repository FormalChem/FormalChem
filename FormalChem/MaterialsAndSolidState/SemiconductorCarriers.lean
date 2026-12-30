module

public import FormalChem.MaterialsAndSolidState.DrudeConductivity
public import Chemlib.StatisticalMechanics.BoltzmannGibbs
public import FormalChem.StatisticalMechanics.FermiGas

/-!
# Carrier statistics and the mass-action law in semiconductors

Reference: C. Kittel, *Introduction to Solid State Physics*, 8th ed., Ch. 8.

## Physical Scope

The conduction and valence bands are three-dimensional and parabolic, with two
spin states and fixed positive DOS effective masses. The band edges are fixed and
separated by a positive gap. Both populations obey classical Boltzmann statistics
at a common Fermi level and thermal energy `q = k T`. The carrier integrals are
per unit volume, and `h` denotes the reduced Planck constant. Charge neutrality assumes fully
ionized donors and acceptors.
The uncompensated extrinsic limit and the low-temperature intrinsic limit are
limits of this model. Transport uses independent Drude channels with fixed
positive mobilities.
- Quantities use the units and types declared by this module.
- Positivity and regularity hypotheses mark its admissible regime.
- Equations follow the stated coordinates and constitutive conventions.
- Results cover the finite or asymptotic regime in their hypotheses.
- Behavior outside those hypotheses is not inferred by these results.
-/

@[expose] public section

namespace FormalChem.MaterialsAndSolidState.SemiconductorCarriers

noncomputable section

open Real MeasureTheory Set Filter
open scoped Topology
open Chemlib.StatisticalMechanics FormalChem.StatisticalMechanics
open Chemlib.MaterialsAndSolidState FormalChem.MaterialsAndSolidState

/-- Spin-degenerate density of states per unit volume at depth `x` into a band. -/
def bandDOS (m h x : ℝ) := FermiGas.dos 2 1 h m x

/-- Square-root form of the band density of states. -/
theorem bandDOS_eq (m h x : ℝ) :
    bandDOS m h x = 1 / (2 * π ^ 2) * (2 * m / h ^ 2) ^ (3 / 2 : ℝ) * √x := by
  rw [bandDOS, FermiGas.dos_eq_sqrt, FermiGas.dosCoeff]
  ring

/-- The continuum occupation weight is the discrete Gibbs weight relative to
a reference microstate at the Fermi level. -/
theorem relative_boltzmann_weight {ι : Type*} [Fintype ι] [Nonempty ι]
    (E : ι → ℝ) (i ref : ι) {q : ℝ} (hq : 0 < q) :
    BoltzmannGibbs.boltz (1 / q) E i / BoltzmannGibbs.boltz (1 / q) E ref =
      exp (-(E i - E ref) / q) := by
  rw [BoltzmannGibbs.boltz_ratio _ _ (by positivity)]
  congr 1
  ring

/-- Conduction electron density. -/
def electronDensity (m h q Ec F : ℝ) :=
  ∫ E in Ioi Ec, bandDOS m h (E - Ec) * exp (-(E - F) / q)

/-- Valence hole density. -/
def holeDensity (m h q Ev F : ℝ) :=
  ∫ E in Iio Ev, bandDOS m h (Ev - E) * exp (-(F - E) / q)

/-- Effective density of states, with thermal energy `q = k T`. -/
def effectiveDOS (m h q : ℝ) := 2 * (m * q / (2 * π * h ^ 2)) ^ (3 / 2 : ℝ)

private theorem effective_pos {m h q : ℝ} (hm : 0 < m) (hh : 0 < h) (hq : 0 < q) :
    0 < effectiveDOS m h q := by unfold effectiveDOS; positivity

/-- The half-line Boltzmann moment, including the thermal scale. -/
theorem sqrt_boltzmann_integral {q : ℝ} (hq : 0 < q) :
    (∫ x : ℝ in Ioi 0, √x * exp (-x / q)) = q ^ (3 / 2 : ℝ) * (√π / 2) := by
  have hg := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 3 / 2) (by norm_num)
    (one_div_pos.mpr hq)
  rw [show (3 / 2 - 1 : ℝ) = 1 / 2 by norm_num, one_div_one_div,
    show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Gamma_add_one (by norm_num),
    Gamma_one_half_eq] at hg
  simp_rw [Real.sqrt_eq_rpow, show ∀ x : ℝ, -x / q = -(1 / q * x) from fun x => by ring]
  rw [hg, ← Real.sqrt_eq_rpow, show (1 / 2 + 1 : ℝ) = 3 / 2 by norm_num]
  ring

private theorem dos_moment {m h q : ℝ} (hm : 0 < m) (hh : 0 < h) (hq : 0 < q) (a : ℝ) :
    (∫ x in Ioi 0, bandDOS m h x * exp (-(x + a) / q)) =
      effectiveDOS m h q * exp (-a / q) := by
  have hf (x : ℝ) : bandDOS m h x * exp (-(x + a) / q) =
      (1 / (2 * π ^ 2) * (2 * m / h ^ 2) ^ (3 / 2 : ℝ) * exp (-a / q)) *
        (√x * exp (-x / q)) := by
    rw [bandDOS_eq, show -(x + a) / q = -x / q + -a / q by ring, Real.exp_add]
    ring
  simp_rw [hf]
  rw [integral_const_mul, sqrt_boltzmann_integral hq, effectiveDOS]
  have hscale : (2 * m / h ^ 2) ^ (3 / 2 : ℝ) * q ^ (3 / 2 : ℝ) =
      (4 * π) ^ (3 / 2 : ℝ) * (m * q / (2 * π * h ^ 2)) ^ (3 / 2 : ℝ) := by
    rw [← Real.mul_rpow (by positivity) hq.le, ← Real.mul_rpow (by positivity) (by positivity)]
    congr 1
    field_simp
    ring
  have hpi : (4 * π) ^ (3 / 2 : ℝ) = 8 * π * √π := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by positivity),
      Real.rpow_one, ← Real.sqrt_eq_rpow, Real.sqrt_mul (by norm_num),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    ring
  rw [hpi] at hscale
  field_simp
  linear_combination Real.sqrt π * hscale +
    8 * π * (m * q / (2 * π * h ^ 2)) ^ (3 / 2 : ℝ) *
      Real.sq_sqrt Real.pi_pos.le

/-- Boltzmann expression for the electron density. -/
theorem electronDensity_eq {m h q : ℝ} (hm : 0 < m) (hh : 0 < h) (hq : 0 < q) (Ec F : ℝ) :
    electronDensity m h q Ec F = effectiveDOS m h q * exp (-(Ec - F) / q) := by
  let f := fun x => bandDOS m h x * exp (-(x + (Ec - F)) / q)
  have ht := (measurePreserving_sub_right volume Ec).setIntegral_preimage_emb
    (MeasurableEquiv.subRight Ec).measurableEmbedding f (Ioi 0)
  have hs : (fun E : ℝ => E - Ec) ⁻¹' Ioi 0 = Ioi Ec := by ext E; simp
  rw [hs] at ht
  simpa [electronDensity, f, sub_add_sub_cancel] using ht.trans (dos_moment hm hh hq (Ec - F))

/-- Boltzmann expression for the hole density. -/
theorem holeDensity_eq {m h q : ℝ} (hm : 0 < m) (hh : 0 < h) (hq : 0 < q) (Ev F : ℝ) :
    holeDensity m h q Ev F = effectiveDOS m h q * exp (-(F - Ev) / q) := by
  let f := fun x => bandDOS m h x * exp (-(x + (F - Ev)) / q)
  have ht := (volume.measurePreserving_sub_left Ev).setIntegral_preimage_emb
    (MeasurableEquiv.subLeft Ev).measurableEmbedding f (Ioi 0)
  have hs : (fun E : ℝ => Ev - E) ⁻¹' Ioi 0 = Iio Ev := by ext E; simp
  rw [hs] at ht
  simpa [holeDensity, f, show ∀ E : ℝ, Ev - E + (F - Ev) = F - E from fun E => by ring]
    using ht.trans (dos_moment hm hh hq (F - Ev))

/-- Both improper integrals converge for positive mass and thermal energy. -/
theorem carrier_integrability {me mh h q : ℝ} (he : 0 < me) (hv : 0 < mh)
    (hh : 0 < h) (hq : 0 < q) (Ec Ev F : ℝ) :
    IntegrableOn (fun E => bandDOS me h (E - Ec) * exp (-(E - F) / q)) (Ioi Ec) ∧
    IntegrableOn (fun E => bandDOS mh h (Ev - E) * exp (-(F - E) / q)) (Iio Ev) := by
  constructor
  · apply Integrable.of_integral_ne_zero
    change electronDensity me h q Ec F ≠ 0
    rw [electronDensity_eq he hh hq]
    exact (mul_pos (effective_pos he hh hq) (exp_pos _)).ne'
  · apply Integrable.of_integral_ne_zero
    change holeDensity mh h q Ev F ≠ 0
    rw [holeDensity_eq hv hh hq]
    exact (mul_pos (effective_pos hv hh hq) (exp_pos _)).ne'

/-- Positive geometric mean of the two effective densities, times the
activation factor for half the gap. -/
def intrinsicDensity (me mh h q gap : ℝ) :=
  √(effectiveDOS me h q * effectiveDOS mh h q) * exp (-gap / (2 * q))

/-- Intrinsic carrier density is positive. -/
theorem intrinsicDensity_pos {me mh h q : ℝ} (he : 0 < me) (hv : 0 < mh)
    (hh : 0 < h) (hq : 0 < q) (gap : ℝ) : 0 < intrinsicDensity me mh h q gap :=
  mul_pos (Real.sqrt_pos.mpr (mul_pos (effective_pos he hh hq) (effective_pos hv hh hq)))
    (exp_pos _)

/-- Mass-action product expressed through the intrinsic density. -/
theorem intrinsicDensity_sq {me mh h q : ℝ} (he : 0 < me) (hv : 0 < mh)
    (hh : 0 < h) (hq : 0 < q) (gap : ℝ) :
    intrinsicDensity me mh h q gap ^ 2 =
      effectiveDOS me h q * effectiveDOS mh h q * exp (-gap / q) := by
  rw [intrinsicDensity, mul_pow, Real.sq_sqrt (mul_pos (effective_pos he hh hq)
    (effective_pos hv hh hq)).le, sq, ← Real.exp_add]
  congr 2
  ring

/-- The Fermi level cancels between the electron and hole Boltzmann weights. -/
theorem mass_action {me mh h q : ℝ} (he : 0 < me) (hv : 0 < mh)
    (hh : 0 < h) (hq : 0 < q) (Ec Ev F : ℝ) :
    electronDensity me h q Ec F * holeDensity mh h q Ev F =
      intrinsicDensity me mh h q (Ec - Ev) ^ 2 := by
  rw [electronDensity_eq he hh hq, holeDensity_eq hv hh hq, intrinsicDensity_sq he hv hh hq,
    mul_mul_mul_comm, ← Real.exp_add]
  congr 2
  ring

/-- Intrinsic Fermi energy including the effective mass correction. -/
def intrinsicLevel (me mh q Ec Ev : ℝ) := (Ec + Ev) / 2 + (3 / 4) * q * log (mh / me)

private theorem log_effective {m h q : ℝ} (hm : 0 < m) (hh : 0 < h) (hq : 0 < q) :
    log (effectiveDOS m h q) = log 2 + (3 / 2) * (log m + log q - log (2 * π * h ^ 2)) := by
  rw [effectiveDOS, Real.log_mul (by norm_num) (by positivity), Real.log_rpow (by positivity),
    Real.log_div (by positivity) (by positivity), Real.log_mul hm.ne' hq.ne']

/-- Equality of the two continuum integrals fixes the intrinsic Fermi level uniquely. -/
theorem intrinsic_level_iff {me mh h q : ℝ} (he : 0 < me) (hv : 0 < mh)
    (hh : 0 < h) (hq : 0 < q) (Ec Ev F : ℝ) :
    electronDensity me h q Ec F = holeDensity mh h q Ev F ↔ F = intrinsicLevel me mh q Ec Ev := by
  rw [electronDensity_eq he hh hq, holeDensity_eq hv hh hq]
  have hn := mul_pos (effective_pos he hh hq) (exp_pos (-(Ec - F) / q))
  have hp := mul_pos (effective_pos hv hh hq) (exp_pos (-(F - Ev) / q))
  have hlog {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : a = b ↔ log a = log b :=
    ⟨congrArg log, fun H => Real.log_injOn_pos ha hb H⟩
  rw [hlog hn hp, Real.log_mul (effective_pos he hh hq).ne' (exp_pos _).ne',
    Real.log_mul (effective_pos hv hh hq).ne' (exp_pos _).ne', Real.log_exp, Real.log_exp,
    log_effective he hh hq, log_effective hv hh hq, intrinsicLevel, Real.log_div hv.ne' he.ne']
  field_simp
  constructor <;> intro H <;> linarith only [H]

/-- Equal masses characterize a midgap intrinsic level. -/
theorem intrinsic_level_midgap_iff {me mh q : ℝ} (he : 0 < me) (hv : 0 < mh) (hq : 0 < q)
    (Ec Ev : ℝ) : intrinsicLevel me mh q Ec Ev = (Ec + Ev) / 2 ↔ mh = me := by
  rw [intrinsicLevel, add_eq_left, mul_eq_zero, or_iff_right (by positivity : (3 / 4 : ℝ) * q ≠ 0),
    Real.log_div hv.ne' he.ne', sub_eq_zero]
  exact Real.log_injOn_pos.eq_iff hv he

/-- The effective mass ordering determines the direction of the shift. -/
theorem intrinsic_level_shifts {me mh q : ℝ} (he : 0 < me) (hv : 0 < mh) (hq : 0 < q)
    (Ec Ev : ℝ) :
    ((Ec + Ev) / 2 < intrinsicLevel me mh q Ec Ev ↔ me < mh) ∧
    (intrinsicLevel me mh q Ec Ev < (Ec + Ev) / 2 ↔ mh < me) := by
  have hc : 0 < (3 / 4 : ℝ) * q := by positivity
  have hneg (y : ℝ) : (3 / 4) * q * y < 0 ↔ y < 0 := by
    simpa only [mul_zero] using (mul_lt_mul_iff_right₀ hc (b := y) (c := 0))
  simp only [intrinsicLevel, lt_add_iff_pos_right, add_lt_iff_neg_left,
    mul_pos_iff_of_pos_left hc, hneg, Real.log_pos_iff (div_pos hv he).le,
    Real.log_neg_iff (div_pos hv he), one_lt_div he, div_lt_one he, true_and]

/-- At the intrinsic level both populations equal the positive square root
of the mass-action product. -/
theorem carriers_at_intrinsic_level {me mh h q : ℝ} (he : 0 < me) (hv : 0 < mh)
    (hh : 0 < h) (hq : 0 < q) (Ec Ev : ℝ) :
    let F := intrinsicLevel me mh q Ec Ev
    electronDensity me h q Ec F = intrinsicDensity me mh h q (Ec - Ev) ∧
      holeDensity mh h q Ev F = intrinsicDensity me mh h q (Ec - Ev) := by
  intro F
  have hnp := (intrinsic_level_iff he hv hh hq Ec Ev F).2 rfl
  have H := mass_action he hv hh hq Ec Ev F
  rw [← hnp] at H ⊢
  have hn : 0 < electronDensity me h q Ec F := by
    rw [electronDensity_eq he hh hq]; exact mul_pos (effective_pos he hh hq) (exp_pos _)
  have hi := intrinsicDensity_pos he hv hh hq (Ec - Ev)
  exact ⟨by nlinarith only [H, hn, hi], by nlinarith only [H, hn, hi]⟩

private theorem effective_lt {m h a b : ℝ} (hm : 0 < m) (hh : 0 < h) (ha : 0 < a)
    (hab : a < b) : effectiveDOS m h a < effectiveDOS m h b := by
  unfold effectiveDOS
  apply mul_lt_mul_of_pos_left _ (by norm_num)
  apply Real.rpow_lt_rpow (by positivity) _ (by norm_num)
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hab hm) (by positivity)

/-- Intrinsic density increases with positive temperature. -/
theorem intrinsic_strictMonoOn {me mh h k gap : ℝ} (he : 0 < me) (hv : 0 < mh)
    (hh : 0 < h) (hk : 0 < k) (hg : 0 < gap) :
    StrictMonoOn (fun T => intrinsicDensity me mh h (k * T) gap) (Ioi 0) := by
  intro a ha b hb hab
  have ha' := mul_pos hk (mem_Ioi.mp ha)
  have hb' := mul_pos hk (mem_Ioi.mp hb)
  have hab' := mul_lt_mul_of_pos_left hab hk
  have hprod := mul_lt_mul_of_pos_left (effective_lt hv hh ha' hab') (effective_pos he hh ha')
  have hprod' := mul_lt_mul_of_pos_right (effective_lt he hh ha' hab') (effective_pos hv hh hb')
  have hroot := Real.sqrt_lt_sqrt (mul_pos (effective_pos he hh ha') (effective_pos hv hh ha')).le
    (hprod.trans hprod')
  have hexp : exp (-gap / (2 * (k * a))) < exp (-gap / (2 * (k * b))) := by
    rw [Real.exp_lt_exp, div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [mul_pos hg (sub_pos.mpr hab')]
  exact (mul_lt_mul_of_pos_right hroot (exp_pos _)).trans_le
    (mul_le_mul_of_nonneg_left hexp.le (Real.sqrt_nonneg _))

private theorem thermal_prefactor_zero (me mh h k : ℝ) :
    Tendsto (fun T => √(effectiveDOS me h (k * T) * effectiveDOS mh h (k * T))) (𝓝[>] 0) (𝓝 0) := by
  have hc : Continuous (fun T => √(effectiveDOS me h (k * T) * effectiveDOS mh h (k * T))) := by
    unfold effectiveDOS
    fun_prop (disch := norm_num)
  simpa [effectiveDOS, Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0)] using
    (hc.tendsto 0).mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)

/-- Even after division by the activation exponential, the density tends to zero. -/
theorem intrinsic_activation_limit (me mh h k gap : ℝ) :
    Tendsto (fun T => intrinsicDensity me mh h (k * T) gap / exp (-gap / (2 * (k * T))))
      (𝓝[>] 0) (𝓝 0) := by
  simpa [intrinsicDensity] using thermal_prefactor_zero me mh h k

/-- Intrinsic density vanishes in the cold limit. -/
theorem intrinsic_zero_temperature (me mh h : ℝ) {k gap : ℝ} (hk : 0 < k) (hg : 0 < gap) :
    Tendsto (fun T => intrinsicDensity me mh h (k * T) gap) (𝓝[>] 0) (𝓝 0) := by
  apply squeeze_zero' _ _ (thermal_prefactor_zero me mh h k)
  · exact Eventually.of_forall fun T => mul_nonneg (Real.sqrt_nonneg _) (exp_pos _).le
  · filter_upwards [self_mem_nhdsWithin] with T hT
    have ht : 0 < T := hT
    exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.exp_le_one_iff.mpr (by
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)))

/-- The electron root for net donor density `d`. Reversing `d` gives the hole root. -/
def dopedDensity (d ni : ℝ) := d / 2 + √((d / 2) ^ 2 + ni ^ 2)

/-- The doped carrier solution is positive. -/
theorem doped_pos {ni : ℝ} (hi : 0 < ni) (d : ℝ) : 0 < dopedDensity d ni := by
  have H := Real.sqrt_lt_sqrt (sq_nonneg (d / 2))
    (lt_add_of_pos_right ((d / 2) ^ 2) (sq_pos_of_pos hi))
  rw [Real.sqrt_sq_eq_abs] at H
  unfold dopedDensity
  linarith [neg_abs_le (d / 2)]

/-- The carrier pair satisfies neutrality and mass action. -/
theorem doped_pair (d ni : ℝ) :
    dopedDensity d ni - dopedDensity (-d) ni = d ∧
      dopedDensity d ni * dopedDensity (-d) ni = ni ^ 2 := by
  simp only [dopedDensity, neg_div, neg_sq]
  have H := Real.sq_sqrt (add_nonneg (sq_nonneg (d / 2)) (sq_nonneg ni))
  constructor <;> nlinarith only [H]

/-- Charge neutrality and mass action uniquely select both positive quadratic roots. -/
theorem charge_neutrality_iff {n p ni : ℝ} (hn : 0 < n) (hp : 0 < p) (ND NA : ℝ) :
    (n + NA = p + ND ∧ n * p = ni ^ 2) ↔
      (n = dopedDensity (ND - NA) ni ∧ p = dopedDensity (NA - ND) ni) := by
  have hneg : NA - ND = -(ND - NA) := by ring
  rw [hneg]
  obtain ⟨hd, hm⟩ := doped_pair (ND - NA) ni
  constructor
  · rintro ⟨hc, hnp⟩
    have hr : √(((ND - NA) / 2) ^ 2 + ni ^ 2) = (n + p) / 2 := by
      apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).2
      rw [← hnp, show ND - NA = n - p by linarith]
      ring
    have he : n = dopedDensity (ND - NA) ni := by unfold dopedDensity; rw [hr]; linarith
    exact ⟨he, by linarith⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨by linarith, hm⟩

private theorem majority {n p ni : ℝ} (hp : 0 < p) (hi : 0 < ni) (hlt : p < n)
    (hprod : n * p = ni ^ 2) : ni < n ∧ p < ni := by
  constructor
  · nlinarith only [hprod, mul_lt_mul_of_pos_left hlt (hp.trans hlt), hi, hp.trans hlt]
  · nlinarith only [hprod, mul_lt_mul_of_pos_right hlt hp, hi, hp]

/-- Net doping determines majority and minority carriers. -/
theorem doping_order {n p ni ND NA : ℝ} (hn : 0 < n) (hp : 0 < p) (hi : 0 < ni)
    (hc : n + NA = p + ND) (hm : n * p = ni ^ 2) :
    (NA < ND → ni < n ∧ p < ni) ∧ (ND < NA → ni < p ∧ n < ni) :=
  ⟨fun _ => majority hp hi (by linarith) hm,
   fun _ => majority hn hi (by linarith) ((mul_comm p n).trans hm)⟩

/-- With no acceptors the donor excess is exactly the minority density,
bounded above by ni² / ND. -/
theorem extrinsic_error {ND ni : ℝ} (hd : 0 < ND) (hi : 0 < ni) :
    0 < dopedDensity ND ni - ND ∧ dopedDensity ND ni - ND ≤ ni ^ 2 / ND := by
  obtain ⟨hc, hm⟩ := doped_pair ND ni
  have hp := doped_pos hi (-ND)
  constructor
  · linarith
  · rw [le_div_iff₀ hd]
    nlinarith [mul_nonneg hp.le (show 0 ≤ dopedDensity ND ni - ND by linarith)]

/-- At fixed intrinsic density the uncompensated majority density is
asymptotically equivalent to the donor density. -/
theorem extrinsic_limit {ni : ℝ} (hi : 0 < ni) :
    Tendsto (fun ND => dopedDensity ND ni / ND) atTop (𝓝 1) := by
  have hz := ((tendsto_id.const_div_atTop (ni ^ 2)).div_atTop tendsto_id).const_add 1
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by simpa using hz)
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with ND hd
    exact (one_le_div hd).2 (by linarith [(extrinsic_error hd hi).1])
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with ND hd
    apply (div_le_iff₀ hd).2
    have H := (extrinsic_error hd hi).2
    field_simp [hd.ne'] at H ⊢
    nlinarith only [H]

/-- Electrical conductivity for two independent mobile carrier species. -/
def conductivity (e ue uh n p : ℝ) := e * (n * ue + p * uh)

/-- Electron and hole Drude currents give the total conductivity. -/
theorem conductivity_from_drude {e : ℝ} (he : 0 < e) (te th me mh n p : ℝ) :
    DrudeConductivity.dcConductivity n (-e) te me + DrudeConductivity.dcConductivity p e th mh =
      conductivity e (DrudeConductivity.mobility (-e) te me)
        (DrudeConductivity.mobility e th mh) n p := by
  simp only [DrudeConductivity.dcConductivity, DrudeConductivity.mobility, conductivity,
    abs_neg, abs_of_pos he, neg_sq]
  ring

/-- On the mass-action curve the mobility-weighted conductivity has a unique
global minimum at electron density ni √(μh / μe). -/
theorem conductivity_minimum {e ue uh ni n p : ℝ} (he : 0 < e) (hu : 0 < ue)
    (hv : 0 < uh) (hi : 0 < ni) (hn : 0 < n) (hm : n * p = ni ^ 2) :
    let a := ni * √(uh / ue)
    conductivity e ue uh a (ni ^ 2 / a) ≤ conductivity e ue uh n p ∧
      (conductivity e ue uh a (ni ^ 2 / a) = conductivity e ue uh n p ↔ n = a) := by
  intro a
  have ha : 0 < a := mul_pos hi (Real.sqrt_pos.mpr (div_pos hv hu))
  have hbal : a ^ 2 * ue = ni ^ 2 * uh := by
    dsimp [a]
    rw [mul_pow, Real.sq_sqrt (div_pos hv hu).le]
    field_simp
  have hmin : conductivity e ue uh a (ni ^ 2 / a) = 2 * e * a * ue := by
    unfold conductivity
    field_simp
    linear_combination -hbal
  have hdiff : n * (conductivity e ue uh n p - 2 * e * a * ue) = e * ue * (n - a) ^ 2 := by
    unfold conductivity
    linear_combination e * uh * hm - e * hbal
  rw [hmin]
  have hnon := mul_nonneg (mul_pos he hu).le (sq_nonneg (n - a))
  constructor
  · exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_left hn).mp (hdiff ▸ hnon))
  · constructor
    · intro H
      rw [← H, sub_self, mul_zero] at hdiff
      have hz := (mul_eq_zero.mp hdiff.symm).resolve_left (mul_pos he hu).ne'
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hz)
    · intro H
      rw [H, sub_self, zero_pow (by decide), mul_zero] at hdiff
      exact (sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left ha.ne')).symm.trans (by rw [H])

/-- Illustrative silicon-like DOS masses (1.08 and 0.56 in free-electron mass
units), gap 1.12 and thermal energy 0.026 in eV. The positive intrinsic
populations coincide and the Fermi level lies below 0.56 eV. -/
theorem silicon_like_witness (h : ℝ) (hh : 0 < h) :
    let F := intrinsicLevel 1.08 0.56 0.026 1.12 0
    0 < electronDensity 1.08 h 0.026 1.12 F ∧
      electronDensity 1.08 h 0.026 1.12 F = holeDensity 0.56 h 0.026 0 F ∧ F < 0.56 := by
  intro F
  have hF := (intrinsic_level_iff (by norm_num : (0 : ℝ) < 1.08) (by norm_num) hh
    (by norm_num) 1.12 0 F).2 rfl
  refine ⟨?_, hF, ?_⟩
  · rw [electronDensity_eq (by norm_num) hh (by norm_num)]
    exact mul_pos (effective_pos (by norm_num) hh (by norm_num)) (exp_pos _)
  · have H := (intrinsic_level_shifts (by norm_num : (0 : ℝ) < 1.08)
      (by norm_num : (0 : ℝ) < 0.56) (by norm_num : (0 : ℝ) < 0.026) 1.12 0).2.2 (by norm_num)
    convert H using 1
    norm_num

end
end FormalChem.MaterialsAndSolidState.SemiconductorCarriers
