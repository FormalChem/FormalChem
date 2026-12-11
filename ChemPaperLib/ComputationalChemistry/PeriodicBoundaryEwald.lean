import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Algebra.Order.Round

/-!
# Minimum images and Ewald summation in a unit cubic crystal

Distances are measured in cell edges. The heat variable is the conventional Ewald
inverse length divided by √π. Thus twice the integral of exp(-π r² t²) is 1/r.
Using ordered pairs absorbs this factor of two into the pair-counting factor 1/2.
The reciprocal boundary condition omits the uniform mode (conducting exterior).

## ModelAssumptions

Neutrality gives a finite zero-mode limit and makes the total energy independent
of the positive Ewald parameter. A nonzero charge makes the sum of squared charges
positive, so the self-energy correction is strictly negative. Separation gives
positive squared distances for all periodic images of distinct particles, where
the Coulomb splitting formula applies.
-/
noncomputable section

namespace ChemPaperLib.ComputationalChemistry.PeriodicBoundaryEwald

open Filter MeasureTheory Set Real
open scoped Topology FourierTransform

abbrev Point := Fin 3 → ℝ
abbrev Mode := ℤ × ℤ × ℤ

def image (x : Point) (n : Fin 3 → ℤ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (fun j => x j - (n j : ℝ))

def nearest (x : Point) (j : Fin 3) := round (x j)

def mic (x y : Point) := ‖image (x - y) (nearest (x - y))‖

theorem mic_nearest (x y : Point) (n : Fin 3 → ℤ) : mic x y ≤ ‖image (x - y) n‖ := by
  unfold mic
  rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
  apply Real.sqrt_le_sqrt
  apply Finset.sum_le_sum
  intro i _
  exact pow_le_pow_left₀ (abs_nonneg _) (round_le _ _) 2

theorem mic_triangle (x y z : Point) : mic x z ≤ mic x y + mic y z := by
  apply (mic_nearest x z (nearest (x-y) + nearest (y-z))).trans
  have h : image (x-z) (nearest (x-y) + nearest (y-z)) =
      image (x-y) (nearest (x-y)) + image (y-z) (nearest (y-z)) := by
    ext i
    simp [image]
    ring
  rw [h]
  exact norm_add_le _ _

theorem mic_periodic (x y : Point) (n m : Fin 3 → ℤ) :
    mic (x + fun i => (n i : ℝ)) (y + fun i => (m i : ℝ)) = mic x y := by
  unfold mic
  congr 1
  ext i
  change x i + n i - (y i + m i) - (round (x i + n i - (y i + m i)) : ℝ) = _
  rw [show x i + n i - (y i + m i) = (x i-y i) + ((n i-m i : ℤ) : ℝ) by push_cast; ring,
    round_add_intCast]
  change _ = x i - y i - (round (x i-y i) : ℝ)
  push_cast
  ring

/-- Sharp universal uniqueness criterion for a closed interaction ball. -/
theorem cutoff_unique_iff (R : ℝ) :
    (∀ (x : Point) (n m : Fin 3 → ℤ), ‖image x n‖ ≤ R → ‖image x m‖ ≤ R → n = m) ↔
      R < 1/2 := by
  constructor
  · contrapose!
    intro h
    let x : Point := ![1/2, 0, 0]
    let e : Fin 3 → ℤ := ![1, 0, 0]
    refine ⟨x, 0, e, ?_, ?_, ?_⟩
    · convert h using 1
      norm_num [PiLp.norm_eq_of_L2, image, x, Fin.sum_univ_three, Real.norm_eq_abs,
        show √(4:ℝ) = 2 by rw [Real.sqrt_eq_iff_eq_sq] <;> norm_num]
    · convert h using 1
      norm_num [PiLp.norm_eq_of_L2, image, x, e, Fin.sum_univ_three, Real.norm_eq_abs,
        show √(4:ℝ) = 2 by rw [Real.sqrt_eq_iff_eq_sq] <;> norm_num]
    · intro he
      have := congrFun he 0
      norm_num [e] at this
  · intro h x n m hn hm
    funext i
    have hn' := (PiLp.norm_apply_le (image x n) i).trans hn
    have hm' := (PiLp.norm_apply_le (image x m) i).trans hm
    change |x i - (n i : ℝ)| ≤ R at hn'
    change |x i - (m i : ℝ)| ≤ R at hm'
    obtain ⟨a,b⟩ := abs_le.mp hn'
    obtain ⟨c,d⟩ := abs_le.mp hm'
    have h₁ : (n i : ℝ) < (m i : ℝ) + 1 := by linarith
    have h₂ : (m i : ℝ) < (n i : ℝ) + 1 := by linarith
    have : n i < m i + 1 := by exact_mod_cast h₁
    have : m i < n i + 1 := by exact_mod_cast h₂
    omega

def radiusSq (x : Point) (n : Mode) : ℝ :=
  (x 0 + n.1)^2 + (x 1 + n.2.1)^2 + (x 2 + n.2.2)^2

private theorem radius_nonneg (x : Point) (n : Mode) : 0 ≤ radiusSq x n := by
  unfold radiusSq
  positivity

def gaussian (c : ℝ) (x : Point) (n : Mode) := exp (-c * radiusSq x n)

private theorem sumGauss₁ {c : ℝ} (hc : 0 < c) (x : ℝ) :
    Summable (fun n : ℤ => exp (-c * (x + n)^2)) := by
  have base {b : ℝ} (hb : 0 < b) : Summable (fun n : ℤ => exp (-b * (n:ℝ)^2)) := by
    have hn : Summable (fun n : ℕ => exp (-b * (n:ℝ)^2)) := by
      apply Summable.of_nonneg_of_le (fun _ => (exp_pos _).le) (f := fun n : ℕ => (exp (-b))^n)
      · intro n
        rw [← Real.exp_nat_mul, Real.exp_le_exp]
        have : (n:ℝ) ≤ (n:ℝ)^2 := by exact_mod_cast (show n ≤ n^2 by nlinarith)
        nlinarith
      · apply summable_geometric_of_lt_one (exp_pos _).le
        simpa using hb
    simpa [summable_int_iff_summable_nat_and_neg] using And.intro hn hn
  apply Summable.of_nonneg_of_le (fun _ => (exp_pos _).le) _ ((base (half_pos hc)).mul_left (exp (c*x^2)))
  intro n
  rw [← exp_add, exp_le_exp]
  nlinarith [mul_nonneg hc.le (sq_nonneg ((n:ℝ) + 2*x))]

private def triple {K : Type*} [Mul K] (f g h : ℤ → K) (n : Mode) :=
  f n.1 * (g n.2.1 * h n.2.2)

private theorem triple_sum {K : Type*} [NormedRing K] [CompleteSpace K] (f g h : ℤ → K)
    (hf : Summable (fun n => ‖f n‖)) (hg : Summable (fun n => ‖g n‖))
    (hh : Summable (fun n => ‖h n‖)) :
    (∑' n, triple f g h n) = (∑' n, f n) * ((∑' n, g n) * ∑' n, h n) := by
  rw [tsum_mul_tsum_of_summable_norm hg hh, tsum_mul_tsum_of_summable_norm hf (hg.mul_norm hh)]
  rfl

private theorem gauss_factor (c : ℝ) (x : Point) (n : Mode) :
    gaussian c x n = triple (fun k => exp (-c*(x 0+k)^2))
      (fun k => exp (-c*(x 1+k)^2)) (fun k => exp (-c*(x 2+k)^2)) n := by
  unfold gaussian radiusSq triple
  rw [← exp_add, ← exp_add]
  congr 1
  ring

theorem lattice_gaussian_summable {c : ℝ} (hc : 0 < c) (x : Point) : Summable (gaussian c x) := by
  have h (j : Fin 3) := sumGauss₁ hc (x j)
  change Summable (fun n => gaussian c x n)
  simpa only [gauss_factor, triple] using
    (h 0).mul_of_nonneg ((h 1).mul_of_nonneg (h 2) (fun _ => (exp_pos _).le)
      (fun _ => (exp_pos _).le)) (fun _ => (exp_pos _).le) (fun _ => mul_nonneg (exp_pos _).le (exp_pos _).le)

def phase (x : Point) (k : Mode) : ℂ :=
  triple (fun n => fourier n (x 0 : UnitAddCircle))
    (fun n => fourier n (x 1 : UnitAddCircle)) (fun n => fourier n (x 2 : UnitAddCircle)) k

private theorem norm_phase (x : Point) (k : Mode) : ‖phase x k‖ = 1 := by
  simp only [phase, triple, norm_mul, fourier_apply, Circle.norm_coe, mul_one]

private def wave (a x : ℝ) (k : ℤ) : ℂ :=
  (exp (-π / a^2 * (k:ℝ)^2) : ℂ) * fourier k (x : UnitAddCircle)

private theorem norm_wave (a x : ℝ) (k : ℤ) : ‖wave a x k‖ = exp (-π / a^2 * (k:ℝ)^2) := by
  simp only [wave, norm_mul, fourier_apply, Circle.norm_coe, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (exp_pos _)]

private theorem wave_sum {a : ℝ} (ha : 0 < a) (x : ℝ) : Summable fun k => ‖wave a x k‖ := by
  simpa [norm_wave, neg_div] using sumGauss₁ (div_pos pi_pos (sq_pos_of_pos ha)) 0

private theorem poisson₁ {a : ℝ} (ha : 0 < a) (x : ℝ) :
    Complex.ofReal (∑' n : ℤ, exp (-(π*a^2)*(x+n)^2)) = (a:ℂ)⁻¹ * ∑' k, wave a x k := by
  let f : ℝ → ℂ := fun y => Complex.exp (-π * ((a^2:ℝ):ℂ) * y^2)
  have hf : 𝓕 f = fun y : ℝ => (a:ℂ)⁻¹ * (exp (-π/a^2*y^2) : ℂ) := by
    rw [show 𝓕 f = _ from fourier_gaussian_pi (by exact sq_pos_of_pos ha :
      0 < ((a^2:ℝ):ℂ).re)]
    have hpow : (((a^2:ℝ):ℂ) ^ (1/2:ℂ)) = (a:ℂ) := by
      rw [show (1/2:ℂ) = ((1/2:ℝ):ℂ) by norm_num, ← Complex.ofReal_cpow (sq_nonneg a),
        ← Real.sqrt_eq_rpow, Real.sqrt_sq ha.le]
    funext y
    rw [hpow]
    push_cast
    simp [one_div]
  have decay : f =O[cocompact ℝ] (fun y : ℝ => |y|^(-(2:ℝ))) := by
    have h := isLittleO_exp_neg_mul_sq_cocompact (a := ((π*a^2:ℝ):ℂ))
      (by exact mul_pos pi_pos (sq_pos_of_pos ha)) (-2)
    simpa [f, neg_mul] using h.isBigO
  have hw : Summable fun k : ℤ => 𝓕 f k := by
    rw [hf]
    have hs : Summable (fun k : ℤ => exp (-π/a^2*(k:ℝ)^2)) := by
      simpa only [zero_add, neg_div] using sumGauss₁ (div_pos pi_pos (sq_pos_of_pos ha)) 0
    exact (Complex.hasSum_ofReal.mpr hs.hasSum).summable.mul_left _
  have hp := Real.tsum_eq_tsum_fourier_of_rpow_decay_of_summable (f := f)
    (by dsimp [f]; fun_prop) one_lt_two decay hw x
  rw [Complex.ofReal_tsum]
  rw [← tsum_mul_left]
  rw [hf] at hp
  simpa only [f, wave, Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_neg,
    Complex.ofReal_pow, Complex.ofReal_add, Complex.ofReal_intCast, neg_mul, mul_assoc] using hp

private theorem wave_factor (a : ℝ) (x : Point) (k : Mode) :
    triple (wave a (x 0)) (wave a (x 1)) (wave a (x 2)) k =
      (gaussian (π/a^2) 0 k : ℂ) * phase x k := by
  simp only [triple, wave, phase, gauss_factor, Pi.zero_apply, zero_add, Complex.ofReal_mul, neg_div]
  ring

/-- The shifted, three-dimensional Poisson identity, including the zero mode. -/
theorem gaussian_poisson {a : ℝ} (ha : 0 < a) (x : Point) :
    (∑' n, gaussian (π*a^2) x n) =
      ∑' k, a⁻¹^3 * gaussian (π/a^2) 0 k * (phase x k).re := by
  let c := π*a^2
  have hc : 0 < c := mul_pos pi_pos (sq_pos_of_pos ha)
  let g (j : Fin 3) (n : ℤ) := exp (-c*(x j+n)^2)
  have hg (j) : Summable (fun n => ‖g j n‖) := (sumGauss₁ hc (x j)).norm
  have hw (j : Fin 3) := wave_sum ha (x j)
  have h : Complex.ofReal (∑' n, gaussian c x n) =
      (a:ℂ)⁻¹^3 * ∑' k, triple (wave a (x 0)) (wave a (x 1)) (wave a (x 2)) k := by
    simp_rw [gauss_factor]
    rw [triple_sum _ _ _ (hg 0) (hg 1) (hg 2), triple_sum _ _ _ (hw 0) (hw 1) (hw 2)]
    simp only [Complex.ofReal_mul, g, c, poisson₁ ha]
    ring
  have hs := (hw 0).mul_norm ((hw 1).mul_norm (hw 2))
  have hs' := (hs.of_norm.mul_left ((a:ℂ)⁻¹^3))
  rw [← tsum_mul_left] at h
  have hr := congrArg Complex.re h
  change Summable (fun k => (a:ℂ)⁻¹^3 * triple (wave a (x 0)) (wave a (x 1)) (wave a (x 2)) k) at hs'
  rw [Complex.re_tsum hs'] at hr
  simpa only [Complex.ofReal_re, wave_factor, ← Complex.ofReal_inv, ← Complex.ofReal_pow, ← mul_assoc,
    ← Complex.ofReal_mul, Complex.re_ofReal_mul] using hr

/-- The positive-radius short-range kernel, with the factor 1/2 for ordered pairs. -/
def screened (a d : ℝ) := ∫ t in Ioi a, exp (-(π*d)*t^2)

theorem coulomb_split {r : ℝ} (hr : 0 < r) (a : ℝ) :
    (∫ t in (0:ℝ)..a, exp (-(π*r^2)*t^2)) + screened a (r^2) = 1/(2*r) := by
  have hi := integrable_exp_neg_mul_sq (mul_pos pi_pos (sq_pos_of_pos hr))
  rw [screened, intervalIntegral.integral_interval_add_Ioi hi.integrableOn hi.integrableOn,
    integral_gaussian_Ioi, div_mul_eq_div_div, div_self pi_pos.ne', Real.sqrt_div (by norm_num),
    Real.sqrt_one, Real.sqrt_sq hr.le]
  ring

/-- At coincidence the omitted singular image leaves precisely the Ewald self correction. -/
def realTerm (x : Point) (n : Mode) (a : ℝ) :=
  if radiusSq x n = 0 then -a else screened a (radiusSq x n)

private theorem eventually_large (x : Point) : ∀ᶠ n : Mode in cofinite, 1 ≤ radiusSq x n := by
  have h := (lattice_gaussian_summable zero_lt_one x).tendsto_cofinite_zero
  filter_upwards [h.eventually_lt_const (exp_pos (-1))] with n hn
  simpa [gaussian] using (le_of_lt (Real.exp_lt_exp.mp hn))

theorem real_space_abs_summable {a : ℝ} (ha : 0 < a) (x : Point) :
    Summable (fun n => ‖realTerm x n a‖) := by
  let c := π*a^2/2
  let b := π/2
  have hb : 0 < b := half_pos pi_pos
  have hc : 0 < c := by dsimp [c]; positivity
  have hi := integrable_exp_neg_mul_sq hb
  apply Summable.abs
  apply Summable.of_norm_bounded_eventually ((lattice_gaussian_summable hc x).mul_right
    (∫ t in Ioi a, exp (-b*t^2)))
  filter_upwards [eventually_large x] with n hn
  have hd : 0 < radiusSq x n := lt_of_lt_of_le zero_lt_one hn
  simp only [realTerm, ite_eq_right hd.ne', screened, Real.norm_eq_abs, abs_of_nonneg
    (integral_nonneg (fun _ => (exp_pos _).le))]
  rw [← MeasureTheory.integral_const_mul]
  apply setIntegral_mono_on (integrable_exp_neg_mul_sq (mul_pos pi_pos hd)).integrableOn
    (hi.integrableOn.const_mul _) measurableSet_Ioi
  intro t ht
  rw [gaussian, ← exp_add, exp_le_exp]
  have ht' : a^2 ≤ t^2 := pow_le_pow_left₀ ha.le (le_of_lt ht) 2
  dsimp [c,b]
  nlinarith [mul_nonneg (mul_nonneg pi_pos.le hd.le) (sub_nonneg.mpr ht'),
    mul_nonneg (mul_nonneg pi_pos.le (sub_nonneg.mpr hn)) (sq_nonneg t)]

/-- Reciprocal Gaussian with Coulomb multiplier, excluding the uniform Fourier mode. -/
def reciprocalTerm (x : Point) (k : Mode) (a : ℝ) :=
  if k = 0 then 0 else gaussian (π/a^2) 0 k / (2*π*radiusSq 0 k) * (phase x k).re

theorem reciprocal_space_abs_summable {a : ℝ} (ha : 0 < a) (x : Point) :
    Summable (fun k => ‖reciprocalTerm x k a‖) := by
  apply Summable.abs
  apply Summable.of_norm_bounded_eventually ((lattice_gaussian_summable
    (div_pos pi_pos (sq_pos_of_pos ha)) 0).mul_right (1/(2*π)))
  filter_upwards [eventually_large 0] with k hk
  have hp := (Complex.abs_re_le_norm (phase x k)).trans (norm_phase x k).le
  have hd : 0 < radiusSq 0 k := lt_of_lt_of_le zero_lt_one hk
  have hk₀ : k ≠ 0 := by rintro rfl; norm_num [radiusSq] at hk
  have hg : 0 ≤ gaussian (π/a^2) 0 k := (exp_pos _).le
  simp only [reciprocalTerm, ite_eq_right hk₀, Real.norm_eq_abs, abs_mul, abs_div, abs_of_nonneg hg,
    abs_of_pos (show 0 < 2*π*radiusSq 0 k by positivity)]
  calc
    _ ≤ gaussian (π/a^2) 0 k / (2*π*radiusSq 0 k) * 1 := by gcongr
    _ ≤ _ := by
      rw [mul_one, mul_one_div]
      exact div_le_div_of_nonneg_left hg (by positivity) (by nlinarith [mul_nonneg pi_pos.le (sub_nonneg.mpr hk)])

private theorem realTerm_deriv (x : Point) (n : Mode) (a : ℝ) :
    HasDerivAt (realTerm x n) (-gaussian (π*a^2) x n) a := by
  let d := radiusSq x n
  by_cases hz : d = 0
  · change HasDerivAt (fun t => realTerm x n t) _ a
    change radiusSq x n = 0 at hz
    simp only [realTerm, hz, ite_true, gaussian, mul_zero, Real.exp_zero]
    exact hasDerivAt_neg' a
  have hd : 0 < d := lt_of_le_of_ne (radius_nonneg x n) (Ne.symm hz)
  let g (t : ℝ) := exp (-(π*d)*t^2)
  have hg : Continuous g := by dsimp [g]; fun_prop
  have he : realTerm x n = fun t => (∫ s in Ioi (0:ℝ), g s) - ∫ s in (0:ℝ)..t, g s := by
    funext t
    have hi := integrable_exp_neg_mul_sq (mul_pos pi_pos hd)
    have h := intervalIntegral.integral_interval_add_Ioi (a := 0) (b := t)
      hi.integrableOn hi.integrableOn
    change (if d = 0 then -t else ∫ s in Ioi t, g s) = _
    rw [ite_eq_right hz]
    exact eq_sub_of_add_eq' h
  rw [he]
  have h := intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 a)
    hg.aestronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
  convert (h.const_sub (∫ s in Ioi (0:ℝ), g s)) using 1
  dsimp [g, gaussian, d]
  ring_nf

private theorem origin_unique {k : Mode} (h : radiusSq 0 k = 0) : k = 0 := by
  rcases k with ⟨i,j,k⟩
  simp only [radiusSq, Pi.zero_apply, zero_add] at h
  have hi : (i : ℝ) = 0 := by nlinarith [sq_nonneg (j:ℝ), sq_nonneg (k:ℝ)]
  have hj : (j : ℝ) = 0 := by nlinarith [sq_nonneg (i:ℝ), sq_nonneg (k:ℝ)]
  have hk : (k : ℝ) = 0 := by nlinarith [sq_nonneg (i:ℝ), sq_nonneg (j:ℝ)]
  simp_all

/-- Primitive of the omitted uniform heat mode a⁻³. Its charge-weighted sum vanishes
in a neutral cell. -/
private def uniformCorrection (a : ℝ) := -(1/(2*a^2))

private def corrected (x : Point) (k : Mode) (a : ℝ) :=
  reciprocalTerm x k a + if k = 0 then uniformCorrection a else 0

private def waveDensity (x : Point) (k : Mode) (a : ℝ) :=
  a⁻¹^3 * gaussian (π/a^2) 0 k * (phase x k).re

private theorem corrected_deriv {a : ℝ} (ha : 0 < a) (x : Point) (k : Mode) :
    HasDerivAt (corrected x k) (waveDensity x k a) a := by
  change HasDerivAt (fun t => corrected x k t) _ a
  by_cases hz : k = 0
  · subst k
    have h := (((hasDerivAt_const a (1:ℝ)).div (((hasDerivAt_id a).pow 2).const_mul 2)
      (by dsimp; positivity)).neg)
    simpa only [corrected, reciprocalTerm, waveDensity, uniformCorrection, gaussian, radiusSq,
      phase, triple, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, Int.cast_zero, zero_add,
      zero_pow (by decide : 2 ≠ 0), add_zero, mul_zero, Real.exp_zero, div_zero, zero_mul,
      ite_true, fourier_zero, mul_one, Complex.one_re] using
      (show HasDerivAt (fun t : ℝ => -(1/(2*t^2))) (a⁻¹^3) a by
        convert h using 1 <;> first | rfl | (dsimp; field_simp; ring))
  · have hd : radiusSq 0 k ≠ 0 := fun h => hz (origin_unique h)
    have h := (((((hasDerivAt_const a (-π)).div ((hasDerivAt_id a).pow 2) (pow_ne_zero 2 ha.ne')).mul_const
      (radiusSq 0 k)).exp.div_const (2*π*radiusSq 0 k)).mul_const (phase x k).re)
    simp only [corrected, ite_eq_right hz, add_zero, reciprocalTerm, waveDensity, gaussian, ← neg_div]
    convert h using 1 <;> first | rfl | (dsimp; field_simp [ha.ne', hd, pi_ne_zero]; ring)

private theorem corrected_summable {a : ℝ} (ha : 0 < a) (x : Point) :
    Summable (fun k => corrected x k a) := by
  apply (reciprocal_space_abs_summable ha x).of_norm.add
  exact (hasSum_ite_eq 0 (uniformCorrection a)).summable

private theorem gaussian_antitone {c b : ℝ} (h : c ≤ b) (x : Point) (k : Mode) :
    gaussian b x k ≤ gaussian c x k := by
  apply exp_le_exp.mpr
  exact mul_le_mul_of_nonneg_right (neg_le_neg h) (radius_nonneg x k)

private theorem realSum_deriv {a : ℝ} (ha : 0 < a) (x : Point) :
    HasDerivAt (fun t => ∑' n, realTerm x n t) (-(∑' n, gaussian (π*a^2) x n)) a := by
  rw [← tsum_neg]
  apply hasDerivAt_tsum_of_isPreconnected (t := Ioi (a/2))
    (lattice_gaussian_summable (c := π*(a/2)^2) (by positivity) x)
    isOpen_Ioi isPreconnected_Ioi (fun n t _ => realTerm_deriv x n t) _ (y₀ := a)
    (by exact half_lt_self ha) (real_space_abs_summable ha x).of_norm (half_lt_self ha)
  intro n t ht
  rw [norm_neg, Real.norm_of_nonneg (show 0 ≤ gaussian _ x n from (exp_pos _).le)]
  apply gaussian_antitone
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (le_of_lt ht) 2) pi_pos.le

private theorem waveDensity_bound {a t : ℝ} (ha : 0 < a) (ht : t ∈ Ioo (a/2) (2*a))
    (x : Point) (k : Mode) :
    ‖waveDensity x k t‖ ≤ (a/2)⁻¹^3 * gaussian (π/(2*a)^2) 0 k := by
  have hhalf := half_pos ha
  have ht₀ := hhalf.trans ht.1
  have h₁ : t⁻¹^3 ≤ (a/2)⁻¹^3 :=
    pow_le_pow_left₀ (inv_nonneg.mpr ht₀.le) ((inv_le_inv₀ ht₀ hhalf).mpr ht.1.le) 3
  have h₂ := gaussian_antitone (x := (0:Point)) (k := k)
    (show π/(2*a)^2 ≤ π/t^2 from div_le_div_of_nonneg_left pi_pos.le (sq_pos_of_pos ht₀)
      (pow_le_pow_left₀ ht₀.le ht.2.le 2))
  have hp := (Complex.abs_re_le_norm (phase x k)).trans (norm_phase x k).le
  simp only [waveDensity, Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg (inv_nonneg.mpr ht₀.le) 3),
    abs_of_nonneg (show 0 ≤ gaussian _ 0 k from (exp_pos _).le)]
  exact (mul_le_mul_of_nonneg_left hp (mul_nonneg (by positivity) (show 0 ≤ gaussian (π/t^2) 0 k from (exp_pos _).le))).trans
    (by simpa only [mul_one] using mul_le_mul h₁ h₂ (exp_pos _).le (by positivity))

private theorem correctedSum_deriv {a : ℝ} (ha : 0 < a) (x : Point) :
    HasDerivAt (fun t => ∑' k, corrected x k t) (∑' k, waveDensity x k a) a := by
  have hmem : a ∈ Ioo (a/2) (2*a) := ⟨half_lt_self ha, by linarith⟩
  apply hasDerivAt_tsum_of_isPreconnected (t := Ioo (a/2) (2*a))
    ((lattice_gaussian_summable (c := π/(2*a)^2) (by positivity) 0).mul_left ((a/2)⁻¹^3))
    isOpen_Ioo isPreconnected_Ioo (fun k t ht => corrected_deriv ((half_pos ha).trans ht.1) x k)
    (fun k t ht => waveDensity_bound ha ht x k) hmem (corrected_summable ha x) hmem

def pairEnergy (x : Point) (a : ℝ) := (∑' n, realTerm x n a) + ∑' k, reciprocalTerm x k a

private theorem pair_corrected_deriv {a : ℝ} (ha : 0 < a) (x : Point) :
    HasDerivAt (fun t => (∑' n, realTerm x n t) + ∑' k, corrected x k t) 0 a := by
  convert (realSum_deriv ha x).add (correctedSum_deriv ha x) using 1
  rw [gaussian_poisson ha]
  exact (neg_add_cancel _).symm

private theorem pair_shift {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x : Point) :
    pairEnergy x a + uniformCorrection a = pairEnergy x b + uniformCorrection b := by
  let f (t : ℝ) := (∑' n, realTerm x n t) + ∑' k, corrected x k t
  have hd (t : ℝ) (ht : t ∈ Ioi (0:ℝ)) : HasDerivAt f 0 t := pair_corrected_deriv ht x
  have he := isOpen_Ioi.eqOn_of_deriv_eq (f := f) (g := fun _ => f b) isPreconnected_Ioi
    (fun t ht => (hd t ht).differentiableAt.differentiableWithinAt) (differentiableOn_const _)
    (fun t ht => by rw [(hd t ht).deriv, deriv_const]) hb rfl ha
  have h (t : ℝ) (ht : 0 < t) : f t = pairEnergy x t + uniformCorrection t := by
    unfold f pairEnergy corrected
    rw [((reciprocal_space_abs_summable ht x).of_norm).tsum_add
      (hasSum_ite_eq 0 (uniformCorrection t)).summable, (hasSum_ite_eq 0 (uniformCorrection t)).tsum_eq]
    ring
  exact (h a ha).symm.trans (he.trans (h b hb))

variable {ι : Type*} [Fintype ι]

def totalEnergy (q : ι → ℝ) (p : ι → Point) (a : ℝ) :=
  ∑ i, ∑ j, q i * q j * pairEnergy (p i - p j) a

private theorem constant_pair_sum (q : ι → ℝ) (c : ℝ) :
    (∑ i, ∑ j, q i * q j * c) = (∑ i, q i)^2 * c := by
  simp only [← Finset.sum_mul, ← Finset.mul_sum, sq]

theorem zero_mode_weight (q : ι → ℝ) (p : ι → Point) :
    (∑ i, ∑ j, q i * q j * (phase (p i-p j) 0).re) = (∑ i, q i)^2 := by
  simpa [phase, triple] using constant_pair_sum q 1

/-- A positive mass ε regularizes the zero-mode denominator |k|² + ε². -/
def uniformEnergy (q : ι → ℝ) (ε : ℝ) := ((∑ i, q i)^2/(2*π)) * (ε⁻¹)^2

theorem nonneutral_zero_mode_diverges (q : ι → ℝ) (hq : ∑ i, q i ≠ 0) :
    Tendsto (uniformEnergy q) (𝓝[>] (0:ℝ)) atTop ∧
      ∀ (p : ι → Point) (a : ℝ), Tendsto (fun ε => totalEnergy q p a + uniformEnergy q ε)
        (𝓝[>] (0:ℝ)) atTop := by
  have h : Tendsto (uniformEnergy q) (𝓝[>] (0:ℝ)) atTop :=
    ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_inv_nhdsGT_zero).const_mul_atTop
      (div_pos (sq_pos_of_ne_zero hq) (by positivity))
  exact ⟨h, fun p a => tendsto_atTop_add_const_left _ _ h⟩

theorem neutrality_iff_finite_zero_mode (q : ι → ℝ) :
    (∃ L, Tendsto (uniformEnergy q) (𝓝[>] (0:ℝ)) (𝓝 L)) ↔ ∑ i, q i = 0 := by
  constructor
  · rintro ⟨L,hL⟩
    by_contra hn
    exact not_tendsto_atTop_of_tendsto_nhds hL (nonneutral_zero_mode_diverges q hn).1
  · intro h
    refine ⟨0, ?_⟩
    change Tendsto (fun ε => uniformEnergy q ε) _ _
    simp [uniformEnergy, h]

theorem reciprocal_zero_excluded (x : Point) (a : ℝ) :
    (∑' k, reciprocalTerm x k a) = ∑' k : {k : Mode // k ≠ 0}, reciprocalTerm x k a := by
  symm
  exact tsum_subtype_eq_of_support_subset (f := fun k => reciprocalTerm x k a)
    (s := {k : Mode | k ≠ 0}) (fun k hk he => hk (by subst k; simp [reciprocalTerm]))

/-- Removing the analytic uniform correction multiplies it by the square of total charge. -/
theorem total_energy_alpha_invariant (q : ι → ℝ) (p : ι → Point) (hq : ∑ i, q i = 0)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : totalEnergy q p a = totalEnergy q p b := by
  have h (t : ℝ) :
      (∑ i, ∑ j, q i*q j*(pairEnergy (p i-p j) t + uniformCorrection t)) = totalEnergy q p t := by
    simp only [mul_add, Finset.sum_add_distrib, constant_pair_sum, hq, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, zero_mul, add_zero, totalEnergy]
  rw [← h a, ← h b]
  simp_rw [pair_shift ha hb]

structure ModelAssumptions (q : ι → ℝ) (p : ι → Point) : Prop where
  neutral : ∑ i, q i = 0
  charged : ∃ i, q i ≠ 0
  separated : ∀ i j, i ≠ j → ∀ n, radiusSq (p i - p j) n ≠ 0

/-- A dipole with unit opposite charges, separated by half an edge. -/
theorem model_exists : ∃ (q : Fin 2 → ℝ) (p : Fin 2 → Point), ModelAssumptions q p := by
  let q : Fin 2 → ℝ := ![1, -1]
  let p (i : Fin 2) : Point := ![(i:ℕ)/2, 0, 0]
  refine ⟨q,p, ⟨by norm_num [q, Fin.sum_univ_two], ⟨0, by norm_num [q]⟩, ?_⟩⟩
  intro i j hij n hz
  have h : ((i:ℕ):ℝ)/2 - ((j:ℕ):ℝ)/2 + (n.1:ℝ) = 0 := by
    simp [radiusSq, p] at hz
    nlinarith [sq_nonneg (n.2.1:ℝ), sq_nonneg (n.2.2:ℝ)]
  have h' : ((i:ℕ):ℤ) - ((j:ℕ):ℤ) + 2*n.1 = 0 := by
    exact_mod_cast (show ((i:ℕ):ℝ) - ((j:ℕ):ℝ) + 2*(n.1:ℝ) = 0 by linarith)
  omega

theorem modelAssumptions_bridge {q : ι → ℝ} {p : ι → Point} (M : ModelAssumptions q p)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∀ i j, Summable (fun n => ‖realTerm (p i-p j) n a‖) ∧
      Summable (fun k => ‖reciprocalTerm (p i-p j) k a‖)) ∧
    (∀ i j, i ≠ j → ∀ n, let d := radiusSq (p i - p j) n
      0 < d ∧ (∫ t in (0:ℝ)..a, exp (-(π*d)*t^2)) + realTerm (p i-p j) n a = 1/(2*√d)) ∧
    (∃ L, Tendsto (uniformEnergy q) (𝓝[>] (0:ℝ)) (𝓝 L)) ∧
    totalEnergy q p a = totalEnergy q p b ∧
    0 < ∑ i, q i ^ 2 ∧ -a * (∑ i, q i ^ 2) < 0 := by
  obtain ⟨i, hi⟩ := M.charged
  have hsq : 0 < ∑ j, q j ^ 2 :=
    Finset.sum_pos' (fun j _ => sq_nonneg (q j)) ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero hi⟩
  refine ⟨fun i j => ⟨real_space_abs_summable ha (p i-p j), reciprocal_space_abs_summable ha (p i-p j)⟩,
    ?_, (neutrality_iff_finite_zero_mode q).2 M.neutral, total_energy_alpha_invariant q p M.neutral ha hb,
    hsq, mul_neg_of_neg_of_pos (neg_lt_zero.mpr ha) hsq⟩
  intro i j hij n
  have hd := lt_of_le_of_ne (radius_nonneg (p i-p j) n) (M.separated i j hij n).symm
  refine ⟨hd, ?_⟩
  simpa only [realTerm, ite_eq_right hd.ne', Real.sq_sqrt hd.le] using
    coulomb_split (Real.sqrt_pos.mpr hd) a

end ChemPaperLib.ComputationalChemistry.PeriodicBoundaryEwald
