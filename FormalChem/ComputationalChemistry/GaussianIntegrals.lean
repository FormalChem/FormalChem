module
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Chemlib.Foundations.Premises
public import Chemlib.QuantumChemistry.GaussianIntegrals
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.MeasureTheory.Integral.Gamma
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
/-! # Cartesian Gaussian integrals
The primitives are unnormalised Cartesian Gaussians on three-dimensional Lebesgue
space. All polynomial moments are evaluated by a finite coefficient sum of Gamma values.
In the six-dimensional ERI,
the shear `(r,y) ↦ (r+y,y)` gives relative and electron coordinates with unit Jacobian.
Mixed derivatives of the resulting Boys expression generate arbitrary Cartesian
angular momenta. The derivative under the integral is justified by integrable
exponential bounds. The nuclear attraction for charge `Z` includes a factor `-Z`.
## Cost of the angular recurrence
In a unit-cost arithmetic model with all predecessor integrals available, a horizontal
transfer uses a fixed number of operations. A cold recurrence from zero also depends
on angular order. For any bound `c`, the primitive with `c+1` quanta on just one axis
has `c+1` source-derivative levels. A uniform bound on order or precomputed predecessors
is needed for the respective bounded-cost interpretation. The counterexample concerns
the recurrence evaluated here.
The division-free Boys recurrence holds at every real argument. Its divided forward
form requires `T ≠ 0`. At `T = 0` the integral gives `F₁(0) = 1/3`, while Lean's
totalised quotient in that forward step is zero. Coulomb kernels use the inverse
Euclidean distance away from coincidence. The coincidence set has measure zero.
Reference: Helgaker, Jørgensen and Olsen, *Molecular Electronic-Structure Theory* (2000), Chapter 6.
## GaussianIntegralModel
- **Premise structure**: `GaussianIntegralModel` fixes exponents and displacement.
- **Physical idealizations**: Normalized Cartesian s orbitals in free space.
- **Validity regime**: Positive exponents and separated centres.
- **Failure modes**: Coincident nuclei have no finite inverse separation.
- **Regime-independent results**: The undivided Boys identity includes zero.
## Physical Scope
- Completing the square gives the product centre and a product of one-dimensional overlap moments.
- Applying the Cartesian Laplacian to the ket gives the kinetic matrix element.
- Coulomb uses a half-line Gaussian kernel representation, Fubini, and `t = u / √(p + u²)`.
- The six-dimensional ERI shear and Boys derivatives cover relative and Cartesian coordinates.
- Positive exponents and separated centres define the physical regime; coincidence is outside it.
-/
@[expose] public section
namespace FormalChem.ComputationalChemistry.GaussianIntegrals
noncomputable section
open MeasureTheory Real Set Filter
open Chemlib.QuantumChemistry.GaussianIntegrals (distanceSq reducedExponent boys_pos)
open scoped BigOperators
/-- Three-dimensional Gaussian center. -/
abbrev Point := Fin 3 → ℝ
/-- Squared separation between two centers. -/
abbrev separationSq (A B : Point) : ℝ :=
  distanceSq A B
/-- Unnormalized spherical Gaussian. -/
def gaussian (a : ℝ) (A x : Point) : ℝ := exp (-a * separationSq x A)
/-- Center of the product Gaussian. -/
def productCenter (a b : ℝ) (A B : Point) : Point :=
  fun i => (a * A i + b * B i) / (a + b)
/-- Reduced pair exponent. -/
abbrev reduced (a b : ℝ) :=
  reducedExponent a b
/-- Separation-dependent prefactor of a Gaussian product. -/
def pairFactor (a b : ℝ) (A B : Point) := gaussian (reduced a b) A B
/-- Integral of a centered spherical Gaussian. -/
def mass (p : ℝ) := (√(π / p)) ^ 3
/-- Boys auxiliary integral. -/
abbrev boys (m : ℕ) (T : ℝ) :=
  Chemlib.QuantumChemistry.GaussianIntegrals.boys m T
@[fun_prop] private theorem sep_cont : Continuous fun z : Point × Point => separationSq
    z.1 z.2 := by
  unfold separationSq distanceSq
  fun_prop
private theorem sep_zero {x A : Point} (hx : x ≠ A) : 0 < separationSq x A := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  exact Finset.sum_pos' (fun j _ => sq_nonneg _) ⟨i, Finset.mem_univ _, sq_pos_of_ne_zero
    (sub_ne_zero.mpr hi)⟩
private theorem boys_integral (m : ℕ) (T : ℝ) :
    boys m T = ∫ x in (0 : ℝ)..1, x ^ (2 * m) * exp (-T * x ^ 2) := by
  have exp_hasSum (x : ℝ) : HasSum (fun k : ℕ => x ^ k / k.factorial) (exp x) := by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp x
  let F (k : ℕ) (x : ℝ) := (-T) ^ k / k.factorial * x ^ (2 * m + 2 * k)
  have h := intervalIntegral.hasSum_integral_of_dominated_convergence
    (μ := volume) (a := 0) (b := 1) (F := F) (f := fun x => x ^ (2 * m) * exp (-T * x ^ 2))
    (fun k _ => |T| ^ k / k.factorial)
    (fun k => (show Continuous (F k) by unfold F; fun_prop).aestronglyMeasurable)
    (fun k => Filter.Eventually.of_forall fun x hx => by
      rw [Set.uIoc_of_le zero_le_one] at hx
      simp only [F, Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_neg,
        abs_of_nonneg hx.1.le, Nat.abs_cast]
      exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ hx.1.le hx.2))
    (Filter.Eventually.of_forall fun _ _ => (exp_hasSum |T|).summable)
    (continuous_const.intervalIntegrable ..)
    (Filter.Eventually.of_forall fun x _ => by
      convert (exp_hasSum (-T * x ^ 2)).mul_left (x ^ (2 * m)) using 1
      funext k; simp only [F, mul_pow, pow_add, pow_mul]; ring)
  have hi (k : ℕ) : (∫ x in (0 : ℝ)..1, F k x) =
      (-T) ^ k / (k.factorial * (2 * (m : ℝ) + 2 * k + 1)) := by
    unfold F
    rw [intervalIntegral.integral_const_mul, integral_pow]
    simp [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm]
  simp_rw [hi] at h
  exact (Chemlib.QuantumChemistry.GaussianIntegrals.boys_hasSum m T).unique h
/-- The product center lies between the original centers. -/
theorem productCenter_on_segment {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (A B : Point) :
    ∃ t ∈ Ioo (0:ℝ) 1, ∀ i, productCenter a b A B i = (1-t)*A i + t*B i := by
  have hp := add_pos ha hb
  exact ⟨b/(a+b), ⟨div_pos hb hp, (div_lt_one hp).2 (by linarith)⟩,
    fun i => by unfold productCenter; field_simp; ring⟩
/-- Gaussian product identity. -/
theorem gaussian_product {a b : ℝ} (hp : a + b ≠ 0) (A B x : Point) :
    gaussian a A x * gaussian b B x =
      pairFactor a b A B * gaussian (a+b) (productCenter a b A B) x := by
  unfold pairFactor gaussian separationSq distanceSq productCenter reduced reducedExponent
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  field_simp
  ring
private theorem mass_eval (p : ℝ) (P : Point) : (∫ x, gaussian p P x) = mass p := by
  simp only [gaussian, separationSq, distanceSq, Finset.mul_sum, Real.exp_sum]
  rw [integral_fintype_prod_volume_eq_prod (fun i (t : ℝ) => exp (-p*(t-P i)^2))]
  simp_rw [integral_sub_right_eq_self (fun t : ℝ => exp (-p*t^2)), integral_gaussian]
  simp [mass]
/-- Overlap integral of two spherical Gaussians. -/
theorem overlap {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (A B : Point) :
    (∫ x, gaussian a A x * gaussian b B x) = pairFactor a b A B * mass (a+b) := by
  simp_rw [gaussian_product (add_pos ha hb).ne' A B]
  rw [integral_const_mul, mass_eval]
/-- Gaussian with Cartesian polynomial prefactor. -/
def cartesian (n : Fin 3 → ℕ) (a : ℝ) (A x : Point) : ℝ :=
  (∏ i, (x i - A i)^(n i)) * gaussian a A x
/-- Gaussian moment for one coordinate. -/
def moment (i j : ℕ) (a b A B : ℝ) :=
  ∫ x : ℝ, ((x-A)^i * exp (-a*(x-A)^2)) * ((x-B)^j * exp (-b*(x-B)^2))
private theorem cart_eq (n : Fin 3 → ℕ) (a : ℝ) (A x : Point) :
    cartesian n a A x = ∏ i, (x i - A i)^n i * exp (-a*(x i-A i)^2) := by
  simp only [cartesian, gaussian, separationSq, distanceSq, Finset.mul_sum, Real.exp_sum,
    Finset.prod_mul_distrib]
/-- Value of the Boys integral at zero argument. -/
theorem boys_zero (m : ℕ) : boys m 0 = 1 / (2*(m:ℝ)+1) :=
  Chemlib.QuantumChemistry.GaussianIntegrals.boys_zero m
/-- Recurrence between adjacent Boys orders. -/
theorem boys_recurrence (m : ℕ) (T : ℝ) :
    2*T*boys (m+1) T = (2*(m:ℝ)+1)*boys m T - exp (-T) :=
  Chemlib.QuantumChemistry.GaussianIntegrals.boys_recurrence m T
/-- Laplace representation of the Coulomb kernel. -/
theorem coulomb_laplace {s : ℝ} (hs : 0 < s) :
    (√s)⁻¹ = (2/√π) * ∫ u in Ioi (0:ℝ), exp (-s*u^2) := by
  rw [integral_gaussian_Ioi, Real.sqrt_div Real.pi_pos.le]
  field_simp
private def laplaceMass (p d u : ℝ) := exp (-(reduced p (u^2))*d) * mass (p+u^2)
private theorem laplaceMass_eval {p : ℝ} (hp : 0 < p) (d : ℝ) :
    (∫ u in Ioi (0:ℝ), laplaceMass p d u) = ((√π)^3/p)*boys 0 (p*d) := by
  let f := fun u : ℝ => u/√(p+u^2)
  let J := fun u : ℝ => p/(√(p+u^2))^3
  have hq (u : ℝ) : 0 < p+u^2 := by positivity
  have hs (u : ℝ) := Real.sqrt_pos.2 (hq u)
  have hd (u : ℝ) : HasDerivAt f (J u) u := by
    have h := (hasDerivAt_id u).div ((((hasDerivAt_id u).pow 2).const_add p).sqrt (hq u).ne')
      (hs u).ne'
    convert h using 1
    · rfl
    · dsimp [J]
      norm_num
      field_simp [ne_of_gt (hs u)]
      nlinarith [Real.sq_sqrt (hq u).le]
  have hpos (u : ℝ) : 0 < J u := div_pos hp (pow_pos (hs u) _)
  have hinj := (strictMono_of_deriv_pos (fun x => (hd x).deriv.symm ▸ hpos x)).injective
  have himg : f '' Ioi 0 = Ioo 0 1 := by
    ext t
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨div_pos hu (hs u), (div_lt_one (hs u)).2
        (by nlinarith [Real.sq_sqrt (hq u).le, hs u, (show 0 < u from hu)])⟩
    · intro ht
      have hden : 0 < 1-t^2 := by nlinarith [ht.1, ht.2, mul_pos ht.1 (sub_pos.2 ht.2)]
      let w := √(p/(1-t^2))
      have hw : 0 < w := Real.sqrt_pos.2 (div_pos hp hden)
      have hws : w^2 = p/(1-t^2) := Real.sq_sqrt (div_pos hp hden).le
      have hwq := (eq_div_iff hden.ne').mp hws
      have hrt : √(p+(t*w)^2) = w := (Real.sqrt_eq_iff_eq_sq (hq _).le hw.le).2 (by nlinarith)
      exact ⟨t*w, mul_pos ht.1 hw, by dsimp [f]; rw [hrt]; field_simp⟩
  have H := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun x (_ : x ∈ Ioi 0) => (hd x).hasDerivWithinAt) hinj.injOn (fun t => exp (-(p*d)*t^2))
  rw [himg, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one] at H
  have hboys : boys 0 (p*d) = ∫ t in (0:ℝ)..1, exp (-(p*d)*t^2) := by
    simp [boys_integral]
  rw [hboys]
  rw [H, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro u _
  simp only [laplaceMass, J, f, abs_of_pos (hpos u), smul_eq_mul, mass,
    Real.sqrt_div Real.pi_pos.le]
  have hu := Real.sq_sqrt (hq u).le
  have he : -(reduced p (u^2))*d = -(p*d)*(u/√(p+u^2))^2 := by
    unfold reduced reducedExponent
    rw [div_pow, hu]
    ring
  rw [he]
  field_simp
/-- Potential of a Gaussian charge distribution. -/
def potential (p : ℝ) (P C : Point) :=
  (2*π/p) * boys 0 (p*separationSq C P)
/-- Coulomb kernel at two points. -/
def coulomb (x C : Point) : ℝ := (√(separationSq x C))⁻¹
private theorem potential_pos {p : ℝ} (hp : 0 < p) (P C : Point) : 0 < potential p P C :=
  mul_pos (div_pos (mul_pos zero_lt_two pi_pos) hp) (boys_pos ..)
private theorem potential_eval {p : ℝ} (hp : 0 < p) (P C : Point) :
    (∫ x, gaussian p P x * coulomb x C) = potential p P C := by
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  let k := fun (z : ℝ × Point) => gaussian p P z.2 * gaussian (z.1^2) C z.2
  have hkpos (u : ℝ) (x : Point) : 0 < k (u,x) := mul_pos (exp_pos _) (exp_pos _)
  have hinner (u : ℝ) : ∫ x, k (u,x) = laplaceMass p (separationSq C P) u := by
    have h : 0 < p+u^2 := by positivity
    dsimp [k]
    simp_rw [gaussian_product h.ne' P C]
    rw [integral_const_mul, mass_eval]
    rfl
  have hi : Integrable k (μ.prod volume) := by
    apply (integrable_prod_iff (Continuous.aestronglyMeasurable (by
      dsimp [k, gaussian, separationSq, distanceSq]; fun_prop))).2
    constructor
    · filter_upwards with u
      apply Integrable.of_integral_ne_zero
      rw [hinner]
      exact (mul_pos (exp_pos _) (pow_pos (Real.sqrt_pos.2 (div_pos pi_pos (by positivity))) _)).ne'
    · simp only [Real.norm_eq_abs, abs_of_pos (hkpos _ _), hinner]
      apply Integrable.of_integral_ne_zero
      rw [show μ = volume.restrict (Ioi 0) from rfl, laplaceMass_eval hp]
      exact (mul_pos (div_pos (pow_pos (Real.sqrt_pos.2 pi_pos) _) hp) (boys_pos ..)).ne'
  have houter : ∀ᵐ x : Point, gaussian p P x * coulomb x C = (2/√π) * ∫ u, k (u,x) ∂μ := by
    filter_upwards [Measure.ae_ne (volume : Measure Point) C] with x hx
    simp only [k, integral_const_mul, coulomb, coulomb_laplace (sep_zero hx)]
    unfold gaussian
    have h : ∀ u : ℝ, -(u^2)*separationSq x C = -(separationSq x C)*u^2 := fun u => by ring
    simp_rw [h]
    ring
  rw [integral_congr_ae houter, integral_const_mul, ← integral_prod_symm k hi, integral_prod k hi]
  simp_rw [hinner]
  rw [show μ = volume.restrict (Ioi 0) from rfl, laplaceMass_eval hp]
  unfold potential
  have hs := Real.sq_sqrt Real.pi_pos.le
  field_simp
  linear_combination boys 0 (p * separationSq C P) * hs
/-- Nuclear attraction integral in terms of the Boys function. -/
theorem nuclear_attraction {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (A B C : Point) (Z : ℝ) :
    (∫ x, (-Z)*(gaussian a A x * gaussian b B x * coulomb x C)) =
      (-Z)*pairFactor a b A B * ((2*π/(a+b))*boys 0 ((a+b)*separationSq C
        (productCenter a b A B))) := by
  simp_rw [gaussian_product (add_pos ha hb).ne' A B, mul_assoc]
  rw [integral_const_mul, integral_const_mul, potential_eval (add_pos ha hb)]
  rfl
private def twoBody (p q : ℝ) (P Q : Point) (z : Point × Point) :=
  gaussian p P z.1 * gaussian q Q z.2 * coulomb z.1 z.2
private theorem twoBody_eval {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (P Q : Point) :
    (∫ z, twoBody p q P Q z) =
      mass (p+q) * potential (reduced p q) (P-Q) 0 := by
  let k := fun (z : Point × Point) => twoBody p q P Q (z.1+z.2,z.2)
  have hred : 0 < reduced p q := div_pos (mul_pos hp hq) (add_pos hp hq)
  have hshift (r y : Point) :
      k (r,y) = coulomb r 0 * (gaussian p (P-r) y * gaussian q Q y) := by
    have hs : separationSq (r+y) P = separationSq y (P-r) := by
      unfold separationSq distanceSq
      apply Finset.sum_congr rfl
      intro i _
      simp only [Pi.add_apply, Pi.sub_apply]; ring
    have hr : separationSq (r+y) y = separationSq r 0 := by simp [separationSq, distanceSq]
    simp only [k, twoBody, gaussian, coulomb, hs, hr]; ring
  have hi (r : Point) : (∫ y, k (r,y)) =
      mass (p+q) * (gaussian (reduced p q) (P-Q) r * coulomb r 0) := by
    simp_rw [hshift, integral_const_mul, overlap hp hq]
    have hs : separationSq Q (P-r) = separationSq r (P-Q) := by
      unfold separationSq distanceSq
      apply Finset.sum_congr rfl
      intro i _
      simp only [Pi.sub_apply]; ring
    simp only [pairFactor, gaussian, hs]; ring
  have hmeas : Measurable (twoBody p q P Q) := by
    unfold twoBody coulomb gaussian separationSq distanceSq
    fun_prop
  have hint : Integrable k (volume.prod volume) := by
    apply (integrable_prod_iff (f := k) ((hmeas.comp (by fun_prop : Measurable
      (fun z : Point × Point => (z.1+z.2,z.2)))).aestronglyMeasurable)).2
    constructor
    · filter_upwards with r
      simp_rw [hshift]
      apply Integrable.const_mul
      apply Integrable.of_integral_ne_zero
      rw [overlap hp hq]
      exact (mul_pos (exp_pos _) (pow_pos (Real.sqrt_pos.2 (div_pos pi_pos (add_pos hp hq))) _)).ne'
    · have hn (r y : Point) : 0 ≤ k (r,y) := by
        rw [hshift]; unfold coulomb gaussian; positivity
      simp only [Real.norm_eq_abs, abs_of_nonneg (hn _ _), hi]
      apply Integrable.const_mul
      exact Integrable.of_integral_ne_zero ((potential_eval hred (P-Q) 0).trans_ne
        (potential_pos hred _ _).ne')
  have hs := measurePreserving_add_prod (volume : Measure Point) (volume : Measure Point)
  have he := integral_map (μ := (volume : Measure Point).prod volume) hs.measurable.aemeasurable
    (hmeas.aestronglyMeasurable (μ := _))
  rw [hs.map_eq] at he
  change (∫ z, twoBody p q P Q z ∂volume.prod volume) = _
  rw [he, show (∫ z, twoBody p q P Q (z.1+z.2,z.2) ∂volume.prod volume) =
    ∫ r, ∫ y, k (r,y) from integral_prod k hint]
  simp_rw [hi, integral_const_mul, potential_eval hred]
/-- Four-center electron repulsion integral. -/
def eri (l m n o : Fin 3 → ℕ) (a b c d : ℝ) (A B C D : Point) :=
  ∫ z : Point × Point, (cartesian l a A z.1 * cartesian m b B z.1) *
    (cartesian n c C z.2 * cartesian o d D z.2) * coulomb z.1 z.2
private theorem cart_zero (a : ℝ) (A x : Point) : cartesian 0 a A x = gaussian a A x := by
  simp [cartesian]
/-- Reduction of four-center repulsion to a Boys integral. -/
theorem four_center_eri {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) (A B C D : Point) :
    eri 0 0 0 0 a b c d A B C D =
      pairFactor a b A B * pairFactor c d C D * mass ((a+b)+(c+d)) *
      (2*π/reduced (a+b) (c+d)) * boys 0 (reduced (a+b) (c+d) *
        separationSq (productCenter a b A B) (productCenter c d C D)) := by
  let P := productCenter a b A B
  let Q := productCenter c d C D
  have hs : separationSq 0 (P-Q) = separationSq P Q := by
    unfold separationSq distanceSq
    apply Finset.sum_congr rfl
    intro i _
    simp only [Pi.zero_apply, Pi.sub_apply]; ring
  have hz (z : Point × Point) :
      (cartesian 0 a A z.1 * cartesian 0 b B z.1) * (cartesian 0 c C z.2 * cartesian 0 d D z.2) *
      coulomb z.1 z.2 = (pairFactor a b A B * pairFactor c d C D) * twoBody (a+b) (c+d) P Q z := by
    simp only [cart_zero, gaussian_product (add_pos ha hb).ne' A B,
      gaussian_product (add_pos hc hd).ne' C D, twoBody, P, Q]
    ring
  simp only [eri, hz, integral_const_mul, twoBody_eval (add_pos ha hb) (add_pos hc hd),
    potential, hs]
  dsimp [P,Q]
  ring
/-! A source couples linearly to a Cartesian displacement. Mixed source derivatives
insert the corresponding angular factors in the Lebesgue integral. Completing the
square absorbs the sources into translated primitive centres. -/
private def stepSource {ι : Type*} [DecidableEq ι] (u : ι → ℝ) (i : ι) (t : ℝ) :=
  fun j => u j + if j = i then t else 0
/-- Derivative inserting Cartesian angular factors. -/
@[no_expose]
def angularDerivative {ι : Type*} [DecidableEq ι] : List ι → ((ι → ℝ) → ℝ) → (ι → ℝ) → ℝ
  | [], G, u => G u
  | i :: rest, G, u => deriv (fun t => angularDerivative rest G (stepSource u i t)) 0
private def tilt {ι X : Type*} [Fintype ι] (v : ι → X → ℝ) (w : X → ℝ) (u : ι → ℝ) (z : X) :=
  w z * exp (∑ i, u i * v i z)
private def insertion {ι X : Type*} (v : ι → X → ℝ) (l : List ι) (z : X) :=
  (l.map (fun i => v i z)).prod
private theorem tilt_step {ι X : Type*} [Fintype ι] [DecidableEq ι] (v : ι → X → ℝ)
    (w : X → ℝ) (u : ι → ℝ) (i : ι) (t : ℝ) (z : X) :
    tilt v w (stepSource u i t) z = tilt v w u z * exp (t*v i z) := by
  simp only [tilt, stepSource, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Real.exp_add, mul_assoc]
private theorem exp_bound {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) (x : ℝ) :
    |x| * exp (t*x) ≤ exp (2*x) + exp (-2*x) := by
  have h : |x| ≤ exp |x| := by linarith [Real.add_one_le_exp |x|]
  calc
    _ ≤ exp |x| * exp (t*x) := mul_le_mul_of_nonneg_right h (exp_pos _).le
    _ = exp (|x|+t*x) := (Real.exp_add ..).symm
    _ ≤ _ := by
      by_cases hx : 0 ≤ x
      · rw [abs_of_nonneg hx]
        exact (Real.exp_le_exp.2 (by nlinarith [mul_nonneg (sub_nonneg.2 ht.2.le) hx])).trans
          (le_add_of_nonneg_right (exp_pos _).le)
      · rw [abs_of_neg (lt_of_not_ge hx)]
        have hn := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ t+1 by linarith [ht.1])
          (lt_of_not_ge hx).le
        exact (Real.exp_le_exp.2 (show -x+t*x ≤ -2*x by linarith only [by simpa [add_mul] using
          hn])).trans
          (le_add_of_nonneg_left (exp_pos _).le)
private theorem angular_integral {ι X : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace X]
    (μ : Measure X) (v : ι → X → ℝ) (w : X → ℝ) (hv : ∀ i, Measurable (v i))
    (hint : ∀ u, Integrable (tilt v w u) μ) (l : List ι) (u : ι → ℝ) :
    Integrable (fun z => insertion v l z * tilt v w u z) μ ∧
      angularDerivative l (fun s => ∫ z, tilt v w s z ∂μ) u =
      ∫ z, insertion v l z * tilt v w u z ∂μ := by
  induction l generalizing u with
  | nil => simpa [angularDerivative, insertion] using hint u
  | cons i rest ih =>
    let f := fun z => insertion v rest z * tilt v w u z
    let F := fun (t : ℝ) z => f z * exp (t * v i z)
    let dF := fun (t : ℝ) z => v i z * F t z
    have heq (t : ℝ) (z : X) : F t z = insertion v rest z * tilt v w (stepSource u i t) z := by
      simp [F, f, tilt_step, mul_assoc]
    have hi (t : ℝ) : Integrable (F t) μ := by
      simp_rw [show F t = _ from funext (heq t)]
      exact (ih _).1
    have h0 (z : X) : F 0 z = f z := by simp [F]
    have hmeas : AEStronglyMeasurable (dF 0) μ := (hv i).aestronglyMeasurable.mul (hi 0).1
    have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := μ) (F := F) (F' := dF) (Ioo_mem_nhds (by norm_num : (-1:ℝ)<0) zero_lt_one)
      (.of_forall fun t => (hi t).1) (hi 0) hmeas
      (bound := fun z => ‖F 2 z‖ + ‖F (-2) z‖)
      (Eventually.of_forall fun z (t : ℝ) ht => by
        simp only [dF, F, Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
        convert mul_le_mul_of_nonneg_left (exp_bound ht (v i z)) (abs_nonneg (f z)) using
          1 <;> ring)
      ((hi 2).norm.add (hi (-2)).norm)
      (Eventually.of_forall fun z (t : ℝ) _ => by
        have h := (((hasDerivAt_id t).mul_const (v i z)).exp.const_mul (f z))
        convert h using 1
        · rfl
        · dsimp [dF,F]; ring)
    have hcons (z : X) : dF 0 z = insertion v (i::rest) z * tilt v w u z := by
      simp [dF, h0, f, insertion, mul_assoc]
    constructor
    · simpa only [show dF 0 = _ from funext hcons] using hd.1
    · simp only [angularDerivative, (ih _).2, ← heq]
      exact hd.2.deriv.trans (integral_congr_ae (.of_forall hcons))
/-- Center and coordinate index for a source. -/
abbrev Axis (k : ℕ) := Fin k × Fin 3
/-- Source parameters indexed by center and coordinate. -/
abbrev Source (k : ℕ) := Axis k → ℝ
private def disp {k : ℕ} {X : Type*} (x : Fin k → X → Point) (A : Fin k → Point) :
    Axis k → X → ℝ := fun j z => x j.1 z j.2 - A j.1 j.2
private def shellWeight {k : ℕ} {X : Type*} (x : Fin k → X → Point) (K : X → ℝ)
    (a : Fin k → ℝ) (A : Fin k → Point) (z : X) := (∏ j, gaussian (a j) (A j) (x j z)) * K z
/-- Center displacement induced by the source. -/
def shiftedCenter {k : ℕ} (a : Fin k → ℝ) (A : Fin k → Point) (u : Source k) (j : Fin k) :
    Point := fun i => A j i + u (j,i)/(2*a j)
/-- Exponential prefactor from completing the square. -/
def sourceFactor {k : ℕ} (a : Fin k → ℝ) (u : Source k) :=
  exp (∑ j, ∑ i, (u (j,i))^2/(4*a j))
private theorem tilt_shell {k : ℕ} {X : Type*} (x : Fin k → X → Point) (K : X → ℝ)
    (a : Fin k → ℝ) (ha : ∀ j, 0 < a j) (A : Fin k → Point) (u : Source k) (z : X) :
    tilt (disp x A) (shellWeight x K a A) u z =
    sourceFactor a u * shellWeight x K a (shiftedCenter a A u) z := by
  unfold tilt shellWeight gaussian sourceFactor disp shiftedCenter separationSq distanceSq
  simp_rw [← Real.exp_sum]
  rw [Fintype.sum_prod_type]
  have he : (∑ j, -(a j) * ∑ i, (x j z i-A j i)^2) +
      (∑ j, ∑ i, u (j,i)*(x j z i-A j i)) =
      (∑ j, ∑ i, u (j,i)^2/(4*a j)) +
      (∑ j, -(a j) * ∑ i, (x j z i-(A j i+u (j,i)/(2*a j)))^2) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro i _
    field_simp [(ha j).ne']; ring
  have he' := congrArg Real.exp he
  simp only [exp_add] at he'
  linear_combination K z * he'
/-- Derivative indices with angular multiplicities. -/
def indexList {k : ℕ} (N : Fin k → Fin 3 → ℕ) : List (Axis k) :=
  (List.ofFn fun j => (List.ofFn fun i => List.replicate (N j i) (j,i)).flatten).flatten
private theorem insertion_index {k : ℕ} {X : Type*} (x : Fin k → X → Point) (A : Fin k → Point)
    (N : Fin k → Fin 3 → ℕ) (z : X) :
    insertion (disp x A) (indexList N) z = ∏ j, ∏ i, (x j z i-A j i)^(N j i) := by
  simp [insertion, indexList, disp, List.map_flatten, List.map_ofFn, List.prod_flatten,
    List.prod_ofFn,
    List.map_replicate, List.prod_replicate, Fin.prod_univ_three, mul_assoc]
private theorem shell_analytic {k : ℕ} {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (x : Fin k → X → Point) (hx : ∀ j i, Measurable fun z => x j z i)
    (K : X → ℝ) (a : Fin k → ℝ) (ha : ∀ j, 0 < a j)
    (G : (Fin k → Point) → ℝ) (hG : ∀ A, (∫ z, shellWeight x K a A z ∂μ) = G A)
    (hpos : ∀ A, 0 < G A) (A : Fin k → Point) (N : Fin k → Fin 3 → ℕ) :
    Integrable (fun z => (∏ j, cartesian (N j) (a j) (A j) (x j z)) * K z) μ ∧
    (∫ z, (∏ j, cartesian (N j) (a j) (A j) (x j z)) * K z ∂μ) =
    angularDerivative (indexList N) (fun u => sourceFactor a u * G (shiftedCenter a A u)) 0 := by
  have hI (u : Source k) : (∫ z, tilt (disp x A) (shellWeight x K a A) u z ∂μ) =
      sourceFactor a u * G (shiftedCenter a A u) := by
    simp_rw [tilt_shell x K a ha, integral_const_mul, hG]
  have H := angular_integral μ (disp x A) (shellWeight x K a A)
    (fun j => (hx j.1 j.2).sub measurable_const)
    (fun u => Integrable.of_integral_ne_zero ((hI u).trans_ne (mul_pos (exp_pos _) (hpos _)).ne'))
    (indexList N) 0
  have hfun (z : X) : insertion (disp x A) (indexList N) z *
      tilt (disp x A) (shellWeight x K a A) 0 z =
      (∏ j, cartesian (N j) (a j) (A j) (x j z)) * K z := by
    simp [insertion_index, tilt, shellWeight, cartesian, Finset.prod_mul_distrib, mul_assoc]
  simp only [hfun, show (fun u => ∫ z, tilt (disp x A) (shellWeight x K a A) u z ∂μ) = _
    from funext hI] at H
  exact ⟨H.1, H.2.symm⟩
/-- Nuclear attraction for two spherical Gaussians. -/
def nuclearBase (a : Fin 2 → ℝ) (A : Fin 2 → Point) (C : Point) :=
  pairFactor (a 0) (a 1) (A 0) (A 1) * potential (a 0+a 1)
    (productCenter (a 0) (a 1) (A 0) (A 1)) C
/-- Cartesian nuclear attraction by source differentiation. -/
theorem cartesian_nuclear_attraction (a : Fin 2 → ℝ) (ha : ∀ j, 0 < a j)
    (A : Fin 2 → Point) (C : Point) (N : Fin 2 → Fin 3 → ℕ) :
    (∫ x, cartesian (N 0) (a 0) (A 0) x * cartesian (N 1) (a 1) (A 1) x * coulomb x C) =
    angularDerivative (indexList N) (fun u => sourceFactor a u * nuclearBase a
      (shiftedCenter a A u) C) 0 := by
  have H := shell_analytic (k := 2) volume (fun _ (x : Point) => x) (fun _ _ => by fun_prop)
    (fun x => coulomb x C) a ha (fun A => nuclearBase a A C) (fun A => by
      simp only [shellWeight, Fin.prod_univ_two, gaussian_product (add_pos (ha 0) (ha 1)).ne',
        mul_assoc, integral_const_mul, potential_eval (add_pos (ha 0) (ha 1)), nuclearBase])
    (fun A => mul_pos (exp_pos _) (potential_pos (add_pos (ha 0) (ha 1)) _ _)) A N
  simpa only [Fin.prod_univ_two] using H.2
/-- Electron repulsion for four spherical Gaussians. -/
def eriBase (a : Fin 4 → ℝ) (A : Fin 4 → Point) :=
  let p := a 0 + a 1
  let q := a 2 + a 3
  let P := productCenter (a 0) (a 1) (A 0) (A 1)
  let Q := productCenter (a 2) (a 3) (A 2) (A 3)
  pairFactor (a 0) (a 1) (A 0) (A 1) * pairFactor (a 2) (a 3) (A 2) (A 3) *
    mass (p+q) * (2*π/reduced p q) * boys 0 (reduced p q * separationSq P Q)
private def electron (j : Fin 4) (z : Point × Point) : Point := if j.val < 2 then z.1 else z.2
private theorem eri_shell (a : Fin 4 → ℝ) (ha : ∀ j, 0 < a j) (A : Fin 4 → Point)
    (N : Fin 4 → Fin 3 → ℕ) :
    Integrable (fun z => (∏ j, cartesian (N j) (a j) (A j) (electron j z)) * coulomb z.1 z.2) ∧
    (∫ z, (∏ j, cartesian (N j) (a j) (A j) (electron j z)) * coulomb z.1 z.2) =
    angularDerivative (indexList N) (fun u => sourceFactor a u *
      eriBase a (shiftedCenter a A u)) 0 :=
  shell_analytic volume electron
    (fun j i => by unfold electron; split <;> fun_prop) (fun z => coulomb z.1 z.2) a ha (eriBase a)
    (fun A => by
      have H := four_center_eri (ha 0) (ha 1) (ha 2) (ha 3) (A 0) (A 1) (A 2) (A 3)
      simpa [eriBase, eri, cart_zero, shellWeight, Fin.prod_univ_four, electron, mul_assoc] using H)
    (fun A => by
      have hp := add_pos (ha 0) (ha 1)
      have hq := add_pos (ha 2) (ha 3)
      have hr : 0 < reduced (a 0+a 1) (a 2+a 3) := div_pos (mul_pos hp hq) (add_pos hp hq)
      unfold eriBase mass pairFactor gaussian
      apply mul_pos _ (boys_pos ..)
      positivity) A N
/-- Cartesian electron repulsion by source differentiation. -/
theorem cartesian_eri (a : Fin 4 → ℝ) (ha : ∀ j, 0 < a j) (A : Fin 4 → Point)
    (N : Fin 4 → Fin 3 → ℕ) :
    eri (N 0) (N 1) (N 2) (N 3) (a 0) (a 1) (a 2) (a 3) (A 0) (A 1) (A 2) (A 3) =
    angularDerivative (indexList N) (fun u => sourceFactor a u *
      eriBase a (shiftedCenter a A u)) 0 := by
  simpa [eri, Fin.prod_univ_four, electron, mul_assoc] using (eri_shell a ha A N).2
open Polynomial
/-- Unnormalised full-line Gaussian moment, including the odd-parity cancellation. -/
def centeredMoment (n : ℕ) (p : ℝ) := (1+(-1:ℝ)^n) *
  (p^(-((n:ℝ)+1)/2) * (1/2) * Real.Gamma (((n:ℝ)+1)/2))
private theorem monomial_int {p : ℝ} (hp : 0 < p) (n : ℕ) :
    Integrable (fun x : ℝ => x^n * exp (-p*x^2)) := by
  simpa using integrable_rpow_mul_exp_neg_mul_sq (s :=
    (n : ℝ)) hp (by linarith [Nat.cast_nonneg (α := ℝ) n])
private theorem monomial_eval {p : ℝ} (hp : 0 < p) (n : ℕ) :
    (∫ x : ℝ, x^n * exp (-p*x^2)) = centeredMoment n p := by
  let f := fun x : ℝ => x^n * exp (-p*x^2)
  have half : (∫ x in Ioi 0, f x) =
      p^(-((n:ℝ)+1)/2) * (1/2) * Real.Gamma (((n:ℝ)+1)/2) := by
    simpa [f] using integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := (n:ℝ))
      (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n]) hp
  have negHalf : (∫ x in Iic 0, f x) = (-1:ℝ)^n * ∫ x in Ioi 0, f x := by
    have he : ∀ x, f (-x) = (-1:ℝ)^n*f x := fun x => by
      dsimp only [f]
      rw [neg_sq, neg_pow x n, mul_assoc]
    calc
      _ = ∫ x in Ioi 0, f (-x) := by rw [integral_comp_neg_Ioi, neg_zero]
      _ = _ := by simp_rw [he, integral_const_mul]
  change (∫ x, f x) = _
  rw [← integral_add_compl (s := Ioi 0) measurableSet_Ioi (monomial_int hp n), compl_Ioi,
    negHalf, half]
  unfold centeredMoment
  ring
/-- Integral moment functional on polynomials. -/
def polynomialMoment (q : ℝ[X]) (p : ℝ) :=
  ∑ n ∈ Finset.range (q.natDegree+1), q.coeff n * centeredMoment n p
private theorem poly_moment {p : ℝ} (hp : 0 < p) (q : ℝ[X]) :
    Integrable (fun x => q.eval x * exp (-p*x^2)) ∧
    (∫ x, q.eval x * exp (-p*x^2)) = polynomialMoment q p := by
  have he (x : ℝ) : q.eval x * exp (-p*x^2) =
      ∑ n ∈ Finset.range (q.natDegree+1), q.coeff n * (x^n*exp (-p*x^2)) := by
    rw [q.eval_eq_sum_range, Finset.sum_mul]; simp only [mul_assoc]
  simp only [he]
  have hi (n : ℕ) := (monomial_int hp n).const_mul (q.coeff n)
  exact ⟨integrable_finsetSum _ (fun n _ => hi n), by
    rw [integral_finsetSum _ fun n _ => hi n]
    simp only [integral_const_mul, monomial_eval hp, polynomialMoment]⟩
private def axisFunction (q : ℝ[X]) (b B t : ℝ) := q.eval (t-B) * exp (-b*(t-B)^2)
/-- One-dimensional overlap functional for a polynomial pair. -/
def axisPair (r s : ℝ[X]) (a b A B : ℝ) :=
  let P := (a*A+b*B)/(a+b)
  exp (-(reduced a b)*(B-A)^2) *
    polynomialMoment ((r.comp (X + C (P-A))) * (s.comp (X + C (P-B)))) (a+b)
private theorem axis_pair_eval (r s : ℝ[X]) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (A B : ℝ) :
    Integrable (fun t => axisFunction r a A t * axisFunction s b B t) ∧
    (∫ t, axisFunction r a A t * axisFunction s b B t) = axisPair r s a b A B := by
  let P := (a*A+b*B)/(a+b)
  let q := (r.comp (X + C (P-A))) * (s.comp (X + C (P-B)))
  let K := exp (-(reduced a b)*(B-A)^2)
  let g := fun x : ℝ => q.eval x * exp (-(a+b)*x^2)
  have he (t : ℝ) : axisFunction r a A t * axisFunction s b B t = K*g (t-P) := by
    have h : -a*(t-A)^2 + -b*(t-B)^2 = -(reduced a b)*(B-A)^2 + -(a+b)*(t-P)^2 := by
      dsimp [reduced, reducedExponent, P]; field_simp [(add_pos ha hb).ne']; ring
    have h' := congrArg Real.exp h
    simp only [Real.exp_add] at h'
    simp only [axisFunction, K, g, q, eval_mul, eval_comp, eval_add, eval_X, eval_C]
    rw [show t-P+(P-A) = t-A by ring, show t-P+(P-B) = t-B by ring]
    linear_combination r.eval (t-A) * s.eval (t-B) * h'
  have H := poly_moment (add_pos ha hb) q
  simp_rw [he]
  exact ⟨(H.1.comp_sub_right P).const_mul _, by
    rw [integral_const_mul, integral_sub_right_eq_self g P, show (∫ x, g x) = _ from H.2]
    rfl⟩
/-- Evaluation of the one-dimensional overlap moment. -/
theorem moment_evaluation (n m : ℕ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (A B : ℝ) :
    moment n m a b A B = axisPair (X^n) (X^m) a b A B := by
  simpa [moment, axisFunction] using (axis_pair_eval (X^n) (X^m) ha hb A B).2
/-- Polynomial multiplying a Gaussian after one Cartesian derivative. -/
def axisDifferential (b : ℝ) (q : ℝ[X]) := q.derivative - C (2*b)*X*q
private theorem axis_deriv (q : ℝ[X]) (b B t : ℝ) :
    HasDerivAt (axisFunction q b B) (axisFunction (axisDifferential b q) b B t) t := by
  have h := (hasDerivAt_id t).sub_const B
  have hv := ((q.hasDerivAt (t-B)).comp t h).mul (((h.pow 2).const_mul (-b)).exp)
  convert hv using 1
  · rfl
  · simp [axisFunction, axisDifferential]; ring
private def polyShell (q : Fin 3 → ℝ[X]) (b : ℝ) (B x : Point) :=
  ∏ j, axisFunction (q j) b (B j) (x j)
private theorem shell_slice (q : Fin 3 → ℝ[X]) (b : ℝ) (B x : Point) (i : Fin 3) (t : ℝ) :
    polyShell q b B (Function.update x i t) =
    (∏ j ∈ Finset.univ.erase i, axisFunction (q j) b (B j) (x j)) * axisFunction (q i) b
      (B i) t := by
  unfold polyShell
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), Function.update_self]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
private theorem shell_second (q : Fin 3 → ℝ[X]) (b : ℝ) (B x : Point) (i : Fin 3) :
    deriv (deriv (fun t => polyShell q b B (Function.update x i t))) (x i) =
    polyShell (Function.update q i (axisDifferential b (axisDifferential b (q i)))) b B x := by
  let c := ∏ j ∈ Finset.univ.erase i, axisFunction (q j) b (B j) (x j)
  have hd : deriv (fun t => polyShell q b B (Function.update x i t)) =
      fun t => c * axisFunction (axisDifferential b (q i)) b (B i) t := by
    funext t
    simp_rw [shell_slice]
    exact ((axis_deriv (q i) b (B i) t).const_mul c).deriv
  rw [hd, ((axis_deriv (axisDifferential b (q i)) b (B i) (x i)).const_mul c).deriv]
  unfold polyShell
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), Function.update_self]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
private theorem shell_cart (n : Fin 3 → ℕ) (a : ℝ) (A x : Point) :
    cartesian n a A x = polyShell (fun i => X^n i) a A x := by
  simp [cart_eq, polyShell, axisFunction]
private theorem shell_pair (r s : Fin 3 → ℝ[X]) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (A B : Point) :
    Integrable (fun x => polyShell r a A x * polyShell s b B x) ∧
    (∫ x, polyShell r a A x * polyShell s b B x) = ∏ j, axisPair (r j) (s j) a b (A j) (B j) := by
  let f := fun j t => axisFunction (r j) a (A j) t * axisFunction (s j) b (B j) t
  have he (x) : polyShell r a A x * polyShell s b B x = ∏ j, f j (x j) :=
    Finset.prod_mul_distrib.symm
  simp only [he]
  refine ⟨Integrable.fintype_prod (fun j => (axis_pair_eval (r j) (s j) ha hb (A j) (B j)).1), ?_⟩
  rw [integral_fintype_prod_volume_eq_prod f]
  exact Finset.prod_congr rfl (fun j _ => (axis_pair_eval (r j) (s j) ha hb (A j) (B j)).2)
/-- Factorization of Cartesian overlap into coordinate integrals. -/
theorem cartesian_overlap (l m : Fin 3 → ℕ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (A B : Point) :
    Integrable (fun x => cartesian l a A x * cartesian m b B x) ∧
    (∫ x, cartesian l a A x * cartesian m b B x) = ∏ i, moment (l i) (m i) a b (A i) (B i) := by
  constructor
  · simpa only [shell_cart] using (shell_pair (fun i => X^l i) (fun i => X^m i) ha hb A B).1
  simp only [cart_eq]
  conv_lhs => enter [2, x]; rw [← Finset.prod_mul_distrib]
  exact integral_fintype_prod_volume_eq_prod (fun i x => ((x-A i)^l i * exp (-a*(x-A i)^2)) *
    ((x-B i)^m i * exp (-b*(x-B i)^2)))
/-- Cartesian kinetic integral via differentiated overlaps. -/
theorem cartesian_kinetic (l m : Fin 3 → ℕ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (A B : Point) :
    (∫ x : Point, (-1/2:ℝ) * (cartesian l a A x *
      ∑ i, deriv (deriv (fun t => cartesian m b B (Function.update x i t))) (x i))) =
    (-1/2:ℝ) * ∑ i, ∏ j, axisPair (X^l j)
      (Function.update (fun k => X^m k) i (axisDifferential b (axisDifferential b (X^m i))) j)
      a b (A j) (B j) := by
  rw [integral_const_mul]
  congr 1
  simp_rw [shell_cart, shell_second, Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ => (shell_pair _ _ ha hb A B).1)]
  simp_rw [(shell_pair _ _ ha hb A B).2]
/-- The derivative of a Boys function is the negative next order. -/
theorem boys_derivative (m : ℕ) (T : ℝ) : HasDerivAt (boys m) (-boys (m+1) T) T := by
  let g := fun (n : ℕ) (s t : ℝ) => t^(2*n)*exp (-s*t^2)
  have hcont (n : ℕ) (s : ℝ) : Continuous (g n s) := by dsimp [g]; fun_prop
  have H := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := 0) (b := 1) (F := g m) (F' := fun s t => -g (m+1) s t)
    (Ioi_mem_nhds (show T-1 < T by linarith))
    (.of_forall fun s => (hcont _ s).aestronglyMeasurable) ((hcont _ _).intervalIntegrable ..)
    ((hcont _ T).neg.aestronglyMeasurable) (bound := g (m+1) (T-1))
    (Eventually.of_forall fun t ht s hs => by
      have ht' : 0 ≤ t := (show t ∈ Ioc (0:ℝ) 1 by simpa using ht).1.le
      simp only [g, norm_neg, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg ht' _)
        (exp_pos _).le)]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2
        (mul_le_mul_of_nonneg_right (neg_le_neg (show T-1 ≤ s from hs.le)) (sq_nonneg t)))
          (pow_nonneg ht' _))
    ((hcont _ _).intervalIntegrable ..) (Eventually.of_forall fun t _ s _ => by
      have h := ((((hasDerivAt_id s).neg).mul_const (t^2)).exp).const_mul (t^(2*m))
      convert h using 1
      · rfl
      · simp [g, Nat.mul_add, pow_add]; ring)
  rw [show boys m = _ from funext (boys_integral m), boys_integral]
  rw [← intervalIntegral.integral_neg]
  exact H.2
/-- Add one quantum of Cartesian angular momentum on a chosen primitive and axis. -/
def raiseAxis (N : Fin 4 → Fin 3 → ℕ) (j : Fin 4) (i : Fin 3) :=
  fun k l => N k l + if k = j then (if l = i then 1 else 0) else 0
/-- Electron repulsion component at fixed angular indices. -/
def eriComponent (a : Fin 4 → ℝ) (A : Fin 4 → Point) (N : Fin 4 → Fin 3 → ℕ) :=
  eri (N 0) (N 1) (N 2) (N 3) (a 0) (a 1) (a 2) (a 3) (A 0) (A 1) (A 2) (A 3)
private def density (a : Fin 4 → ℝ) (A : Fin 4 → Point)
    (N : Fin 4 → Fin 3 → ℕ) (z : Point × Point) :=
  (∏ j, cartesian (N j) (a j) (A j) (electron j z)) * coulomb z.1 z.2
private theorem density_eq (a : Fin 4 → ℝ) (A : Fin 4 → Point) (N : Fin 4 → Fin 3 → ℕ) :
    eriComponent a A N = ∫ z, density a A N z := by
  simp [eriComponent, eri, density, Fin.prod_univ_four, electron, mul_assoc]
private theorem density_raise (a : Fin 4 → ℝ) (A : Fin 4 → Point) (N : Fin 4 → Fin 3 → ℕ)
    (j : Fin 4) (i : Fin 3) (z : Point × Point) :
    density a A (raiseAxis N j i) z = (electron j z i - A j i) * density a A N z := by
  have h (k : Fin 4) : cartesian (raiseAxis N j i k) (a k) (A k) (electron k z) =
      (if k=j then electron k z i - A k i else 1) * cartesian (N k) (a k) (A k) (electron k z) := by
    by_cases hk : k=j
    · subst k
      simp only [cartesian, raiseAxis, ite_true, pow_add, Finset.prod_mul_distrib]
      have hh (l : Fin 3) : (electron j z l - A j l) ^ (if l=i then 1 else 0 : ℕ) =
          (if l=i then electron j z l-A j l else 1) := by split <;> simp_all
      simp only [hh, Fintype.prod_ite_eq']; ring
    · have he : raiseAxis N j i k = N k := funext fun l => by simp [raiseAxis, hk]
      simp [he, hk]
  simp only [density, h, Finset.prod_mul_distrib, Fintype.prod_ite_eq', mul_assoc]
private theorem transfer (a : Fin 4 → ℝ) (ha : ∀ j, 0 < a j) (A : Fin 4 → Point)
    (N : Fin 4 → Fin 3 → ℕ) (i : Fin 3) (j k : Fin 4) (hek : electron j = electron k) :
    eriComponent a A (raiseAxis N k i) = eriComponent a A (raiseAxis N j i) +
      (A j i-A k i)*eriComponent a A N := by
  simp only [density_eq]
  have hi (M) : Integrable (density a A M) := (eri_shell a ha A M).1
  rw [← integral_const_mul, ← integral_add (hi (raiseAxis N j i)) ((hi N).const_mul
    (A j i - A k i))]
  apply integral_congr_ae
  filter_upwards with z
  change density a A (raiseAxis N k i) z = density a A (raiseAxis N j i) z + _ * density a A N z
  rw [density_raise, density_raise, hek]; ring
/-- Horizontal transfer in one electron coordinate, and the two-index update obtained
by transferring one quantum in each electron coordinate. -/
theorem eri_horizontal_recurrences (a : Fin 4 → ℝ) (ha : ∀ j, 0 < a j) (A : Fin 4 → Point)
    (N : Fin 4 → Fin 3 → ℕ) (i j : Fin 3) :
    let E := eriComponent a A
    let Δ := A 0 i-A 1 i
    let Γ := A 2 j-A 3 j
    E (raiseAxis N 1 i) = E (raiseAxis N 0 i) + Δ * E N ∧
    E (raiseAxis (raiseAxis N 1 i) 3 j) =
      E (raiseAxis (raiseAxis N 0 i) 2 j) + Δ * E (raiseAxis N 2 j) +
      Γ * E (raiseAxis N 0 i) + Δ*Γ * E N := by
  dsimp only
  have first (M) := transfer a ha A M i 0 1 (by rfl)
  have second (M) := transfer a ha A M j 2 3 (by rfl)
  have commute (r : Fin 4) : raiseAxis (raiseAxis N r i) 2 j = raiseAxis (raiseAxis N 2 j) r i := by
    funext k l
    dsimp [raiseAxis]; omega
  refine ⟨first N, ?_⟩
  rw [second, commute, first, first, ← commute]; ring
/- The recursion defining angularDerivative has one level per list entry. For any proposed
uniform bound c, a shell with c+1 quanta in one Cartesian direction exceeds it. -/
private theorem unbounded_angular_ladder (c : ℕ) :
    ∃ N : Fin 4 → Fin 3 → ℕ, c < (indexList N).length := by
  use fun j i => if j = 0 ∧ i = 0 then c+1 else 0
  simp [indexList, List.ofFn_succ]
private theorem divided_recurrence_at_zero_fails :
    boys 1 0 ≠ ((2*(0:ℝ)+1)*boys 0 0 - exp (-(0:ℝ)))/(2*0) := by
  norm_num [boys_zero]
/-- Positive exponents and a nonzero displacement from the origin. -/
structure GaussianIntegralModel (a b : ℝ) (R : Point) : Prop where
  h : 0 < a ∧ 0 < b
  apart : R ≠ 0
/-- Unit exponents at distinct centres. -/
theorem model_witness : GaussianIntegralModel 1 1 1 := ⟨⟨one_pos, one_pos⟩, one_ne_zero⟩
/-- Effective volume of the squared primitive. -/
def normVolume (a : ℝ) (ha : 0 < a) : Chemlib.Foundations.Premises.PositiveVolume :=
  ⟨mass (a+a), by unfold mass; positivity⟩
/-- The normalized one-dimensional orbital has unit squared integral. -/
theorem normalized_axis {a : ℝ} (ha : 0 < a) :
    (∫ x : ℝ, (exp (-a*x^2) / √(√(π/(a+a))))^2) = 1 := by
  simp_rw [div_pow, Real.sq_sqrt (Real.sqrt_nonneg _), sq (exp _), ← Real.exp_add,
    show ∀ x : ℝ, -a*x^2 + -a*x^2 = -(a+a)*x^2 by intro x; ring]
  rw [integral_div, integral_gaussian, div_self (by positivity)]
/-- The three-dimensional density of a squared primitive integrates to one. -/
theorem normalized_space {a : ℝ} (ha : 0 < a) (A : Point) :
    (∫ x, gaussian (a+a) A x / (normVolume a ha).V) = 1 := by
  rw [integral_div, mass_eval]; exact div_self (normVolume a ha).V_pos.ne'
/-- Normalized overlap and Coulomb attraction per unit negative charge. -/
theorem normalized_integrals {a b : ℝ} {R : Point} (s : GaussianIntegralModel a b R) :
    let D := √(normVolume a s.h.1).V * √(normVolume b s.h.2).V
    let f := fun x => gaussian a 0 x * gaussian b R x
    0 < coulomb R 0 ∧ (∫ x, f x / D) = pairFactor a b 0 R * mass (a+b) / D ∧
    (∫ x, f x*coulomb x 0/D) = pairFactor a b 0 R*potential (a+b) (productCenter a b 0 R) 0/D := by
  refine ⟨inv_pos.mpr (sqrt_pos.2 (sep_zero s.apart)), ?_, ?_⟩
  · rw [integral_div, overlap s.h.1 s.h.2]
  · simpa [potential, integral_div] using congrArg (·/_) (nuclear_attraction s.h.1 s.h.2 0 R 0 (-1))
end
end FormalChem.ComputationalChemistry.GaussianIntegrals
