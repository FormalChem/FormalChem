import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Convex.Function
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
import Mathlib.Tactic.LinearCombination
import Chemlib.Thermodynamics.ClausiusInequality

/-!
# Local entropy production and the minimum entropy production principle

de Groot and Mazur, *Non-Equilibrium Thermodynamics* (1962), Chapters 3–5.
For coupled channels positivity constrains the sum of flux–force products.

## ModelAssumptions

The local equilibrium model uses linear fluxes with a constant, symmetric,
positive-definite conductance matrix. Prescribed forces stay fixed during
minimization. Relaxation uses a positive-definite mobility on the free channels.
The one-dimensional field has fixed endpoint data and a constant positive
transport coefficient in the linear regime.
-/

namespace FormalChem.Thermodynamics.EntropyProduction

open Chemlib.Thermodynamics
open Matrix Set MeasureTheory
open scoped BigOperators Matrix
noncomputable section

abbrev Force (n : ℕ) := Fin n → ℝ

structure System (n : ℕ) where
  L : Matrix (Fin n) (Fin n) ℝ
  symmetry : Lᵀ = L
  positive : L.PosDef

variable {n : ℕ} (S : System n)

def flux (X : Force n) : Force n := S.L *ᵥ X

def sigma (X : Force n) : ℝ := X ⬝ᵥ flux S X

theorem sigma_flux_force (X : Force n) : sigma S X = ∑ i, flux S X i * X i :=
  dotProduct_comm X (flux S X)

theorem sigma_quadratic (X : Force n) :
    sigma S X = ∑ i, ∑ j, S.L i j * X i * X j := by
  rw [sigma, flux, ← Matrix.toBilin'_apply', Matrix.toBilin'_apply]
  simp only [mul_comm (X _) (S.L _ _)]

theorem sigma_nonneg (X : Force n) : 0 ≤ sigma S X := by
  simpa [sigma, flux] using S.positive.posSemidef.dotProduct_mulVec_nonneg X

theorem sigma_pos {X : Force n} (h : X ≠ 0) : 0 < sigma S X := by
  simpa [sigma, flux] using S.positive.dotProduct_mulVec_pos h

theorem sigma_zero_iff (X : Force n) : sigma S X = 0 ↔ X = 0 := by
  constructor
  · exact fun h => by_contra fun hn => (sigma_pos S hn).ne' h
  · rintro rfl
    simp [sigma]

theorem flux_zero_iff (X : Force n) : flux S X = 0 ↔ X = 0 := by
  simpa [flux] using S.positive.mulVec_injective.eq_iff (a := X) (b := 0)

/-- If the local balance accounts for the entropy excess of a finite contact
path, reversibility is equivalent to vanishing forces throughout that path. -/
theorem clausius_reversible_iff {State : Type*} (M : ClausiusInequality.ModelAssumptions State)
    {a b : State} {c : List ClausiusInequality.Contact}
    (h : M.possible a b (ClausiusInequality.ledger c)) (X : ℝ → Force n) (hc : Continuous X)
    (balance : ClausiusInequality.entropy M b - ClausiusInequality.entropy M a -
      ClausiusInequality.reducedHeat c = ∫ t in (0 : ℝ)..1, sigma S (X t)) :
    ClausiusInequality.Reversible M a b (ClausiusInequality.ledger c) ↔
      ∀ t ∈ Icc (0 : ℝ) 1, X t = 0 := by
  rw [ClausiusInequality.finite_reversible_iff_entropy_eq M h, ← sub_eq_zero, balance]
  constructor
  · intro hz t ht
    by_contra hn
    have hcont : Continuous (fun t => sigma S (X t)) := by
      simp_rw [sigma_quadratic]
      fun_prop
    exact (intervalIntegral.integral_pos zero_lt_one hcont.continuousOn
      (fun u _ => sigma_nonneg S (X u)) ⟨t, ht, sigma_pos S hn⟩).ne' hz
  · intro hz
    simpa using intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))
      (a := 0) (b := 1) (μ := volume)
      (fun t ht => (sigma_zero_iff S _).2 (hz t (by simpa using ht)))

/-- Continuous Onsager bilinear form in force coordinates. -/
def form : Force n →L[ℝ] Force n →L[ℝ] ℝ := (Matrix.toBilin' S.L).toContinuousBilinearMap

theorem form_apply (X Y : Force n) : form S X Y = X ⬝ᵥ flux S Y :=
  Matrix.toBilin'_apply' _ _ _

theorem form_symmetric (X Y : Force n) : form S X Y = form S Y X := by
  simp only [form_apply, flux]
  exact Matrix.IsSymm.dotProduct_mulVec_comm S.symmetry

private theorem sigma_form (X : Force n) : sigma S X = form S X X := (form_apply S X X).symm

theorem sigma_add (X H : Force n) :
    sigma S (X + H) = sigma S X + 2 * (H ⬝ᵥ flux S X) + sigma S H := by
  simp only [sigma_form, map_add, add_apply, ← form_apply, form_symmetric S X H]
  ring

theorem sigma_strictConvex : StrictConvexOn ℝ univ (sigma S) := by
  refine ⟨convex_univ, ?_⟩
  intro X _ Y _ hXY a b ha hb hab
  have hp := mul_pos (mul_pos ha hb) (sigma_pos S (sub_ne_zero.mpr hXY))
  change sigma S _ < a * sigma S X + b * sigma S Y
  simp only [sigma_form, map_sub, map_add, map_smul, sub_apply,
    add_apply, smul_apply, smul_eq_mul,
    form_symmetric S Y X] at hp ⊢
  linear_combination hp + (a * form S X X + b * form S Y Y) * hab

theorem sigma_hasFDerivAt (X : Force n) :
    HasFDerivAt (sigma S) ((2 : ℝ) • form S X) X := by
  rw [show sigma S = (fun Y => form S Y Y) from funext (sigma_form S)]
  apply ((form S).hasFDerivAt_of_bilinear (hasFDerivAt_id X) (hasFDerivAt_id X)).congr_fderiv
  ext H
  change form S X H + form S H X = 2 * form S X H
  rw [form_symmetric S H X]
  ring

theorem sigma_fderiv_apply (X H : Force n) :
    fderiv ℝ (sigma S) X H = 2 * (H ⬝ᵥ flux S X) := by
  rw [(sigma_hasFDerivAt S X).fderiv]
  change 2 * form S X H = _
  rw [form_symmetric, form_apply]

theorem flux_hasDerivAt {X : ℝ → Force n} {V : Force n} {t : ℝ} (h : HasDerivAt X V t) :
    HasDerivAt (fun s => flux S (X s)) (flux S V) t :=
  S.L.mulVecLin.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t h

/-- The force and flux variations are the two terms of the product rule. -/
theorem force_flux_variation {X : ℝ → Force n} {V : Force n} {t : ℝ} (h : HasDerivAt X V t) :
    HasDerivAt (fun s => sigma S (X s))
      (V ⬝ᵥ flux S (X t) + X t ⬝ᵥ flux S V) t ∧
    V ⬝ᵥ flux S (X t) = deriv (fun s => sigma S (X s)) t / 2 ∧
    X t ⬝ᵥ flux S V = deriv (fun s => sigma S (X s)) t / 2 := by
  have hd := (sigma_hasFDerivAt S (X t)).comp_hasDerivAt t h
  change HasDerivAt (fun s => sigma S (X s)) (2 * form S (X t) V) t at hd
  have he := form_symmetric S V (X t)
  simp only [← form_apply, he, hd.deriv]
  exact ⟨hd.congr_deriv (by ring), by ring, by ring⟩

/-- The complement of the free channels carries prescribed forces. -/
def Compatible (U : Finset (Fin n)) (B X : Force n) : Prop := ∀ i ∉ U, X i = B i

def Stationary (U : Finset (Fin n)) (X : Force n) : Prop := ∀ i ∈ U, flux S X i = 0

variable (U : Finset (Fin n))

def freeBlock : Matrix U U ℝ := S.L.submatrix Subtype.val Subtype.val

def boundaryBlock : Matrix U {i // i ∉ U} ℝ := S.L.submatrix Subtype.val Subtype.val

theorem freeBlock_posDef : (freeBlock S U).PosDef := S.positive.submatrix Subtype.val_injective

private theorem split_sum (f : Fin n → ℝ) :
    (∑ i, f i) = (∑ i : U, f i) + ∑ i : {i // i ∉ U}, f i := by
  rw [← Finset.sum_subtype U (fun _ => Iff.rfl) f,
    ← Finset.sum_subtype Uᶜ (fun _ => Finset.mem_compl) f]
  exact (Finset.sum_add_sum_compl U f).symm

private theorem flux_blocks (X : Force n) (i : U) :
    flux S X i = (freeBlock S U *ᵥ (fun j : U => X j)) i +
      (boundaryBlock S U *ᵥ (fun j : {j // j ∉ U} => X j)) i :=
  split_sum U (fun j => S.L i j * X j)

theorem stationary_iff_block (X : Force n) :
    Stationary S U X ↔ freeBlock S U *ᵥ (fun i : U => X i) =
      -(boundaryBlock S U *ᵥ (fun j : {j // j ∉ U} => X j)) := by
  constructor
  · intro h
    funext i
    exact eq_neg_of_add_eq_zero_left ((flux_blocks S U X i).symm.trans (h i i.property))
  · intro h i hi
    rw [flux_blocks S U X ⟨i, hi⟩]
    apply add_eq_zero_iff_eq_neg.mpr
    exact congrFun h ⟨i, hi⟩

/-- Exact excess production on the whole affine constraint set. -/
theorem stationary_excess {X Y : Force n} (h : Stationary S U X) (hc : Compatible U X Y) :
    sigma S Y = sigma S X + sigma S (Y - X) := by
  have hz : (Y - X) ⬝ᵥ flux S X = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : i ∈ U
    · simp [h i hi]
    · simp [Pi.sub_apply, hc i hi]
  simpa [hz] using sigma_add S X (Y - X)

theorem stationary_strict_minimum {X Y : Force n} (h : Stationary S U X)
    (hc : Compatible U X Y) (hne : Y ≠ X) : sigma S X < sigma S Y := by
  rw [stationary_excess S U h hc]
  exact lt_add_of_pos_right _ (sigma_pos S (sub_ne_zero.mpr hne))

private theorem compatible_pair {B X Y : Force n} (hx : Compatible U B X) (hy : Compatible U B Y) :
    Compatible U X Y := fun i hi => (hy i hi).trans (hx i hi).symm

/-- Solve the principal block for the free forces with arbitrary clamped data. -/
theorem existsUnique_stationary (B : Force n) :
    ∃! X, Compatible U B X ∧ Stationary S U X := by
  obtain ⟨z, hz⟩ := (Matrix.mulVec_surjective_iff_isUnit.mpr (freeBlock_posDef S U).isUnit)
    (-(boundaryBlock S U *ᵥ (fun j : {j // j ∉ U} => B j)))
  let X : Force n := fun i => if hi : i ∈ U then z ⟨i, hi⟩ else B i
  have hc : Compatible U B X := fun i hi => by simp [X, hi]
  have hs : Stationary S U X := by
    apply (stationary_iff_block S U X).2
    have he (j : {j // j ∉ U}) : X j = B j := hc j j.property
    simpa only [he, X, dite_eq_left (Finset.coe_mem _)] using hz
  refine ⟨X, ⟨hc, hs⟩, ?_⟩
  rintro Y ⟨hy, hys⟩
  by_contra hn
  exact (stationary_strict_minimum S U hs (compatible_pair U hc hy) hn).asymm
    (stationary_strict_minimum S U hys (compatible_pair U hy hc) (Ne.symm hn))

theorem minimum_iff_stationary {B X : Force n} (hx : Compatible U B X) :
    (∀ Y, Compatible U B Y → sigma S X ≤ sigma S Y) ↔ Stationary S U X := by
  obtain ⟨Z, ⟨hz, hs⟩, _⟩ := existsUnique_stationary S U B
  constructor
  · intro hm
    by_cases he : X = Z
    · simpa [he] using hs
    · exact False.elim ((stationary_strict_minimum S U hs (compatible_pair U hz hx) he).not_ge
        (hm Z hz))
  · intro h Y hy
    rw [stationary_excess S U h (compatible_pair U hx hy)]
    exact le_add_of_nonneg_right (sigma_nonneg S _)

theorem existsUnique_minimum (B : Force n) :
    ∃! X, Compatible U B X ∧ ∀ Y, Compatible U B Y → sigma S X ≤ sigma S Y := by
  obtain ⟨X, ⟨hc, hs⟩, hu⟩ := existsUnique_stationary S U B
  exact ⟨X, ⟨hc, (minimum_iff_stationary S U hc).2 hs⟩,
    fun Y h => hu Y ⟨h.1, (minimum_iff_stationary S U h.1).1 h.2⟩⟩

def freeFlux (X : Force n) (i : U) : ℝ := flux S X i

/-- Positive-definite mobility on the free channels gives dissipation even when
the clamped channels carry nonzero flux. -/
theorem relaxation_decay (M : Matrix U U ℝ) (hM : M.PosDef)
    {X : ℝ → Force n} {V : Force n} {t : ℝ} (h : HasDerivAt X V t)
    (fixed : ∀ i ∉ U, V i = 0)
    (evolution : ∀ i : U, V i = -(M *ᵥ freeFlux S U (X t)) i) :
    let J := freeFlux S U (X t)
    HasDerivAt (fun s => sigma S (X s)) (-2 * (J ⬝ᵥ M *ᵥ J)) t ∧
      deriv (fun s => sigma S (X s)) t ≤ 0 ∧
      (deriv (fun s => sigma S (X s)) t = 0 ↔ J = 0) := by
  let J := freeFlux S U (X t)
  have he : V ⬝ᵥ flux S (X t) = -(J ⬝ᵥ M *ᵥ J) := by
    rw [dotProduct, split_sum U]
    have hfixed (i : {i // i ∉ U}) : V i = 0 := fixed i i.property
    simp only [evolution, hfixed, zero_mul, Finset.sum_const_zero, add_zero,
      neg_mul, Finset.sum_neg_distrib]
    rw [dotProduct_comm J]
    rfl
  have hd := (sigma_hasFDerivAt S (X t)).comp_hasDerivAt t h
  change HasDerivAt (fun s => sigma S (X s)) (2 * form S (X t) V) t at hd
  rw [form_symmetric, form_apply, he, mul_neg, ← neg_mul] at hd
  refine ⟨hd, ?_, ?_⟩ <;> rw [hd.deriv]
  · have hn : 0 ≤ J ⬝ᵥ M *ᵥ J := by simpa using hM.posSemidef.dotProduct_mulVec_nonneg J
    linarith
  · constructor
    · intro hz
      by_contra hn
      have hp : 0 < J ⬝ᵥ M *ᵥ J := by simpa using hM.dotProduct_mulVec_pos hn
      linarith
    · intro hz
      change -2 * (J ⬝ᵥ M *ᵥ J) = 0
      rw [show J = 0 from hz]
      simp

theorem freeFlux_zero_iff_stationary_state {B X Z : Force n} (hx : Compatible U B X)
    (hz : Compatible U B Z) (hs : Stationary S U Z) :
    freeFlux S U X = 0 ↔ X = Z := by
  have he : freeFlux S U X = 0 ↔ Stationary S U X :=
    ⟨fun h i hi => congrFun h ⟨i, hi⟩, fun h => funext fun i => h i i.property⟩
  rw [he]
  exact ⟨fun h => (existsUnique_stationary S U B).unique ⟨hx, h⟩ ⟨hz, hs⟩,
    fun h => h ▸ hs⟩

/-- Spatial derivative on the physical interval, including its one-sided endpoint values. -/
def gradient (ℓ : ℝ) (u : ℝ → ℝ) := derivWithin u (Icc 0 ℓ)

def fieldProduction (κ ℓ : ℝ) (u : ℝ → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..ℓ, κ * gradient ℓ u x ^ 2

def steadyField (ℓ a b x : ℝ) : ℝ := a + ((b - a) / ℓ) * x

variable {ℓ κ a b : ℝ}

theorem steadyField_boundary (hℓ : 0 < ℓ) :
    steadyField ℓ a b 0 = a ∧ steadyField ℓ a b ℓ = b := by
  simp [steadyField, div_mul_cancel₀ _ hℓ.ne']

private theorem steady_derivative (x : ℝ) :
    HasDerivAt (steadyField ℓ a b) ((b - a) / ℓ) x := by
  exact (hasDerivAt_const_mul ((b-a)/ℓ)).const_add a

private theorem steady_gradient (hℓ : 0 < ℓ) {x : ℝ} (hx : x ∈ Icc 0 ℓ) :
    gradient ℓ (steadyField ℓ a b) x = (b - a) / ℓ :=
  (steady_derivative x).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hℓ x hx)

theorem steadyField_stationary (hℓ : 0 < ℓ) :
    (∀ x ∈ Icc 0 ℓ, -κ * gradient ℓ (steadyField ℓ a b) x = -κ * ((b-a)/ℓ)) ∧
    ∀ x ∈ Ioo 0 ℓ, HasDerivAt (gradient ℓ (steadyField ℓ a b)) 0 x := by
  refine ⟨fun x hx => by rw [steady_gradient hℓ hx], ?_⟩
  intro x hx
  apply (hasDerivAt_const x ((b-a)/ℓ)).congr_of_eventuallyEq
  filter_upwards [Icc_mem_nhds hx.1 hx.2] with y hy using steady_gradient hℓ hy

private theorem interior_derivative {u : ℝ → ℝ} (hu : ContDiffOn ℝ 1 u (Icc 0 ℓ))
    {x : ℝ} (hx : x ∈ Ioo 0 ℓ) : HasDerivAt u (gradient ℓ u x) x :=
  ((hu.differentiableOn one_ne_zero x (Ioo_subset_Icc_self hx)).hasDerivWithinAt).hasDerivAt
    (Icc_mem_nhds hx.1 hx.2)

private theorem affine_of_constant_derivative {f : ℝ → ℝ} {c : ℝ}
    (hf : ContinuousOn f (Icc 0 ℓ)) (hd : ∀ x ∈ Ioo 0 ℓ, HasDerivAt f c x)
    {x : ℝ} (hx : x ∈ Icc 0 ℓ) : f x = f 0 + c * x := by
  rcases hx.1.eq_or_lt with he | hp
  · simp [← he]
  obtain ⟨y, _, hy⟩ := exists_hasDerivAt_eq_slope f (fun _ => c) hp
    (hf.mono (Icc_subset_Icc_right hx.2)) (fun y hy => hd y ⟨hy.1, hy.2.trans_le hx.2⟩)
  rw [sub_zero, eq_div_iff hp.ne'] at hy
  linarith

/-- Solving the stationary equation with Dirichlet data determines the profile on the interval. -/
theorem stationary_field_unique (hℓ : 0 < ℓ) {u : ℝ → ℝ}
    (hu : ContDiffOn ℝ 1 u (Icc 0 ℓ)) (ha : u 0 = a) (hb : u ℓ = b)
    (stationary : ∀ x ∈ Ioo 0 ℓ, HasDerivAt (gradient ℓ u) 0 x) :
    EqOn u (steadyField ℓ a b) (Icc 0 ℓ) := by
  have hg : ∀ x ∈ Icc 0 ℓ, gradient ℓ u x = gradient ℓ u 0 := fun x hx => by
    simpa only [gradient, zero_mul, add_zero] using affine_of_constant_derivative
      (hu.continuousOn_derivWithin (uniqueDiffOn_Icc hℓ) le_rfl) stationary hx
  have huv {x : ℝ} (hx : x ∈ Icc 0 ℓ) : u x = u 0 + gradient ℓ u 0 * x :=
    affine_of_constant_derivative hu.continuousOn
      (fun y hy => (interior_derivative hu hy).congr_deriv (hg y (Ioo_subset_Icc_self hy))) hx
  have hend := huv (right_mem_Icc.mpr hℓ.le)
  rw [ha, hb] at hend
  have hs : gradient ℓ u 0 = (b-a)/ℓ := (eq_div_iff hℓ.ne').2 (by linarith)
  intro x hx
  rw [huv hx, ha, hs, steadyField]

/-- Polarization of the Dirichlet integral around the affine field, before imposing endpoint data. -/
theorem field_variation (hℓ : 0 < ℓ) {η : ℝ → ℝ} (hη : ContDiffOn ℝ 1 η (Icc 0 ℓ)) :
    fieldProduction κ ℓ (steadyField ℓ a b + η) =
      fieldProduction κ ℓ (steadyField ℓ a b) +
      2 * κ * (∫ x in (0 : ℝ)..ℓ, ((b-a)/ℓ) * gradient ℓ η x) + fieldProduction κ ℓ η := by
  let c := (b-a)/ℓ
  let g := gradient ℓ η
  have hg : ContinuousOn g (Icc 0 ℓ) := hη.continuousOn_derivWithin (uniqueDiffOn_Icc hℓ) le_rfl
  have hi : IntervalIntegrable (fun x => c * g x) volume 0 ℓ :=
    ContinuousOn.intervalIntegrable_of_Icc hℓ.le (continuousOn_const.mul hg)
  have hsq : IntervalIntegrable (fun x => g x ^ 2) volume 0 ℓ :=
    ContinuousOn.intervalIntegrable_of_Icc hℓ.le (hg.pow 2)
  have hs : ∀ x ∈ Icc 0 ℓ, gradient ℓ (steadyField ℓ a b + η) x = c + g x := by
    intro x hx
    rw [gradient, derivWithin_add (steady_derivative x).differentiableAt.differentiableWithinAt
      (hη.differentiableOn one_ne_zero x hx)]
    exact congrArg (· + g x) (steady_gradient hℓ hx)
  unfold fieldProduction
  simp only [intervalIntegral.integral_const_mul]
  have h1 : (∫ x in (0 : ℝ)..ℓ, gradient ℓ (steadyField ℓ a b + η) x ^ 2) =
      ∫ x in (0 : ℝ)..ℓ, (c^2 + 2 * (c * g x)) + g x ^ 2 := by
    apply intervalIntegral.integral_congr
    intro x hx
    dsimp only
    rw [hs x (by simpa [uIcc_of_le hℓ.le] using hx)]
    ring
  have h2 : (∫ x in (0 : ℝ)..ℓ, gradient ℓ (steadyField ℓ a b) x ^ 2) =
      ∫ _ in (0 : ℝ)..ℓ, c ^ 2 := by
    apply intervalIntegral.integral_congr
    intro x hx
    dsimp only
    rw [steady_gradient hℓ (by simpa [uIcc_of_le hℓ.le] using hx)]
  rw [h1, h2, intervalIntegral.integral_add
    (intervalIntegrable_const.add (hi.const_mul 2)) hsq,
    intervalIntegral.integral_add intervalIntegrable_const (hi.const_mul 2)]
  simp only [intervalIntegral.integral_const_mul, c, g]
  ring

theorem field_cross_term_zero (hℓ : 0 < ℓ) {η : ℝ → ℝ} (hη : ContDiffOn ℝ 1 η (Icc 0 ℓ))
    (h0 : η 0 = 0) (hL : η ℓ = 0) :
    (∫ x in (0 : ℝ)..ℓ, ((b-a)/ℓ) * gradient ℓ η x) = 0 := by
  have hi := ContinuousOn.intervalIntegrable_of_Icc (μ := volume) hℓ.le
    (hη.continuousOn_derivWithin (uniqueDiffOn_Icc hℓ) le_rfl)
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hℓ.le hη.continuousOn
      (fun _ hx => interior_derivative hη hx) hi, h0, hL, sub_self, mul_zero]

private theorem perturbation_positive (hℓ : 0 < ℓ) (hκ : 0 < κ) {η : ℝ → ℝ}
    (hη : ContDiffOn ℝ 1 η (Icc 0 ℓ)) (h0 : η 0 = 0) (hn : ¬ EqOn η 0 (Icc 0 ℓ)) :
    0 < fieldProduction κ ℓ η := by
  have hn' : ∃ x ∈ Icc 0 ℓ, gradient ℓ η x ≠ 0 := by
    by_contra! hz
    apply hn
    intro x hx
    simpa [h0] using affine_of_constant_derivative hη.continuousOn
      (fun y hy => (interior_derivative hη hy).congr_deriv (hz y (Ioo_subset_Icc_self hy))) hx
  obtain ⟨x, hx, hg⟩ := hn'
  apply intervalIntegral.integral_pos hℓ
    (continuousOn_const.mul ((hη.continuousOn_derivWithin (uniqueDiffOn_Icc hℓ) le_rfl).pow 2))
    (fun y _ => mul_nonneg hκ.le (sq_nonneg _))
  exact ⟨x, hx, mul_pos hκ (sq_pos_of_ne_zero hg)⟩

/-- Strict comparison of any distinct admissible C¹ profile with the stationary field.
Distinctness is measured on the physical interval. -/
theorem field_strict_minimum (hℓ : 0 < ℓ) (hκ : 0 < κ) {u : ℝ → ℝ}
    (hu : ContDiffOn ℝ 1 u (Icc 0 ℓ)) (h0 : u 0 = a) (hL : u ℓ = b)
    (hn : ¬ EqOn u (steadyField ℓ a b) (Icc 0 ℓ)) :
    fieldProduction κ ℓ (steadyField ℓ a b) < fieldProduction κ ℓ u := by
  let s := steadyField ℓ a b
  let η := u - s
  have hs : ContDiffOn ℝ 1 s (Icc 0 ℓ) := by unfold s steadyField; fun_prop
  have hη : ContDiffOn ℝ 1 η (Icc 0 ℓ) := hu.sub hs
  obtain ⟨hs0, hsL⟩ := steadyField_boundary (a := a) (b := b) hℓ
  have hη0 : η 0 = 0 := by simp [η, s, h0, hs0]
  have hηL : η ℓ = 0 := by simp [η, s, hL, hsL]
  have hne : ¬ EqOn η 0 (Icc 0 ℓ) := fun he => hn fun x hx => sub_eq_zero.mp (he hx)
  have he := field_variation (κ := κ) (a := a) (b := b) hℓ hη
  rw [field_cross_term_zero hℓ hη hη0 hηL, mul_zero, add_zero] at he
  change fieldProduction κ ℓ (s + (u - s)) = _ at he
  rw [add_sub_cancel] at he
  rw [he]
  exact lt_add_of_pos_right _ (perturbation_positive hℓ hκ hη hη0 hne)

theorem field_minimum (hℓ : 0 < ℓ) (hκ : 0 < κ) {u : ℝ → ℝ}
    (hu : ContDiffOn ℝ 1 u (Icc 0 ℓ)) (h0 : u 0 = a) (hL : u ℓ = b) :
    fieldProduction κ ℓ (steadyField ℓ a b) ≤ fieldProduction κ ℓ u ∧
    (fieldProduction κ ℓ u = fieldProduction κ ℓ (steadyField ℓ a b) ↔
      EqOn u (steadyField ℓ a b) (Icc 0 ℓ)) := by
  by_cases he : EqOn u (steadyField ℓ a b) (Icc 0 ℓ)
  · have hprod : fieldProduction κ ℓ u = fieldProduction κ ℓ (steadyField ℓ a b) := by
      apply intervalIntegral.integral_congr
      intro x hx
      have hx' : x ∈ Icc 0 ℓ := by simpa [uIcc_of_le hℓ.le] using hx
      simp only [gradient, derivWithin_congr he (he hx')]
    exact ⟨hprod.ge, iff_of_true hprod he⟩
  · have hlt := field_strict_minimum hℓ hκ hu h0 hL he
    exact ⟨hlt.le, iff_of_false hlt.ne' he⟩

end

end FormalChem.Thermodynamics.EntropyProduction
