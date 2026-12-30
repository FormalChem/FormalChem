module

public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Chemlib.QuantumChemistry.PerturbationSeries

/-!
# Fock's quantum virial theorem

Use the compression convention ψₐ(x) = a^(d/2) ψ(a x), with a > 0. After the
change of variables y = a x, a degree-k potential is evaluated at y/a,
giving a^(-k) V. The kinetic quadratic form scales as a² T.

V. Fock, *Bemerkung zum Virialsatz*, Z. Phys. 63 (1930), 855–858.
The hydrogenic example uses atomic units and the kinetic Dirichlet form.

## Physical Scope
- Quantities use the units and types declared by this module.
- Positivity and regularity hypotheses mark its admissible regime.
- Equations follow the stated coordinates and constitutive conventions.
- Results cover the finite or asymptotic regime in their hypotheses.
- Behavior outside those hypotheses is not inferred by these results.
-/

@[expose] public section

namespace FormalChem.QuantumChemistry.VirialTheorem

noncomputable section

open MeasureTheory Set Filter
open scoped Topology InnerProductSpace

/-- Expectation along the normalized dilation orbit, parametrized by compression. -/
def scaledEnergy (k T V a : ℝ) : ℝ := a ^ (2 : ℕ) * T + a ^ (-k) * V

/-- Energy derivative at unit scale. -/
theorem scaledEnergy_hasDerivAt (k T V : ℝ) :
    HasDerivAt (scaledEnergy k T V) (2 * T - k * V) 1 := by
  have h := (((hasDerivAt_id (1 : ℝ)).pow 2).mul_const T).add
    ((Real.hasDerivAt_rpow_const (x := 1) (p := -k) (Or.inl one_ne_zero)).mul_const V)
  unfold scaledEnergy
  convert! h using 1
  simp [sub_eq_add_neg]

/-- Virial identity for a homogeneous potential. -/
theorem homogeneous_virial {k T V : ℝ} (h : HasDerivAt (scaledEnergy k T V) 0 1) :
    2 * T = k * V :=
  sub_eq_zero.mp ((scaledEnergy_hasDerivAt k T V).unique h)

section Operator

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]

/-- On a common invariant operator domain, an eigenstate annihilates the
expectation of the commutator. No boundedness of either operator is required. -/
theorem eigenstate_commutator (H D : X →ₗ[ℂ] X) (hH : H.IsSymmetric)
    {ψ : X} {e : ℝ} (he : H ψ = (e : ℂ) • ψ) :
    inner ℂ ψ (H (D ψ) - D (H ψ)) = 0 := by
  rw [inner_sub_right, ← hH ψ (D ψ), he, map_smul, inner_smul_left, inner_smul_right]
  simp

/-- Differentiation of the energy expectation along a dilation orbit gives
the commutator with its skew generator D (the conventional observable is -iD).
The hypothesis on H ∘ u controls differentiation on the operator domain. -/
theorem dilation_energy_derivative (H D : X →ₗ[ℂ] X) (u : ℝ → X)
    (hD : ∀ x y, inner ℂ (D x) y = -inner ℂ x (D y))
    (hu : HasDerivAt u (D (u 1)) 1)
    (hHu : HasDerivAt (fun a => H (u a)) (H (D (u 1))) 1) :
    HasDerivAt (fun a => inner ℂ (u a) (H (u a)))
      (inner ℂ (u 1) (H (D (u 1)) - D (H (u 1)))) 1 := by
  rw [inner_sub_right]
  simpa only [hD, sub_eq_add_neg] using hu.inner ℂ hHu

/-- Fock's identity from the eigenvector equation, the orbit's two graph
derivatives, and the homogeneous scaling law for its energy expectation. -/
theorem eigenstate_virial (H D : X →ₗ[ℂ] X) (u : ℝ → X) {k T V e : ℝ}
    (hH : H.IsSymmetric) (he : H (u 1) = (e : ℂ) • u 1)
    (hD : ∀ x y, inner ℂ (D x) y = -inner ℂ x (D y))
    (hu : HasDerivAt u (D (u 1)) 1)
    (hHu : HasDerivAt (fun a => H (u a)) (H (D (u 1))) 1)
    (hscale : ∀ a : ℝ, 0 < a → inner ℂ (u a) (H (u a)) = (scaledEnergy k T V a : ℂ)) :
    2 * T = k * V := by
  have h := dilation_energy_derivative H D u hD hu hHu
  rw [eigenstate_commutator H D hH he] at h
  have heq : (fun a => (scaledEnergy k T V a : ℂ)) =ᶠ[𝓝 1]
      fun a => inner ℂ (u a) (H (u a)) :=
    (lt_mem_nhds (show (0 : ℝ) < 1 by norm_num)).mono fun a ha => (hscale a ha).symm
  have hz := (scaledEnergy_hasDerivAt k T V).ofReal_comp.unique (h.congr_of_eventuallyEq heq)
  exact sub_eq_zero.mp (Complex.ofReal_eq_zero.mp hz)

/-- For a normalized eigenvector of K + U the same argument identifies the
eigenvalue with T + V. At unit scale the two homogeneity hypotheses identify
T and V with the individual operator expectations. -/
theorem normalized_eigenstate_virial (K U D : X →ₗ[ℂ] X) (u : ℝ → X)
    {k T V e : ℝ} (hψ : ‖u 1‖ = 1) (hH : (K + U).IsSymmetric)
    (he : (K + U) (u 1) = (e : ℂ) • u 1)
    (hD : ∀ x y, inner ℂ (D x) y = -inner ℂ x (D y))
    (hu : HasDerivAt u (D (u 1)) 1)
    (hHu : HasDerivAt (fun a => (K + U) (u a)) ((K + U) (D (u 1))) 1)
    (hK : ∀ a : ℝ, 0 < a → inner ℂ (u a) (K (u a)) = ((a ^ (2 : ℕ) * T : ℝ) : ℂ))
    (hU : ∀ a : ℝ, 0 < a → inner ℂ (u a) (U (u a)) = ((a ^ (-k) * V : ℝ) : ℂ)) :
    2 * T = k * V ∧ e = T + V := by
  have hscale (a : ℝ) (ha : 0 < a) : inner ℂ (u a) ((K + U) (u a)) =
      (scaledEnergy k T V a : ℂ) := by
    rw [LinearMap.add_apply, inner_add_right, hK a ha, hU a ha, scaledEnergy, Complex.ofReal_add]
  refine ⟨eigenstate_virial (K + U) D u hH he hD hu hHu hscale, ?_⟩
  have h := hscale 1 one_pos
  rw [he, inner_smul_right, inner_self_eq_one_of_norm_eq_one hψ, mul_one] at h
  simpa [scaledEnergy] using Complex.ofReal_injective h

end Operator

/-- In the prerequisite's perturbation model, a commutator tangent to a
change of basis gives zero first variation of the actual analytic eigenvalue. -/
theorem perturbation_commutator_stationary {n : ℕ}
    (M : Chemlib.QuantumChemistry.PerturbationSeries.PerturbationModel n)
    (D : Matrix (Option (Fin n)) (Option (Fin n)) ℂ)
    (hD : M.perturbation = M.unperturbedMatrix * D - D * M.unperturbedMatrix) :
    ∃ (e : ℂ → ℂ) (w : ℂ → Fin n → ℂ), e 0 = M.base ∧
      (∀ᶠ t in 𝓝 0, M.Eigenpair t (e t) (w t)) ∧ HasDerivAt e 0 0 := by
  obtain ⟨e, w, _, hw, he, h0, h⟩ := M.analytic_eigenpair
  have hd := congrArg (fun A : Matrix (Option (Fin n)) (Option (Fin n)) ℂ => A none none) hD
  simp only [Chemlib.QuantumChemistry.PerturbationSeries.PerturbationModel.perturbation,
    Chemlib.QuantumChemistry.PerturbationSeries.PerturbationModel.unperturbedMatrix,
    Matrix.sub_apply, Matrix.diagonal_mul, Option.elim_none, Matrix.mul_diagonal, mul_comm,
    sub_self, Complex.ofReal_eq_zero] at hd
  exact ⟨e, w, he, h, by simpa [hd] using M.first_order hw h0 h⟩

/-- Virial and total energy identities for Coulomb interactions. -/
theorem coulomb_identities {T V : ℝ} (h : HasDerivAt (scaledEnergy (-1) T V) 0 1) :
    2 * T + V = 0 ∧ T + V = -T ∧ T + V = V / 2 := by
  have hv := homogeneous_virial h
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Energy signs and ratios in a Coulomb bound state. -/
theorem coulomb_bound_state {T V : ℝ} (hT : 0 < T)
    (h : HasDerivAt (scaledEnergy (-1) T V) 0 1) :
    T + V < 0 ∧ V = 2 * (T + V) ∧ V < 0 ∧ -V / T = 2 := by
  obtain ⟨hv, _, _⟩ := coulomb_identities h
  exact ⟨by linarith, by linarith, by linarith, (div_eq_iff hT.ne').2 (by linarith)⟩

/-- Equal kinetic and potential contributions for harmonic binding. -/
theorem harmonic_identities {T V : ℝ} (h : HasDerivAt (scaledEnergy 2 T V) 0 1) :
    T = V ∧ T = (T + V) / 2 := by
  have hv := homogeneous_virial h
  exact ⟨by linarith, by linarith⟩

/-- Stationary scale for the Coulomb energy. -/
def optimalScale (T V : ℝ) : ℝ := -V / (2 * T)

private theorem coulomb_square {T : ℝ} (hT : 0 < T) (V a : ℝ) :
    scaledEnergy (-1) T V a = -(V ^ 2) / (4 * T) + T * (a - optimalScale T V) ^ 2 := by
  simp [scaledEnergy, optimalScale]
  field_simp
  ring

/-- Exact minimum, its unique positive optimizer, the virial relation there,
and strict improvement over unit scale when the original virial residual is nonzero. -/
theorem coulomb_scaling_minimum {T V : ℝ} (hT : 0 < T) (hV : V < 0) :
    let a := optimalScale T V
    0 < a ∧ IsMinOn (scaledEnergy (-1) T V) (Ioi 0) a ∧
      (∀ b ∈ Ioi (0 : ℝ), IsMinOn (scaledEnergy (-1) T V) (Ioi 0) b → b = a) ∧
      2 * (a ^ 2 * T) + a * V = 0 ∧
      scaledEnergy (-1) T V a = -(V ^ 2) / (4 * T) ∧
      scaledEnergy (-1) T V a ≤ scaledEnergy (-1) T V 1 ∧
      (2 * T + V ≠ 0 → scaledEnergy (-1) T V a < scaledEnergy (-1) T V 1) := by
  let a := optimalScale T V
  have ha : 0 < a := div_pos (neg_pos.mpr hV) (by positivity)
  have he : scaledEnergy (-1) T V a = -(V ^ 2) / (4 * T) := by simp [coulomb_square hT, a]
  have hd (b : ℝ) : scaledEnergy (-1) T V b - scaledEnergy (-1) T V a =
      T * (b - a) ^ 2 := by rw [he, coulomb_square hT]; ring
  have hm : IsMinOn (scaledEnergy (-1) T V) (Ioi 0) a :=
    isMinOn_iff.mpr fun b _ => sub_nonneg.mp ((hd b).symm ▸ mul_nonneg hT.le (sq_nonneg _))
  have hav : 2 * T * a = -V := by dsimp [a, optimalScale]; field_simp
  refine ⟨ha, hm, fun b _ hb => ?_, by linear_combination a * hav, he,
    isMinOn_iff.mp hm 1 (by norm_num), fun hn => ?_⟩
  · have hab := isMinOn_iff.mp hb a ha
    by_contra h
    have := mul_pos hT (sq_pos_of_ne_zero (sub_ne_zero.mpr h))
    linarith [hd b]
  · have h : (1 : ℝ) ≠ a := by intro heq; apply hn; rw [← heq] at hav; linarith
    exact sub_pos.mp ((hd 1).symm ▸ mul_pos hT (sq_pos_of_ne_zero (sub_ne_zero.mpr h)))

/-- Three-dimensional Euclidean position space. -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- Atomic-unit kinetic energy as the Dirichlet quadratic form. -/
def kinetic (ψ : Space → ℝ) : ℝ := (∫ x, ‖fderiv ℝ ψ x‖ ^ 2) / 2

/-- Coulomb potential energy in the orbital density. The origin has measure zero. -/
def potential (Z : ℝ) (ψ : Space → ℝ) : ℝ := ∫ x, (-Z / ‖x‖) * ψ x ^ 2

/-- Normalized coordinate compression in three dimensions. -/
def compress (a : ℝ) (ψ : Space → ℝ) : Space → ℝ :=
  Real.sqrt (a ^ 3) • (fun x => ψ (a • x))

private theorem jacobian_cancel {a : ℝ} (ha : 0 < a) (f : Space → ℝ) :
    (∫ x : Space, a ^ 3 * f (a • x)) = ∫ x, f x := by
  rw [integral_const_mul, Measure.integral_comp_smul_of_nonneg volume f a (hR := ha.le)]
  simp [smul_eq_mul, ha.ne']

/-- Compression preserves the orbital norm. -/
theorem compress_mass {a : ℝ} (ha : 0 < a) (ψ : Space → ℝ) :
    (∫ x, compress a ψ x ^ 2) = ∫ x, ψ x ^ 2 := by
  simpa only [compress, Pi.smul_apply, smul_eq_mul, mul_pow, Real.sq_sqrt (pow_nonneg ha.le 3)]
    using jacobian_cancel ha (fun x => ψ x ^ 2)

/-- Orbital kinetic energy scales quadratically. -/
theorem compress_kinetic {a : ℝ} (ha : 0 < a) (ψ : Space → ℝ) :
    kinetic (compress a ψ) = a ^ 2 * kinetic ψ := by
  have h (x : Space) : ‖fderiv ℝ (compress a ψ) x‖ ^ 2 =
      a ^ 2 * (a ^ 3 * ‖fderiv ℝ ψ (a • x)‖ ^ 2) := by
    simp only [compress, fderiv_const_smul_field, Pi.smul_apply, fderiv_comp_smul,
      norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg ha.le,
      mul_pow, Real.sq_sqrt (pow_nonneg ha.le 3)]
    ring
  unfold kinetic
  simp_rw [h]
  rw [integral_const_mul, jacobian_cancel ha (fun x => ‖fderiv ℝ ψ x‖ ^ 2)]
  ring

/-- Change of variables for a potential homogeneous in the spatial coordinate. -/
theorem compress_potential {a k : ℝ} (ha : 0 < a) (ψ W : Space → ℝ)
    (hW : ∀ b : ℝ, 0 < b → ∀ x, W (b • x) = b ^ k * W x) :
    (∫ x, W x * compress a ψ x ^ 2) = a ^ (-k) * ∫ x, W x * ψ x ^ 2 := by
  have h (x : Space) : W x * compress a ψ x ^ 2 =
      a ^ (-k) * (a ^ 3 * (W (a • x) * ψ (a • x) ^ 2)) := by
    rw [hW a ha, Real.rpow_neg ha.le]
    simp only [compress, Pi.smul_apply, smul_eq_mul, mul_pow, Real.sq_sqrt (pow_nonneg ha.le 3)]
    field_simp [(Real.rpow_pos_of_pos ha k).ne']
  simp_rw [h]
  rw [integral_const_mul, jacobian_cancel ha (fun x => W x * ψ x ^ 2)]

/-- The scaled-energy formula for the actual kinetic and potential integrals. -/
theorem compress_energy {a k : ℝ} (ha : 0 < a) (ψ W : Space → ℝ)
    (hW : ∀ b : ℝ, 0 < b → ∀ x, W (b • x) = b ^ k * W x) :
    kinetic (compress a ψ) + (∫ x, W x * compress a ψ x ^ 2) =
      scaledEnergy k (kinetic ψ) (∫ x, W x * ψ x ^ 2) a := by
  rw [compress_kinetic ha, compress_potential ha ψ W hW, scaledEnergy]

/-- A variational local minimum under actual coordinate compression obeys
the homogeneous virial identity for the two spatial integrals. -/
theorem compression_minimum_virial (ψ W : Space → ℝ) {k : ℝ}
    (hW : ∀ b : ℝ, 0 < b → ∀ x, W (b • x) = b ^ k * W x)
    (hm : IsLocalMin (fun a => kinetic (compress a ψ) + ∫ x, W x * compress a ψ x ^ 2) 1) :
    2 * kinetic ψ = k * ∫ x, W x * ψ x ^ 2 := by
  apply sub_eq_zero.mp
  apply hm.hasDerivAt_eq_zero
  apply (scaledEnergy_hasDerivAt k (kinetic ψ) (∫ x, W x * ψ x ^ 2)).congr_of_eventuallyEq
  exact (lt_mem_nhds (show (0 : ℝ) < 1 by norm_num)).mono fun _ ha => compress_energy ha ψ W hW

/-- The normalized minimizing trial state, its virial identity, and the
strict energy gap to every other member of the positive compression orbit. -/
theorem coulomb_trial_optimum (ψ : Space → ℝ) (Z : ℝ)
    (hψ : ∫ x, ψ x ^ 2 = 1) (hT : 0 < kinetic ψ) (hV : potential Z ψ < 0) :
    let a := optimalScale (kinetic ψ) (potential Z ψ)
    let E := fun b => kinetic (compress b ψ) + potential Z (compress b ψ)
    0 < a ∧ (∫ x, compress a ψ x ^ 2) = 1 ∧
      2 * kinetic (compress a ψ) + potential Z (compress a ψ) = 0 ∧
      E a = -(potential Z ψ ^ 2) / (4 * kinetic ψ) ∧
      ∀ b > 0, b ≠ a → E a < E b := by
  have hW (b : ℝ) (hb : 0 < b) (x : Space) :
      -Z / ‖b • x‖ = b ^ (-1 : ℝ) * (-Z / ‖x‖) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hb, Real.rpow_neg_one]
    ring_nf
  have hp {b : ℝ} (hb : 0 < b) : potential Z (compress b ψ) = b * potential Z ψ := by
    simpa [potential] using compress_potential hb ψ (fun x => -Z / ‖x‖) hW
  have he {b : ℝ} (hb : 0 < b) :
      kinetic (compress b ψ) + potential Z (compress b ψ) =
        scaledEnergy (-1) (kinetic ψ) (potential Z ψ) b := by
    rw [compress_kinetic hb, hp hb]
    simp [scaledEnergy]
  obtain ⟨ha, _, _, hv, hmin, _, _⟩ := coulomb_scaling_minimum hT hV
  refine ⟨ha, (compress_mass ha ψ).trans hψ, ?_, (he ha).trans hmin, ?_⟩
  · rwa [compress_kinetic ha, hp ha]
  · intro b hb hba
    dsimp only
    rw [he ha, he hb, hmin, coulomb_square hT]
    exact lt_add_of_pos_right _ (mul_pos hT (sq_pos_of_ne_zero (sub_ne_zero.mpr hba)))

/-- Radial Gamma moments of the squared exponential orbital. -/
theorem radial_moment (n : ℕ) {ζ : ℝ} (hζ : 0 < ζ) :
    ∫ r : ℝ in Ioi 0, r ^ n * Real.exp (-(2 * ζ * r)) =
      n.factorial / (2 * ζ) ^ (n + 1) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi
    (show 0 < (n : ℝ) + 1 by positivity) (show 0 < 2 * ζ by positivity)
  rw [add_sub_cancel_right, Real.Gamma_nat_eq_factorial,
    ← Nat.cast_add_one, Real.rpow_natCast] at h
  simpa only [Real.rpow_natCast, one_div, one_mul, mul_one, inv_pow,
    div_eq_mul_inv, mul_comm] using h

/-- Normalized real representative of the hydrogenic 1s trial family. -/
def orbital (ζ : ℝ) (x : Space) : ℝ :=
  Real.sqrt (ζ ^ 3 / Real.pi) * Real.exp (-ζ * ‖x‖)

private theorem radial_integral (f : ℝ → ℝ) :
    (∫ x : Space, f ‖x‖) = 4 * Real.pi * ∫ r : ℝ in Ioi 0, r ^ 2 * f r := by
  rw [integral_fun_norm_addHaar volume f]
  norm_num [Measure.real, EuclideanSpace.volume_ball_fin_three,
    ENNReal.toReal_ofReal (show 0 ≤ Real.pi * 4 / 3 by positivity), nsmul_eq_mul, smul_eq_mul]
  ring

private theorem orbital_sq {ζ : ℝ} (hζ : 0 < ζ) (x : Space) :
    orbital ζ x ^ 2 = (ζ ^ 3 / Real.pi) * Real.exp (-(2 * ζ * ‖x‖)) := by
  rw [orbital, mul_pow, Real.sq_sqrt (by positivity), sq, ← Real.exp_add]
  congr 2
  ring

/-- The hydrogenic orbital has unit squared norm. -/
theorem orbital_normalized {ζ : ℝ} (hζ : 0 < ζ) :
    ∫ x : Space, orbital ζ x ^ 2 = 1 := by
  simp_rw [orbital_sq hζ]
  rw [integral_const_mul, radial_integral (fun r => Real.exp (-(2 * ζ * r))),
    radial_moment 2 hζ]
  norm_num
  field_simp
  norm_num

/-- The hydrogenic orbital is square-integrable. -/
theorem orbital_memLp {ζ : ℝ} (hζ : 0 < ζ) : MemLp (orbital ζ) 2 volume := by
  apply (memLp_two_iff_integrable_sq (by unfold orbital; fun_prop)).mpr
  exact .of_integral_ne_zero (by rw [orbital_normalized hζ]; norm_num)

private theorem orbital_derivative_norm {ζ : ℝ} (hζ : 0 < ζ) {x : Space} (hx : x ≠ 0) :
    ‖fderiv ℝ (orbital ζ) x‖ = ζ * orbital ζ x := by
  have hn : DifferentiableAt ℝ (fun y : Space => ‖y‖) x :=
    (differentiableAt_id (𝕜 := ℝ)).norm ℝ hx
  have hd := (((hn.hasFDerivAt.const_smul (-ζ)).exp).const_smul (Real.sqrt (ζ ^ 3 / Real.pi)))
  rw [show fderiv ℝ (orbital ζ) x = _ from hd.fderiv]
  simp [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    abs_of_nonneg hζ.le, abs_of_pos (Real.exp_pos _), norm_fderiv_norm hn, orbital]
  ring

/-- Kinetic energy of the hydrogenic trial orbital. -/
theorem orbital_kinetic {ζ : ℝ} (hζ : 0 < ζ) :
    kinetic (orbital ζ) = ζ ^ 2 / 2 := by
  unfold kinetic
  have h : (∫ x, ‖fderiv ℝ (orbital ζ) x‖ ^ 2) = ∫ x, ζ ^ 2 * orbital ζ x ^ 2 := by
    apply integral_congr_ae
    filter_upwards [volume.ae_ne (0 : Space)] with x hx
    rw [orbital_derivative_norm hζ hx, mul_pow]
  rw [h, integral_const_mul, orbital_normalized hζ, mul_one]

/-- Nuclear potential energy of the hydrogenic trial orbital. -/
theorem orbital_potential (Z : ℝ) {ζ : ℝ} (hζ : 0 < ζ) :
    potential Z (orbital ζ) = -Z * ζ := by
  unfold potential
  simp_rw [orbital_sq hζ]
  rw [radial_integral (fun r => -Z / r * (ζ ^ 3 / Real.pi * Real.exp (-(2 * ζ * r))))]
  have h : (∫ r : ℝ in Ioi 0, r ^ 2 *
      (-Z / r * (ζ ^ 3 / Real.pi * Real.exp (-(2 * ζ * r))))) =
      ∫ r : ℝ in Ioi 0, (-Z * (ζ ^ 3 / Real.pi)) * (r ^ 1 * Real.exp (-(2 * ζ * r))) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro r (hr : 0 < r)
    field_simp
  rw [h, integral_const_mul, radial_moment 1 hζ]
  norm_num
  field_simp
  ring

/-- Over all positive exponents, the optimum is attained exactly at ζ = Z.
At that scale the energy equals both minus the kinetic and half the potential. -/
theorem hydrogenic_minimum {Z : ℝ} (hZ : 0 < Z) :
    let E := fun ζ => kinetic (orbital ζ) + potential Z (orbital ζ)
    E Z = -(Z ^ 2) / 2 ∧ E Z = -kinetic (orbital Z) ∧
      E Z = potential Z (orbital Z) / 2 ∧
      IsMinOn E (Ioi 0) Z ∧ (∀ ζ ∈ Ioi (0 : ℝ), E ζ = E Z ↔ ζ = Z) := by
  dsimp only
  have hgap (ζ : ℝ) (hζ : 0 < ζ) :
      kinetic (orbital ζ) + potential Z (orbital ζ) =
        -(Z ^ 2) / 2 + (ζ - Z) ^ 2 / 2 := by
    rw [orbital_kinetic hζ, orbital_potential Z hζ]
    ring
  have he := hgap Z hZ
  simp only [sub_self, zero_pow (by decide : 2 ≠ 0), zero_div, add_zero] at he
  refine ⟨he, by rw [he, orbital_kinetic hZ]; ring,
    by rw [he, orbital_potential Z hZ]; ring, isMinOn_iff.mpr ?_, ?_⟩
  · intro ζ hζ
    rw [he, hgap ζ hζ]
    nlinarith [sq_nonneg (ζ - Z)]
  · intro ζ hζ
    rw [he, hgap ζ hζ]
    constructor
    · intro h
      by_contra hn
      nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hn)]
    · rintro rfl
      ring

end
end FormalChem.QuantumChemistry.VirialTheorem
