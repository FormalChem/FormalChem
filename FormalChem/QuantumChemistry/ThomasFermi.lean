module

public import FormalChem.QuantumChemistry.ThomasFermi.Energy
public import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-!
# Atomic Thomas–Fermi theory

## Physical Scope

Atomic units and a spin degeneracy of two are used. The semiclassical functional
contains the local kinetic energy, the field of a point nucleus and the classical
Coulomb energy. Exchange, correlation, molecular binding and shell structure are
outside its scope. Densities differing on a Lebesgue null set represent the same
state. Variational statements concern finite integrals and positive electron number.
- Quantities use the units and types declared by this module.
- Positivity and regularity hypotheses mark its admissible regime.
- Equations follow the stated coordinates and constitutive conventions.
- Results cover the finite or asymptotic regime in their hypotheses.
- Behavior outside those hypotheses is not inferred by these results.
-/

@[expose] public section

namespace FormalChem.QuantumChemistry.ThomasFermi

noncomputable section

open MeasureTheory Set Filter CoordinateScaling
open VirialTheorem (Space)
open scoped Topology

private theorem kernel_swap {r d : Space → ℝ} (hi : Integrable (pairKernel r d)) :
    Integrable (pairKernel d r) := by
  have eqn : pairKernel d r = pairKernel r d ∘ Prod.swap := by
    funext p
    simp [pairKernel, norm_sub_rev, mul_comm]
  rw [eqn]
  exact hi.swap

private theorem kernel_integral (r d : Space → ℝ) (hi : Integrable (pairKernel r d)) :
    (∫ p, pairKernel r d p) = ∫ x, r x * field d x := by
  rw [Measure.volume_eq_prod, integral_prod _ hi]
  apply integral_congr_ae
  exact .of_forall fun x => by simp only [field, ← integral_const_mul, pairKernel, mul_div_assoc]

private theorem kernel_diag (r : Space → ℝ) (hi : Integrable (pairKernel r r)) :
    hartree r = (∫ p, pairKernel r r p) / 2 := by
  rw [Measure.volume_eq_prod, integral_prod _ hi]
  rfl

private theorem kernel_symmetric (r d : Space → ℝ) :
    (∫ p, pairKernel r d p) = ∫ p, pairKernel d r p := by
  rw [Measure.volume_eq_prod, ← integral_prod_swap (pairKernel r d)]
  apply integral_congr_ae
  exact .of_forall fun p => by simp [pairKernel, mul_comm, norm_sub_rev]

/-- Polarization, including the cross term that gives the Hartree potential. -/
theorem hartree_line (r d : Space → ℝ) (t : ℝ) (hr : Integrable (pairKernel r r))
    (hc : Integrable (pairKernel r d)) (hd : Integrable (pairKernel d d)) :
    hartree (line r d t) = hartree r + t * (∫ x, d x * field r x) + t ^ 2 * hartree d := by
  let k := fun p => pairKernel r r p + t * pairKernel r d p + t * pairKernel d r p +
    t ^ 2 * pairKernel d d p
  have he : pairKernel (line r d t) (line r d t) = k := by
    funext p
    dsimp [k, pairKernel, line]
    ring
  have hc' := kernel_swap hc
  have hi := ((hr.add (hc.const_mul t)).add (hc'.const_mul t)).add (hd.const_mul (t ^ 2))
  rw [kernel_diag _ (he ▸ hi), he, kernel_diag _ hr, kernel_diag _ hd,
    ← kernel_integral d r hc']
  dsimp [k]
  have sum₁ : Integrable (fun p => pairKernel r r p + t * pairKernel r d p) :=
    hr.add (hc.const_mul t)
  have sum₂ : Integrable (fun p => pairKernel r r p + t * pairKernel r d p +
    t * pairKernel d r p) :=
    sum₁.add (hc'.const_mul t)
  rw [integral_add sum₂ (hd.const_mul _),
    integral_add sum₁ (hc'.const_mul t), integral_add hr (hc.const_mul t)]
  simp only [integral_const_mul, kernel_symmetric r d]
  ring

private theorem nuclear_line (Z : ℝ) (r d : Space → ℝ) (t : ℝ)
    (hr : Integrable (fun x => (-Z / ‖x‖) * r x))
    (hd : Integrable (fun x => (-Z / ‖x‖) * d x)) :
    nuclear Z (line r d t) = nuclear Z r + t * nuclear Z d := by
  unfold nuclear external line
  simp_rw [mul_add, mul_left_comm (-Z / _) t]
  rw [integral_add hr (hd.const_mul t), integral_const_mul]

/-- Finite absolute Coulomb integrals for a line of trial densities. -/
structure CoulombLine (Z : ℝ) (r d : Space → ℝ) : Prop where
  /-- Integrability of the reference Coulomb kernel. -/
  self : Integrable (pairKernel r r)
  /-- Integrability of the mixed Coulomb kernel. -/
  cross : Integrable (pairKernel r d)
  /-- Integrability of the variation self-interaction. -/
  direction : Integrable (pairKernel d d)
  /-- Integrable nuclear attraction for the reference density. -/
  nuclearBase : Integrable (fun x => (-Z / ‖x‖) * r x)
  /-- Integrable nuclear attraction for the variation. -/
  nuclearDirection : Integrable (fun x => (-Z / ‖x‖) * d x)

private theorem potential_line {Z : ℝ} {r d : Space → ℝ} (h : CoulombLine Z r d) (t : ℝ) :
    potential Z (line r d t) = potential Z r + t * ((∫ x, d x * field r x) + nuclear Z d)
      + t ^ 2 * hartree d := by
  rw [potential, hartree_line _ _ _ h.self h.cross h.direction,
    nuclear_line _ _ _ _ h.nuclearBase h.nuclearDirection, potential]
  ring

/-- Two translated Gaussians integrate to a Gaussian of the separation. -/
private theorem gaussian_overlap {b : ℝ} (hb : 0 < b) (x y : Space) :
    (∫ u, gaussian (2*b) (u-x) * gaussian (2*b) (u-y)) =
      (Real.pi / (4*b)) ^ (3/2 : ℝ) * gaussian b (x-y) := by
  let m := (1/2 : ℝ) • (x+y)
  have ep (u) : gaussian (2*b) (u-x) * gaussian (2*b) (u-y) =
      gaussian (4*b) (u-m) * gaussian b (x-y) := by
    simp only [gaussian, ← Real.exp_add, m, norm_sub_sq_real, real_inner_smul_right,
      inner_add_right, norm_smul, Real.norm_eq_abs]
    norm_num
    ring_nf
    rw [norm_add_sq_real]
    ring
  simp_rw [ep]
  rw [integral_mul_const, integral_sub_right_eq_self (gaussian (4*b)),
    gaussian_mass (by positivity)]

private theorem gaussian_quadratic_nonneg {d : Space → ℝ} (hd : Integrable d) {b : ℝ}
    (hb : 0 < b) :
    0 ≤ ∫ p : Space × Space, d p.1 * d p.2 * gaussian b (p.1 - p.2) := by
  let c := (Real.pi / (4*b)) ^ (3/2 : ℝ)
  have hc : 0 < c := Real.rpow_pos_of_pos (by positivity) _
  let f := fun (p : Space × Space) (u : Space) =>
    (d p.1 * d p.2) * (gaussian (2*b) (u-p.1) * gaussian (2*b) (u-p.2))
  have pos (v) : 0 < gaussian (2*b) v := Real.exp_pos _
  have hsec (p : Space × Space) : Integrable (fun u => f p u) :=
    (show Integrable (fun u => gaussian (2*b) (u-p.1) * gaussian (2*b) (u-p.2)) from
      .of_integral_ne_zero ((gaussian_overlap hb _ _).trans_ne
        (mul_pos hc (Real.exp_pos _)).ne')).const_mul _
  have normInt (p : Space × Space) : (∫ u, ‖f p u‖) =
      |d p.1 * d p.2| * (c * gaussian b (p.1 - p.2)) := by
    simp only [f, Real.norm_eq_abs, abs_mul, abs_of_pos (pos _), integral_const_mul,
      gaussian_overlap hb, c]
  have meas : AEMeasurable (fun p : Space × Space => d p.1 * d p.2) volume :=
    hd.aemeasurable.comp_fst.mul hd.aemeasurable.comp_snd
  have mf : AEMeasurable (Function.uncurry f) (volume.prod volume) := by
    apply meas.comp_fst.mul
    dsimp [gaussian]
    fun_prop
  have hi : Integrable (Function.uncurry f) (volume.prod volume) := by
    refine (integrable_prod_iff mf.aestronglyMeasurable).mpr ⟨.of_forall hsec, ?_⟩
    change Integrable (fun p => ∫ u, ‖f p u‖)
    simp_rw [normInt]
    apply ((hd.mul_prod hd).abs.mul_const c).mono' (meas.abs.mul (by
      dsimp [gaussian]; fun_prop)).aestronglyMeasurable
    apply Eventually.of_forall
    intro p
    change ‖|d p.1 * d p.2| * (c * gaussian b (p.1-p.2))‖ ≤ |d p.1 * d p.2| * c
    have hg : 0 < gaussian b (p.1-p.2) := Real.exp_pos _
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (mul_nonneg hc.le hg.le))]
    have h : gaussian b (p.1-p.2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖p.1-p.2‖])
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hc.le h) (abs_nonneg _)
  have sq (u : Space) : (∫ p : Space × Space, f p u) =
      (∫ x, d x * gaussian (2*b) (u-x)) ^ 2 := by
    let q := fun x => d x * gaussian (2*b) (u-x)
    have eqn (p : Space × Space) : f p u = q p.1 * q p.2 := by dsimp [f,q]; ring
    simp_rw [eqn]
    rw [Measure.volume_eq_prod, integral_prod_mul, pow_two]
  have n : 0 ≤ ∫ p : Space × Space, ∫ u, f p u := by
    rw [integral_integral_swap hi]
    exact integral_nonneg fun u => (sq u).symm ▸ sq_nonneg _
  have eval (p : Space × Space) : (∫ u, f p u) = c * (d p.1 * d p.2 * gaussian b (p.1-p.2)) := by
    simp only [f, integral_const_mul, gaussian_overlap hb, c]
    ring
  simp_rw [eval] at n
  rw [integral_const_mul] at n
  exact nonneg_of_mul_nonneg_right n hc

/-- The Coulomb kernel is a positive superposition of positive Gaussian forms.
Absolute Coulomb integrability justifies the interchange even for signed d. -/
theorem hartree_nonneg {d : Space → ℝ} (hd : Integrable d) (hk : Integrable (pairKernel d d)) :
    0 ≤ hartree d := by
  let f := fun (p : Space × Space) (t : ℝ) => d p.1 * d p.2 * gaussian (t^2) (p.1-p.2)
  let c := Real.sqrt Real.pi
  have hc : 0 < c := Real.sqrt_pos.mpr Real.pi_pos
  have radial (z : Space) : (∫ t : ℝ, gaussian (t^2) z) = c / ‖z‖ := by
    have ep (t : ℝ) : gaussian (t^2) z = Real.exp (-‖z‖^2 * t^2) := by
      unfold gaussian
      congr 1
      ring
    simp_rw [ep]
    rw [integral_gaussian, Real.sqrt_div Real.pi_pos.le, Real.sqrt_sq (norm_nonneg _)]
  have eval (p : Space × Space) : (∫ t, f p t) = c * pairKernel d d p := by
    simp only [f, integral_const_mul, radial, pairKernel]
    ring
  have off : ∀ᵐ p : Space × Space ∂volume, p.1 ≠ p.2 := by
    rw [Measure.volume_eq_prod, Measure.ae_prod_iff_ae_ae (p :=
      fun p : Space × Space => p.1 ≠ p.2) (by measurability)]
    exact .of_forall fun x => (volume.ae_ne x).mono fun _ h => h.symm
  have md : AEMeasurable (fun p : Space × Space => d p.1 * d p.2) volume :=
    hd.aemeasurable.comp_fst.mul hd.aemeasurable.comp_snd
  have mf : AEMeasurable (Function.uncurry f) (volume.prod volume) := by
    apply md.comp_fst.mul
    dsimp [gaussian]
    fun_prop
  have hi : Integrable (Function.uncurry f) (volume.prod volume) := by
    apply (integrable_prod_iff mf.aestronglyMeasurable).mpr
    change (∀ᵐ p ∂volume, Integrable (f p)) ∧ Integrable (fun p => ∫ t, ‖f p t‖)
    constructor
    · filter_upwards [off] with p hp
      have hn : 0 < ‖p.1 - p.2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hp)
      have ig : Integrable (fun t : ℝ => gaussian (t^2) (p.1-p.2)) :=
        .of_integral_ne_zero ((radial _).trans_ne (div_pos hc hn).ne')
      exact ig.const_mul (d p.1 * d p.2)
    · convert! hk.abs.const_mul c using 1
      funext p
      change (∫ t, ‖f p t‖) = c * |pairKernel d d p|
      simp only [f, Real.norm_eq_abs, abs_mul,
        abs_of_pos (show 0 < gaussian (_^2) (p.1-p.2) from Real.exp_pos _),
        integral_const_mul, radial, pairKernel, abs_div,
        abs_of_nonneg (norm_nonneg _)]
      ring
  have n : 0 ≤ ∫ p : Space × Space, ∫ t : ℝ, f p t := by
    rw [integral_integral_swap hi]
    exact integral_nonneg_of_ae ((volume.ae_ne (0:ℝ)).mono fun t ht =>
      gaussian_quadratic_nonneg hd (sq_pos_of_ne_zero ht))
  simp_rw [eval] at n
  rw [integral_const_mul] at n
  rw [kernel_diag d hk]
  exact div_nonneg (nonneg_of_mul_nonneg_right n hc) (by norm_num)

/-- Strict convexity of the full energy along segments of distinct densities. -/
theorem energy_strictConvex {Z : ℝ} {r s : Space → ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hir : Integrable (fun x => r x ^ (5 / 3 : ℝ)))
    (his : Integrable (fun x => s x ^ (5 / 3 : ℝ)))
    (hne : ¬ r =ᵐ[volume] s) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    (hm : AEStronglyMeasurable (fun x => mix r s a b x ^ (5 / 3 : ℝ)) volume)
    (hc : CoulombLine Z r (s - r)) (hd : Integrable (s - r)) :
    energy Z (mix r s a b) < a * energy Z r + b * energy Z s := by
  have hpos := hartree_nonneg hd hc.direction
  have hkin := kinetic_strictConvex hr hs hir his hne ha hb hab hm
  have hm' : mix r s a b = line r (s - r) b := by
    funext x
    dsimp [mix, line]
    linear_combination r x * hab
  have h1 : line r (s - r) 1 = s := by ext x; simp [line]
  have hp := potential_line hc 1
  rw [h1] at hp
  have hmix := potential_line hc b
  rw [← hm'] at hmix
  have hgap : a * potential Z r + b * potential Z s - potential Z (mix r s a b) =
      a * b * hartree (s - r) := by
    rw [hp, hmix]
    linear_combination (potential Z r - b * hartree (s - r)) * hab
  unfold energy
  linarith [mul_nonneg (mul_nonneg ha.le hb.le) hpos]

/-- Uniqueness in the space of densities modulo equality almost everywhere. -/
theorem minimizer_unique_on {A : Set (Space → ℝ)} {Z N : ℝ} {r s : Space → ℝ}
    (hr : r ∈ A) (nr : ∫ x, r x = N) (ns : ∫ x, s x = N)
    (ir : Integrable r) (is' : Integrable s) (pr : 0 ≤ r) (ps : 0 ≤ s)
    (kr : Integrable (fun x => r x ^ (5 / 3 : ℝ)))
    (ks : Integrable (fun x => s x ^ (5 / 3 : ℝ)))
    (mid : mix r s (1 / 2) (1 / 2) ∈ A)
    (hc : CoulombLine Z r (s - r))
    (mr : IsMinOn (energy Z) {u ∈ A | ∫ x, u x = N} r)
    (ms : IsMinOn (energy Z) {u ∈ A | ∫ x, u x = N} s) : r =ᵐ[volume] s := by
  by_contra h
  have hmeas : AEStronglyMeasurable (mix r s (1/2) (1/2)) volume :=
    ((ir.const_mul (1/2 : ℝ)).add (is'.const_mul (1/2 : ℝ))).aestronglyMeasurable
  have hpow := (hmeas.aemeasurable.pow_const (5/3 : ℝ)).aestronglyMeasurable
  have hlt := energy_strictConvex pr ps kr ks h (by norm_num : (0:ℝ)<1/2)
    (by norm_num : (0:ℝ)<1/2) (by norm_num) hpow hc (is'.sub ir)
  have nm : (∫ x, mix r s (1/2) (1/2) x) = N := by
    unfold mix
    rw [integral_add (ir.const_mul _) (is'.const_mul _), integral_const_mul, integral_const_mul,
      nr, ns]
    ring
  linarith [isMinOn_iff.mp mr _ ⟨mid, nm⟩,
    isMinOn_iff.mp ms _ ⟨hr, nr⟩]

/-- Absolute integrability for differentiation along a signed perturbation.
The mixed power majorizes the local kinetic derivative for |t| < 1. -/
structure RegularLine (Z : ℝ) (r d : Space → ℝ) : Prop extends CoulombLine Z r d where
  /-- Measurability of the reference density. -/
  baseMeas : AEStronglyMeasurable r volume
  /-- Measurability of the variation. -/
  dirMeas : AEStronglyMeasurable d volume
  /-- Integrable kinetic energy density. -/
  power : Integrable (fun x => r x ^ (5/3 : ℝ))
  /-- Integrable bound for the kinetic variation. -/
  majorant : Integrable (fun x => (|r x| + |d x|) ^ (2/3 : ℝ) * |d x|)

private theorem variation_integral {Z : ℝ} {r d : Space → ℝ} (h : RegularLine Z r d) :
    Integrable (fun x => marginal Z r x * d x) ∧
    HasDerivAt (fun t => energy Z (line r d t)) (∫ x, marginal Z r x * d x) 0 := by
  let F := fun t x => line r d t x ^ (5/3 : ℝ)
  let G := fun t x => (5/3 : ℝ) * line r d t x ^ (2/3 : ℝ) * d x
  have hm (t : ℝ) : AEStronglyMeasurable (line r d t) volume :=
    h.baseMeas.add (h.dirMeas.const_mul t)
  have hG (t : ℝ) : AEStronglyMeasurable (G t) volume :=
    (((hm t).aemeasurable.pow_const (2/3 : ℝ)).aestronglyMeasurable.const_mul _).mul h.dirMeas
  have hd (x : Space) (t : ℝ) : HasDerivAt (fun b => F b x) (G t x) t := by
    have hl := ((hasDerivAt_id t).mul_const (d x)).const_add (r x)
    convert! hl.rpow_const (Or.inr (by norm_num : 1 ≤ (5/3 : ℝ))) using 1
    dsimp [G, line]
    norm_num
    ring
  have hb (x : Space) (t : ℝ) (ht : t ∈ Ioo (-1 : ℝ) 1) :
      ‖G t x‖ ≤ (5/3 : ℝ) * ((|r x| + |d x|) ^ (2/3 : ℝ) * |d x|) := by
    have hlin : |line r d t x| ≤ |r x| + |d x| := by
      refine (abs_add_le ..).trans (add_le_add_right ?_ _)
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr ⟨ht.1.le, ht.2.le⟩)
    have hp := (Real.abs_rpow_le_abs_rpow (line r d t x) (2/3 : ℝ)).trans
      (Real.rpow_le_rpow (abs_nonneg _) hlin (by norm_num))
    simp only [G, Real.norm_eq_abs, abs_mul, abs_of_pos (show (0:ℝ)<5/3 by norm_num)]
    rw [← mul_assoc]
    gcongr
  obtain ⟨hi, hk⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := G) (Ioo_mem_nhds (by norm_num : (-1:ℝ)<0) (by norm_num : (0:ℝ)<1))
    (.of_forall fun t => ((hm t).aemeasurable.pow_const _).aestronglyMeasurable)
    (by simpa [F, line] using h.power) (hG 0) (.of_forall hb)
    (h.majorant.const_mul (5/3 : ℝ)) (.of_forall fun x t _ => hd x t)
  let v := (∫ x, d x * field r x) + nuclear Z d
  have hv := (((hasDerivAt_id (0:ℝ)).mul_const v).const_add (potential Z r)).add
    (((hasDerivAt_id (0:ℝ)).pow 2).mul_const (hartree d))
  have he := (hk.const_mul kineticCoefficient).add hv
  have hc : Integrable (fun x => d x * field r x) := by
    have hf := (kernel_swap h.cross).integral_prod_left
    convert! hf using 1
    funext x
    simp [pairKernel, field, ← integral_const_mul, mul_div_assoc]
  have hi' : Integrable (fun x => kineticCoefficient * G 0 x) := hi.const_mul _
  have ep (x : Space) : marginal Z r x * d x =
      kineticCoefficient * G 0 x + (d x * field r x + (-Z / ‖x‖) * d x) := by
    simp only [marginal, effective, G, line, zero_mul, add_zero]
    ring
  constructor
  · simp_rw [ep]
    exact hi'.add (hc.add h.nuclearDirection)
  have ht : (∫ x, marginal Z r x * d x) = kineticCoefficient * (∫ x, G 0 x) + v := by
    simp_rw [ep]
    rw [integral_add hi' (show Integrable (fun x => d x * field r x + (-Z / ‖x‖) * d x) from
      hc.add h.nuclearDirection), integral_add hc h.nuclearDirection, integral_const_mul]
    rfl
  rw [ht]
  have curve (t : ℝ) : energy Z (line r d t) = kinetic (line r d t) +
      ((potential Z r + t * v) + t ^ 2 * hartree d) := by
    rw [energy, potential_line h.toCoulombLine]
  apply HasDerivAt.congr_of_eventuallyEq _ (.of_forall curve)
  convert! he using 1
  simp

/-- First variation of the atomic energy along a density direction. -/
theorem firstVariation {Z : ℝ} {r d : Space → ℝ} (h : RegularLine Z r d) :
    HasDerivAt (fun t => energy Z (line r d t)) (∫ x, marginal Z r x * d x) 0 :=
  (variation_integral h).2

/-- At a minimum only the right-hand variation must be feasible on the vacuum. -/
theorem variational_inequality {Z : ℝ} {r d : Space → ℝ} (h : RegularLine Z r d)
    (hm : ∀ᶠ t in 𝓝[>] (0 : ℝ), energy Z r ≤ energy Z (line r d t)) :
    0 ≤ ∫ x, marginal Z r x * d x := by
  have hd := (hasDerivAt_iff_tendsto_slope_left_right.mp (firstVariation h)).2
  apply ge_of_tendsto hd
  filter_upwards [hm, self_mem_nhdsWithin] with t ht hpos
  have e0 : line r d 0 = r := by ext x; simp [line]
  simpa [slope_def_field, e0] using div_nonneg (sub_nonneg.mpr ht) (le_of_lt hpos : 0 ≤ t)

/-- Euler–Lagrange relation for a stationary density. -/
theorem eulerLagrange {Z N : ℝ} {r : Space → ℝ} (hN : 0 < N) (hr : 0 ≤ r)
    (ir : Integrable r) (mass : (∫ x, r x) = N)
    (weighted : Integrable (fun x => marginal Z r x * r x))
    (localInt : ∀ s, MeasurableSet s → volume s < ⊤ → IntegrableOn (marginal Z r) s)
    (A : Set (Space → ℝ))
    (regular : ∀ s, MeasurableSet s → volume s < ⊤ → RegularLine Z r (transfer r N s))
    (domain : ∀ s, MeasurableSet s → volume s < ⊤ →
      ∀ᶠ t in 𝓝[>] (0 : ℝ), line r (transfer r N s) t ∈ A)
    (minimum : IsMinOn (energy Z) {u ∈ A | 0 ≤ u ∧ (∫ x, u x) = N} r) :
    ∃ μ : ℝ, ∀ᵐ x ∂volume, (0 < r x → marginal Z r x = μ) ∧
      (r x = 0 → μ ≤ effective Z r x) := by
  classical
  let g := marginal Z r
  let μ := (∫ x, g x * r x) / N
  have hl : ∀ᵐ x ∂volume, 0 ≤ g x - μ := by
    apply ae_nonneg_of_forall_setIntegral_nonneg_of_sigmaFinite
    · exact fun s hs hf => (localInt s hs hf).sub (integrableOn_const hf.ne)
    intro s hs hf
    let c := volume.real s / N
    let i := s.indicator (fun _ => (1 : ℝ))
    have hi : Integrable i := (integrableOn_const hf.ne).integrable_indicator hs
    have hi0 (x) : 0 ≤ i x := indicator_nonneg (fun _ _ => zero_le_one) x
    have hi1 : (∫ x, i x) = volume.real s := integral_indicator_one hs
    have hid : Integrable (transfer r N s) := hi.sub (ir.const_mul c)
    have hmass : (∫ x, transfer r N s x) = 0 := by
      unfold transfer
      rw [integral_sub hi (ir.const_mul c), integral_const_mul, hi1, mass]
      dsimp [c]
      field_simp
      ring
    have hv := variational_inequality (regular s hs hf) (by
      have near : ∀ᶠ t in 𝓝[>] (0 : ℝ), t * c < 1 :=
        nhdsWithin_le_nhds ((continuousAt_id.mul_const c).eventually_lt
          (g := fun _ : ℝ => (1 : ℝ)) continuousAt_const (by simp))
      filter_upwards [domain s hs hf, near, self_mem_nhdsWithin] with t ht htc hp
      refine isMinOn_iff.mp minimum _ ⟨ht, fun x => ?_, ?_⟩
      · change 0 ≤ r x + t * (i x - c * r x)
        nlinarith [mul_nonneg (sub_nonneg.mpr htc.le) (hr x), mul_nonneg (le_of_lt hp) (hi0 x)]
      · unfold line
        rw [integral_add ir (hid.const_mul t), integral_const_mul, hmass, mul_zero, add_zero, mass])
    have ep (x) : marginal Z r x * transfer r N s x =
        s.indicator g x - c * (g x * r x) := by
      by_cases hx : x ∈ s <;> simp [transfer, g, c, hx] <;> ring
    simp_rw [ep] at hv
    rw [integral_sub ((localInt s hs hf).integrable_indicator hs) (weighted.const_mul c),
      integral_indicator hs, integral_const_mul] at hv
    rw [integral_sub (localInt s hs hf) (integrableOn_const hf.ne), setIntegral_const]
    change 0 ≤ (∫ x in s, g x) - volume.real s * μ
    dsimp [c] at hv
    dsimp [μ]
    convert! hv using 1
    ring
  have zero : (fun x => g x * r x - μ * r x) =ᵐ[volume] 0 := by
    apply (integral_eq_zero_iff_of_nonneg_ae _ (weighted.sub (ir.const_mul μ))).mp
    · simp only [Pi.sub_apply]
      rw [integral_sub weighted (ir.const_mul μ), integral_const_mul, mass]
      dsimp [μ]
      field_simp [hN.ne']
      ring
    · filter_upwards [hl] with x hx
      exact sub_nonneg.mpr (mul_le_mul_of_nonneg_right (sub_nonneg.mp hx) (hr x))
  refine ⟨μ, ?_⟩
  filter_upwards [hl, zero] with x hx hz
  change g x * r x - μ * r x = 0 at hz
  constructor
  · intro hp
    exact mul_right_cancel₀ hp.ne' (sub_eq_zero.mp hz)
  · intro he
    simpa [g, marginal, he, Real.zero_rpow (by norm_num : (2/3 : ℝ) ≠ 0)] using sub_nonneg.mp hx

/-- Equivalence of the variational condition and the density formula. -/
theorem density_formula_iff {r v μ : ℝ} (hr : 0 ≤ r) :
    ((0 < r → (5/3 : ℝ) * kineticCoefficient * r ^ (2/3 : ℝ) + v = μ) ∧
      (r = 0 → μ ≤ v)) ↔
    r = (3 / (5 * kineticCoefficient) * max (μ - v) 0) ^ (3/2 : ℝ) := by
  let c := (5/3 : ℝ) * kineticCoefficient
  have hc : 0 < c := mul_pos (by norm_num) kineticCoefficient_pos
  have invc : 3 / (5 * kineticCoefficient) = c⁻¹ := by dsimp [c]; ring
  rw [invc]
  change ((0 < r → c * r ^ (2/3 : ℝ) + v = μ) ∧ _) ↔ _
  constructor
  · rintro ⟨hs, hz⟩
    rcases hr.eq_or_lt with h | hp
    · rw [← h, max_eq_right (sub_nonpos.mpr (hz h.symm)), mul_zero, Real.zero_rpow (by norm_num)]
    · have he := hs hp
      have hpow := Real.rpow_pos_of_pos hp (2/3 : ℝ)
      rw [max_eq_left (by nlinarith [mul_pos hc hpow]), show μ - v = c * r ^ (2/3 : ℝ) by linarith,
        inv_mul_cancel_left₀ hc.ne', ← Real.rpow_mul hr]
      norm_num
  · intro he
    by_cases h : μ ≤ v
    · rw [max_eq_right (sub_nonpos.mpr h), mul_zero, Real.zero_rpow (by norm_num)] at he
      exact ⟨by intro hp; linarith, fun _ => h⟩
    · have hp : 0 < μ - v := sub_pos.mpr (lt_of_not_ge h)
      rw [max_eq_left hp.le] at he
      have hb := mul_pos (inv_pos.mpr hc) hp
      constructor
      · intro _
        rw [he, ← Real.rpow_mul hb.le]
        norm_num
        field_simp
        ring
      · exact fun hz => False.elim ((he ▸ Real.rpow_pos_of_pos hb (3/2 : ℝ)).ne' hz)

private theorem dilation_finite {r : Space → ℝ} (hr : r ∈ finiteDensities)
    {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    (fun x => c * r (a • x)) ∈ finiteDensities := by
  rcases hr with ⟨hn, hi, hk, hv, hd⟩
  refine ⟨fun x => mul_nonneg hc.le (hn _), (hi.comp_smul ha.ne').const_mul c, ?_, ?_, ?_⟩
  · simpa only [Real.mul_rpow hc.le (hn _)] using
      (hk.comp_smul ha.ne').const_mul (c ^ (5/3 : ℝ))
  · convert! (hv.comp_smul ha.ne').const_mul (c * a) using 1
    funext x
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha]
    field_simp
  · convert! (hd.comp_smul ha.ne').const_mul (c ^ 2 * a) using 1
    · funext p
      change c * r (a • p.1) * (c * r (a • p.2)) / ‖p.1 - p.2‖ =
        c ^ 2 * a * (r (a • p.1) * r (a • p.2) / ‖a • p.1 - a • p.2‖)
      rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos ha]
      field_simp
    · rw [Measure.volume_eq_prod]
      infer_instance

/-- Atomic rescaling preserves the finite-energy density class. -/
theorem atomic_mem_finiteDensities {Z : ℝ} (hZ : 0 < Z) {r : Space → ℝ}
    (hr : r ∈ finiteDensities) : atomicDensity Z r ∈ finiteDensities := by
  let a := Z ^ (1/3 : ℝ)
  have ha : 0 < a := Real.rpow_pos_of_pos hZ _
  change (fun x => Z * (a ^ 3 * r (a • x))) ∈ finiteDensities
  simpa only [mul_assoc] using dilation_finite hr ha (mul_pos hZ (pow_pos ha 3))

private theorem atomic_scaling_of_bounds {Z N : ℝ} (hZ : 0 < Z)
    (hne : {r ∈ finiteDensities | ∫ x, r x = N/Z}.Nonempty)
    (hb : BddBelow (energy 1 '' {r ∈ finiteDensities | ∫ x, r x = N/Z})) :
    groundEnergy finiteDensities Z N = Z ^ (7/3 : ℝ) * groundEnergy finiteDensities 1 (N/Z) :=
  atomic_groundEnergy finiteDensities (fun _ h => h.1)
    (fun _ hz _ hr => atomic_mem_finiteDensities hz hr) hZ hne hb

private def singularWeight : Space → ℝ :=
  (Metric.ball 0 1).indicator (fun x => ‖x‖ ^ (-(5/2) : ℝ))

private theorem singularWeight_integrable : Integrable singularWeight := by
  unfold singularWeight
  apply IntegrableOn.integrable_indicator _ Metric.isOpen_ball.measurableSet
  apply integrableOn_ball_of_norm_le_rpow (C := 1) (α := 5/2) (by simp) (by norm_num)
  · exact .of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg x) _), one_mul]
  · exact (measurable_norm.pow_const _).aestronglyMeasurable

private theorem coulomb_majorize {u : ℝ} (hu : 0 ≤ u) (z : Space) :
    u / ‖z‖ ≤ u ^ (5/3 : ℝ) / (5/3) + u + singularWeight z := by
  by_cases hz : z ∈ Metric.ball (0 : Space) 1
  · have hy := Real.young_inequality_of_nonneg hu (inv_nonneg.mpr (norm_nonneg z))
      (show (5/3 : ℝ).HolderConjugate (5/2) by rw [Real.holderConjugate_iff]; norm_num)
    rw [Real.inv_rpow (norm_nonneg z), ← Real.rpow_neg (norm_nonneg z)] at hy
    rw [div_eq_mul_inv]
    simp only [singularWeight, indicator_of_mem hz]
    exact hy.trans (add_le_add (le_add_of_nonneg_right hu)
      (div_le_self (Real.rpow_nonneg (norm_nonneg z) _) (by norm_num)))
  · have hn : 1 ≤ ‖z‖ := le_of_not_gt fun h => hz (mem_ball_zero_iff.mpr h)
    simp only [singularWeight, indicator_of_notMem hz, add_zero]
    exact (div_le_self hu hn).trans (le_add_of_nonneg_left (by positivity))

private theorem unit_boundedBelow (N : ℝ) :
    BddBelow (energy 1 '' {r ∈ finiteDensities | ∫ x, r x = N}) := by
  let w := singularWeight
  have iw : Integrable w := singularWeight_integrable
  have hC : 3/5 ≤ kineticCoefficient := by
    have h := Real.rpow_le_rpow (show 0 ≤ (2 : ℝ)^3 by positivity)
      (show (2:ℝ)^3 ≤ 3 * Real.pi^2 by nlinarith [Real.pi_gt_three]) (by norm_num : 0 ≤ (2/3 : ℝ))
    rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2)] at h
    norm_num at h
    unfold kineticCoefficient
    linarith
  refine ⟨-N - ∫ x, w x, ?_⟩
  rintro _ ⟨r, ⟨⟨hr, ir, ik, iv, ih⟩, hn⟩, rfl⟩
  have pointwise (x : Space) : r x / ‖x‖ ≤
      kineticCoefficient * r x ^ (5/3 : ℝ) + r x + w x := by
    have hp := Real.rpow_nonneg (hr x) (5/3 : ℝ)
    exact (coulomb_majorize (hr x) x).trans (by
      have hk' : r x ^ (5/3 : ℝ) / (5/3) ≤ kineticCoefficient * r x ^ (5/3 : ℝ) := by
        convert! mul_le_mul_of_nonneg_right hC hp using 1
        ring
      gcongr)
  have hsum : Integrable (fun x => kineticCoefficient * r x ^ (5/3 : ℝ) + r x) :=
    (ik.const_mul _).add ir
  have bound := integral_mono iv (hsum.add iw) pointwise
  simp only [Pi.add_apply] at bound
  rw [integral_add hsum iw, integral_add (ik.const_mul _) ir, integral_const_mul, hn] at bound
  have nuclearOne : nuclear 1 r = -(∫ x, r x / ‖x‖) := by
    simp only [nuclear, external, ← integral_neg]
    congr 1
    funext x
    ring
  unfold energy potential kinetic thomasFermi
  rw [nuclearOne]
  linarith [hartree_nonneg ir ih]

/-- Exact atomic ground-state scaling for every positive charge and particle
number. The proof uses a finite Gaussian trial and a uniform lower bound. -/
theorem atomic_scaling {Z N : ℝ} (hZ : 0 < Z) (hN : 0 < N) :
    groundEnergy finiteDensities Z N = Z ^ (7/3 : ℝ) * groundEnergy finiteDensities 1 (N/Z) := by
  apply atomic_scaling_of_bounds hZ _ (unit_boundedBelow _)
  let m := (Real.pi / 1) ^ (3/2 : ℝ)
  have hm : 0 < m := Real.rpow_pos_of_pos (by positivity) _
  let z := (N/Z)/m
  have hz : 0 < z := div_pos (div_pos hN hZ) hm
  refine ⟨atomicDensity z (gaussian 1), atomic_mem_finiteDensities hz gaussian_mem_finiteDensities,
    ?_⟩
  rw [atomic_mass hz, gaussian_mass one_pos]
  exact div_mul_cancel₀ _ hm.ne'

/-- Signed variations belong to the same L¹ and L^(5/3) spaces as the density. -/
private structure Profile (r : Space → ℝ) : Prop where
  mass : Integrable r
  lp : MemLp r (5/3) volume

private theorem profile_of_finite {r : Space → ℝ} (hr : r ∈ finiteDensities) : Profile r := by
  refine ⟨hr.2.1, (integrable_norm_rpow_iff hr.2.1.aestronglyMeasurable (by norm_num)
    (by norm_num [ENNReal.div_eq_top_iff])).mp ?_⟩
  simpa [Real.norm_eq_abs, abs_of_nonneg (hr.1 _), ENNReal.toReal_div] using hr.2.2.1

private theorem absPower {r : Space → ℝ} (h : Profile r) :
    Integrable (fun x => |r x| ^ (5/3 : ℝ)) := by
  simpa [Real.norm_eq_abs, ENNReal.toReal_div] using
    h.lp.integrable_norm_rpow (by norm_num) (by norm_num [ENNReal.div_eq_top_iff])

private theorem radius_estimate {r : Space → ℝ} (h : Profile r) :
    ∃ C : ℝ, ∀ x : Space, Integrable (fun y => |r y| / ‖x-y‖) ∧ (∫ y, |r y| / ‖x-y‖) ≤ C := by
  let q := fun y => |r y| ^ (5/3 : ℝ) / (5/3) + |r y|
  have iq : Integrable q := ((absPower h).div_const _).add h.mass.abs
  refine ⟨(∫ y, q y) + ∫ z, singularWeight z, fun x => ?_⟩
  have ib : Integrable (fun y => q y + singularWeight (x-y)) :=
    iq.add (singularWeight_integrable.comp_sub_left x)
  have bd (y : Space) : |r y| / ‖x-y‖ ≤ q y + singularWeight (x-y) :=
    coulomb_majorize (abs_nonneg _) _
  have meas : AEMeasurable (fun y => |r y| / ‖x-y‖) volume :=
    h.mass.aemeasurable.abs.div (by fun_prop)
  have i : Integrable (fun y => |r y| / ‖x-y‖) := ib.mono' meas.aestronglyMeasurable
    (.of_forall fun y => by
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (abs_nonneg _) (norm_nonneg _))]
      exact bd y)
  refine ⟨i, (integral_mono i ib bd).trans_eq ?_⟩
  rw [integral_add iq (singularWeight_integrable.comp_sub_left x),
    integral_sub_left_eq_self singularWeight volume x]

private theorem profile_pair {r s : Space → ℝ} (hr : Profile r) (hs : Profile s) :
    Integrable (pairKernel r s) := by
  obtain ⟨C, bound⟩ := radius_estimate hs
  have meas : AEMeasurable (pairKernel r s) (volume.prod volume) :=
    (hr.mass.aemeasurable.comp_fst.mul hs.mass.aemeasurable.comp_snd).div (by fun_prop)
  rw [Measure.volume_eq_prod]
  apply (integrable_prod_iff meas.aestronglyMeasurable).mpr
  have eqn (x y : Space) : ‖pairKernel r s (x,y)‖ = |r x| * (|s y| / ‖x-y‖) := by
    simp [pairKernel, Real.norm_eq_abs, mul_div_assoc]
  constructor
  · refine .of_forall fun x => ((bound x).1.const_mul |r x|).mono'
      ((hs.mass.aemeasurable.const_mul (r x)).div (by fun_prop)).aestronglyMeasurable ?_
    exact .of_forall fun y => (eqn x y).le
  · simp_rw [eqn, integral_const_mul]
    apply (hr.mass.abs.mul_const C).mono'
    · exact meas.aestronglyMeasurable.norm.integral_prod_right'.congr
        (.of_forall fun x => by simp_rw [eqn, integral_const_mul])
    · exact .of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (integral_nonneg
          fun y => div_nonneg (abs_nonneg (s y)) (norm_nonneg (x-y))))]
        exact mul_le_mul_of_nonneg_left (bound x).2 (abs_nonneg _)

private theorem profile_nuclear {r : Space → ℝ} (hr : Profile r) (Z : ℝ) :
    Integrable (fun x => (-Z / ‖x‖) * r x) := by
  obtain ⟨_, bound⟩ := radius_estimate hr
  have hi := (bound 0).1.const_mul |Z|
  apply hi.mono' (((hr.mass.aemeasurable.mul (g := fun x => -Z / ‖x‖) (by fun_prop)).congr
    (.of_forall fun _ => mul_comm ..)).aestronglyMeasurable)
  apply Eventually.of_forall
  intro x
  change ‖(-Z / ‖x‖) * r x‖ ≤ |Z| * (|r x| / ‖0-x‖)
  rw [Real.norm_eq_abs, abs_mul, abs_div, abs_neg, abs_of_nonneg (norm_nonneg _),
    zero_sub, norm_neg]
  exact le_of_eq (by ring)

private theorem profile_finite {r : Space → ℝ} (hr : Profile r) (hn : 0 ≤ r) :
    r ∈ finiteDensities := by
  refine ⟨hn, hr.mass, ?_, ?_, profile_pair hr hr⟩
  · simpa only [abs_of_nonneg (hn _)] using absPower hr
  · obtain ⟨_, bound⟩ := radius_estimate hr
    simpa only [zero_sub, norm_neg, abs_of_nonneg (hn _)] using (bound 0).1

private theorem profile_majorant {r d : Space → ℝ} (hr : Profile r) (hd : Profile d) :
    Integrable (fun x => (|r x| + |d x|) ^ (2/3 : ℝ) * |d x|) := by
  let q := fun x => |r x| + |d x|
  have hq : Profile q := ⟨hr.mass.abs.add hd.mass.abs, hr.lp.norm.add hd.lp.norm⟩
  have pos (x) : 0 ≤ q x := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have im := absPower hq
  simp only [abs_of_nonneg (pos _)] at im
  refine im.mono' (((hr.mass.aemeasurable.abs.add hd.mass.aemeasurable.abs).pow_const
    (2/3 : ℝ)).mul hd.mass.aemeasurable.abs).aestronglyMeasurable ?_
  filter_upwards with x
  change ‖q x ^ (2/3 : ℝ) * |d x|‖ ≤ q x ^ (5/3 : ℝ)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (pos x) _) (abs_nonneg _))]
  calc
    _ ≤ q x ^ (2/3 : ℝ) * q x := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (abs_nonneg _))
      (Real.rpow_nonneg (pos x) _)
    _ = _ := by
      rcases (pos x).eq_or_lt with he | hp
      · rw [← he]; norm_num
      · rw [← Real.rpow_add_one hp.ne']
        norm_num

private theorem profile_regular {Z : ℝ} {r d : Space → ℝ} (pr : Profile r) (pd : Profile d)
    (hn : 0 ≤ r) : RegularLine Z r d where
  self := profile_pair pr pr
  cross := profile_pair pr pd
  direction := profile_pair pd pd
  nuclearBase := profile_nuclear pr Z
  nuclearDirection := profile_nuclear pd Z
  baseMeas := pr.mass.aestronglyMeasurable
  dirMeas := pd.mass.aestronglyMeasurable
  power := (profile_finite pr hn).2.2.1
  majorant := profile_majorant pr pd

private theorem indicator_profile (s : Set Space) (hs : MeasurableSet s) (hf : volume s < ⊤) :
    Profile (s.indicator (fun _ => (1 : ℝ))) :=
  ⟨(integrableOn_const hf.ne).integrable_indicator hs,
    memLp_indicator_const _ hs.nullMeasurableSet _ (.inr hf.ne)⟩

/-- The constrained variational problem on all finite-energy atomic densities.
The same chemical potential governs occupied points and the vacuum. -/
theorem minimizer_equation {Z N : ℝ} {r : Space → ℝ} (hN : 0 < N)
    (hr : r ∈ finiteDensities) (mass : (∫ x, r x) = N)
    (hm : IsMinOn (energy Z) {u ∈ finiteDensities | (∫ x, u x) = N} r) :
    ∃ μ : ℝ, ∀ᵐ x ∂volume, (0 < r x → marginal Z r x = μ) ∧
      (r x = 0 → μ ≤ effective Z r x) ∧
      r x = (3 / (5 * kineticCoefficient) * max (μ - effective Z r x) 0) ^ (3/2 : ℝ) := by
  have pr := profile_of_finite hr
  have pd (s) (hs : MeasurableSet s) (hf : volume s < ⊤) : Profile (transfer r N s) :=
    ⟨(indicator_profile s hs hf).mass.sub (pr.mass.const_mul _),
      (indicator_profile s hs hf).lp.sub (pr.lp.const_mul _)⟩
  have reg {d} (p : Profile d) : RegularLine Z r d := profile_regular pr p hr.1
  have localInt (s) (hs : MeasurableSet s) (hf : volume s < ⊤) : IntegrableOn (marginal Z r) s := by
    rw [← integrable_indicator_iff hs]
    refine (variation_integral (reg (indicator_profile s hs hf))).1.congr (.of_forall fun x => ?_)
    by_cases hx : x ∈ s <;> simp [hx]
  obtain ⟨μ, he⟩ := eulerLagrange hN hr.1 pr.mass mass (variation_integral (reg pr)).1 localInt
    {u | Profile u} (fun s hs hf => reg (pd s hs hf)) (fun s hs hf => .of_forall fun t =>
      ⟨pr.mass.add ((pd s hs hf).mass.const_mul t), pr.lp.add ((pd s hs hf).lp.const_mul t)⟩)
    (isMinOn_iff.mpr fun u hu => isMinOn_iff.mp hm u ⟨profile_finite hu.1 hu.2.1, hu.2.2⟩)
  refine ⟨μ, he.mono fun x hx => ⟨hx.1, hx.2, (density_formula_iff (hr.1 x)).mp hx⟩⟩

/-- Two minimizers with the same finite particle count agree almost everywhere. -/
theorem minimizer_unique {Z N : ℝ} {r s : Space → ℝ}
    (hr : r ∈ finiteDensities) (hs : s ∈ finiteDensities)
    (nr : (∫ x, r x) = N) (ns : (∫ x, s x) = N)
    (mr : IsMinOn (energy Z) {u ∈ finiteDensities | (∫ x, u x) = N} r)
    (ms : IsMinOn (energy Z) {u ∈ finiteDensities | (∫ x, u x) = N} s) : r =ᵐ[volume] s := by
  have pr := profile_of_finite hr
  have ps := profile_of_finite hs
  have pd : Profile (s-r) := ⟨ps.mass.sub pr.mass, ps.lp.sub pr.lp⟩
  have mid : Profile (mix r s (1/2) (1/2)) :=
    ⟨(pr.mass.const_mul _).add (ps.mass.const_mul _), (pr.lp.const_mul _).add (ps.lp.const_mul _)⟩
  exact minimizer_unique_on hr nr ns pr.mass ps.mass hr.1 hs.1 hr.2.2.1 hs.2.2.1
    (profile_finite mid fun x => add_nonneg (mul_nonneg (by norm_num) (hr.1 x))
      (mul_nonneg (by norm_num) (hs.1 x))) (profile_regular pr pd hr.1).toCoulombLine mr ms

/-- Virial identity for a minimizing density. -/
theorem minimizer_virial {Z N : ℝ} {r : Space → ℝ} (hr : r ∈ finiteDensities)
    (nr : (∫ x, r x) = N)
    (hm : IsMinOn (energy Z) {u ∈ finiteDensities | (∫ x, u x) = N} r) :
    2 * kinetic r + potential Z r = 0 ∧ energy Z r = -kinetic r ∧
      energy Z r = potential Z r / 2 ∧ energy Z r ≤ 0 := by
  apply stationary_virial Z hr.1
  apply minimizer_stationary hr.1 _ nr hm
  exact fun a ha => dilation_finite hr ha (pow_pos ha 3)

/-- A zero-mass direction supported on the occupied set has zero first
variation. On the vacuum the constrained minimum supplies the one-sided
inequality instead. -/
theorem occupied_variation {Z N : ℝ} {r d : Space → ℝ} (hN : 0 < N)
    (hr : r ∈ finiteDensities) (mass : (∫ x, r x) = N)
    (hm : IsMinOn (energy Z) {u ∈ finiteDensities | (∫ x, u x) = N} r)
    (hd : Integrable d) (hp : MemLp d (5/3) volume) (zeroMass : (∫ x, d x) = 0)
    (support : ∀ᵐ x ∂volume, r x = 0 → d x = 0) :
    HasDerivAt (fun t => energy Z (line r d t)) 0 0 := by
  obtain ⟨μ, eqn⟩ := minimizer_equation hN hr mass hm
  have h := firstVariation (Z := Z) (profile_regular (profile_of_finite hr) ⟨hd, hp⟩ hr.1)
  have he : (∫ x, marginal Z r x * d x) = ∫ x, μ * d x := by
    apply integral_congr_ae
    filter_upwards [eqn, support] with x hx hs
    rcases (hr.1 x).eq_or_lt with hz | hpos
    · simp [hs hz.symm]
    · rw [hx.1 hpos]
  rwa [he, integral_const_mul, zeroMass, mul_zero] at h

end
end FormalChem.QuantumChemistry.ThomasFermi
