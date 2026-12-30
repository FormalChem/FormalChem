module

public import Chemlib.StatisticalMechanics.TransferMatrix
public import Mathlib.Analysis.SpecialFunctions.Artanh

/-!
# Exact block-spin decimation of the one-dimensional Ising chain

## Physical Scope

The periodic chain has uniform nearest-neighbour coupling, zero external field and
dimensionless coupling `K = βJ`. A block of size `b ≥ 1` retains both endpoints and
sums over its `b - 1` interior spins. The flow and correlation-length statements use
ferromagnetic coupling. The zero-temperature endpoint is represented by `t = 1`
in the compactified coordinate `t = tanh K`. Lengths are measured in the lattice
spacings of the corresponding chain. The thermal exponent uses `u = exp (-2K)`.
- Quantities use the units and types declared by this module.
- Positivity and regularity hypotheses mark its admissible regime.
- Equations follow the stated coordinates and constitutive conventions.
- Results cover the finite or asymptotic regime in their hypotheses.
- Behavior outside those hypotheses is not inferred by these results.
-/

@[expose] public section

namespace FormalChem.StatisticalMechanics.BlockSpinRG

noncomputable section

open Real Matrix Filter
open scoped Topology
open Chemlib.StatisticalMechanics.TransferMatrix

/-- The zero-field transfer matrix in dimensionless units. -/
abbrev transfer (K : ℝ) := Chemlib.StatisticalMechanics.IsingChain.transfer 1 K 0

/-- The effective coupling of a block of size `b`. -/
def blockCoupling (b : ℕ) (K : ℝ) := artanh (tanh K ^ b)

/-- Blocking raises the hyperbolic tangent of the coupling to the block size. -/
theorem tanh_blockCoupling {b : ℕ} (hb : 0 < b) (K : ℝ) :
    tanh (blockCoupling b K) = tanh K ^ b := by
  apply tanh_artanh
  apply abs_lt.mp
  rw [abs_pow]
  exact pow_lt_one₀ (abs_nonneg _) (abs_tanh_lt_one K) hb.ne'

/-- Coupling after a two-site block transformation. -/
theorem blockCoupling_two (K : ℝ) :
    blockCoupling 2 K = 1 / 2 * log (cosh (2*K)) := by
  rw [blockCoupling, artanh_eq_half_log ⟨by nlinarith [sq_nonneg (tanh K)],
    (tanh_sq_lt_one K).le⟩, cosh_two_mul]
  congr 2
  rw [div_eq_iff (by linarith [tanh_sq_lt_one K]), tanh_eq_sinh_div_cosh]
  field_simp [(cosh_pos K).ne']
  nlinarith [cosh_sq_sub_sinh_sq K, sq_nonneg (sinh K),
    congrArg (fun x : ℝ => x * (cosh K ^ 2 + sinh K ^ 2)) (cosh_sq_sub_sinh_sq K)]

/-- Normalization obtained by matching the even transfer-matrix eigenvalues. -/
def blockFactor (b : ℕ) (K : ℝ) :=
  (2 * cosh K)^b / (2 * cosh (blockCoupling b K))

private theorem blockFactor_pos (b : ℕ) (K : ℝ) : 0 < blockFactor b K := by
  unfold blockFactor
  positivity

private theorem spectrum_power {b : ℕ} (hb : 0 < b) (K : ℝ) (i : Fin 2) :
    isingSpectrum K i ^ b = blockFactor b K * isingSpectrum (blockCoupling b K) i := by
  have even : (2*cosh K)^b = blockFactor b K * (2*cosh (blockCoupling b K)) := by
    unfold blockFactor
    field_simp
  fin_cases i
  · exact even
  · change (2 * sinh K)^b = blockFactor b K * (2 * sinh (blockCoupling b K))
    have odd (x : ℝ) : 2 * sinh x = (2 * cosh x) * tanh x := by
      rw [tanh_eq_sinh_div_cosh]
      field_simp
    rw [odd K, odd (blockCoupling b K), mul_pow, tanh_blockCoupling hb, even, mul_assoc]

/-- Summing all internal spins preserves the zero-field transfer-matrix family. -/
theorem transfer_power {b : ℕ} (hb : 0 < b) (K : ℝ) :
    transfer K ^ b = blockFactor b K • transfer (blockCoupling b K) := by
  simp only [transfer, ising_resolution, one_mul, ← map_pow, diagonal_pow, ← map_smul,
    ← diagonal_smul]
  congr 2
  funext i
  exact spectrum_power hb K i

/-- Additive normalization per original bond for pair decimation. -/
def bondShift (K : ℝ) := log (blockFactor 2 K) / 2

private theorem exp_shift (K : ℝ) : exp (2 * bondShift K) = blockFactor 2 K := by
  unfold bondShift
  rw [show 2 * (log (blockFactor 2 K) / 2) = log (blockFactor 2 K) by ring,
    exp_log (blockFactor_pos ..)]

/-- Square of the transfer matrix. -/
theorem transfer_square (K : ℝ) :
    transfer K ^ 2 = exp (2 * bondShift K) • transfer (blockCoupling 2 K) := by
  rw [exp_shift]
  exact transfer_power (by decide) K

/-- Entries of the two-bond transfer matrix after summing the middle spin. -/
theorem transfer_square_entries (K : ℝ) :
    transfer K ^ 2 = !![2*cosh (2*K), 2; 2, 2*cosh (2*K)] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [pow_two, Matrix.mul_apply, Fin.sum_univ_two, transfer,
      Chemlib.StatisticalMechanics.IsingChain.transfer,
      Chemlib.StatisticalMechanics.IsingChain.bond, Chemlib.StatisticalMechanics.IsingChain.spin,
        cosh_eq, ← exp_add, two_mul, add_comm]

/-- Sum over the internal spin of a block. -/
theorem sum_middle_spin (K : ℝ) (i j : Fin 2) :
    (∑ s : Fin 2, transfer K i s * transfer K s j) =
      exp (2 * bondShift K) * transfer (blockCoupling 2 K) i j := by
  simpa only [pow_two, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul] using
    congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ => A i j) (transfer_square K)

/-- Upstream `partition T n` counts `n+1` sites. Both rings have positive length. -/
theorem partition_decimation (K : ℝ) (n : ℕ) :
    partition (transfer K) (2*n+1) =
      exp (2*(n+1 : ℝ)*bondShift K) * partition (transfer (blockCoupling 2 K)) n := by
  rw [partition_trace, partition_trace, show 2*n+1+1 = 2*(n+1) by omega,
    pow_mul, transfer_square, smul_pow, trace_smul, smul_eq_mul, ← Real.exp_natCast_mul]
  push_cast
  ring_nf

/-- Recursion of the dimensionless free energy per site, for a ring of length `2(n+1)`. -/
theorem free_energy_decimation (K : ℝ) (n : ℕ) :
    -log (partition (transfer K) (2*n+1)) / (2*(n+1 : ℝ)) =
      -bondShift K + (-log (partition (transfer (blockCoupling 2 K)) n) / (n+1 : ℝ)) / 2 := by
  have hp : 0 < partition (transfer (blockCoupling 2 K)) n :=
    Finset.sum_pos (fun _ _ => Finset.prod_pos fun _ _ => exp_pos _) Finset.univ_nonempty
  rw [partition_decimation, log_mul (exp_pos _).ne' hp.ne', log_exp]
  field_simp
  ring

private theorem tanh_pos_of_pos {K : ℝ} (hK : 0 < K) : 0 < tanh K := by
  rw [tanh_eq_sinh_div_cosh]
  exact div_pos (sinh_pos_iff.mpr hK) (cosh_pos _)

private theorem coupling_pos {K : ℝ} {b : ℕ} (hb : 0 < b) (hK : 0 < K) :
    0 < blockCoupling b K :=
  artanh_pos ⟨pow_pos (tanh_pos_of_pos hK) _, pow_lt_one₀ (tanh_pos_of_pos hK).le
    (tanh_lt_one K) hb.ne'⟩

/-- Blocking decreases a positive coupling. -/
theorem blockCoupling_lt {b : ℕ} (hb : 1 < b) {K : ℝ} (hK : 0 < K) :
    blockCoupling b K < K := by
  calc
    _ < artanh (tanh K) := artanh_lt_artanh (by linarith [pow_pos (tanh_pos_of_pos hK) b])
      (tanh_lt_one K) (pow_lt_self_of_lt_one₀ (tanh_pos_of_pos hK) (tanh_lt_one K) hb)
    _ = K := artanh_tanh _

/-- Zero is the only nonnegative finite fixed point for blocks larger than one. -/
theorem finite_fixed_iff {b : ℕ} (hb : 1 < b) {K : ℝ} (hK : 0 ≤ K) :
    blockCoupling b K = K ↔ K = 0 := by
  constructor
  · intro h
    exact le_antisymm (le_of_not_gt fun hk => (blockCoupling_lt hb hk).ne h) hK
  · rintro rfl
    simp [blockCoupling, zero_pow (by omega : b ≠ 0)]

/-- Iterates in the compact coupling variable. -/
theorem compact_iterate (b n : ℕ) (t : ℝ) :
    (fun x : ℝ => x^b)^[n] t = t^(b^n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', ih, pow_succ, pow_mul]

/-- The compactified map fixes both endpoints and strictly decreases in the interior. -/
theorem compact_flow {b : ℕ} (hb : 1 < b) :
    (0 : ℝ)^b = 0 ∧ (1 : ℝ)^b = 1 ∧ ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      t^b < t ∧ Tendsto (fun n : ℕ => t^(b^n)) atTop (𝓝 0) := by
  refine ⟨zero_pow (by omega), one_pow _, fun t ht => ⟨pow_lt_self_of_lt_one₀ ht.1 ht.2 hb, ?_⟩⟩
  exact (tendsto_pow_atTop_nhds_zero_of_lt_one ht.1.le ht.2).comp
    (tendsto_pow_atTop_atTop_of_one_lt hb)

/-- Coupling after repeated blocking. -/
theorem iterate_coupling {b : ℕ} (hb : 0 < b) (K : ℝ) (n : ℕ) :
    (blockCoupling b)^[n] K = artanh (tanh K ^ (b^n)) := by
  induction n with
  | zero => simp [artanh_tanh]
  | succ n ih =>
    rw [Function.iterate_succ_apply', blockCoupling, ih,
      show tanh (artanh (tanh K ^ (b^n))) = _ from tanh_blockCoupling (pow_pos hb n) K,
      pow_succ, pow_mul]

/-- Successive positive couplings strictly decrease. -/
theorem iterate_strictAnti {b : ℕ} (hb : 1 < b) {K : ℝ} (hK : 0 < K) :
    StrictAnti (fun n : ℕ => (blockCoupling b)^[n] K) := by
  apply strictAnti_nat_of_succ_lt
  intro n
  rw [Function.iterate_succ_apply']
  apply blockCoupling_lt hb
  rw [iterate_coupling (by omega) K n]
  exact coupling_pos (pow_pos (by omega : 0 < b) _) hK

/-- Iterated couplings converge to zero. -/
theorem iterate_tendsto_zero {b : ℕ} (hb : 1 < b) (K : ℝ) :
    Tendsto (fun n : ℕ => (blockCoupling b)^[n] K) atTop (𝓝 0) := by
  have h : ContinuousAt artanh 0 := by
    unfold artanh
    fun_prop (disch := norm_num)
  have ht := (tendsto_pow_atTop_nhds_zero_of_abs_lt_one (abs_tanh_lt_one K)).comp
    (tendsto_pow_atTop_atTop_of_one_lt hb)
  simpa only [iterate_coupling (by omega : 0 < b), Function.comp_def, artanh_zero] using
    h.tendsto.comp ht

/-- Correlation length from the two characteristic roots of the upstream chain. -/
def xi (K : ℝ) := correlationLength (Chemlib.StatisticalMechanics.IsingChain.plus 1 K 0)
    (Chemlib.StatisticalMechanics.IsingChain.minus 1 K 0)

/-- Correlation length in terms of the coupling. -/
theorem xi_eq {K : ℝ} (hK : 0 < K) : xi K = -(log (tanh K))⁻¹ := by
  rw [xi, correlationLength, (ising_eigenvalues 1 K).1, (ising_eigenvalues 1 K).2, one_mul,
    abs_of_pos (mul_pos (by norm_num) (sinh_pos_iff.mpr hK)), mul_div_mul_left _ _ (by norm_num),
    tanh_eq_sinh_div_cosh, ← inv_div, log_inv, inv_neg]

/-- Blocking divides the correlation length by the block size. -/
theorem xi_blockCoupling {b : ℕ} (hb : 0 < b) {K : ℝ} (hK : 0 < K) :
    xi (blockCoupling b K) = xi K / b := by
  rw [xi_eq (coupling_pos hb hK), tanh_blockCoupling hb, log_pow, xi_eq hK]
  simp [div_eq_mul_inv, mul_comm]

/-- Thermal variable equal to the relative weight of an antiparallel bond. -/
def thermalVariable (K : ℝ) := exp (-2*K)

/-- The thermal variable vanishes in the low-temperature limit. -/
theorem thermalVariable_tendsto_zero : Tendsto thermalVariable atTop (𝓝[>] 0) :=
  tendsto_exp_atBot_nhdsGT.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num : (-2:ℝ) < 0))

private theorem tanh_thermal (K : ℝ) :
    tanh K = (1 - thermalVariable K) / (1 + thermalVariable K) := by
  have he : thermalVariable K = exp (-K) / exp K := by
    rw [← exp_sub]
    unfold thermalVariable
    ring_nf
  rw [tanh_eq, he]
  field_simp

/-- Limit of the hyperbolic tangent at zero temperature. -/
theorem tanh_zero_temperature : Tendsto tanh atTop (𝓝 1) := by
  have h : Tendsto thermalVariable atTop (𝓝 0) :=
    thermalVariable_tendsto_zero.mono_right nhdsWithin_le_nhds
  have hr := (h.const_sub 1).div (h.const_add 1) (by norm_num)
  simpa only [add_zero, sub_zero, div_one] using hr.congr (fun K => (tanh_thermal K).symm)

/-- Correlation length expressed in the thermal variable `u`. -/
def thermalLength (u : ℝ) := (log (1+u) - log (1-u))⁻¹

/-- Correlation length in the thermal variable. -/
theorem xi_thermal {K : ℝ} (hK : 0 < K) : xi K = thermalLength (thermalVariable K) := by
  let u := thermalVariable K
  have hu : 0 < u := exp_pos _
  have hu' : u < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  rw [xi_eq hK, tanh_thermal, log_div (by change 1 - u ≠ 0; linarith)
    (by change 1 + u ≠ 0; linarith)]
  change -((log (1-u) - log (1+u))⁻¹) = (log (1+u) - log (1-u))⁻¹
  rw [← inv_neg, neg_sub]

/-- The thermal variable times the correlation length tends to one half. -/
theorem thermal_length_amplitude :
    Tendsto (fun u => u * thermalLength u) (𝓝[>] 0) (𝓝 (1/2)) := by
  have hd : HasDerivAt (fun u : ℝ => log (1+u) - log (1-u)) 2 0 := by
    convert (((hasDerivAt_id (0 : ℝ)).const_add 1).log (by norm_num)).sub
      (((hasDerivAt_id (0 : ℝ)).const_sub 1).log (by norm_num)) using 1 <;> norm_num
    rfl
  have hs := (hasDerivAt_iff_tendsto_slope_left_right.mp hd).2
  simpa [slope_def_field, thermalLength, inv_div, div_eq_mul_inv] using
    hs.inv₀ (by norm_num : (2 : ℝ) ≠ 0)

/-- Divergence of the correlation length. -/
theorem xi_tendsto_atTop : Tendsto xi atTop atTop := by
  have hl : Tendsto thermalLength (𝓝[>] 0) atTop := by
    apply (thermal_length_amplitude.pos_mul_atTop (by norm_num) tendsto_inv_nhdsGT_zero).congr'
    filter_upwards [self_mem_nhdsWithin] with u hu
    change u * thermalLength u * u⁻¹ = thermalLength u
    field_simp [ne_of_gt (show 0 < u from hu)]
  apply (hl.comp thermalVariable_tendsto_zero).congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with K hK
  exact (xi_thermal hK).symm

/-- RG map in the distance `w = 1 - tanh K` from the zero-temperature endpoint. -/
def thermalMap (b : ℕ) (w : ℝ) := 1 - (1-w)^b

/-- Thermal coordinate of the blocked coupling. -/
theorem thermalMap_coupling {b : ℕ} (hb : 0 < b) (K : ℝ) :
    thermalMap b (1 - tanh K) = 1 - tanh (blockCoupling b K) := by
  simp [thermalMap, tanh_blockCoupling hb]

/-- Linearization of the thermal transformation. -/
theorem thermalMap_linearization (b : ℕ) :
    thermalMap b 0 = 0 ∧ HasDerivAt (thermalMap b) (b : ℝ) 0 := by
  refine ⟨by simp [thermalMap], ?_⟩
  unfold thermalMap
  simpa using ((((hasDerivAt_id (0 : ℝ)).const_sub 1).pow b).const_sub 1)

/-- Scaling dimension from the linearized eigenvalue at the fixed point. -/
def scalingDimension (b : ℝ) (R : ℝ → ℝ) (x : ℝ) := log (deriv R x) / log b

/-- The linearized displacement ratio, scaling dimension and inverse dimension
for a differentiable one-dimensional recursion at a repelling fixed point. -/
theorem fixed_point_scaling {R : ℝ → ℝ} {x l b : ℝ} (hf : R x = x)
    (hd : HasDerivAt R l x) (hl : 1 < l) (hb : 1 < b) :
    Tendsto (fun z => (R z - x)/(z-x)) (𝓝[≠] x) (𝓝 l) ∧
    scalingDimension b R x = log l / log b ∧ 0 < scalingDimension b R x ∧
    1 / scalingDimension b R x = log b / log l ∧ 0 < 1 / scalingDimension b R x := by
  have hy := div_pos (log_pos hl) (log_pos hb)
  refine ⟨hd.tendsto_slope.congr (fun z => by rw [slope_def_field, hf]), ?_⟩
  simp [scalingDimension, hd.deriv, hy, inv_div, div_pos (log_pos hb) (log_pos hl)]

/-- Scaling exponents for the Ising chain. -/
theorem ising_scaling_exponents {b : ℕ} (hb : 1 < b) :
    deriv (thermalMap b) 0 = (b : ℝ) ∧ scalingDimension b (thermalMap b) 0 = 1 ∧
    1 / scalingDimension b (thermalMap b) 0 = 1 ∧
    (b : ℝ) ^ scalingDimension b (thermalMap b) 0 = deriv (thermalMap b) 0 := by
  have hb' : (1 : ℝ) < b := by exact_mod_cast hb
  obtain ⟨hf, hd⟩ := thermalMap_linearization b
  have hy := (fixed_point_scaling hf hd hb' hb').2.1
  rw [div_self (log_pos hb').ne'] at hy
  simp [hd.deriv, hy]

end
end FormalChem.StatisticalMechanics.BlockSpinRG
