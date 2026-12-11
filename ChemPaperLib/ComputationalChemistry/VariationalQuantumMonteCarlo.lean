import ChemPaperLib.QuantumChemistry.VariationalPrinciple
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Variational and diffusion quantum Monte Carlo

## ModelAssumptions

A real symmetric finite configuration Hamiltonian models a discretized electronic Hamiltonian.
Walkers sample the normalized squared amplitudes. Unbiasedness of their mean only needs correct
one-walker marginals. At zero-amplitude configurations no samples occur. The global converse in
the zero-variance principle therefore requires the Hamiltonian residual to vanish there.
Imaginary time is treated by exact finite spectral calculus, allowing degenerate ground energy.
Fixed nodes impose homogeneous Dirichlet values on a set of configurations. The DMC energy here
is the ideal Dirichlet variational energy; time-step and population errors are outside the model.
-/

noncomputable section

open scoped BigOperators Topology
open Filter

namespace ChemPaperLib.ComputationalChemistry.VariationalQuantumMonteCarlo

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

abbrev State (ι : Type*) [Fintype ι] := EuclideanSpace ℝ ι

def rayleigh (H : Matrix ι ι ℝ) (ψ : State ι) : ℝ :=
  inner ℝ ψ (H.toEuclideanLin ψ) / ‖ψ‖ ^ 2

def bornWeight (ψ : State ι) (x : ι) : ℝ := ψ x ^ 2 / ‖ψ‖ ^ 2

def localEnergy (H : Matrix ι ι ℝ) (ψ : State ι) (x : ι) : ℝ :=
  (H.toEuclideanLin ψ) x / ψ x

def variance (H : Matrix ι ι ℝ) (ψ : State ι) : ℝ :=
  ∑ x, bornWeight ψ x * (localEnergy H ψ x - rayleigh H ψ) ^ 2

def nodeCompatible (H : Matrix ι ι ℝ) (ψ : State ι) : Prop :=
  ∀ x, ψ x = 0 → (H.toEuclideanLin ψ) x = 0

omit [DecidableEq ι] in
theorem bornWeight_normalized {ψ : State ι} (hψ : ψ ≠ 0) :
    (∀ x, 0 ≤ bornWeight ψ x) ∧ ∑ x, bornWeight ψ x = 1 := by
  refine ⟨fun x => div_nonneg (sq_nonneg _) (sq_nonneg _), ?_⟩
  simp only [bornWeight, ← Finset.sum_div, ← EuclideanSpace.real_norm_sq_eq]
  exact div_self (pow_ne_zero 2 (norm_ne_zero_iff.mpr hψ))

theorem localEnergy_unbiased (H : Matrix ι ι ℝ) (ψ : State ι) :
    ∑ x, bornWeight ψ x * localEnergy H ψ x = rayleigh H ψ := by
  unfold rayleigh
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, Pi.star_apply, star_trivial, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro x _
  change (ψ x ^ 2 / ‖ψ‖ ^ 2) * ((H.toEuclideanLin ψ) x / ψ x) =
    (H.toEuclideanLin ψ) x * ψ x / ‖ψ‖ ^ 2
  by_cases hx : ψ x = 0
  · simp [hx]
  · field_simp [hx]

/-- A joint finite walker law with Born marginals gives an unbiased sample mean. -/
theorem sampleMean_unbiased {Ω : Type*} [Fintype Ω] {m : ℕ} (hm : 0 < m)
    (H : Matrix ι ι ℝ) (ψ : State ι) (p : Ω → ℝ) (walk : Ω → Fin m → ι)
    (hmarg : ∀ j x, ∑ ω, (if walk ω j = x then p ω else 0) = bornWeight ψ x) :
    ∑ ω, p ω * ((∑ j, localEnergy H ψ (walk ω j)) / m) = rayleigh H ψ := by
  classical
  have hsingle (j : Fin m) : ∑ ω, p ω * localEnergy H ψ (walk ω j) = rayleigh H ψ := by
    rw [← localEnergy_unbiased H ψ]
    simp_rw [← hmarg j, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro ω _
    simp [ite_mul]
  simp_rw [← mul_div_assoc, Finset.mul_sum]
  rw [← Finset.sum_div, Finset.sum_comm]
  simp [hsingle, Nat.ne_of_gt hm]

private def residual (H : Matrix ι ι ℝ) (ψ : State ι) : State ι :=
  H.toEuclideanLin ψ - rayleigh H ψ • ψ

private theorem variance_support (H : Matrix ι ι ℝ) (ψ : State ι) :
    variance H ψ =
      (∑ x, if ψ x = 0 then 0 else (residual H ψ x) ^ 2) / ‖ψ‖ ^ 2 := by
  rw [variance, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : ψ x = 0
  · simp [bornWeight, hx]
  · simp only [bornWeight, localEnergy, residual, PiLp.sub_apply, PiLp.smul_apply,
      smul_eq_mul, hx, ↓reduceIte]
    have hn : ‖ψ‖ ≠ 0 := norm_ne_zero_iff.mpr fun h => hx (by simp [h])
    field_simp [hx, hn]

theorem variance_eq_residual {H : Matrix ι ι ℝ} {ψ : State ι} (hc : nodeCompatible H ψ) :
    variance H ψ = ‖H.toEuclideanLin ψ - rayleigh H ψ • ψ‖ ^ 2 / ‖ψ‖ ^ 2 := by
  rw [variance_support]
  congr 1
  rw [EuclideanSpace.real_norm_sq_eq]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : ψ x = 0
  · simp [hx, hc x hx]
  · simp [hx, residual]

private theorem rayleigh_of_eigen {H : Matrix ι ι ℝ} {ψ : State ι} {E : ℝ}
    (hψ : ψ ≠ 0) (he : H.toEuclideanLin ψ = E • ψ) : rayleigh H ψ = E := by
  rw [rayleigh, he, real_inner_smul_right, real_inner_self_eq_norm_sq,
    mul_div_cancel_right₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hψ))]

theorem zeroVariance_iff_eigenstate {H : Matrix ι ι ℝ} {ψ : State ι}
    (hψ : ψ ≠ 0) (hc : nodeCompatible H ψ) :
    variance H ψ = 0 ↔ ∃ E : ℝ, H.toEuclideanLin ψ = E • ψ := by
  rw [variance_eq_residual hc, div_eq_zero_iff]
  constructor
  · rintro (h | h)
    · exact ⟨_, sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h))⟩
    · exact (pow_ne_zero 2 (norm_ne_zero_iff.mpr hψ) h).elim
  · rintro ⟨E, he⟩
    simp [rayleigh_of_eigen hψ he, he]

private theorem rayleigh_continuousAt (H : Matrix ι ι ℝ) {ψ : State ι} (hψ : ψ ≠ 0) :
    ContinuousAt (rayleigh H) ψ :=
  (continuous_id.inner H.toEuclideanLin.toContinuousLinearMap.continuous).continuousAt.div
    (continuous_norm.pow 2).continuousAt (pow_ne_zero 2 (norm_ne_zero_iff.mpr hψ))

/-- Convergence to a nonzero eigenvector forces the sampled variance to zero, including when
the approximants have moving zero sets. -/
theorem variance_tendsto_zero {H : Matrix ι ι ℝ} {ψ : State ι} {E : ℝ}
    (hψ : ψ ≠ 0) (he : H.toEuclideanLin ψ = E • ψ) {u : ℕ → State ι}
    (hu : Tendsto u atTop (𝓝 ψ)) : Tendsto (fun k => variance H (u k)) atTop (𝓝 0) := by
  have hr := (rayleigh_continuousAt H hψ).tendsto.comp hu
  have hres := ((H.toEuclideanLin.toContinuousLinearMap.continuous.tendsto ψ).comp hu).sub
    (hr.smul hu)
  have hlim := (hres.norm.pow 2).div (hu.norm.pow 2) (pow_ne_zero 2 (norm_ne_zero_iff.mpr hψ))
  change Tendsto (fun k => ‖residual H (u k)‖ ^ 2 / ‖u k‖ ^ 2) atTop
    (𝓝 (‖H.toEuclideanLin ψ - rayleigh H ψ • ψ‖ ^ 2 / ‖ψ‖ ^ 2)) at hlim
  rw [rayleigh_of_eigen hψ he, he, sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0),
    zero_div] at hlim
  apply squeeze_zero (fun k => Finset.sum_nonneg fun x _ =>
    mul_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)) _ hlim
  intro k
  change variance H (u k) ≤ _
  rw [variance_support]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  rw [EuclideanSpace.real_norm_sq_eq]
  apply Finset.sum_le_sum
  intro x _
  split_ifs <;> first | exact sq_nonneg _ | exact le_rfl

variable [Nonempty ι]

def groundEnergy {H : Matrix ι ι ℝ} (hH : H.IsHermitian) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty hH.eigenvalues

private theorem ground_le {H : Matrix ι ι ℝ} (hH : H.IsHermitian) (i : ι) :
    groundEnergy hH ≤ hH.eigenvalues i := Finset.inf'_le _ (Finset.mem_univ i)

omit [Nonempty ι] in
private theorem basis_eigen {H : Matrix ι ι ℝ} (hH : H.IsHermitian) (i : ι) :
    H.toEuclideanLin (hH.eigenvectorBasis i) = hH.eigenvalues i • hH.eigenvectorBasis i :=
  PiLp.ext (fun j => congrFun (hH.mulVec_eigenvectorBasis i) j)

omit [Nonempty ι] in
private theorem spectral_action {H : Matrix ι ι ℝ} (hH : H.IsHermitian) (ψ : State ι) (i : ι) :
    inner ℝ (hH.eigenvectorBasis i) (H.toEuclideanLin ψ) =
      hH.eigenvalues i * inner ℝ (hH.eigenvectorBasis i) ψ := by
  rw [← (Matrix.isSymmetric_toEuclideanLin_iff.mpr hH) _ _, basis_eigen, real_inner_smul_left]

omit [Nonempty ι] in
private theorem spectral_energy {H : Matrix ι ι ℝ} (hH : H.IsHermitian) (ψ : State ι) :
    inner ℝ ψ (H.toEuclideanLin ψ) =
      ∑ i, hH.eigenvalues i * (inner ℝ (hH.eigenvectorBasis i) ψ) ^ 2 := by
  rw [← hH.eigenvectorBasis.sum_inner_mul_inner ψ (H.toEuclideanLin ψ)]
  apply Finset.sum_congr rfl
  intro i _
  rw [spectral_action, real_inner_comm ψ]
  ring

omit [Nonempty ι] in
private theorem spectral_norm {H : Matrix ι ι ℝ} (hH : H.IsHermitian) (ψ : State ι) :
    ‖ψ‖ ^ 2 = ∑ i, (inner ℝ (hH.eigenvectorBasis i) ψ) ^ 2 := by
  simpa using (hH.eigenvectorBasis.sum_sq_norm_inner_right ψ).symm

private theorem groundEnergy_le_rayleigh {H : Matrix ι ι ℝ} (hH : H.IsHermitian)
    {ψ : State ι} (hψ : ψ ≠ 0) : groundEnergy hH ≤ rayleigh H ψ := by
  apply (le_div_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hψ))).2
  rw [spectral_norm hH, Finset.mul_sum, spectral_energy hH]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (ground_le hH i) (sq_nonneg _)

private theorem ground_iff {H : Matrix ι ι ℝ} (hH : H.IsHermitian) {ψ : State ι}
    (hψ : ψ ≠ 0) : rayleigh H ψ = groundEnergy hH ↔
      H.toEuclideanLin ψ = groundEnergy hH • ψ := by
  refine ⟨fun h => ?_, rayleigh_of_eigen hψ⟩
  have hs := (div_eq_iff (pow_ne_zero 2 (norm_ne_zero_iff.mpr hψ))).mp h
  rw [spectral_energy hH, spectral_norm hH, Finset.mul_sum] at hs
  have heq := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ) (fun i _ =>
    mul_le_mul_of_nonneg_right (ground_le hH i) (sq_nonneg (inner ℝ (hH.eigenvectorBasis i) ψ)))).1
    hs.symm
  apply hH.eigenvectorBasis.repr.injective
  ext i
  simp only [OrthonormalBasis.repr_apply_apply, spectral_action, real_inner_smul_right]
  have hi := heq i (Finset.mem_univ i)
  rcases eq_or_ne (inner ℝ (hH.eigenvectorBasis i) ψ) 0 with hz | hn
  · simp [hz]
  · rw [mul_right_cancel₀ (pow_ne_zero 2 hn) hi]

/-- Spectral coefficients of exp(-τ(H-Eref)) applied to the initial state. -/
def projectedCoeff {H : Matrix ι ι ℝ} (hH : H.IsHermitian) (ψ : State ι)
    (Eref τ : ℝ) (i : ι) : ℝ :=
  Real.exp (-(hH.eigenvalues i - Eref) * τ) * inner ℝ (hH.eigenvectorBasis i) ψ

def imaginaryTime {H : Matrix ι ι ℝ} (hH : H.IsHermitian) (ψ : State ι)
    (Eref τ : ℝ) : State ι :=
  ∑ i, projectedCoeff hH ψ Eref τ i • hH.eigenvectorBasis i

def groundProjection {H : Matrix ι ι ℝ} (hH : H.IsHermitian) (ψ : State ι) : State ι :=
  ∑ i, (if hH.eigenvalues i = groundEnergy hH then inner ℝ (hH.eigenvectorBasis i) ψ else 0)
    • hH.eigenvectorBasis i

/-- The squared excited-to-ground amplitude ratio decays at twice the spectral gap. -/
theorem projectedWeight_ratio {H : Matrix ι ι ℝ} (hH : H.IsHermitian) (ψ : State ι)
    (Eref τ : ℝ) (i g : ι) (hg : hH.eigenvalues g = groundEnergy hH)
    (hov : inner ℝ (hH.eigenvectorBasis g) ψ ≠ 0) :
    projectedCoeff hH ψ Eref τ g ≠ 0 ∧
      (projectedCoeff hH ψ Eref τ i / projectedCoeff hH ψ Eref τ g) ^ 2 =
      Real.exp (-(2 * (hH.eigenvalues i - groundEnergy hH)) * τ) *
        (inner ℝ (hH.eigenvectorBasis i) ψ / inner ℝ (hH.eigenvectorBasis g) ψ) ^ 2 := by
  refine ⟨mul_ne_zero (Real.exp_ne_zero _) hov, ?_⟩
  rw [projectedCoeff, projectedCoeff, hg, mul_div_mul_comm, ← Real.exp_sub, mul_pow,
    ← Real.exp_nat_mul]
  congr 2
  ring

/-- After removing the common ground-state exponential, the state converges in norm to
the orthogonal ground-space component. -/
theorem imaginaryTime_tendsto_ground {H : Matrix ι ι ℝ} (hH : H.IsHermitian) (ψ : State ι)
    (Eref : ℝ) : Tendsto (fun τ => Real.exp ((groundEnergy hH - Eref) * τ) •
      imaginaryTime hH ψ Eref τ) atTop (𝓝 (groundProjection hH ψ)) := by
  simp only [imaginaryTime, groundProjection, Finset.smul_sum, smul_smul, projectedCoeff,
    ← mul_assoc, ← Real.exp_add, ← add_mul]
  apply tendsto_finsetSum _ fun i _ => ?_
  apply Filter.Tendsto.smul _ tendsto_const_nhds
  rw [show groundEnergy hH - Eref + -(hH.eigenvalues i - Eref) =
    -(hH.eigenvalues i - groundEnergy hH) by ring]
  by_cases hi : hH.eigenvalues i = groundEnergy hH
  · simp [hi]
  · have hneg := neg_lt_zero.mpr (sub_pos.mpr (lt_of_le_of_ne (ground_le hH i) (Ne.symm hi)))
    simpa [hi] using (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg hneg)).mul_const (inner ℝ (hH.eigenvectorBasis i) ψ)

/-- Nonzero initial ground overlap makes the limiting vector a genuine ground eigenstate. -/
theorem groundProjection_eigenstate {H : Matrix ι ι ℝ} (hH : H.IsHermitian) (ψ : State ι)
    (hov : ∃ i, hH.eigenvalues i = groundEnergy hH ∧ inner ℝ (hH.eigenvectorBasis i) ψ ≠ 0) :
    groundProjection hH ψ ≠ 0 ∧
      H.toEuclideanLin (groundProjection hH ψ) = groundEnergy hH • groundProjection hH ψ := by
  constructor
  · obtain ⟨i, hi, hn⟩ := hov
    intro hz
    have he := congrArg (fun v : State ι => hH.eigenvectorBasis.repr v i) hz
    let c : State ι := WithLp.toLp 2 (fun j => if hH.eigenvalues j = groundEnergy hH
      then inner ℝ (hH.eigenvectorBasis j) ψ else 0)
    have hproj : groundProjection hH ψ = hH.eigenvectorBasis.repr.symm c :=
      hH.eigenvectorBasis.sum_repr_symm c
    simp [hproj, c, hi] at he
    exact hn he
  · simp only [groundProjection, map_sum, map_smul, Finset.smul_sum, basis_eigen, smul_smul]
    apply Finset.sum_congr rfl
    intro i _
    split_ifs with hi <;> simp [*, mul_comm]

/-- Unit states satisfying a discrete Dirichlet boundary condition on the fixed nodes. -/
def nodalStates (N : Set ι) : Set (State ι) :=
  Metric.sphere 0 1 ∩ ⋂ x ∈ N, {ψ | ψ x = 0}

omit [DecidableEq ι] [Nonempty ι] in
private theorem nodal_mem {N : Set ι} {ψ : State ι} :
    ψ ∈ nodalStates N ↔ ‖ψ‖ = 1 ∧ ∀ x ∈ N, ψ x = 0 := by
  simp [nodalStates]

def fixedNodeEnergy (H : Matrix ι ι ℝ) (N : Set ι) : ℝ :=
  sInf (rayleigh H '' nodalStates N)

omit [DecidableEq ι] [Nonempty ι] in
private theorem nodal_ne_zero {N : Set ι} {ψ : State ι} (hψ : ψ ∈ nodalStates N) : ψ ≠ 0 :=
  norm_ne_zero_iff.mp ((nodal_mem.mp hψ).1.trans_ne one_ne_zero)

omit [Nonempty ι] in
theorem fixedNode_minimum_attained (H : Matrix ι ι ℝ) {N : Set ι} (hfree : ∃ i, i ∉ N) :
    ∃ ψ ∈ nodalStates N, rayleigh H ψ = fixedNodeEnergy H N ∧
      ∀ φ ∈ nodalStates N, rayleigh H ψ ≤ rayleigh H φ := by
  obtain ⟨i, hi⟩ := hfree
  have hne : (nodalStates N).Nonempty := by
    refine ⟨PiLp.single 2 i (1 : ℝ), nodal_mem.mpr ⟨by simp, ?_⟩⟩
    intro x hx
    have hxi : x ≠ i := fun h => hi (h ▸ hx)
    simp [hxi]
  have hcompact : IsCompact (nodalStates N) :=
    (isCompact_sphere 0 1).inter_right (isClosed_iInter fun x => isClosed_iInter fun _ =>
      isClosed_eq (PiLp.continuous_apply 2 _ x) continuous_const)
  obtain ⟨ψ, hψ, hmin⟩ := hcompact.exists_isMinOn hne fun φ hφ =>
    (rayleigh_continuousAt H (nodal_ne_zero hφ)).continuousWithinAt
  have hl : IsLeast (rayleigh H '' nodalStates N) (rayleigh H ψ) := by
    refine ⟨⟨ψ, hψ, rfl⟩, ?_⟩
    rintro _ ⟨φ, hφ, rfl⟩
    exact hmin hφ
  exact ⟨ψ, hψ, hl.csInf_eq.symm, fun _ hφ => hmin hφ⟩

section Dirichlet

variable (N : Set ι) [DecidablePred (fun x => x ∉ N)]

omit [Nonempty ι] [DecidableEq ι] in
private theorem sum_off_nodes (f : ι → ℝ) (hz : ∀ x ∈ N, f x = 0) :
    ∑ x, f x = ∑ x : {x // x ∉ N}, f x := by
  classical
  rw [← Fintype.sum_subtype_add_sum_subtype (fun x => x ∉ N) f]
  have hzero : ∀ x : {x // ¬ x ∉ N}, f x = 0 := fun x => hz _ (not_not.mp x.property)
  simp [hzero]

omit [Nonempty ι] in
private theorem dirichlet_restriction (H : Matrix ι ι ℝ) (ψ : State ι)
    (φ : State {x // x ∉ N}) (hz : ∀ x ∈ N, ψ x = 0) (ha : ∀ x, φ x = ψ x.val) :
    ‖φ‖ = ‖ψ‖ ∧ rayleigh (H.submatrix Subtype.val Subtype.val) φ = rayleigh H ψ := by
  have hn : ‖φ‖ = ‖ψ‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
      sum_off_nodes N (fun x => ψ x ^ 2) (fun x hx => by simp [hz x hx])]
    simp_rw [ha]
  refine ⟨hn, ?_⟩
  rw [rayleigh, rayleigh, hn]
  congr 1
  change (∑ i : {x // x ∉ N}, (∑ j : {x // x ∉ N}, H i j * φ j) * φ i) =
    ∑ i, (∑ j, H i j * ψ j) * ψ i
  rw [sum_off_nodes N (fun i => (∑ j, H i j * ψ j) * ψ i) (fun x hx => by simp [hz x hx])]
  apply Finset.sum_congr rfl
  intro i _
  simp_rw [ha]
  rw [sum_off_nodes N (fun j => H i j * ψ j) (fun x hx => by simp [hz x hx])]

omit [Nonempty ι] in
/-- The fixed-node variational energy is the least eigenvalue governing imaginary-time
propagation of the Dirichlet Hamiltonian on the surviving configurations. -/
theorem fixedNodeEnergy_eq_dirichletGround {H : Matrix ι ι ℝ} (hH : H.IsHermitian)
    [Nonempty {x // x ∉ N}] :
    fixedNodeEnergy H N = groundEnergy (hH.submatrix (Subtype.val : {x // x ∉ N} → ι)) := by
  let K : Matrix {x // x ∉ N} {x // x ∉ N} ℝ := H.submatrix Subtype.val Subtype.val
  have hK : K.IsHermitian := hH.submatrix _
  obtain ⟨x⟩ := (inferInstance : Nonempty {x // x ∉ N})
  obtain ⟨ψ, hψ, he, hmin⟩ := fixedNode_minimum_attained H ⟨x, x.property⟩
  let r : State {x // x ∉ N} := WithLp.toLp 2 fun i => ψ i.val
  have hr := dirichlet_restriction N H ψ r (nodal_mem.mp hψ).2 (fun _ => rfl)
  apply le_antisymm
  · obtain ⟨g, _, hg⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty hK.eigenvalues
    let v := hK.eigenvectorBasis g
    let u : State ι := WithLp.toLp 2 fun i => if h : i ∉ N then v ⟨i, h⟩ else 0
    have hz (i : ι) (hi : i ∈ N) : u i = 0 := by simp [u, hi]
    have hv := dirichlet_restriction N H u v hz (fun i => by simp [u, i.property])
    have hone : ‖v‖ = 1 := hK.eigenvectorBasis.orthonormal.1 g
    have hu := nodal_mem.mpr ⟨hv.1.symm.trans hone, hz⟩
    calc
      fixedNodeEnergy H N = rayleigh H ψ := he.symm
      _ ≤ rayleigh H u := hmin u hu
      _ = rayleigh K v := hv.2.symm
      _ = hK.eigenvalues g := rayleigh_of_eigen (norm_ne_zero_iff.mp (hone.trans_ne one_ne_zero))
        (basis_eigen hK g)
      _ = groundEnergy hK := hg.symm
  · have hn : r ≠ 0 := norm_ne_zero_iff.mp ((hr.1.trans (nodal_mem.mp hψ).1).trans_ne one_ne_zero)
    exact (groundEnergy_le_rayleigh hK hn).trans_eq (hr.2.trans he)

end Dirichlet

theorem fixedNode_upper_bound {H : Matrix ι ι ℝ} (hH : H.IsHermitian) {N : Set ι}
    (hfree : ∃ i, i ∉ N) : groundEnergy hH ≤ fixedNodeEnergy H N := by
  obtain ⟨ψ, hψ, he, _⟩ := fixedNode_minimum_attained H hfree
  exact (groundEnergy_le_rayleigh hH (nodal_ne_zero hψ)).trans_eq he

/-- Equality holds precisely when some normalized ground eigenvector vanishes on the nodes. -/
theorem fixedNode_eq_iff {H : Matrix ι ι ℝ} (hH : H.IsHermitian) {N : Set ι}
    (hfree : ∃ i, i ∉ N) : fixedNodeEnergy H N = groundEnergy hH ↔
      ∃ ψ ∈ nodalStates N, H.toEuclideanLin ψ = groundEnergy hH • ψ := by
  obtain ⟨φ, hφ, henergy, hmin⟩ := fixedNode_minimum_attained H hfree
  refine ⟨fun h => ⟨φ, hφ, (ground_iff hH (nodal_ne_zero hφ)).1 (henergy.trans h)⟩, ?_⟩
  rintro ⟨ψ, hψ, he⟩
  exact le_antisymm (henergy ▸ (hmin ψ hψ).trans_eq (rayleigh_of_eigen (nodal_ne_zero hψ) he))
    (fixedNode_upper_bound hH hfree)

theorem fixedNode_strict {H : Matrix ι ι ℝ} (hH : H.IsHermitian) {N : Set ι}
    (hfree : ∃ i, i ∉ N) (hexcl : ∀ ψ ∈ nodalStates N,
      H.toEuclideanLin ψ ≠ groundEnergy hH • ψ) : groundEnergy hH < fixedNodeEnergy H N := by
  refine lt_of_le_of_ne (fixedNode_upper_bound hH hfree) fun h => ?_
  obtain ⟨ψ, hψ, he⟩ := (fixedNode_eq_iff hH hfree).1 h.symm
  exact hexcl ψ hψ he

structure ModelAssumptions (ι : Type*) [Fintype ι] [DecidableEq ι] where
  H : Matrix ι ι ℝ
  symmetric : H.IsHermitian
  trial : State ι
  nonzero : trial ≠ 0
  compatible : nodeCompatible H trial

/-- Fixed-node propagation pins precisely the zeros of the guiding trial state. -/
def ModelAssumptions.nodes (M : ModelAssumptions ι) : Set ι := {x | M.trial x = 0}

omit [Nonempty ι] in
private theorem freeSite (M : ModelAssumptions ι) : ∃ i, i ∉ M.nodes := by
  by_contra! h
  exact M.nonzero (PiLp.ext h)

/-- A diagonal three-site model has a genuine trial node at site 0 and samples energies
0 and 2 with equal weights on sites 1 and 2. -/
theorem model_exists : ∃ M : ModelAssumptions (Fin 3),
    variance M.H M.trial = 1 ∧ M.nodes = {0} := by
  let H : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, 0, 2]
  let ψ : State (Fin 3) := WithLp.toLp 2 ![0, 1, 1]
  have hψ (i : Fin 3) : ψ i = (![0, 1, 1] : Fin 3 → ℝ) i := rfl
  have ha (i : Fin 3) : (H.toEuclideanLin ψ) i = (![0, 0, 2] : Fin 3 → ℝ) i := by
    change (Matrix.diagonal (![1, 0, 2] : Fin 3 → ℝ)).mulVec ![0, 1, 1] i = _
    fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Matrix.diagonal_apply]
  have hn : ‖ψ‖ ^ 2 = 2 := by rw [EuclideanSpace.real_norm_sq_eq]; norm_num [hψ, Fin.sum_univ_succ]
  let M : ModelAssumptions (Fin 3) := ⟨H, Matrix.isHermitian_diagonal _, ψ,
    fun h => by simp [h] at hn, fun x hx => by
      rw [ha]; rw [hψ] at hx; fin_cases x <;> norm_num at *⟩
  refine ⟨M, ?_, ?_⟩
  · have hr : rayleigh H ψ = 1 := by
      rw [← localEnergy_unbiased]
      norm_num [Fin.sum_univ_succ, bornWeight, localEnergy, ha, hψ, hn]
    change variance H ψ = 1
    norm_num [variance, Fin.sum_univ_succ, bornWeight, localEnergy, ha, hψ, hn, hr]
  · ext i
    change (ψ i = 0) ↔ i ∈ ({0} : Set (Fin 3))
    rw [hψ]
    fin_cases i <;> norm_num

theorem modelAssumptions_bridge (M : ModelAssumptions ι) :
    (∑ x, bornWeight M.trial x * localEnergy M.H M.trial x = rayleigh M.H M.trial) ∧
    (variance M.H M.trial = 0 ↔ ∃ E : ℝ, M.H.toEuclideanLin M.trial = E • M.trial) ∧
    (∀ Eref, Tendsto (fun τ => Real.exp ((groundEnergy M.symmetric - Eref) * τ) •
      imaginaryTime M.symmetric M.trial Eref τ) atTop (𝓝 (groundProjection M.symmetric M.trial))) ∧
    groundEnergy M.symmetric ≤ fixedNodeEnergy M.H M.nodes :=
  ⟨localEnergy_unbiased _ _, zeroVariance_iff_eigenstate M.nonzero M.compatible,
    imaginaryTime_tendsto_ground _ _, fixedNode_upper_bound _ (freeSite M)⟩

end ChemPaperLib.ComputationalChemistry.VariationalQuantumMonteCarlo
