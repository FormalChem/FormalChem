import Chemlib.StatisticalMechanics.IsingChain
import Chemlib.Foundations.PerronFrobenius

/-!
# Transfer matrices of finite periodic chains

Following Baxter, *Exactly Solved Models in Statistical Mechanics*, Ch. 2.
A chain of length `n+1` has an actual spin configuration on `Fin (n+1)`.
Distances in a marked ring are the lengths of its two complementary arcs.
-/

namespace FormalChem.StatisticalMechanics.TransferMatrix

noncomputable section
open Matrix Filter Finset
open scoped Topology Matrix

variable {q : ℕ}

private theorem sum_cons {α : Type*} [Fintype α] {n : ℕ}
    (f : (Fin (n+1) → α) → ℝ) :
    ∑ s, f s = ∑ a, ∑ t, f (Fin.cons a t) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => α)).sum_comp f, Fintype.sum_prod_type]
  rfl

/-- Weight of a path from `a` to `b` through the ordered interior spins `s`. -/
def pathWeight (T : Matrix (Fin q) (Fin q) ℝ) {n : ℕ} (a b : Fin q)
    (s : Fin n → Fin q) : ℝ :=
  ∏ i : Fin (n+1), T (Fin.cons (α := fun _ => Fin q) a s i) (Fin.snoc (α := fun _ => Fin q) s b i)

theorem path_sum (T : Matrix (Fin q) (Fin q) ℝ) (n : ℕ) (a b : Fin q) :
    ∑ s : Fin n → Fin q, pathWeight T a b s = (T^(n+1)) a b := by
  induction n generalizing a with
  | zero => simp [pathWeight, Fin.snoc_zero]
  | succ n ih =>
    rw [sum_cons, pow_succ' T (n+1), Matrix.mul_apply]
    apply sum_congr rfl
    intro j _
    rw [← ih, mul_sum]
    apply sum_congr rfl
    intro s _
    simp [pathWeight, Fin.prod_univ_succ, ← Fin.cons_snoc_eq_snoc_cons]

/-- Periodic Gibbs sum; addition in the site index is modulo the number of sites. -/
def partition (T : Matrix (Fin q) (Fin q) ℝ) (n : ℕ) :=
  ∑ s : Fin (n+1) → Fin q, ∏ i, T (s i) (s (i+1))

theorem partition_trace (T : Matrix (Fin q) (Fin q) ℝ) (n : ℕ) :
    partition T n = (T^(n+1)).trace := by
  unfold partition Matrix.trace Matrix.diag
  rw [sum_cons]
  apply sum_congr rfl
  intro a _
  rw [← path_sum T n a a]
  apply sum_congr rfl
  intro s _
  unfold pathWeight
  apply prod_congr rfl
  intro i _
  congr 1
  induction i using Fin.lastCases with
  | last => simp [Fin.last_add_one]
  | cast i => simp [Fin.coeSucc_eq_succ]

/-- Boltzmann transfer matrix for an arbitrary real nearest-neighbor energy. -/
def boltzmannTransfer (β : ℝ) (E : Fin q → Fin q → ℝ) : Matrix (Fin q) (Fin q) ℝ :=
  fun i j => Real.exp (-β * E i j)

theorem boltzmann_partition_trace (β : ℝ) (E : Fin q → Fin q → ℝ) (n : ℕ) :
    (∑ σ : Fin (n+1) → Fin q, Real.exp (-β * ∑ i, E (σ i) (σ (i+1)))) =
      ((boltzmannTransfer β E)^(n+1)).trace := by
  rw [← partition_trace]
  simp only [partition, boltzmannTransfer, mul_sum, Real.exp_sum]

theorem ising_partition (β J h : ℝ) (n : ℕ) :
    partition (Chemlib.StatisticalMechanics.IsingChain.transfer β J h) n = Chemlib.StatisticalMechanics.IsingChain.partition β J h n ∧
    partition (Chemlib.StatisticalMechanics.IsingChain.transfer β J h) n =
      Chemlib.StatisticalMechanics.IsingChain.plus β J h ^ (n+1) + Chemlib.StatisticalMechanics.IsingChain.minus β J h ^ (n+1) := by
  rw [partition_trace, Chemlib.StatisticalMechanics.IsingChain.partition_trace]
  exact ⟨rfl, Chemlib.StatisticalMechanics.IsingChain.trace_powers ..⟩

open Chemlib.Foundations.PerronFrobenius

private theorem normalized_trace_bound [NeZero q] {T : Matrix (Fin q) (Fin q) ℝ}
    (hT : ∀ i j, 0 < T i j) {p : ℝ} {v u : Fin q → ℝ}
    (hp : 0 < p) (hv : ∀ i, 0 < v i) (hu : ∀ i, 0 < u i)
    (he : T *ᵥ v = p • v) (hl : Tᵀ *ᵥ u = p • u) :
    ∃ c : ℝ, 0 < c ∧ c < 1 ∧ ∀ n : ℕ,
      |(T^n).trace / p^n - 1| ≤ (q+1 : ℝ) * c^n := by
  let B := p⁻¹ • T
  let w := (u ⬝ᵥ v)⁻¹ • u
  let P := vecMulVec v w
  have hd : 0 < u ⬝ᵥ v := sum_pos (fun i _ => mul_pos (hu i) (hv i)) univ_nonempty
  have hw (i) : 0 < w i := mul_pos (inv_pos.mpr hd) (hu i)
  have hP (i j) : 0 < P i j := mul_pos (hv i) (hw j)
  have hB (i j) : 0 < B i j := mul_pos (inv_pos.mpr hp) (hT i j)
  have hwv : w ⬝ᵥ v = 1 := by simp [w, smul_dotProduct, hd.ne']
  have htr : P.trace = 1 := by rw [trace_vecMulVec, dotProduct_comm, hwv]
  have hPB : P * B = P := by
    simp [P, vecMulVec_mul, ← mulVec_transpose, B, w, hl, smul_smul]
    congr 1
    field_simp
  let ratio (ij : Fin q × Fin q) := B ij.1 ij.2 / P ij.1 ij.2
  obtain ⟨ab, _, hab⟩ := exists_min_image univ ratio univ_nonempty
  let δ := min (1/2 : ℝ) (ratio ab)
  let c := 1 - δ
  have hδ : 0 < δ := lt_min (by norm_num) (div_pos (hB ..) (hP ..))
  have hδ' : δ ≤ 1/2 := min_le_left ..
  have hc : 0 < c := by dsimp [c]; linarith
  have hc' : c < 1 := by dsimp [c]; linarith
  let R := B - δ • P
  have hR (i j) : 0 ≤ R i j := sub_nonneg.mpr ((le_div_iff₀ (hP i j)).mp
    ((min_le_right ..).trans (hab (i,j) (mem_univ _))))
  have fixed : R *ᵥ v = c • v := by
    simp [R, B, P, sub_mulVec, smul_mulVec, vecMulVec_mulVec, hwv,
      he, smul_smul, hp.ne', c, sub_smul]
  have powers (n : ℕ) : (R^n) *ᵥ v = c^n • v := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', ← mulVec_mulVec, ih, mulVec_smul, fixed, smul_smul, pow_succ]
  have decomp (n : ℕ) : B^n = R^n + (1-c^n) • P := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hRP : R^n * P = c^n • P := by rw [mul_vecMulVec, powers, ← smul_vecMulVec]
      rw [pow_succ, ih, add_mul, smul_mul_assoc, hPB]
      conv_lhs => lhs; rhs; rw [show B = R + δ • P by simp [R]]
      rw [mul_add, ← pow_succ, mul_smul_comm, hRP, smul_smul, add_assoc, ← add_smul, pow_succ]
      congr 2
      dsimp [c]
      ring
  have diag_bound (n : ℕ) (i : Fin q) : (R^n) i i ≤ c^n := by
    apply le_of_mul_le_mul_right _ (hv i)
    calc
      (R^n) i i * v i ≤ (R^n *ᵥ v) i :=
        single_le_sum (fun j _ => mul_nonneg (pow_apply_nonneg hR n i j) (hv j).le) (mem_univ i)
      _ = c^n * v i := congrFun (powers n) i
  refine ⟨c, hc, hc', fun n => ?_⟩
  have htrace : (T^n).trace / p^n = (R^n).trace + (1-c^n) := by
    have H := congrArg Matrix.trace (decomp n)
    simpa [B, smul_pow, trace_smul, htr, div_eq_inv_mul] using H
  have hub : (R^n).trace ≤ (q : ℝ) * c^n := by
    simpa [Matrix.trace, nsmul_eq_mul] using sum_le_sum
      (s := (univ : Finset (Fin q))) (fun i _ => diag_bound n i)
  have hlb : 0 ≤ (R^n).trace := sum_nonneg fun i _ => pow_apply_nonneg hR n i i
  rw [htrace, abs_le]
  have hqc : 0 ≤ (q : ℝ) * c^n := by positivity
  constructor <;> nlinarith [pow_pos hc n]

private theorem log_rate {z : ℕ → ℝ} {k : ℕ → ℕ} (hk : Tendsto k atTop atTop)
    {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : Tendsto (fun n => z n / a^(k n)) atTop (𝓝 b)) :
    Tendsto (fun n : ℕ => Real.log (z n) / k n) atTop (𝓝 (Real.log a)) := by
  have hh := ((Real.continuousAt_log hb).tendsto.comp h).mul
    ((tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hk)
  apply (show Tendsto (fun n : ℕ => Real.log (z n / a^(k n)) * (k n : ℝ)⁻¹ + Real.log a)
    atTop (𝓝 (Real.log a)) by simpa using hh.add_const (Real.log a)).congr'
  filter_upwards [h.eventually (isOpen_ne.mem_nhds hb), hk.eventually (eventually_gt_atTop 0)]
    with n hn hn'
  have hz : z n ≠ 0 := fun e => hn (by simp [e])
  rw [Real.log_div hz (pow_ne_zero _ ha), Real.log_pow]
  field_simp [Nat.cast_ne_zero.mpr hn'.ne']
  ring

/-- For an arbitrary entrywise positive transfer matrix the positive Perron root
is simple, and the relative periodic partition error is bounded by a geometric sequence. -/
theorem perron_thermodynamic_limit [NeZero q] (T : Matrix (Fin q) (Fin q) ℝ)
    (hT : ∀ i j, 0 < T i j) :
    ∃ p c : ℝ, 0 < p ∧ T.charpoly.rootMultiplicity p = 1 ∧
      (∀ z, ComplexEigenvalue T z → z ≠ (p : ℂ) → ‖z‖ < p) ∧
      0 < c ∧ c < 1 ∧
      (∀ n, |partition T n / p^(n+1) - 1| ≤ (q+1 : ℝ) * c^(n+1)) ∧
      Tendsto (fun n => partition T n / p^(n+1)) atTop (𝓝 1) ∧
      Tendsto (fun n => Real.log (partition T n) / (n+1)) atTop (𝓝 (Real.log p)) := by
  obtain ⟨p, v, u, hp, hv, hu, he, hl, hs, hg, _⟩ := modelAssumptions_bridge
    (A := T) ⟨fun i j => (hT i j).le, 1, one_pos, by simpa using hT⟩
  obtain ⟨c, hc, hc', hb⟩ := normalized_trace_bound hT hp hv hu he hl
  have h : Tendsto (fun n : ℕ => (T^n).trace / p^n) atTop (𝓝 1) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have H := (tendsto_pow_atTop_nhds_zero_of_lt_one hc.le hc').const_mul (q+1 : ℝ)
    filter_upwards [H.eventually (gt_mem_nhds (by simpa using hε))] with n hn
    exact (hb n).trans_lt hn
  refine ⟨p, c, hp, hs, hg, hc, hc', ?_, ?_, ?_⟩
  · simpa only [partition_trace] using fun n => hb (n+1)
  · simpa only [partition_trace, Function.comp_def] using h.comp (tendsto_add_atTop_nat 1)
  · simpa [Function.comp_def, partition_trace] using
      (log_rate (k := id) tendsto_id hp.ne' one_ne_zero h).comp (tendsto_add_atTop_nat 1)

theorem boltzmann_free_energy [NeZero q] {β : ℝ} (hβ : 0 < β) (E : Fin q → Fin q → ℝ) :
    let T := boltzmannTransfer β E
    ∃ p : ℝ, 0 < p ∧ T.charpoly.rootMultiplicity p = 1 ∧
      (∀ z, ComplexEigenvalue T z → z ≠ (p : ℂ) → ‖z‖ < p) ∧
      Tendsto (fun n => -(Real.log (partition T n) / (n+1)) / β) atTop
        (𝓝 (-Real.log p / β)) := by
  intro T
  obtain ⟨p, _, hp, hs, hg, _, _, _, _, h⟩ := perron_thermodynamic_limit T
    (fun i j => Real.exp_pos _)
  exact ⟨p, hp, hs, hg, h.neg.div tendsto_const_nhds hβ.ne'⟩

/-- A zero-length arc identifies its endpoints; a positive-length arc sums over
all of its interior states. -/
def arc (T : Matrix (Fin q) (Fin q) ℝ) : ℕ → Fin q → Fin q → ℝ
  | 0, a, b => if a = b then 1 else 0
  | n+1, a, b => ∑ s : Fin n → Fin q, pathWeight T a b s

private theorem arc_eq (T : Matrix (Fin q) (Fin q) ℝ) (n : ℕ) (a b : Fin q) :
    arc T n a b = (T^n) a b := by
  cases n with
  | zero => simp [arc, Matrix.one_apply]
  | succ => exact path_sum ..

/-- Gibbs expectation on a ring cut at two marked spins, separated by arcs
of lengths `r` and `k`. The denominator sums the same weights over both spins. -/
def twoPoint (T : Matrix (Fin q) (Fin q) ℝ) (O : Fin q → ℝ) (r k : ℕ) :=
  (∑ a, ∑ b, O a * O b * arc T r a b * arc T k b a) /
    (∑ a, ∑ b, arc T r a b * arc T k b a)

theorem twoPoint_trace (T : Matrix (Fin q) (Fin q) ℝ) (O : Fin q → ℝ) (r k : ℕ) :
    twoPoint T O r k = (diagonal O * T^r * diagonal O * T^k).trace / (T^(r+k)).trace := by
  have entry (a b : Fin q) :
      (diagonal O * T^r * diagonal O) a b = O a * (T^r) a b * O b := by
    rw [mul_diagonal, diagonal_mul]
  simp only [twoPoint, arc_eq, pow_add, Matrix.trace, Matrix.diag,
    Matrix.mul_apply (M := diagonal O * T^r * diagonal O), entry, Matrix.mul_apply (M := T^r)]
  congr 1
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  ring

private theorem split_ring_weight (T : Matrix (Fin q) (Fin q) ℝ) {r k : ℕ} (a b : Fin q)
    (u : Fin r → Fin q) (v : Fin k → Fin q) :
    let σ := Fin.append (Fin.cons a u) (Fin.cons b v)
    (∏ i, T (σ i) (σ (i+1))) = pathWeight T a b u * pathWeight T b a v := by
  intro σ
  rw [Fin.prod_univ_add]
  unfold pathWeight
  congr 1
  · apply prod_congr rfl
    intro i _
    simp only [σ, Fin.append_left]
    congr 1
    induction i using Fin.lastCases with
    | last =>
      have h : (Fin.last r).castAdd (k+1) + 1 = Fin.natAdd (r+1) (0 : Fin (k+1)) := by
        apply Fin.ext
        rw [Fin.val_add_one_of_lt (by simp [Fin.lt_def]; omega)]
        simp
      simp [h]
    | cast i =>
      have h : i.castSucc.castAdd (k+1) + 1 = i.succ.castAdd (k+1) := by
        apply Fin.ext
        rw [Fin.val_add_one_of_lt (by simp [Fin.lt_def]; omega)]
        rfl
      simp [h]
  · apply prod_congr rfl
    intro i _
    simp only [σ, Fin.append_right]
    congr 1
    induction i using Fin.lastCases with
    | last =>
      rw [Fin.natAdd_last, Fin.last_add_one]
      change Fin.append _ _ (Fin.castAdd (k+1) (0 : Fin (r+1))) = _
      simp
    | cast i =>
      have h : Fin.natAdd (r+1) i.castSucc + 1 = Fin.natAdd (r+1) i.succ := by
        apply Fin.ext
        rw [Fin.val_add_one_of_lt (by simp [Fin.lt_def])]
        simp [Nat.add_assoc]
      simp [h]

/-- Directly on the same configuration space as the periodic partition sum,
the insertions sample sites zero and `r+1` of a ring of `r+1+k+1` sites. -/
theorem twoPoint_configuration_sum (T : Matrix (Fin q) (Fin q) ℝ) (O : Fin q → ℝ)
    (r k : ℕ) :
    twoPoint T O (r+1) (k+1) =
      (∑ σ : Fin ((r+1)+(k+1)) → Fin q, O (σ 0) * O (σ (Fin.natAdd (r+1) 0)) *
        ∏ i, T (σ i) (σ (i+1))) / partition T (r+1+k) := by
  have denom : (∑ a, ∑ b, arc T (r+1) a b * arc T (k+1) b a) =
      partition T (r+1+k) := by
    rw [partition_trace, show r+1+k+1 = (r+1)+(k+1) by omega, pow_add]
    simp only [arc_eq, Matrix.trace, Matrix.diag, Matrix.mul_apply]
  unfold twoPoint
  rw [denom]
  congr 1
  symm
  rw [← (Fin.appendEquiv (α := Fin q) (r+1) (k+1)).sum_comp, Fintype.sum_prod_type]
  change (∑ x : Fin (r+1) → Fin q, ∑ y : Fin (k+1) → Fin q,
    O (Fin.append x y (Fin.castAdd (k+1) 0)) * O (Fin.append x y (Fin.natAdd (r+1) 0)) *
      ∏ i, T (Fin.append x y i) (Fin.append x y (i+1))) = _
  rw [sum_cons]
  apply sum_congr rfl
  intro a _
  simp_rw [sum_cons (n := k)]
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  simp only [Fin.append_left, Fin.append_right, Fin.cons_zero, split_ring_weight, arc]
  calc
    _ = ∑ u : Fin r → Fin q, (O a * O b * pathWeight T a b u) *
        (∑ v : Fin k → Fin q, pathWeight T b a v) := by
      simp only [mul_sum, mul_assoc]
    _ = _ := by rw [← sum_mul, ← mul_sum]

open Unitary

/-- In the chosen real orthonormal eigenbasis the observable has entries
`⟨vᵢ,D_O vⱼ⟩`. Columns of `U` are the eigenvectors. -/
def coupling (U : Matrix.unitaryGroup (Fin q) ℝ) (O : Fin q → ℝ) (i j : Fin q) :=
  ∑ a, (U.val a i * O a) * U.val a j

/-- Every real symmetric transfer matrix supplies the spectral data below. -/
theorem symmetric_resolution {T : Matrix (Fin q) (Fin q) ℝ} (hT : T.IsHermitian) :
    T = conjStarAlgAut ℝ _ hT.eigenvectorUnitary (diagonal hT.eigenvalues) := by
  simpa only [RCLike.ofReal_real_eq_id, Function.id_comp] using hT.spectral_theorem

private theorem coupling_symm (U : Matrix.unitaryGroup (Fin q) ℝ) (O : Fin q → ℝ) (i j) :
    coupling U O i j = coupling U O j i := by
  apply sum_congr rfl
  intro a _
  ring

private theorem trace_conj (U : Matrix.unitaryGroup (Fin q) ℝ) (A : Matrix (Fin q) (Fin q) ℝ) :
    (conjStarAlgAut ℝ _ U A).trace = A.trace := by
  rw [conjStarAlgAut_apply, trace_mul_cycle, coe_star_mul_self, one_mul]

section Spectrum
variable {T : Matrix (Fin q) (Fin q) ℝ} {U : Matrix.unitaryGroup (Fin q) ℝ} {l : Fin q → ℝ}
variable (hT : T = conjStarAlgAut ℝ _ U (diagonal l)) (O : Fin q → ℝ)

private theorem observable_entry (i j : Fin q) :
    ((conjStarAlgAut ℝ _ U).symm (diagonal O)) i j = coupling U O i j := by
  rw [conjStarAlgAut_symm_apply, Matrix.mul_apply]
  simp only [mul_diagonal, coupling]
  rfl

include hT

private theorem spectral_trace (n : ℕ) : (T^n).trace = ∑ i, l i ^ n := by
  rw [hT, ← map_pow, trace_conj, diagonal_pow, trace_diagonal]
  rfl

/-- The exact relative finite-size correction in an orthonormal eigenbasis. -/
theorem partition_spectral_remainder {m : Fin q} (hm : l m ≠ 0) (n : ℕ) :
    partition T n / l m^(n+1) - 1 = ∑ j ∈ univ.erase m, (l j / l m)^(n+1) := by
  rw [partition_trace, spectral_trace hT, sum_div, ← sum_erase_add _ _ (mem_univ m)]
  simp [div_pow, hm]

/-- The finite ring spectral numerator. Both marked spins use the same real
diagonal observable, so the two matrix elements multiply to a square. -/
theorem twoPoint_spectral (r k : ℕ) :
    twoPoint T O r k =
      (∑ i, (∑ j, coupling U O i j ^ 2 * l j ^ r) * l i ^ k) /
        (∑ i, l i ^ r * l i ^ k) := by
  let F := conjStarAlgAut ℝ _ U
  let W := F.symm (diagonal O)
  have hD : diagonal O = F W := (F.apply_symm_apply _).symm
  rw [twoPoint_trace, spectral_trace hT, hD, hT]
  change (F W * F (diagonal l)^r * F W * F (diagonal l)^k).trace / _ = _
  rw [← map_pow, ← map_pow, ← map_mul, ← map_mul, ← map_mul, trace_conj,
    diagonal_pow, diagonal_pow]
  simp only [pow_add]
  congr 1
  apply sum_congr rfl
  intro i _
  change ((W * diagonal (fun j => l j ^ r) * W * diagonal (fun j => l j ^ k)) : Matrix (Fin q) (Fin q) ℝ) i i = _
  rw [mul_diagonal]
  congr 1
  rw [Matrix.mul_apply]
  apply sum_congr rfl
  intro j _
  rw [mul_diagonal]
  change W i j * l j ^ r * W j i = _
  rw [show W i j = _ from observable_entry O i j, show W j i = _ from observable_entry O j i,
    coupling_symm U O j i]
  ring

/-- One marked spin, before subtracting the square of its mean. -/
def onePoint (A : Matrix (Fin q) (Fin q) ℝ) (obs : Fin q → ℝ) (n : ℕ) :=
  (diagonal obs * A^n).trace / (A^n).trace

private theorem onePoint_spectral (k : ℕ) :
    onePoint T O k = (∑ i, coupling U O i i * l i^k) / ∑ i, l i^k := by
  let F := conjStarAlgAut ℝ _ U
  let W := F.symm (diagonal O)
  unfold onePoint
  rw [spectral_trace hT, show diagonal O = F W from (F.apply_symm_apply _).symm, hT]
  change (F W * F (diagonal l)^k).trace / _ = _
  rw [← map_pow, ← map_mul, trace_conj, diagonal_pow]
  congr 1
  apply sum_congr rfl
  intro i _
  change ((W * diagonal (fun j => l j ^ k)) : Matrix (Fin q) (Fin q) ℝ) i i = _
  rw [mul_diagonal]
  exact congrArg (· * l i^k) (observable_entry O i i)

end Spectrum

private theorem dominant_sum {l : Fin q → ℝ} (s : Finset (Fin q)) {m : Fin q}
    (hm : m ∈ s) (hne : l m ≠ 0) (hg : ∀ i ∈ s, i ≠ m → |l i| < |l m|)
    (f : Fin q → ℝ) :
    Tendsto (fun n : ℕ => ∑ i ∈ s, f i * (l i / l m)^n) atTop (𝓝 (f m)) := by
  have h (i) (hi : i ∈ s) : Tendsto (fun n : ℕ => f i * (l i / l m)^n) atTop
      (𝓝 (if i = m then f m else 0)) := by
    by_cases he : i = m
    · subst i
      simp [hne]
    · have hlt : |l i / l m| < 1 := by
        rw [abs_div, div_lt_one (abs_pos.mpr hne)]
        exact hg i hi he
      simpa [he] using (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hlt).const_mul (f i)
  simpa [hm] using tendsto_finsetSum s h

private theorem spectral_ratio_limit {l : Fin q → ℝ} {m : Fin q}
    (hp : 0 < l m) (hg : ∀ i, i ≠ m → |l i| < l m)
    (f g : Fin q → ℝ) (hgm : g m ≠ 0) :
    Tendsto (fun n : ℕ => (∑ i, f i * l i^n) / ∑ i, g i * l i^n)
      atTop (𝓝 (f m / g m)) := by
  have gap (i : Fin q) (_ : i ∈ univ) (hi : i ≠ m) : |l i| < |l m| := by
    simpa [abs_of_pos hp] using hg i hi
  have H := (dominant_sum univ (mem_univ m) hp.ne' gap f).div
    (dominant_sum univ (mem_univ m) hp.ne' gap g) hgm
  apply H.congr
  intro n
  simp only [Pi.div_apply, div_pow, ← mul_div_assoc, ← sum_div]
  rw [div_div_div_cancel_right₀ (pow_ne_zero _ hp.ne')]

/-- The connected bulk correlation with the Perron mode removed. -/
def connected (U : Matrix.unitaryGroup (Fin q) ℝ) (l O : Fin q → ℝ) (m : Fin q) (r : ℕ) :=
  ∑ j ∈ univ.erase m, coupling U O m j ^ 2 * (l j / l m)^r

/-- At fixed separation, increasing the complementary arc takes the ring to
the thermodynamic limit. The subtracted mean is the finite-ring one-point average. -/
theorem connected_limit {T : Matrix (Fin q) (Fin q) ℝ} {U : Matrix.unitaryGroup (Fin q) ℝ}
    {l : Fin q → ℝ} (hT : T = conjStarAlgAut ℝ _ U (diagonal l)) (O : Fin q → ℝ)
    {m : Fin q} (hp : 0 < l m) (hg : ∀ i, i ≠ m → |l i| < l m) (r : ℕ) :
    Tendsto (fun k => twoPoint T O r k - onePoint T O (r+k)^2)
      atTop (𝓝 (connected U l O m r)) := by
  have h1 : Tendsto (onePoint T O) atTop (𝓝 (coupling U O m m)) := by
    change Tendsto (fun k => onePoint T O k) _ _
    simpa only [onePoint_spectral hT O, one_mul, div_one] using
      spectral_ratio_limit hp hg (fun i => coupling U O i i) (fun _ => 1) one_ne_zero
  have h2 := spectral_ratio_limit hp hg (fun i => ∑ j, coupling U O i j ^ 2 * l j^r)
    (fun i => l i^r) (pow_ne_zero _ hp.ne')
  have h2' : Tendsto (twoPoint T O r) atTop
      (𝓝 ((∑ j, coupling U O m j ^ 2 * l j^r) / l m^r)) := by
    change Tendsto (fun k => twoPoint T O r k) _ _
    simpa only [twoPoint_spectral hT O] using h2
  have H := h2'.sub ((h1.comp (tendsto_add_atTop_nat r)).pow 2)
  have eqL : (∑ j, coupling U O m j ^ 2 * l j^r) / l m^r - coupling U O m m ^ 2 =
      connected U l O m r := by
    rw [sum_div, ← sum_erase_add _ _ (mem_univ m)]
    simp [connected, div_pow, mul_div_assoc, hp.ne']
  simpa only [eqL, Function.comp_def, Nat.add_comm r, Pi.sub_apply] using H

/-- Correlation length in lattice spacings. -/
def correlationLength (p t : ℝ) := (Real.log (p / |t|))⁻¹

/-- The envelope holds even when opposite-sign modes of the same magnitude cancel. -/
theorem connected_bound (U : Matrix.unitaryGroup (Fin q) ℝ) (l O : Fin q → ℝ)
    (m : Fin q) {b : ℝ} (hp : 0 < l m) (hb : ∀ j, j ≠ m → |l j| ≤ b) (r : ℕ) :
    |connected U l O m r| ≤ (∑ j ∈ univ.erase m, coupling U O m j ^ 2) * (b / l m)^r := by
  unfold connected
  refine (abs_sum_le_sum_abs ..).trans ?_
  rw [sum_mul]
  apply sum_le_sum
  intro j hj
  rw [abs_mul, abs_of_nonneg (sq_nonneg _), abs_pow, abs_div, abs_of_pos hp]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right
      (hb j (mem_erase.mp hj).1) hp.le) _) (sq_nonneg _)

/-- Coefficient at the largest subleading modulus, for separations of parity
`d`. At even separations all squared couplings add; at odd ones their signs
are those of the eigenvalues. -/
def parityAmplitude (U : Matrix.unitaryGroup (Fin q) ℝ) (l O : Fin q → ℝ)
    (m : Fin q) (b : ℝ) (d : Fin 2) :=
  ∑ j ∈ univ.erase m, if |l j| = b then coupling U O m j ^ 2 * (l j / b)^d.val else 0

/-- If both signs occur at the subleading modulus, the exact amplitude on each
parity subsequence determines whether that subsequence retains the leading mode. -/
theorem connected_parity_amplitude (U : Matrix.unitaryGroup (Fin q) ℝ) (l O : Fin q → ℝ)
    (m : Fin q) {b : ℝ} (hb : 0 < b) (hp : 0 < l m)
    (hg : ∀ j, j ≠ m → coupling U O m j ≠ 0 → |l j| ≤ b) (d : Fin 2) :
    Tendsto (fun n : ℕ => connected U l O m (2*n+d.val) / (b/l m)^(2*n+d.val))
      atTop (𝓝 (parityAmplitude U l O m b d)) := by
  have term (j : Fin q) (hj : j ∈ univ.erase m) :
      Tendsto (fun n : ℕ => coupling U O m j ^ 2 * (l j / b)^(2*n+d.val)) atTop
        (𝓝 (if |l j| = b then coupling U O m j ^ 2 * (l j / b)^d.val else 0)) := by
    by_cases he : |l j| = b
    · have hs : (l j / b)^2 = 1 := by
        rw [← sq_abs, abs_div, abs_of_pos hb, he, div_self hb.ne', one_pow]
      simp [pow_add, pow_mul, hs, he]
    by_cases hz : coupling U O m j = 0
    · simp [hz, he]
    have hlt : |l j / b| < 1 := by
      rw [abs_div, abs_of_pos hb, div_lt_one hb]
      exact lt_of_le_of_ne (hg j (mem_erase.mp hj).1 hz) he
    have hk : Tendsto (fun n : ℕ => 2*n+d.val) atTop atTop :=
      tendsto_atTop.mpr fun a => eventually_atTop.mpr ⟨a, fun n hn => by omega⟩
    simpa [he, Function.comp_def] using
      ((tendsto_pow_atTop_nhds_zero_of_abs_lt_one hlt).comp hk).const_mul (coupling U O m j ^ 2)
  apply (tendsto_finsetSum _ term).congr
  intro n
  simp only [connected, sum_div]
  apply sum_congr rfl
  intro j _
  rw [mul_div_assoc, ← div_pow, div_div_div_cancel_right₀ hp.ne']

theorem correlation_length_of_parity_amplitudes (U : Matrix.unitaryGroup (Fin q) ℝ)
    (l O : Fin q → ℝ) (m : Fin q) {b : ℝ} (hb : 0 < b) (hp : b < l m)
    (hg : ∀ j, j ≠ m → coupling U O m j ≠ 0 → |l j| ≤ b)
    (ha : ∀ d : Fin 2, parityAmplitude U l O m b d ≠ 0) :
    0 < correlationLength (l m) b ∧
    Tendsto (fun r : ℕ => -Real.log |connected U l O m r| / r) atTop
      (𝓝 (1 / correlationLength (l m) b)) := by
  have hm := hb.trans hp
  let f (r : ℕ) := -Real.log |connected U l O m r| / r
  have hd (d : Fin 2) : Tendsto (fun n : ℕ => f (2*n+d.val)) atTop
      (𝓝 (1 / correlationLength (l m) b)) := by
    have hk : Tendsto (fun n : ℕ => 2*n+d.val) atTop atTop :=
      tendsto_atTop.mpr fun a => eventually_atTop.mpr ⟨a, fun n hn => by omega⟩
    have H := (log_rate hk (div_ne_zero hb.ne' hm.ne') (ha d)
      (connected_parity_amplitude U l O m hb hm hg d)).neg
    simpa [f, correlationLength, abs_of_pos hb, neg_div, Real.log_div hb.ne' hm.ne',
      Real.log_div hm.ne' hb.ne'] using H
  refine ⟨by simpa [correlationLength, abs_of_pos hb] using Real.log_pos ((one_lt_div hb).mpr hp), ?_⟩
  change Tendsto f _ _
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨e, he⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp (hd 0)) ε hε)
  obtain ⟨o, ho⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp (hd 1)) ε hε)
  refine eventually_atTop.mpr ⟨2*(e+o), fun n hn => ?_⟩
  by_cases h : n % 2 = 0
  · simpa only [Fin.val_zero, show 2*(n/2)+0 = n by omega] using he (n/2) (by omega)
  · simpa only [Fin.val_one, show 2*(n/2)+1 = n by omega] using ho (n/2) (by omega)

/-- A coupled subleading eigenvalue gives the logarithmic decay rate. Repeated
copies of the same eigenvalue add their squared couplings. A coupled eigenvalue
of the opposite sign at exactly the same modulus can cancel on odd separations. -/
theorem correlation_length_rate (U : Matrix.unitaryGroup (Fin q) ℝ) (l O : Fin q → ℝ)
    {m s : Fin q} (hsm : s ≠ m) (hs : 0 < |l s|) (hp : |l s| < l m)
    (hw : coupling U O m s ≠ 0)
    (hg : ∀ j, j ≠ m → l j ≠ l s → coupling U O m j ≠ 0 → |l j| < |l s|) :
    0 < correlationLength (l m) (l s) ∧
    Tendsto (fun r : ℕ => -Real.log |connected U l O m r| / r) atTop
      (𝓝 (1 / correlationLength (l m) (l s))) := by
  have hm := hs.trans hp
  have hsn := abs_pos.mp hs
  let A (j : Fin q) := if l j = l s then coupling U O m j ^ 2 else 0
  have hA : 0 < ∑ j ∈ univ.erase m, A j := by
    apply sum_pos'
    · intro j _
      dsimp [A]
      split <;> positivity
    · exact ⟨s, mem_erase.mpr ⟨hsm, mem_univ _⟩, by simpa [A] using sq_pos_of_ne_zero hw⟩
  have term (j) (hj : j ∈ univ.erase m) :
      Tendsto (fun r : ℕ => coupling U O m j ^ 2 * (l j / l s)^r) atTop (𝓝 (A j)) := by
    by_cases he : l j = l s
    · simp [he, hsn, A]
    by_cases hz : coupling U O m j = 0
    · simp [hz, he, A]
    have hlt : |l j / l s| < 1 := by
      rw [abs_div, div_lt_one hs]
      exact hg j (mem_erase.mp hj).1 he hz
    simpa [A, he] using (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hlt).const_mul
      (coupling U O m j ^ 2)
  have h : Tendsto (fun r : ℕ => connected U l O m r / (l s / l m)^r) atTop
      (𝓝 (∑ j ∈ univ.erase m, A j)) := by
    apply (tendsto_finsetSum _ term).congr
    intro r
    simp only [connected, sum_div]
    apply sum_congr rfl
    intro j _
    rw [mul_div_assoc, ← div_pow, div_div_div_cancel_right₀ hm.ne']
  have H := (log_rate (k := id) tendsto_id (div_ne_zero hsn hm.ne') hA.ne' h).neg
  have hlog := Real.log_pos ((one_lt_div hs).mpr hp)
  refine ⟨inv_pos.mpr hlog, ?_⟩
  simpa [correlationLength, Real.log_div hsn hm.ne', Real.log_div hm.ne' hs.ne',
    neg_div, Real.log_abs] using H

/-- Even and odd normalized spin eigenvectors, in that order. -/
def isingBasis : Matrix.unitaryGroup (Fin 2) ℝ :=
  let a := Real.sqrt 2 / 2
  ⟨!![a, a; a, -a], by
    apply Matrix.mem_unitaryGroup_iff.mpr
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [a, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_eq_conjTranspose,
        Matrix.one_apply] <;> nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]⟩

/-- In zero field these are the very same characteristic roots used by
`Chemlib.StatisticalMechanics.IsingChain.partition_eigenvalues`. -/
theorem ising_eigenvalues (β J : ℝ) :
    Chemlib.StatisticalMechanics.IsingChain.plus β J 0 = 2 * Real.cosh (β*J) ∧
    Chemlib.StatisticalMechanics.IsingChain.minus β J 0 = 2 * Real.sinh (β*J) := by
  simp [Chemlib.StatisticalMechanics.IsingChain.plus, Chemlib.StatisticalMechanics.IsingChain.minus, Chemlib.StatisticalMechanics.IsingChain.center, Chemlib.StatisticalMechanics.IsingChain.radius,
    ← Real.exp_half, Real.cosh_eq, Real.sinh_eq]
  ring_nf
  trivial

def isingSpectrum (x : ℝ) : Fin 2 → ℝ := ![2 * Real.cosh x, 2 * Real.sinh x]

theorem ising_resolution (β J : ℝ) :
    Chemlib.StatisticalMechanics.IsingChain.transfer β J 0 = conjStarAlgAut ℝ _ isingBasis (diagonal (isingSpectrum (β*J))) := by
  rw [conjStarAlgAut_apply]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [isingBasis, isingSpectrum, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal, Matrix.vecHead, Matrix.vecTail,
      Matrix.star_eq_conjTranspose, Chemlib.StatisticalMechanics.IsingChain.transfer, Chemlib.StatisticalMechanics.IsingChain.bond, Chemlib.StatisticalMechanics.IsingChain.spin,
      Real.sinh_eq, Real.cosh_eq] <;>
    ring_nf <;> norm_num <;> ring

theorem ising_spin_coupling :
    coupling isingBasis Chemlib.StatisticalMechanics.IsingChain.spin 0 0 = 0 ∧
    coupling isingBasis Chemlib.StatisticalMechanics.IsingChain.spin 0 1 = 1 := by
  norm_num [coupling, isingBasis, Chemlib.StatisticalMechanics.IsingChain.spin, Fin.sum_univ_two]
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

theorem ising_connected (β J : ℝ) (r : ℕ) :
    connected isingBasis (isingSpectrum (β*J)) Chemlib.StatisticalMechanics.IsingChain.spin 0 r = Real.tanh (β*J)^r := by
  have he : (univ : Finset (Fin 2)).erase 0 = {1} := by decide
  simp [connected, he, ising_spin_coupling.2, isingSpectrum, Real.tanh_eq_sinh_div_cosh,
    mul_div_mul_left _ _ (two_ne_zero' ℝ)]

/-- For the ferromagnetic chain the eigenvalue ratio is coth(βJ), and the
normalized spin flip between the two eigenvectors has unit matrix element. -/
theorem ising_correlation_length (β J : ℝ) (hx : 0 < β*J) :
    let ξ := (Real.log (Real.cosh (β*J) / Real.sinh (β*J)))⁻¹
    0 < ξ ∧ Tendsto (fun r : ℕ =>
      -Real.log |connected isingBasis (isingSpectrum (β*J)) Chemlib.StatisticalMechanics.IsingChain.spin 0 r| / r)
        atTop (𝓝 (1 / ξ)) := by
  let x := β*J
  have hs : 0 < 2 * Real.sinh x := mul_pos (by norm_num) (Real.sinh_pos_iff.mpr hx)
  have hg : |isingSpectrum x 1| < isingSpectrum x 0 := by
    change |2 * Real.sinh x| < 2 * Real.cosh x
    rw [abs_of_pos hs]
    linarith [Real.cosh_sub_sinh (x := x), Real.exp_pos (-x)]
  have H := correlation_length_rate isingBasis (isingSpectrum x) Chemlib.StatisticalMechanics.IsingChain.spin
    (m := 0) (s := 1) (by decide) (abs_pos.mpr hs.ne') hg
    (by rw [ising_spin_coupling.2]; norm_num) (by
      intro j hj hjs _
      fin_cases j <;> simp_all)
  simpa [correlationLength, isingSpectrum, abs_of_pos hs, x, mul_div_mul_left _ _ (two_ne_zero' ℝ)] using H

end
end FormalChem.StatisticalMechanics.TransferMatrix
