import Chemlib.StatisticalMechanics.MicrocanonicalEnsemble
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.SpecialFunctions.Stirling

/-!
# Equivalence of microcanonical and canonical ensembles

Energies are measured in fixed units, and entropies per particle are in units
of Boltzmann's constant. For independent finite systems the log partition
function generates the actual mean and variance on the product state space.
For a general finite spectrum the saddle-point estimate is at an occupied
level of maximal Gibbs weight. The binary lattice gas has an explicit
entropy at every filling fraction, including zero and one.

Reference: T. L. Hill, *Statistical Mechanics*, Chapter 2 (1956).
-/

namespace FormalChem.StatisticalMechanics.EnsembleEquivalence

noncomputable section

open Filter Real Chemlib.StatisticalMechanics.MicrocanonicalEnsemble
open scoped Topology

section Canonical

variable {α : Type*} [Fintype α] [Nonempty α] (E : α → ℝ)

/-- Unnormalized canonical sum of an observable. -/
def weightedSum (f : α → ℝ) (b : ℝ) : ℝ := ∑ i, f i * exp (-b * E i)

def partition (b : ℝ) : ℝ := ∑ i, exp (-b * E i)

def meanEnergy (b : ℝ) : ℝ := weightedSum E E b / partition E b

def variance (b : ℝ) : ℝ :=
  weightedSum E (fun i => (E i - meanEnergy E b) ^ 2) b / partition E b

private theorem partition_pos (b : ℝ) : 0 < partition E b :=
  Finset.sum_pos (fun _ _ => exp_pos _) Finset.univ_nonempty

omit [Nonempty α] in
private theorem weighted_deriv (f : α → ℝ) (b : ℝ) :
    HasDerivAt (weightedSum E f) (-weightedSum E (fun i => f i * E i) b) b := by
  unfold weightedSum
  rw [← Finset.sum_neg_distrib]
  apply HasDerivAt.fun_sum
  intro i _
  convert (((hasDerivAt_id b).neg.mul_const (E i)).exp.const_mul (f i)) using 1 <;>
    simp [Pi.neg_apply]
  ring

omit [Nonempty α] in
private theorem partition_deriv (b : ℝ) :
    HasDerivAt (partition E) (-weightedSum E E b) b := by
  have hd := weighted_deriv E (fun _ => 1) b
  rw [show weightedSum E (fun _ => 1) = partition E by funext t; simp [weightedSum, partition]] at hd
  simpa only [one_mul] using hd

theorem logPartition_hasDerivAt (b : ℝ) :
    HasDerivAt (fun t => log (partition E t)) (-meanEnergy E b) b := by
  simpa [meanEnergy, neg_div] using (partition_deriv E b).log (partition_pos E b).ne'

private theorem variance_moments (b : ℝ) :
    variance E b = weightedSum E (fun i => E i ^ 2) b / partition E b - meanEnergy E b ^ 2 := by
  have expand (i : α) : (E i - meanEnergy E b) ^ 2 * exp (-b * E i) =
      E i ^ 2 * exp (-b * E i) - 2 * meanEnergy E b * (E i * exp (-b * E i)) +
        meanEnergy E b ^ 2 * exp (-b * E i) := by ring
  simp only [variance, weightedSum, expand, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum]
  change (weightedSum E (fun i => E i ^ 2) b - 2 * meanEnergy E b * weightedSum E E b + meanEnergy E b ^ 2 * partition E b) /
      partition E b = weightedSum E (fun i => E i ^ 2) b / partition E b - meanEnergy E b ^ 2
  unfold meanEnergy
  field_simp [(partition_pos E b).ne']
  ring

theorem meanEnergy_hasDerivAt (b : ℝ) :
    HasDerivAt (meanEnergy E) (-variance E b) b := by
  convert (weighted_deriv E E b).div (partition_deriv E b) (partition_pos E b).ne' using 1
  · rfl
  rw [variance_moments]
  simp only [sq, meanEnergy]
  field_simp [(partition_pos E b).ne']
  ring

theorem logPartition_second_deriv (b : ℝ) :
    deriv (deriv (fun t => log (partition E t))) b = variance E b := by
  rw [show deriv (fun t => log (partition E t)) = fun t => -meanEnergy E t from
    funext fun t => (logPartition_hasDerivAt E t).deriv]
  simpa using (meanEnergy_hasDerivAt E b).neg.deriv

/-- Heat capacity at fixed volume, with β = 1/(kT). -/
def heatCapacity (k T : ℝ) : ℝ := deriv (fun t => meanEnergy E (k * t)⁻¹) T

theorem fluctuation_heatCapacity {k T : ℝ} (hk : 0 < k) (hT : 0 < T) :
    variance E (k * T)⁻¹ = k * T ^ 2 * heatCapacity E k T := by
  have h := (meanEnergy_hasDerivAt E (k * T)⁻¹).comp T
    (((hasDerivAt_id T).const_mul k).inv (mul_pos hk hT).ne')
  rw [heatCapacity, show deriv (fun t => meanEnergy E (k * t)⁻¹) T = _ from h.deriv]
  simp only [id_eq, mul_one]
  field_simp

/-- Total energy of an ordered configuration of independent sites. -/
def totalEnergy (N : ℕ) (x : Fin N → α) : ℝ := ∑ j, E (x j)

omit [Nonempty α] in
theorem partition_product (N : ℕ) (b : ℝ) :
    partition (totalEnergy E N) b = partition E b ^ N := by
  classical
  simp only [partition, totalEnergy, Finset.mul_sum, Real.exp_sum]
  rw [← Fintype.prod_sum (fun (_ : Fin N) (i : α) => exp (-b * E i))]
  simp

theorem meanEnergy_product (N : ℕ) (b : ℝ) :
    meanEnergy (totalEnergy E N) b = N * meanEnergy E b := by
  have h := (logPartition_hasDerivAt (totalEnergy E N) b).deriv
  simp only [partition_product, Real.log_pow] at h
  linarith [((logPartition_hasDerivAt E b).const_mul (N : ℝ)).deriv]

theorem variance_product (N : ℕ) (b : ℝ) :
    variance (totalEnergy E N) b = N * variance E b := by
  have h := (meanEnergy_hasDerivAt (totalEnergy E N) b).deriv
  rw [show meanEnergy (totalEnergy E N) = fun t => N * meanEnergy E t from
    funext (meanEnergy_product E N)] at h
  linarith [((meanEnergy_hasDerivAt E b).const_mul (N : ℝ)).deriv]

theorem relative_width (N : ℕ) (b : ℝ) (hu : meanEnergy E b ≠ 0) (hN : 0 < N) :
    √(variance (totalEnergy E N) b) / |meanEnergy (totalEnergy E N) b| =
      (√(variance E b) / |meanEnergy E b|) / √(N : ℝ) := by
  rw [variance_product, meanEnergy_product, Real.sqrt_mul (Nat.cast_nonneg N), abs_mul,
    abs_of_nonneg (Nat.cast_nonneg N)]
  have hn : 0 < (N : ℝ) := by exact_mod_cast hN
  field_simp [hn.ne', (Real.sqrt_pos.2 hn).ne', abs_ne_zero.mpr hu]
  rw [Real.sq_sqrt hn.le, mul_comm]

theorem relative_width_tendsto (b : ℝ) (hu : meanEnergy E b ≠ 0) :
    Tendsto (fun N => √(variance (totalEnergy E N) b) / |meanEnergy (totalEnergy E N) b|)
      atTop (𝓝 0) := by
  refine (tendsto_const_nhds (x := √(variance E b) / |meanEnergy E b|) |>.div_atTop
    (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN using (relative_width E N b hu hN).symm

/-- Canonical probability that the empirical energy deviates by at least ε. -/
def deviationProbability (N : ℕ) (b ε : ℝ) : ℝ :=
  (∑ x : Fin N → α, if ε ≤ |totalEnergy E N x / N - meanEnergy E b| then
    exp (-b * totalEnergy E N x) else 0) / partition (totalEnergy E N) b

theorem chebyshev_density {N : ℕ} (hN : 0 < N) (b : ℝ) {ε : ℝ} (hε : 0 < ε) :
    deviationProbability E N b ε ≤ variance E b / (N * ε ^ 2) := by
  let A := totalEnergy E N
  have hn : 0 < (N : ℝ) := by exact_mod_cast hN
  have hm : meanEnergy A b = N * meanEnergy E b := meanEnergy_product E N b
  have hv := variance_product E N b
  change variance A b = _ at hv
  rw [variance, div_eq_iff (partition_pos A b).ne'] at hv
  have bound (x : Fin N → α) :
      (if ε ≤ |A x / N - meanEnergy E b| then exp (-b * A x) else 0) * ((N : ℝ) * ε) ^ 2
      ≤ (A x - meanEnergy A b) ^ 2 * exp (-b * A x) := by
    split_ifs with hx
    · have ha : (N : ℝ) * ε ≤ |A x - meanEnergy A b| := by
        have he : A x / N - meanEnergy E b = (A x - meanEnergy A b) / N := by
          rw [hm]; field_simp
        rw [he, abs_div, abs_of_pos hn, le_div_iff₀ hn] at hx
        linarith
      have hs := sq_le_sq' (by linarith [abs_nonneg (A x - meanEnergy A b), mul_pos hn hε] :
        -|A x - meanEnergy A b| ≤ (N : ℝ) * ε) ha
      rw [sq_abs] at hs
      simpa [mul_comm] using mul_le_mul_of_nonneg_right hs (exp_pos _).le
    · rw [zero_mul]; positivity
  have h := Finset.sum_le_sum (fun x (_ : x ∈ Finset.univ) => bound x)
  rw [← Finset.sum_mul] at h
  change _ ≤ weightedSum A (fun x => (A x - meanEnergy A b) ^ 2) b at h
  rw [hv] at h
  unfold deviationProbability
  change _ / partition A b ≤ _
  apply (div_le_div_iff₀ (partition_pos A b) (mul_pos hn (sq_pos_of_pos hε))).2
  apply le_of_mul_le_mul_left (a := (N : ℝ)) _ hn
  nlinarith only [h]

theorem chebyshev_tendsto (b : ℝ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun N => deviationProbability E N b ε) atTop (𝓝 0) := by
  have hp (N : ℕ) : 0 ≤ deviationProbability E N b ε := by
    unfold deviationProbability
    apply div_nonneg _ (partition_pos _ _).le
    exact Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
  apply squeeze_zero' (Eventually.of_forall hp) (g := fun N : ℕ => variance E b / (N * ε ^ 2))
  · filter_upwards [eventually_gt_atTop 0] with N hN using chebyshev_density E hN b hε
  · exact tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_mul_const (sq_pos_of_pos hε))

/-- Gibbs–Shannon entropy of the normalized canonical weights (in nats). -/
def canonicalEntropy (b : ℝ) : ℝ :=
  -∑ i, (exp (-b * E i) / partition E b) * log (exp (-b * E i) / partition E b)

/-- Helmholtz free energy; on a single site this is the free energy density. -/
def freeEnergy (b : ℝ) : ℝ := -log (partition E b) / b

theorem canonical_entropy_formula (b : ℝ) :
    canonicalEntropy E b = log (partition E b) + b * meanEnergy E b := by
  have hz := (partition_pos E b).ne'
  have term (i : α) : exp (-b * E i) / partition E b * log (exp (-b * E i) / partition E b) =
      ((-b) * (E i * exp (-b * E i)) - log (partition E b) * exp (-b * E i)) / partition E b := by
    rw [log_div (exp_pos _).ne' hz, log_exp]
    ring
  simp only [canonicalEntropy, term, ← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum]
  change -((-b * weightedSum E E b - log (partition E b) * partition E b) / partition E b) = _
  unfold meanEnergy
  field_simp
  ring

theorem canonical_entropy_density {N : ℕ} (hN : 0 < N) (b : ℝ) :
    canonicalEntropy (totalEnergy E N) b / N = canonicalEntropy E b := by
  rw [canonical_entropy_formula, canonical_entropy_formula, partition_product, log_pow,
    meanEnergy_product]
  field_simp

omit [Nonempty α] in
theorem free_energy_density {N : ℕ} (hN : 0 < N) (b : ℝ) :
    freeEnergy (totalEnergy E N) b / N = freeEnergy E b := by
  rw [freeEnergy, freeEnergy, partition_product, log_pow]
  have hn : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  ring_nf
  simp [hn, mul_comm, mul_left_comm]

theorem heat_capacity_density {N : ℕ} (hN : 0 < N) {k T : ℝ} (hk : 0 < k) (hT : 0 < T) :
    heatCapacity (totalEnergy E N) k T / N = heatCapacity E k T := by
  have h := variance_product E N (k * T)⁻¹
  rw [fluctuation_heatCapacity _ hk hT, fluctuation_heatCapacity _ hk hT] at h
  apply (div_eq_iff (Nat.cast_ne_zero.mpr hN.ne')).2
  apply mul_left_cancel₀ (mul_pos hk (sq_pos_of_pos hT)).ne'
  linarith only [h]

end Canonical

section Spectrum

/-- A spectrum lists each occupied energy once. Multiplicities count the
microstates in the corresponding energy shell. -/
def levelWeight (Ω : ℝ → ℕ) (b e : ℝ) : ℝ := Ω e * exp (-b * e)

def levelPartition (L : Finset ℝ) (Ω : ℝ → ℕ) (b : ℝ) : ℝ :=
  ∑ e ∈ L, levelWeight Ω b e

private theorem weight_pos {Ω : ℝ → ℕ} {b e : ℝ} (h : 0 < Ω e) : 0 < levelWeight Ω b e :=
  mul_pos (by exact_mod_cast h) (exp_pos _)

private theorem log_weight {Ω : ℝ → ℕ} {b e : ℝ} (h : 0 < Ω e) :
    log (levelWeight Ω b e) = log (Ω e) - b * e := by
  rw [levelWeight, log_mul (by exact_mod_cast h.ne') (exp_pos _).ne', log_exp]
  ring

private theorem weight_le {L : Finset ℝ} {e : ℝ} (Ω : ℝ → ℕ) (b : ℝ) (he : e ∈ L) :
    levelWeight Ω b e ≤ levelPartition L Ω b :=
  Finset.single_le_sum (f := levelWeight Ω b) (fun i _ => by unfold levelWeight; positivity) he

theorem legendre_bound {L : Finset ℝ} {Ω : ℝ → ℕ} {e : ℝ} (he : e ∈ L)
    (hΩ : 0 < Ω e) (b : ℝ) : log (Ω e) ≤ log (levelPartition L Ω b) + b * e := by
  have h := log_le_log (weight_pos hΩ) (weight_le Ω b he)
  rw [log_weight hΩ] at h
  linarith

theorem shellEntropy_legendre_bound {α : Type*} (states : Finset α) (E : α → ℝ)
    {L : Finset ℝ} {e : ℝ} (he : e ∈ L) (hs : (energyShell states E e).Nonempty) (b : ℝ) :
    shellEntropy 1 (energyShell states E e) ≤
      log (levelPartition L (fun t => (energyShell states E t).card) b) + b * e := by
  rw [boltzmann_entropy hs, one_mul]
  exact legendre_bound he hs.card_pos b

theorem exists_dominant_level {L : Finset ℝ} (hL : L.Nonempty) (Ω : ℝ → ℕ) (b : ℝ) :
    ∃ e ∈ L, (∀ t ∈ L, levelWeight Ω b t ≤ levelWeight Ω b e) ∧
      levelPartition L Ω b / L.card ≤ levelWeight Ω b e := by
  obtain ⟨e, he, hm⟩ := L.exists_max_image (levelWeight Ω b) hL
  refine ⟨e, he, hm, (div_le_iff₀ (by exact_mod_cast hL.card_pos)).2 ?_⟩
  simpa [levelPartition, nsmul_eq_mul, mul_comm] using Finset.sum_le_sum hm

private theorem log_nat_div :
    Tendsto (fun N : ℕ => log N / N) atTop (𝓝 0) := by
  simpa [Function.comp_def] using (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))

theorem polynomial_log_density {M : ℕ → ℕ} (C : ℝ) (d : ℕ) (hC : 0 < C)
    (hM : ∀ᶠ N in atTop, 0 < M N ∧ (M N : ℝ) ≤ C * (N : ℝ) ^ d) :
    Tendsto (fun N : ℕ => log (M N) / N) atTop (𝓝 0) := by
  have ht := (tendsto_const_div_atTop_nhds_zero_nat (log C)).add (log_nat_div.const_mul (d : ℝ))
  apply squeeze_zero' (g := fun N : ℕ => log C / N + d * (log N / N))
  · filter_upwards [hM] with N h
    exact div_nonneg (log_nonneg (by exact_mod_cast h.1)) (Nat.cast_nonneg _)
  · filter_upwards [hM, eventually_gt_atTop 0] with N h hN
    have hl := log_le_log (by exact_mod_cast h.1) h.2
    rw [log_mul hC.ne' (pow_ne_zero _ (Nat.cast_ne_zero.mpr hN.ne')), log_pow] at hl
    convert div_le_div_of_nonneg_right hl (Nat.cast_nonneg N) using 1
    ring
  · simpa using ht

/-- The entropy error at any level carrying at least the average level weight
is between minus the logarithm of the level count and zero. -/
theorem saddle_entropy_tendsto (L : ℕ → Finset ℝ) (Ω : ℕ → ℝ → ℕ) (e : ℕ → ℝ) (b : ℝ)
    (he : ∀ N, e N ∈ L N) (ho : ∀ N, 0 < Ω N (e N))
    (hm : ∀ N, levelPartition (L N) (Ω N) b / (L N).card ≤ levelWeight (Ω N) b (e N))
    (hlevels : Tendsto (fun N : ℕ => log (L N).card / N) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ => log (Ω N (e N)) / N -
      (log (levelPartition (L N) (Ω N) b) / N + b * e N / N)) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun N : ℕ => - (log (L N).card / N))
      (h := fun _ => 0) (by simpa using hlevels.neg) tendsto_const_nhds
  · filter_upwards with N
    have hc : 0 < ((L N).card : ℝ) := by
      exact_mod_cast (Finset.card_pos.mpr ⟨e N, he N⟩)
    have hz := lt_of_lt_of_le (weight_pos (ho N)) (weight_le (Ω N) b (he N))
    have h := log_le_log (div_pos hz hc) (hm N)
    rw [log_div hz.ne' hc.ne', log_weight (ho N)] at h
    have hh := div_le_div_of_nonneg_right h (Nat.cast_nonneg N)
    simp only [sub_div] at hh
    linarith only [hh]
  · filter_upwards with N
    have hh := div_le_div_of_nonneg_right (legendre_bound (he N) (ho N) b) (Nat.cast_nonneg N)
    rw [add_div] at hh
    linarith only [hh]

/-- Grouping the canonical sum by its actual energy fibers gives the level partition. -/
theorem partition_by_shells {α : Type*} [Fintype α] (E : α → ℝ) (b : ℝ) :
    partition E b = levelPartition (Finset.univ.image E)
      (fun e => (energyShell Finset.univ E e).card) b := by
  classical
  unfold partition levelPartition
  have hm : ∀ i ∈ Finset.univ, E i ∈ Finset.univ.image E := fun _ hi => Finset.mem_image_of_mem E hi
  rw [← Finset.sum_fiberwise_of_maps_to hm (fun i => exp (-b * E i))]
  apply Finset.sum_congr rfl
  intro e _
  calc
    _ = ∑ _i ∈ energyShell Finset.univ E e, exp (-b * e) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [(mem_energyShell.mp hi).2]
    _ = _ := by simp [levelWeight, nsmul_eq_mul]

/-- Polynomial spectral growth supplies a sequence of maximizing occupied
levels at which the two entropy densities agree to leading order. -/
theorem exists_saddle_entropy_limit (L : ℕ → Finset ℝ) (Ω : ℕ → ℝ → ℕ) (b C : ℝ) (d : ℕ)
    (hL : ∀ n, (L n).Nonempty) (ho : ∀ n e, e ∈ L n → 0 < Ω n e) (hC : 0 < C)
    (hpoly : ∀ᶠ n in atTop, ((L n).card : ℝ) ≤ C * (n : ℝ) ^ d) :
    ∃ e : ℕ → ℝ, (∀ n, e n ∈ L n ∧ ∀ t ∈ L n, levelWeight (Ω n) b t ≤ levelWeight (Ω n) b (e n)) ∧
      Tendsto (fun n : ℕ => log (Ω n (e n)) / n -
        (log (levelPartition (L n) (Ω n) b) / n + b * e n / n)) atTop (𝓝 0) := by
  choose e he hmax hweight using fun n => exists_dominant_level (hL n) (Ω n) b
  refine ⟨e, fun n => ⟨he n, hmax n⟩, saddle_entropy_tendsto L Ω e b he
    (fun n => ho n _ (he n)) hweight (polynomial_log_density C d hC ?_)⟩
  filter_upwards [hpoly] with n hn using ⟨(hL n).card_pos, hn⟩

/-- At a differentiable contact between the limiting entropy and its canonical
supporting line, the entropy slope is the inverse temperature. -/
theorem entropy_slope_at_contact {s : ℝ → ℝ} {u b p : ℝ}
    (hs : DifferentiableAt ℝ s u) (htouch : s u = p + b * u)
    (hmajor : ∀ᶠ x in 𝓝 u, s x ≤ p + b * x) : HasDerivAt s b u := by
  have hm : IsLocalMax (fun x => s x - b * x) u := by
    filter_upwards [hmajor] with x hx
    change s x - b * x ≤ s u - b * u
    linarith
  have h := hm.hasDerivAt_eq_zero (hs.hasDerivAt.sub ((hasDerivAt_id u).const_mul b))
  have he : deriv s u = b := by linarith
  exact he ▸ hs.hasDerivAt

/-- Along a smooth equilibrium branch, differentiating the inverse-temperature
relation converts the microcanonical entropy curvature into the caloric response. -/
theorem legendre_heat_capacity {s U : ℝ → ℝ} {k T : ℝ} (hk : 0 < k) (hT : 0 < T)
    (hU : DifferentiableAt ℝ U (k * T)⁻¹)
    (hs : DifferentiableAt ℝ (deriv s) (U (k * T)⁻¹))
    (hleg : ∀ᶠ x in 𝓝 (k * T)⁻¹, deriv s (U x) = x) :
    deriv (fun t => U (k * t)⁻¹) T =
      -1 / (k * T ^ 2 * deriv (deriv s) (U (k * T)⁻¹)) := by
  have h := (hs.hasDerivAt.comp _ hU.hasDerivAt).congr_of_eventuallyEq
    (show id =ᶠ[𝓝 (k * T)⁻¹] deriv s ∘ U from hleg.mono fun _ hx => hx.symm)
  have hi := h.unique (hasDerivAt_id _)
  have hβ := ((hasDerivAt_id T).const_mul k).inv (mul_pos hk hT).ne'
  rw [show deriv (fun t => U (k * t)⁻¹) T = _ from (hU.hasDerivAt.comp T hβ).deriv]
  simp only [id_eq, mul_one]
  generalize deriv (deriv s) (U (k * T)⁻¹) = curvature at hi ⊢
  have hne : curvature ≠ 0 := by intro hz; simp [hz] at hi
  field_simp [hne, hk.ne', hT.ne']
  rw [inv_eq_one_div] at hi
  linear_combination -hi

/-- Finite-volume affine lower bounds whose intercepts become sharp determine
the limiting slope at a differentiability point of the pressure. -/
private theorem support_slope_limit (P : ℕ → ℝ → ℝ) (p : ℝ → ℝ) (a v : ℕ → ℝ)
    {b d : ℝ} (hd : HasDerivAt p d b) (hp : ∀ t, Tendsto (fun n => P n t) atTop (𝓝 (p t)))
    (ha : Tendsto a atTop (𝓝 (p b))) (hs : ∀ n t, a n + v n * (t - b) ≤ P n t) :
    Tendsto v atTop (𝓝 d) := by
  obtain ⟨hl, hr⟩ := hasDerivAt_iff_tendsto_slope_left_right.mp hd
  have hsec (t : ℝ) : Tendsto (fun n => (P n t - a n) / (t - b)) atTop (𝓝 (slope p b t)) := by
    rw [slope_def_field]
    exact ((hp t).sub ha).div_const _
  apply tendsto_order.2
  constructor
  · intro c hc
    obtain ⟨t, hct, htb⟩ := ((hl.eventually (lt_mem_nhds hc)).and self_mem_nhdsWithin).exists
    filter_upwards [(hsec t).eventually (lt_mem_nhds hct)] with n hn
    apply lt_of_lt_of_le hn
    exact (div_le_iff_of_neg (sub_neg.mpr htb)).2 (by linarith only [hs n t])
  · intro c hc
    obtain ⟨t, htc, hbt⟩ := ((hr.eventually (gt_mem_nhds hc)).and self_mem_nhdsWithin).exists
    filter_upwards [(hsec t).eventually (gt_mem_nhds htc)] with n hn
    apply lt_of_le_of_lt _ hn
    exact (le_div_iff₀ (sub_pos.mpr hbt)).2 (by linarith only [hs n t])

private theorem canonical_support {α : Type*} [Fintype α] [Nonempty α] (E : α → ℝ) (b t : ℝ) :
    log (partition E b) + (-meanEnergy E b) * (t - b) ≤ log (partition E t) := by
  let f := fun x => log (partition E x)
  have hder : deriv f = fun x => -meanEnergy E x := funext fun x => (logPartition_hasDerivAt E x).deriv
  have hc : ConvexOn ℝ Set.univ f := by
    apply convexOn_univ_of_deriv2_nonneg (fun x => (logPartition_hasDerivAt E x).differentiableAt)
    · rw [hder]
      exact fun x => (meanEnergy_hasDerivAt E x).neg.differentiableAt
    · intro x
      change 0 ≤ deriv (deriv f) x
      rw [logPartition_second_deriv]
      unfold variance weightedSum
      exact div_nonneg (Finset.sum_nonneg fun _ _ => by positivity) (partition_pos E x).le
  obtain h | rfl | h := lt_trichotomy b t
  · have hs := hc.le_slope_of_hasDerivAt (Set.mem_univ b) (Set.mem_univ t) h (logPartition_hasDerivAt E b)
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr h)] at hs
    change _ ≤ log (partition E t) - log (partition E b) at hs
    linarith only [hs]
  · simp
  · have hs := hc.slope_le_of_hasDerivAt (Set.mem_univ t) (Set.mem_univ b) h (logPartition_hasDerivAt E b)
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr h)] at hs
    change log (partition E b) - log (partition E t) ≤ _ at hs
    linarith only [hs]

/-- Single-phase thermodynamic limit for arbitrary finite systems. A stable
differentiable pressure and subexponential level count imply that a dominant
shell and the canonical mean have the same limiting energy density, and that
the Boltzmann and Gibbs–Shannon entropy densities have the same limit. -/
theorem single_phase_equivalence {α : ℕ → Type*} [∀ n, Fintype (α n)] [∀ n, Nonempty (α n)]
    (E : ∀ n, α n → ℝ) (p : ℝ → ℝ) {b u : ℝ} (hd : HasDerivAt p (-u) b)
    (hp : ∀ t, Tendsto (fun n : ℕ => log (partition (E n) t) / n) atTop (𝓝 (p t)))
    (hcount : Tendsto (fun n : ℕ => log (Finset.univ.image (E n)).card / n) atTop (𝓝 0)) :
    ∃ e : ℕ → ℝ, (∀ n, e n ∈ Finset.univ.image (E n)) ∧
      Tendsto (fun n : ℕ => e n / n) atTop (𝓝 u) ∧
      Tendsto (fun n : ℕ => meanEnergy (E n) b / n) atTop (𝓝 u) ∧
      Tendsto (fun n : ℕ => shellEntropy 1 (energyShell Finset.univ (E n) (e n)) / n)
        atTop (𝓝 (p b + b * u)) ∧
      Tendsto (fun n : ℕ => canonicalEntropy (E n) b / n) atTop (𝓝 (p b + b * u)) := by
  classical
  let L := fun n => Finset.univ.image (E n)
  let Ω := fun n t => (energyShell Finset.univ (E n) t).card
  let P := fun (n : ℕ) t => log (partition (E n) t) / n
  have hL (n : ℕ) : (L n).Nonempty := Finset.univ_nonempty.image _
  choose e he _ hweight using fun n => exists_dominant_level (hL n) (Ω n) b
  have hshell (n : ℕ) : (energyShell Finset.univ (E n) (e n)).Nonempty := by
    obtain ⟨x, hx, hex⟩ := Finset.mem_image.mp (he n)
    exact ⟨x, mem_energyShell.mpr ⟨hx, hex⟩⟩
  have hz (n : ℕ) (t : ℝ) : levelPartition (L n) (Ω n) t = partition (E n) t :=
    (partition_by_shells (E n) t).symm
  have hgap := saddle_entropy_tendsto L Ω e b he (fun n => (hshell n).card_pos) hweight hcount
  simp only [hz] at hgap
  let a := fun n : ℕ => log (Ω n (e n)) / n - b * e n / n
  have ha : Tendsto a atTop (𝓝 (p b)) := by
    convert hgap.add (hp b) using 2
    · unfold a; ring
    · ring
  have hmic := support_slope_limit P p a (fun n : ℕ => -(e n / n)) hd hp ha (by
    intro n t
    have h := legendre_bound (Ω := Ω n) (he n) (hshell n).card_pos t
    rw [hz] at h
    have hh := div_le_div_of_nonneg_right h (Nat.cast_nonneg n)
    dsimp [a, P]
    rw [add_div, mul_div_assoc] at hh
    rw [mul_div_assoc, neg_mul, mul_sub]
    linarith only [hh])
  have hcan := support_slope_limit P p (fun n => P n b) (fun n : ℕ => -(meanEnergy (E n) b / n))
    hd hp (hp b) (by
      intro n t
      convert div_le_div_of_nonneg_right (canonical_support (E n) b t) (Nat.cast_nonneg n) using 1
      dsimp [P]
      ring)
  have hm : Tendsto (fun n : ℕ => e n / n) atTop (𝓝 u) := by simpa using hmic.neg
  have hc : Tendsto (fun n : ℕ => meanEnergy (E n) b / n) atTop (𝓝 u) := by simpa using hcan.neg
  refine ⟨e, he, hm, hc, ?_, ?_⟩
  · convert ha.add (hm.const_mul b) using 2
    rw [boltzmann_entropy (hshell _), one_mul]
    dsimp [a, Ω]
    ring
  · simpa only [canonical_entropy_formula, add_div, mul_div_assoc] using (hp b).add (hc.const_mul b)

end Spectrum

section Binary

/-- Remainder after the extensive terms in the logarithmic Stirling formula. -/
private def remainder (n : ℕ) := log (n.factorial : ℝ) - ((n : ℝ) * log n - n)

private theorem remainder_formula (n : ℕ) :
    remainder n = log (Stirling.stirlingSeq n) + log (2 * n) / 2 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [remainder]
  rw [Stirling.log_stirlingSeq_formula, log_div (Nat.cast_ne_zero.mpr hn) (exp_pos _).ne', log_exp]
  unfold remainder
  ring

/-- Uniform in all subcounts, even when a subcount stays bounded. -/
private theorem remainder_sublinear (m : ℕ → ℕ) (hm : ∀ n, m n ≤ n) :
    Tendsto (fun n : ℕ => remainder (m n) / n) atTop (𝓝 0) := by
  have hs := (Stirling.tendsto_stirlingSeq_sqrt_pi.log (by positivity)).abs
  obtain ⟨C, hC⟩ := hs.isBoundedUnder_le.bddAbove_range
  have bound (n : ℕ) : |log (Stirling.stirlingSeq n)| ≤ C := hC ⟨n, rfl⟩
  have hseq : Tendsto (fun n : ℕ => log (Stirling.stirlingSeq (m n)) / n) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le
      (tendsto_const_div_atTop_nhds_zero_nat (-C)) (tendsto_const_div_atTop_nhds_zero_nat C)
    · intro n
      exact div_le_div_of_nonneg_right (abs_le.mp (bound (m n))).1 (Nat.cast_nonneg n)
    · intro n
      exact div_le_div_of_nonneg_right (abs_le.mp (bound (m n))).2 (Nat.cast_nonneg n)
  have hlog : Tendsto (fun n : ℕ => log (2 * (m n : ℝ)) / n) atTop (𝓝 0) := by
    apply squeeze_zero' (g := fun n : ℕ => log 2 / n + log n / n)
    · filter_upwards with n
      exact div_nonneg (by exact_mod_cast log_natCast_nonneg (2 * m n)) (Nat.cast_nonneg _)
    · filter_upwards [eventually_gt_atTop 0] with n hn
      have hu : log (2 * (m n : ℝ)) ≤ log 2 + log n := by
        rcases eq_or_ne (m n) 0 with hz | hz
        · simp [hz]; positivity
        · rw [log_mul (by norm_num) (Nat.cast_ne_zero.mpr hz)]
          gcongr
          exact_mod_cast hm n
      simpa [add_div] using div_le_div_of_nonneg_right hu (Nat.cast_nonneg n)
    · simpa using (tendsto_const_div_atTop_nhds_zero_nat (log 2)).add log_nat_div
  have h := hseq.add (hlog.div_const 2)
  simpa only [remainder_formula, add_div, div_right_comm (log _) 2, zero_div, add_zero] using h

private theorem log_choose {n k : ℕ} (hk : k ≤ n) :
    log (n.choose k : ℝ) = log (n.factorial : ℝ) - log (k.factorial : ℝ) -
      log ((n - k).factorial : ℝ) := by
  have hf : (n.choose k : ℝ) * k.factorial * (n - k).factorial = n.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
  have h := congrArg log hf
  rw [log_mul (by positivity [Nat.choose_pos hk]) (by positivity),
    log_mul (by positivity [Nat.choose_pos hk]) (by positivity)] at h
  linarith

private theorem fraction_log (m n : ℕ) (hn : n ≠ 0) :
    (m : ℝ) * log ((m : ℝ) / n) = m * (log m - log n) := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · rw [log_div (Nat.cast_ne_zero.mpr hm) (Nat.cast_ne_zero.mpr hn)]

private theorem choose_density_identity {n k : ℕ} (hk : k ≤ n) (hn : n ≠ 0) :
    log (n.choose k : ℝ) / n = binEntropy ((k : ℝ) / n) +
      (remainder n / n - remainder k / n - remainder (n - k) / n) := by
  have hnr : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hcomp : 1 - (k : ℝ) / n = ((n - k : ℕ) : ℝ) / n := by
    rw [Nat.cast_sub hk]; field_simp
  rw [log_choose hk, binEntropy, hcomp, log_inv, log_inv]
  unfold remainder
  field_simp [hnr]
  have h₁ := fraction_log k n hn
  have h₂ := fraction_log (n - k) n hn
  rw [Nat.cast_sub hk] at h₂ ⊢
  linarith only [h₁, h₂]

/-- The binary microcanonical entropy density at any limiting filling fraction. -/
theorem binary_entropy_limit (k : ℕ → ℕ) (hk : ∀ n, k n ≤ n) {u : ℝ}
    (hu : Tendsto (fun n : ℕ => (k n : ℝ) / n) atTop (𝓝 u)) :
    Tendsto (fun n : ℕ => log (n.choose (k n) : ℝ) / n) atTop (𝓝 (binEntropy u)) := by
  have herr := ((remainder_sublinear id (fun _ => le_rfl)).sub (remainder_sublinear k hk)).sub
    (remainder_sublinear (fun n => n - k n) (fun _ => Nat.sub_le ..))
  have h := (binEntropy_continuous.continuousAt.tendsto.comp hu).add herr
  simp only [sub_zero, add_zero] at h
  apply h.congr'
  filter_upwards [eventually_ne_atTop 0] with n hn using (choose_density_identity (hk n) hn).symm

/-- A microstate is its set of occupied sites. -/
def binaryShell (n k : ℕ) := (Finset.univ : Finset (Fin n)).powersetCard k

theorem binary_shell_entropy {n k : ℕ} (hk : k ≤ n) :
    shellEntropy 1 (binaryShell n k) = log (n.choose k) := by
  have hc : (binaryShell n k).card = n.choose k := by simp [binaryShell]
  rw [boltzmann_entropy (Finset.card_pos.mp (hc ▸ Nat.choose_pos hk)), one_mul, hc]

/-- One site has energies zero and one. -/
def binaryEnergy (occupied : Bool) : ℝ := if occupied then 1 else 0

private theorem binary_partition (b : ℝ) : partition binaryEnergy b = 1 + exp (-b) := by
  simp [partition, binaryEnergy, add_comm]

private theorem binary_mean (b : ℝ) : meanEnergy binaryEnergy b = exp (-b) / (1 + exp (-b)) := by
  simp [meanEnergy, weightedSum, binaryEnergy, binary_partition]

private theorem binary_logs (b : ℝ) :
    log (meanEnergy binaryEnergy b) = -b - log (partition binaryEnergy b) ∧
    log (1 - meanEnergy binaryEnergy b) = -log (partition binaryEnergy b) := by
  rw [binary_mean, binary_partition]
  have hp : 0 < 1 + exp (-b) := by positivity
  rw [log_div (exp_pos _).ne' hp.ne', log_exp,
    show 1 - exp (-b) / (1 + exp (-b)) = (1 + exp (-b))⁻¹ by field_simp; ring, log_inv]
  exact ⟨rfl, rfl⟩

theorem binary_legendre_duality (b : ℝ) :
    HasDerivAt binEntropy b (meanEnergy binaryEnergy b) := by
  have hp : 0 < 1 + exp (-b) := by positivity
  have hu : 0 < meanEnergy binaryEnergy b := by rw [binary_mean]; positivity
  have hv : meanEnergy binaryEnergy b < 1 := by rw [binary_mean, div_lt_one hp]; linarith
  have hd := hasDerivAt_binEntropy hu.ne' hv.ne
  rwa [(binary_logs b).1, (binary_logs b).2, show -log (partition binaryEnergy b) -
    (-b - log (partition binaryEnergy b)) = b by ring] at hd

theorem binary_canonical_entropy (b : ℝ) :
    binEntropy (meanEnergy binaryEnergy b) = log (partition binaryEnergy b) +
      b * meanEnergy binaryEnergy b := by
  simp only [binEntropy, log_inv, (binary_logs b).1, (binary_logs b).2]
  ring

/-- At the canonical filling the two physical entropy densities have a common limit. -/
theorem binary_ensemble_equivalence (b : ℝ) (k : ℕ → ℕ) (hk : ∀ n, k n ≤ n)
    (hu : Tendsto (fun n : ℕ => (k n : ℝ) / n) atTop (𝓝 (meanEnergy binaryEnergy b))) :
    Tendsto (fun n : ℕ => shellEntropy 1 (binaryShell n (k n)) / n) atTop
        (𝓝 (binEntropy (meanEnergy binaryEnergy b))) ∧
      Tendsto (fun n : ℕ => canonicalEntropy (totalEnergy binaryEnergy n) b / n) atTop
        (𝓝 (binEntropy (meanEnergy binaryEnergy b))) := by
  constructor
  · simpa only [binary_shell_entropy (hk _)] using binary_entropy_limit k hk hu
  · rw [binary_canonical_entropy, ← canonical_entropy_formula]
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn using
      (canonical_entropy_density binaryEnergy hn b).symm

theorem binary_free_energy {b : ℝ} (hb : b ≠ 0) :
    freeEnergy binaryEnergy b = meanEnergy binaryEnergy b -
      binEntropy (meanEnergy binaryEnergy b) / b := by
  rw [freeEnergy, binary_canonical_entropy]
  field_simp
  ring

private theorem entropy_slope_regular {u : ℝ} (hu : 0 < u) (hv : u < 1) :
    DifferentiableAt ℝ (deriv binEntropy) u := by
  rw [show deriv binEntropy = fun p => log (1 - p) - log p from funext deriv_binEntropy]
  exact ((((hasDerivAt_id u).const_sub 1).log (sub_pos.mpr hv).ne').sub
    (Real.hasDerivAt_log hu.ne')).differentiableAt

/-- The microcanonical heat capacity from the curvature of the limiting
entropy equals the temperature derivative of the canonical energy per site. -/
theorem binary_heat_capacity {k T : ℝ} (hk : 0 < k) (hT : 0 < T) :
    heatCapacity binaryEnergy k T = -1 / (k * T ^ 2 *
      deriv (deriv binEntropy) (meanEnergy binaryEnergy (k * T)⁻¹)) := by
  let b := (k * T)⁻¹
  have hu : 0 < meanEnergy binaryEnergy b := by rw [binary_mean]; positivity
  have hv : meanEnergy binaryEnergy b < 1 := by
    rw [binary_mean, div_lt_one (by positivity)]; linarith
  exact legendre_heat_capacity hk hT (meanEnergy_hasDerivAt binaryEnergy b).differentiableAt
    (entropy_slope_regular hu hv) (Eventually.of_forall fun x => (binary_legendre_duality x).deriv)

end Binary

end

end FormalChem.StatisticalMechanics.EnsembleEquivalence
