module

public import Chemlib.Dynamics.DetailedBalance

/-!
# Lumpability and exact aggregation of finite Markov chains

A block records an observable of the microscopic state. The total transition
probability (or rate) into each target block must agree for all microscopic
states with the same observable. Laws are row vectors.

Reference: Kemeny and Snell, *Finite Markov Chains* (1960), Chapter 6.

## Physical Scope
- Quantities use the units and types declared by this module.
- Positivity and regularity hypotheses mark its admissible regime.
- Equations follow the stated coordinates and constitutive conventions.
- Results cover the finite or asymptotic regime in their hypotheses.
- Behavior outside those hypotheses is not inferred by these results.
-/

@[expose] public section

namespace FormalChem.Composition.Lumpability

open Matrix Finset Chemlib.Dynamics.DetailedBalance
open scoped Matrix

noncomputable section

variable {S B : Type*} [Fintype S] [Fintype B] [DecidableEq B]
variable {P : Matrix S S ℝ} {R : Matrix B B ℝ} {φ : S → B}

/-- The row of a state has a single one, in the column of its block. -/
def blockIndicator (φ : S → B) : Matrix S B ℝ :=
  fun s b => if φ s = b then 1 else 0

/-- The sum over the fiber of a target block, including diagonal entries. -/
def blockSum (φ : S → B) (v : S → ℝ) (b : B) : ℝ :=
  ∑ t with φ t = b, v t

/-- Equality of transition sums within each source block. -/
def StronglyLumpable (φ : S → B) (P : Matrix S S ℝ) : Prop :=
  ∀ s t, φ s = φ t → ∀ b, blockSum φ (P s) b = blockSum φ (P t) b

omit [Fintype B] in
/-- Coordinate formula for pushing forward a distribution. -/
theorem pushforward_apply (φ : S → B) (v : S → ℝ) (b : B) :
    (v ᵥ* blockIndicator φ) b = blockSum φ v b := by
  simp [vecMul, dotProduct, blockIndicator, blockSum, mul_ite, sum_filter]

private theorem sum_blocks (φ : S → B) (v : S → ℝ) :
    ∑ b, blockSum φ v b = ∑ s, v s := sum_fiberwise univ φ v

/-- Block sums characterize the intertwining equation. -/
theorem intertwining_iff_blockSum :
    P * blockIndicator φ = blockIndicator φ * R ↔
      ∀ s b, blockSum φ (P s) b = R (φ s) b := by
  have left (s b) : (P * blockIndicator φ) s b = blockSum φ (P s) b :=
    pushforward_apply φ (P s) b
  have right (s b) : (blockIndicator φ * R) s b = R (φ s) b := by
    simp [Matrix.mul_apply, blockIndicator, ite_mul]
  constructor
  · intro h s b
    rw [← left, h, right]
  · intro h
    ext s b
    rw [left, right, h]

/-- Surjectivity supplies a representative. The criterion makes its choice immaterial. -/
theorem lumpable_iff_exists_intertwining (onto : Function.Surjective φ) :
    StronglyLumpable φ P ↔ ∃ R : Matrix B B ℝ, P * blockIndicator φ = blockIndicator φ * R := by
  constructor
  · intro h
    refine ⟨fun a b => blockSum φ (P (onto a).choose) b, intertwining_iff_blockSum.mpr ?_⟩
    exact fun s b => h s _ (onto (φ s)).choose_spec.symm b
  · rintro ⟨R, h⟩ s t he b
    rw [intertwining_iff_blockSum.mp h, intertwining_iff_blockSum.mp h, he]

/-- Uniqueness of the intertwining aggregate. -/
theorem intertwining_unique (onto : Function.Surjective φ) {T : Matrix B B ℝ}
    (hR : P * blockIndicator φ = blockIndicator φ * R)
    (hT : P * blockIndicator φ = blockIndicator φ * T) : R = T := by
  ext a b
  obtain ⟨s, rfl⟩ := onto a
  exact (intertwining_iff_blockSum.mp hR s b).symm.trans (intertwining_iff_blockSum.mp hT s b)

/-- The aggregate matrix is row stochastic. -/
theorem aggregate_rowStochastic [DecidableEq S] (onto : Function.Surjective φ)
    (hp : P ∈ rowStochastic ℝ S) (h : P * blockIndicator φ = blockIndicator φ * R) :
    R ∈ rowStochastic ℝ B := by
  have row := intertwining_iff_blockSum.mp h
  apply mem_rowStochastic_iff_sum.mpr
  constructor
  · intro a b
    obtain ⟨s, rfl⟩ := onto a
    rw [← row]
    exact sum_nonneg fun t _ => hp.1 s t
  · intro a
    obtain ⟨s, rfl⟩ := onto a
    simp only [← row, sum_blocks, sum_row_of_mem_rowStochastic hp]

/-- Induction transports the matrix identity to every time step. -/
theorem intertwining_pow [DecidableEq S]
    (h : P * blockIndicator φ = blockIndicator φ * R) (n : ℕ) :
    P ^ n * blockIndicator φ = blockIndicator φ * R ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_succ, Matrix.mul_assoc, h, ← Matrix.mul_assoc, ih,
      Matrix.mul_assoc]

/-- Nonnegative weights of total mass one. -/
def IsDistribution (v : S → ℝ) : Prop :=
  (∀ s, 0 ≤ v s) ∧ ∑ s, v s = 1

/-- Point masses at time one recover all the rows of the intertwining identity. -/
theorem intertwining_iff_evolution [DecidableEq S] :
    P * blockIndicator φ = blockIndicator φ * R ↔
      ∀ μ : S → ℝ, IsDistribution μ → ∀ n : ℕ,
        (μ ᵥ* P ^ n) ᵥ* blockIndicator φ = (μ ᵥ* blockIndicator φ) ᵥ* R ^ n := by
  constructor
  · intro h μ _ n
    rw [vecMul_vecMul, vecMul_vecMul, intertwining_pow h]
  · intro h
    ext s b
    have prob : IsDistribution (Pi.single s (1 : ℝ)) := by
      constructor
      · intro t
        simp [Pi.single_apply]
        split <;> norm_num
      · simp [Pi.single_apply]
    have e := h _ prob 1
    simp only [pow_one, single_one_vecMul] at e
    exact congrFun e b

/-- Kemeny–Snell criterion, unique stochastic quotient, and exact evolution for
every initial probability law. In the evolution condition the same quotient
must work for all laws and all times. -/
theorem kemenySnell [DecidableEq S] (onto : Function.Surjective φ) (hp : P ∈ rowStochastic ℝ S) :
    List.TFAE [StronglyLumpable φ P,
      ∃! R : Matrix B B ℝ, R ∈ rowStochastic ℝ B ∧ P * blockIndicator φ = blockIndicator φ * R,
      ∃ R : Matrix B B ℝ, ∀ μ : S → ℝ, IsDistribution μ → ∀ n : ℕ,
        (μ ᵥ* P ^ n) ᵥ* blockIndicator φ = (μ ᵥ* blockIndicator φ) ᵥ* R ^ n] := by
  tfae_have 1 → 2 := by
    intro hl
    obtain ⟨R, h⟩ := (lumpable_iff_exists_intertwining onto).mp hl
    exact ⟨R, ⟨aggregate_rowStochastic onto hp h, h⟩,
      fun _ ht => intertwining_unique onto ht.2 h⟩
  tfae_have 2 → 3 := by
    rintro ⟨R, ⟨_, h⟩, _⟩
    exact ⟨R, intertwining_iff_evolution.mp h⟩
  tfae_have 3 → 1 := by
    rintro ⟨R, h⟩
    exact (lumpable_iff_exists_intertwining onto).mpr ⟨R, intertwining_iff_evolution.mpr h⟩
  tfae_finish

/-- Pushforward preserves probability distributions. -/
theorem pushforward_distribution (φ : S → B) {π : S → ℝ} (hp : IsDistribution π) :
    IsDistribution (π ᵥ* blockIndicator φ) := by
  constructor
  · intro b
    rw [pushforward_apply]
    exact sum_nonneg fun s _ => hp.1 s
  · simpa only [pushforward_apply, sum_blocks] using hp.2

/-- Stationarity descends to the lumped chain. -/
theorem stationary_pushforward {π : S → ℝ} (hp : IsDistribution π) (hs : π ᵥ* P = π)
    (h : P * blockIndicator φ = blockIndicator φ * R) :
    IsDistribution (π ᵥ* blockIndicator φ) ∧
      (π ᵥ* blockIndicator φ) ᵥ* R = π ᵥ* blockIndicator φ := by
  refine ⟨pushforward_distribution φ hp, ?_⟩
  rw [vecMul_vecMul, ← h, ← vecMul_vecMul, hs]

/-- A distinct target block excludes the microscopic diagonal. Summing over
all target blocks recovers the microscopic generator's zero row sum. -/
theorem aggregate_generator (onto : Function.Surjective φ) (hq : IsGenerator P)
    (h : P * blockIndicator φ = blockIndicator φ * R) : IsGenerator R := by
  have row := intertwining_iff_blockSum.mp h
  constructor
  · intro a
    obtain ⟨s, rfl⟩ := onto a
    simp only [← row, sum_blocks, hq.row_sum]
  · intro a b hab
    obtain ⟨s, rfl⟩ := onto a
    rw [← row]
    apply sum_nonneg
    intro t ht
    exact hq.offDiag (fun e => hab ((congrArg φ e).trans (mem_filter.mp ht).2))

/-- Criterion for lumping a continuous-time generator. -/
theorem lumpable_generator_iff (onto : Function.Surjective φ) (hq : IsGenerator P) :
    StronglyLumpable φ P ↔
      ∃! R : Matrix B B ℝ, IsGenerator R ∧ P * blockIndicator φ = blockIndicator φ * R := by
  constructor
  · intro hl
    obtain ⟨R, h⟩ := (lumpable_iff_exists_intertwining onto).mp hl
    exact ⟨R, ⟨aggregate_generator onto hq h, h⟩, fun _ ht => intertwining_unique onto ht.2 h⟩
  · rintro ⟨R, ⟨_, h⟩, _⟩
    exact (lumpable_iff_exists_intertwining onto).mpr ⟨R, h⟩

/-- Testing microscopic weighted self-adjointness on two block indicators
equates the total equilibrium flux between the blocks in both directions.
The argument applies to transition probabilities as well as generator rates. -/
theorem detailedBalance_pushforward {π : S → ℝ} (hb : IsDetailedBalanced P π)
    (h : P * blockIndicator φ = blockIndicator φ * R) :
    IsDetailedBalanced R (π ᵥ* blockIndicator φ) := by
  let U := blockIndicator φ
  have action (c : B) (s : S) : (P *ᵥ U.col c) s = R (φ s) c :=
    (pushforward_apply φ (P s) c).trans (intertwining_iff_blockSum.mp h s c)
  have flux (b c : B) : weightedInner π (U.col b) (P *ᵥ U.col c) =
      (π ᵥ* U) b * R b c := by
    rw [show (π ᵥ* U) b = blockSum φ π b from pushforward_apply φ π b]
    simp only [weightedInner, blockSum, sum_filter, Finset.sum_mul]
    apply sum_congr rfl
    intro s _
    rw [action]
    change π s * (if φ s = b then 1 else 0) * R (φ s) c =
      (if φ s = b then π s else 0) * R b c
    by_cases e : φ s = b <;> simp [e]
  intro b c
  change (π ᵥ* U) b * R b c = (π ᵥ* U) c * R c b
  rw [← flux, ← flux, selfAdjoint hb]
  simp only [weightedInner, mul_right_comm]

/-! ### A resolved three-state example and a failure of the block criterion -/

/-- States 0 and 1 share an observable, while state 2 forms its own block. -/
def examplePartition : Fin 3 → Fin 2 := ![0, 0, 1]

/-- Example transition matrix. -/
def exampleChain : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1/2, 1/4, 1/4; 1/4, 1/2, 1/4; 1/4, 1/4, 1/2]

/-- Quotient transition matrix for the example. -/
def exampleQuotient : Matrix (Fin 2) (Fin 2) ℝ := !![3/4, 1/4; 1/2, 1/2]

/-- The example partition covers the quotient. -/
theorem examplePartition_surjective : Function.Surjective examplePartition := by
  intro b
  fin_cases b
  · exact ⟨0, rfl⟩
  · exact ⟨2, rfl⟩

/-- The example is row stochastic. -/
theorem exampleChain_stochastic : exampleChain ∈ rowStochastic ℝ (Fin 3) := by
  apply mem_rowStochastic_iff_sum.mpr
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [exampleChain]
  · intro i
    fin_cases i <;> norm_num [exampleChain, Fin.sum_univ_succ]

/-- Intertwining for the example partition. -/
theorem exampleChain_intertwines :
    exampleChain * blockIndicator examplePartition = blockIndicator examplePartition *
      exampleQuotient := by
  ext s b
  fin_cases s <;> fin_cases b <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_succ, blockIndicator, examplePartition,
      exampleChain, exampleQuotient]

/-- Strong lumpability of the example. -/
theorem exampleChain_lumpable : StronglyLumpable examplePartition exampleChain :=
  (lumpable_iff_exists_intertwining examplePartition_surjective).mpr ⟨_, exampleChain_intertwines⟩

/-- The uniform microscopic equilibrium puts masses 2/3 and 1/3 on the blocks. -/
theorem exampleChain_equilibrium :
    (fun _ : Fin 3 => (1/3 : ℝ)) ᵥ* blockIndicator examplePartition = ![2/3, 1/3] ∧
    IsDistribution (![2/3, 1/3] : Fin 2 → ℝ) ∧
    ![2/3, 1/3] ᵥ* exampleQuotient = ![2/3, 1/3] := by
  let π : Fin 3 → ℝ := fun _ => 1/3
  have prob : IsDistribution π := by
    constructor <;> norm_num [π, Fin.sum_univ_succ]
  have hs : π ᵥ* exampleChain = π := by
    funext i
    fin_cases i <;> norm_num [vecMul, dotProduct, Fin.sum_univ_succ, exampleChain, π]
  have mass : π ᵥ* blockIndicator examplePartition = ![2/3, 1/3] := by
    funext b
    fin_cases b <;> norm_num [vecMul, dotProduct, Fin.sum_univ_succ, blockIndicator,
      examplePartition, π]
  exact ⟨mass, mass ▸ stationary_pushforward prob hs exampleChain_intertwines⟩

/-- Swapping states 1 and 2 makes the probabilities of entering the singleton
block from states 0 and 1 equal to zero and one respectively. -/
def swapChain : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, 0, 1; 0, 1, 0]

/-- Failure of lumpability for the swap example. -/
theorem swapChain_counterexample :
    swapChain ∈ rowStochastic ℝ (Fin 3) ∧ ¬ StronglyLumpable examplePartition swapChain := by
  constructor
  · apply mem_rowStochastic_iff_sum.mpr
    constructor
    · intro i j
      fin_cases i <;> fin_cases j <;> norm_num [swapChain]
    · intro i
      fin_cases i <;> norm_num [swapChain, Fin.sum_univ_succ]
  · intro hl
    have e := hl 0 1 (by rfl) 1
    simp only [blockSum, sum_filter, Fin.sum_univ_succ] at e
    norm_num [examplePartition, swapChain] at e

end

end FormalChem.Composition.Lumpability
