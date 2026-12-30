module

public import Chemlib.StatisticalMechanics.BoltzmannGibbs
public import Chemlib.Foundations.JensenConvexity
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Alchemical free-energy changes on a finite state space

## AlchemicalFreeEnergyModel

The state space is finite and nonempty. Volume and positive inverse temperature are
fixed. The initial state has its canonical distribution. A discrete protocol switches
the Hamiltonian at the current state, then relaxes with a stochastic kernel preserving
the new Gibbs distribution. Histories retain every visited state, including transitions
of zero probability. Thermodynamic integration allows any differentiable coupling path with an
integrable mean Hamiltonian derivative.

For two independent equilibrium samples, the Bennett equation balances two
Fermi acceptances. Its population score has zero mean at the true free-energy difference.
The variance comparison concerns the leading relative variance of bridge sampling.

## Physical Scope
- Quantities use the units and types declared by this module.
- Positivity and regularity hypotheses mark its admissible regime.
- Equations follow the stated coordinates and constitutive conventions.
- Results cover the finite or asymptotic regime in their hypotheses.
- Behavior outside those hypotheses is not inferred by these results.
-/

@[expose] public section

noncomputable section

namespace FormalChem.ComputationalChemistry.AlchemicalFreeEnergy

open Chemlib.StatisticalMechanics.BoltzmannGibbs
open scoped BigOperators

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- Free energy difference between two Hamiltonians. -/
def deltaF (β : ℝ) (A B : ι → ℝ) : ℝ := freeEnergy β B - freeEnergy β A

/-- Boltzmann expectation of an observable. -/
def mean (β : ℝ) (A f : ι → ℝ) : ℝ := ∑ i, boltz β A i * f i

/-- Partition-function ratio in terms of the free energy difference. -/
theorem exp_neg_deltaF {β : ℝ} (hβ : 0 < β) (A B : ι → ℝ) :
    Real.exp (-(β * deltaF β A B)) = Z β B / Z β A := by
  rw [← Real.exp_log (div_pos (Z_pos β B hβ) (Z_pos β A hβ)),
    Real.log_div (Z_pos β B hβ).ne' (Z_pos β A hβ).ne']
  congr 1
  unfold deltaF freeEnergy
  field_simp
  ring

omit [Fintype ι] [Nonempty ι] in
private theorem switch_weight (β : ℝ) (A B : ι → ℝ) (i : ι) :
    Real.exp (-(β * A i)) * Real.exp (-(β * (B i - A i))) = Real.exp (-(β * B i)) := by
  rw [← Real.exp_add]
  congr 1
  ring

/-- Change of canonical ensemble, with an arbitrary terminal observable. -/
theorem perturbation_reweighting {β : ℝ} (hβ : 0 < β) (A B f : ι → ℝ) :
    mean β A (fun i => Real.exp (-(β * (B i - A i))) * f i) =
      (Z β B / Z β A) * mean β B f := by
  unfold mean
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  unfold boltz
  field_simp [(Z_pos β A hβ).ne', (Z_pos β B hβ).ne']
  linear_combination (f i) * switch_weight β A B i

/-- Zwanzig exponential reweighting formula. -/
theorem zwanzig {β : ℝ} (hβ : 0 < β) (A B : ι → ℝ) :
    deltaF β A B = -(1 / β) * Real.log
      (mean β A (fun i => Real.exp (-(β * (B i - A i))))) := by
  have h := perturbation_reweighting hβ A B (fun _ => 1)
  simp only [mul_one, mean, boltz_sum_one β B hβ] at h
  rw [mean, h, ← exp_neg_deltaF hβ A B, Real.log_exp]
  field_simp

omit [Nonempty ι] in
/-- Derivative of the partition function along a coupling path. -/
theorem partition_hasDerivAt {β t : ℝ} {H D : ℝ → ι → ℝ}
    (hD : ∀ i, HasDerivAt (fun u => H u i) (D t i) t) :
    HasDerivAt (fun u => Z β (H u))
      (∑ i, Real.exp (-(β * H t i)) * (-(β * D t i))) t :=
  HasDerivAt.fun_sum (u := Finset.univ) fun i _ => ((hD i).const_mul β).neg.exp

/-- Thermodynamic integration formula for the free energy derivative. -/
theorem freeEnergy_hasDerivAt {β t : ℝ} (hβ : 0 < β) {H D : ℝ → ι → ℝ}
    (hD : ∀ i, HasDerivAt (fun u => H u i) (D t i) t) :
    HasDerivAt (fun u => freeEnergy β (H u)) (mean β (H t) (D t)) t := by
  apply (((partition_hasDerivAt (β := β) hD).log (Z_pos β (H t) hβ).ne').const_mul
    (-(1 / β))).congr_deriv
  unfold mean boltz
  rw [Finset.sum_div, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  field_simp

/-- Fundamental theorem of calculus along an alchemical coupling path. -/
theorem thermodynamic_integration {β : ℝ} (hβ : 0 < β) (H D : ℝ → ι → ℝ)
    (hD : ∀ t ∈ Set.uIcc (0 : ℝ) 1, ∀ i, HasDerivAt (fun u => H u i) (D t i) t)
    (hint : IntervalIntegrable (fun t => mean β (H t) (D t)) MeasureTheory.volume 0 1) :
    deltaF β (H 0) (H 1) = ∫ t in (0 : ℝ)..1, mean β (H t) (D t) :=
  (intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => freeEnergy_hasDerivAt hβ (hD t ht)) hint).symm

/-- Each prefix of this schedule is a finite protocol. Stationarity is only required
for the Hamiltonian reached at that step. -/
structure AlchemicalFreeEnergyModel (ι : Type*) [Fintype ι] where
  /-- Inverse temperature. -/
  β : ℝ
  beta_pos : 0 < β
  /-- Hamiltonian at each protocol stage. -/
  H : ℕ → ι → ℝ
  /-- Transition kernel at each stage. -/
  K : ℕ → ι → ι → ℝ
  nonneg : ∀ n i j, 0 ≤ K n i j
  stochastic : ∀ n i, ∑ j, K n i j = 1
  stationary : ∀ n j, (∑ i, boltz β (H (n+1)) i * K n i j) = boltz β (H (n+1)) j

/-- A history of length `n` transitions has `n+1` states. -/
def History (ι : Type*) : ℕ → Type _
  | 0 => ι
  | n+1 => History ι n × ι

instance historyFintype (ι : Type*) [Fintype ι] : (n : ℕ) → Fintype (History ι n)
  | 0 => ‹Fintype ι›
  | n+1 => @instFintypeProd _ _ (historyFintype ι n) ‹Fintype ι›

/-- Terminal state of a protocol history. -/
def lastState : (n : ℕ) → History ι n → ι
  | 0, i => i
  | _+1, p => p.2

variable (M : AlchemicalFreeEnergyModel ι)

/-- Probability of a discrete switching path. -/
def pathWeight : (n : ℕ) → History ι n → ℝ
  | 0, i => boltz M.β (M.H 0) i
  | n+1, p => pathWeight n p.1 * M.K n (lastState n p.1) p.2

/-- Accumulated work of Hamiltonian updates. -/
def work : (n : ℕ) → History ι n → ℝ
  | 0, _ => 0
  | n+1, p => work n p.1 + (M.H (n+1) (lastState n p.1) - M.H n (lastState n p.1))

/-- Path probabilities are nonnegative. -/
theorem pathWeight_nonneg : ∀ n (p : History ι n), 0 ≤ pathWeight M n p
  | 0, i => (boltz_pos M.β (M.H 0) M.beta_pos i).le
  | n+1, p => mul_nonneg (pathWeight_nonneg n p.1) (M.nonneg n _ _)

omit [Nonempty ι] in
private theorem sum_history_succ {n : ℕ} (f : History ι (n + 1) → ℝ) :
    ∑ p, f p = ∑ q : History ι n, ∑ j : ι, f (q, j) :=
  Fintype.sum_prod_type _

/-- The path distribution is normalized. -/
theorem pathWeight_sum_one : ∀ n, ∑ p, pathWeight M n p = 1
  | 0 => boltz_sum_one M.β (M.H 0) M.beta_pos
  | n+1 => by
    rw [sum_history_succ]
    simp only [pathWeight, ← Finset.mul_sum, M.stochastic, mul_one]
    exact pathWeight_sum_one n

/-- Exponential tilting of the complete path law recovers the final equilibrium
distribution times the partition-function ratio, even before summing out the endpoint. -/
theorem weighted_endpoint : ∀ n (f : ι → ℝ),
    (∑ p, pathWeight M n p * Real.exp (-(M.β * work M n p)) * f (lastState n p)) =
      Z M.β (M.H n) / Z M.β (M.H 0) * mean M.β (M.H n) f
  | 0, f => by
    simp only [work, mul_zero, neg_zero, Real.exp_zero, mul_one,
      div_self (Z_pos _ _ M.beta_pos).ne', one_mul]
    rfl
  | n+1, f => by
    let g := fun i => ∑ j, M.K n i j * f j
    let e := fun i => Real.exp (-(M.β * (M.H (n+1) i - M.H n i)))
    have hstep : mean M.β (M.H (n+1)) g = mean M.β (M.H (n+1)) f := by
      unfold mean g
      simp only [Finset.mul_sum, ← mul_assoc]
      rw [Finset.sum_comm]
      simp only [← Finset.sum_mul, M.stationary]
    rw [sum_history_succ]
    calc
      _ = ∑ q, pathWeight M n q * Real.exp (-(M.β * work M n q)) *
          (e (lastState n q) * g (lastState n q)) := by
        apply Finset.sum_congr rfl
        intro q _
        simp only [g, e, Finset.mul_sum, pathWeight, work, lastState, mul_add, neg_add,
          Real.exp_add]
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = _ := by
        rw [weighted_endpoint n (fun i => e i * g i)]
        unfold e
        rw [perturbation_reweighting M.beta_pos, hstep]
        field_simp [(Z_pos _ (M.H n) M.beta_pos).ne']

/-- Jarzynski equality for the switching protocol. -/
theorem jarzynski (n : ℕ) :
    (∑ p, pathWeight M n p * Real.exp (-(M.β * work M n p))) =
      Real.exp (-(M.β * deltaF M.β (M.H 0) (M.H n))) := by
  have h := weighted_endpoint M n (fun _ => 1)
  simpa [mean, exp_neg_deltaF M.beta_pos, boltz_sum_one _ _ M.beta_pos] using h

/-- Mean work bounds the free energy increase. -/
theorem second_law (n : ℕ) :
    deltaF M.β (M.H 0) (M.H n) ≤ ∑ p, pathWeight M n p * work M n p := by
  have h := Chemlib.Foundations.JensenConvexity.jensen convexOn_exp
    (pathWeight M n) (fun p => -(M.β * work M n p)) (pathWeight_nonneg M n)
    (pathWeight_sum_one M n) (fun _ => Set.mem_univ _)
  simp only [smul_eq_mul, jarzynski, Real.exp_le_exp] at h
  have he (p : History ι n) : pathWeight M n p * -(M.β * work M n p) =
      -M.β * (pathWeight M n p * work M n p) := by ring
  simp only [he, ← Finset.mul_sum] at h
  exact le_of_mul_le_mul_left (a := M.β) (by linarith only [h]) M.beta_pos

/-- Forward Fermi acceptance for sample sizes `a,b` and a trial free-energy difference. -/
def acceptance (β a b d : ℝ) (A B : ι → ℝ) (i : ι) : ℝ :=
  (1 + a / b * Real.exp (β * (B i - A i - d)))⁻¹

/-- Logistic form of the Bennett acceptance function. -/
theorem bennett_acceptance_logistic {β a b : ℝ} (hβ : 0 < β) (ha : 0 < a) (hb : 0 < b)
    (A B : ι → ℝ) (i : ι) :
    acceptance β a b (deltaF β A B) A B i =
      b * boltz β B i / (a * boltz β A i + b * boltz β B i) := by
  have he : Real.exp (β * (B i - A i - deltaF β A B)) = boltz β A i / boltz β B i := by
    rw [show β * (B i - A i - deltaF β A B) =
      (-(β * A i) - -(β * B i)) + -(β * deltaF β A B) by ring,
      Real.exp_add, Real.exp_sub, exp_neg_deltaF hβ]
    unfold boltz
    simp only [div_div_eq_mul_div, div_mul_eq_mul_div]
    ring
  rw [acceptance, he]
  have hp := boltz_pos β A hβ i
  have hq := boltz_pos β B hβ i
  have _hsum : 0 < a * boltz β A i + b * boltz β B i := by positivity
  field_simp
  ring

/-- At the true difference the expected forward and reverse accepted counts coincide. -/
theorem bennett_unbiased {β a b : ℝ} (hβ : 0 < β) (ha : 0 < a) (hb : 0 < b)
    (A B : ι → ℝ) :
    a * mean β A (acceptance β a b (deltaF β A B) A B) =
      b * mean β B (acceptance β b a (-deltaF β A B) B A) := by
  rw [show -deltaF β A B = deltaF β B A by unfold deltaF; ring]
  unfold mean
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [bennett_acceptance_logistic hβ ha hb, bennett_acceptance_logistic hβ hb ha,
    add_comm (b * boltz β B i)]
  ring

/-- The common bridge density is the expected forward accepted mass at each state. -/
def acceptedMass (β a b : ℝ) (A B : ι → ℝ) (i : ι) : ℝ :=
  a * boltz β A i * acceptance β a b (deltaF β A B) A B i

/-- For a unit-mass common bridge `r`, its importance factors `r/p` and `r/q` both
have mean one. The sum of their variances divided by the respective sample sizes is
the independent-sample, first-order variance of the log bridge ratio. Scaling by
`1/β²` converts this criterion to units of squared free energy. -/
def bridgeVariance (a b : ℝ) (p q r : ι → ℝ) : ℝ :=
  ∑ i, (p i / a * (r i / p i - 1)^2 + q i / b * (r i / q i - 1)^2)

private theorem variance_term {p q a b m s : ℝ} (hp : 0 < p) (hq : 0 < q)
    (ha : 0 < a) (hb : 0 < b)
    (hs : (1 / (a * p) + 1 / (b * q)) * s = 1 / m) (r : ℝ) :
    p/a * (r/p - 1)^2 + q/b * (r/q - 1)^2 -
      (p/a * (s/p - 1)^2 + q/b * (s/q - 1)^2) =
      (1/(a*p) + 1/(b*q)) * (r-s)^2 + (2/m - 2/a - 2/b) * (r-s) := by
  have expand (x : ℝ) : p/a * (x/p - 1)^2 + q/b * (x/q - 1)^2 =
      (1/(a*p) + 1/(b*q))*x^2 - (2/a + 2/b)*x + (p/a + q/b) := by
    field_simp
    ring
  rw [expand, expand]
  linear_combination 2 * (r-s) * hs

/-- Among all normalized common bridges, Bennett's normalized accepted mass minimizes
the leading variance. The sample sizes can differ. -/
theorem bennett_minimum_variance {β a b : ℝ} (hβ : 0 < β) (ha : 0 < a) (hb : 0 < b)
    (A B r : ι → ℝ) (hr : ∑ i, r i = 1) :
    (∑ i, acceptedMass β a b A B i / ∑ j, acceptedMass β a b A B j) = 1 ∧
    bridgeVariance a b (boltz β A) (boltz β B)
      (fun i => acceptedMass β a b A B i / ∑ j, acceptedMass β a b A B j) ≤
      bridgeVariance a b (boltz β A) (boltz β B) r := by
  let p := boltz β A
  let q := boltz β B
  let mass := acceptedMass β a b A B
  let m := ∑ i, mass i
  let s := fun i => mass i / m
  let c := fun i => 1/(a*p i) + 1/(b*q i)
  have hp (i : ι) : 0 < p i := boltz_pos _ _ hβ i
  have hq (i : ι) : 0 < q i := boltz_pos _ _ hβ i
  have hmform (i : ι) : mass i = a * p i * (b * q i / (a * p i + b * q i)) := by
    simp only [mass, acceptedMass, bennett_acceptance_logistic hβ ha hb, p, q]
  have hab (i : ι) : 0 < a*p i + b*q i := add_pos (mul_pos ha (hp i)) (mul_pos hb (hq i))
  have hm : 0 < m := Finset.sum_pos (fun i _ => by
    rw [hmform]
    exact mul_pos (mul_pos ha (hp i)) (div_pos (mul_pos hb (hq i)) (hab i)))
    Finset.univ_nonempty
  have hnorm : ∑ i, s i = 1 := by
    simp only [s, ← Finset.sum_div]
    exact div_self hm.ne'
  have hs (i : ι) : c i * s i = 1/m := by
    dsimp only [c, s]
    rw [hmform]
    field_simp [(hp i).ne', (hq i).ne', (hab i).ne']
    ring
  refine ⟨hnorm, ?_⟩
  change bridgeVariance a b p q s ≤ bridgeVariance a b p q r
  apply sub_nonneg.mp
  unfold bridgeVariance
  rw [← Finset.sum_sub_distrib]
  simp_rw [variance_term (hp _) (hq _) ha hb (hs _) (r _)]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hr, hnorm,
    sub_self, mul_zero, add_zero]
  exact Finset.sum_nonneg fun i _ => mul_nonneg
    (add_nonneg (one_div_nonneg.mpr (mul_pos ha (hp i)).le)
      (one_div_nonneg.mpr (mul_pos hb (hq i)).le)) (sq_nonneg _)

/-- A two-state canonical refresh protocol has positive-probability one-step histories
with different amounts of work. -/
theorem model_exists : ∃ (N : AlchemicalFreeEnergyModel Bool) (u v : History Bool 1),
    0 < pathWeight N 1 u ∧ 0 < pathWeight N 1 v ∧ work N 1 u < work N 1 v := by
  let H := fun (n : ℕ) (i : Bool) => if i then (n : ℝ) else 0
  let N : AlchemicalFreeEnergyModel Bool := {
    β := 1
    beta_pos := zero_lt_one
    H := H
    K := fun n _ j => boltz 1 (H (n+1)) j
    nonneg := fun n _ j => (boltz_pos 1 (H (n+1)) zero_lt_one j).le
    stochastic := fun n _ => boltz_sum_one 1 (H (n+1)) zero_lt_one
    stationary := fun n j => by rw [← Finset.sum_mul, boltz_sum_one _ _ zero_lt_one, one_mul] }
  refine ⟨N, (false, false), (true, false), ?_, ?_, ?_⟩
  · exact mul_pos (boltz_pos 1 (H 0) zero_lt_one false) (boltz_pos 1 (H 1) zero_lt_one false)
  · exact mul_pos (boltz_pos 1 (H 0) zero_lt_one true) (boltz_pos 1 (H 1) zero_lt_one false)
  · norm_num [work, lastState, N, H]

/-- Normalization and work identities under the protocol assumptions. -/
theorem AlchemicalFreeEnergyModel_bridge (n : ℕ) :
    (∑ p, pathWeight M n p = 1) ∧
    (∑ p, pathWeight M n p * Real.exp (-(M.β * work M n p))) =
      Real.exp (-(M.β * deltaF M.β (M.H 0) (M.H n))) ∧
    deltaF M.β (M.H 0) (M.H n) ≤ ∑ p, pathWeight M n p * work M n p :=
  ⟨pathWeight_sum_one M n, jarzynski M n, second_law M n⟩

end FormalChem.ComputationalChemistry.AlchemicalFreeEnergy
