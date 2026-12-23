import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Kinetic proofreading with competing first-order exits

Reduced Hopfield–Ninio scheme (Hopfield, PNAS 71, 4135–4139, 1974).
The two ligands have equal association influx at equilibrium. Time units set the wrong
off-rate to one; the correct off-rate is the Boltzmann factor for the binding free-energy
gap. Equal sampling of this equilibrated pool supplies a driven cascade with input
currents 1 and f (rapid pre-equilibrium, fixed supply). Each entry into a trial is
irreversible and spends one fuel molecule. Its intermediate exits by discard at its
ligand-specific off-rate or by forward commitment at a common rate k. Product is a sink.
Speed here is correct product current per unit correct input.

The catalog power law concerns wrong/right odds, and gives a sharp limiting lower
bound as k tends to zero from above. At k > 0 and positive gap the bound is strict
for every nonempty cascade. The normalized error fraction is odds / (1 + odds).
Linear fuel stoichiometry applies to an individual successful path. Per correct product,
the steady supply must also pay for discarded and wrong molecules. Chemical work below
uses an externally specified positive free energy per fuel. Exact irreversibility is a
coarse-graining and implies no finite microscopic log forward/backward rate ratio.

## ModelAssumptions

- **Premise structure**: `ModelAssumptions` fixes the binding gap, thermal energy, commitment
  rate and fuel work. The correct-to-wrong off-rate ratio is `boltzmann gap thermal`.
- **Physical idealizations**: Equilibrated inputs feed identical irreversible trials with unit
  wrong off-rate.
- **Validity regime**: Positive gap and thermal energy give a ratio strictly between zero and
  one. Commitment and fuel work are positive.
- **Failure modes**: Zero gap removes discrimination. Zero commitment prevents correct output
  after a trial and makes work per product undefined physically.
- **Regime-independent results**: `successful_path_work` counts fuel on a successful path for any
  real work per entry.
-/

namespace FormalChem.Biochemistry.KineticProofreading

noncomputable section

def boltzmann (gap thermal : ℝ) : ℝ := Real.exp (-(gap / thermal))

/-- Fraction of a trial's incoming current reaching the next intermediate. -/
def pass (k off : ℝ) : ℝ := k / (k + off)

/-- Steady forward current after n trials, normalized to the initial supply. -/
def current (input k off : ℝ) : ℕ → ℝ
  | 0 => input
  | n + 1 => current input k off n * pass k off

/-- Cumulative fuel work per unit time for a single ligand stream. -/
def power (input k off drive : ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => power input k off drive n + drive * current input k off n

def odds (f k : ℝ) (n : ℕ) : ℝ := current f k 1 n / current 1 k f n

private lemma current_formula (input k off : ℝ) (n : ℕ) :
    current input k off n = input * pass k off ^ n := by
  induction n with
  | zero => simp [current]
  | succ n ih => rw [current, ih, pow_succ, mul_assoc]

private lemma pass_bounds {k off : ℝ} (hk : 0 < k) (ho : 0 < off) :
    0 < pass k off ∧ pass k off < 1 := by
  unfold pass
  exact ⟨by positivity, (div_lt_one (by positivity)).2 (by linarith)⟩

/-- Detailed balance for each ligand fixes equilibrium occupancy odds. -/
theorem detailedBalance_odds {gap thermal supply right wrong : ℝ} (hr : 0 < right)
    (hR : supply = boltzmann gap thermal * right) (hW : supply = 1 * wrong) :
    wrong / right = boltzmann gap thermal := by
  apply (div_eq_iff hr.ne').2
  linarith only [hR, hW]

/-- The stationary mass-action equation determines both competing exit currents. -/
theorem stationary_exit_currents {input k off x : ℝ} (hk : 0 < k) (ho : 0 < off)
    (balance : input = k * x + off * x) :
    k * x = input * pass k off ∧ off * x = input * (1 - pass k off) := by
  rw [balance]
  unfold pass
  constructor <;> field_simp [show k + off ≠ 0 by positivity]
  ring

theorem cascade_odds {f k : ℝ} (hf : 0 < f) (hk : 0 < k) (n : ℕ) :
    odds f k n = f * ((k + f) / (k + 1)) ^ n := by
  simp only [odds, current_formula, one_mul, mul_div_assoc, ← div_pow, pass]
  congr 2
  field_simp

private lemma factor_bounds {f k : ℝ} (hf : f < 1) (hk : 0 < k) :
    f < (k + f) / (k + 1) ∧ (k + f) / (k + 1) < 1 := by
  constructor
  · apply (lt_div_iff₀ (by positivity)).2
    nlinarith [mul_pos hk (sub_pos.mpr hf)]
  · exact (div_lt_one (by positivity)).2 (by linarith)

theorem cascade_strict_floor {f k : ℝ} (hf : 0 < f) (h₁ : f < 1) (hk : 0 < k) (n : ℕ) :
    f ^ (n + 2) < odds f k (n + 1) := by
  rw [cascade_odds hf hk, pow_succ f (n + 1), mul_comm _ f]
  exact mul_lt_mul_of_pos_left
    (pow_lt_pow_left₀ (factor_bounds h₁ hk).1 hf.le (Nat.succ_ne_zero n)) hf

theorem single_trial_bounds {f k : ℝ} (hf : 0 < f) (h₁ : f < 1) (hk : 0 < k) :
    f ^ 2 < odds f k 1 ∧ odds f k 1 < f := by
  refine ⟨cascade_strict_floor hf h₁ hk 0, ?_⟩
  rw [cascade_odds hf hk, pow_one]
  simpa using mul_lt_mul_of_pos_left (factor_bounds h₁ hk).2 hf

/-- Positive-rate approach witnesses sharpness; for at least one trial speed vanishes. -/
theorem sharp_floor_limit {f : ℝ} (hf : 0 < f) (n : ℕ) :
    Filter.Tendsto (fun k => odds f k n) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (f ^ (n + 1))) ∧
    Filter.Tendsto (fun k => current 1 k f (n + 1)) (nhdsWithin 0 (Set.Ioi 0))
      (nhds 0) := by
  constructor
  · have h : ContinuousAt (fun k : ℝ => f * ((k + f) / (k + 1)) ^ n) 0 := by fun_prop (disch := norm_num)
    have lim : Filter.Tendsto (fun k : ℝ => f * ((k + f) / (k + 1)) ^ n)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (f ^ (n + 1))) := by
      simpa [pow_succ, mul_comm] using (h.continuousWithinAt (s := Set.Ioi 0)).tendsto
    apply lim.congr'
    filter_upwards [self_mem_nhdsWithin] with k hk
    exact (cascade_odds hf hk n).symm
  · simp only [current_formula, one_mul, pass]
    have h : ContinuousAt (fun k : ℝ => (k / (k + f)) ^ (n + 1)) 0 := by
      fun_prop (disch := simpa using hf.ne')
    simpa using h.continuousWithinAt (s := Set.Ioi 0) |>.tendsto

theorem finite_rate_counterexample : odds (1/2) 1 1 = 3/8 ∧ (1/2 : ℝ)^2 < 3/8 := by
  norm_num [odds, current, pass]

theorem normalized_error_fraction {right wrong : ℝ} (hr : 0 < right) (hw : 0 ≤ wrong) :
    wrong / (right + wrong) = (wrong / right) / (1 + wrong / right) := by
  field_simp

/-- At fixed input the excess over the squared floor exceeds a positive multiple of speed. -/
theorem speed_error_bound {f k : ℝ} (hf : 0 < f) (h₁ : f < 1) (hk : 0 < k) :
    f^2 * (1 - f) * current 1 k f 1 < odds f k 1 - f^2 := by
  rw [cascade_odds hf hk]
  simp only [current, one_mul, pass, pow_one]
  field_simp [show 0 < k + f by positivity, show 0 < k + 1 by positivity]
  nlinarith [mul_pos (mul_pos hf (sq_pos_of_pos hk)) (sq_pos_of_pos (sub_pos.mpr h₁))]

/-- Counting one fuel on entry to either branch gives work per correct product. -/
theorem work_per_correct_product {f k drive : ℝ} (hf : 0 < f) (hk : 0 < k) :
    ((power 1 k f drive 1 + power f k 1 drive 1) / current 1 k f 1) *
      current 1 k f 1 = drive * (1 + f) := by
  simp [power, current, (pass_bounds hk hf).1.ne', mul_add]

/-- Strict joint bound: forcing odds towards the floor drives work per correct product up. -/
theorem work_error_bound {f k drive : ℝ} (hf : 0 < f) (h₁ : f < 1) (hk : 0 < k)
    (hd : 0 < drive) :
    drive * (1 + f) * (f^2 * (1 - f)) <
      ((power 1 k f drive 1 + power f k 1 drive 1) / current 1 k f 1) *
        (odds f k 1 - f^2) := by
  have hcost : 0 < (power 1 k f drive 1 + power f k 1 drive 1) / current 1 k f 1 := by
    simp only [power, current, zero_add, mul_one, one_mul]
    exact div_pos (by positivity) (pass_bounds hk hf).1
  rw [← work_per_correct_product (drive := drive) hf hk]
  calc
    _ = _ * (f ^ 2 * (1 - f) * current 1 k f 1) := by ring
    _ < _ := mul_lt_mul_of_pos_left (speed_error_bound hf h₁ hk) hcost

/-- Every trial receives at least the eventual output; multiplying by the fuel work
bounds the power of either stream by n activation payments per successful molecule. -/
theorem cascade_fuel_lower_bound {input k off drive : ℝ} (hi : 0 ≤ input)
    (hk : 0 < k) (ho : 0 < off) (hd : 0 ≤ drive) (n : ℕ) :
    (n : ℝ) * drive * current input k off n ≤ power input k off drive n := by
  induction n with
  | zero => simp [power]
  | succ n ih =>
    have hp := pass_bounds hk ho
    have hc : 0 ≤ current input k off n := by
      rw [current_formula]
      exact mul_nonneg hi (pow_nonneg hp.1.le _)
    have hstep : current input k off (n+1) ≤ current input k off n := by
      simpa [current] using mul_le_mul_of_nonneg_left hp.2.le hc
    simp only [Nat.cast_succ, power]
    calc
      _ ≤ ((n : ℝ) + 1) * drive * current input k off n :=
        mul_le_mul_of_nonneg_left hstep (by positivity)
      _ ≤ _ := by linarith

/-- Mean work per correct product can more than double from one trial to two. -/
theorem linear_cost_counterexample :
    2 * ((power 1 1 (1/2) 1 1 + power (1/2) 1 1 1 1) / current 1 1 (1/2) 1) <
      (power 1 1 (1/2) 1 2 + power (1/2) 1 1 1 2) / current 1 1 (1/2) 2 := by
  norm_num [power, current, pass]

/-- Additive work for the entries along one successful trajectory. -/
theorem successful_path_work (drive : ℝ) (n : ℕ) :
    (∑ _i : Fin n, drive) = (n : ℝ) * drive := by simp

/-- Positive energy and rate scales of the driven cascade. -/
structure ModelAssumptions where
  /-- Binding free-energy advantage of the correct ligand. -/
  gap : ℝ
  /-- Thermal energy in the same units as the gap. -/
  thermal : ℝ
  /-- Forward rate relative to the wrong off-rate. -/
  k : ℝ
  /-- Free energy spent per trial entry. -/
  drive : ℝ
  /-- Binding favors the correct ligand. -/
  gap_pos : 0 < gap
  /-- Temperature is strictly positive. -/
  thermal_pos : 0 < thermal
  /-- Forward commitment competes with discard. -/
  k_pos : 0 < k
  /-- Each entry costs positive work. -/
  drive_pos : 0 < drive

/-- One thermal unit of discrimination with unit commitment and wrong off-rates. -/
theorem modelAssumptions_nonempty : Nonempty ModelAssumptions :=
  ⟨⟨1, 1, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩

private theorem factor_range (m : ModelAssumptions) :
    0 < boltzmann m.gap m.thermal ∧ boltzmann m.gap m.thermal < 1 :=
  ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_neg_of_pos (div_pos m.gap_pos m.thermal_pos))⟩

/-- Any nonempty cascade at finite positive rate misses the ideal power-law floor. -/
theorem ModelAssumptions.strict_floor (m : ModelAssumptions) (n : ℕ) :
    boltzmann m.gap m.thermal ^ (n + 2) < odds (boltzmann m.gap m.thermal) m.k (n + 1) :=
  cascade_strict_floor (factor_range m).1 (factor_range m).2 m.k_pos n

/-- The correct current gives a lower bound on excess odds in one trial. -/
theorem ModelAssumptions.speed_bound (m : ModelAssumptions) :
    let f := boltzmann m.gap m.thermal
    f ^ 2 * (1 - f) * current 1 m.k f 1 < odds f m.k 1 - f ^ 2 :=
  speed_error_bound (factor_range m).1 (factor_range m).2 m.k_pos

/-- Work per correct product times excess odds has a positive lower bound. -/
theorem ModelAssumptions.work_bound (m : ModelAssumptions) :
    let f := boltzmann m.gap m.thermal
    m.drive * (1 + f) * (f ^ 2 * (1 - f)) <
      ((power 1 m.k f m.drive 1 + power f m.k 1 m.drive 1) / current 1 m.k f 1) *
        (odds f m.k 1 - f ^ 2) :=
  work_error_bound (factor_range m).1 (factor_range m).2 m.k_pos m.drive_pos

end
end FormalChem.Biochemistry.KineticProofreading
