import ChemPaperLib.Kinetics.MassAction
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.ZMod.Defs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# A reversible single catalytic cycle

Edge `i` runs from intermediate `i` to `i+1` modulo the number of steps.
The catalyst is closed, while external reactant/product activities may be fixed by
reservoirs. At fixed activities the catalyst equations are first order. Flux has
units of concentration/time; turnover frequency is flux per total catalyst.

For standard rate pairs `f,b`, external step quotients `q` enter the reverse
coefficient as `b*q` (common activity factors can be absorbed into both rates).
An independent thermodynamic equilibrium constant constrains the *standard*
rate ratios. The working reservoirs need not have their equilibrium composition.
-/

namespace ChemPaperLib.OrganicAndInorganic.OrganometallicCatalyticCycle

noncomputable section

open ChemPaperLib.Kinetics
open scoped BigOperators Fin.CommRing

variable {n : ℕ} [NeZero n]

abbrev Profile (n : ℕ) := Rates (Fin n)

def flux (f b x : Profile n) (i : Fin n) : ℝ := f i * x i - b i * x (i + 1)

def velocity (f b x : Profile n) (i : Fin n) : ℝ := flux f b x (i - 1) - flux f b x i

def Steady (f b x : Profile n) : Prop := ∀ i, velocity f b x i = 0

def total (x : Profile n) : ℝ := ∑ i, x i

def turnover (f b x : Profile n) : ℝ := flux f b x 0 / total x

/-- At every vertex the steady equation equates the incoming and outgoing currents. -/
theorem steady_iff_common_flux (f b x : Profile n) :
    Steady f b x ↔ ∀ i, flux f b x i = flux f b x 0 := by
  constructor
  · intro h i
    have step (j : Fin n) : flux f b x (j + 1) = flux f b x j := by
      simpa [velocity] using (sub_eq_zero.mp (h (j + 1))).symm
    have walk (k : ℕ) : flux f b x (k : Fin n) = flux f b x 0 := by
      induction k with
      | zero => simp
      | succ k ih => rw [Nat.cast_succ, step, ih]
    simpa using walk i.val
  · intro h i
    exact sub_eq_zero.mpr ((h _).trans (h _).symm)

/-- The sum of the concentration derivatives vanishes at every state. -/
theorem catalyst_balance (f b x : Profile n) : ∑ i, velocity f b x i = 0 := by
  simp only [velocity, Finset.sum_sub_distrib]
  apply sub_eq_zero.mpr
  simpa only [Equiv.coe_addRight, sub_eq_add_neg] using
    Equiv.sum_comp (Equiv.addRight (-1 : Fin n)) (flux f b x)

/-- Along any trajectory solving the mass-action ODE, total catalyst is constant. -/
theorem catalyst_conserved (f b : Profile n) (x : ℝ → Profile n)
    (ode : ∀ t i, HasDerivAt (fun s => x s i) (velocity f b (x t) i) t) (s t : ℝ) :
    total (x s) = total (x t) := by
  have hd (u : ℝ) : HasDerivAt (fun v => total (x v)) 0 u := by
    simpa [total, Finset.sum_fn, catalyst_balance] using
      (HasDerivAt.sum (u := Finset.univ) fun i _ => ode u i)
  exact is_const_of_deriv_eq_zero (fun u => (hd u).differentiableAt) (fun u => (hd u).deriv) s t

theorem turnover_eq_common_flux (f b x : Profile n) (hs : Steady f b x) (i : Fin n) :
    turnover f b x = flux f b x i / total x := by
  rw [(steady_iff_common_flux _ _ _).mp hs i, turnover]

def rateProduct (f : Profile n) : ℝ := ∏ i, f i

/-- Time contribution of the cut after `r` edges from root `i`: the product of
reverse/forward ratios on the traversed edges divided by the cut's forward rate. -/
def pathTime (f b : Profile n) (i : Fin n) (r : ℕ) : ℝ :=
  (∏ j ∈ Finset.range r, b (i + (j : Fin n)) / f (i + (j : Fin n))) / f (i + (r : Fin n))

/-- Cut edge i+r. The first r edges point backwards towards i, and all edges
after the cut point forwards towards i. For a one-step cycle both products are empty. -/
def pathWeight (f b : Profile n) (i r : Fin n) : ℝ :=
  (∏ j ∈ Finset.range r.val, b (i + (j : Fin n))) *
  ∏ j ∈ Finset.range (n - (r.val + 1)), f (i + ((r.val + 1 + j : ℕ) : Fin n))

def rootWeight (f b : Profile n) (i : Fin n) : ℝ := ∑ r, pathWeight f b i r

def denominator (f b : Profile n) : ℝ := ∑ i, rootWeight f b i

omit [NeZero n] in
private theorem prod_pos {f : Profile n} (hf : PosRates f) : 0 < rateProduct f :=
  Finset.prod_pos fun i _ => hf i

private theorem time_pos {f b : Profile n} (hf : PosRates f) (hb : PosRates b)
    (i : Fin n) (r : ℕ) : 0 < pathTime f b i r :=
  div_pos (Finset.prod_pos fun _ _ => div_pos (hb _) (hf _)) (hf _)

private theorem walk_product (a : Profile n) (i : Fin n) :
    (∏ j ∈ Finset.range n, a (i + (j : Fin n))) = rateProduct a := by
  rw [← Fin.prod_univ_eq_prod_range]
  simpa [rateProduct] using Equiv.prod_comp (Equiv.addLeft i) a

private theorem weight_eq_scaled_time (f b : Profile n) (hf : PosRates f) (i r : Fin n) :
    pathWeight f b i r = rateProduct f * pathTime f b i r.val := by
  let g (j : ℕ) := f (i + (j : Fin n))
  have split : rateProduct f = ((∏ j ∈ Finset.range r.val, g j) * g r.val) *
      ∏ j ∈ Finset.range (n - (r.val + 1)), g (r.val + 1 + j) := by
    calc
      rateProduct f = ∏ j ∈ Finset.range n, g j := (walk_product f i).symm
      _ = ∏ j ∈ Finset.range ((r.val + 1) + (n - (r.val + 1))), g j := by
        rw [Nat.add_sub_of_le r.isLt]
      _ = _ := by rw [Finset.prod_range_add, Finset.prod_range_succ]
  have hpre : 0 < ∏ j ∈ Finset.range r.val, g j := Finset.prod_pos fun j _ => hf _
  unfold pathWeight pathTime
  rw [Finset.prod_div_distrib, split]
  change _ = _ * ((_ / (∏ j ∈ Finset.range r.val, g j)) / g r.val)
  field_simp [hpre.ne', show g r.val ≠ 0 from (hf _).ne']
  ring

private theorem root_eq_scaled_sum (f b : Profile n) (hf : PosRates f) (i : Fin n) :
    rootWeight f b i = rateProduct f * ∑ r : Fin n, pathTime f b i r.val := by
  simp only [rootWeight, weight_eq_scaled_time f b hf, Finset.mul_sum]

private theorem walk_identity (f b x : Profile n) (hf : PosRates f) (hs : Steady f b x)
    (i : Fin n) (m : ℕ) :
    x i = flux f b x 0 * (∑ r ∈ Finset.range m, pathTime f b i r) +
      (∏ j ∈ Finset.range m, b (i + (j : Fin n)) / f (i + (j : Fin n))) * x (i + (m : Fin n)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    let j := i + (m : Fin n)
    have eqj := (steady_iff_common_flux f b x).mp hs j
    have localEq : x j = flux f b x 0 / f j + b j / f j * x (j + 1) := by
      unfold flux at eqj ⊢
      field_simp [(hf j).ne']
      linarith
    rw [Finset.sum_range_succ, Finset.prod_range_succ, Nat.cast_succ, ← add_assoc]
    conv_lhs => rw [ih]
    change _ + _ * x j = _
    rw [localEq]
    unfold pathTime
    ring

/-- Iterating the measured steady current once around the ring eliminates the
unknown concentration at the end of the walk, including at zero driving. -/
theorem cycle_path_identity (f b x : Profile n) (hf : PosRates f) (hs : Steady f b x)
    (i : Fin n) :
    (rateProduct f - rateProduct b) * x i = flux f b x 0 * rootWeight f b i := by
  have h := walk_identity f b x hf hs i n
  rw [Finset.prod_div_distrib, walk_product, walk_product, Fin.natCast_self, add_zero,
    ← Fin.sum_univ_eq_sum_range] at h
  field_simp [(prod_pos hf).ne'] at h
  rw [root_eq_scaled_sum _ _ hf]
  linarith only [h]

theorem path_denominator_pos (f b : Profile n) (hf : PosRates f) (hb : PosRates b) :
    0 < denominator f b := by
  simp only [denominator, root_eq_scaled_sum f b hf]
  exact Finset.sum_pos (fun i _ => mul_pos (prod_pos hf)
    (Finset.sum_pos (fun r _ => time_pos hf hb i r.val) Finset.univ_nonempty)) Finset.univ_nonempty

/-- Christiansen's exact steady-state turnover law, with all rooted path weights. -/
theorem turnover_closed_form (f b x : Profile n) (hf : PosRates f) (hb : PosRates b)
    (hs : Steady f b x) (hx : 0 < total x) :
    turnover f b x = (rateProduct f - rateProduct b) / denominator f b := by
  apply (div_eq_div_iff hx.ne' (path_denominator_pos f b hf hb).ne').mpr
  have h := Finset.sum_congr (s₁ := Finset.univ) rfl
    (fun i _ => cycle_path_identity f b x hf hs i)
  simpa only [← Finset.mul_sum, denominator, total] using h.symm

/-- At equilibrium the external quotients multiply to the specified overall K,
and each labelled forward flux balances its own reverse flux. -/
def HasDetailedState (f b : Profile n) (K : ℝ) : Prop :=
  ∃ a z : Profile n, IsPos a ∧ IsPos z ∧ rateProduct a = K ∧
    ∀ i, f i * z i = b i * a i * z (i + 1)

/-- Equilibrium product/reactant activity ratio of a single elementary step. -/
theorem step_equilibrium_ratio (f b a z : Profile n) (hb : PosRates b) (hz : IsPos z)
    (i : Fin n) (h : f i * z i = b i * a i * z (i + 1)) :
    f i / b i = a i * (z (i + 1) / z i) := by
  field_simp [(hb i).ne', (hz i).ne']
  linarith only [h]

/-- The intermediate activity ratios telescope because cyclic translation permutes them. -/
theorem equilibrium_product (f b : Profile n) (K : ℝ) (hb : PosRates b)
    (h : HasDetailedState f b K) : (∏ i, f i / b i) = K := by
  obtain ⟨a, z, _, hz, ha, he⟩ := h
  simp_rw [fun i => step_equilibrium_ratio f b a z hb hz i (he i)]
  have hshift : (∏ i, z (i + 1)) = ∏ i, z i := by
    simpa only [Equiv.coe_addRight] using Equiv.prod_comp (Equiv.addRight (1 : Fin n)) z
  rw [Finset.prod_mul_distrib, Finset.prod_div_distrib, hshift]
  change rateProduct a * (rateProduct z / rateProduct z) = K
  rwa [div_self (prod_pos hz).ne', mul_one]

theorem inconsistent_no_detailed_balance (f b : Profile n) (K : ℝ) (hb : PosRates b)
    (hne : (∏ i, f i / b i) ≠ K) : ¬ HasDetailedState f b K :=
  fun h => hne (equilibrium_product f b K hb h)

/-- Two labelled steps, both standard ratios 2, cannot describe a net reaction with K=1. -/
theorem inconsistent_example :
    ¬ HasDetailedState (n := 2) (fun _ => 2) (fun _ => 1) 1 := by
  apply inconsistent_no_detailed_balance
  · intro i
    norm_num
  · norm_num [Fin.prod_univ_two]

def effectiveReverse (b q : Profile n) : Profile n := fun i => b i * q i

def reactionFreeEnergy (RT K : ℝ) (q : Profile n) : ℝ := RT * Real.log (rateProduct q / K)

/-- The independently specified reaction free energy at the working activities
has the opposite sign to the steady turnover. -/
theorem driving_iff_positive_turnover (f b q x : Profile n) (RT K : ℝ)
    (hf : PosRates f) (hb : PosRates b) (hq : IsPos q) (hRT : 0 < RT)
    (he : HasDetailedState f b K) (hs : Steady f (effectiveReverse b q) x) (hx : 0 < total x) :
    reactionFreeEnergy RT K q < 0 ↔ 0 < turnover f (effectiveReverse b q) x := by
  have hr : PosRates (effectiveReverse b q) := fun i => mul_pos (hb i) (hq i)
  have hK := equilibrium_product f b K hb he
  rw [Finset.prod_div_distrib] at hK
  change rateProduct f / rateProduct b = K at hK
  have hKpos : 0 < K := hK ▸ div_pos (prod_pos hf) (prod_pos hb)
  have hsign (a : ℝ) : RT * a < 0 ↔ a < 0 := by
    simpa only [mul_zero] using (mul_lt_mul_iff_right₀ (b := a) (c := 0) hRT)
  rw [reactionFreeEnergy, hsign,
    Real.log_neg_iff (div_pos (prod_pos hq) hKpos), div_lt_one hKpos,
    turnover_closed_form f _ x hf hr hs hx, div_pos_iff_of_pos_right (path_denominator_pos _ _ hf hr),
    sub_pos, ← hK, lt_div_iff₀ (prod_pos hb)]
  simp only [rateProduct, effectiveReverse, Finset.prod_mul_distrib, mul_comm]

/-- Forward and reverse activation free energies share the transition state on each edge. -/
def eyringRate (ν RT : ℝ) (barrier : Profile n) : Profile n :=
  fun i => ν * Real.exp (-barrier i / RT)

/-- Energy of the cut transition state relative to intermediate i on the unrolled
cycle. A−B is the step reaction free energy, including working activities. -/
def pathSpan (A B : Profile n) (i : Fin n) (r : ℕ) : ℝ :=
  (∑ j ∈ Finset.range r, (A (i + (j : Fin n)) - B (i + (j : Fin n)))) + A (i + (r : Fin n))

def energeticSpan (A B : Profile n) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun p : Fin n × Fin n => pathSpan A B p.1 p.2.val)

theorem eyring_path_time (ν RT : ℝ) (A B : Profile n) (hν : 0 < ν) (hRT : 0 < RT)
    (i : Fin n) (r : ℕ) :
    pathTime (eyringRate ν RT A) (eyringRate ν RT B) i r = Real.exp (pathSpan A B i r / RT) / ν := by
  have hr (k : Fin n) : eyringRate ν RT B k / eyringRate ν RT A k =
      Real.exp ((A k - B k) / RT) := by
    rw [eyringRate, eyringRate, mul_div_mul_left _ _ hν.ne', ← Real.exp_sub]
    congr 1
    field_simp [hRT.ne']
    ring
  simp only [pathTime, hr]
  simp only [pathSpan, add_div, Real.exp_add, eyringRate, neg_div, Real.exp_neg]
  rw [div_eq_mul_inv (∑ _ ∈ _, _), Finset.sum_mul, Real.exp_sum]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

private theorem denominator_ge_time {f b : Profile n} (hf : PosRates f) (hb : PosRates b)
    (i r : Fin n) : rateProduct f * pathTime f b i r.val ≤ denominator f b := by
  have hroot (k : Fin n) : 0 ≤ rootWeight f b k := by
    rw [root_eq_scaled_sum _ _ hf]
    exact mul_nonneg (prod_pos hf).le (Finset.sum_nonneg fun _ _ => (time_pos hf hb _ _).le)
  apply le_trans _ (Finset.single_le_sum (s := Finset.univ) (f := rootWeight f b)
    (fun k _ => hroot k) (Finset.mem_univ i))
  rw [root_eq_scaled_sum _ _ hf]
  exact mul_le_mul_of_nonneg_left (Finset.single_le_sum
    (fun (k : Fin n) _ => (time_pos hf hb i k.val).le) (Finset.mem_univ r)) (prod_pos hf).le

/-- Keeping the largest intermediate/transition-state contribution bounds the
forward turnover by the Eyring frequency at the energetic span. -/
theorem energetic_span_upper_bound (ν RT : ℝ) (A B x : Profile n) (hν : 0 < ν) (hRT : 0 < RT)
    (hs : Steady (eyringRate ν RT A) (eyringRate ν RT B) x) (hx : 0 < total x) :
    turnover (eyringRate ν RT A) (eyringRate ν RT B) x ≤ ν * Real.exp (-energeticSpan A B / RT) := by
  let f := eyringRate ν RT A
  let b := eyringRate ν RT B
  have hf : PosRates f := fun _ => mul_pos hν (Real.exp_pos _)
  have hb : PosRates b := fun _ => mul_pos hν (Real.exp_pos _)
  obtain ⟨⟨i, r⟩, _, he⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := Fin n × Fin n))
    (fun p => pathSpan A B p.1 p.2.val)
  change energeticSpan A B = pathSpan A B i r.val at he
  have ht := time_pos hf hb i r.val
  have hbound : turnover f b x ≤ 1 / pathTime f b i r.val := by
    rw [turnover_closed_form f b x hf hb hs hx]
    apply (div_le_div_iff₀ (path_denominator_pos f b hf hb) ht).mpr
    rw [one_mul]
    exact le_trans (mul_le_mul_of_nonneg_right (sub_le_self _ (prod_pos hb).le) ht.le)
      (denominator_ge_time hf hb i r)
  rw [eyring_path_time ν RT A B hν hRT, ← he] at hbound
  simpa [neg_div, Real.exp_neg, div_eq_mul_inv] using hbound

structure ModelAssumptions (n : ℕ) [NeZero n] where
  forward : Profile n
  reverse : Profile n
  quotient : Profile n
  concentration : Profile n
  RT : ℝ
  Keq : ℝ
  forward_pos : PosRates forward
  reverse_pos : PosRates reverse
  quotient_pos : IsPos quotient
  concentration_pos : IsPos concentration
  RT_pos : 0 < RT
  equilibrium : HasDetailedState forward reverse Keq
  steady : Steady forward (effectiveReverse reverse quotient) concentration

/-- A driven two-intermediate cycle, with an independently balanced equilibrium
composition, carries strictly positive working current at both steps. -/
theorem model_exists : ∃ M : ModelAssumptions 2,
    M.Keq = 4 ∧ turnover M.forward (effectiveReverse M.reverse M.quotient) M.concentration = 1 / 2 := by
  let M : ModelAssumptions 2 := {
    forward := fun _ => 2, reverse := fun _ => 1, quotient := fun _ => 1,
    concentration := fun _ => 1, RT := 1, Keq := 4,
    forward_pos := fun _ => by norm_num, reverse_pos := fun _ => by norm_num,
    quotient_pos := fun _ => by norm_num, concentration_pos := fun _ => by norm_num,
    RT_pos := by norm_num,
    equilibrium := ⟨fun _ => 2, fun _ => 1, fun _ => by norm_num, fun _ => by norm_num,
      by norm_num [rateProduct, Fin.prod_univ_two], fun _ => by norm_num⟩,
    steady := fun _ => by simp [velocity, flux, effectiveReverse] }
  refine ⟨M, rfl, ?_⟩
  norm_num [M, turnover, flux, total, effectiveReverse, Fin.sum_univ_two]

theorem modelAssumptions_bridge (M : ModelAssumptions n) :
    let f := M.forward
    let b := effectiveReverse M.reverse M.quotient
    let x := M.concentration
    (∀ i, flux f b x i = flux f b x 0) ∧ (∑ i, velocity f b x i) = 0 ∧
      turnover f b x = (rateProduct f - rateProduct b) / denominator f b ∧
      (∏ i, f i / M.reverse i) = M.Keq ∧
      (reactionFreeEnergy M.RT M.Keq M.quotient < 0 ↔ 0 < turnover f b x) := by
  have hb : PosRates (effectiveReverse M.reverse M.quotient) :=
    fun i => mul_pos (M.reverse_pos i) (M.quotient_pos i)
  have hx : 0 < total M.concentration :=
    Finset.sum_pos (fun i _ => M.concentration_pos i) Finset.univ_nonempty
  exact ⟨(steady_iff_common_flux _ _ _).mp M.steady, catalyst_balance _ _ _,
    turnover_closed_form _ _ _ M.forward_pos hb M.steady hx,
    equilibrium_product _ _ _ M.reverse_pos M.equilibrium,
    driving_iff_positive_turnover _ _ _ _ _ _ M.forward_pos M.reverse_pos M.quotient_pos
      M.RT_pos M.equilibrium M.steady hx⟩

end
end ChemPaperLib.OrganicAndInorganic.OrganometallicCatalyticCycle
