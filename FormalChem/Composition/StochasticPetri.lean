module

public import Chemlib.Composition.TInvariants
public import Chemlib.Kinetics.MassAction
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Data.Nat.Choose.Cast
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Moments.Variance

/-!
# Stochastic mass action on Petri markings

The rates use unordered selections of reactants. A reaction that fires back to
the same marking contributes zero to the state generator. On the countable
lattice the conservative Q-matrix specifies the jump dynamics up to explosion.

Reference: D. F. Anderson and T. G. Kurtz, *Stochastic Analysis of Biochemical
Systems* (2015), Ch. 1.

## Physical Scope
- Quantities use the units and types declared by this module.
- Positivity and regularity hypotheses mark its admissible regime.
- Equations follow the stated coordinates and constitutive conventions.
- Results cover the finite or asymptotic regime in their hypotheses.
- Behavior outside those hypotheses is not inferred by these results.
-/

@[expose] public section

namespace FormalChem.Composition.StochasticPetri

open Chemlib.Kinetics Chemlib.Composition.PetriNet
open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Topology

noncomputable section

variable {S R : Type*} [Fintype S] [Fintype R]

/-- A finite net with a nonnegative rate constant for each channel. -/
structure Network (S R : Type*) [Fintype S] [Fintype R] extends Net S R where
  /-- Reaction rate constant. -/
  rate : R → ℝ
  rate_nonneg : ∀ r, 0 ≤ rate r

variable (N : Network S R)

/-- Number of distinct selections of the reactant multiset, times the rate constant. -/
def propensity (x : Marking S) (r : R) : ℝ :=
  N.rate r * ∏ s, ((x s).choose (N.input s r) : ℝ)

/-- Stochastic propensities are nonnegative. -/
theorem propensity_nonneg (x : Marking S) (r : R) : 0 ≤ propensity N x r :=
  mul_nonneg (N.rate_nonneg r) (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)

/-- An insufficient marking gives zero propensity. -/
theorem propensity_zero_of_insufficient {x : Marking S} {r : R} {s : S}
    (h : x s < N.input s r) : propensity N x r = 0 := by
  classical
  unfold propensity
  apply mul_eq_zero_of_right
  exact Finset.prod_eq_zero (Finset.mem_univ s) (by simp [Nat.choose_eq_zero_of_lt h])

/-- On enabled channels this is the target of the ordinary Petri firing rule. -/
def jump (x : Marking S) (r : R) : Marking S := N.output.col r + (x - N.input.col r)

/-- Nonzero propensity enables the transition. -/
theorem fire_of_propensity_ne_zero {x : Marking S} {r : R} (h : propensity N x r ≠ 0) :
    Fire N.toNet x r (jump N x r) := by
  refine ⟨x - N.input.col r, funext fun s => ?_, rfl⟩
  exact (Nat.add_sub_of_le (le_of_not_gt fun hlt => h (propensity_zero_of_insufficient N hlt))).symm

/-- Infinitesimal generator acting on observables. -/
def generator (f : Marking S → ℝ) (x : Marking S) : ℝ :=
  ∑ r, propensity N x r * (f (jump N x r) - f x)

/-- Total rate of firing events (including firings with zero displacement). -/
def activity (x : Marking S) : ℝ := ∑ r, propensity N x r

/-- Conditional probabilities of the channel labels at an active marking. -/
theorem channel_probabilities (x : Marking S) (ha : 0 < activity N x) :
    (∀ r, 0 ≤ propensity N x r / activity N x) ∧
    ∑ r, propensity N x r / activity N x = 1 :=
  ⟨fun r => div_nonneg (propensity_nonneg N x r) ha.le, by
    rw [← Finset.sum_div, ← activity, div_self ha.ne']⟩

/-- Expectation at elapsed time `h` when stopped immediately after the first firing.
The holding time is exponential and, conditional on firing, the channel label is
sampled in proportion to its propensity. A marking with zero activity is absorbing. -/
def firstEventExpectation (f : Marking S → ℝ) (x : Marking S) (h : ℝ) : ℝ :=
  if 0 < activity N x then
    let p := cdf (expMeasure (activity N x)) h
    (1 - p) * f x + p * ∑ r, (propensity N x r / activity N x) * f (jump N x r)
  else f x

/-- The right derivative of the first-event law recovers the infinitesimal generator. -/
theorem firstEvent_generator (f : Marking S → ℝ) (x : Marking S) :
    HasDerivWithinAt (firstEventExpectation N f x) (generator N f x) (Ici 0) 0 := by
  by_cases ha : 0 < activity N x
  · let a := activity N x
    let m := ∑ r, propensity N x r / a * f (jump N x r)
    have he : HasDerivAt (fun h : ℝ => Real.exp (-(a * h))) (-a) 0 := by
      simpa using (((hasDerivAt_id' (0 : ℝ)).const_mul a).neg.exp)
    have hd := (he.mul_const (f x)).add ((he.const_sub 1).mul_const m)
    have hg : generator N f x = -a * f x + - -a * m := by
      simp only [generator, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
      simp only [m, Finset.mul_sum, neg_neg]
      have hcancel (r : R) : a * (propensity N x r / a * f (jump N x r)) =
          propensity N x r * f (jump N x r) := by field_simp [show a ≠ 0 from ha.ne']
      simp_rw [hcancel]
      change _ - a * f x = _
      ring
    rw [hg]
    apply hd.hasDerivWithinAt.congr
    · intro h hh
      simp [firstEventExpectation, ha, cdf_expMeasure_eq ha, mem_Ici.mp hh, a, m, Pi.add_apply]
    · simp [firstEventExpectation, ha, cdf_expMeasure_eq ha, a, m, Pi.add_apply]
  · have hz : activity N x = 0 :=
      le_antisymm (le_of_not_gt ha) (Finset.sum_nonneg fun r _ => propensity_nonneg N x r)
    have hr := (Finset.sum_eq_zero_iff_of_nonneg (fun r _ => propensity_nonneg N x r)).mp hz
    change HasDerivWithinAt (fun u => firstEventExpectation N f x u) _ _ _
    simpa [firstEventExpectation, ha, generator, hr] using
      (hasDerivWithinAt_const (x := (0 : ℝ)) (s := Ici 0) (f x))

/-- Difference of an arrival and a departure atom for each channel. -/
def qMatrix (x y : Marking S) : ℝ := by
  classical
  exact ∑ r, ((if y = jump N x r then propensity N x r else 0) -
              (if y = x then propensity N x r else 0))

/-- Off-diagonal transition rates are nonnegative. -/
theorem qMatrix_nonneg_offDiagonal {x y : Marking S} (h : x ≠ y) : 0 ≤ qMatrix N x y := by
  classical
  simp only [qMatrix, h.symm, ↓reduceIte, sub_zero]
  exact Finset.sum_nonneg fun r _ => by split <;> simp [propensity_nonneg]

/-- Each row acts on all real observables, including unbounded ones, by a finite sum. -/
theorem hasSum_qMatrix_mul (f : Marking S → ℝ) (x : Marking S) :
    HasSum (fun y => qMatrix N x y * f y) (generator N f x) := by
  classical
  simp only [qMatrix, generator, Finset.sum_mul, sub_mul, mul_sub]
  apply hasSum_sum
  intro r _
  apply HasSum.sub
  · convert hasSum_ite_eq (jump N x r) (propensity N x r * f (jump N x r)) using 1
    ext y
    split <;> simp_all
  · convert hasSum_ite_eq x (propensity N x r * f x) using 1
    ext y
    split <;> simp_all

/-- The generator annihilates the constant one. -/
theorem generator_one (x : Marking S) : generator N (fun _ => 1) x = 0 := by
  simp [generator]

/-- Each row of the rate matrix sums to zero. -/
theorem qMatrix_conservative (x : Marking S) : HasSum (qMatrix N x) 0 := by
  simpa [generator_one] using hasSum_qMatrix_mul N (fun _ => 1) x

/-- Unreachable states have zero transition rate. -/
theorem qMatrix_zero_of_not_reachable {x y : Marking S} (h : ¬ Reachable N.toNet x y) :
    qMatrix N x y = 0 := by
  classical
  have hne : y ≠ x := by rintro rfl; exact h ⟨[], .nil _⟩
  apply Finset.sum_eq_zero
  intro r _
  by_cases hz : propensity N x r = 0
  · simp [hz]
  have hj : y ≠ jump N x r := fun e =>
    h (e ▸ ⟨[r], .cons (fire_of_propensity_ne_zero N hz) (.nil _)⟩)
  simp [hj, hne]

/-- Within the forward reachability class no probability flux is discarded. -/
theorem qMatrix_conservative_reachable {a x : Marking S} (hx : Reachable N.toNet a x) :
    HasSum (fun y : {y // Reachable N.toNet a y} => qMatrix N x y) 0 := by
  apply (hasSum_subtype_iff_of_support_subset (s := {y | Reachable N.toNet a y}) ?_).mpr
    (qMatrix_conservative N x)
  intro y hy
  by_contra hn
  exact hy (qMatrix_zero_of_not_reachable N fun h => hn (reachable_trans hx h))

-- Retain the DecidableEq parameter of the public theorem.
set_option linter.unusedDecidableInType false in
/-- A displacement outside the incidence image has zero rate. -/
theorem qMatrix_zero_outside_stoichImage [DecidableEq R] {x y : Marking S}
    (h : signedMarking y - signedMarking x ∉ Set.range (incidence N.toNet).mulVec) :
    qMatrix N x y = 0 := by
  apply qMatrix_zero_of_not_reachable
  intro hr
  obtain ⟨w, _, eqn⟩ := Chemlib.Composition.TInvariants.reachable_stateEquation hr
  exact h ⟨Chemlib.Composition.TInvariants.parikhInt w, by rw [eqn, add_sub_cancel_left]⟩

private theorem coordinate_jump {x : Marking S} {r : R} (h : propensity N x r ≠ 0) (s : S) :
    ((jump N x r s : ℕ) : ℝ) - x s = incidence N.toNet s r := by
  have he := congrFun (fire_state (fire_of_propensity_ne_zero N h)) s
  change (jump N x r s : ℤ) = x s + incidence N.toNet s r at he
  exact_mod_cast (show (jump N x r s : ℤ) - x s = incidence N.toNet s r by omega)

/-- Generator applied to a species count. -/
theorem generator_coordinate (s : S) (x : Marking S) :
    generator N (fun y => (y s : ℝ)) x = ∑ r, (incidence N.toNet s r : ℝ) * propensity N x r := by
  apply Finset.sum_congr rfl
  intro r _
  by_cases h : propensity N x r = 0
  · simp [h]
  · rw [coordinate_jump N h, mul_comm]

/-- Every real left null vector of the signed incidence matrix gives a conserved observable. -/
theorem generator_conservation_law (c : S → ℝ)
    (hc : ∀ r, ∑ s, c s * (incidence N.toNet s r : ℝ) = 0) (x : Marking S) :
    generator N (fun y => ∑ s, c s * (y s : ℝ)) x = 0 := by
  apply Finset.sum_eq_zero
  intro r _
  by_cases h : propensity N x r = 0
  · simp [h]
  · simp only [← Finset.sum_sub_distrib, ← mul_sub, coordinate_jump N h, hc, mul_zero]


variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- Marginal mean populations and mean firing intensities. -/
def mean (X : ℝ → Ω → Marking S) (t : ℝ) (s : S) : ℝ := ∫ ω, (X t ω s : ℝ) ∂μ

/-- Expected propensity of a reaction. -/
def meanRate (X : ℝ → Ω → Marking S) (r : R) (t : ℝ) : ℝ :=
  ∫ ω, propensity N (X t ω) r ∂μ

variable [DecidableEq R]

/-- Finite-horizon count-process hypotheses: an executable history, integrable firing
counts and the expectation of their intensity compensators. This allows infinite state
support. The time integrability condition is imposed on each channel separately. -/
structure CountingLaw (X : ℝ → Ω → Marking S) (initial : Marking S) (T : ℝ) where
  /-- Ordered reaction history. -/
  history : ℝ → Ω → List R
  fires : ∀ t ∈ Icc 0 T, ∀ᵐ ω ∂μ, Fires N.toNet initial (history t ω) (X t ω)
  integrableCount : ∀ t ∈ Icc 0 T, ∀ r, Integrable (fun ω => ((history t ω).count r : ℝ)) μ
  integrablePropensity : ∀ t ∈ Icc 0 T, ∀ r, Integrable (fun ω => propensity N (X t ω) r) μ
  integrableRate : ∀ r, IntegrableOn (meanRate N μ X r) (Icc 0 T)
  compensator : ∀ t ∈ Icc 0 T, ∀ r, (∫ ω, ((history t ω).count r : ℝ) ∂μ) =
    ∫ u in 0..t, meanRate N μ X r u

variable {X : ℝ → Ω → Marking S} {initial : Marking S} {T : ℝ}

/-- Mean populations from integrated expected rates. -/
theorem mean_eq_integral_rates (law : CountingLaw N μ X initial T)
    {t : ℝ} (ht : t ∈ Icc 0 T) (s : S) :
    mean μ X t s = initial s + ∑ r, (incidence N.toNet s r : ℝ) *
      ∫ u in 0..t, meanRate N μ X r u := by
  have hpath : ∀ᵐ ω ∂μ, (X t ω s : ℝ) = initial s +
      ∑ r, (incidence N.toNet s r : ℝ) * ((law.history t ω).count r : ℝ) := by
    filter_upwards [law.fires t ht] with ω hw
    have he := congrFun (Chemlib.Composition.TInvariants.stateEquation hw) s
    change (X t ω s : ℤ) = initial s +
      ∑ r, incidence N.toNet s r * ((law.history t ω).count r : ℤ) at he
    exact_mod_cast he
  have hi (r : R) := (law.integrableCount t ht r).const_mul (incidence N.toNet s r : ℝ)
  unfold mean
  rw [integral_congr_ae hpath, integral_add (integrable_const _) (integrable_finsetSum _ fun r _ =>
    hi r), integral_finsetSum _ fun r _ => hi r]
  simp [integral_const_mul, law.compensator t ht]

private theorem continuousOn_mean (law : CountingLaw N μ X initial T) (s : S) :
    ContinuousOn (fun t => mean μ X t s) (Icc 0 T) := by
  apply ContinuousOn.congr (continuousOn_const.add (continuousOn_finsetSum _ fun r _ =>
    continuousOn_const.mul (intervalIntegral.continuousOn_primitive_Icc (law.integrableRate r))))
  · intro t ht
    simpa only [Pi.add_apply, Pi.mul_apply, intervalIntegral.integral_of_le ht.1,
      integral_Icc_eq_integral_Ioc] using mean_eq_integral_rates N μ law ht s

/-- Differentiation of the integrated count equation at interior times of continuity
of the expected intensities. The derivative is an incidence-weighted sum of true
mean propensities, including for nonlinear reactions. -/
theorem hasDerivAt_mean (law : CountingLaw N μ X initial T) {t : ℝ} (ht : t ∈ Ioo 0 T)
    (hc : ∀ r, ContinuousAt (meanRate N μ X r) t) (s : S) :
    HasDerivAt (fun u => mean μ X u s)
      (∑ r, (incidence N.toNet s r : ℝ) * meanRate N μ X r t) t := by
  have hn := Icc_mem_nhds ht.1 ht.2
  have hd (r : R) := intervalIntegral.integral_hasDerivAt_right (a := 0) (b := t)
    (f := meanRate N μ X r)
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1.le).mpr
      ((law.integrableRate r).mono_set fun u hu => ⟨hu.1.le, hu.2.trans ht.2.le⟩))
    (show StronglyMeasurableAtFilter _ (𝓝 t) volume from
      ⟨_, hn, (law.integrableRate r).aestronglyMeasurable⟩) (hc r)
  apply ((HasDerivAt.fun_sum fun r _ => (hd r).const_mul (incidence N.toNet s r : ℝ)).const_add
    (initial s : ℝ)).congr_of_eventuallyEq
  filter_upwards [hn] with u hu using mean_eq_integral_rates N μ law hu s

/-- Coordinate moment equation in generator form for an arbitrary reaction order. -/
theorem mean_derivative_eq_expected_generator (law : CountingLaw N μ X initial T)
    {t : ℝ} (ht : t ∈ Ioo 0 T) (hc : ∀ r, ContinuousAt (meanRate N μ X r) t) (s : S) :
    HasDerivAt (fun u => mean μ X u s)
      (∫ ω, generator N (fun y => (y s : ℝ)) (X t ω) ∂μ) t := by
  simp only [generator_coordinate]
  rw [integral_finsetSum _ fun r _ =>
    (law.integrablePropensity t ⟨ht.1.le, ht.2.le⟩ r).const_mul (incidence N.toNet s r : ℝ)]
  simp only [integral_const_mul]
  exact hasDerivAt_mean N μ law ht hc s

variable {C : Type*} [Fintype C] [DecidableEq S] [DecidableEq C]

/-- Use exactly the complexes, edges and rate constants of the deterministic network. -/
def ofMassAction (D : ReactionNetwork S C R) (k : Rates R) (hk : ∀ r, 0 ≤ k r) : Network S R :=
  ⟨ofReactionNetwork D, k, hk⟩

omit [DecidableEq R] in
private theorem propensity_single (x : Marking S) (r : R) (s : S) (n : ℕ)
    (h : N.input.col r = Pi.single s n) :
    propensity N x r = N.rate r * ((x s).choose n : ℝ) := by
  unfold propensity
  congr 1
  calc
    _ = ∏ i, ((x i).choose ((Pi.single s n : S → ℕ) i) : ℝ) := by
      apply Finset.prod_congr rfl
      intro i _
      rw [← h]
      rfl
    _ = _ := by
      rw [Finset.prod_eq_single s]
      · simp
      · intro i _ hi
        simp [Pi.single_eq_of_ne hi]
      · simp

private theorem monomial_single (z : S → ℝ) (s : S) :
    monomial (Pi.single s 1) z = z s := by
  unfold monomial
  rw [Finset.prod_eq_single s]
  · simp
  · intro i _ hi
    simp [Pi.single_eq_of_ne hi]
  · simp

omit [DecidableEq R] in
/-- A single reactant gives exactly the linear molecular firing rate. -/
theorem propensity_monomolecular (x : Marking S) (r : R) (s : S)
    (h : N.input.col r = Pi.single s 1) : propensity N x r = N.rate r * x s := by
  simpa using propensity_single N x r s 1 h

/-- Exact deterministic mass-action ODE for the vector of marginal means. Continuity
of those means follows from integrability of the channel compensators. -/
theorem monomolecular_mean_ode (D : ReactionNetwork S C R) (k : Rates R) (hk : ∀ r, 0 ≤ k r)
    (sourceSpecies : R → S) (hmono : ∀ r, D.complexVec (D.source r) = Pi.single (sourceSpecies r) 1)
    (law : CountingLaw (ofMassAction D k hk) μ X initial T) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    HasDerivAt (mean μ X) (D.massActionVF k (mean μ X t)) t := by
  let M := ofMassAction D k hk
  have hr (r : R) (u : ℝ) : meanRate M μ X r u = k r * mean μ X u (sourceSpecies r) := by
    simp only [meanRate, propensity_monomolecular M _ r _ (hmono r), mean, integral_const_mul]
    rfl
  have hc (r : R) : ContinuousAt (meanRate M μ X r) t := by
    simp_rw [funext (hr r)]
    exact continuousAt_const.mul ((continuousOn_mean M μ law _ t ⟨ht.1.le, ht.2.le⟩).continuousAt
      (Icc_mem_nhds ht.1 ht.2))
  apply hasDerivAt_pi.mpr
  intro s
  convert hasDerivAt_mean M μ law ht hc s using 1
  rw [D.massActionVF_apply]
  apply Finset.sum_congr rfl
  intro r _
  rw [hr, hmono, monomial_single]
  change _ = ((incidence (ofReactionNetwork D) s r : ℤ) : ℝ) * _
  rw [reaction_incidence_column, D.complexMap_incidenceColumn, mul_comm]

/-- The second falling-factorial moment retains the variance term. -/
theorem factorialMoment_two {Y : Ω → ℝ} (hY : MemLp Y 2 μ) :
    (∫ ω, Y ω * (Y ω - 1) ∂μ) =
      (∫ ω, Y ω ∂μ) ^ 2 - (∫ ω, Y ω ∂μ) + variance Y μ := by
  simp_rw [mul_sub, mul_one, ← sq]
  rw [integral_sub hY.integrable_sq (hY.integrable one_le_two), variance_eq_sub hY]
  change _ = _ + ((∫ ω, Y ω ^ 2 ∂μ) - _)
  ring

omit [DecidableEq R] in
/-- For a channel consuming two identical molecules, the binomial convention
divides the corrected factorial moment by two. -/
theorem mean_propensity_bimolecular (Z : Ω → Marking S) (r : R) (s : S)
    (h : N.input.col r = Pi.single s 2) (hZ : MemLp (fun ω => (Z ω s : ℝ)) 2 μ) :
    (∫ ω, propensity N (Z ω) r ∂μ) = N.rate r / 2 *
      ((∫ ω, (Z ω s : ℝ) ∂μ) ^ 2 - (∫ ω, (Z ω s : ℝ) ∂μ) +
        variance (fun ω => (Z ω s : ℝ)) μ) := by
  simp_rw [propensity_single N _ r s 2 h, Nat.cast_choose_two]
  rw [← factorialMoment_two μ hZ, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with ω
  ring

end
end FormalChem.Composition.StochasticPetri
