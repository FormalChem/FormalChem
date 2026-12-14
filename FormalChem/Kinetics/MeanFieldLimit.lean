import FormalChem.Kinetics.StochasticSimulation
import Chemlib.Kinetics.MassAction

/-!
# Mean-field scaling of chemical jump processes

The volume converts molecular counts into concentrations. A reaction with jump
vector ν therefore contributes ν/V to the concentration at each firing.
-/

noncomputable section

namespace FormalChem.Kinetics.MeanFieldLimit

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped BigOperators Matrix ENNReal NNReal

variable {ι R : Type*}

/-- The density-dependent chain in count coordinates, using the Gillespie interface. -/
def densitySystem (V : ℝ) (hV : 0 ≤ V) (ν : R → ι → ℝ)
    (rate : (ι → ℝ) → R → ℝ) (hr : ∀ c r, 0 ≤ rate c r) :
    StochasticSimulation.ReactionSystem (ι → ℝ) R where
  jump x r := x + ν r
  rate x r := V * rate (V⁻¹ • x) r
  nonneg x r := mul_nonneg hV (hr (V⁻¹ • x) r)

theorem density_rate_scaling {V : ℝ} (hV : 0 < V) (ν : R → ι → ℝ)
    (rate : (ι → ℝ) → R → ℝ) (hr : ∀ c r, 0 ≤ rate c r) (c : ι → ℝ) (r : R) :
    (densitySystem V hV.le ν rate hr).rate (V • c) r / V = rate c r := by
  simp [densitySystem, smul_smul, hV.ne']

def drift [Fintype R] (ν : R → ι → ℝ) (rate : (ι → ℝ) → R → ℝ) (c : ι → ℝ) :=
  ∑ r, rate c r • ν r

theorem density_rate_limit [Fintype ι] (ν : R → ι → ℝ) (rate : (ι → ℝ) → R → ℝ)
    (hr : ∀ c r, 0 ≤ rate c r) (n : ℕ → ι → ℝ) (c : ι → ℝ) (r : R)
    (hc : Tendsto (fun V : ℕ => (V : ℝ)⁻¹ • n V) atTop (𝓝 c))
    (hl : ContinuousAt (fun x => rate x r) c) :
    Tendsto (fun V : ℕ => (densitySystem V (Nat.cast_nonneg _) ν rate hr).rate (n V) r / V)
      atTop (𝓝 (rate c r)) := by
  apply (hl.tendsto.comp hc).congr'
  filter_upwards [eventually_gt_atTop 0] with V hV
  have hv : (V : ℝ) ≠ 0 := by positivity
  simp [densitySystem, hv]

/-- Apply the jump generator to the concentration observable. -/
theorem density_generator_drift [Fintype R] {V : ℝ} (hV : 0 < V) (ν : R → ι → ℝ)
    (rate : (ι → ℝ) → R → ℝ) (hr : ∀ c r, 0 ≤ rate c r) (c : ι → ℝ) :
    let D := densitySystem V hV.le ν rate hr
    ∑ r, (D.rate (V • c) r / V) • (D.jump (V • c) r - V • c) = drift ν rate c := by
  dsimp only
  simp [densitySystem, drift, smul_smul, hV.ne']

/-- The Gillespie drift agrees with the deterministic vector field of the
upstream stoichiometric network on the mass-action monomials. -/
theorem mass_action_drift {C : Type*} [Fintype ι] [Fintype C] [Fintype R]
    [DecidableEq ι] [DecidableEq C] [DecidableEq R] (N : Chemlib.Kinetics.ReactionNetwork ι C R)
    (k : Chemlib.Kinetics.Rates R) (c : ι → ℝ) :
    drift N.rxnVec (fun x r => k r * Chemlib.Kinetics.monomial (N.complexVec (N.source r)) x) c =
      N.massActionVF k c := (N.massActionVF_eq_sum k c).symm

/-- Combinatorial count propensity for a reaction consuming two identical molecules. -/
def pairPropensity (k V : ℝ) (n : ℕ) := k * n * ((n : ℝ) - 1) / (2 * V)

theorem pair_rate_limit {n : ℕ → ℕ} {c : ℝ} (k : ℝ)
    (hn : Tendsto (fun V : ℕ => (n V : ℝ) / V) atTop (𝓝 c)) :
    Tendsto (fun V : ℕ => pairPropensity k V (n V) / V) atTop (𝓝 (k * c^2 / 2)) := by
  have h := hn.mul (hn.sub (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop))
  convert ((h.const_mul k).div_const 2) using 1
  · ext V
    simp [pairPropensity, div_eq_mul_inv]
    ring_nf
  · simp only [sub_zero, sq]

/-- On the discrete state space the two-reactant channel consumes two counts.
Its combinatorial rate automatically vanishes for populations zero and one. -/
def pairDecaySystem (k V : ℝ≥0) : StochasticSimulation.ReactionSystem ℕ Unit where
  jump n _ := n-2
  rate n _ := pairPropensity k V n
  nonneg n _ := by
    cases n with
    | zero => simp [pairPropensity]
    | succ n => simp [pairPropensity]; positivity

theorem pair_gillespie_limit (k : ℝ≥0) {n : ℕ → ℕ} {c : ℝ}
    (hn : Tendsto (fun V : ℕ => (n V : ℝ) / V) atTop (𝓝 c)) :
    Tendsto (fun V : ℕ => (pairDecaySystem k V).rate (n V) () / V)
      atTop (𝓝 ((k : ℝ) * c^2 / 2)) := pair_rate_limit _ hn

/-- Instantaneous covariance of the square-root-volume fluctuation. -/
def diffusion [Fintype R] (ν : R → ι → ℝ) (rate : (ι → ℝ) → R → ℝ)
    (c : ι → ℝ) : Matrix ι ι ℝ :=
  ∑ r, rate c r • Matrix.vecMulVec (ν r) (ν r)

theorem diffusion_psd [Fintype R] (ν : R → ι → ℝ) (rate : (ι → ℝ) → R → ℝ)
    (c : ι → ℝ) (hr : ∀ r, 0 ≤ rate c r) : (diffusion ν rate c).PosSemidef := by
  apply Matrix.posSemidef_sum
  intro r _
  apply Matrix.PosSemidef.smul _ (hr r)
  simpa using Matrix.posSemidef_vecMulVec_self_star (ν r)

theorem diffusion_symmetric [Fintype R] (ν : R → ι → ℝ) (rate : (ι → ℝ) → R → ℝ)
    (c : ι → ℝ) : (diffusion ν rate c).IsSymm := by
  ext i j
  simp [diffusion, Matrix.transpose_apply, Matrix.sum_apply, Matrix.vecMulVec, mul_comm]

def fluctuation {E : Type*} [AddCommGroup E] [Module ℝ E] (V : ℝ) (X c : ℝ → E) (t : ℝ) :=
  Real.sqrt V • (X t - c t)

/-- The drift of the rescaled fluctuation linearizes to the Jacobian applied
to the fluctuation direction. -/
theorem fluctuation_drift_limit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → E} {c : E} {J : E →L[ℝ] E} (hd : HasFDerivAt F J c) (z : E) :
    Tendsto (fun V : ℕ => Real.sqrt V • (F (c + (Real.sqrt V)⁻¹ • z) - F c))
      atTop (𝓝 (J z)) := by
  have hline : HasDerivAt (fun t : ℝ => c + t • z) z 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const z).const_add c
  have hd' : HasDerivAt (fun t : ℝ => F (c + t • z)) (J z) 0 := by
    exact hd.comp_hasDerivAt_of_eq 0 hline (by simp)
  have hv : Tendsto (fun V : ℕ => (Real.sqrt V)⁻¹) atTop (𝓝[>] (0 : ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop), ?_⟩
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact inv_pos.mpr (Real.sqrt_pos.2 (by exact_mod_cast hn))
  simpa [Function.comp_def] using hd'.tendsto_slope_zero_right.comp hv

/-- Generator on the coordinate product zᵢzⱼ of the fluctuation process.
The last term differentiates the moving deterministic center. -/
def fluctuationProductGenerator [Fintype R] (V : ℝ) (ν : R → ι → ℝ)
    (rate : (ι → ℝ) → R → ℝ) (c z : ι → ℝ) (i j : ι) :=
  let x := c + (Real.sqrt V)⁻¹ • z
  (∑ r, V * rate x r * ((z i + ν r i / Real.sqrt V) *
    (z j + ν r j / Real.sqrt V) - z i * z j)) -
      Real.sqrt V * (drift ν rate c i * z j + z i * drift ν rate c j)

private theorem fluctuation_product_exact [Fintype R] {V : ℝ} (hv : 0 < V)
    (ν : R → ι → ℝ) (rate : (ι → ℝ) → R → ℝ) (c z : ι → ℝ) (i j : ι) :
    let x := c + (Real.sqrt V)⁻¹ • z
    let b := Real.sqrt V • (drift ν rate x - drift ν rate c)
    fluctuationProductGenerator V ν rate c z i j =
      b i * z j + z i * b j + diffusion ν rate x i j := by
  dsimp only
  let x := c + (Real.sqrt V)⁻¹ • z
  have e (r : R) : V * rate x r * ((z i + ν r i / Real.sqrt V) *
      (z j + ν r j / Real.sqrt V) - z i * z j) =
      Real.sqrt V * (rate x r * ν r i) * z j + z i * (Real.sqrt V * (rate x r * ν r j)) +
      rate x r * (ν r i * ν r j) := by
    have h := Real.sq_sqrt hv.le
    nth_rewrite 1 [← h]
    field_simp
    ring
  unfold fluctuationProductGenerator
  simp only [← show x = c + (Real.sqrt V)⁻¹ • z from rfl, e, Finset.sum_add_distrib,
    drift, diffusion, Finset.sum_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec, Matrix.of_apply,
    Pi.smul_apply, Pi.sub_apply, smul_eq_mul, ← Finset.sum_mul, ← Finset.mul_sum]
  ring

/-- On quadratic tests the rescaled jump generators converge to the
linear diffusion generator with drift Jz and covariance D(c). -/
theorem linear_noise_generator_limit [Fintype ι] [Fintype R] (ν : R → ι → ℝ)
    (rate : (ι → ℝ) → R → ℝ) (c z : ι → ℝ) (i j : ι)
    (J : (ι → ℝ) →L[ℝ] (ι → ℝ)) (hd : HasFDerivAt (drift ν rate) J c)
    (hr : ∀ r, ContinuousAt (fun x => rate x r) c) :
    Tendsto (fun V : ℕ => fluctuationProductGenerator V ν rate c z i j)
      atTop (𝓝 (J z i * z j + z i * J z j + diffusion ν rate c i j)) := by
  let x := fun V : ℕ => c + (Real.sqrt V)⁻¹ • z
  have b := fluctuation_drift_limit hd z
  have hx : Tendsto x atTop (𝓝 c) := by
    have h := (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp
      tendsto_natCast_atTop_atTop)).smul_const z
    simpa [x, Function.comp_def] using h.const_add c
  have hD : Tendsto (fun V => diffusion ν rate (x V) i j) atTop (𝓝 (diffusion ν rate c i j)) := by
    simp only [diffusion, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    exact tendsto_finsetSum _ (fun r _ => ((hr r).tendsto.comp hx).mul_const _)
  apply ((((tendsto_pi_nhds.mp b i).mul_const (z j)).add
    ((tendsto_pi_nhds.mp b j).const_mul (z i))).add hD).congr'
  filter_upwards [eventually_gt_atTop 0] with V hV
  exact (fluctuation_product_exact (by exact_mod_cast hV : (0 : ℝ) < V) ν rate c z i j).symm

section Covariance

open scoped Matrix.Norms.Operator
variable [Fintype ι] [DecidableEq ι]
private abbrev Mat (i : Type*) := Matrix i i ℝ

omit [DecidableEq ι] in
private theorem transpose_deriv {A : ℝ → Mat ι} {B : Mat ι} {s : ℝ}
    (h : HasDerivAt A B s) : HasDerivAt (fun u => (A u)ᵀ) Bᵀ s :=
  hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun j =>
    hasDerivAt_pi.mp (hasDerivAt_pi.mp h j) i

/-- In fundamental coordinates P, with inverse Q, forcing at time s has
covariance Q(s) D(s) Q(s)ᵀ. Transforming back gives the Lyapunov ODE. -/
theorem lyapunov_derivative (P Q J D : ℝ → Matrix ι ι ℝ) (S₀ : Matrix ι ι ℝ)
    (hp : ∀ t, HasDerivAt P (J t * P t) t) (hiq : ∀ t, P t * Q t = 1)
    (hQ : Continuous Q) (hD : Continuous D) (t : ℝ) :
    let S := fun u => P u * (S₀ + ∫ s in 0..u, Q s * D s * (Q s)ᵀ) * (P u)ᵀ
    HasDerivAt S (J t * S t + S t * (J t)ᵀ + D t) t := by
  have h : Continuous (fun s => Q s * D s * (Q s)ᵀ) := by fun_prop
  let B := fun u => S₀ + ∫ s in 0..u, Q s * D s * (Q s)ᵀ
  have : TopologicalSpace.PseudoMetrizableSpace (Matrix ι ι ℝ) :=
    inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (ι → ι → ℝ))
  have hb : HasDerivAt B (Q t * D t * (Q t)ᵀ) t :=
    (intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable ..)
      h.stronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt).const_add S₀
  apply (((hp t).mul hb).mul (transpose_deriv (hp t))).congr_deriv
  have ht : (Q t)ᵀ * (P t)ᵀ = 1 := by rw [← Matrix.transpose_mul, hiq, Matrix.transpose_one]
  change _ = J t * (P t * B t * (P t)ᵀ) + P t * B t * (P t)ᵀ * (J t)ᵀ + D t
  simp only [Matrix.transpose_mul, Pi.mul_apply, add_mul]
  noncomm_ring [ht]
  rw [← mul_assoc (P t) (Q t), hiq, one_mul]
  abel

/-- Variation of constants for every solution of the covariance equation.
Φ(t,s) solves the backward fundamental-matrix equation in its second argument. -/
theorem lyapunov_integral (S J D : ℝ → Matrix ι ι ℝ) (Φ : ℝ → ℝ → Matrix ι ι ℝ)
    (t : ℝ) (hΦ : ∀ s, HasDerivAt (Φ t) (-(Φ t s * J s)) s)
    (hdiag : Φ t t = 1)
    (hs : ∀ s, HasDerivAt S (J s * S s + S s * (J s)ᵀ + D s) s)
    (hD : Continuous D) :
    S t = Φ t 0 * S 0 * (Φ t 0)ᵀ + ∫ s in 0..t, Φ t s * D s * (Φ t s)ᵀ := by
  have hd (s : ℝ) : HasDerivAt (fun u => Φ t u * S u * (Φ t u)ᵀ)
      (Φ t s * D s * (Φ t s)ᵀ) s := by
    apply (((hΦ s).mul (hs s)).mul (transpose_deriv (hΦ s))).congr_deriv
    simp only [Matrix.transpose_neg, Matrix.transpose_mul, Pi.mul_apply]
    noncomm_ring
  have hc : Continuous (Φ t) := continuous_iff_continuousAt.2 fun s => (hΦ s).continuousAt
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
    (Continuous.intervalIntegrable (by fun_prop) 0 t)
  rw [hi, hdiag, Matrix.transpose_one, one_mul, mul_one]
  abel

/-- The local centered Gaussian innovation has the coordinate covariance
computed from the stochastic reaction rates. -/
theorem gaussian_diffusion_covariance [Fintype R] (ν : R → ι → ℝ)
    (rate : (ι → ℝ) → R → ℝ) (c : ι → ℝ) (hr : ∀ r, 0 ≤ rate c r) (i j : ι) :
    covariance (fun x : EuclideanSpace ℝ ι => x i) (fun x => x j)
      (multivariateGaussian 0 (diffusion ν rate c)) =
      ∑ r, rate c r * (ν r i * ν r j) := by
  rw [covariance_eval_multivariateGaussian (diffusion_psd ν rate c hr)]
  simp [diffusion, Matrix.sum_apply, Matrix.vecMulVec]

open scoped MatrixOrder in
/-- Propagation and accumulation preserve positivity, including singular
initial covariances and inactive reaction channels. -/
theorem propagated_covariance_psd (Φ : ℝ → ℝ → Matrix ι ι ℝ) (D : ℝ → Matrix ι ι ℝ)
    {S₀ : Matrix ι ι ℝ} (h₀ : S₀.PosSemidef) {t : ℝ} (ht : 0 ≤ t)
    (hD : ∀ s ∈ Icc 0 t, (D s).PosSemidef) :
    (Φ t 0 * S₀ * (Φ t 0)ᵀ + ∫ s in 0..t, Φ t s * D s * (Φ t s)ᵀ).PosSemidef := by
  apply Matrix.PosSemidef.add
  · simpa using h₀.mul_mul_conjTranspose_same (Φ t 0)
  · apply Matrix.nonneg_iff_posSemidef.mp
    rw [intervalIntegral.integral_of_le ht]
    have h : ∀ᵐ s ∂volume.restrict (Ioc 0 t), (0 : Matrix ι ι ℝ) ≤ Φ t s * D s * (Φ t s)ᵀ := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      exact Matrix.nonneg_iff_posSemidef.mpr (by
        simpa using (hD s ⟨hs.1.le, hs.2⟩).mul_mul_conjTranspose_same (Φ t s))
    exact @integral_nonneg_of_ae ℝ (Matrix ι ι ℝ) _ _ _ _ Matrix.instPartialOrder _ _ (by
      exact inferInstanceAs (ClosedIciTopology (Matrix ι ι ℝ))) _ h

end Covariance

/-- The number of molecules corresponding to an initial bulk concentration. -/
def initialCount (V : ℕ) (c : ℝ) := ⌊c * V⌋₊

theorem initial_density_limit {c : ℝ} (hc : 0 ≤ c) :
    Tendsto (fun V : ℕ => (initialCount V c : ℝ) / V) atTop (𝓝 c) :=
  (tendsto_nat_floor_mul_div_atTop hc).comp tendsto_natCast_atTop_atTop

def survival (k t : ℝ) (hk : 0 ≤ k) (ht : 0 ≤ t) : unitInterval :=
  ⟨Real.exp (-k * t), (Real.exp_pos _).le,
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hk) ht)⟩

/-- Each initial molecule carries one independent Gillespie death clock. -/
def survivorCount (n : ℕ) (k t : ℝ) (u : ℕ → ℝ) : ℝ :=
  ({i | i < n ∧ u i ∈ StochasticSimulation.tailSet k t}.ncard : ℕ)

set_option maxHeartbeats 1000000 in
theorem decay_binomial_law (n : ℕ) {k t : ℝ} (hk : 0 ≤ k) (ht : 0 ≤ t) :
    HasLaw (survivorCount n k t) Bin(ℝ, n, survival k t hk ht)
      (Measure.infinitePi (fun _ : ℕ => StochasticSimulation.clockLaw k)) := by
  classical
  let m := StochasticSimulation.clockLaw k
  let s := StochasticSimulation.tailSet k t
  let p := survival k t hk ht
  have : IsProbabilityMeasure m := by
    dsimp [m, StochasticSimulation.clockLaw]
    apply isProbabilityMeasure_expMeasure
    split_ifs <;> positivity
  have hs : MeasurableSet s := by
    dsimp [s, StochasticSimulation.tailSet]; split_ifs <;> measurability
  have hp : m.real s = p := by
    by_cases h : 0 < k
    · have := isProbabilityMeasure_expMeasure h
      have hc := cdf_expMeasure_eq h t
      rw [cdf_eq_real, ite_eq_left ht] at hc
      simp only [m, s, StochasticSimulation.clockLaw, StochasticSimulation.tailSet, ite_eq_left h,
        ← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic, hc, p, survival, neg_mul]
      ring
    · have : k = 0 := le_antisymm (le_of_not_gt h) hk
      simp [s, StochasticSimulation.tailSet, this, p, survival]
  let f := fun (i : ℕ) (x : ℝ) => i < n ∧ x ∈ s
  have hf (i : ℕ) : Measurable (f i) := by
    exact (measurable_const.and (measurable_mem.mpr hs))
  have law (i : ℕ) : m.map (f i) = Ber(i ∈ Iio n, False, p) := by
    have hh := hasLaw_indicator_bernoulliMeasure (P := m) (1 : ℕ) hs.nullMeasurableSet
    let g := fun j : ℕ => i < n ∧ j = 1
    have hg : Measurable g := .of_discrete
    have eqf : f i = g ∘ s.indicator (fun _ => (1 : ℕ)) := by
      funext x
      by_cases hx : x ∈ s <;> simp [f, g, hx]
    rw [eqf, ← Measure.map_map hg (measurable_const.indicator hs), hh.map_eq,
      map_bernoulliMeasure' _ _ hg]
    have eqp : (⟨m.real s, by simp⟩ : unitInterval) = p := Subtype.ext hp
    simp [g, eqp]
  let G := fun a : ℕ → Prop => {i | a i}.ncard
  have hg : Measurable G := measurable_ncard.comp MeasurableEquiv.setOfPred.measurable
  have hsmap := Measure.infinitePi_map_pi (fun _ : ℕ => m) hf
  have e : (fun a : ℕ → Prop => {i | a i}) = MeasurableEquiv.setOfPred := rfl
  have hpmap : (Measure.infinitePi (fun _ : ℕ => m)).map (fun (u : ℕ → ℝ) i => f i (u i)) =
      Measure.infinitePi (fun i => Ber(i ∈ Iio n, False, p)) := by
    simpa only [law] using hsmap
  change HasLaw ((Nat.cast : ℕ → ℝ) ∘ G ∘ (fun (u : ℕ → ℝ) i => f i (u i))) _ _
  have hcast : Measurable (Nat.cast : ℕ → ℝ) := .of_discrete
  have hfpi : Measurable (fun (u : ℕ → ℝ) i => f i (u i)) :=
    Measurable.of_eval fun i => (hf i).comp (measurable_pi_apply i)
  refine ⟨(hcast.comp (hg.comp hfpi)).aemeasurable, ?_⟩
  rw [← Measure.map_map hcast (hg.comp hfpi), ← Measure.map_map hg hfpi, hpmap,
    binomial, setBernoulli_eq_map, Measure.map_map measurable_ncard
      (by rw [e]; exact MeasurableEquiv.setOfPred.measurable)]
  rfl

private theorem binomial_size_bias (p : unitInterval) (n : ℕ) (f : ℝ → ℝ) :
    (∫ x : ℝ, x * f x ∂Bin(ℝ, n+1, p)) =
      (n+1 : ℝ) * p * ∫ x : ℝ, f (x+1) ∂Bin(ℝ, n, p) := by
  rw [integral_map_cast_binomial, integral_map_cast_binomial,
    ← (n+1).range_succ_eq_Iic, ← n.range_succ_eq_Iic, Finset.sum_range_succ', Finset.mul_sum]
  simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero, Nat.cast_succ, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro x _
  have h : ((n+1).choose (x+1) : ℝ) * (x+1) = (n+1) * (n.choose x) := by
    exact_mod_cast (Nat.add_one_mul_choose_eq n x).symm
  rw [pow_succ, Nat.add_sub_add_right]
  linear_combination (f (↑x+1) * (p : ℝ)^x * (p : ℝ) * (1-(p : ℝ))^(n-x)) * h

private theorem binomial_second (p : unitInterval) (n : ℕ) :
    (∫ x : ℝ, x^2 ∂Bin(ℝ, n, p)) =
      (n : ℝ) * p * (1 - p) + ((n : ℝ) * p)^2 := by
  cases n with
  | zero => simp
  | succ n =>
    simp only [pow_two]
    rw [binomial_size_bias p n (fun x => x)]
    have hm : (∫ x : ℝ, x ∂Bin(ℝ, n, p)) = (p : ℝ) * n :=
      integral_of_hasLaw_binomial (X := id) ⟨aemeasurable_id, Measure.map_id⟩
    change _ * ∫ x : ℝ, x+1 ∂Bin(ℝ, n, p) = _
    rw [integral_add (integrable_map_cast_binomial _) (integrable_const _), hm]
    simp
    ring

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Exact first and second centered moments for the concentration of survivors. -/
theorem decay_moments {N : Ω → ℝ} {n : ℕ} {p : unitInterval}
    (h : HasLaw N Bin(ℝ, n, p) μ) (V : ℝ) :
    (∫ ω, N ω / V ∂μ) = (n / V) * p ∧
      variance (fun ω => N ω / V) μ = (n / V^2) * p * (1 - p) := by
  have hL : MemLp N 2 μ := h.memLp ((memLp_two_iff_integrable_sq
    (μ := Bin(ℝ, n, p)) aestronglyMeasurable_id).2 (integrable_map_cast_binomial _))
  have hm := integral_of_hasLaw_binomial h
  have hs : (∫ ω, N ω ^ 2 ∂μ) = _ :=
    (h.integral_comp (f := fun x => x ^ 2) (by fun_prop)).trans (binomial_second p n)
  constructor
  · rw [integral_div, hm]; ring
  · simp_rw [div_eq_inv_mul]
    rw [variance_const_mul, variance_eq_sub hL, hm]
    simp only [Pi.pow_apply, hs, inv_pow]
    ring

omit [IsProbabilityMeasure μ] in
private theorem square_tail_ae {U : Ω → ℝ} (hu : ∀ᵐ ω ∂μ, 0 ≤ U ω)
    (hi : Integrable (fun ω => U ω ^ 2) μ) {ε : ℝ} (hε : 0 < ε) :
    μ.real {ω | ε ≤ U ω} ≤ (∫ ω, U ω ^ 2 ∂μ) / ε ^ 2 := by
  have h := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall (fun ω => sq_nonneg (U ω))) hi (ε ^ 2)
  have he : {ω | ε ^ 2 ≤ U ω ^ 2} =ᵐ[μ] {ω | ε ≤ U ω} := by
    filter_upwards [hu] with ω hω
    exact sq_le_sq₀ hε.le hω
  rw [measureReal_congr he] at h
  exact (le_div_iff₀ (sq_pos_of_pos hε)).2 (by linarith)

omit [IsProbabilityMeasure μ] in
/-- A scalar form of Markov's inequality for the square of a nonnegative error. -/
theorem square_tail {U : Ω → ℝ} (hu : ∀ ω, 0 ≤ U ω)
    (hi : Integrable (fun ω => U ω ^ 2) μ) {ε : ℝ} (hε : 0 < ε) :
    μ.real {ω | ε ≤ U ω} ≤ (∫ ω, U ω ^ 2 ∂μ) / ε ^ 2 :=
  square_tail_ae (Eventually.of_forall hu) hi hε

section Paths

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Supremum of the path norm on the finite time horizon. The path estimates
require this set of values to be bounded above almost surely. -/
def pathSup (T : ℝ) (f : ℝ → E) := sSup ((fun s => ‖f s‖) '' Icc 0 T)

omit [NormedSpace ℝ E] in
private theorem sup_nonneg {T : ℝ} (hT : 0 ≤ T) {f : ℝ → E}
    (hb : BddAbove ((fun s => ‖f s‖) '' Icc 0 T)) :
    0 ≤ pathSup T f :=
  (norm_nonneg _).trans (le_csSup hb ⟨0, ⟨le_rfl, hT⟩, rfl⟩)

/-- Integral Grönwall for right-continuous paths, including jump discontinuities. -/
private theorem integral_gronwall {g : ℝ → ℝ} {a L T : ℝ} (ha : 0 ≤ a)
    (hL : 0 ≤ L) (hT : 0 ≤ T) (hg : ∀ s, 0 ≤ g s)
    (hi : ∀ t ∈ Icc 0 T, IntervalIntegrable g volume 0 t)
    (hm : AEStronglyMeasurable g volume)
    (hc : ∀ s ∈ Ico 0 T, ContinuousWithinAt g (Ici s) s)
    (hh : ∀ t ∈ Icc 0 T, g t ≤ a + L * ∫ s in 0..t, g s) :
    ∀ t ∈ Icc 0 T, g t ≤ Real.exp (L*T) * a := by
  let u := fun t => a + L * ∫ s in 0..t, g s
  have hn (t : ℝ) (ht : t ∈ Icc 0 T) : 0 ≤ u t :=
    add_nonneg ha (mul_nonneg hL (intervalIntegral.integral_nonneg ht.1 (fun s _ => hg s)))
  have c : ContinuousOn u (Icc 0 T) := by
    have := intervalIntegral.continuousOn_primitive_interval' (hi T ⟨hT, le_rfl⟩) left_mem_uIcc
    rw [uIcc_of_le hT] at this
    exact continuousOn_const.add (continuousOn_const.mul this)
  have d (t : ℝ) (ht : t ∈ Ico 0 T) : HasDerivWithinAt u (L*g t) (Ici t) t := by
    have hd := intervalIntegral.integral_hasDerivWithinAt_right
      (s := Ici t) (hi t ⟨ht.1, ht.2.le⟩) hm.stronglyMeasurableAtFilter ((hc t ht).mono Ioi_subset_Ici_self)
    exact (hd.const_mul L).const_add a
  have b (t : ℝ) (ht : t ∈ Ico 0 T) : ‖L*g t‖ ≤ L * ‖u t‖ + 0 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hL (hg _)), Real.norm_eq_abs,
      abs_of_nonneg (hn _ ⟨ht.1, ht.2.le⟩), add_zero]
    exact mul_le_mul_of_nonneg_left (hh _ ⟨ht.1, ht.2.le⟩) hL
  intro t ht
  have hp := norm_le_gronwallBound_of_norm_deriv_right_le c d
    (δ := a) (by simp [u, abs_of_nonneg ha]) b t ht
  rw [Real.norm_eq_abs, abs_of_nonneg (hn _ ht), gronwallBound_ε0, sub_zero] at hp
  calc
    g t ≤ u t := hh t ht
    _ ≤ a * Real.exp (L*t) := hp
    _ ≤ a * Real.exp (L*T) := by gcongr; exact ht.2
    _ = _ := mul_comm ..

/-- Stability for two integral equations driven by the same drift, where the
first equation also contains the compensated reaction noise. -/
theorem jump_path_bound {X c M : ℝ → E} {F : E → E} {L T : ℝ}
    (hL : 0 ≤ L) (hT : 0 ≤ T) (lip : ∀ x y, ‖F x - F y‖ ≤ L * ‖x-y‖)
    (hX : ∀ t ∈ Icc 0 T, X t = X 0 + (∫ s in 0..t, F (X s)) + M t)
    (hc : ∀ t ∈ Icc 0 T, c t = c 0 + ∫ s in 0..t, F (c s))
    (hI : ∀ t ∈ Icc 0 T, IntervalIntegrable (fun s => F (X s)) volume 0 t ∧
      IntervalIntegrable (fun s => F (c s)) volume 0 t ∧
      IntervalIntegrable (fun s => ‖X s-c s‖) volume 0 t)
    (hm : AEStronglyMeasurable (fun s => ‖X s-c s‖) volume)
    (hr : ∀ s ∈ Ico 0 T, ContinuousWithinAt (fun t => ‖X t-c t‖) (Ici s) s)
    (hb : BddAbove ((fun s => ‖M s‖) '' Icc 0 T)) :
    pathSup T (fun s => X s-c s) ≤ Real.exp (L*T) * (‖X 0-c 0‖ + pathSup T M) := by
  apply csSup_le ((nonempty_Icc.mpr hT).image _)
  rintro _ ⟨t, ht, rfl⟩
  apply integral_gronwall (add_nonneg (norm_nonneg _) (sup_nonneg hT hb)) hL hT
    (fun s => norm_nonneg (X s-c s)) (fun t ht => (hI t ht).2.2) hm hr _ t ht
  intro s hs
  obtain ⟨h₁,h₂,h₃⟩ := hI s hs
  have he : X s-c s = (X 0-c 0) + M s + ∫ u in 0..s, F (X u)-F (c u) := by
    rw [intervalIntegral.integral_sub h₁ h₂, hX s hs, hc s hs]
    abel
  have hd := intervalIntegral.norm_integral_le_of_norm_le hs.1
    (Eventually.of_forall (fun u _ => lip (X u) (c u))) (h₃.const_mul L)
  rw [intervalIntegral.integral_const_mul] at hd
  calc
    ‖X s-c s‖ ≤ ‖X 0-c 0‖ + ‖M s‖ + ‖∫ u in 0..s, F (X u)-F (c u)‖ := by
      rw [he]; exact (norm_add_le ..).trans (add_le_add_left (norm_add_le ..) _)
    _ ≤ _ := add_le_add (add_le_add_right (le_csSup hb ⟨s, hs, rfl⟩) _) hd

omit [IsProbabilityMeasure μ] [NormedSpace ℝ E] in
/-- The common-initial-value mean-square estimate after taking expectations
of the pathwise Grönwall estimate. -/
theorem uniform_mean_square {X : Ω → ℝ → E} {c : ℝ → E} {M : Ω → ℝ → E}
    {L T C V : ℝ} (hT : 0 ≤ T)
    (hb : ∀ᵐ ω ∂μ, BddAbove ((fun s => ‖X ω s-c s‖) '' Icc 0 T))
    (_hM : ∀ᵐ ω ∂μ, BddAbove ((fun s => ‖M ω s‖) '' Icc 0 T))
    (herror : Integrable (fun ω => pathSup T (fun s => X ω s-c s)^2) μ)
    (hpath : ∀ᵐ ω ∂μ, pathSup T (fun s => X ω s-c s) ≤ Real.exp (L*T) * pathSup T (M ω))
    (hi : Integrable (fun ω => pathSup T (M ω) ^ 2) μ)
    (hC : (∫ ω, pathSup T (M ω)^2 ∂μ) ≤ C / V) :
    (∫ ω, pathSup T (fun s => X ω s-c s)^2 ∂μ) ≤ Real.exp (2*L*T)*C/V := by
  have he : Real.exp (2*L*T) = Real.exp (L*T)^2 := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [he, mul_div_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_left hC (sq_nonneg _))
  rw [← integral_const_mul]
  apply integral_mono_ae herror (hi.const_mul _)
  filter_upwards [hpath, hb] with ω hω hbounded
  rw [← mul_pow]
  exact pow_le_pow_left₀ (sup_nonneg hT hbounded) hω 2

omit [NormedSpace ℝ E] in
theorem uniform_mean_square_initial {X : Ω → ℝ → E} {c : ℝ → E} {M : Ω → ℝ → E}
    {a L T C V : ℝ} (hT : 0 ≤ T)
    (hb : ∀ᵐ ω ∂μ, BddAbove ((fun s => ‖X ω s-c s‖) '' Icc 0 T))
    (_hM : ∀ᵐ ω ∂μ, BddAbove ((fun s => ‖M ω s‖) '' Icc 0 T))
    (herror : Integrable (fun ω => pathSup T (fun s => X ω s-c s)^2) μ)
    (hpath : ∀ᵐ ω ∂μ, pathSup T (fun s => X ω s-c s) ≤ Real.exp (L*T) * (a + pathSup T (M ω)))
    (hi : Integrable (fun ω => pathSup T (M ω) ^ 2) μ)
    (hC : (∫ ω, pathSup T (M ω)^2 ∂μ) ≤ C / V) :
    (∫ ω, pathSup T (fun s => X ω s-c s)^2 ∂μ) ≤ 2*Real.exp (2*L*T)*(a^2+C/V) := by
  have he : Real.exp (2*L*T) = Real.exp (L*T)^2 := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hp : 0 ≤ 2 * Real.exp (L*T)^2 := by positivity
  rw [he]
  apply le_trans _ (mul_le_mul_of_nonneg_left (add_le_add_right hC (a^2)) hp)
  have e : (∫ _ : Ω, a^2 ∂μ) = a^2 := by simp
  rw [← e, ← integral_add (integrable_const _) hi, ← integral_const_mul]
  apply integral_mono_ae herror
    (((integrable_const _).add hi).const_mul _)
  filter_upwards [hpath, hb] with ω hω hbounded
  have hh := pow_le_pow_left₀ (sup_nonneg hT hbounded) hω 2
  rw [mul_pow] at hh
  apply hh.trans
  change _ ≤ (2 * _ ^ 2) * (a ^ 2 + pathSup T (M ω)^2)
  nlinarith [mul_nonneg (sq_nonneg (Real.exp (L*T))) (sq_nonneg (a-pathSup T (M ω)))]

omit [NormedSpace ℝ E] [IsProbabilityMeasure μ] in
theorem kurtz_probability_bound {X : Ω → ℝ → E} {c : ℝ → E} {T C V ε : ℝ}
    (hT : 0 ≤ T) (hε : 0 < ε)
    (hb : ∀ᵐ ω ∂μ, BddAbove ((fun s => ‖X ω s-c s‖) '' Icc 0 T))
    (hi : Integrable (fun ω => pathSup T (fun s => X ω s-c s)^2) μ)
    (h : (∫ ω, pathSup T (fun s => X ω s-c s)^2 ∂μ) ≤ C / V) :
    μ.real {ω | ε ≤ pathSup T (fun s => X ω s-c s)} ≤ C / (ε^2 * V) := by
  apply (square_tail_ae (hb.mono fun _ hω => sup_nonneg hT hω) hi hε).trans
  exact (div_le_div_of_nonneg_right h (sq_nonneg _)).trans_eq (by ring)

omit [NormedSpace ℝ E] [IsProbabilityMeasure μ] in
theorem uniform_rms_rate {X : ℕ → Ω → ℝ → E} {c : ℝ → E} {T C : ℝ}
    (_hT : 0 ≤ T) (hC : 0 ≤ C)
    (_hb : ∀ V : ℕ, 0 < V → ∀ᵐ ω ∂μ, BddAbove ((fun s => ‖X V ω s-c s‖) '' Icc 0 T))
    (_hi : ∀ V : ℕ, 0 < V → Integrable (fun ω => pathSup T (fun s => X V ω s-c s)^2) μ)
    (h : ∀ V : ℕ, 0 < V → (∫ ω, pathSup T (fun t => X V ω t-c t)^2 ∂μ) ≤ C / V) :
    (fun V : ℕ => Real.sqrt (∫ ω, pathSup T (fun t => X V ω t-c t)^2 ∂μ)) =O[atTop]
      (fun V : ℕ => (Real.sqrt V)⁻¹) := by
  apply Asymptotics.isBigO_iff.mpr
  refine ⟨Real.sqrt C, ?_⟩
  filter_upwards [eventually_gt_atTop 0] with V hV
  have bound := Real.sqrt_le_sqrt (h V hV)
  rw [Real.sqrt_div hC] at bound
  simpa [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), div_eq_mul_inv] using bound

omit [NormedSpace ℝ E] [IsProbabilityMeasure μ] in
theorem kurtz_uniform_lln {X : ℕ → Ω → ℝ → E} {c : ℝ → E} {T C ε : ℝ}
    (hT : 0 ≤ T) (hε : 0 < ε)
    (hb : ∀ V : ℕ, 0 < V → ∀ᵐ ω ∂μ, BddAbove ((fun s => ‖X V ω s-c s‖) '' Icc 0 T))
    (hi : ∀ V, Integrable (fun ω => pathSup T (fun s => X V ω s-c s)^2) μ)
    (h : ∀ V : ℕ, 0 < V → (∫ ω, pathSup T (fun s => X V ω s-c s)^2 ∂μ) ≤ C / V) :
    Tendsto (fun V : ℕ => μ.real {ω | ε ≤ pathSup T (fun s => X V ω s-c s)})
      atTop (𝓝 0) := by
  have hh := (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop :
    Tendsto (fun V : ℕ => (V : ℝ)⁻¹) atTop (𝓝 0)).const_mul (C / ε^2)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using hh : Tendsto (fun V : ℕ => C / ε^2 * (V : ℝ)⁻¹) atTop (𝓝 0))
    (Eventually.of_forall fun _ => ENNReal.toReal_nonneg)
  filter_upwards [eventually_gt_atTop 0] with V hv
  exact (kurtz_probability_bound hT hε (hb V hv) (hi V) (h V hv)).trans_eq
    (by simp only [div_eq_mul_inv, mul_inv_rev]; ring)

end Paths

section Maximal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {ℱ : Filtration ℝ ‹MeasurableSpace Ω›} {M : ℝ → Ω → E}

private def gridMax (Y : ℝ → Ω → ℝ) (s : Finset ℝ) : Ω → ℝ :=
  s.fold (· ⊔ ·) 0 Y

omit [IsProbabilityMeasure μ] [CompleteSpace E] in
private theorem gridMax_data (hM : Martingale M ℱ μ) (h₂ : ∀ t, MemLp (M t) 2 μ)
    (s : Finset ℝ) (t : ℝ) (hs : ∀ a ∈ s, a ≤ t) :
    let H := gridMax (fun a ω => ‖M a ω‖) s
    MemLp H 2 μ ∧ StronglyMeasurable[ℱ t] H ∧ ∀ ω, 0 ≤ H ω := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨MemLp.zero, stronglyMeasurable_zero, fun _ => le_rfl⟩
  | @insert a s ha ih =>
    obtain ⟨h₁,h₂',h₃⟩ := ih (fun i hi => hs i (Finset.mem_insert_of_mem hi))
    simp only [gridMax, Finset.fold_insert ha] at *
    refine ⟨(h₂ a).norm.sup h₁, ?_, fun ω => (h₃ ω).trans (le_max_right ..)⟩
    let := ℱ t
    exact ((hM.stronglyMeasurable a).mono (ℱ.mono (hs a (Finset.mem_insert_self ..)))).norm.sup h₂'

/-- Doob's square maximal estimate on an arbitrary finite observation grid.
At each new record, the increase in the running maximum is measurable at the
record time, so the terminal conditional expectation bounds its contribution. -/
private theorem finite_doob (hM : Martingale M ℱ μ) (h₂ : ∀ t, MemLp (M t) 2 μ)
    (s : Finset ℝ) (T : ℝ) (hs : ∀ a ∈ s, a ≤ T) :
    (∫ ω, gridMax (fun a w => ‖M a w‖) s ω ^ 2 ∂μ) ≤ 4 * ∫ ω, ‖M T ω‖ ^ 2 ∂μ := by
  classical
  let Y := fun t ω => ‖M t ω‖
  have weak (u : Finset ℝ) (hu : ∀ a ∈ u, a ≤ T) :
      (∫ ω, gridMax Y u ω ^ 2 ∂μ) ≤ 2 * ∫ ω, gridMax Y u ω * Y T ω ∂μ := by
    induction u using Finset.induction_on_max with
    | empty => simp [gridMax]
    | insert a u hlt ih =>
      let H := gridMax Y u
      let K := Y a ⊔ H
      have ha : a ≤ T := hu a (Finset.mem_insert_self ..)
      have hprev := ih (fun b hb => hu b (Finset.mem_insert_of_mem hb))
      obtain ⟨hH,mH,nH⟩ := gridMax_data hM h₂ u a (fun b hb => (hlt b hb).le)
      have hK : MemLp K 2 μ := (h₂ a).norm.sup hH
      let d := K - H
      have hd : MemLp d 2 μ := hK.sub hH
      have md : StronglyMeasurable[ℱ a] d := by
        let := ℱ a
        exact ((hM.stronglyMeasurable a).norm.sup mH).sub mH
      have dn (ω : Ω) : 0 ≤ d ω := sub_nonneg.mpr (le_max_right ..)
      have key : (∫ ω, d ω * Y a ω ∂μ) ≤ ∫ ω, d ω * Y T ω ∂μ := by
        have pull := condExp_mul_of_stronglyMeasurable_left md
          (hd.integrable_mul (h₂ T).norm) ((hM.integrable T).norm)
        change _ ≤ ∫ ω, (d * Y T) ω ∂μ
        rw [← integral_condExp (f := d * Y T) (ℱ.le a)]
        apply integral_mono_ae (hd.integrable_mul (h₂ a).norm) integrable_condExp
        filter_upwards [pull, hM.condExp_ae_eq ha, norm_condExp_le (m := ℱ a) (μ := μ) (M T)]
          with ω h₁ h₂' h₃
        rw [h₁]
        exact mul_le_mul_of_nonneg_left (h₂' ▸ h₃) (dn ω)
      have step : (∫ ω, K ω ^ 2 ∂μ) ≤
          (∫ ω, H ω ^ 2 ∂μ) + 2 * ∫ ω, d ω * Y a ω ∂μ := by
        change _ ≤ (∫ ω, H ω^2 ∂μ) + 2 * ∫ ω, (d * Y a) ω ∂μ
        rw [← integral_const_mul, ← integral_add hH.integrable_sq
          ((hd.integrable_mul (h₂ a).norm).const_mul 2)]
        apply integral_mono hK.integrable_sq (hH.integrable_sq.add
          ((hd.integrable_mul (h₂ a).norm).const_mul 2))
        intro ω
        change max (Y a ω) (H ω) ^ 2 ≤ H ω ^ 2 + 2 * ((max (Y a ω) (H ω) - H ω) * Y a ω)
        rcases le_total (Y a ω) (H ω) with h|h
        · simp [max_eq_right h]
        · rw [max_eq_left h]; nlinarith [sq_nonneg (Y a ω - H ω)]
      have split : (∫ ω, d ω * Y T ω ∂μ) =
          (∫ ω, K ω * Y T ω ∂μ) - ∫ ω, H ω * Y T ω ∂μ := by
        simp only [d, Pi.sub_apply, sub_mul]
        exact integral_sub (hK.integrable_mul (h₂ T).norm) (hH.integrable_mul (h₂ T).norm)
      rw [show gridMax Y (insert a u) = K by simp [K, H, gridMax, Finset.fold_insert_idem]]
      change (∫ ω, H ω ^ 2 ∂μ) ≤ _ at hprev
      linarith
  obtain ⟨hH,_,_⟩ := gridMax_data hM h₂ s T hs
  have bound : 2 * (∫ ω, gridMax Y s ω * Y T ω ∂μ) ≤
      (∫ ω, gridMax Y s ω ^ 2 ∂μ)/2 + 2 * ∫ ω, Y T ω ^ 2 ∂μ := by
    rw [← integral_const_mul, ← integral_div, ← integral_const_mul, ← integral_add
      (hH.integrable_sq.div_const 2) ((h₂ T).norm.integrable_sq.const_mul 2)]
    apply integral_mono ((hH.integrable_mul (h₂ T).norm).const_mul 2)
      ((hH.integrable_sq.div_const 2).add ((h₂ T).norm.integrable_sq.const_mul 2))
    intro ω
    change 2 * (gridMax Y s ω * Y T ω) ≤ gridMax Y s ω ^ 2 / 2 + 2 * Y T ω ^ 2
    nlinarith [sq_nonneg (gridMax Y s ω - 2 * Y T ω)]
  linarith [weak s hs]

private noncomputable def timeGrid (T : ℝ) (n : ℕ) : Finset ℝ :=
  (Finset.range (⌈T*n⌉₊+1)).image (fun k : ℕ => min T ((k : ℝ) / n))

omit [MeasurableSpace Ω] in
private theorem grid_bounds (Y : ℝ → Ω → ℝ) (s : Finset ℝ) (ω : Ω) (b : ℝ)
    (hb : 0 ≤ b) (h : ∀ i ∈ s, Y i ω ≤ b) :
    (∀ i ∈ s, Y i ω ≤ gridMax Y s ω) ∧ gridMax Y s ω ≤ b := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa [gridMax] using hb
  | @insert a s ha ih =>
    obtain ⟨h₁,h₂⟩ := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    have e : gridMax Y (insert a s) ω = max (Y a ω) (gridMax Y s ω) := by
      simp [gridMax, Finset.fold_insert ha]
    rw [e]
    constructor
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact le_max_left ..
      · exact (h₁ i hi).trans (le_max_right ..)
    · exact max_le (h a (Finset.mem_insert_self ..)) h₂

private theorem timeGrid_mem {T : ℝ} (hT : 0 ≤ T) (n : ℕ) (i : ℝ)
    (hi : i ∈ timeGrid T n) : i ∈ Icc 0 T := by
  obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hi
  exact ⟨le_min hT (by positivity), min_le_left ..⟩

omit [IsProbabilityMeasure μ] [CompleteSpace E] [NormedSpace ℝ E] in
private theorem grid_converges (M : ℝ → Ω → E) (hc : ∀ᵐ ω ∂μ, IsCadlag (fun t => M t ω))
    {T : ℝ} (hT : 0 ≤ T) : ∀ᵐ ω ∂μ,
      Tendsto (fun n => gridMax (fun t w => ‖M t w‖) (timeGrid T n) ω) atTop
        (𝓝 (pathSup T (fun t => M t ω))) := by
  classical
  let Y := fun t ω => ‖M t ω‖
  let S := fun ω => pathSup T (fun t => M t ω)
  filter_upwards [hc] with ω hω
  have hb := (isBounded_image_of_isCadlag_of_isCompact
    (hω.continuous_comp continuous_norm) (s := Icc 0 T) isCompact_Icc).bddAbove
  have bounds (n : ℕ) := grid_bounds Y (timeGrid T n) ω (S ω) (sup_nonneg hT hb)
    (fun i hi => le_csSup hb ⟨i, timeGrid_mem hT n i hi, rfl⟩)
  apply tendsto_order.mpr
  constructor
  · intro b h
    obtain ⟨_,⟨u,hu,rfl⟩,lt⟩ := exists_lt_of_lt_csSup
      ((nonempty_Icc.mpr hT).image (fun t => ‖M t ω‖)) h
    let g := fun n : ℕ => min T ((⌈u*n⌉₊ : ℝ) / n)
    have hg : Tendsto g atTop (𝓝 u) := by
      have hu' := (tendsto_nat_ceil_mul_div_atTop hu.1).comp tendsto_natCast_atTop_atTop
      simpa [g, min_eq_right hu.2, Function.comp_def] using (tendsto_const_nhds (x := T)).min hu'
    have hg' : Tendsto g atTop (𝓝[≥] u) := tendsto_nhdsWithin_iff.mpr ⟨hg, by
      filter_upwards [eventually_gt_atTop 0] with n hn
      exact le_min hu.2 ((le_div_iff₀ (by exact_mod_cast hn : (0 : ℝ) < n)).mpr (Nat.le_ceil _))⟩
    have ht := (continuousWithinAt_Ioi_iff_Ici.mp (hω.isRightContinuous u)).norm.tendsto.comp hg'
    filter_upwards [ht.eventually (lt_mem_nhds lt)] with n hn
    apply lt_of_lt_of_le hn ((bounds n).1 (g n) ?_)
    exact Finset.mem_image.mpr ⟨⌈u*n⌉₊, Finset.mem_range.mpr (Nat.lt_succ_of_le
      (Nat.ceil_mono (mul_le_mul_of_nonneg_right hu.2 (Nat.cast_nonneg _)))), rfl⟩
  · intro b h
    exact Eventually.of_forall fun n => (bounds n).2.trans_lt h

omit [IsProbabilityMeasure μ] [CompleteSpace E] [NormedSpace ℝ E] in
private theorem pathSup_measurable (X : ℝ → Ω → E) (hm : ∀ t, AEStronglyMeasurable (X t) μ)
    (hc : ∀ᵐ ω ∂μ, IsCadlag (fun t => X t ω)) {T : ℝ} (hT : 0 ≤ T) :
    AEStronglyMeasurable (fun ω => pathSup T (fun t => X t ω)) μ := by
  classical
  have hg (s : Finset ℝ) : AEStronglyMeasurable (gridMax (fun t ω => ‖X t ω‖) s) μ := by
    induction s using Finset.induction_on with
    | empty => exact aestronglyMeasurable_const
    | insert a s ha ih =>
      simpa only [gridMax, Finset.fold_insert ha] using (hm a).norm.sup ih
  exact aestronglyMeasurable_of_tendsto_ae _ (fun n => hg (timeGrid T n)) (grid_converges X hc hT)

/-- Continuous-time Doob L² inequality. Right continuity recovers the path
supremum from finite grids, including the right endpoint. Fatou's lemma also
gives integrability of the squared supremum. -/
theorem doob_path_square (hM : Martingale M ℱ μ) (h₂ : ∀ t, MemLp (M t) 2 μ)
    (hc : ∀ᵐ ω ∂μ, IsCadlag (fun t => M t ω)) {T : ℝ} (hT : 0 ≤ T) :
    Integrable (fun ω => pathSup T (fun t => M t ω)^2) μ ∧
    (∫ ω, pathSup T (fun t => M t ω)^2 ∂μ) ≤ 4 * ∫ ω, ‖M T ω‖^2 ∂μ := by
  classical
  let Y := fun t ω => ‖M t ω‖
  let H := fun n => gridMax Y (timeGrid T n)
  let S := fun ω => pathSup T (fun t => M t ω)
  have hi (n : ℕ) : Integrable (fun ω => H n ω ^ 2) μ :=
    (gridMax_data hM h₂ _ T (fun i h => (timeGrid_mem hT n i h).2)).1.integrable_sq
  have lim := grid_converges M hc hT
  have ls := lim.mono fun _ h => h.pow 2
  have ms := aestronglyMeasurable_of_tendsto_ae _ (fun n => (hi n).1) ls
  let C := 4 * ∫ ω, ‖M T ω‖^2 ∂μ
  have hC : 0 ≤ C := mul_nonneg (by norm_num) (integral_nonneg (fun _ => sq_nonneg _))
  have bound : (∫⁻ ω, ENNReal.ofReal (S ω ^ 2) ∂μ) ≤ ENNReal.ofReal C := by
    have hs : ∀ᵐ ω ∂μ, Tendsto (fun n => ENNReal.ofReal (H n ω ^ 2)) atTop
        (𝓝 (ENNReal.ofReal (S ω ^ 2))) := ls.mono fun _ h => ENNReal.continuous_ofReal.continuousAt.tendsto.comp h
    calc
      _ = ∫⁻ ω, atTop.liminf (fun n => ENNReal.ofReal (H n ω ^ 2)) ∂μ :=
        lintegral_congr_ae (hs.mono fun _ h => h.liminf_eq.symm)
      _ ≤ _ := lintegral_liminf_le' (fun n => (hi n).aemeasurable.ennreal_ofReal)
      _ ≤ _ := liminf_le_of_frequently_le' (Frequently.of_forall (fun n => by
        rw [← ofReal_integral_eq_lintegral_ofReal (hi n) (Eventually.of_forall (fun _ => sq_nonneg _))]
        exact ENNReal.ofReal_le_ofReal (finite_doob hM h₂ _ T (fun i h => (timeGrid_mem hT n i h).2))))
  have int := integrable_toReal_of_lintegral_ne_top ms.aemeasurable.ennreal_ofReal
    (bound.trans_lt ENNReal.ofReal_lt_top).ne
  refine ⟨by simpa [ENNReal.toReal_ofReal (sq_nonneg _)] using int, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall (fun _ => sq_nonneg _)) ms]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top bound).trans_eq (ENNReal.toReal_ofReal hC)

end Maximal

/-- The first two Poisson moments from the recurrence
(n+1) P(N=n+1) = r P(N=n) of the point probabilities. -/
theorem poisson_count_moments (r : ℝ≥0) :
    MemLp (Nat.cast : ℕ → ℝ) 2 Po(r) ∧
      (∫ n : ℕ, (n : ℝ) ∂Po(r)) = r ∧ variance (Nat.cast : ℕ → ℝ) Po(r) = r := by
  let w := fun n : ℕ => Real.exp (-(r : ℝ)) * (r : ℝ)^n / n.factorial
  have hw : HasSum w 1 := hasSum_one_poissonMeasure r
  have weight_succ (n : ℕ) : w (n+1) * (n+1) = r * w n := by
    dsimp [w]
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ]
    field_simp
  have hs : HasSum (fun n : ℕ => w n * (n : ℝ)) (r : ℝ) := by
    apply (hasSum_nat_add_iff' 1).mp
    simpa using ((hw.mul_left (r : ℝ)).congr_fun (f := fun n => (r : ℝ) * w n)
      (g := fun n => w (n+1) * ((n : ℝ)+1)) weight_succ)
  have hss : HasSum (fun n : ℕ => w n * (n : ℝ)^2) ((r : ℝ)^2+r) := by
    apply (hasSum_nat_add_iff' 1).mp
    have h := (hs.add hw).mul_left (r : ℝ)
    convert h.congr_fun (g := fun n : ℕ => w (n+1) * ((n : ℝ)+1)^2) (fun n => by
      linear_combination ((n : ℝ)+1) * weight_succ n) using 1
    · simp
    · simp; ring
  have m₂ : MemLp (Nat.cast : ℕ → ℝ) 2 Po(r) := by
    apply (memLp_two_iff_integrable_sq (Measurable.of_discrete.aestronglyMeasurable)).2
    apply integrable_poissonMeasure_iff.mpr
    simpa [w, Real.norm_eq_abs] using hss.summable
  have e : (∫ n : ℕ, (n : ℝ) ∂Po(r)) = r := by
    simpa only [integral_poissonMeasure, smul_eq_mul, w] using hs.tsum_eq
  refine ⟨m₂, e, ?_⟩
  rw [variance_eq_sub m₂, e, integral_poissonMeasure]
  simp only [Pi.pow_apply, smul_eq_mul]
  change (∑' n : ℕ, w n * (n : ℝ)^2) - _ = _
  rw [hss.tsum_eq]; ring

/-- The frozen channel counts are independent Poisson variables. Their
stoichiometric increments have covariance equal to the diffusion matrix in
square-root volume units. -/
theorem poisson_reaction_covariance [Fintype R] {N : R → Ω → ℕ} {m : R → ℝ≥0}
    (hn : ∀ r, HasLaw (N r) Po(m r) μ) (hind : iIndepFun N μ)
    (ν : R → ι → ℝ) {V : ℝ} (hV : 0 < V) (i j : ι) :
    covariance (fun ω => ∑ r, (ν r i / Real.sqrt V) * (N r ω : ℝ))
      (fun ω => ∑ r, (ν r j / Real.sqrt V) * (N r ω : ℝ)) μ =
      ∑ r, ((m r : ℝ) / V) * (ν r i * ν r j) := by
  classical
  have hL (r : R) : MemLp (fun ω => (N r ω : ℝ)) 2 μ :=
    (hn r).memLp_comp (poisson_count_moments (m r)).1
  have hc (r s : R) : covariance (fun ω => (N r ω : ℝ)) (fun ω => (N s ω : ℝ)) μ =
      if r = s then (m r : ℝ) else 0 := by
    split_ifs with he
    · subst s
      rw [(hn r).covariance_fun_comp (f := (Nat.cast : ℕ → ℝ)) (g := (Nat.cast : ℕ → ℝ))
        (.of_discrete) (.of_discrete), covariance_self (.of_discrete)]
      exact (poisson_count_moments _).2.2
    · exact ((hind.indepFun he).comp (Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ)))
        (Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ)))).covariance_eq_zero (hL r) (hL s)
  rw [covariance_fun_sum_fun_sum (fun r => (hL r).const_mul (ν r i / Real.sqrt V))
    (fun r => (hL r).const_mul (ν r j / Real.sqrt V))]
  simp only [covariance_const_mul_left, covariance_const_mul_right, hc, mul_ite, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  apply Finset.sum_congr rfl
  intro r _
  field_simp
  rw [Real.sq_sqrt hV.le]
  ring

section JumpVariance

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype R]

/-- Generator of the compensated concentration noise. Each channel fires at
V times its density rate, makes a jump ν/V, and has its linear drift removed. -/
def compensatedGenerator (V : ℝ) (ν : R → E) (rate : R → ℝ) (f : E → ℝ) (x : E) :=
  ∑ r, V * rate r * (f (x + V⁻¹ • ν r) - f x - fderiv ℝ f x (V⁻¹ • ν r))

theorem generator_square {V : ℝ} (hV : 0 < V) (ν : R → E) (rate : R → ℝ) (x : E) :
    compensatedGenerator V ν rate (fun y => ‖y‖^2) x =
      (∑ r, rate r * ‖ν r‖^2) / V := by
  rw [compensatedGenerator, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro r _
  simp only [fderiv_norm_sq_apply, smul_apply, innerSL_apply_apply,
    norm_add_sq_real, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hV.le),
    nsmul_eq_mul]
  field_simp
  ring

/-- Dynkin's martingale problem for the compensated jump coordinates. The process starts
at time zero. Test functions and their first derivatives have respectively
quadratic and linear growth. Their compensated generators are time-integrable
along almost every path on each finite interval. -/
def CompensatedJumpLaw (V : ℝ) (ν : R → E) (rate : ℝ → Ω → R → ℝ)
    (M : ℝ → Ω → E) (ℱ : Filtration ℝ ‹MeasurableSpace Ω›) (P : Measure Ω) : Prop :=
  ∀ f : E → ℝ, ContDiff ℝ 2 f → (∃ K : ℝ, ∀ x, |f x| ≤ K * (1 + ‖x‖^2) ∧
      ‖fderiv ℝ f x‖ ≤ K * (1 + ‖x‖)) →
    (∀ t : ℝ, ∀ᵐ ω ∂P, IntervalIntegrable
      (fun s => compensatedGenerator V ν (rate s ω) f (M s ω)) volume 0 (max t 0)) ∧
    Martingale (fun t ω => f (M t ω) -
      ∫ s in 0..max t 0, compensatedGenerator V ν (rate s ω) f (M s ω)) ℱ P

/-- The terminal second moment equals the expected integrated jump variance.
The rate may depend on the entire current stochastic state. -/
theorem compensated_jump_variance {V T : ℝ} (hV : 0 < V) (hT : 0 ≤ T)
    {ν : R → E} {rate : ℝ → Ω → R → ℝ} {M : ℝ → Ω → E} {ℱ : Filtration ℝ ‹MeasurableSpace Ω›}
    (h : CompensatedJumpLaw V ν rate M ℱ μ) (h₀ : ∀ᵐ ω ∂μ, M 0 ω = 0)
    (h₂ : MemLp (M T) 2 μ)
    (hi : Integrable (fun ω => ∫ s in 0..T, ∑ r, rate s ω r * ‖ν r‖^2) μ) :
    (∫ ω, ‖M T ω‖^2 ∂μ) = (∫ ω, (∫ s in 0..T, ∑ r, rate s ω r * ‖ν r‖^2) ∂μ) / V := by
  have growth (x : E) : |‖x‖^2| ≤ 2*(1+‖x‖^2) ∧
      ‖fderiv ℝ (fun y : E => ‖y‖^2) x‖ ≤ 2*(1+‖x‖) := by
    rw [abs_of_nonneg (sq_nonneg _), fderiv_norm_sq_apply, two_smul]
    exact ⟨by nlinarith [sq_nonneg ‖x‖], (norm_add_le ..).trans (by rw [innerSL_apply_norm]; linarith)⟩
  have hm := (h (fun x => ‖x‖^2) (contDiff_norm_sq ℝ) ⟨2, growth⟩).2
  have he := hm.setIntegral_eq (i := 0) (j := T) hT (s := univ) MeasurableSet.univ
  simp only [setIntegral_univ, max_self, max_eq_left hT, intervalIntegral.integral_same, sub_zero, generator_square hV,
    intervalIntegral.integral_div, integral_sub h₂.norm.integrable_sq (hi.div_const V),
    integral_div] at he
  have hz : (∫ ω, ‖M 0 ω‖ ^ 2 ∂μ) = 0 := by
    have eq : (fun ω => ‖M 0 ω‖^2) =ᵐ[μ] 0 := h₀.mono fun ω hw => by simp [hw]
    simp [integral_congr_ae eq]
  linarith

theorem jump_noise_bound [CompleteSpace E] {V T C : ℝ} (hV : 0 < V) (hT : 0 ≤ T)
    {ν : R → E} {rate : ℝ → Ω → R → ℝ} {M : ℝ → Ω → E} {ℱ : Filtration ℝ ‹MeasurableSpace Ω›}
    (law : CompensatedJumpLaw V ν rate M ℱ μ) (hm : Martingale M ℱ μ)
    (h₀ : ∀ᵐ ω ∂μ, M 0 ω = 0) (h₂ : ∀ t, MemLp (M t) 2 μ)
    (hc : ∀ᵐ ω ∂μ, IsCadlag (fun t => M t ω))
    (hi : Integrable (fun ω => ∫ s in 0..T, ∑ r, rate s ω r * ‖ν r‖^2) μ)
    (hb : (∫ ω, (∫ s in 0..T, ∑ r, rate s ω r * ‖ν r‖^2) ∂μ) ≤ C) :
    Integrable (fun ω => pathSup T (fun t => M t ω)^2) μ ∧
      (∫ ω, pathSup T (fun t => M t ω)^2 ∂μ) ≤ 4*C/V := by
  obtain ⟨int, h⟩ := doob_path_square hm h₂ hc hT
  rw [compensated_jump_variance hV hT law h₀ (h₂ T) hi] at h
  refine ⟨int, h.trans ?_⟩
  rw [mul_div_assoc]
  gcongr

private theorem cadlag_integrable {B : Type*} [NormedAddCommGroup B] [SecondCountableTopology B]
    {f : ℝ → B} (hf : IsCadlag f) (t : ℝ) :
    IntervalIntegrable f volume 0 t := by
  let := borel B
  have : BorelSpace B := ⟨rfl⟩
  obtain ⟨b,hb⟩ := (isBounded_image_of_isCadlag_of_isCompact
    (hf.continuous_comp continuous_norm) (s := uIcc 0 t) isCompact_uIcc).bddAbove
  rw [intervalIntegrable_iff']
  apply IntegrableOn.of_bound (isCompact_uIcc.measure_lt_top) hf.isRightContinuous.measurable.aestronglyMeasurable b
  filter_upwards [ae_restrict_mem measurableSet_uIcc] with s hs
  exact hb ⟨s, hs, rfl⟩

/-- The density-dependent martingale problem, integral balance and a bound on
expected channel activity imply the uniform error and tail estimates together. -/
theorem kurtz_jump_estimates [CompleteSpace E] [SecondCountableTopology E]
    {V T C ε : ℝ} (hV : 0 < V) (hT : 0 ≤ T) (hε : 0 < ε)
    (ν : R → E) (rate : E → R → ℝ≥0) (X M : ℝ → Ω → E) (c : ℝ → E)
    {ℱ : Filtration ℝ ‹MeasurableSpace Ω›} {L : ℝ≥0}
    (hF : LipschitzWith L (fun x => ∑ r, (rate x r : ℝ) • ν r))
    (law : CompensatedJumpLaw V ν (fun t ω r => rate (X t ω) r) M ℱ μ)
    (hm : Martingale M ℱ μ) (h₂ : ∀ t, MemLp (M t) 2 μ)
    (hM : ∀ᵐ ω ∂μ, IsCadlag (fun t => M t ω)) (h₀ : ∀ᵐ ω ∂μ, M 0 ω = 0)
    (hX : ∀ᵐ ω ∂μ, IsCadlag (fun t => X t ω)) (hx : ∀ t, AEStronglyMeasurable (X t) μ)
    (heq : ∀ᵐ ω ∂μ, ∀ t ∈ Icc 0 T,
      X t ω = c 0 + (∫ s in 0..t, ∑ r, (rate (X s ω) r : ℝ) • ν r) + M t ω)
    (cc : Continuous c) (ode : ∀ t ∈ Icc 0 T,
      c t = c 0 + ∫ s in 0..t, ∑ r, (rate (c s) r : ℝ) • ν r)
    (hi : Integrable (fun ω => ∫ s in 0..T, ∑ r, (rate (X s ω) r : ℝ) * ‖ν r‖^2) μ)
    (hb : (∫ ω, (∫ s in 0..T, ∑ r, (rate (X s ω) r : ℝ) * ‖ν r‖^2) ∂μ) ≤ C) :
    let U := fun ω => pathSup T (fun t => X t ω - c t)
    (∫ ω, U ω ^ 2 ∂μ) ≤ (Real.exp (2*(L:ℝ)*T)*(4*C))/V ∧
      μ.real {ω | ε ≤ U ω} ≤ (Real.exp (2*(L:ℝ)*T)*(4*C))/(ε^2*V) := by
  dsimp only
  let F := fun x => ∑ r, (rate x r : ℝ) • ν r
  obtain ⟨mi,mb⟩ := jump_noise_bound hV hT law hm h₀ h₂ hM hi hb
  have noiseBound : ∀ᵐ ω ∂μ, BddAbove ((fun t => ‖M t ω‖) '' Icc 0 T) :=
    hM.mono fun _ mw =>
      (isBounded_image_of_isCadlag_of_isCompact (mw.continuous_comp continuous_norm)
        (s := Icc 0 T) isCompact_Icc).bddAbove
  have path : ∀ᵐ ω ∂μ, pathSup T (fun t => X t ω - c t) ≤
      Real.exp ((L:ℝ)*T) * pathSup T (fun t => M t ω) := by
    filter_upwards [hX,noiseBound,h₀,heq] with ω xw bounded z eq
    have ez := eq 0 ⟨le_rfl,hT⟩
    simp only [intervalIntegral.integral_same, add_zero, z] at ez
    have cd := (xw.sub cc.isCadlag).continuous_comp continuous_norm
    have hh := jump_path_bound (X := fun t => X t ω) (c := c) (M := fun t => M t ω)
      (F := F) L.coe_nonneg hT (fun x y => by simpa [dist_eq_norm] using hF.dist_le_mul x y)
      (fun t ht => by simpa only [ez] using eq t ht) ode
      (fun t _ => ⟨cadlag_integrable (xw.continuous_comp hF.continuous) t,
        (hF.continuous.comp cc).intervalIntegrable .., cadlag_integrable cd t⟩)
      cd.isRightContinuous.measurable.aestronglyMeasurable
      (fun s _ => continuousWithinAt_Ioi_iff_Ici.mp (cd.isRightContinuous s))
      bounded
    simpa [ez] using hh
  have errorBound : ∀ᵐ ω ∂μ, BddAbove ((fun t => ‖X t ω - c t‖) '' Icc 0 T) :=
    hX.mono fun _ xw =>
      (isBounded_image_of_isCadlag_of_isCompact ((xw.sub cc.isCadlag).continuous_comp continuous_norm)
        (s := Icc 0 T) isCompact_Icc).bddAbove
  have ms := pathSup_measurable (fun t ω => X t ω-c t)
    (fun t => (hx t).sub aestronglyMeasurable_const) (hX.mono fun _ h => h.sub cc.isCadlag) hT
  have int : Integrable (fun ω => pathSup T (fun t => X t ω-c t)^2) μ := by
    apply (mi.const_mul (Real.exp ((L:ℝ)*T)^2)).mono' (ms.pow 2)
    filter_upwards [path, errorBound] with ω h hbounded
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    simpa only [Pi.pow_apply, mul_pow] using pow_le_pow_left₀ (sup_nonneg hT hbounded) h 2
  have e := uniform_mean_square hT errorBound noiseBound int path mi mb
  exact ⟨e, kurtz_probability_bound hT hε errorBound int e⟩

end JumpVariance

def decayCovariance (c k t : ℝ) := c * Real.exp (-k*t) * (1-Real.exp (-k*t))

theorem decay_covariance_ode (c k t : ℝ) :
    HasDerivAt (decayCovariance c k)
      (-2*k*decayCovariance c k t + k*c*Real.exp (-k*t)) t ∧ decayCovariance c k 0 = 0 := by
  constructor
  · have he : HasDerivAt (fun s : ℝ => Real.exp (-k*s)) (Real.exp (-k*t)*(-k)) t := by
      simpa using ((hasDerivAt_id t).const_mul (-k)).exp
    exact ((he.const_mul c).fun_mul (he.const_sub 1)).congr_deriv (by unfold decayCovariance; ring)
  · simp [decayCovariance]

theorem decay_mean_limit {c : ℝ} (hc : 0 ≤ c) {p : unitInterval} {N : ℕ → Ω → ℝ}
    (h : ∀ V, HasLaw (N V) Bin(ℝ, initialCount V c, p) μ) :
    Tendsto (fun V : ℕ => ∫ ω, N V ω / V ∂μ) atTop (𝓝 (c * p)) := by
  simpa only [(decay_moments (h _) _).1] using (initial_density_limit hc).mul_const (p : ℝ)

theorem decay_variance_limit {c : ℝ} (hc : 0 ≤ c) {p : unitInterval} {N : ℕ → Ω → ℝ}
    (h : ∀ V, HasLaw (N V) Bin(ℝ, initialCount V c, p) μ) :
    Tendsto (fun V : ℕ => (V : ℝ) * variance (fun ω => N V ω / V) μ)
      atTop (𝓝 (c * p * (1 - p))) := by
  apply (((initial_density_limit hc).mul_const (p : ℝ)).mul_const (1-(p : ℝ))).congr'
  filter_upwards [eventually_gt_atTop 0] with V hV
  rw [(decay_moments (h V) _).2]
  have hv : (V : ℝ) ≠ 0 := by positivity
  field_simp

theorem decay_variance_bound {c : ℝ} (hc : 0 ≤ c) {p : unitInterval} {V : ℕ}
    (hV : 0 < V) {N : Ω → ℝ} (h : HasLaw N Bin(ℝ, initialCount V c, p) μ) :
    variance (fun ω => N ω / V) μ ≤ c / (4 * V) := by
  rw [(decay_moments h _).2]
  have hv : 0 < (V : ℝ) := by exact_mod_cast hV
  have hn : (initialCount V c : ℝ) ≤ c * V := Nat.floor_le (mul_nonneg hc hv.le)
  have hp : 0 ≤ (p : ℝ) * (1-p) := mul_nonneg p.2.1 (sub_nonneg.mpr p.2.2)
  have hh : (p : ℝ) * (1-p) ≤ 1/4 := by nlinarith [sq_nonneg ((p : ℝ)-1/2)]
  calc
    _ = (initialCount V c : ℝ) * ((p : ℝ) * (1-p)) / (V : ℝ)^2 := by ring
    _ ≤ (c * V) * (1/4) / (V : ℝ)^2 := by gcongr
    _ = _ := by field_simp

theorem decay_probability_limit {c : ℝ} (hc : 0 ≤ c) {p : unitInterval} {N : ℕ → Ω → ℝ}
    (h : ∀ V, HasLaw (N V) Bin(ℝ, initialCount V c, p) μ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun V : ℕ => μ.real {ω | ε ≤ |N V ω / V - c*p|}) atTop (𝓝 0) := by
  let m := fun V : ℕ => ∫ ω, N V ω / V ∂μ
  have hm : Tendsto m atTop (𝓝 (c*p)) := decay_mean_limit hc h
  have hb := (Metric.tendsto_nhds.mp hm) (ε/2) (half_pos hε)
  have hl := (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop :
    Tendsto (fun V : ℕ => (V : ℝ)⁻¹) atTop (𝓝 0)).const_mul (c/ε^2)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using hl : Tendsto (fun V : ℕ => c/ε^2 * (V : ℝ)⁻¹) atTop (𝓝 0))
    (Eventually.of_forall (fun _ => ENNReal.toReal_nonneg))
  filter_upwards [hb, eventually_gt_atTop 0] with V hdist hv
  rw [Real.dist_eq] at hdist
  have hN : MemLp (N V) 2 μ := (h V).memLp ((memLp_two_iff_integrable_sq
    (μ := Bin(ℝ, initialCount V c, p)) aestronglyMeasurable_id).2 (integrable_map_cast_binomial _))
  have hX : MemLp (fun ω => N V ω / V) 2 μ := by simpa [div_eq_inv_mul] using hN.const_mul (V : ℝ)⁻¹
  have ht := meas_ge_le_variance_div_sq hX (half_pos hε)
  have hsub : {ω | ε ≤ |N V ω / V - c*p|} ⊆ {ω | ε/2 ≤ |N V ω / V - m V|} := by
    intro ω hω
    have := abs_sub_le (N V ω / V) (m V) (c*p)
    change ε ≤ _ at hω
    change ε/2 ≤ _
    linarith
  have hv' : (0 : ℝ) < V := by exact_mod_cast hv
  calc
    _ ≤ μ.real {ω | ε/2 ≤ |N V ω / V - m V|} := measureReal_mono hsub
    _ ≤ variance (fun ω => N V ω / V) μ / (ε/2)^2 := by
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top ht).trans_eq
        (ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _)))
    _ ≤ (c/(4*V))/(ε/2)^2 := by gcongr; exact decay_variance_bound hc hv (h V)
    _ = _ := by field_simp; ring

set_option maxHeartbeats 1000000 in
/-- Exact decay witness on one probability space for every volume. The
survivor count, its concentration moments and its concentration event all
refer to the same realization of the independent molecular lifetimes. -/
theorem first_order_decay {c k t ε : ℝ} (hc : 0 ≤ c) (hk : 0 ≤ k) (ht : 0 ≤ t) (hε : 0 < ε) :
    let P := Measure.infinitePi (fun _ : ℕ => StochasticSimulation.clockLaw k)
    let N := fun V => survivorCount (initialCount V c) k t
    let X := fun (V : ℕ) ω => N V ω / V
    let p := Real.exp (-k*t)
    (∀ V : ℕ, (∫ ω, X V ω ∂P) = (initialCount V c / (V:ℝ)) * p ∧
      variance (X V) P = (initialCount V c / (V:ℝ)^2) * p * (1-p)) ∧
    Tendsto (fun V => ∫ ω, X V ω ∂P) atTop (𝓝 (c*p)) ∧
    (∀ V : ℕ, 0 < V → variance (X V) P ≤ c/(4*V)) ∧
    Tendsto (fun V : ℕ => (V:ℝ) * variance (X V) P) atTop (𝓝 (decayCovariance c k t)) ∧
    Tendsto (fun V => P.real {ω | ε ≤ |X V ω - c*p|}) atTop (𝓝 0) := by
  have : IsProbabilityMeasure (StochasticSimulation.clockLaw k) := by
    unfold StochasticSimulation.clockLaw
    apply isProbabilityMeasure_expMeasure
    split_ifs <;> positivity
  have law (V : ℕ) := decay_binomial_law (initialCount V c) hk ht
  exact ⟨fun V => decay_moments (law V) V, decay_mean_limit hc law,
    fun V hv => decay_variance_bound hc hv (law V), decay_variance_limit (p := survival k t hk ht) hc law,
    decay_probability_limit hc law hε⟩

private theorem survivor_sum (n : ℕ) (k t : ℝ) (u : ℕ → ℝ) :
    survivorCount n k t u = ∑ i ∈ Finset.range n,
      (StochasticSimulation.tailSet k t).indicator (1 : ℝ → ℝ) (u i) := by
  classical
  let a := (Finset.range n).filter (fun i => u i ∈ StochasticSimulation.tailSet k t)
  have e : {i | i < n ∧ u i ∈ StochasticSimulation.tailSet k t} = (a : Set ℕ) := by
    ext; simp [a]
  simp only [survivorCount, e, Set.ncard_coe_finset]
  exact Finset.natCast_card_filter _ _

/-- For decay with V initially present molecules the fixed-time fluctuation
itself converges in distribution to the Gaussian with the Lyapunov variance. -/
theorem decay_gaussian_limit {k t : ℝ} (hk : 0 ≤ k) (ht : 0 ≤ t) :
    let P := Measure.infinitePi (fun _ : ℕ => StochasticSimulation.clockLaw k)
    let G := gaussianReal 0 (decayCovariance 1 k t).toNNReal
    TendstoInDistribution
      (fun (V : ℕ) u => Real.sqrt V * (survivorCount V k t u / V - Real.exp (-k*t)))
      atTop id (fun _ => P) G := by
  classical
  let m := StochasticSimulation.clockLaw k
  have : IsProbabilityMeasure m := by
    unfold m StochasticSimulation.clockLaw
    apply isProbabilityMeasure_expMeasure
    split_ifs <;> positivity
  let P := Measure.infinitePi (fun _ : ℕ => m)
  let s := StochasticSimulation.tailSet k t
  let y := s.indicator (1 : ℝ → ℝ)
  let Y := fun i (u : ℕ → ℝ) => y (u i)
  have hs : MeasurableSet s := by
    dsimp [s, StochasticSimulation.tailSet]; split_ifs <;> measurability
  have hy : Measurable y := measurable_one.indicator hs
  have eq : Y 0 = survivorCount 1 k t := by funext u; simp [Y, y, s, survivor_sum]
  have law : HasLaw (Y 0) Bin(ℝ, 1, survival k t hk ht) P := eq ▸ decay_binomial_law 1 hk ht
  obtain ⟨mean,var⟩ := decay_moments law (1 : ℝ)
  simp only [Nat.cast_one, div_one, one_pow, one_mul] at mean var
  have hl : MemLp (Y 0) 2 P := law.memLp ((memLp_two_iff_integrable_sq
    (μ := Bin(ℝ, 1, survival k t hk ht)) aestronglyMeasurable_id).2 (integrable_map_cast_binomial _))
  have ind : iIndepFun Y P := iIndepFun_infinitePi (fun _ => hy)
  have ident (i : ℕ) : IdentDistrib (Y i) (Y 0) P P :=
    (((measurePreserving_eval_infinitePi (fun _ : ℕ => m) i).hasLaw.identDistrib
      (measurePreserving_eval_infinitePi (fun _ : ℕ => m) 0).hasLaw).comp hy)
  let G := gaussianReal 0 (decayCovariance 1 k t).toNNReal
  have hg : HasLaw id (gaussianReal 0 (variance (Y 0) P).toNNReal) G := by
    rw [var]
    simp [G, decayCovariance, survival]
  apply (tendstoInDistribution_inv_sqrt_mul_sum_sub hg hl ind ident).congr _ (EventuallyEq.rfl)
  intro V
  apply Eventually.of_forall
  intro u
  rw [mean]
  change (Real.sqrt V)⁻¹ * ((∑ i ∈ Finset.range V, Y i u) - (V : ℝ) * Real.exp (-k*t)) =
    Real.sqrt V * (survivorCount V k t u / (V : ℝ) - Real.exp (-k*t))
  rw [show (∑ i ∈ Finset.range V, Y i u) = survivorCount V k t u from (survivor_sum V k t u).symm]
  by_cases hv : V = 0
  · simp [hv]
  · have hV : 0 < (V : ℝ) := by positivity
    have hsqrt := Real.sq_sqrt hV.le
    field_simp
    rw [hsqrt]

end FormalChem.Kinetics.MeanFieldLimit
