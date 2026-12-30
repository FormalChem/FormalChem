module

public import Chemlib.StatisticalMechanics.EinsteinSolid
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Equilibrium point defects

Site counts are continuous variables in the Stirling approximation. In a monatomic
crystal one vacancy uses one sublattice (`m = 1`). A neutral 1:1 ionic Schottky
pair uses two equivalent sublattices (`m = 2`). A Frenkel pair uses a lattice
site and an interstitial site, whose capacities may differ. The formation
enthalpy is per vacancy or per pair, respectively. The inverse thermal energy
is `1 / (k * T)` as in the Einstein model. The Arrhenius concentration laws are
low-temperature equivalents of the exact interior minimizers.

Reference: C. Kittel, *Introduction to Solid State Physics*, 8th ed., Ch. 20.

## Physical Scope
- Quantities use the units and types declared by this module.
- Positivity and regularity hypotheses mark its admissible regime.
- Equations follow the stated coordinates and constitutive conventions.
- Results cover the finite or asymptotic regime in their hypotheses.
- Behavior outside those hypotheses is not inferred by these results.
-/

@[expose] public section

namespace FormalChem.MaterialsAndSolidState.PointDefects

noncomputable section
open Real Set Filter
open scoped Topology

/-- Configurational entropy of one sublattice in units of the Boltzmann constant. -/
def siteEntropy (N n : ℝ) : ℝ :=
  N * log N - n * log n - (N - n) * log (N - n)

/-- Free energy for Schottky defects. -/
def schottkyFreeEnergy (m N H k T n : ℝ) : ℝ :=
  n * H - m * k * T * siteEntropy N n

/-- Free energy for Frenkel pairs. -/
def frenkelFreeEnergy (N I H k T n : ℝ) : ℝ :=
  n * H - k * T * (siteEntropy N n + siteEntropy I n)

private def logOdds (N n : ℝ) := log n - log (N - n)

private def curvature (N n : ℝ) := 1 / n + 1 / (N - n)

private theorem entropy_deriv {N n : ℝ} (hn : n ∈ Ioo 0 N) :
    HasDerivAt (siteEntropy N) (-logOdds N n) n := by
  have h := ((hasDerivAt_mul_log hn.1.ne').const_sub (N * log N)).sub
    ((hasDerivAt_mul_log (sub_pos.mpr hn.2).ne').comp n ((hasDerivAt_id n).const_sub N))
  exact h.congr_deriv (by simp [logOdds]; ring)

private theorem odds_deriv {N n : ℝ} (hn : n ∈ Ioo 0 N) :
    HasDerivAt (logOdds N) (curvature N n) n := by
  have h := (hasDerivAt_log hn.1.ne').sub
    (((hasDerivAt_id n).const_sub N).log (sub_pos.mpr hn.2).ne')
  exact h.congr_deriv (by simp [curvature, div_eq_mul_inv])

private theorem curvature_pos {N n : ℝ} (hn : n ∈ Ioo 0 N) : 0 < curvature N n :=
  add_pos (one_div_pos.mpr hn.1) (one_div_pos.mpr (sub_pos.mpr hn.2))

/-- Schottky free energy derivative with respect to defect count. -/
theorem schottkyFreeEnergy_hasDerivAt {m N H k T n : ℝ} (hn : n ∈ Ioo 0 N) :
    HasDerivAt (schottkyFreeEnergy m N H k T)
      (H + m * k * T * (log n - log (N - n))) n := by
  exact (((hasDerivAt_id n).mul_const H).sub ((entropy_deriv hn).const_mul (m*k*T))).congr_deriv
    (by simp [logOdds]; ring)

private theorem split_sites {N I n : ℝ} (hn : n ∈ Ioo 0 (min N I)) :
    n ∈ Ioo 0 N ∧ n ∈ Ioo 0 I :=
  ⟨⟨hn.1, (lt_min_iff.mp hn.2).1⟩, ⟨hn.1, (lt_min_iff.mp hn.2).2⟩⟩

/-- Frenkel free energy derivative with respect to pair count. -/
theorem frenkelFreeEnergy_hasDerivAt {N I H k T n : ℝ} (hn : n ∈ Ioo 0 (min N I)) :
    HasDerivAt (frenkelFreeEnergy N I H k T)
      (H + k*T*((log n - log (N-n)) + (log n - log (I-n)))) n := by
  obtain ⟨hN,hI⟩ := split_sites hn
  exact (((hasDerivAt_id n).mul_const H).sub
    (((entropy_deriv hN).add (entropy_deriv hI)).const_mul (k*T))).congr_deriv
    (by simp [logOdds]; ring)

/-- Exact second derivative and its sign, for any positive entropy multiplicity. -/
theorem schottkyFreeEnergy_second {m N H k T n : ℝ} (hm : 0 < m) (hk : 0 < k)
    (hT : 0 < T) (hn : n ∈ Ioo 0 N) :
    HasDerivAt (deriv (schottkyFreeEnergy m N H k T))
      (m*k*T*(1/n + 1/(N-n))) n ∧ 0 < deriv (deriv (schottkyFreeEnergy m N H k T)) n := by
  have h := (((odds_deriv hn).const_mul (m*k*T)).const_add H).congr_of_eventuallyEq
    (f₁ := deriv (schottkyFreeEnergy m N H k T)) (by
      filter_upwards [isOpen_Ioo.mem_nhds hn] with x hx
      exact (schottkyFreeEnergy_hasDerivAt hx).deriv)
  exact ⟨h, h.deriv ▸ mul_pos (mul_pos (mul_pos hm hk) hT) (curvature_pos hn)⟩

/-- Frenkel free energy has positive second derivative. -/
theorem frenkelFreeEnergy_second {N I H k T n : ℝ} (hk : 0 < k) (hT : 0 < T)
    (hn : n ∈ Ioo 0 (min N I)) :
    HasDerivAt (deriv (frenkelFreeEnergy N I H k T))
      (k*T*((1/n + 1/(N-n)) + (1/n + 1/(I-n)))) n ∧
      0 < deriv (deriv (frenkelFreeEnergy N I H k T)) n := by
  obtain ⟨hN,hI⟩ := split_sites hn
  have h := ((((odds_deriv hN).add (odds_deriv hI)).const_mul (k*T)).const_add H
    ).congr_of_eventuallyEq (f₁ := deriv (frenkelFreeEnergy N I H k T)) (by
      filter_upwards [isOpen_Ioo.mem_nhds hn] with x hx
      exact (frenkelFreeEnergy_hasDerivAt hx).deriv)
  exact ⟨h, h.deriv ▸ mul_pos (mul_pos hk hT) (add_pos (curvature_pos hN) (curvature_pos hI))⟩

private theorem stationary_log {f : ℝ → ℝ} {n H b r : ℝ} (hb : 0 < b) (hr : 0 < r)
    (hd : HasDerivAt f (H + b * log r) n) :
    HasDerivAt f 0 n ↔ r = exp (-H / b) := by
  conv_rhs => lhs; rw [← exp_log hr]
  rw [Real.exp_eq_exp]
  constructor
  · intro h
    apply (eq_div_iff hb.ne').2
    linarith [hd.unique h]
  · intro h
    apply hd.congr_deriv
    linarith [(eq_div_iff hb.ne').1 h]

/-- Schottky stationarity fixes the vacancy odds. -/
theorem schottky_stationary_iff {m N H k T n : ℝ} (hm : 0 < m) (hk : 0 < k)
    (hT : 0 < T) (hn : n ∈ Ioo 0 N) :
    HasDerivAt (schottkyFreeEnergy m N H k T) 0 n ↔
      n / (N-n) = exp (-H / (m*k*T)) := by
  apply stationary_log (mul_pos (mul_pos hm hk) hT) (div_pos hn.1 (sub_pos.mpr hn.2))
  rw [log_div hn.1.ne' (sub_pos.mpr hn.2).ne']
  exact schottkyFreeEnergy_hasDerivAt hn

/-- Frenkel stationarity fixes the product of site odds. -/
theorem frenkel_stationary_iff {N I H k T n : ℝ} (hk : 0 < k) (hT : 0 < T)
    (hn : n ∈ Ioo 0 (min N I)) :
    HasDerivAt (frenkelFreeEnergy N I H k T) 0 n ↔
      n^2 / ((N-n)*(I-n)) = exp (-H / (k*T)) := by
  obtain ⟨ha,hb⟩ := split_sites hn
  have h₁ := sub_pos.mpr ha.2
  have h₂ := sub_pos.mpr hb.2
  apply stationary_log (mul_pos hk hT) (div_pos (sq_pos_of_pos hn.1) (mul_pos h₁ h₂))
  rw [log_div (pow_ne_zero 2 hn.1.ne') (mul_ne_zero h₁.ne' h₂.ne'), log_pow,
    log_mul h₁.ne' h₂.ne']
  exact (frenkelFreeEnergy_hasDerivAt hn).congr_deriv (by push_cast; ring)

private theorem strict_min_of_stationary {f : ℝ → ℝ} {D : Set ℝ} {x y : ℝ}
    (hc : StrictConvexOn ℝ D f) (hx : x ∈ D) (hy : y ∈ D) (hne : y ≠ x)
    (hd : HasDerivAt f 0 x) : f x < f y := by
  rcases lt_or_gt_of_ne hne with h | h
  · have hs := hc.slope_lt_of_hasDerivAt hy hx h hd
    rw [slope_def_field, div_lt_iff₀ (sub_pos.mpr h)] at hs
    linarith
  · have hs := hc.lt_slope_of_hasDerivAt hx hy h hd
    rw [slope_def_field, lt_div_iff₀ (sub_pos.mpr h)] at hs
    linarith

/-- Reduced Boltzmann factor; θ is the formation enthalpy divided by m k. -/
def weight (θ T : ℝ) := exp (-(θ / T))

/-- Exact equilibrium Schottky defect count. -/
def schottkyExact (m N H k T : ℝ) :=
  N * weight (H/(m*k)) T / (1 + weight (H/(m*k)) T)

/-- Dilute Schottky defect count. -/
def schottkyDilute (m N H k T : ℝ) := N * weight (H/(m*k)) T

/-- Logistic expression for the Schottky population. -/
theorem schottkyExact_eq (m N H k T : ℝ) :
    schottkyExact m N H k T = N / (1 + exp (H/(m*k*T))) := by
  rw [schottkyExact, weight, div_div, exp_neg]
  have _h := exp_pos (H / (m*k*T))
  field_simp
  ring

/-- The closed population formula characterizes stationarity. -/
theorem schottky_stationary_iff_closed_form {m N H k T n : ℝ} (hm : 0 < m) (hk : 0 < k)
    (hT : 0 < T) (hn : n ∈ Ioo 0 N) :
    HasDerivAt (schottkyFreeEnergy m N H k T) 0 n ↔ n = N / (1 + exp (H/(m*k*T))) := by
  rw [schottky_stationary_iff hm hk hT hn, ← schottkyExact_eq, schottkyExact,
    weight, div_div, neg_div]
  set q := exp (-(H/(m*k*T)))
  have _hq : 0 < q := exp_pos _
  rw [div_eq_iff (sub_pos.mpr hn.2).ne', eq_div_iff (show 0 < 1+q by positivity).ne']
  constructor <;> intro h <;> linarith

/-- The exact Schottky population strictly minimizes free energy. -/
theorem schottky_equilibrium {m N H k T : ℝ} (hm : 0 < m) (hN : 0 < N)
    (hk : 0 < k) (hT : 0 < T) :
    let n := schottkyExact m N H k T
    n ∈ Ioo 0 N ∧ HasDerivAt (schottkyFreeEnergy m N H k T) 0 n ∧
      ∀ y ∈ Ioo 0 N, y ≠ n → schottkyFreeEnergy m N H k T n < schottkyFreeEnergy m N H k T y := by
  set q := weight (H/(m*k)) T
  have hq : 0 < q := exp_pos _
  have hd : 0 < 1+q := by positivity
  have hn : schottkyExact m N H k T ∈ Ioo 0 N := by
    exact ⟨div_pos (mul_pos hN hq) hd, (div_lt_iff₀ hd).2 (by nlinarith)⟩
  have he : HasDerivAt (schottkyFreeEnergy m N H k T) 0 (schottkyExact m N H k T) := by
    apply (schottky_stationary_iff hm hk hT hn).2
    rw [neg_div, ← div_div]
    change (N*q/(1+q))/(N-N*q/(1+q)) = q
    apply (div_eq_iff (show N - N*q/(1+q) ≠ 0 from (sub_pos.mpr hn.2).ne')).2
    field_simp
    ring
  refine ⟨hn, he, fun y hy hne => strict_min_of_stationary ?_ hn hy hne he⟩
  apply strictConvexOn_of_deriv2_pos' (convex_Ioo ..)
  · exact fun x hx => (schottkyFreeEnergy_hasDerivAt hx).continuousAt.continuousWithinAt
  · exact fun x hx => (schottkyFreeEnergy_second hm hk hT hx).2

/-- Rationalized positive root of the Frenkel mass-action equation.
Here q is the Boltzmann factor for half the pair enthalpy. -/
def frenkelRoot (N I q : ℝ) :=
  2*q*N*I / (q*(N+I) + √(q^2*(N-I)^2 + 4*N*I))

/-- Exact equilibrium Frenkel pair count. -/
def frenkelExact (N I H k T : ℝ) := frenkelRoot N I (weight (H/(2*k)) T)

/-- Dilute Frenkel pair count. -/
def frenkelDilute (N I H k T : ℝ) := √(N*I) * weight (H/(2*k)) T

private theorem root_properties {N I q : ℝ} (hN : 0 < N) (hI : 0 < I) (hq : 0 < q) :
    let n := frenkelRoot N I q
    n ∈ Ioo 0 (min N I) ∧ n^2 = q^2 * ((N-n)*(I-n)) := by
  set s := √(q^2*(N-I)^2 + 4*N*I)
  have hs : 0 < s := sqrt_pos.2 (by positivity)
  have hs2 : s^2 = q^2*(N-I)^2 + 4*N*I := sq_sqrt (by positivity)
  have hd : 0 < q*(N+I)+s := by positivity
  have hsq : (q*(N-I))^2 < s^2 := by nlinarith [mul_pos hN hI]
  have h₁ : q*(N-I) < s := by nlinarith [sq_nonneg (q*(N-I)-s)]
  have h₂ : -(q*(N-I)) < s := by nlinarith [sq_nonneg (q*(N-I)+s)]
  change (2*q*N*I/(q*(N+I)+s) ∈ Ioo 0 (min N I)) ∧ _
  constructor
  · refine ⟨by positivity, lt_min ((div_lt_iff₀ hd).2 ?_) ((div_lt_iff₀ hd).2 ?_)⟩
    · nlinarith [mul_lt_mul_of_pos_left h₂ hN]
    · nlinarith [mul_lt_mul_of_pos_left h₁ hI]
  · unfold frenkelRoot
    change (2*q*N*I/(q*(N+I)+s))^2 = q^2*((N-2*q*N*I/(q*(N+I)+s))*(I-2*q*N*I/(q*(N+I)+s)))
    field_simp [hd.ne']
    linear_combination -hs2

private theorem weight_pair_sq (H k T : ℝ) :
    weight (H/(2*k)) T ^ 2 = exp (-H/(k*T)) := by
  rw [weight, sq, ← exp_add]
  congr 1
  ring

/-- The exact Frenkel population strictly minimizes free energy. -/
theorem frenkel_equilibrium {N I H k T : ℝ} (hN : 0 < N) (hI : 0 < I)
    (hk : 0 < k) (hT : 0 < T) :
    let n := frenkelExact N I H k T
    n ∈ Ioo 0 (min N I) ∧ HasDerivAt (frenkelFreeEnergy N I H k T) 0 n ∧
      ∀ y ∈ Ioo 0 (min N I),
        y ≠ n → frenkelFreeEnergy N I H k T n < frenkelFreeEnergy N I H k T y := by
  obtain ⟨hn,hm⟩ := root_properties hN hI (exp_pos (-(H/(2*k)/T)))
  change frenkelExact N I H k T ∈ _ at hn
  have he : HasDerivAt (frenkelFreeEnergy N I H k T) 0 (frenkelExact N I H k T) := by
    apply (frenkel_stationary_iff hk hT hn).2
    obtain ⟨ha,hb⟩ := split_sites hn
    rw [← weight_pair_sq]
    exact (div_eq_iff (mul_pos (sub_pos.mpr ha.2) (sub_pos.mpr hb.2)).ne').2 hm
  refine ⟨hn, he, fun y hy hne => strict_min_of_stationary ?_ hn hy hne he⟩
  apply strictConvexOn_of_deriv2_pos' (convex_Ioo ..)
  · exact fun x hx => (frenkelFreeEnergy_hasDerivAt hx).continuousAt.continuousWithinAt
  · exact fun x hx => (frenkelFreeEnergy_second hk hT hx).2

private theorem weight_deriv {θ T : ℝ} (hT : 0 < T) :
    HasDerivAt (weight θ) (weight θ T * θ / T^2) T := by
  exact (((hasDerivAt_const T θ).div (hasDerivAt_id T) hT.ne').neg.exp).congr_deriv
    (by simp [weight]; ring)

/-- Positive derivative at each point, together with strict increase on the positive axis. -/
def increasingOnPositive (f : ℝ → ℝ) : Prop :=
  (∀ x : ℝ, 0 < x → ∃ d : ℝ, HasDerivAt f d x ∧ 0 < d) ∧ StrictMonoOn f (Ioi 0)

private theorem increasing_of_deriv {f : ℝ → ℝ}
    (hf : ∀ x : ℝ, 0 < x → ∃ d : ℝ, HasDerivAt f d x ∧ 0 < d) : increasingOnPositive f := by
  refine ⟨hf, strictMonoOn_of_deriv_pos (convex_Ioi _) ?_ ?_⟩
  · intro x hx
    obtain ⟨_,hd,_⟩ := hf x hx
    exact hd.continuousAt.continuousWithinAt
  · intro x hx
    obtain ⟨_,hd,hp⟩ := hf x (interior_subset hx)
    rwa [hd.deriv]

private theorem dilute_increasing {A θ : ℝ} (hA : 0 < A) (hθ : 0 < θ) :
    increasingOnPositive (fun T => A * weight θ T) := by
  apply increasing_of_deriv
  intro T hT
  exact ⟨_, (weight_deriv hT).const_mul A,
    mul_pos hA (div_pos (mul_pos (exp_pos _) hθ) (sq_pos_of_pos hT))⟩

/-- Both Schottky populations increase with temperature. -/
theorem schottky_temperature {m N H k : ℝ} (hm : 0 < m) (hN : 0 < N) (hH : 0 < H)
    (hk : 0 < k) : increasingOnPositive (schottkyExact m N H k) ∧
      increasingOnPositive (schottkyDilute m N H k) := by
  have hθ := div_pos hH (mul_pos hm hk)
  refine ⟨increasing_of_deriv ?_, dilute_increasing hN hθ⟩
  intro T hT
  set q := weight (H/(m*k)) T
  have hq : 0 < q := exp_pos _
  have hd := weight_deriv (θ := H/(m*k)) hT
  have h := (hd.const_mul N).div (hd.const_add 1) (by change 1+q ≠ 0; positivity)
  refine ⟨N * (q*(H/(m*k))/T^2) / (1+q)^2, h.congr_deriv ?_, by positivity⟩
  ring

/-- Differentiate the exact mass-action identity along a path of capacities and
Boltzmann factors. The physical root stays strictly inside both sublattices. -/
private theorem root_deriv {I Q : ℝ → ℝ} {N x i' q' : ℝ}
    (hN : 0 < N) (hi : 0 < I x) (hq : 0 < Q x)
    (di : HasDerivAt I i' x) (dq : HasDerivAt Q q' x) :
    let n := frenkelRoot N (I x) (Q x)
    HasDerivAt (fun t => frenkelRoot N (I t) (Q t))
      ((2*Q x*q'*(N-n)*(I x-n) + (Q x)^2*(N-n)*i') /
       (2*n + (Q x)^2*((N-n)+(I x-n)))) x := by
  let f := fun t => frenkelRoot N (I t) (Q t)
  have hrad : 0 < (Q x)^2*(N-I x)^2+4*N*I x := by positivity
  have hden : 0 < Q x*(N+I x) + √((Q x)^2*(N-I x)^2+4*N*I x) := by positivity
  have df : DifferentiableAt ℝ f x := by
    unfold f frenkelRoot
    have dI := di.differentiableAt
    have dQ := dq.differentiableAt
    fun_prop (disch := first | exact hrad.ne' | exact hden.ne')
  have dn := df.hasDerivAt
  have eqn : (fun t => f t ^ 2) =ᶠ[𝓝 x]
      (fun t => Q t ^ 2 * ((N-f t)*(I t-f t))) := by
    filter_upwards [di.continuousAt (lt_mem_nhds hi), dq.continuousAt (lt_mem_nhds hq)] with t ht hu
    exact (root_properties hN ht hu).2
  have rhs := (dq.pow 2).mul ((dn.const_sub N).mul (di.sub dn))
  have slope := (dn.pow 2).unique (rhs.congr_of_eventuallyEq eqn)
  obtain ⟨hn,_⟩ := root_properties hN hi hq
  obtain ⟨ha,hb⟩ := split_sites hn
  have hp : 0 < 2*f x + Q x^2*((N-f x)+(I x-f x)) :=
    add_pos (mul_pos zero_lt_two hn.1)
      (mul_pos (sq_pos_of_pos hq) (add_pos (sub_pos.mpr ha.2) (sub_pos.mpr hb.2)))
  apply dn.congr_deriv
  apply (eq_div_iff hp.ne').2
  simp only [Pi.mul_apply, Pi.sub_apply, Pi.pow_apply] at slope
  linear_combination slope

/-- Both Frenkel populations increase with temperature. -/
theorem frenkel_temperature {N I H k : ℝ} (hN : 0 < N) (hI : 0 < I) (hH : 0 < H)
    (hk : 0 < k) : increasingOnPositive (frenkelExact N I H k) ∧
      increasingOnPositive (frenkelDilute N I H k) := by
  have hθ := div_pos hH (mul_pos zero_lt_two hk)
  refine ⟨increasing_of_deriv ?_, dilute_increasing (sqrt_pos.2 (mul_pos hN hI)) hθ⟩
  intro T hT
  let Q := weight (H/(2*k))
  have hq : 0 < Q T := exp_pos _
  have hd := root_deriv hN hI hq (hasDerivAt_const T I) (weight_deriv hT)
  obtain ⟨hn,_⟩ := root_properties hN hI hq
  obtain ⟨ha,hb⟩ := split_sites hn
  have h₁ := sub_pos.mpr ha.2
  have h₂ := sub_pos.mpr hb.2
  have hn' := hn.1
  refine ⟨_,hd,?_⟩
  simp only [mul_zero, add_zero]
  change 0 < 2*Q T*(Q T*(H/(2*k))/T^2)*(N-_)*(I-_) / _
  positivity

/-- Both Frenkel populations increase with interstitial capacity. -/
theorem frenkel_capacity {N H k T : ℝ} (hN : 0 < N) :
    increasingOnPositive (fun I => frenkelExact N I H k T) ∧
      increasingOnPositive (fun I => frenkelDilute N I H k T) := by
  set q := weight (H/(2*k)) T
  have hq : 0 < q := exp_pos _
  constructor <;> apply increasing_of_deriv <;> intro I hI
  · have hd := root_deriv hN hI hq (hasDerivAt_id I) (hasDerivAt_const I q)
    obtain ⟨hn,_⟩ := root_properties hN hI hq
    obtain ⟨ha,hb⟩ := split_sites hn
    have h₁ := sub_pos.mpr ha.2
    have h₂ := sub_pos.mpr hb.2
    have hn' := hn.1
    refine ⟨_,hd,?_⟩
    simp only [mul_zero, zero_mul, zero_add, mul_one, id_eq]
    positivity
  · have hd := (((hasDerivAt_id I).const_mul N).sqrt (mul_pos hN hI).ne').mul_const q
    refine ⟨_,hd,?_⟩
    dsimp
    positivity

/-- Dilute pair count scales with the square root of capacity. -/
theorem frenkelDilute_scale (N I H k T : ℝ) {c : ℝ} (hc : 0 ≤ c) :
    frenkelDilute N (c*I) H k T = √c * frenkelDilute N I H k T := by
  simp only [frenkelDilute, mul_left_comm N c I, sqrt_mul hc, mul_assoc]

private theorem weight_at_zero {θ : ℝ} (hθ : 0 < θ) :
    Tendsto (weight θ) (𝓝[>] 0) (𝓝 0) := by
  have ht : Tendsto (fun T : ℝ => θ/T) (𝓝[>] 0) atTop := by
    simpa [div_eq_mul_inv] using tendsto_inv_nhdsGT_zero.const_mul_atTop hθ
  exact tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ht)

/-- The exact vacancy (m = 1) or pair (m = 2) count is asymptotic to its
dilute Arrhenius law. Both counts vanish on cooling to zero. -/
theorem schottky_low_temperature {m N H k : ℝ} (hm : 0 < m) (hN : 0 < N) (hH : 0 < H)
    (hk : 0 < k) :
    Tendsto (fun T => schottkyExact m N H k T / schottkyDilute m N H k T) (𝓝[>] 0) (𝓝 1) ∧
    Tendsto (schottkyExact m N H k) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (schottkyDilute m N H k) (𝓝[>] 0) (𝓝 0) := by
  let Q := weight (H/(m*k))
  have hw := weight_at_zero (div_pos hH (mul_pos hm hk))
  have hden : Tendsto (fun T => 1 + Q T) (𝓝[>] 0) (𝓝 1) := by
    simpa using hw.const_add 1
  have hd : Tendsto (schottkyDilute m N H k) (𝓝[>] 0) (𝓝 0) := by
    have h := hw.const_mul N
    rw [mul_zero] at h
    exact h
  have he := hd.div hden one_ne_zero
  rw [zero_div] at he
  refine ⟨?_, he, hd⟩
  apply (tendsto_congr' ?_).mpr (by simpa using hden.inv₀ one_ne_zero)
  filter_upwards with T
  change N*Q T/(1+Q T)/(N*Q T) = (1+Q T)⁻¹
  have hq : 0 < Q T := exp_pos _
  field_simp

/-- The equilibrium site fraction divided by its leading Boltzmann factor tends to one. -/
theorem schottky_site_fraction_dilute_limit {m N H k : ℝ} (hm : 0 < m) (hN : 0 < N)
    (hH : 0 < H) (hk : 0 < k) :
    Tendsto (fun T => (schottkyExact m N H k T / N) / exp (-H/(m*k*T))) (𝓝[>] 0) (𝓝 1) := by
  apply (tendsto_congr' ?_).mpr (schottky_low_temperature hm hN hH hk).1
  filter_upwards with T
  rw [div_div, schottkyDilute, weight, div_div, neg_div]

/-- The dilute approximation becomes exact in relative terms on cooling. -/
theorem frenkel_low_temperature {N I H k : ℝ} (hN : 0 < N) (hI : 0 < I) (hH : 0 < H)
    (hk : 0 < k) :
    Tendsto (fun T => frenkelExact N I H k T / frenkelDilute N I H k T) (𝓝[>] 0) (𝓝 1) ∧
    Tendsto (frenkelExact N I H k) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (frenkelDilute N I H k) (𝓝[>] 0) (𝓝 0) := by
  let Q := weight (H/(2*k))
  let s := √(N*I)
  have hs : 0 < s := sqrt_pos.2 (mul_pos hN hI)
  have hs2 : s^2 = N*I := sq_sqrt (mul_pos hN hI).le
  let D := fun q : ℝ => q*(N+I) + √(q^2*(N-I)^2 + 4*N*I)
  have hw : Tendsto Q (𝓝[>] 0) (𝓝 0) := weight_at_zero (div_pos hH (mul_pos zero_lt_two hk))
  have hd0 : D 0 = 2*s := by
    simp only [D, zero_mul, zero_pow (by decide : 2 ≠ 0), zero_add]
    rw [mul_assoc, sqrt_mul (by norm_num : (0:ℝ) ≤ 4)]
    rw [show (4 : ℝ) = 2^2 by norm_num, sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]
  have hD : Continuous D := by unfold D; fun_prop
  have hd : Tendsto (fun T => D (Q T)) (𝓝[>] 0) (𝓝 (2*s)) := hd0 ▸ hD.continuousAt.tendsto.comp hw
  have h₂ : 0 < 2*s := by positivity
  have hdil := hw.const_mul s
  rw [mul_zero] at hdil
  refine ⟨?_, ?_, hdil⟩
  · have hlim := (tendsto_const_nhds (x := 2*N*I)).div (hd.mul_const s) (mul_pos h₂ hs).ne'
    have hval : 2*N*I/(2*s*s) = 1 := (div_eq_iff (mul_pos h₂ hs).ne').2 (by linarith)
    rw [hval] at hlim
    apply (tendsto_congr' ?_).mpr hlim
    filter_upwards with T
    change 2*Q T*N*I/D (Q T)/(s*Q T) = 2*N*I/(D (Q T)*s)
    have hq : Q T ≠ 0 := (exp_pos _).ne'
    field_simp
  · have hnum := (((hw.const_mul 2).mul_const N).mul_const I)
    have he := hnum.div hd h₂.ne'
    simp only [mul_zero, zero_mul, zero_div] at he
    exact he

private theorem dilute_log_deriv {A θ : ℝ} (hA : 0 < A) (x : ℝ) :
    HasDerivAt (fun u : ℝ => log (A * weight θ (1/u))) (-θ) x := by
  have he : (fun u : ℝ => log (A * weight θ (1/u))) = fun u => log A + u*(-θ) := by
    funext u
    rw [weight, log_mul hA.ne' (exp_pos _).ne', log_exp, div_div_eq_mul_div]
    ring
  rw [he]
  simpa using ((hasDerivAt_id x).mul_const (-θ)).const_add (log A)

/-- Straight-line Arrhenius plots of the dilute neutral-pair counts, in x = 1/T. -/
theorem dilute_pair_arrhenius {N I H k : ℝ} (hN : 0 < N) (hI : 0 < I) (x : ℝ) :
    HasDerivAt (fun u : ℝ => log (schottkyDilute 2 N H k (1/u))) (-(H/(2*k))) x ∧
    HasDerivAt (fun u : ℝ => log (frenkelDilute N I H k (1/u))) (-(H/(2*k))) x :=
  ⟨dilute_log_deriv hN x, dilute_log_deriv (sqrt_pos.2 (mul_pos hN hI)) x⟩

private theorem inverse_temperature_weight_deriv (θ x : ℝ) :
    HasDerivAt (fun u : ℝ => weight θ (1/u)) (-θ * weight θ (1/x)) x := by
  have he (u : ℝ) : weight θ (1/u) = exp (u*(-θ)) := by
    rw [weight, div_div_eq_mul_div]
    congr 1
    ring
  simp only [he]
  exact (((hasDerivAt_id x).mul_const (-θ)).exp).congr_deriv (by simp [mul_comm])

/-- The occupied-site correction to the slope of the exact Schottky Arrhenius plot. -/
theorem schottkyExact_arrhenius {m N H k : ℝ} (hN : 0 < N) (x : ℝ) :
    let θ := H/(m*k)
    HasDerivAt (fun u : ℝ => log (schottkyExact m N H k (1/u)))
      (-θ / (1 + weight θ (1/x))) x := by
  let θ := H/(m*k)
  set q := weight θ (1/x)
  have hq : 0 < q := exp_pos _
  have hb : 0 < 1+q := by positivity
  have hw := inverse_temperature_weight_deriv θ x
  have hc := (hw.const_mul N).div (hw.const_add 1) hb.ne'
  apply (hc.log (div_pos (mul_pos hN hq) hb).ne').congr_deriv
  change ((N*(-θ*q)*(1+q) - N*q*(-θ*q))/(1+q)^2)/(N*q/(1+q)) = -θ/(1+q)
  field_simp
  ring

/-- The exact Frenkel slope has a finite-occupancy correction from both sublattices. -/
theorem frenkelExact_arrhenius {N I H k : ℝ} (hN : 0 < N) (hI : 0 < I) (x : ℝ) :
    let θ := H/(2*k)
    let q := weight θ (1/x)
    let n := frenkelExact N I H k (1/x)
    HasDerivAt (fun u : ℝ => log (frenkelExact N I H k (1/u)))
      (-θ*(2*n) / (2*n+q^2*((N-n)+(I-n)))) x := by
  let θ := H/(2*k)
  let q := weight θ (1/x)
  let n := frenkelRoot N I q
  have hq : 0 < q := exp_pos _
  obtain ⟨hn,hm⟩ := root_properties hN hI hq
  change n^2 = q^2*((N-n)*(I-n)) at hm
  obtain ⟨ha,hb⟩ := split_sites hn
  have hp : 0 < 2*n + q^2*((N-n)+(I-n)) :=
    add_pos (mul_pos zero_lt_two hn.1)
      (mul_pos (sq_pos_of_pos hq) (add_pos (sub_pos.mpr ha.2) (sub_pos.mpr hb.2)))
  have hc := root_deriv hN hI hq (hasDerivAt_const x I) (inverse_temperature_weight_deriv θ x)
  apply (hc.log hn.1.ne').congr_deriv
  change ((2*q*(-θ*q)*(N-n)*(I-n)+q^2*(N-n)*0)/(2*n+q^2*((N-n)+(I-n)))) / n = _
  change _ = -θ*(2*n)/(2*n+q^2*((N-n)+(I-n)))
  field_simp [hp.ne', show n ≠ 0 from hn.1.ne']
  linear_combination 2*θ*hm

end
end FormalChem.MaterialsAndSolidState.PointDefects
