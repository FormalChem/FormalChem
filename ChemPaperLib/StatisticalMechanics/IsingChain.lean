/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import ChemPaperLib.StatisticalMechanics.MicrocanonicalEnsemble

/-!
# Periodic one-dimensional Ising chain

The site number is `n+1` in `partition β J h n`. The distinguished first spin
closes the path. Each bond contributes the field energy of its left endpoint
exactly once. Temperatures are in units with Boltzmann's constant equal to one.

## ModelAssumptions

- **Premise structure**: `ModelAssumptions` (4 local fields — `β`, `J`, `h`, `positive`; no
  parent).
- **Physical idealizations**: A periodic chain has binary spins, nearest-neighbor coupling and a
  uniform field.
- **Validity regime**: The chain has `n + 1` sites with positive inverse temperature and
  dimensionless products `β * J` and `β * h`.
- **Failure modes**: At zero inverse temperature all weights are one and division by inverse
  temperature loses its physical meaning.
- **Regime-independent results**: Expanding the transfer trace counts closed paths independently
  of the signs of field and coupling.
-/

namespace ChemPaperLib.StatisticalMechanics.IsingChain

noncomputable section
open Filter Matrix
open scoped Topology

/-- Positive inverse temperature, nearest-neighbor coupling and external field. -/
structure ModelAssumptions where
  /-- Inverse temperature in units with Boltzmann constant one. -/
  β : ℝ
  /-- Nearest-neighbor interaction energy scale. -/
  J : ℝ
  /-- External field coupling. -/
  h : ℝ
  positive : 0 < β

theorem model_nonempty : Nonempty ModelAssumptions := ⟨⟨1, 0, 0, one_pos⟩⟩

/-- Spin value associated with each binary label. -/
def spin (i : Fin 2) : ℝ := if i = 0 then 1 else -1

/-- Each successive site independently takes either spin value. -/
def Sites : ℕ → Type
  | 0 => Unit
  | n+1 => Fin 2 × Sites n

instance sitesFintype : (n : ℕ) → Fintype (Sites n)
  | 0 => inferInstanceAs (Fintype Unit)
  | n+1 => @instFintypeProd _ _ inferInstance (sitesFintype n)

theorem configuration_count (n : ℕ) : Fintype.card (Sites n) = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih => change Fintype.card (Fin 2 × Sites n) = _; simp [ih, pow_succ, mul_comm]

/-- Bond energy including the field term of its left spin. -/
def bond (J h : ℝ) (i j : Fin 2) := -J * spin i * spin j - h * spin i

/-- Energy of a path with specified endpoints and n intervening spins. -/
def energy (J h : ℝ) : (n : ℕ) → Fin 2 → Sites n → Fin 2 → ℝ
  | 0, i, _, j => bond J h i j
  | n+1, i, s, j => bond J h i s.1 + energy J h n s.1 s.2 j

/-- Canonical sum over closed spin sequences of length `n + 1`. -/
def partition (β J h : ℝ) (n : ℕ) := ∑ i : Fin 2, ∑ s : Sites n,
  Real.exp (-β * energy J h n i s i)

/-- Group the canonical sum by the microcanonical energy fibers. -/
theorem partition_energy_shells (β J h : ℝ) (n : ℕ) :
    let H := fun s : Fin 2 × Sites n => energy J h n s.1 s.2 s.1
    partition β J h n = ∑ E ∈ Finset.univ.image H,
      ((MicrocanonicalEnsemble.energyShell Finset.univ H E).card : ℝ) * Real.exp (-β*E) := by
  classical
  intro H
  unfold partition
  rw [← Fintype.sum_prod_type (f := fun s : Fin 2 × Sites n => Real.exp (-β*H s))]
  symm
  simpa [MicrocanonicalEnsemble.energyShell, nsmul_eq_mul] using
    Finset.sum_fiberwise_of_maps_to' (s := Finset.univ) (t := Finset.univ.image H)
      (g := H) (fun i hi => Finset.mem_image_of_mem H hi) (fun E => Real.exp (-β*E))

/-- Transfer matrix of single-bond Boltzmann weights. -/
def transfer (β J h : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j => Real.exp (-β * bond J h i j)

theorem pinned_sum (β J h : ℝ) (n : ℕ) (i j : Fin 2) :
    (∑ s : Sites n, Real.exp (-β * energy J h n i s j)) = (transfer β J h ^ (n+1)) i j := by
  induction n generalizing i with
  | zero => change (∑ _ : Unit, _) = _; simp [energy, transfer]
  | succ n ih =>
    change (∑ s : Fin 2 × Sites n, _) = _
    rw [Fintype.sum_prod_type, pow_succ' _ (n+1), Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro k _
    rw [← ih, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s _
    simp [energy, mul_add, Real.exp_add, transfer]

theorem partition_trace (β J h : ℝ) (n : ℕ) :
    partition β J h n = (transfer β J h ^ (n+1)).trace := by
  exact Finset.sum_congr rfl fun i _ => pinned_sum β J h n i i

/-- Half the trace of the transfer matrix. -/
def center (β J h : ℝ) := Real.exp (β*J) * Real.cosh (β*h)
/-- Half the separation of the two transfer eigenvalues. -/
def radius (β J h : ℝ) := Real.sqrt (Real.exp (2*β*J) * Real.sinh (β*h)^2 + Real.exp (-2*β*J))
/-- Larger transfer eigenvalue. -/
def plus (β J h : ℝ) := center β J h + radius β J h
/-- Smaller transfer eigenvalue. -/
def minus (β J h : ℝ) := center β J h - radius β J h

theorem spectral_gap (β J h : ℝ) : |minus β J h| < plus β J h := by
  have hc : 0 < center β J h := mul_pos (Real.exp_pos _) (Real.cosh_pos _)
  have hr : 0 < radius β J h := by unfold radius; positivity
  unfold minus plus
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

private theorem entries (β J h : ℝ) :
    transfer β J h = !![Real.exp (β*J)*Real.exp (β*h), Real.exp (- (β*J))*Real.exp (β*h);
      Real.exp (- (β*J))*Real.exp (-(β*h)), Real.exp (β*J)*Real.exp (-(β*h))] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [transfer, bond, spin, ← Real.exp_add] <;> ring_nf

private theorem coefficients (β J h : ℝ) :
    (transfer β J h).trace = plus β J h + minus β J h ∧
    (transfer β J h).det = plus β J h * minus β J h := by
  have hs : 0 ≤ Real.exp (2*β*J) * Real.sinh (β*h)^2 + Real.exp (-2*β*J) := by positivity
  have hr := Real.sq_sqrt hs
  have he (x : ℝ) : Real.exp (2*x) = Real.exp x ^ 2 := by rw [two_mul, Real.exp_add, pow_two]
  have hp (x : ℝ) : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
  rw [show 2*β*J = 2*(β*J) by ring, show -2*β*J = 2*(-(β*J)) by ring, he, he] at hr
  rw [entries, Matrix.trace_fin_two, Matrix.det_fin_two]
  let a := Real.exp (β*J)
  let b := Real.exp (-(β*J))
  let u := Real.exp (β*h)
  let v := Real.exp (-(β*h))
  change a*u+a*v = _ ∧ (a*u)*(a*v)-(b*u)*(b*v) = _
  dsimp [a,b,u,v]
  constructor
  · unfold plus minus center
    rw [Real.cosh_eq]
    ring
  · unfold plus minus center radius
    rw [show 2*β*J = 2*(β*J) by ring, show -2*β*J = 2*(-(β*J)) by ring, he, he]
    linear_combination hr + (Real.exp (β*J)^2 - Real.exp (-(β*J))^2) * (hp (β*h)) -
      Real.exp (β*J)^2 * Real.cosh_sq_sub_sinh_sq (β*h)

private theorem trace_rec (A : Matrix (Fin 2) (Fin 2) ℝ) (n : ℕ) :
    (A^(n+2)).trace = A.trace * (A^(n+1)).trace - A.det * (A^n).trace := by
  rw [pow_succ, pow_succ]
  simp [Matrix.trace_fin_two, Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  ring

theorem trace_powers (β J h : ℝ) (n : ℕ) :
    (transfer β J h ^ n).trace = plus β J h ^ n + minus β J h ^ n := by
  obtain ⟨ht, hd⟩ := coefficients β J h
  induction n using Nat.twoStepInduction with
  | zero => simp; norm_num
  | one => simpa using ht
  | more n a b => rw [trace_rec, ht, hd, a, b]; ring

theorem partition_eigenvalues (β J h : ℝ) (n : ℕ) :
    partition β J h n = plus β J h ^ (n+1) + minus β J h ^ (n+1) :=
  (partition_trace ..).trans (trace_powers ..)


theorem characteristic_roots (β J h x : ℝ) :
    (transfer β J h).charpoly.IsRoot x ↔ x = plus β J h ∨ x = minus β J h := by
  obtain ⟨ht, hd⟩ := coefficients β J h
  simp only [Polynomial.IsRoot, Matrix.charpoly_fin_two, Polynomial.eval_add,
    Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_C, ht, hd]
  rw [show x^2 - (plus β J h + minus β J h)*x + plus β J h * minus β J h =
    (x-plus β J h)*(x-minus β J h) by ring, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- Free energy per site from the larger transfer eigenvalue. -/
def freeEnergy (β J h : ℝ) := -β⁻¹ * Real.log (plus β J h)

theorem free_energy_limit (m : ModelAssumptions) :
    Tendsto (fun n : ℕ => -m.β⁻¹ * (Real.log (partition m.β m.J m.h n) / (n+1))) atTop
      (𝓝 (freeEnergy m.β m.J m.h)) := by
  let p := plus m.β m.J m.h
  let q := minus m.β m.J m.h / p
  have hg := spectral_gap m.β m.J m.h
  have hp : 0 < p := (abs_nonneg _).trans_lt hg
  have hq : |q| < 1 := by
    dsimp [q]; rw [abs_div, abs_of_pos hp, div_lt_one hp]; exact hg
  have hz := tendsto_pow_atTop_nhds_zero_of_abs_lt_one hq
  have hz' : Tendsto (fun n : ℕ => 1 + q^(n+1)) atTop (𝓝 1) := by
    simpa [pow_succ] using tendsto_const_nhds (x := (1:ℝ)) |>.add (hz.mul_const q)
  have hl := (Real.continuousAt_log (by norm_num : (1:ℝ) ≠ 0)).tendsto.comp hz'
  have hi := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hh := (tendsto_const_nhds (x := Real.log p)).add (hl.mul hi)
  apply Tendsto.const_mul
  apply (show Tendsto _ _ (𝓝 (Real.log p)) from by simpa using hh).congr'
  filter_upwards [hz'.eventually (lt_mem_nhds (by norm_num : (0:ℝ) < 1))] with n hn
  have he : partition m.β m.J m.h n = p^(n+1)*(1+q^(n+1)) := by
    rw [partition_eigenvalues]; dsimp [q]; rw [div_pow]; field_simp [hp.ne']; ring
  rw [he, Real.log_mul (pow_pos hp _).ne' hn.ne', Real.log_pow]
  push_cast
  field_simp

private def symPower (a b : ℝ) (n : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j => ((a+b)^n + (if i=j then 1 else -1)*(a-b)^n)/2

private theorem zero_powers (β J : ℝ) (n : ℕ) :
    transfer β J 0 ^ n = symPower (Real.exp (β*J)) (Real.exp (-(β*J))) n := by
  induction n with
  | zero =>
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [symPower, Matrix.one_apply]
  | succ n ih =>
    rw [pow_succ, ih, entries]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, symPower, pow_succ, Matrix.of_apply] <;> ring

/-- Two arcs of lengths r and k join the marked spins. Their pinned partition
sums give the numerator and denominator of the periodic Gibbs expectation. -/
def correlation (β J : ℝ) (r k : ℕ) :=
  let A := transfer β J 0
  (∑ i : Fin 2, ∑ j : Fin 2, spin i * spin j * (A^r) i j * (A^k) j i) /
    (A^(r+k)).trace

theorem correlation_configuration_sum (β J : ℝ) (r k : ℕ) :
    correlation β J (r+1) (k+1) =
      (∑ i : Fin 2, ∑ j : Fin 2, spin i * spin j *
        (∑ s : Sites r, Real.exp (-β * energy J 0 r i s j)) *
        (∑ s : Sites k, Real.exp (-β * energy J 0 k j s i))) /
          partition β J 0 (r+1+k) := by
  simp only [correlation, pinned_sum, partition_trace, Nat.add_assoc]

theorem finite_correlation (β J : ℝ) (r k : ℕ) :
    correlation β J r k = (Real.tanh (β*J)^r + Real.tanh (β*J)^k) /
      (1+Real.tanh (β*J)^(r+k)) := by
  let a := Real.exp (β*J)
  let b := Real.exp (-(β*J))
  have hp : a+b ≠ 0 := (add_pos (Real.exp_pos _) (Real.exp_pos _)).ne'
  unfold correlation
  simp only [zero_powers, Matrix.trace_fin_two, Fin.sum_univ_two, symPower, spin]
  norm_num only [ite_eq_left, ite_eq_right, Fin.zero_ne_one, Fin.zero_ne_one.symm]
  rw [Real.tanh_eq]
  simp only [← show a = Real.exp (β*J) from rfl, ← show b = Real.exp (-(β*J)) from rfl]
  rw [pow_add, pow_add, pow_add]
  simp only [div_pow]
  generalize (a-b)^r = u
  generalize (a-b)^k = v
  have hx := pow_ne_zero r hp
  have hy := pow_ne_zero k hp
  generalize (a+b)^r = x at *
  generalize (a+b)^k = y at *
  field_simp
  ring_nf


theorem bulk_correlation (β J : ℝ) (r : ℕ) :
    Tendsto (correlation β J r) atTop (𝓝 (Real.tanh (β*J)^r)) := by
  let t := Real.tanh (β*J)
  have hz := tendsto_pow_atTop_nhds_zero_of_abs_lt_one (Real.abs_tanh_lt_one (β*J))
  change Tendsto (fun k => correlation β J r k) _ _
  simp_rw [finite_correlation, pow_add]
  simpa [Pi.div_def, t] using ((tendsto_const_nhds (x := t^r)).add hz).div
    ((tendsto_const_nhds (x := (1:ℝ))).add (hz.const_mul (t^r))) (by simp)

theorem correlation_decay (β J : ℝ) :
    Tendsto (fun r : ℕ => Real.tanh (β*J)^r) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_abs_lt_one (Real.abs_tanh_lt_one _)

theorem correlation_length (β J : ℝ) (ht : Real.tanh (β * J) ≠ 0) :
    ∃ ξ : ℝ, 0 < ξ ∧ ∀ r : ℕ, |Real.tanh (β*J)^r| = Real.exp (-(r:ℝ)/ξ) := by
  let t := |Real.tanh (β*J)|
  have ht' : 0 < t := abs_pos.mpr ht
  have hl : Real.log t < 0 := Real.log_neg ht' (Real.abs_tanh_lt_one _)
  refine ⟨-(Real.log t)⁻¹, neg_pos.mpr (inv_lt_zero.mpr hl), fun r => ?_⟩
  rw [abs_pow, show -(r:ℝ) / -(Real.log t)⁻¹ = (r:ℝ)*Real.log t by simp, Real.exp_nat_mul,
    Real.exp_log ht']

private theorem analytic_plus {b j h : ℝ → ℝ} {x : ℝ}
    (hb : AnalyticAt ℝ b x) (hj : AnalyticAt ℝ j x) (hh : AnalyticAt ℝ h x) :
    AnalyticAt ℝ (fun y => plus (b y) (j y) (h y)) x := by
  let D := fun y => Real.exp (2*b y*j y)*Real.sinh (b y*h y)^2+Real.exp (-2*b y*j y)
  have hd (y) : 0 < D y := by dsimp [D]; positivity
  have ha : AnalyticAt ℝ D x := by
    dsimp [D]
    exact (((analyticAt_const.mul hb).mul hj).rexp'.mul
      ((Real.analyticAt_sinh.comp (hb.mul hh)).pow 2)).add
      (((analyticAt_const.mul hb).mul hj).rexp')
  have hs (y) : Real.sqrt (D y) = Real.exp (Real.log (D y)/2) := by
    rw [Real.exp_half, Real.exp_log (hd y)]
  change AnalyticAt ℝ (fun y => Real.exp (b y*j y)*Real.cosh (b y*h y)+Real.sqrt (D y)) x
  simp_rw [hs]
  exact ((hb.mul hj).rexp'.mul (Real.analyticAt_cosh.comp (hb.mul hh))).add
    (((ha.log (hd x)).div analyticAt_const (by norm_num)).rexp')

theorem free_energy_analytic {b j h : ℝ → ℝ} {x : ℝ} (hb : AnalyticAt ℝ b x)
    (hj : AnalyticAt ℝ j x) (hh : AnalyticAt ℝ h x) (hpos : 0 < b x) :
    AnalyticAt ℝ (fun y => freeEnergy (b y) (j y) (h y)) x :=
  (hb.inv hpos.ne').neg.mul ((analytic_plus hb hj hh).log
    ((abs_nonneg _).trans_lt (spectral_gap _ _ _)))

theorem zero_field_temperature_analytic (J T : ℝ) (hT : 0 < T) :
    AnalyticAt ℝ (fun t => freeEnergy t⁻¹ J 0) T :=
  free_energy_analytic (analyticAt_id.inv hT.ne') analyticAt_const analyticAt_const (inv_pos.mpr hT)

theorem spontaneous_magnetization (β J : ℝ) (hb : 0 < β) :
    Tendsto (fun h => -deriv (freeEnergy β J) h) (𝓝[>] 0) (𝓝 0) := by
  have ha (x : ℝ) : AnalyticAt ℝ (freeEnergy β J) x :=
    free_energy_analytic analyticAt_const analyticAt_const analyticAt_id hb
  have he : (fun x => freeEnergy β J (-x)) = freeEnergy β J := by
    funext x
    simp [freeEnergy, plus, center, radius]
  have hz := deriv_comp_neg (freeEnergy β J) 0
  rw [he, neg_zero] at hz
  have hd : deriv (freeEnergy β J) 0 = 0 := by linarith
  simpa [Pi.neg_def, hd] using
      ((ha 0).deriv.continuousAt.neg.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)))

end
end ChemPaperLib.StatisticalMechanics.IsingChain
