import Mathlib.Analysis.Calculus.LineDeriv.Basic
import FormalChem.SurfaceAndCatalysis.LangmuirHinshelwood
import Chemlib.SurfaceAndCatalysis.EleyRideal

/-!
# Campbell's degree of rate control

The independent kinetic coordinate is the forward constant of each step. At fixed
equilibrium ratio the reverse constant is its forward constant divided by that ratio.
A unit displacement in a logarithmic coordinate therefore changes the forward and reverse
rate constants by the same factor. All logarithmic sensitivity statements below
concern positive turnover, away from equilibrium.

Reference: C. T. Campbell, Topics in Catalysis 1 (1994), 353–366.
-/

namespace FormalChem.Kinetics.SurfaceCatalysis

noncomputable section

open Filter Topology
open Chemlib.SurfaceAndCatalysis FormalChem.SurfaceAndCatalysis

variable {ι : Type*} [DecidableEq ι]

/-- Vary just transition state `i` by a logarithmic increment `s`. -/
def logStep (k : ι → ℝ) (i : ι) (s : ℝ) : ι → ℝ :=
  Function.update k i (Real.exp s * k i)

/-- The Campbell coefficient of a reduced steady-state rate at fixed equilibrium ratios. -/
def degree (r : (ι → ℝ) → ℝ) (k : ι → ℝ) (i : ι) : ℝ :=
  deriv (fun s => Real.log (r (logStep k i s))) 0

/-- The same coordinate perturbation acts on the reverse constants at fixed ratios. -/
theorem logStep_reverse (k K : ι → ℝ) (i : ι) (s : ℝ) :
    (fun j => logStep k i s j / K j) = logStep (fun j => k j / K j) i s := by
  funext j
  by_cases h : j = i
  · subst j
    simp [logStep, mul_div_assoc]
  · simp [logStep, Function.update_of_ne h]

theorem logStep_ratio (a b : ι → ℝ) (i j : ι) (s : ℝ) :
    logStep a i s j / logStep b i s j = a j / b j := by
  by_cases h : j = i
  · subst j
    simpa only [logStep, Function.update_self] using mul_div_mul_left (a i) (b i) (Real.exp_ne_zero s)
  · simp [logStep, Function.update_of_ne h]

private theorem logStep_zero (k : ι → ℝ) (i : ι) : logStep k i 0 = k := by
  simp [logStep]

private theorem logStep_derivative (k : ι → ℝ) (i : ι) :
    HasDerivAt (logStep k i) (Pi.single i (k i)) 0 := by
  apply hasDerivAt_pi.mpr
  intro j
  by_cases h : j = i
  · subst j
    simpa [logStep] using (Real.hasDerivAt_exp 0).mul_const (k i)
  · simpa [logStep, Function.update_of_ne h, Pi.single_eq_of_ne h] using
      hasDerivAt_const (0 : ℝ) (k j)

variable [Fintype ι]

variable {r : (ι → ℝ) → ℝ} {k : ι → ℝ} {D : (ι → ℝ) →L[ℝ] ℝ}

/-- Chain rule for the logarithmic perturbation. -/
theorem logRate_hasDerivAt (hr : HasFDerivAt r D k) (hp : 0 < r k) (i : ι) :
    HasDerivAt (fun s => Real.log (r (logStep k i s))) (D (Pi.single i (k i)) / r k) 0 := by
  have h := hr.comp_hasDerivAt_of_eq 0 (logStep_derivative k i) (logStep_zero k i).symm
  simpa [Function.comp_def, logStep_zero] using h.log (by simpa [Function.comp_def, logStep_zero] using hp.ne')

/-- For a rate expressed directly in forward and reverse constants, the coefficient
is the normalized differential in the direction that scales both constants together. -/
theorem degree_fixed_equilibrium (rate : ((ι → ℝ) × (ι → ℝ)) → ℝ) (K : ι → ℝ)
    (L : ((ι → ℝ) × (ι → ℝ)) →L[ℝ] ℝ)
    (hr : HasFDerivAt rate L (k, fun j => k j / K j))
    (hp : 0 < rate (k, fun j => k j / K j)) (i : ι) :
    degree (fun q => rate (q, fun j => q j / K j)) k i =
      L (Pi.single i (k i), Pi.single i (k i / K i)) / rate (k, fun j => k j / K j) := by
  let b := fun j => k j / K j
  have path := (logStep_derivative k i).prodMk (logStep_derivative b i)
  have h := hr.comp_hasDerivAt_of_eq 0 path (by simp [logStep_zero, b])
  have hl := h.log (by simpa [Function.comp_def, logStep_zero, b] using hp.ne')
  simpa only [degree, logStep_reverse, Function.comp_def, logStep_zero, b] using hl.deriv

/-- Normalized partial derivative with respect to the ordinary forward rate constant. -/
theorem degree_eq_partial (hr : HasFDerivAt r D k) (hp : 0 < r k) (i : ι) :
    degree r k i = k i * D (Pi.single i 1) / r k := by
  rw [degree, (logRate_hasDerivAt hr hp i).deriv]
  have he : Pi.single i (k i) = k i • (Pi.single i 1 : ι → ℝ) := by
    ext j
    by_cases h : j = i <;> simp [Pi.single_eq_of_ne, *]
  rw [he, map_smul, smul_eq_mul]

omit [DecidableEq ι] in
/-- Euler's identity along the positive scaling ray through the operating point. -/
theorem euler_rate (hr : HasFDerivAt r D k)
    (hom : ∀ t : ℝ, 0 < t → r (t • k) = t * r k) : D k = r k := by
  have h := hr.apply_self_eq_smul_of_eventuallyEq (hasDerivAt_id (1 : ℝ))
    (show (fun t => r (t • k)) =ᶠ[𝓝 (1 : ℝ)] fun t => id t • r k by
      filter_upwards [lt_mem_nhds (by norm_num : (0 : ℝ) < 1)] with t ht using hom t ht)
  simpa using h

theorem campbell_summation (hr : HasFDerivAt r D k) (hp : 0 < r k)
    (hom : ∀ t : ℝ, 0 < t → r (t • k) = t * r k) : ∑ i, degree r k i = 1 := by
  simp_rw [degree, (logRate_hasDerivAt hr hp _).deriv]
  have hs : ∑ i, Pi.single i (k i) = k := by
    ext j
    rw [Finset.sum_apply, Fintype.sum_pi_single]
  rw [← Finset.sum_div, ← map_sum, hs, euler_rate hr hom, div_self hp.ne']

/-- Under Campbell summation, zero sensitivity of all other steps is both
necessary and sufficient for the full single-RDS pattern. -/
theorem single_rds_iff (hr : HasFDerivAt r D k) (hp : 0 < r k)
    (hom : ∀ t : ℝ, 0 < t → r (t • k) = t * r k) (i : ι) :
    (∀ j, degree r k j = if j = i then 1 else 0) ↔ ∀ j, j ≠ i → degree r k j = 0 := by
  constructor
  · intro h j hj
    simpa [hj] using h j
  · intro h j
    by_cases hj : j = i
    · subst j
      simpa [Fintype.sum_eq_single i h] using campbell_summation hr hp hom
    · simp [hj, h j hj]

/-- Series turnover for a fixed thermodynamic driving difference and positive
resistance weights: the resistance of step `i` is `w i / k i`. -/
def seriesRate (drive : ℝ) (w k : ι → ℝ) : ℝ := drive / ∑ i, w i / k i

omit [DecidableEq ι] in
theorem seriesRate_homogeneous (drive : ℝ) (w k : ι → ℝ) (t : ℝ) :
    seriesRate drive w (t • k) = t * seriesRate drive w k := by
  simp only [seriesRate, Pi.smul_apply, smul_eq_mul, div_mul_eq_div_div_swap,
    ← Finset.sum_div, div_div_eq_mul_div, mul_div_assoc]
  ring

omit [DecidableEq ι] in
private theorem total_pos [Nonempty ι] {w k : ι → ℝ} (hw : ∀ i, 0 < w i) (hk : ∀ i, 0 < k i) :
    0 < ∑ i, w i / k i := Finset.sum_pos (fun i _ => div_pos (hw i) (hk i)) Finset.univ_nonempty

/-- For a reversible chain, equilibrium weights `b` obey detailed balance and
concentrations are `b n * u n`. Eliminating the internal activities `u` from the
common mass-action current gives exactly the series law at fixed endpoint activities. -/
theorem seriesRate_of_steady_flux {m : ℕ} [Nonempty (Fin m)] (b u : ℕ → ℝ)
    (K k : Fin m → ℝ) (J : ℝ) (hb : ∀ n, 0 < b n) (hK : ∀ i, 0 < K i)
    (hk : ∀ i, 0 < k i) (heq : ∀ i : Fin m, b (i.val + 1) = K i * b i.val)
    (hflux : ∀ i : Fin m, J = k i * (b i.val * u i.val) -
      (k i / K i) * (b (i.val + 1) * u (i.val + 1))) :
    J = seriesRate (u 0 - u m) (fun i : Fin m => (b i.val)⁻¹) k := by
  have step (i : Fin m) : J * ((b i.val)⁻¹ / k i) = u i.val - u (i.val + 1) := by
    rw [hflux i, heq i]
    field_simp [(hK i).ne', (hk i).ne', (hb i.val).ne']
  apply (eq_div_iff (total_pos (fun i : Fin m => inv_pos.mpr (hb i.val)) hk).ne').2
  rw [Finset.mul_sum]
  simp_rw [step]
  exact (Fin.sum_univ_eq_sum_range (fun n => u n - u (n + 1)) m).trans (Finset.sum_range_sub' u m)

private theorem total_update (w k : ι → ℝ) (i : ι) (x : ℝ) :
    (∑ j, w j / Function.update k i x j) =
      (∑ j ∈ Finset.univ.erase i, w j / k j) + w i / x := by
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), Function.update_self]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

variable {drive : ℝ} {w : ι → ℝ}

/-- Differentiating the series current under one paired barrier perturbation gives
that step's share of the total resistance. -/
theorem series_degree (hd : 0 < drive) (hw : ∀ i, 0 < w i) (hk : ∀ i, 0 < k i) (i : ι) :
    degree (seriesRate drive w) k i = (w i / k i) / (∑ j, w j / k j) := by
  let C := ∑ j ∈ Finset.univ.erase i, w j / k j
  let R := w i / k i
  have hs : C + R = ∑ j, w j / k j := Finset.sum_erase_add _ _ (Finset.mem_univ i)
  have hC : C + R ≠ 0 := by
    let _ := Nonempty.intro i
    exact hs ▸ (total_pos hw hk).ne'
  have form (s : ℝ) : seriesRate drive w (logStep k i s) = drive / (C + R / Real.exp s) := by
    rw [seriesRate, logStep, total_update, div_mul_eq_div_div_swap]
  have den : HasDerivAt (fun s => C + R / Real.exp s) (-R) 0 := by
    simpa using (((hasDerivAt_const (0 : ℝ) R).div (Real.hasDerivAt_exp 0)
      (Real.exp_ne_zero 0)).const_add C)
  have hv := (hasDerivAt_const (0 : ℝ) drive).div den (by simpa using hC)
  have hl := hv.log (by simpa using div_ne_zero hd.ne' hC)
  simp_rw [degree, form]
  simp only [Pi.div_apply] at hl
  rw [hl.deriv, ← hs]
  change _ = R / (C + R)
  simp only [Real.exp_zero, div_one]
  field_simp [hC, hd.ne']
  ring

/-- A family of steady states can redistribute its intermediate activities during a
barrier perturbation. A common current, detailed balance and a fixed endpoint
driving difference suffice for the resistance-share formula. -/
theorem reversible_chain_degree {m : ℕ} (b : ℕ → ℝ) (K k : Fin m → ℝ)
    (J : (Fin m → ℝ) → ℝ) (u : (Fin m → ℝ) → ℕ → ℝ)
    (hb : ∀ n, 0 < b n) (hK : ∀ i, 0 < K i) (hk : ∀ i, 0 < k i)
    (heq : ∀ i : Fin m, b (i.val + 1) = K i * b i.val) (hd : 0 < drive)
    (hend : ∀ q, (∀ i, 0 < q i) → u q 0 - u q m = drive)
    (hflux : ∀ q, (∀ i, 0 < q i) → ∀ i : Fin m, J q = q i * (b i.val * u q i.val) -
      (q i / K i) * (b (i.val + 1) * u q (i.val + 1))) (i : Fin m) :
    degree J k i = ((b i.val)⁻¹ / k i) / ∑ j, (b j.val)⁻¹ / k j := by
  let _ := Nonempty.intro i
  have rate_eq (s : ℝ) :
      J (logStep k i s) = seriesRate drive (fun j => (b j.val)⁻¹) (logStep k i s) := by
    have hq (j : Fin m) : 0 < logStep k i s j := by
      by_cases hj : j = i
      · subst j
        simpa [logStep] using mul_pos (Real.exp_pos s) (hk i)
      · simpa [logStep, Function.update_of_ne hj] using hk j
    rw [← hend _ hq]
    exact seriesRate_of_steady_flux b _ K _ _ hb hK hq heq (hflux _ hq)
  change deriv _ 0 = _
  simp_rw [rate_eq]
  exact series_degree hd (fun j : Fin m => inv_pos.mpr (hb j.val)) hk i

theorem series_degree_mem_Icc (hd : 0 < drive) (hw : ∀ i, 0 < w i)
    (hk : ∀ i, 0 < k i) (i : ι) : degree (seriesRate drive w) k i ∈ Set.Icc 0 1 := by
  let _ := Nonempty.intro i
  rw [series_degree hd hw hk]
  exact ⟨(div_pos (div_pos (hw i) (hk i)) (total_pos hw hk)).le,
    (div_le_one (total_pos hw hk)).2
      (Finset.single_le_sum (fun j _ => (div_pos (hw j) (hk j)).le) (Finset.mem_univ i))⟩

theorem series_summation [Nonempty ι] (hd : 0 < drive) (hw : ∀ i, 0 < w i)
    (hk : ∀ i, 0 < k i) : ∑ i, degree (seriesRate drive w) k i = 1 := by
  have hr : DifferentiableAt ℝ (seriesRate drive w) k := by
    unfold seriesRate
    fun_prop (disch := first | exact (hk _).ne' | exact (total_pos hw hk).ne')
  exact campbell_summation hr.hasFDerivAt (div_pos hd (total_pos hw hk))
    (fun t _ => seriesRate_homogeneous drive w k t)

/-- As one forward constant approaches zero from above (with its reverse constant
scaled at fixed equilibrium ratio), its control tends to one and every other
coefficient tends to zero. -/
theorem series_slow_step_limit (hd : 0 < drive) (hw : ∀ i, 0 < w i)
    (hk : ∀ i, 0 < k i) (i j : ι) :
    Tendsto (fun x => degree (seriesRate drive w) (Function.update k i x) j)
      (𝓝[>] 0) (𝓝 (if j = i then 1 else 0)) := by
  let C := ∑ l ∈ Finset.univ.erase i, w l / k l
  have pos {x : ℝ} (hx : 0 < x) (l : ι) : 0 < Function.update k i x l := by
    by_cases hl : l = i <;> simp [Function.update, hl, hx, hk]
  have den : C * 0 + w i ≠ 0 := by simpa using (hw i).ne'
  by_cases hj : j = i
  · subst j
    have hc : ContinuousAt (fun x : ℝ => w i / (C * x + w i)) 0 := by fun_prop (disch := exact den)
    apply (show Tendsto (fun x : ℝ => w i / (C * x + w i)) (𝓝[>] 0) (𝓝 (if i = i then 1 else 0)) by
      simpa [(hw i).ne'] using (hc.continuousWithinAt (s := Set.Ioi 0)).tendsto).congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx' : 0 < x := hx
    rw [series_degree hd hw (pos hx'), total_update, Function.update_self]
    change w i / (C * x + w i) = w i / x / (C + w i / x)
    conv_rhs => rw [← mul_div_mul_right _ _ hx'.ne', add_mul, div_mul_cancel₀ _ hx'.ne']
  · have hc : ContinuousAt (fun x : ℝ => (w j / k j) * x / (C * x + w i)) 0 := by
      fun_prop (disch := exact den)
    apply (show Tendsto (fun x : ℝ => (w j / k j) * x / (C * x + w i)) (𝓝[>] 0)
        (𝓝 (if j = i then 1 else 0)) by
      simpa [hj] using (hc.continuousWithinAt (s := Set.Ioi 0)).tendsto).congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx' : 0 < x := hx
    rw [series_degree hd hw (pos hx'), total_update, Function.update_of_ne hj]
    change (w j / k j) * x / (C * x + w i) = (w j / k j) / (C + w i / x)
    conv_rhs => rw [← mul_div_mul_right _ _ hx'.ne', add_mul, div_mul_cancel₀ _ hx'.ne']

private theorem linear_step_degree (i j : ι) {A : ℝ} (ha : 0 < A) (hk : 0 < k i) :
    degree (fun x => x i * A) k j = if j = i then 1 else 0 := by
  have hd := (hasFDerivAt_apply (𝕜 := ℝ) i k).mul_const A
  rw [degree_eq_partial hd (mul_pos hk ha)]
  by_cases hj : j = i
  · subst j
    simp [hk.ne', ha.ne']
  · simp [hj]

/-- In the quasi-equilibrated LH model only the bimolecular surface step controls
turnover. Adsorption barrier changes at fixed adsorption ratios leave coverages fixed. -/
theorem langmuirHinshelwood_rds (i j : ι) {KA KB pA pB : ℝ} (hk : 0 < k i)
    (ha : 0 < KA) (hb : 0 < KB) (hx : 0 < pA) (hy : 0 < pB) :
    degree (fun x => LangmuirHinshelwood.rate (x i) KA KB pA pB) k j =
      if j = i then 1 else 0 := by
  simpa only [LangmuirHinshelwood.rate, ← mul_assoc] using linear_step_degree i j
    (mul_pos (CompetitiveLangmuir.coverage1_pos ha hb hx hy)
      (CompetitiveLangmuir.coverage2_pos ha hb hx hy)) hk

/-- In the quasi-equilibrated ER model only the direct-impact step controls turnover. -/
theorem eleyRideal_rds (i j : ι) {KA pA pB : ℝ} (hk : 0 < k i)
    (ha : 0 < KA) (hx : 0 < pA) (hy : 0 < pB) :
    degree (fun x => EleyRideal.rate (x i) KA pA pB) k j =
      if j = i then 1 else 0 := by
  simpa only [EleyRideal.rate, ← mul_assoc] using linear_step_degree i j
    (mul_pos (LangmuirIsotherm.coverage_pos ha hx) hy) hk

end
end FormalChem.Kinetics.SurfaceCatalysis
