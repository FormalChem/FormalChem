import Chemlib.Foundations.Premises
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Constant-field electrodiffusion and the Goldman–Hodgkin–Katz voltage

The membrane coordinate runs from inside (0) to outside (1), in units of thickness.
With inside-minus-outside voltage V, the potential is φ(x) = φ(out) + V(1 − x).
In thermal voltage units T = RT_phys/F, the dimensionless outward field for valence z
is k = zV/T. Absorbing thickness and partitioning into permeability P gives the steady
Nernst–Planck law J = P(kc − c'). The integrating factor exp(−kx) determines the
boundary flux. At zero field the same ODE directly gives Fick's law.

The finite species set lists the permeant ions. A species of zero permeability adds
zero to both sums and carries zero current. Positive concentrations and at least one
permeant species give a unique reversal voltage. Its bounds are strict exactly when
the permeant Nernst potentials are not all equal. Increasing one permeability raises,
preserves, or lowers the voltage according to that ion's Nernst potential relative to
the initial voltage. Donnan equilibrium here denotes the permeant-ion condition of
individual electrochemical balance. Bulk charge balance and fixed-charge inventories
would be additional inputs to a full Donnan partition problem. Opposing ionic fluxes
can give zero net current without individual balance.

Reference: T. F. Weiss, Cellular Biophysics, vol. 1, ch. 5 (1996).
-/

namespace FormalChem.Biochemistry.MembranePotentialGHK

noncomputable section
open Set
open scoped BigOperators

/-- Interior-to-exterior molar flux under an affine potential on the unit slab. -/
def SteadyFlux (c : ℝ → ℝ) (P k J : ℝ) : Prop :=
  ∀ x ∈ Icc (0 : ℝ) 1, ∃ slope, HasDerivAt c slope x ∧ J = P * (k * c x - slope)

private theorem constant_on_slab {f : ℝ → ℝ}
    (h : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt f 0 x) :
    ∀ x ∈ Icc (0 : ℝ) 1, f x = f 0 :=
  constant_of_has_deriv_right_zero (fun x hx => (h x hx).continuousAt.continuousWithinAt)
    (fun x hx => (h x (mem_Icc_of_Ico hx)).hasDerivWithinAt)

/-- Integrating factor identity at every point of the membrane. -/
theorem integratingFactor_profile {c : ℝ → ℝ} {P k J : ℝ} (h : SteadyFlux c P k J)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    Real.exp (-k * x) * (P * k * c x - J) = P * k * c 0 - J := by
  have hd (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (fun t => Real.exp (-k * t) * (P * k * c t - J)) 0 y := by
    obtain ⟨s, hs, hJ⟩ := h y hy
    have he := (((hasDerivAt_id' y).const_mul (-k)).exp)
    apply (he.mul ((hs.const_mul (P * k)).sub_const J)).congr_deriv
    simp only [mul_one]
    rw [hJ]
    ring
  simpa using constant_on_slab hd x hx

/-- Fick's law at zero voltage, including an impermeable membrane. -/
theorem zeroField_flux {c : ℝ → ℝ} {P J : ℝ} (h : SteadyFlux c P 0 J) :
    J = P * (c 0 - c 1) := by
  have hd (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (fun y => P * c y + J * y) 0 x := by
    obtain ⟨s, hs, hJ⟩ := h x hx
    apply ((hs.const_mul P).add ((hasDerivAt_id' x).const_mul J)).congr_deriv
    simp at hJ ⊢
    linarith
  have he := constant_on_slab hd 1 (by constructor <;> norm_num)
  linarith

/-- Dimensionless GHK field factor with its zero-field value. -/
def fieldFactor (k : ℝ) : ℝ := if k = 0 then 1 else k / (1 - Real.exp (-k))

def goldmanFlux (P k inside outside : ℝ) : ℝ :=
  P * fieldFactor k * (inside - outside * Real.exp (-k))

private theorem denom_ne {k : ℝ} (hk : k ≠ 0) : 1 - Real.exp (-k) ≠ 0 := by
  intro he
  exact hk (neg_eq_zero.mp ((Real.exp_eq_one_iff _).mp (by linarith)))

/-- The single-ion GHK particle flux is forced by the steady differential law. -/
theorem steadyFlux_eq_goldman {c : ℝ → ℝ} {P k J : ℝ} (h : SteadyFlux c P k J) :
    J = goldmanFlux P k (c 0) (c 1) := by
  by_cases hk : k = 0
  · subst k
    simpa [goldmanFlux, fieldFactor] using zeroField_flux h
  have he := integratingFactor_profile h (x := 1) (by constructor <;> norm_num)
  simp only [mul_one] at he
  simp only [goldmanFlux, fieldFactor, ite_eq_right hk]
  field_simp [denom_ne hk]
  linarith only [he]

/-- Nernst–Planck diffusion and electric drift in the potential φ, with both
spatial derivatives measured in the outward coordinate. -/
def NernstPlanck (c φ : ℝ → ℝ) (P z T J : ℝ) : Prop :=
  ∀ x ∈ Icc (0 : ℝ) 1, ∃ dc dφ, HasDerivAt c dc x ∧ HasDerivAt φ dφ x ∧
    J = -P * (dc + z * c x * dφ / T)

def affinePotential (outside V : ℝ) : ℝ → ℝ := fun x => outside + V * (1 - x)

private theorem affine_derivative (outside V x : ℝ) :
    HasDerivAt (affinePotential outside V) (-V) x := by
  change HasDerivAt (fun t => outside + V * (1 - t)) (-V) x
  simpa using (((hasDerivAt_id' x).const_sub 1).const_mul V).const_add outside

private theorem affine_steadyFlux {c : ℝ → ℝ} {outside P z T V J : ℝ}
    (h : NernstPlanck c (affinePotential outside V) P z T J) :
    SteadyFlux c P (z * V / T) J := by
  intro x hx
  obtain ⟨dc, dφ, hc, hφ, hJ⟩ := h x hx
  rw [hφ.unique (affine_derivative outside V x)] at hJ
  exact ⟨dc, hc, hJ.trans (by ring)⟩

/-- An affine electrical potential in the Nernst–Planck law gives the GHK current
density, with charge per mole zF and inside-minus-outside voltage V. -/
theorem singleIon_current {c : ℝ → ℝ} {outside P z F V T J : ℝ}
    (h : NernstPlanck c (affinePotential outside V) P z T J) :
    z * F * J = z * F * P * fieldFactor (z * V / T) *
      (c 0 - c 1 * Real.exp (-(z * V / T))) := by
  rw [steadyFlux_eq_goldman (affine_steadyFlux h), goldmanFlux]
  ring

/-- A positive-valence species is a monovalent cation; the other case is a monovalent anion. -/
structure Ion where
  cation : Bool
  inside : ℝ
  outside : ℝ
  inside_pos : 0 < inside
  outside_pos : 0 < outside

def Ion.z (a : Ion) : ℝ := if a.cation then 1 else -1
def Ion.num (a : Ion) : ℝ := if a.cation then a.outside else a.inside
def Ion.den (a : Ion) : ℝ := if a.cation then a.inside else a.outside
def Ion.nernst (a : Ion) (T : ℝ) : ℝ := T / a.z * Real.log (a.outside / a.inside)

private theorem nernst_oriented (a : Ion) (T : ℝ) :
    a.nernst T = T * Real.log (a.num / a.den) := by
  cases h : a.cation <;> simp [Ion.nernst, Ion.z, Ion.num, Ion.den, h,
    Real.log_div a.inside_pos.ne' a.outside_pos.ne', Real.log_div a.outside_pos.ne' a.inside_pos.ne']
  ring

private theorem num_pos (a : Ion) : 0 < a.num := by
  unfold Ion.num
  split <;> first | exact a.inside_pos | exact a.outside_pos

private theorem den_pos (a : Ion) : 0 < a.den := by
  unfold Ion.den
  split <;> first | exact a.inside_pos | exact a.outside_pos

private theorem factor_pos (k : ℝ) : 0 < fieldFactor k := by
  rcases lt_trichotomy k 0 with hk | hk | hk
  · rw [fieldFactor, ite_eq_right hk.ne]
    exact div_pos_of_neg_of_neg hk (sub_neg.mpr (Real.one_lt_exp_iff.mpr (by linarith)))
  · simp [hk, fieldFactor]
  · rw [fieldFactor, ite_eq_right hk.ne']
    exact div_pos hk (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith)))

private theorem factor_reflect (u : ℝ) : fieldFactor u = Real.exp u * fieldFactor (-u) := by
  by_cases hu : u = 0
  · simp [hu]
  simp only [fieldFactor, ite_eq_right hu, ite_eq_right (neg_ne_zero.mpr hu), neg_neg, Real.exp_neg]
  have he : Real.exp u ≠ 1 := fun h => hu ((Real.exp_eq_one_iff _).mp h)
  field_simp [sub_ne_zero.mpr he.symm, sub_ne_zero.mpr he, Real.exp_ne_zero]
  ring

def Ion.current (a : Ion) (P F u : ℝ) : ℝ :=
  a.z * F * goldmanFlux P (a.z * u) a.inside a.outside

/-- Both valence signs share one positive field factor in the electrical current. -/
theorem monovalent_current (a : Ion) (P F u : ℝ) :
    a.current P F u = F * fieldFactor (-u) * P * (Real.exp u * a.den - a.num) := by
  cases ha : a.cation <;> simp [Ion.current, Ion.z, Ion.num, Ion.den, ha, goldmanFlux]
  · ring
  · rw [factor_reflect u, Real.exp_neg]
    field_simp

variable {ι : Type*}

def weighted (s : Finset ι) (P q : ι → ℝ) : ℝ := ∑ i ∈ s, P i * q i

def voltage (s : Finset ι) (a : ι → Ion) (P : ι → ℝ) (T : ℝ) : ℝ :=
  T * Real.log (weighted s P (fun i => (a i).num) / weighted s P (fun i => (a i).den))

def netCurrent (s : Finset ι) (a : ι → Ion) (P : ι → ℝ) (F u : ℝ) : ℝ :=
  ∑ i ∈ s, (a i).current (P i) F u

/-- Independent electrical currents add, with anion concentrations in reversed order. -/
theorem netCurrent_factorization (s : Finset ι) (a : ι → Ion) (P : ι → ℝ) (F u : ℝ) :
    netCurrent s a P F u = F * fieldFactor (-u) *
      (Real.exp u * weighted s P (fun i => (a i).den) - weighted s P (fun i => (a i).num)) := by
  unfold netCurrent weighted
  simp_rw [monovalent_current]
  simp only [Finset.mul_sum, mul_sub, Finset.sum_sub_distrib, mul_assoc]
  congr 1
  apply Finset.sum_congr rfl
  intros
  ring

private theorem weighted_pos {s : Finset ι} {P q : ι → ℝ} (hs : s.Nonempty)
    (hp : ∀ i ∈ s, 0 < P i) (hq : ∀ i, 0 < q i) : 0 < weighted s P q :=
  Finset.sum_pos (fun i hi => mul_pos (hp i hi) (hq i)) hs

private theorem balance_iff {F T V N D : ℝ} (hF : 0 < F) (hT : 0 < T)
    (hN : 0 < N) (hD : 0 < D) :
    F * fieldFactor (-(V / T)) * (Real.exp (V / T) * D - N) = 0 ↔
      V = T * Real.log (N / D) := by
  rw [mul_eq_zero, or_iff_right (mul_pos hF (factor_pos _)).ne', sub_eq_zero,
    ← eq_div_iff hD.ne', ← Real.exp_log (div_pos hN hD)]
  rw [Real.exp_eq_exp, Real.log_exp, div_eq_iff hT.ne', mul_comm T]

/-- The physical reversal voltage is the unique zero of the current, also at zero field. -/
theorem zeroCurrent_iff_voltage {s : Finset ι} (a : ι → Ion) {P : ι → ℝ} {F V T : ℝ}
    (hs : s.Nonempty) (hp : ∀ i ∈ s, 0 < P i) (hF : 0 < F) (hT : 0 < T) :
    netCurrent s a P F (V / T) = 0 ↔ V = voltage s a P T := by
  rw [netCurrent_factorization]
  exact balance_iff hF hT (weighted_pos hs hp (fun i => num_pos (a i)))
    (weighted_pos hs hp (fun i => den_pos (a i)))

/-- A single positive permeability cancels, leaving the signed Nernst voltage. -/
theorem singlePermeant_nernst (i : ι) (a : ι → Ion) (P : ι → ℝ) (T : ℝ) (hp : 0 < P i) :
    voltage {i} a P T = (a i).nernst T := by
  simp [voltage, weighted, nernst_oriented, mul_div_mul_left _ _ hp.ne']

/-- Donnan electrochemical balance holds exactly when each permeant ion has zero flux;
then the independently summed current vanishes as well. -/
theorem donnan_balance_iff {s : Finset ι} (a : ι → Ion) {P : ι → ℝ} {F T V : ℝ}
    (hp : ∀ i ∈ s, 0 < P i) (hF : 0 < F) (hT : 0 < T) :
    (∀ i ∈ s, V = (a i).nernst T) ↔
      (∀ i ∈ s, goldmanFlux (P i) ((a i).z * (V / T)) (a i).inside (a i).outside = 0) ∧
        netCurrent s a P F (V / T) = 0 := by
  have localBalance (i : ι) (hi : i ∈ s) :
      (a i).current (P i) F (V / T) = 0 ↔ V = (a i).nernst T := by
    simpa [netCurrent, singlePermeant_nernst i a P T (hp i hi)] using
      (zeroCurrent_iff_voltage (s := {i}) a (P := P) (V := V) (Finset.singleton_nonempty i)
        (by simpa using hp i hi) hF hT)
  have z_ne (i : ι) : (a i).z ≠ 0 := by unfold Ion.z; split <;> norm_num
  constructor
  · intro hv
    have hI := fun i hi => (localBalance i hi).2 (hv i hi)
    exact ⟨fun i hi => (mul_eq_zero.mp (hI i hi)).resolve_left (mul_ne_zero (z_ne i) hF.ne'),
      Finset.sum_eq_zero hI⟩
  · rintro ⟨hj, _⟩ i hi
    exact (localBalance i hi).1 (by simp [Ion.current, hj i hi])

private def ratio (a : Ion) : ℝ := a.num / a.den
private def mixRatio (s : Finset ι) (a : ι → Ion) (P : ι → ℝ) : ℝ :=
  weighted s P (fun i => (a i).num) / weighted s P (fun i => (a i).den)

private theorem ratio_pos (a : Ion) : 0 < ratio a := div_pos (num_pos a) (den_pos a)

private theorem scaledLog_le {T x y : ℝ} (ht : 0 < T) (hx : 0 < x) (hy : 0 < y) :
    T * Real.log x ≤ T * Real.log y ↔ x ≤ y := by
  rw [mul_le_mul_iff_right₀ ht, Real.log_le_log_iff hx hy]

private theorem scaledLog_lt {T x y : ℝ} (ht : 0 < T) (hx : 0 < x) (hy : 0 < y) :
    T * Real.log x < T * Real.log y ↔ x < y := by
  rw [mul_lt_mul_iff_right₀ ht, Real.log_lt_log_iff hx hy]

private theorem mix_pos {s : Finset ι} (a : ι → Ion) {P : ι → ℝ} (hs : s.Nonempty)
    (hp : ∀ i ∈ s, 0 < P i) : 0 < mixRatio s a P :=
  div_pos (weighted_pos hs hp (fun i => num_pos (a i))) (weighted_pos hs hp (fun i => den_pos (a i)))

/-- A weighted comparison with a reference ratio. Keeping its denominator positive also
allows strict comparisons to be read off from a single strictly displaced permeant ion. -/
private theorem mix_difference (s : Finset ι) (a : ι → Ion) (P : ι → ℝ) (r : ℝ) :
    weighted s P (fun i => (a i).num) - r * weighted s P (fun i => (a i).den) =
      ∑ i ∈ s, P i * (a i).den * (ratio (a i) - r) := by
  simp only [weighted, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  unfold ratio
  field_simp [(den_pos (a i)).ne']

/-- Closed bounds for any lower and upper bounding Nernst potentials, in particular the
minimum and maximum on the finite permeant set. -/
theorem voltage_bounds {s : Finset ι} (a : ι → Ion) {P : ι → ℝ} {T : ℝ} (hT : 0 < T)
    (hs : s.Nonempty) (hp : ∀ i ∈ s, 0 < P i) (lo hi : ι)
    (hl : ∀ i ∈ s, (a lo).nernst T ≤ (a i).nernst T)
    (hu : ∀ i ∈ s, (a i).nernst T ≤ (a hi).nernst T) :
    (a lo).nernst T ≤ voltage s a P T ∧ voltage s a P T ≤ (a hi).nernst T := by
  simp only [nernst_oriented] at hl hu ⊢
  have hd := weighted_pos hs hp (fun i => den_pos (a i))
  have hm := mix_pos a hs hp
  constructor
  · apply (scaledLog_le hT (ratio_pos _) hm).2
    apply (le_div_iff₀ hd).2
    apply sub_nonneg.mp
    rw [mix_difference]
    apply Finset.sum_nonneg
    intro i h
    exact mul_nonneg (mul_pos (hp i h) (den_pos _)).le
      (sub_nonneg.mpr ((scaledLog_le hT (ratio_pos _) (ratio_pos _)).1 (hl i h)))
  · apply (scaledLog_le hT hm (ratio_pos _)).2
    apply (div_le_iff₀ hd).2
    apply sub_nonpos.mp
    rw [mix_difference]
    apply Finset.sum_nonpos
    intro i h
    exact mul_nonpos_of_nonneg_of_nonpos (mul_pos (hp i h) (den_pos _)).le
      (sub_nonpos.mpr ((scaledLog_le hT (ratio_pos _) (ratio_pos _)).1 (hu i h)))

/-- For attained extrema, strict bounds on both sides are equivalent to distinct extrema. -/
theorem strict_bounds_iff {s : Finset ι} (a : ι → Ion) {P : ι → ℝ} {T : ℝ} (hT : 0 < T)
    (hp : ∀ i ∈ s, 0 < P i) {lo hi : ι} (hlo : lo ∈ s) (hhi : hi ∈ s)
    (hl : ∀ i ∈ s, (a lo).nernst T ≤ (a i).nernst T)
    (hu : ∀ i ∈ s, (a i).nernst T ≤ (a hi).nernst T) :
    ((a lo).nernst T < voltage s a P T ∧ voltage s a P T < (a hi).nernst T) ↔
      (a lo).nernst T < (a hi).nernst T := by
  simp only [nernst_oriented] at hl hu ⊢
  refine ⟨fun h => h.1.trans h.2, fun h => ?_⟩
  have hd := weighted_pos ⟨lo, hlo⟩ hp (fun i => den_pos (a i))
  have hm := mix_pos a ⟨lo, hlo⟩ hp
  have hlt := (scaledLog_lt hT (ratio_pos _) (ratio_pos _)).1 h
  constructor
  · apply (scaledLog_lt hT (ratio_pos _) hm).2
    apply (lt_div_iff₀ hd).2
    apply sub_pos.mp
    rw [mix_difference]
    apply Finset.sum_pos' _ ⟨hi, hhi, mul_pos (mul_pos (hp hi hhi) (den_pos _)) (sub_pos.mpr hlt)⟩
    intro i hmem
    exact mul_nonneg (mul_pos (hp i hmem) (den_pos _)).le
      (sub_nonneg.mpr ((scaledLog_le hT (ratio_pos _) (ratio_pos _)).1 (hl i hmem)))
  · apply (scaledLog_lt hT hm (ratio_pos _)).2
    apply (div_lt_iff₀ hd).2
    apply sub_neg.mp
    rw [mix_difference]
    apply Finset.sum_neg' _ ⟨lo, hlo, mul_neg_of_pos_of_neg
      (mul_pos (hp lo hlo) (den_pos _)) (sub_neg.mpr hlt)⟩
    intro i hmem
    exact mul_nonpos_of_nonneg_of_nonpos (mul_pos (hp i hmem) (den_pos _)).le
      (sub_nonpos.mpr ((scaledLog_le hT (ratio_pos _) (ratio_pos _)).1 (hu i hmem)))

/-- Even two permeant species of opposite charge can attain both bounds. -/
theorem equalPotentials_counterexample :
    ∃ (a : Bool → Ion) (P : Bool → ℝ), (∀ i, 0 < P i) ∧
      (a true).cation ≠ (a false).cation ∧
      voltage Finset.univ a P 1 = (a true).nernst 1 ∧
      voltage Finset.univ a P 1 = (a false).nernst 1 := by
  let a (i : Bool) : Ion := ⟨i, 1, 1, zero_lt_one, zero_lt_one⟩
  refine ⟨a, fun _ => 1, fun _ => zero_lt_one, by decide, ?_, ?_⟩ <;>
    norm_num [voltage, weighted, Ion.nernst, Ion.num, Ion.den, a, Fintype.univ_bool]

/-- Increase the permeability of exactly one species by δ. -/
def addPermeability [DecidableEq ι] (P : ι → ℝ) (j : ι) (δ : ℝ) (i : ι) : ℝ :=
  P i + if i = j then δ else 0

private theorem weighted_add [DecidableEq ι] {s : Finset ι} {j : ι} (hj : j ∈ s)
    (P q : ι → ℝ) (δ : ℝ) :
    weighted s (addPermeability P j δ) q = weighted s P q + δ * q j := by
  simp [weighted, addPermeability, add_mul, ite_mul, Finset.sum_add_distrib, hj]

/-- Exact direction of a finite increase in one permeability. The three cases include
a lower equilibrium voltage and an unchanged equilibrium voltage. -/
theorem permeability_monotonicity [DecidableEq ι] {s : Finset ι} (a : ι → Ion)
    {P : ι → ℝ} {T δ : ℝ} (hT : 0 < T) (hδ : 0 < δ) (hp : ∀ i ∈ s, 0 < P i)
    {j : ι} (hj : j ∈ s) :
    let V := voltage s a P T
    let V' := voltage s a (addPermeability P j δ) T
    (V < V' ↔ V < (a j).nernst T) ∧ (V' = V ↔ (a j).nernst T = V) ∧
      (V' < V ↔ (a j).nernst T < V) := by
  let N := weighted s P (fun i => (a i).num)
  let D := weighted s P (fun i => (a i).den)
  have hd : 0 < D := weighted_pos ⟨j, hj⟩ hp (fun i => den_pos (a i))
  have hn : 0 < N := weighted_pos ⟨j, hj⟩ hp (fun i => num_pos (a i))
  let r := N / D
  let r' := (N + δ * (a j).num) / (D + δ * (a j).den)
  have hd' := add_pos hd (mul_pos hδ (den_pos (a j)))
  have hr : 0 < r := div_pos hn hd
  have hr' : 0 < r' := div_pos (add_pos hn (mul_pos hδ (num_pos _))) hd'
  let w := δ * (a j).den / (D + δ * (a j).den)
  have hw : 0 < w := div_pos (mul_pos hδ (den_pos _)) hd'
  have hdiff : r' - r = w * (ratio (a j) - r) := by
    dsimp only [r', r, w, ratio]
    field_simp [hd.ne', hd'.ne', (den_pos (a j)).ne']
    ring
  simp only [voltage, weighted_add hj, nernst_oriented]
  change (T * Real.log r < T * Real.log r' ↔ T * Real.log r < T * Real.log (ratio (a j))) ∧
    (T * Real.log r' = T * Real.log r ↔ T * Real.log (ratio (a j)) = T * Real.log r) ∧
    (T * Real.log r' < T * Real.log r ↔ T * Real.log (ratio (a j)) < T * Real.log r)
  have hlt : r < r' ↔ r < ratio (a j) := by
    rw [← sub_pos, hdiff, mul_pos_iff_of_pos_left hw, sub_pos]
  have hgt : r' < r ↔ ratio (a j) < r := by
    rw [← sub_neg, hdiff, mul_neg_iff]
    simp [hw, hw.not_gt]
  have hup := (scaledLog_lt hT hr hr').trans (hlt.trans (scaledLog_lt hT hr (ratio_pos _)).symm)
  have hdown := (scaledLog_lt hT hr' hr).trans (hgt.trans (scaledLog_lt hT (ratio_pos _) hr).symm)
  exact ⟨hup, by simp only [le_antisymm_iff, ← not_lt, hup, hdown], hdown⟩

private def counterIon (i : Bool) : Ion :=
  if i then ⟨true, 2, 1, by norm_num, by norm_num⟩
  else ⟨true, 1, 2, by norm_num, by norm_num⟩

/-- Two equally permeant cations with swapped concentrations (2,1) and (1,2)
carry opposite unit fluxes at zero voltage. -/
theorem reversal_without_donnan :
    ∃ a : Bool → Ion, netCurrent Finset.univ a (fun _ => 1) 1 0 = 0 ∧
      goldmanFlux 1 ((a true).z * 0) (a true).inside (a true).outside = 1 ∧
      goldmanFlux 1 ((a false).z * 0) (a false).inside (a false).outside = -1 := by
  refine ⟨counterIon, ?_⟩
  norm_num [netCurrent, Fintype.univ_bool, counterIon, Ion.current, Ion.z, goldmanFlux, fieldFactor]

/-- Independent steady profiles with measured boundary concentrations on a common slab.
The voltage and fluxes are data; reversal is a conclusion conditional on their net current. -/
structure ModelAssumptions (ι : Type*) where
  species : Finset ι
  species_nonempty : species.Nonempty
  ion : ι → Ion
  permeability : ι → ℝ
  permeability_pos : ∀ i ∈ species, 0 < permeability i
  faraday : ℝ
  faraday_pos : 0 < faraday
  thermal : ℝ
  thermal_pos : 0 < thermal
  potential : ℝ
  profile : ι → ℝ → ℝ
  flux : ι → ℝ
  inside_eq : ∀ i ∈ species, profile i 0 = (ion i).inside
  outside_eq : ∀ i ∈ species, profile i 1 = (ion i).outside
  steady : ∀ i ∈ species, NernstPlanck (profile i) (affinePotential 0 potential)
    (permeability i) (ion i).z thermal (flux i)

def ModelAssumptions.toFaradayConstant (M : ModelAssumptions ι) :
    Chemlib.Foundations.Premises.FaradayConstant where
  F := M.faraday
  F_pos := M.faraday_pos

theorem ModelAssumptions.toFaradayConstant_F (M : ModelAssumptions ι) :
    M.toFaradayConstant.F = M.faraday := rfl

/-- A nonempty steady model with two different profiles and nonzero counterfluxes. -/
theorem modelAssumptions_nonempty : Nonempty (ModelAssumptions Bool) := by
  refine ⟨{ species := Finset.univ, species_nonempty := Finset.univ_nonempty
            ion := counterIon, permeability := fun _ => 1, permeability_pos := by simp
            faraday := 1, faraday_pos := zero_lt_one, thermal := 1, thermal_pos := zero_lt_one
            potential := 0, profile := fun i x => if i then 2 - x else 1 + x
            flux := fun i => if i then 1 else -1
            inside_eq := ?_, outside_eq := ?_, steady := ?_ }⟩
  · intro i _
    cases i <;> norm_num [counterIon]
  · intro i _
    cases i <;> norm_num [counterIon]
  · intro i _ x _
    cases i
    · refine ⟨1, 0, ?_, by simpa only [neg_zero] using affine_derivative 0 0 x, by norm_num⟩
      simpa using (hasDerivAt_id' x).const_add 1
    · refine ⟨-1, 0, ?_, by simpa only [neg_zero] using affine_derivative 0 0 x, by norm_num⟩
      simpa using (hasDerivAt_id' x).const_sub 2

/-- Zero total measured charge flux is equivalent to the permeability-weighted
GHK voltage, using only the independent ODEs and their boundary values. -/
theorem modelAssumptions_bridge (m : ModelAssumptions ι) :
    (∑ i ∈ m.species, (m.ion i).z * m.faraday * m.flux i) = 0 ↔
      m.potential = voltage m.species m.ion m.permeability m.thermal := by
  have he : (∑ i ∈ m.species, (m.ion i).z * m.faraday * m.flux i) =
      netCurrent m.species m.ion m.permeability m.faraday (m.potential / m.thermal) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [steadyFlux_eq_goldman (affine_steadyFlux (m.steady i hi)), m.inside_eq i hi, m.outside_eq i hi]
    unfold Ion.current
    rw [mul_div_assoc]
  rw [he]
  exact zeroCurrent_iff_voltage m.ion m.species_nonempty m.permeability_pos
    m.faraday_pos m.thermal_pos

end
end FormalChem.Biochemistry.MembranePotentialGHK
