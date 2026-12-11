import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import GAC.Persistence.Model.Network

/-! # Monotonicity of finite minima along absolutely continuous curves -/

namespace LowerEndotacticPersistence

open Filter MeasureTheory Set
open scoped Topology

variable {ι : Type*} {a b : ℝ} {f g : ℝ → ℝ}

/-- Taking absolute values preserves absolute continuity on an interval. -/
theorem ac_abs (hf : AbsolutelyContinuousOnInterval f a b) :
    AbsolutelyContinuousOnInterval (fun t => |f t|) a b := by
  simpa only [Function.comp_def, Real.norm_eq_abs] using
    (lipschitzWith_one_norm (E := ℝ)).comp_absolutelyContinuousOnInterval hf

/-- The pointwise minimum of two absolutely continuous functions is absolutely continuous. -/
theorem ac_min (hf : AbsolutelyContinuousOnInterval f a b)
    (hg : AbsolutelyContinuousOnInterval g a b) :
    AbsolutelyContinuousOnInterval (fun t => min (f t) (g t)) a b := by
  apply (((hf.add hg).sub (ac_abs (hf.sub hg))).const_mul (1 / 2)).congr
  intro t _
  change 1 / 2 * (f t + g t - |f t - g t|) = min (f t) (g t)
  rcases le_total (f t) (g t) with h | h
  · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
    ring

/-- A nonempty finite minimum preserves absolute continuity. -/
theorem ac_finset_inf' {s : Finset ι} (hs : s.Nonempty) {g : ι → ℝ → ℝ}
    (hg : ∀ i ∈ s, AbsolutelyContinuousOnInterval (g i) a b) :
    AbsolutelyContinuousOnInterval (fun t => s.inf' hs (fun i => g i t)) a b := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i => exact hg i (Finset.mem_singleton_self i)
  | cons i s hi hs ih =>
    simp only [Finset.inf'_cons hs]
    exact ac_min (hg i (Finset.mem_cons_self ..))
      (ih fun j hj => hg j (Finset.mem_cons_of_mem hj))

/-- If the derivative of each minimizing branch is nonnegative almost everywhere in the
interior, the finite minimum is monotone on the closed interval. -/
theorem caratheodory_finset_inf'_monotoneOn {T : ℝ} (hT : 0 ≤ T) {s : Finset ι}
    (hs : s.Nonempty) {g g' : ι → ℝ → ℝ}
    (hg : ∀ i ∈ s, AbsolutelyContinuousOnInterval (g i) 0 T)
    (hderiv : ∀ᵐ t ∂volume, t ∈ Ioo 0 T → ∀ i ∈ s, HasDerivAt (g i) (g' i t) t)
    (hactive : ∀ᵐ t ∂volume, t ∈ Ioo 0 T → ∀ i ∈ s,
      g i t = s.inf' hs (fun j => g j t) → 0 ≤ g' i t) :
    MonotoneOn (fun t => s.inf' hs (fun i => g i t)) (Icc 0 T) := by
  let F (t : ℝ) := s.inf' hs (fun i => g i t)
  have hF : AbsolutelyContinuousOnInterval F 0 T := ac_finset_inf' hs hg
  have hnonneg : ∀ᵐ t ∂volume, t ∈ Ioo 0 T → 0 ≤ deriv F t := by
    filter_upwards [hF.ae_differentiableAt, hderiv, hactive] with t hdiff hd ha ht
    have hFt := (hdiff (uIcc_of_le hT ▸ Ioo_subset_Icc_self ht)).hasDerivAt
    obtain ⟨i, hi, hleast⟩ := s.exists_min_image (fun j => g j t) hs
    have heq : F t = g i t := le_antisymm (s.inf'_le _ hi) (Finset.le_inf' hs _ hleast)
    have hmin : IsLocalMin (fun u => g i u - F u) t := by
      apply Eventually.of_forall
      intro u
      change g i t - F t ≤ g i u - F u
      rw [heq, sub_self]
      exact sub_nonneg.mpr (s.inf'_le _ hi)
    have heq' := hmin.hasDerivAt_eq_zero ((hd ht i hi).sub hFt)
    exact (sub_eq_zero.mp heq') ▸ ha ht i hi heq.symm
  intro u hu v hv huv
  change F u ≤ F v
  have hFuv : AbsolutelyContinuousOnInterval F u v := hF.mono (by
    rw [uIcc_of_le huv, uIcc_of_le hT]
    exact Icc_subset_Icc hu.1 hv.2)
  apply sub_nonneg.mp
  rw [← hFuv.integral_deriv_eq_sub]
  apply intervalIntegral.integral_nonneg_of_ae_restrict huv
  change ∀ᵐ t ∂volume.restrict (Icc u v), 0 ≤ deriv F t
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc, ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [hnonneg] with t ht hmem
  exact ht ⟨lt_of_le_of_lt hu.1 hmem.1, lt_of_lt_of_le hmem.2 hv.2⟩

section Affine

open GAC.Persistence

variable {d : ℕ} {T : ℝ} (hT : 0 ≤ T) {s : Finset ι} (hs : s.Nonempty)
    {x v : ℝ → Fin d → ℝ} {a : ι → Fin d → ℝ} {c : ι → ℝ}
    (hv : ∀ i, IntervalIntegrable (fun τ => v τ i) volume 0 T)
    (hx : ∀ t ∈ Icc 0 T, ∀ i, x t i = x 0 i + ∫ τ in (0 : ℝ)..t, v τ i)
    (hactive : ∀ᵐ t ∂volume, t ∈ Ioo 0 T → ∀ j ∈ s,
      dot (a j) (x t) + c j = s.inf' hs (fun k => dot (a k) (x t) + c k) →
      0 ≤ dot (a j) (v t))

include hT hv hx hactive

/-- An affine minimum along a curve given by coordinatewise integrals is monotone if
each active affine functional has nonnegative drift almost everywhere. -/
theorem caratheodory_affineMinimum_monotoneOn :
    MonotoneOn (fun t => s.inf' hs (fun j => dot (a j) (x t) + c j)) (Icc 0 T) := by
  have hconst (k : ℝ) : AbsolutelyContinuousOnInterval (fun _ : ℝ => k) 0 T :=
    (LipschitzWith.const k).lipschitzOnWith.absolutelyContinuousOnInterval
  have hxAC (i : Fin d) : AbsolutelyContinuousOnInterval (fun t => x t i) 0 T := by
    apply ((hconst (x 0 i)).add
      ((hv i).absolutelyContinuousOnInterval_intervalIntegral (c := 0) (by simp))).congr
    intro t ht
    exact (hx t (uIcc_of_le hT ▸ ht) i).symm
  have hxD : ∀ᵐ t ∂volume, ∀ i, t ∈ Ioo 0 T → HasDerivAt (fun u => x u i) (v t i) t := by
    apply ae_all_iff.mpr
    intro i
    filter_upwards [(hv i).ae_hasDerivAt_integral] with t hd ht
    have h := hd (uIcc_of_le hT ▸ Ioo_subset_Icc_self ht) 0 (by simp)
    apply (h.const_add (x 0 i)).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu
    exact hx u (Ioo_subset_Icc_self hu) i
  apply caratheodory_finset_inf'_monotoneOn hT hs (g' := fun j t => dot (a j) (v t))
  · intro j _
    have hsum (r : Finset (Fin d)) :
        AbsolutelyContinuousOnInterval (fun t => ∑ i ∈ r, a j i * x t i) 0 T := by
      induction r using Finset.induction_on with
      | empty => simpa using hconst 0
      | insert i r hi ih =>
        simpa only [Finset.sum_insert hi] using ((hxAC i).const_mul (a j i)).fun_add ih
    exact (hsum Finset.univ).fun_add (hconst (c j))
  · filter_upwards [hxD] with t hd ht j _
    exact (HasDerivAt.fun_sum fun i _ => (hd i ht).const_mul (a j i)).add_const (c j)
  · exact hactive

/-- Endpoint inequality for the affine minimum. -/
theorem caratheodory_affineMinimum_le_end :
    s.inf' hs (fun j => dot (a j) (x 0) + c j) ≤
      s.inf' hs (fun j => dot (a j) (x T) + c j) :=
  caratheodory_affineMinimum_monotoneOn hT hs hv hx hactive ⟨le_rfl, hT⟩ ⟨hT, le_rfl⟩ hT

end Affine

end LowerEndotacticPersistence
