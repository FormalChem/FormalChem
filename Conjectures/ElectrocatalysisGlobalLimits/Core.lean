import ChemPaperLib.Electrochemistry.ButlerVolmer
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

namespace Conjectures.ElectrocatalysisGlobalLimits

open ChemPaperLib.Electrochemistry
open scoped BigOperators Fin.NatCast

noncomputable section

theorem exp_weighted_jensen {ι : Type*} [Fintype ι] (p a : ι → ℝ)
    (hp : ∀ x, 0 < p x) (hsum : ∑ x, p x = 1) :
    Real.exp (∑ x, p x * a x) ≤ ∑ x, p x * Real.exp (a x) := by
  simpa only [smul_eq_mul] using convexOn_exp.map_sum_le
    (t := Finset.univ) (p := a) (fun x _ => (hp x).le) hsum (fun _ _ => Set.mem_univ _)

theorem exp_weighted_jensen_eq_iff {ι : Type*} [Fintype ι] (p a : ι → ℝ)
    (hp : ∀ x, 0 < p x) (hsum : ∑ x, p x = 1) :
    Real.exp (∑ x, p x * a x) = ∑ x, p x * Real.exp (a x) ↔ ∀ x y, a x = a y := by
  simpa only [smul_eq_mul, Finset.mem_univ, true_implies] using
    strictConvexOn_exp.map_sum_eq_iff_of_pos
      (t := Finset.univ) (p := a) (fun x _ => hp x) hsum (fun _ _ => Set.mem_univ _)

variable {m : ℕ} [NeZero m]

omit [NeZero m] in
private theorem equal_weight_sum (a : Fin m → ℝ) :
    (∑ i, (m : ℝ)⁻¹ * a i) = (∑ i, a i) / (m : ℝ) := by
  rw [← Finset.mul_sum, div_eq_mul_inv, mul_comm]

theorem exp_equal_weight_jensen (a : Fin m → ℝ) :
    (m : ℝ) * Real.exp ((∑ i, a i) / (m : ℝ)) ≤ ∑ i, Real.exp (a i) := by
  have hm : 0 < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne m))
  have hp : ∀ _ : Fin m, 0 < (m : ℝ)⁻¹ := fun _ => inv_pos.mpr hm
  have hsum : ∑ _ : Fin m, (m : ℝ)⁻¹ = 1 := by simp [hm.ne']
  have h := exp_weighted_jensen (fun _ => (m : ℝ)⁻¹) a hp hsum
  rw [equal_weight_sum a, equal_weight_sum (fun i => Real.exp (a i))] at h
  simpa only [mul_comm (m : ℝ)] using (le_div_iff₀ hm).mp h

theorem exp_equal_weight_jensen_eq_iff (a : Fin m → ℝ) :
    (m : ℝ) * Real.exp ((∑ i, a i) / (m : ℝ)) = ∑ i, Real.exp (a i) ↔
      ∀ i j, a i = a j := by
  have hm : 0 < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne m))
  have hp : ∀ _ : Fin m, 0 < (m : ℝ)⁻¹ := fun _ => inv_pos.mpr hm
  have hsum : ∑ _ : Fin m, (m : ℝ)⁻¹ = 1 := by simp [hm.ne']
  have h := exp_weighted_jensen_eq_iff (fun _ => (m : ℝ)⁻¹) a hp hsum
  rw [equal_weight_sum a, equal_weight_sum (fun i => Real.exp (a i)),
    eq_div_iff hm.ne', mul_comm _ (m : ℝ)] at h
  exact h

def cyclicDist (j i : Fin m) : ℕ := (i - j).val

omit [NeZero m] in
theorem cyclicDist_lt (j i : Fin m) : cyclicDist j i < m := (i - j).isLt

@[simp] theorem cyclicDist_self (i : Fin m) : cyclicDist i i = 0 := by
  simp [cyclicDist]

@[simp] theorem cyclicDist_sub (i d : Fin m) : cyclicDist (i - d) i = d.val := by
  simp [cyclicDist]

@[simp] theorem cyclicDist_add (j d : Fin m) : cyclicDist j (j + d) = d.val := by
  simp [cyclicDist]

theorem cyclicDist_succ (j : Fin m) (hm : 1 < m) : cyclicDist j (j + 1) = 1 := by
  rw [cyclicDist_add]
  exact Fin.val_cast_of_lt hm

theorem sum_diagonal (g : Fin m → Fin m → ℝ) :
    ∑ i, ∑ j, g i j = ∑ d, ∑ i, g i (i - d) := by
  calc
    (∑ i, ∑ j, g i j) = ∑ i, ∑ d, g i (i - d) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      let e : Fin m ≃ Fin m :=
        ⟨(i - ·), (i - ·), fun _ => sub_sub_cancel _ _, fun _ => sub_sub_cancel _ _⟩
      exact (e.sum_comp (g i)).symm
    _ = _ := Finset.sum_comm

def christiansenTerm (kp km : Fin m → ℝ) (i j : Fin m) : ℝ :=
  (kp i)⁻¹ * ∏ r : Fin (cyclicDist j i), km (j + (r.val : Fin m)) / kp (j + (r.val : Fin m))

def christiansenWeight (kp km : Fin m → ℝ) (j : Fin m) : ℝ :=
  ∑ i, christiansenTerm kp km i j

def christiansenDenom (kp km : Fin m → ℝ) : ℝ :=
  ∑ j, christiansenWeight kp km j

def unicyclicSteady (kp km : Fin m → ℝ) (j : Fin m) : ℝ :=
  christiansenWeight kp km j / christiansenDenom kp km

def unicyclicNetFlux (kp km : Fin m → ℝ) : ℝ :=
  (1 - ∏ r, km r / kp r) / christiansenDenom kp km

theorem christiansenTerm_pos {kp km : Fin m → ℝ} (hp : ∀ i, 0 < kp i)
    (hm : ∀ i, 0 < km i) (i j : Fin m) : 0 < christiansenTerm kp km i j :=
  mul_pos (inv_pos.mpr (hp i)) (Finset.prod_pos fun _ _ => div_pos (hm _) (hp _))

theorem christiansenWeight_pos {kp km : Fin m → ℝ} (hp : ∀ i, 0 < kp i)
    (hm : ∀ i, 0 < km i) (j : Fin m) : 0 < christiansenWeight kp km j :=
  Finset.sum_pos (fun i _ => christiansenTerm_pos hp hm i j) Finset.univ_nonempty

theorem christiansenDenom_pos {kp km : Fin m → ℝ} (hp : ∀ i, 0 < kp i)
    (hm : ∀ i, 0 < km i) : 0 < christiansenDenom kp km :=
  Finset.sum_pos (fun j _ => christiansenWeight_pos hp hm j) Finset.univ_nonempty

private def termAtDistance (kp km : Fin m → ℝ) (j : Fin m) (d : ℕ) : ℝ :=
  (kp (j + (d : Fin m)))⁻¹ *
    ∏ r : Fin d, km (j + (r.val : Fin m)) / kp (j + (r.val : Fin m))

private theorem christiansenWeight_eq_sum_range (kp km : Fin m → ℝ) (j : Fin m) :
    christiansenWeight kp km j = ∑ d ∈ Finset.range m, termAtDistance kp km j d := by
  unfold christiansenWeight
  rw [Finset.sum_range]
  calc
    (∑ i, christiansenTerm kp km i j) = ∑ d : Fin m, christiansenTerm kp km (j + d) j :=
      (Equiv.sum_comp (Equiv.addLeft j) (fun i => christiansenTerm kp km i j)).symm
    _ = _ := by
      refine Finset.sum_congr rfl fun d _ => ?_
      unfold christiansenTerm termAtDistance
      rw [cyclicDist_add, Fin.cast_val_eq_self]

private theorem termAtDistance_succ (kp km : Fin m → ℝ) (j : Fin m) (d : ℕ) :
    termAtDistance kp km j (d + 1) = (km j / kp j) * termAtDistance kp km (j + 1) d := by
  simp only [termAtDistance, Fin.prod_univ_succ, Fin.val_zero, Nat.cast_zero, add_zero,
    Fin.val_succ, Nat.cast_succ, ← add_assoc, add_right_comm j _ (1 : Fin m), mul_left_comm]

private theorem termAtDistance_full (kp km : Fin m → ℝ) (j : Fin m) :
    termAtDistance kp km j m = (kp j)⁻¹ * ∏ i, km i / kp i := by
  simp only [termAtDistance, Fin.natCast_self, add_zero, Fin.cast_val_eq_self]
  congr 1
  exact Equiv.prod_comp (Equiv.addLeft j) (fun i => km i / kp i)

private theorem christiansenWeight_flux {kp km : Fin m → ℝ} (hp : ∀ i, 0 < kp i)
    (j : Fin m) :
    kp j * christiansenWeight kp km j - km j * christiansenWeight kp km (j + 1) =
      1 - ∏ i, km i / kp i := by
  have h : christiansenWeight kp km j + termAtDistance kp km j m =
      (kp j)⁻¹ + (km j / kp j) * christiansenWeight kp km (j + 1) := by
    simp only [christiansenWeight_eq_sum_range]
    rw [← Finset.sum_range_succ, Finset.sum_range_succ', Finset.mul_sum]
    simp only [termAtDistance_succ]
    have hzero : termAtDistance kp km j 0 = (kp j)⁻¹ := by simp [termAtDistance]
    rw [hzero, add_comm]
  rw [termAtDistance_full] at h
  have h' := congrArg (fun x : ℝ => kp j * x) h
  field_simp [(hp j).ne'] at h'
  linear_combination h'

-- A nonnegative common flux propagates a nonpositive value around the entire cycle.
private theorem eq_zero_of_sum_zero_of_flux_nonneg {kp km δ : Fin m → ℝ}
    (hp : ∀ i, 0 < kp i) (hm : ∀ i, 0 < km i) (hsum : ∑ i, δ i = 0)
    (hflux : ∀ i, 0 ≤ kp i * δ i - km i * δ (i + 1)) : δ = 0 := by
  obtain ⟨j, hj⟩ : ∃ j, δ j ≤ 0 := by
    by_contra! h
    exact (Finset.sum_pos (fun i _ => h i) Finset.univ_nonempty).ne' hsum
  have hstep (d : ℕ) : δ (j + (d : Fin m)) ≤ 0 := by
    induction d with
    | zero => simpa using hj
    | succ d ih =>
      rw [Nat.cast_succ, ← add_assoc]
      have h := (sub_nonneg.mp (hflux (j + (d : Fin m)))).trans
        (mul_nonpos_of_nonneg_of_nonpos (hp _).le ih)
      exact nonpos_of_mul_nonpos_right h (hm _)
  have hnonpos (i : Fin m) : δ i ≤ 0 := by
    simpa using hstep ((i - j).val)
  funext i
  have h := Finset.sum_eq_zero_iff_of_nonneg (f := fun i => -δ i)
    (s := Finset.univ) (fun j _ => neg_nonneg.mpr (hnonpos j))
  rw [Finset.sum_neg_distrib, hsum, neg_zero] at h
  simpa using h.mp rfl i (Finset.mem_univ i)

theorem unicyclic_steady_exists_unique {kp km : Fin m → ℝ} (hp : ∀ i, 0 < kp i)
    (hm : ∀ i, 0 < km i) :
    (∀ j, 0 < unicyclicSteady kp km j) ∧
    (∑ j, unicyclicSteady kp km j) = 1 ∧
    (∀ i, kp i * unicyclicSteady kp km i - km i * unicyclicSteady kp km (i + 1) =
      unicyclicNetFlux kp km) ∧
    (∀ (θ : Fin m → ℝ) (J : ℝ), (∑ j, θ j) = 1 →
      (∀ i, kp i * θ i - km i * θ (i + 1) = J) →
      θ = unicyclicSteady kp km ∧ J = unicyclicNetFlux kp km) := by
  have hd := christiansenDenom_pos hp hm
  have hsum : (∑ j, unicyclicSteady kp km j) = 1 := by
    simp only [unicyclicSteady, div_eq_mul_inv, ← Finset.sum_mul]
    exact mul_inv_cancel₀ hd.ne'
  have hflux (i : Fin m) :
      kp i * unicyclicSteady kp km i - km i * unicyclicSteady kp km (i + 1) =
        unicyclicNetFlux kp km := by
    unfold unicyclicSteady unicyclicNetFlux
    rw [← mul_div_assoc, ← mul_div_assoc, ← sub_div, christiansenWeight_flux hp]
  refine ⟨fun j => div_pos (christiansenWeight_pos hp hm j) hd, hsum, hflux, ?_⟩
  intro θ J hθ hJ
  have heq (x y : Fin m → ℝ) (hx : ∑ i, x i = 1) (hy : ∑ i, y i = 1)
      (hxy : ∀ i, kp i * y i - km i * y (i + 1) ≤ kp i * x i - km i * x (i + 1)) :
      x = y := by
    have hδ : (fun i => x i - y i) = 0 := by
      apply eq_zero_of_sum_zero_of_flux_nonneg hp hm
      · simp [Finset.sum_sub_distrib, hx, hy]
      · intro i
        simp only [mul_sub]
        linarith only [hxy i]
    funext i
    exact sub_eq_zero.mp (congrFun hδ i)
  have hθ' : θ = unicyclicSteady kp km := by
    rcases le_total (unicyclicNetFlux kp km) J with h | h
    · exact heq _ _ hθ hsum (fun i => by rw [hJ, hflux]; exact h)
    · exact (heq _ _ hsum hθ (fun i => by rw [hJ, hflux]; exact h)).symm
  refine ⟨hθ', ?_⟩
  rw [← hJ 0, hθ', hflux]

structure UnicyclicECatParams (m : ℕ) [NeZero m] where
  G0 : Fin m → ℝ
  Ea : Fin m → ℝ
  α : Fin m → ℝ
  ν : Fin m → ℝ
  n : Fin m → ℝ
  β : ℝ
  f : ℝ
  ν_pos : ∀ i, 0 < ν i
  β_pos : 0 < β
  f_pos : 0 < f
  n_total_pos : 0 < ∑ i, n i

namespace UnicyclicECatParams

variable (p : UnicyclicECatParams m)

def nTotal : ℝ := ∑ i, p.n i

def dG0 (i : Fin m) : ℝ := p.G0 (i + 1) - p.G0 i

def k0Fwd (i : Fin m) : ℝ :=
  p.ν i * Real.exp (-p.β * (p.Ea i + p.α i * p.dG0 i))

def k0Rev (i : Fin m) : ℝ :=
  p.ν i * Real.exp (-p.β * (p.Ea i - (1 - p.α i) * p.dG0 i))

def kFwd (η : ℝ) (i : Fin m) : ℝ := bvForward (p.k0Fwd i) (p.α i) (p.n i * p.f) η

def kRev (η : ℝ) (i : Fin m) : ℝ := bvReverse (p.k0Rev i) (p.α i) (p.n i * p.f) η

theorem k0Fwd_pos (i : Fin m) : 0 < p.k0Fwd i := mul_pos (p.ν_pos i) (Real.exp_pos _)

theorem k0Rev_pos (i : Fin m) : 0 < p.k0Rev i := mul_pos (p.ν_pos i) (Real.exp_pos _)

theorem kFwd_pos (η : ℝ) (i : Fin m) : 0 < p.kFwd η i := bvForward_pos (p.k0Fwd_pos i) _ _ _

theorem kRev_pos (η : ℝ) (i : Fin m) : 0 < p.kRev η i := bvReverse_pos (p.k0Rev_pos i) _ _ _

def cumElec (j i : Fin m) : ℝ := ∑ r : Fin (cyclicDist j i), p.n (j + (r.val : Fin m))

@[simp] theorem cumElec_self (i : Fin m) : p.cumElec i i = 0 := by
  simp [cumElec]

theorem cumElec_succ (j : Fin m) (hm : 1 < m) : p.cumElec j (j + 1) = p.n j := by
  rw [cumElec, cyclicDist_succ j hm, Fin.sum_univ_one]
  simp

def slopeX (i j : Fin m) : ℝ := p.cumElec j i + p.α i * p.n i

def logTerm0 (i j : Fin m) : ℝ :=
  -Real.log (p.ν i) +
    p.β * (p.Ea i + (1 - p.α i) * p.G0 i + p.α i * p.G0 (i + 1) - p.G0 j)

def denom (η : ℝ) : ℝ := christiansenDenom (p.kFwd η) (p.kRev η)

def flux (η : ℝ) : ℝ := unicyclicNetFlux (p.kFwd η) (p.kRev η)

theorem denom_pos (η : ℝ) : 0 < p.denom η :=
  christiansenDenom_pos (p.kFwd_pos η) (p.kRev_pos η)

theorem sum_dG0_eq_zero : (∑ i, p.dG0 i) = 0 := by
  simp only [dG0, Finset.sum_sub_distrib, add_comm _ (1 : Fin m)]
  exact sub_eq_zero.mpr (Equiv.sum_comp (Equiv.addLeft (1 : Fin m)) p.G0)

private theorem sum_dG0_along (j : Fin m) (d : ℕ) :
    (∑ r : Fin d, p.dG0 (j + (r.val : Fin m))) = p.G0 (j + (d : Fin m)) - p.G0 j := by
  induction d with
  | zero => simp
  | succ d ih =>
    simp only [Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last]
    rw [ih, dG0, Nat.cast_succ, add_assoc]
    ring

theorem kRev_div_kFwd (η : ℝ) (i : Fin m) :
    p.kRev η i / p.kFwd η i = Real.exp (p.β * p.dG0 i - p.n i * p.f * η) := by
  unfold kRev kFwd bvReverse bvForward k0Rev k0Fwd
  simp only [mul_assoc (p.ν i), mul_div_mul_left _ _ (p.ν_pos i).ne',
    ← Real.exp_add, ← Real.exp_sub]
  congr 1
  ring

private theorem inv_kFwd_eq_exp (η : ℝ) (i : Fin m) :
    (p.kFwd η i)⁻¹ =
      Real.exp (-Real.log (p.ν i) + p.β * (p.Ea i + p.α i * p.dG0 i) -
        p.α i * p.n i * p.f * η) := by
  unfold kFwd bvForward k0Fwd
  conv_lhs => rw [← Real.exp_log (p.ν_pos i), ← Real.exp_add, ← Real.exp_add, ← Real.exp_neg]
  congr 1
  ring

theorem christiansenTerm_eq_exp (η : ℝ) (i j : Fin m) :
    christiansenTerm (p.kFwd η) (p.kRev η) i j =
      Real.exp (p.logTerm0 i j - p.slopeX i j * p.f * η) := by
  simp only [christiansenTerm, p.inv_kFwd_eq_exp, p.kRev_div_kFwd]
  rw [← Real.exp_sum, ← Real.exp_add]
  congr 1
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_mul,
    p.sum_dG0_along]
  simp only [cyclicDist, Fin.cast_val_eq_self, add_sub_cancel, logTerm0, slopeX, cumElec, dG0]
  ring

theorem denom_eq_sum_exp (η : ℝ) :
    p.denom η = ∑ i, ∑ j, Real.exp (p.logTerm0 i j - p.slopeX i j * p.f * η) := by
  simp only [denom, christiansenDenom, christiansenWeight, p.christiansenTerm_eq_exp]
  exact Finset.sum_comm

theorem flux_eq_exp_ratio (η : ℝ) :
    p.flux η = (1 - Real.exp (-p.nTotal * p.f * η)) / p.denom η := by
  unfold flux unicyclicNetFlux denom
  simp only [p.kRev_div_kFwd]
  rw [← Real.exp_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
    ← Finset.sum_mul, p.sum_dG0_eq_zero, mul_zero, zero_sub, nTotal, neg_mul, neg_mul]

theorem flux_pos_of_eta_pos {η : ℝ} (hη : 0 < η) : 0 < p.flux η := by
  rw [p.flux_eq_exp_ratio]
  apply div_pos _ (p.denom_pos η)
  apply sub_pos.mpr (Real.exp_lt_one_iff.mpr _)
  exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos p.n_total_pos) p.f_pos) hη

end UnicyclicECatParams

end
end Conjectures.ElectrocatalysisGlobalLimits
