import Conjectures.FancherHorowitz.CactusClosure

/-!
# A counterexample to the 3-cube minimum-sensitivity claim

Deleting the outgoing edge at each root of the same directed Gray-code cycle
gives a strictly dominant tree family. Its binding factors at the two extremes
of the cube are 3 and 4.
-/

open scoped BigOperators

namespace FancherHorowitz

/-- Number of occupied sites in a three-bit vertex. -/
def popcount3 (v : Fin 8) : ℕ :=
  v.val % 2 + (v.val / 2) % 2 + (v.val / 4) % 2

/-- Two vertices of the cube are adjacent when they differ in exactly one bit. -/
def Q3 (u v : Fin 8) : Prop :=
  u.val ^^^ v.val ∈ ({1, 2, 4} : Finset ℕ)

instance : DecidableRel Q3 := fun u v => by unfold Q3; infer_instance

theorem Q3_loopless (v : Fin 8) : ¬ Q3 v v := by
  fin_cases v <;> decide

/-- Successor on the directed Gray-code cycle. -/
def grayNext (v : Fin 8) : Fin 8 :=
  match v.val with
  | 0 => 1
  | 1 => 5
  | 2 => 6
  | 3 => 2
  | 4 => 0
  | 5 => 7
  | 6 => 4
  | _ => 3

/-- Cut the outgoing cycle edge at the root. -/
def alphaGray : TreeFamily Q3 := fun r =>
  { parent := fun v => if v = r then r else grayNext v
    root_fixed := ite_eq_left rfl
    valid_edge := fun v hv => by
      rw [ite_eq_right hv]
      fin_cases v <;> decide
    reaches_root := fun v => by
      fin_cases r <;> fin_cases v <;> decide }

noncomputable section

def d_bind (e : Fin 8 × Fin 8) : ℝ :=
  if popcount3 e.2 = popcount3 e.1 + 1 then 1 else 0

def Q_bound (v : Fin 8) : ℝ := (popcount3 v : ℝ) / 3

def W_gray (u v : Fin 8) : ℝ := if v = grayNext u then 2 else 1

theorem W_gray_pos (u v : Fin 8) : 0 < W_gray u v := by
  unfold W_gray
  split <;> norm_num

private theorem W_gray_alphaGray_of_ne {r v : Fin 8} (hv : v ≠ r) :
    W_gray v ((alphaGray r).parent v) = 2 := by
  simp [W_gray, alphaGray, hv]

theorem treeWeight_alphaGray (r : Fin 8) : treeWeight W_gray (alphaGray r) = 128 := by
  calc
    treeWeight W_gray (alphaGray r) = ∏ _v ∈ Finset.univ.erase r, (2 : ℝ) :=
      Finset.prod_congr rfl fun _ hv => W_gray_alphaGray_of_ne (Finset.mem_erase.mp hv).1
    _ = 128 := by
      rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ r)]
      norm_num

theorem treeWeight_lt_alphaGray (r : Fin 8) (T : RootedTree Q3 r)
    (hT : T ≠ alphaGray r) : treeWeight W_gray T < treeWeight W_gray (alphaGray r) := by
  have hdiff : ∃ v, v ≠ r ∧ T.parent v ≠ grayNext v := by
    by_contra! h
    apply hT
    apply RootedTree.ext
    funext v
    by_cases hv : v = r
    · subst v
      exact T.root_fixed.trans (alphaGray r).root_fixed.symm
    · simpa [alphaGray, hv] using h v hv
  unfold treeWeight
  refine Finset.prod_lt_prod₀ (fun v _ => W_gray_pos v _) (fun v hv => ?_) ?_
  · rw [W_gray_alphaGray_of_ne (Finset.mem_erase.mp hv).1]
    unfold W_gray
    split <;> norm_num
  · obtain ⟨v, hv, hparent⟩ := hdiff
    refine ⟨v, Finset.mem_erase.mpr ⟨hv, Finset.mem_univ _⟩, ?_⟩
    rw [W_gray_alphaGray_of_ne hv]
    norm_num [W_gray, hparent]

theorem alphaGray_isDominant : IsDominant Q3 alphaGray :=
  ⟨W_gray, fun u v _ => W_gray_pos u v, treeWeight_lt_alphaGray⟩

theorem alphaGray_isUniquelyConstructable : IsUniquelyConstructable Q3 alphaGray :=
  isDominant_implies_unique alphaGray_isDominant

private theorem G_factor_alphaGray (r : Fin 8) :
    G_factor d_bind alphaGray r = ∑ v : Fin 8, if v = r then 0 else d_bind (v, grayNext v) := by
  rw [G_factor, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro v _
  by_cases hv : v = r <;> simp [M_mat, RootedTree.usesEdge, alphaGray, hv, ite_mul]

theorem G_factor_alphaGray_zero : G_factor d_bind alphaGray 0 = 3 := by
  rw [G_factor_alphaGray]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  norm_num [d_bind, popcount3, grayNext, Fin.ext_iff, Fin.val_succ]

theorem G_factor_alphaGray_seven : G_factor d_bind alphaGray 7 = 4 := by
  rw [G_factor_alphaGray]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  norm_num [d_bind, popcount3, grayNext, Fin.ext_iff, Fin.val_succ]

/-- Equal mass on the unbound and fully bound vertices. -/
def π_two (v : Fin 8) : ℝ := if v = 0 ∨ v = 7 then 1 / 2 else 0

private theorem sum_pi_two (f : Fin 8 → ℝ) :
    (∑ v : Fin 8, π_two v * f v) = (1 / 2) * f 0 + (1 / 2) * f 7 := by
  have hsubset : ({0, 7} : Finset (Fin 8)) ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.sum_subset hsubset (f := fun v => π_two v * f v)]
  · simp [π_two, show (0 : Fin 8) ≠ 7 by decide]
  · intro v _ hv
    have houtside : ¬ (v = 0 ∨ v = 7) := by simpa using hv
    simp [π_two, houtside]

theorem cov_Q_bound_alphaGray_eq_quarter :
    (∑ v : Fin 8, π_two v * Q_bound v * G_factor d_bind alphaGray v) -
      (∑ v : Fin 8, π_two v * Q_bound v) * (∑ v : Fin 8, π_two v * G_factor d_bind alphaGray v) =
      1 / 4 := by
  simp_rw [mul_assoc]
  rw [sum_pi_two, sum_pi_two, sum_pi_two, G_factor_alphaGray_zero, G_factor_alphaGray_seven]
  norm_num [Q_bound, popcount3]

theorem q3_erratum_refutation :
    ∃ α : TreeFamily Q3, IsDominant Q3 α ∧ IsUniquelyConstructable Q3 α ∧
      2 < G_factor d_bind α 0 ∧ G_factor d_bind α 7 < 5 ∧
      ((∑ v : Fin 8, π_two v * Q_bound v * G_factor d_bind α v) -
        (∑ v : Fin 8, π_two v * Q_bound v) * (∑ v : Fin 8, π_two v * G_factor d_bind α v)) <
        3 / 4 := by
  refine ⟨alphaGray, alphaGray_isDominant, alphaGray_isUniquelyConstructable, ?_, ?_, ?_⟩
  · rw [G_factor_alphaGray_zero]
    norm_num
  · rw [G_factor_alphaGray_seven]
    norm_num
  · rw [cov_Q_bound_alphaGray_eq_quarter]
    norm_num

end

end FancherHorowitz
