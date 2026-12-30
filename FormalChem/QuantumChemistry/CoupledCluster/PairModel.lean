module

public import Chemlib.ComputationalChemistry.CoupledClusterExponential
public import Mathlib.Analysis.Matrix.Order

/-!
# Configuration interaction and coupled cluster for a two-level pair model

## Physical Scope

1. `CoupledClusterPairModel` fixes a positive excitation gap and a nonzero real coupling `v`.
2. Each fragment couples its reference to one double excitation. The two fragments
   are identical and do not interact. The optional single excitation is uncoupled.
3. The gap, coupling and eigenvalues use the same energy unit. The cluster amplitude
   is dimensionless.
4. At zero coupling the strict CID energy inequality disappears and the formula
   for the CCD amplitude divides by zero.
5. The rank criterion for the retained CISD space is independent of both energies.
- Quantities use the units and types declared by this module.
- Positivity and regularity hypotheses mark its admissible regime.
- Equations follow the stated coordinates and constitutive conventions.
- Results cover the finite or asymptotic regime in their hypotheses.
- Behavior outside those hypotheses is not inferred by these results.
-/

@[expose] public section

namespace FormalChem.QuantumChemistry.CoupledCluster

noncomputable section
open Matrix NormedSpace
open scoped Kronecker
open Chemlib.ComputationalChemistry.CoupledClusterExponential

/-- One central reference determinant coupled to k mutually uncoupled local
pair excitations. The one- and two-leaf matrices give the monomer and dimer CID. -/
def pairCI (k : ℕ) (gap v : ℝ) : Op (Fin (k + 1)) := fun i j =>
  if i = 0 then (if j = 0 then 0 else v)
  else if j = 0 then v else if i = j then gap else 0

/-- Lower root of the pair secular equation. -/
def pairRoot (k : ℕ) (gap v : ℝ) := (gap - Real.sqrt (gap^2 + 4 * k * v^2)) / 2

/-- Energy gap and coupling conditions in the pair model. -/
structure CoupledClusterPairModel where
  /-- Pair excitation gap. -/
  gap : ℝ
  /-- Pair coupling. -/
  v : ℝ
  /-- The excitation gap is positive. -/
  positive : 0 < gap
  /-- The pair coupling is nonzero. -/
  coupled : v ≠ 0

variable (P : CoupledClusterPairModel)

/-- The lower root is negative and solves the secular equation. -/
theorem pair_root_properties (k : ℕ) (hk : 0 < k) :
    pairRoot k P.gap P.v < 0 ∧
    pairRoot k P.gap P.v * (pairRoot k P.gap P.v - P.gap) = k * P.v^2 := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hp := mul_pos hk' (sq_pos_of_ne_zero P.coupled)
  have hs := Real.sq_sqrt (show 0 ≤ P.gap^2 + 4*k*P.v^2 by nlinarith [sq_nonneg P.gap])
  have hn := Real.sqrt_nonneg (P.gap^2 + 4*k*P.v^2)
  have lt : P.gap < Real.sqrt (P.gap^2 + 4*k*P.v^2) := by
    apply (sq_lt_sq₀ P.positive.le hn).mp
    nlinarith
  unfold pairRoot
  constructor <;> nlinarith

private theorem pair_equations (k : ℕ) (gap v e : ℝ) (x : Fin (k + 1) → ℝ) :
    pairCI k gap v *ᵥ x = e • x ↔
      (∑ j : Fin k, v * x j.succ) = e * x 0 ∧
      ∀ j : Fin k, v * x 0 + gap * x j.succ = e * x j.succ := by
  have h0 : (pairCI k gap v *ᵥ x) 0 = ∑ j : Fin k, v * x j.succ := by
    simp [mulVec, dotProduct, Fin.sum_univ_succ, pairCI]
  have hj (j : Fin k) : (pairCI k gap v *ᵥ x) j.succ = v * x 0 + gap * x j.succ := by
    simp [mulVec, dotProduct, Fin.sum_univ_succ, pairCI, ite_mul]
  constructor
  · intro h
    exact ⟨h0 ▸ congrFun h 0, fun j => hj j ▸ congrFun h j.succ⟩
  · rintro ⟨z, w⟩
    funext i
    exact Fin.cases (h0.trans z) (fun j => (hj j).trans (w j)) i

/-- Least real eigenvalue with an explicit existence requirement. -/
def lowest {ι : Type*} [Fintype ι] (H : Op ι) (E : ℝ) : Prop :=
  (∃ x ≠ 0, H *ᵥ x = E • x) ∧ ∀ e x, x ≠ 0 → H *ᵥ x = e • x → E ≤ e

/-- The lower root is the ground energy of the pair matrix. -/
theorem pair_ci_ground (k : ℕ) (hk : 0 < k) :
    lowest (pairCI k P.gap P.v) (pairRoot k P.gap P.v) := by
  let E := pairRoot k P.gap P.v
  obtain ⟨hne, hquad⟩ := pair_root_properties P k hk
  change E < 0 at hne
  change E * (E - P.gap) = _ at hquad
  let x : Fin (k+1) → ℝ := Fin.cases (E - P.gap) (fun _ => P.v)
  refine ⟨⟨x, ?_, (pair_equations ..).mpr ⟨?_, ?_⟩⟩, ?_⟩
  · intro z
    have : E - P.gap = 0 := congrFun z 0
    linarith [P.positive]
  · simpa [x, sq, nsmul_eq_mul] using hquad.symm
  · intro j
    simp [x]
    ring
  · intro e y hy he
    obtain ⟨hc, hj⟩ := (pair_equations ..).mp he
    by_contra! hlt
    have hden : e - P.gap ≠ 0 := by linarith [P.positive]
    have leaf (j : Fin k) : (e - P.gap) * y j.succ = P.v * y 0 := by linarith [hj j]
    have refNonzero : y 0 ≠ 0 := by
      intro hz
      apply hy
      funext i
      refine Fin.cases hz (fun j => ?_) i
      exact (mul_eq_zero.mp (by simpa [hz] using leaf j)).resolve_left hden
    have hsum := congrArg (fun a : ℝ => (e - P.gap) * a) hc
    rw [Finset.mul_sum] at hsum
    simp only [mul_left_comm (e - P.gap) P.v, leaf, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at hsum
    have eq : e * (e - P.gap) = k * P.v^2 := by
      apply (mul_left_inj' refNonzero).mp
      linarith only [hsum]
    nlinarith [mul_pos (sub_pos.mpr hlt) (show 0 < P.gap - e - E by linarith [P.positive])]

/-- The CID compression retains (0,0), (D,0), (0,D) in that order. -/
def retainedPair : Fin 3 → Fin 2 × Fin 2 := ![(0,0), (1,0), (0,1)]

/-- Doubles-only CI is the compression to the retained space. -/
theorem cid_is_compression :
    (fragmentSum (pairCI 1 P.gap P.v) (pairCI 1 P.gap P.v)).submatrix retainedPair retainedPair =
      pairCI 2 P.gap P.v := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [fragmentSum, pairCI, retainedPair, Matrix.one_apply]

/-- Cluster matrix for a single pair excitation. -/
def pairCluster (t : ℝ) : Op (Fin 2) := !![0,0;t,0]

private theorem pair_exp (t : ℝ) : exp (pairCluster t) = 1 + pairCluster t := by
  have hn : pairCluster t ^ 2 = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [pairCluster, sq, Matrix.mul_apply, Fin.sum_univ_two]
  rw [exponential_terminates hn]
  simp [Finset.sum_range_succ]

/-- With one double per fragment the disconnected quadruple coefficient is t².
The full dimer Schrödinger equation holds at twice the monomer energy. -/
theorem pair_ccd_dimer :
    let E := pairRoot 1 P.gap P.v
    let t := E / P.v
    let H := pairCI 1 P.gap P.v
    let T := pairCluster t
    let ψ := state (fragmentSum T T) (0,0)
    ψ (1,1) = t^2 ∧
    fragmentSum H H *ᵥ ψ = (2*E) • ψ ∧
    energy (fragmentSum H H) (fragmentSum T T) (0,0) = 2*E := by
  intro E t H T ψ
  have q := (pair_root_properties P 1 (by decide)).2
  change E * (E - P.gap) = _ at q
  norm_num at q
  have et : P.v * t = E := by dsimp [t]; field_simp [P.coupled]
  have dt : P.v + P.gap * t = E * t := by
    dsimp [t]; field_simp [P.coupled]; nlinarith
  have hn : IsNilpotent T := by
    refine ⟨2, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [T, pairCluster, sq, Matrix.mul_apply, Fin.sum_univ_two]
  have col (i : Fin 2) : state T 0 i = if i = 0 then 1 else t := by
    simp only [state, T, pair_exp]
    fin_cases i <;> simp [pairCluster]
  have prod (i j : Fin 2) : ψ (i,j) = (if i = 0 then 1 else t) * (if j = 0 then 1 else t) := by
    rw [show ψ (i,j) = _ from fragment_wavefunction hn hn 0 i 0 j, col, col]
  refine ⟨by simpa [sq] using prod 1 1, ?_, ?_⟩
  · funext i
    obtain ⟨i,j⟩ := i
    fin_cases i <;> fin_cases j <;>
      simp only [mulVec, dotProduct, Nat.reduceAdd, fragmentSum, Fin.zero_eta, Fin.isValue,
        Matrix.add_apply, kroneckerMap_apply, pairCI, ↓reduceIte, Matrix.one_apply, mul_ite,
        mul_one, mul_zero, ite_mul, one_mul, zero_mul, prod, Fintype.sum_prod_type,
        Fin.sum_univ_two, add_zero, one_ne_zero, zero_ne_one, zero_add, Pi.smul_apply,
        smul_eq_mul, H, Fin.mk_one] <;>
      first | linarith only [et, dt, congrArg (· * t) et, congrArg (· * t) dt]
  · rw [fragment_energy_additive _ _ hn hn]
    have negT : -T = pairCluster (-t) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [T, pairCluster]
    simp only [energy, similarity, negT, T, pair_exp]
    simp [Matrix.mul_apply, Fin.sum_univ_two, H, pairCI, pairCluster, et]
    ring

/-- Truncated CI lies strictly above the coupled-cluster energy. -/
theorem cid_strictly_above_ccd :
    2 * pairRoot 1 P.gap P.v < pairRoot 2 P.gap P.v := by
  obtain ⟨h₁, q₁⟩ := pair_root_properties P 1 (by decide)
  obtain ⟨_h₂, q₂⟩ := pair_root_properties P 2 (by decide)
  by_contra! h
  have hp := mul_nonneg (sub_nonneg.mpr h)
    (show 0 ≤ P.gap - pairRoot 2 P.gap P.v - 2 * pairRoot 1 P.gap P.v by linarith [P.positive])
  norm_num at q₁ q₂
  nlinarith [sq_pos_of_neg h₁]

/-- In the full tensor-product space twice the monomer ground energy is the
lowest eigenvalue. Positivity of the two local shifted Hamiltonians supplies
the lower bound for arbitrary (including entangled) dimer states. -/
theorem pair_dimer_ground :
    lowest (fragmentSum (pairCI 1 P.gap P.v) (pairCI 1 P.gap P.v))
      (2 * pairRoot 1 P.gap P.v) := by
  let H := pairCI 1 P.gap P.v
  let E := pairRoot 1 P.gap P.v
  let K := H - E • 1
  obtain ⟨hne, hq⟩ := pair_root_properties P 1 (by decide)
  change E < 0 at hne
  change E * (E - P.gap) = _ at hq
  norm_num at hq
  have psd : K.PosSemidef := by
    apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    · apply Matrix.IsHermitian.ext
      intro i j
      fin_cases i <;> fin_cases j <;> simp [K, H, pairCI]
    · intro x
      simp only [dotProduct, Nat.reduceAdd, Pi.star_apply, star_trivial, mulVec, Matrix.sub_apply,
        pairCI, Fin.isValue, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_two, ↓reduceIte,
        one_ne_zero, one_apply_eq, mul_one, zero_sub, neg_mul, ne_eq, zero_ne_one,
        not_false_eq_true, one_apply_ne, mul_zero, sub_zero, K, H]
      have z := congrArg (· * (x 0)^2) hq
      have den : 0 < P.gap - E := by linarith [P.positive]
      apply nonneg_of_mul_nonneg_right (a := P.gap - E) _ den
      nlinarith only [z, sq_nonneg (P.v * x 0 + (P.gap - E) * x 1)]
  have full : (fragmentSum H H - (2 * E) • 1).PosSemidef := by
    have iden : (1 : Op (Fin 2)).PosSemidef := .one
    have eq : fragmentSum H H - (2 * E) • 1 = fragmentSum K K := by
      ext ⟨i,j⟩ ⟨k,l⟩
      by_cases hi : i = k <;> by_cases hj : j = l <;> simp [fragmentSum, K,
        hi, hj]
      ring
    rw [eq]
    exact (psd.kronecker iden).add (iden.kronecker psd)
  obtain ⟨hcoef, heig, _⟩ := pair_ccd_dimer P
  refine ⟨⟨_, ?_, heig⟩, ?_⟩
  · intro z
    have ht := congrFun z (1,1)
    rw [hcoef] at ht
    simp [P.coupled, ne_of_lt hne, E] at ht
  · intro e x hx h
    have nonneg := full.dotProduct_mulVec_nonneg x
    change fragmentSum H H *ᵥ x = e • x at h
    rw [sub_mulVec, h, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
      dotProduct_smul] at nonneg
    have pos := (dotProduct_star_self_pos_iff (v := x)).mpr hx
    change 0 ≤ e * _ - (2 * E) * _ at nonneg
    exact le_of_not_gt fun lt => (not_lt_of_ge nonneg) (by nlinarith [mul_pos (sub_pos.mpr lt) pos])

/-- The two-level monomer has one electron pair and only one allowed double.
CCD spans its exact ground state in intermediate normalization. -/
theorem pair_ccd_monomer :
    let E := pairRoot 1 P.gap P.v
    let T := pairCluster (E / P.v)
    let H := pairCI 1 P.gap P.v
    lowest H E ∧ H *ᵥ state T 0 = E • state T 0 ∧
      similarity H T 1 0 = 0 ∧ energy H T 0 = E := by
  intro E T H
  have hq := (pair_root_properties P 1 (by decide)).2
  change E * (E - P.gap) = _ at hq
  norm_num at hq
  let t := E / P.v
  have e : P.v * t = E := by dsimp [t]; field_simp [P.coupled]
  have a : P.v + P.gap * t = E * t := by dsimp [t]; field_simp [P.coupled]; nlinarith
  have negT : -T = pairCluster (-t) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [T, t, pairCluster]
  have minus : exp (-T) = 1 + pairCluster (-t) := by rw [negT, pair_exp]
  have plus : exp T = 1 + pairCluster t := pair_exp _
  refine ⟨pair_ci_ground P 1 (by decide), ?_, ?_, ?_⟩
  · funext i
    fin_cases i <;> simp [state, plus, pairCluster, H, pairCI, mulVec, dotProduct, Fin.sum_univ_two,
      e, a]
  all_goals
    simp only [energy, similarity, minus, plus]
    simp only [Nat.reduceAdd, pairCluster, Fin.isValue, Matrix.mul_apply, Matrix.add_apply,
      of_apply, cons_val', cons_val_fin_one, cons_val_one, pairCI, mul_ite, mul_zero,
      Fin.sum_univ_two, ↓reduceIte, ne_eq, one_ne_zero, not_false_eq_true, one_apply_ne,
      cons_val_zero, zero_add, neg_mul, one_apply_eq, add_zero, one_mul, mul_one, H, zero_ne_one,
      zero_mul, ite_self, ite_mul]
    first | exact e | nlinarith only [e, a, congrArg (· * t) e]

private theorem lowest_with_spectators {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {A : Op ι} {E : ℝ} (ground : lowest A E) (d : κ → ℝ) (hd : ∀ i, E ≤ d i) :
    lowest (Matrix.fromBlocks A 0 0 (Matrix.diagonal d)) E := by
  obtain ⟨⟨x, hx, he⟩, least⟩ := ground
  refine ⟨⟨Sum.elim x 0, ?_, ?_⟩, ?_⟩
  · intro h
    exact hx (funext fun i => congrFun h (.inl i))
  · rw [fromBlocks_mulVec]
    funext i
    cases i <;> simp [he, Function.comp_def, mulVec_diagonal]
  · intro e y hy h
    rw [fromBlocks_mulVec] at h
    by_cases z : y ∘ Sum.inl = 0
    · obtain ⟨j, hj⟩ : ∃ j : κ, y (.inr j) ≠ 0 := by
        by_contra! hz
        apply hy
        funext i
        cases i with
        | inl i => exact congrFun z i
        | inr j => exact hz j
      have eqn := congrFun h (.inr j)
      simp [mulVec_diagonal] at eqn
      exact (eqn.resolve_right hj) ▸ hd j
    · apply least e _ z
      funext i
      simpa using congrFun h (.inl i)

/-- Add one uncoupled single excitation at energy Δ to the pair monomer. -/
def monomerWithSingle : Op (Fin 2 ⊕ Unit) :=
  fromBlocks (pairCI 1 P.gap P.v) 0 0 (diagonal fun _ => P.gap)

/-- Excitation rank on a single fragment. -/
def monomerRank : Fin 2 ⊕ Unit → ℕ := Sum.elim ![0,2] (fun _ => 1)

/-- CISD also retains the two fragment singles and their product. -/
def retainedCISD : Fin 3 ⊕ Fin 3 → (Fin 2 ⊕ Unit) × (Fin 2 ⊕ Unit) :=
  Sum.elim ![(.inl 0,.inl 0), (.inl 1,.inl 0), (.inl 0,.inl 1)]
    ![(.inr (),.inl 0), (.inl 0,.inr ()), (.inr (),.inr ())]

/-- Determinants retained by the singles and doubles cutoff. -/
theorem cisd_retained_space :
    ∀ i j, (∃ u, retainedCISD u = (i,j)) ↔ monomerRank i + monomerRank j ≤ 2 := by decide

/-- With singles present, the full CISD principal submatrix has the same
least eigenvalue as CID. The extra diagonal entries are Δ, Δ and 2Δ. -/
theorem cisd_size_failure :
    lowest (monomerWithSingle P) (pairRoot 1 P.gap P.v) ∧
    lowest ((fragmentSum (monomerWithSingle P) (monomerWithSingle P)).submatrix
      retainedCISD retainedCISD) (pairRoot 2 P.gap P.v) ∧
    2 * pairRoot 1 P.gap P.v < pairRoot 2 P.gap P.v := by
  have bound (k : ℕ) (hk : 0 < k) := (pair_root_properties P k hk).1
  refine ⟨lowest_with_spectators (pair_ci_ground P 1 (by decide)) _ (fun _ =>
    (bound 1 (by decide)).le.trans P.positive.le), ?_, cid_strictly_above_ccd P⟩
  let d : Fin 3 → ℝ := ![P.gap, P.gap, P.gap + P.gap]
  have eqn : (fragmentSum (monomerWithSingle P) (monomerWithSingle P)).submatrix
      retainedCISD retainedCISD = fromBlocks (pairCI 2 P.gap P.v) 0 0 (diagonal d) := by
    ext i j
    cases i with | _ i =>
      cases j with | _ j =>
        fin_cases i <;> fin_cases j <;> norm_num [retainedCISD, fragmentSum, monomerWithSingle,
          pairCI, Matrix.one_apply, Matrix.diagonal_apply, d]
  rw [eqn]
  apply lowest_with_spectators (pair_ci_ground P 2 (by decide))
  intro i
  have := bound 2 (by decide)
  fin_cases i <;> simp [d] <;> linarith [P.positive]

end

/-- Existence of admissible pair parameters. -/
theorem CoupledClusterPairModel_nonempty : Nonempty CoupledClusterPairModel :=
  ⟨⟨1, 1, zero_lt_one, one_ne_zero⟩⟩

end FormalChem.QuantumChemistry.CoupledCluster
