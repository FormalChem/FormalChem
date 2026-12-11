import Conjectures.FancherHorowitz.OneSidedBinaryCutC
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

open scoped BigOperators
open Relation

namespace FancherHorowitz

noncomputable section

variable {N : ℕ} (G : Fin N → Fin N → Prop) [DecidableRel G]

theorem treeSum_pos_of_connected (W : Fin N → Fin N → ℝ)
    (hConn : ∀ a b, ReflTransGen G a b) (hW : ∀ a b, G a b → 0 < W a b)
    (a : Fin N) : 0 < treeSum G W a := by
  obtain ⟨T⟩ := trees_of_strongly_connected hConn a
  exact Finset.sum_pos (fun U _ => Finset.prod_pos fun b hb =>
    hW _ _ (U.valid_edge b (Finset.mem_erase.mp hb).1)) ⟨T, Finset.mem_univ _⟩

private theorem balFlux_nonneg_of_rates (W : Fin N → Fin N → ℝ)
    (hW : ∀ a b, G a b → 0 ≤ W a b) (a b : Fin N) : 0 ≤ balFlux G W a b := by
  by_cases hab : G a b
  · rw [balFlux, ite_eq_left hab]
    exact mul_nonneg (Finset.sum_nonneg fun T _ => Finset.prod_nonneg fun x hx =>
      hW _ _ (T.valid_edge x (Finset.mem_erase.mp hx).1)) (hW _ _ hab)
  · simp [balFlux, hab]

private theorem sum_balFlux_potential_eq_zero (W : Fin N → Fin N → ℝ) (φ : Fin N → ℝ) :
    (∑ a, ∑ b, balFlux G W a b * (φ a - φ b)) = 0 := by
  simp only [mul_sub, Finset.sum_sub_distrib, sub_eq_zero]
  conv_rhs => rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, balFlux_stationary G W]

/-- The quadratic form of the balanced Laplacian is half the directed edge energy. -/
theorem balLaplacian_quadratic_eq (W : Fin N → Fin N → ℝ) (v : Fin N → ℝ) :
    (∑ r, v r * adjObs G W v r) =
      (1 / 2 : ℝ) * ∑ a, ∑ b, balFlux G W a b * (v a - v b)^2 := by
  have hzero : (∑ a, adjObs G W (fun r => v r ^ 2) a) = 0 :=
    sum_balFlux_potential_eq_zero G W (fun a => v a ^ 2)
  have hexpand :
      2 * (∑ r, v r * adjObs G W v r) =
        (∑ a, ∑ b, balFlux G W a b * (v a - v b)^2) +
          ∑ a, adjObs G W (fun r => v r ^ 2) a := by
    simp only [adjObs, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  rw [hzero, add_zero] at hexpand
  linarith only [hexpand]

/-- On a strongly connected graph with positive arc rates, the quadratic form
is nonnegative and vanishes exactly for constant vertex potentials. -/
theorem balLaplacian_strictly_accretive (W : Fin N → Fin N → ℝ)
    (hConn : ∀ a b, ReflTransGen G a b) (hW : ∀ a b, G a b → 0 < W a b)
    (v : Fin N → ℝ) :
    0 ≤ (∑ r, v r * adjObs G W v r) ∧
      ((∑ r, v r * adjObs G W v r) = 0 ↔ ∀ a b, v a = v b) := by
  rw [balLaplacian_quadratic_eq]
  have hterm (a b : Fin N) : 0 ≤ balFlux G W a b * (v a - v b)^2 :=
    mul_nonneg (balFlux_nonneg_of_rates G W (fun x y he => (hW x y he).le) a b) (sq_nonneg _)
  refine ⟨mul_nonneg (by norm_num) (Finset.sum_nonneg fun a _ =>
    Finset.sum_nonneg fun b _ => hterm a b), ?_⟩
  constructor
  · intro hz
    have hsum := (mul_eq_zero.mp hz).resolve_left (by norm_num)
    have harc (a b : Fin N) (hab : G a b) : v a = v b := by
      have ha := (Finset.sum_eq_zero_iff_of_nonneg
        (fun x _ => Finset.sum_nonneg fun y _ => hterm x y)).mp hsum a (Finset.mem_univ a)
      have hb := (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => hterm a y)).mp ha b
        (Finset.mem_univ b)
      have hflux : 0 < balFlux G W a b := by
        rw [balFlux, ite_eq_left hab]
        exact mul_pos (treeSum_pos_of_connected G W hConn hW a) (hW a b hab)
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hb).resolve_left hflux.ne'))
    intro a b
    have hp := hConn a b
    induction hp with
    | refl => rfl
    | tail _ he ih => exact ih.trans (harc _ _ he)
  · intro hv
    simp [sub_eq_zero.mpr (hv _ _)]

private def adjObsLin (W : Fin N → Fin N → ℝ) : (Fin N → ℝ) →ₗ[ℝ] (Fin N → ℝ) where
  toFun := adjObs G W
  map_add' v w := by
    ext a
    simp only [adjObs, Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun b _ => by ring
  map_smul' c v := by
    ext a
    simp only [adjObs, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by ring

/-- Every zero-sum vertex observable is the adjoint image of a potential. -/
theorem adjObs_surjective_zeroSum [NeZero N] (W : Fin N → Fin N → ℝ)
    (hConn : ∀ a b, ReflTransGen G a b) (hW : ∀ a b, G a b → 0 < W a b)
    (u : Fin N → ℝ) (hu : ∑ r, u r = 0) :
    ∃ v : Fin N → ℝ, adjObs G W v = u := by
  let L := adjObsLin G W
  let S : (Fin N → ℝ) →ₗ[ℝ] ℝ := ∑ r, LinearMap.proj r
  have hS (v : Fin N → ℝ) : S v = ∑ r, v r := by simp [S, LinearMap.sum_apply]
  have hker : LinearMap.ker L = ℝ ∙ (1 : Fin N → ℝ) := by
    ext v
    rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
    change adjObs G W v = 0 ↔ ∃ c : ℝ, c • (1 : Fin N → ℝ) = v
    constructor
    · intro hv
      have hz : (∑ r, v r * adjObs G W v r) = 0 := by simp [hv]
      have hc := (balLaplacian_strictly_accretive G W hConn hW v).2.mp hz
      exact ⟨v 0, funext fun r => by simpa using hc 0 r⟩
    · rintro ⟨c, rfl⟩
      ext r
      simp [adjObs]
  have hdim : Module.finrank ℝ (LinearMap.ker L) = 1 := by
    rw [hker, finrank_span_singleton]
    intro h
    have he := congrFun h (0 : Fin N)
    norm_num at he
  have hsub : LinearMap.range L ≤ LinearMap.ker S := by
    rintro _ ⟨v, rfl⟩
    rw [LinearMap.mem_ker, hS]
    exact sum_adjObs_eq_zero G W v
  have hsurj : Function.Surjective S := by
    intro x
    exact ⟨Pi.single (0 : Fin N) x, by rw [hS]; simp⟩
  have hLrank := L.finrank_range_add_finrank_ker
  have hSrank := S.finrank_range_add_finrank_ker
  rw [hdim] at hLrank
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self] at hSrank
  have hrange : LinearMap.range L = LinearMap.ker S :=
    Submodule.eq_of_le_of_finrank_le hsub (by omega)
  have hmem : u ∈ LinearMap.range L := by rw [hrange, LinearMap.mem_ker, hS, hu]
  exact hmem


private theorem exists_le_of_uniqueWeights (θ : TreeFamily G → ℝ) (hθ : UniqueWeights G θ)
    (H : TreeFamily G → ℝ) (x : ℝ) (hx : x ≤ ∑ α, θ α * H α) :
    ∃ α : TreeFamily G, IsUniquelyConstructable G α ∧ x ≤ H α := by
  classical
  let s := Finset.univ.filter (IsUniquelyConstructable G)
  have hs : s.Nonempty := by
    by_contra h
    have hz (α : TreeFamily G) : θ α = 0 :=
      hθ.2.1 α (fun hα => h ⟨α, by simp [s, hα]⟩)
    simpa [hz] using hθ.2.2
  obtain ⟨α, hα, hmax⟩ := s.exists_max_image H hs
  refine ⟨α, (Finset.mem_filter.mp hα).2, hx.trans ?_⟩
  calc
    _ ≤ ∑ β, θ β * H α := by
      apply Finset.sum_le_sum
      intro β _
      by_cases hβ : IsUniquelyConstructable G β
      · exact mul_le_mul_of_nonneg_left (hmax β (by simp [s, hβ])) (hθ.1 β)
      · simp [hθ.2.1 β hβ]
    _ = H α := by rw [← Finset.sum_mul, hθ.2.2, one_mul]

private theorem sum_mul_mixture (θ : TreeFamily G → ℝ)
    (u : Fin N → ℝ) (H : TreeFamily G → Fin N → ℝ) :
    (∑ r, u r * ∑ α, θ α * H α r) = ∑ α, θ α * ∑ r, u r * H α r := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun r _ => by ring

private theorem sum_mul_sub_const (u H : Fin N → ℝ) (hu : ∑ r, u r = 0) (c : ℝ) :
    (∑ r, u r * (H r - c)) = ∑ r, u r * H r := by
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hu, zero_mul, sub_zero]

private theorem convexHull_to_uniqueWeights (H : TreeFamily G → Fin N → ℝ) (x : Fin N → ℝ)
    (hx : x ∈ convexHull ℝ (Set.range fun α : {α // IsUniquelyConstructable G α} => H α.1)) :
    ∃ θ : TreeFamily G → ℝ, UniqueWeights G θ ∧ ∀ r, x r = ∑ α, θ α * H α r := by
  classical
  rw [convexHull_range_eq_exists_affineCombination] at hx
  obtain ⟨s, w, hw, hsum, hm⟩ := hx
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hsum] at hm
  let θ (α : TreeFamily G) := if h : IsUniquelyConstructable G α then
    if ⟨α, h⟩ ∈ s then w ⟨α, h⟩ else 0 else 0
  have hsum_mul (f : TreeFamily G → ℝ) :
      (∑ α, θ α * f α) = ∑ α ∈ s, w α * f α.1 := by
    calc
      _ = ∑ α ∈ Finset.univ.filter (IsUniquelyConstructable G), θ α * f α := by
        rw [Finset.sum_filter]
        exact Finset.sum_congr rfl fun α _ => by by_cases h : IsUniquelyConstructable G α <;>
          simp [θ, h]
      _ = ∑ α : {α // IsUniquelyConstructable G α}, θ α * f α.1 :=
        Finset.sum_subtype _ (by simp) _
      _ = _ := by
        have hs : Finset.univ.filter (fun α => α ∈ s) = s := by ext; simp
        rw [← hs, Finset.sum_filter]
        exact Finset.sum_congr rfl fun α _ => by simp [θ, α.property, ite_mul]
  refine ⟨θ, ⟨fun α => ?_, fun α h => by simp [θ, h], ?_⟩, fun r => ?_⟩
  · unfold θ
    split_ifs with h hs
    · exact hw _ hs
    all_goals exact le_rfl
  · simpa using (hsum_mul fun _ => 1).trans (by simpa using hsum)
  · rw [hsum_mul]
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using (congrFun hm r).symm

private theorem separating_coefficients [NeZero N] (f : (Fin N → ℝ) →L[ℝ] ℝ) :
    ∃ u : Fin N → ℝ, (∑ r, u r = 0) ∧ ∀ x : Fin N → ℝ,
      (∑ r, u r * x r) = -f (fun r => x r - x 0) := by
  let c (r : Fin N) := f (Pi.single r 1)
  let u : Fin N → ℝ := Pi.single 0 (∑ r, c r) - c
  have hrepr (x : Fin N → ℝ) : f x = ∑ r, c r * x r := by
    calc
      f x = f (∑ r, x r • Pi.single r (1 : ℝ)) := by
        congr 1
        simp only [← Pi.single_smul', smul_eq_mul, mul_one, Finset.univ_sum_single]
      _ = _ := by simp only [map_sum, map_smul, smul_eq_mul, c, mul_comm]
  refine ⟨u, ?_, fun x => ?_⟩
  · simp [u, Finset.sum_sub_distrib]
  · rw [hrepr]
    simp only [u, Pi.sub_apply, sub_mul, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    rw [show (∑ r, (Pi.single 0 (∑ i, c i) : Fin N → ℝ) r * x r) = (∑ i, c i) * x 0 by
      simp [Pi.single_apply, ite_mul]]
    abel

/-- Conjecture C is equivalent to testing upper bounds against all zero-sum vectors. -/
theorem conjectureC_iff_forall_zeroSum_bound [NeZero N] (W : Fin N → Fin N → ℝ)
    (hTree : ∀ r, 0 < treeSum G W r) (d : Fin N × Fin N → ℝ) :
    ConjectureC G W d ↔ ∀ u : Fin N → ℝ, (∑ r, u r = 0) →
      ∃ α : TreeFamily G, IsUniquelyConstructable G α ∧
        (∑ r, u r * F_vec G W d r) ≤ ∑ r, u r * G_factor d α r := by
  rw [conjectureC_iff_diff hTree]
  let x (r : Fin N) := F_vec G W d r - F_vec G W d 0
  let H (α : TreeFamily G) (r : Fin N) := G_factor d α r - G_factor d α 0
  change (∃ θ : TreeFamily G → ℝ, UniqueWeights G θ ∧ ∀ r, x r = ∑ α, θ α * H α r) ↔ _
  constructor
  · rintro ⟨θ, hθ, hmix⟩ u hu
    have heq : (∑ r, u r * F_vec G W d r) =
        ∑ α, θ α * ∑ r, u r * G_factor d α r := by
      calc
        _ = ∑ r, u r * x r := (sum_mul_sub_const u _ hu _).symm
        _ = ∑ α, θ α * ∑ r, u r * H α r := by simp only [hmix, sum_mul_mixture]
        _ = _ := by simp only [H, sum_mul_sub_const u _ hu]
    exact exists_le_of_uniqueWeights G θ hθ _ _ heq.le
  · intro h
    apply convexHull_to_uniqueWeights G H x
    by_contra hx
    let s := Set.range fun α : {α // IsUniquelyConstructable G α} => H α.1
    have hs : s.Finite := Set.finite_range _
    obtain ⟨f, t, ht, hsep⟩ := geometric_hahn_banach_point_closed
      (convex_convexHull ℝ s) (hs.isClosed_convexHull ℝ) hx
    obtain ⟨u, hu, hrepr⟩ := separating_coefficients f
    obtain ⟨α, hα, hle⟩ := h u hu
    have hmem : H α ∈ convexHull ℝ s := subset_convexHull ℝ s ⟨⟨α, hα⟩, rfl⟩
    have hlt := hsep (H α) hmem
    rw [hrepr (F_vec G W d), hrepr (G_factor d α)] at hle
    change -f x ≤ -f (H α) at hle
    linarith only [ht, hlt, hle]

/-- The adjoint-observable bounds characterize Conjecture C. -/
theorem conjectureC_iff_forall_adjObs_bound [NeZero N] (W : Fin N → Fin N → ℝ)
    (hConn : ∀ a b, ReflTransGen G a b) (hW : ∀ a b, G a b → 0 < W a b)
    (d : Fin N × Fin N → ℝ) :
    ConjectureC G W d ↔ ∀ v : Fin N → ℝ,
      ∃ α : TreeFamily G, IsUniquelyConstructable G α ∧
        (∑ r, adjObs G W v r * F_vec G W d r) ≤ ∑ r, adjObs G W v r * G_factor d α r := by
  rw [conjectureC_iff_forall_zeroSum_bound G W (treeSum_pos_of_connected G W hConn hW)]
  constructor
  · intro h v
    exact h _ (sum_adjObs_eq_zero G W v)
  · intro h u hu
    obtain ⟨v, rfl⟩ := adjObs_surjective_zeroSum G W hConn hW u hu
    exact h v

private theorem steadyState_pos_of_treeSum (W : Fin N → Fin N → ℝ)
    (hTree : ∀ r, 0 < treeSum G W r) (r : Fin N) : 0 < steadyState G W r :=
  div_pos (hTree r) (Finset.sum_pos (fun a _ => hTree a) ⟨r, Finset.mem_univ r⟩)

theorem eq8_div_iff_zeroSum_bound (W : Fin N → Fin N → ℝ)
    (hTree : ∀ r, 0 < treeSum G W r) (d : Fin N × Fin N → ℝ)
    (u : Fin N → ℝ) (hu : ∑ r, u r = 0) (α : TreeFamily G) :
    let Q r := u r / steadyState G W r
    (∑ r, steadyState G W r * Q r * logResponse G W d r) ≤
      covariance (steadyState G W) Q (G_factor d α) ↔
      (∑ r, u r * F_vec G W d r) ≤ ∑ r, u r * G_factor d α r := by
  dsimp only
  have hQ (r : Fin N) : steadyState G W r * (u r / steadyState G W r) = u r := by
    rw [mul_comm, div_mul_cancel₀ _ (steadyState_pos_of_treeSum G W hTree r).ne']
  simp only [logResponse, covariance, hQ, sum_mul_sub_const u _ hu]

/-- The universal upper covariance bound in Eq. (8) characterizes Conjecture C. -/
theorem conjectureC_iff_forall_eq8 [NeZero N] (W : Fin N → Fin N → ℝ)
    (hConn : ∀ a b, ReflTransGen G a b) (hW : ∀ a b, G a b → 0 < W a b)
    (d : Fin N × Fin N → ℝ) :
    ConjectureC G W d ↔ ∀ Q : Fin N → ℝ,
      ∃ α : TreeFamily G, IsUniquelyConstructable G α ∧
        (∑ j, steadyState G W j * Q j * logResponse G W d j) ≤
          covariance (steadyState G W) Q (G_factor d α) := by
  constructor
  · intro hC Q
    obtain ⟨_, α, _, hα, _, _, hbound⟩ := conjectureC_implies_observable_bound hC Q
    exact ⟨α, hα, hbound⟩
  · intro h
    have hTree := treeSum_pos_of_connected G W hConn hW
    apply (conjectureC_iff_forall_zeroSum_bound G W hTree d).mpr
    intro u hu
    obtain ⟨α, hα, hb⟩ := h (fun r => u r / steadyState G W r)
    exact ⟨α, hα, (eq8_div_iff_zeroSum_bound G W hTree d u hu α).mp hb⟩

/-- A binary cut with a strongly connected induced side has one dominant family
for Eq. (8) with the cut-flux observable at every positive rate vector. -/
theorem oneSidedBinaryCut_eq8_all_N
    (hLoopless : ∀ a, ¬ G a a) (hConn : ∀ a b, ReflTransGen G a b)
    (S : Finset (Fin N)) (hS : S.Nonempty) (hSc : Sᶜ.Nonempty)
    (hSide : (∀ a ∈ S, Nonempty (InducedInTree G S a)) ∨
      (∀ a ∈ Sᶜ, Nonempty (InducedInTree G Sᶜ a))) (d : Fin N × Fin N → ℝ) :
    ∃ α : TreeFamily G, IsDominant G α ∧ IsUniquelyConstructable G α ∧
      ∀ W : Fin N → Fin N → ℝ, (∀ a b, G a b → 0 < W a b) →
        let Q r := adjObs G W (cutIndicator S) r / steadyState G W r
        (∑ r, steadyState G W r * Q r * logResponse G W d r) ≤
          covariance (steadyState G W) Q (G_factor d α) := by
  obtain ⟨α, hdom, hα, hbound⟩ :=
    oneSidedBinaryCut_conjectureC_all_N G hLoopless hConn S hS hSc hSide d
  refine ⟨α, hdom, hα, fun W hW => ?_⟩
  exact (eq8_div_iff_zeroSum_bound G W (treeSum_pos_of_connected G W hConn hW) d _
    (sum_adjObs_eq_zero G W (cutIndicator S)) α).mpr
    (hbound W fun a b he => (hW a b he).le)

/-- Every singleton cut admits one dominant family for Eq. (8) at all positive rates. -/
theorem singletonCut_eq8_all_N (hN : 2 ≤ N) (hLoopless : ∀ a, ¬ G a a)
    (hConn : ∀ a b, ReflTransGen G a b) (a : Fin N) (d : Fin N × Fin N → ℝ) :
    ∃ α : TreeFamily G, IsDominant G α ∧ IsUniquelyConstructable G α ∧
      ∀ W : Fin N → Fin N → ℝ, (∀ x y, G x y → 0 < W x y) →
        let Q r := adjObs G W (cutIndicator {a}) r / steadyState G W r
        (∑ r, steadyState G W r * Q r * logResponse G W d r) ≤
          covariance (steadyState G W) Q (G_factor d α) := by
  obtain ⟨α, hdom, hα, hbound⟩ :=
    singletonCut_conjectureC_all_N G hN hLoopless hConn a d
  refine ⟨α, hdom, hα, fun W hW => ?_⟩
  exact (eq8_div_iff_zeroSum_bound G W (treeSum_pos_of_connected G W hConn hW) d _
    (sum_adjObs_eq_zero G W (cutIndicator {a})) α).mpr
    (hbound W fun x y he => (hW x y he).le)

/-- An edgewise potential certificate bounds the adjoint response at every
nonnegative choice of arc rates. Both the mixture and the potential are fixed
before the rates are chosen. -/
theorem globalW_potential_implies_adjObs_bound
    (v : Fin N → ℝ) (d : Fin N × Fin N → ℝ)
    (θ : TreeFamily G → ℝ) (hθ : UniqueWeights G θ) (φ : Fin N → ℝ)
    (hφ : ∀ a b, G a b → φ a - φ b ≤
      (v a - v b) * ((∑ α, θ α * G_factor d α a) + d (a, b))) :
    ∀ W : Fin N → Fin N → ℝ, (∀ a b, G a b → 0 ≤ W a b) →
      ((∑ r, adjObs G W v r * F_vec G W d r) ≤
        ∑ α, θ α * (∑ r, adjObs G W v r * G_factor d α r)) ∧
      ∃ α : TreeFamily G, IsUniquelyConstructable G α ∧
        (∑ r, adjObs G W v r * F_vec G W d r) ≤ ∑ r, adjObs G W v r * G_factor d α r := by
  intro W hW
  let A := adjObs G W v
  have hgap :
      (∑ α, θ α * ∑ r, A r * (G_factor d α r - F_vec G W d r)) =
        ∑ a, ∑ b, balFlux G W a b *
          ((v a - v b) * ((∑ α, θ α * G_factor d α a) + d (a, b))) := by
    dsimp only [A]
    simp_rw [adjoint_trilinear_gap_all_N G W hW v d, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    calc
      _ = (balFlux G W a b * (v a - v b)) *
          ((∑ α, θ α * G_factor d α a) + (∑ α, θ α) * d (a, b)) := by
        simp only [Finset.sum_mul, mul_add, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun α _ => by ring
      _ = _ := by rw [hθ.2.2, one_mul, mul_assoc]
  have hnonneg : 0 ≤ ∑ a, ∑ b, balFlux G W a b *
      ((v a - v b) * ((∑ α, θ α * G_factor d α a) + d (a, b))) := by
    rw [← sum_balFlux_potential_eq_zero G W φ]
    refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
    by_cases hab : G a b
    · exact mul_le_mul_of_nonneg_left (hφ a b hab) (balFlux_nonneg_of_rates G W hW a b)
    · simp [balFlux, hab]
  rw [← hgap] at hnonneg
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hθ.2.2, one_mul] at hnonneg
  exact ⟨sub_nonneg.mp hnonneg, exists_le_of_uniqueWeights G θ hθ _ _ (sub_nonneg.mp hnonneg)⟩

end

end FancherHorowitz
