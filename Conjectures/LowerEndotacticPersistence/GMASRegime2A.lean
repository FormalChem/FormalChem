import Conjectures.LowerEndotacticPersistence.Main

namespace LowerEndotacticPersistence

open MeasureTheory
open GAC.Persistence (PositiveState dot)
open scoped BigOperators

noncomputable section

abbrev GMASReactionData (d : ℕ) := (Fin d → ℝ) × (Fin d → ℝ) × (Fin d → ℝ)

structure GMASNetwork (d : ℕ) where
  reactions : Finset (GMASReactionData d)
  stoich_src_ne_tgt : ∀ e ∈ reactions, e.1 ≠ e.2.1

abbrev GMASReaction {d : ℕ} (G : GMASNetwork d) := {e // e ∈ G.reactions}

variable {d : ℕ} {L : Type*}

def gmasMassAction (G : GMASNetwork d) (κ : GMASReaction G → ℝ) (x : Fin d → ℝ) :
    Fin d → ℝ :=
  fun i => ∑ e, κ e * realMonomial x e.val.2.2 * (e.val.2.1 i - e.val.1 i)

def IsAdmissibleGMASRateHistory (G : GMASNetwork d) (kmin kmax : ℝ)
    (κ : ℝ → GMASReaction G → ℝ) : Prop :=
  0 < kmin ∧ kmin ≤ kmax ∧
    (∀ e, AEMeasurable (fun t => κ t e) (volume.restrict (Set.Ici (0 : ℝ)))) ∧
    (∀ᵐ t ∂volume, 0 ≤ t → ∀ e, kmin ≤ κ t e ∧ κ t e ≤ kmax)

def IsGMASCaratheodorySolution (G : GMASNetwork d) (κ : ℝ → GMASReaction G → ℝ)
    (x₀ : Fin d → ℝ) (x : ℝ → Fin d → ℝ) : Prop :=
  x 0 = x₀ ∧ (∀ t, 0 ≤ t → PositiveState (x t)) ∧
    (∀ T, 0 ≤ T → ∀ i, IntervalIntegrable (fun t => gmasMassAction G (κ t) (x t) i) volume 0 T) ∧
    (∀ t, 0 ≤ t → ∀ i, x t i = x₀ i + ∫ τ in (0 : ℝ)..t, gmasMassAction G (κ τ) (x τ) i)

def IsClasswiseLowerEndotactic (G : GMASNetwork d) (cls : GMASReaction G → L) : Prop :=
  ∀ l w, (∀ i, 0 ≤ w i) → ∀ e : GMASReaction G, cls e = l →
    dot w (fun i => e.val.2.1 i - e.val.1 i) < 0 →
    ∃ j : GMASReaction G, cls j = l ∧ 0 < dot w (fun i => j.val.2.1 i - j.val.1 i) ∧
      dot w j.val.1 < dot w e.val.1

def GMASNetwork.stoichiometricNetwork (G : GMASNetwork d) : RealReactionNetwork d where
  reactions := by classical exact G.reactions.image (fun e => (e.1, e.2.1))
  source_ne_target := by
    classical
    rintro _ h
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp h
    exact G.stoich_src_ne_tgt e he

theorem isClasswiseLowerEndotactic_of_single_class {G : GMASNetwork d}
    (h : IsLowerEndotactic G.stoichiometricNetwork) :
    IsClasswiseLowerEndotactic G (fun _ => ()) := by
  classical
  intro l w hw e _ he
  let q : Reaction G.stoichiometricNetwork :=
    ⟨(e.val.1, e.val.2.1), Finset.mem_image_of_mem _ e.property⟩
  obtain ⟨⟨_, hj⟩, hpos, hlt⟩ := isLowerEndotactic_iff_witness.mp h w hw q he
  obtain ⟨j, hjG, rfl⟩ := Finset.mem_image.mp hj
  exact ⟨⟨j, hjG⟩, rfl, hpos, hlt⟩

/-- Classwise affine kinetic orders, with a common positive diagonal change of variables. -/
structure Regime2A (G : GMASNetwork d) (L : Type*) where
  D : Fin d → ℝ
  cls : GMASReaction G → L
  α : L → ℝ
  c : L → Fin d → ℝ
  hD : PositiveState D
  hα : ∀ l, 0 < α l
  hkin : ∀ e, e.val.2.2 = fun i => α (cls e) * (D i * e.val.1 i) + c (cls e) i

private theorem finite_positive_bounds {ι : Type*} [Fintype ι] (f : ι → ℝ) (hf : ∀ i, 0 < f i) :
    ∃ a b : ℝ, 0 < a ∧ a ≤ b ∧ ∀ i, a ≤ f i ∧ f i ≤ b := by
  classical
  let s := insert 1 (Finset.univ.image f)
  have hs : s.Nonempty := Finset.insert_nonempty _ _
  have hpos (z) (hz : z ∈ s) : 0 < z := by
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact zero_lt_one
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
    exact hf i
  refine ⟨_, _, hpos _ (s.min'_mem hs), s.min'_le_max' hs, fun i => ?_⟩
  have hi : f i ∈ s := Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  exact ⟨s.min'_le _ hi, s.le_max' _ hi⟩

namespace Regime2A

variable {G : GMASNetwork d} (A : Regime2A G L)

def edge (e : GMASReaction G) : (Fin d → ℝ) × (Fin d → ℝ) :=
  (e.val.2.2, fun i => A.α (A.cls e) * (A.D i * e.val.2.1 i) + A.c (A.cls e) i)

theorem edge_ne (e : GMASReaction G) : (A.edge e).1 ≠ (A.edge e).2 := by
  intro h
  apply G.stoich_src_ne_tgt e.val e.property
  funext i
  have hi := congrFun h i
  change e.val.2.2 i = _ at hi
  rw [A.hkin e] at hi
  exact mul_left_cancel₀ (A.hD i).ne' (mul_left_cancel₀ (A.hα _).ne' (add_right_cancel hi))

def network : RealReactionNetwork d where
  reactions := by classical exact Finset.univ.image A.edge
  source_ne_target := by
    rintro _ h
    obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp h
    exact A.edge_ne e

def reaction (e : GMASReaction G) : Reaction A.network :=
  ⟨A.edge e, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩

theorem reaction_surjective : Function.Surjective A.reaction := by
  rintro ⟨_, h⟩
  obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp h
  exact ⟨e, rfl⟩

def fiber (q : Reaction A.network) : Finset (GMASReaction G) := by
  classical exact Finset.univ.filter fun e => A.reaction e = q

theorem fiber_card_bounds (q : Reaction A.network) :
    1 ≤ (A.fiber q).card ∧ (A.fiber q).card ≤ Fintype.card (GMASReaction G) := by
  classical
  obtain ⟨e, rfl⟩ := A.reaction_surjective q
  exact ⟨Finset.card_pos.mpr ⟨e, by simp [fiber]⟩, Finset.card_le_univ _⟩

/-- Sum over all original reactions with the given transformed endpoints. -/
def mergedRate (k : GMASReaction G → ℝ) (q : Reaction A.network) : ℝ :=
  ∑ e ∈ A.fiber q, k e / A.α (A.cls e) * realMonomial A.D (-e.val.2.2)

private theorem mergedRate_mono {k k' : GMASReaction G → ℝ} (h : ∀ e, k e ≤ k' e)
    (q : Reaction A.network) : A.mergedRate k q ≤ A.mergedRate k' q :=
  Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (h e) (A.hα _).le) (realMonomial_pos _ _).le

private theorem mergedRate_const (a : ℝ) (q : Reaction A.network) :
    A.mergedRate (fun _ => a) q = a * A.mergedRate (fun _ => 1) q := by
  unfold mergedRate
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- Both bounds are chosen before the time-dependent rate history. -/
theorem admissible_rate_box {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∃ lo hi : ℝ, 0 < lo ∧ lo ≤ hi ∧
      ∀ κ, IsAdmissibleGMASRateHistory G a b κ →
        IsAdmissibleRateHistory A.network lo hi (fun t => A.mergedRate (κ t)) := by
  classical
  have hpos (q : Reaction A.network) : 0 < A.mergedRate (fun _ => 1) q := by
    apply Finset.sum_pos
    · exact fun j _ => mul_pos (div_pos zero_lt_one (A.hα _)) (realMonomial_pos _ _)
    · exact Finset.card_pos.mp (A.fiber_card_bounds q).1
  obtain ⟨m, M, hm, hmM, hbox⟩ := finite_positive_bounds _ hpos
  have hlo := mul_pos ha hm
  have hlh := mul_le_mul hab hmM hm.le (ha.le.trans hab)
  refine ⟨a*m, b*M, hlo, hlh, fun κ hκ => ⟨hlo, hlh, ?_, ?_⟩⟩
  · intro q
    unfold mergedRate
    exact Finset.aemeasurable_fun_sum _ fun e _ => ((hκ.2.2.1 e).div_const _).mul_const _
  · filter_upwards [hκ.2.2.2] with t ht ht₀ q
    constructor
    · calc a * m ≤ a * A.mergedRate (fun _ => 1) q := by gcongr; exact (hbox q).1
           _ = _ := (A.mergedRate_const a q).symm
           _ ≤ _ := A.mergedRate_mono (fun e => (ht ht₀ e).1) q
    · calc A.mergedRate (κ t) q ≤ _ := A.mergedRate_mono (fun e => (ht ht₀ e).2) q
           _ = _ := A.mergedRate_const b q
           _ ≤ b * M := mul_le_mul_of_nonneg_left (hbox q).2 (ha.le.trans hab)

private theorem reaction_vector (e : GMASReaction G) (i : Fin d) :
    rxnVec (A.reaction e) i = A.α (A.cls e) * (A.D i * (e.val.2.1 i - e.val.1 i)) := by
  change (_ + _) - e.val.2.2 i = _
  rw [A.hkin e]
  ring

theorem massAction_eq (k : GMASReaction G → ℝ) {x : Fin d → ℝ} (hx : PositiveState x)
    (i : Fin d) : A.D i * gmasMassAction G k x i =
      realMassAction A.network (A.mergedRate k) (fun j => A.D j * x j) i := by
  classical
  let f (e : GMASReaction G) := A.D i * (k e * realMonomial x e.val.2.2 *
    (e.val.2.1 i - e.val.1 i))
  unfold realMassAction gmasMassAction
  rw [Finset.mul_sum]
  change ∑ e, f e = _
  rw [← Finset.sum_fiberwise_of_maps_to (g := A.reaction)
    (fun e (_ : e ∈ Finset.univ) => Finset.mem_univ (A.reaction e)) f]
  apply Finset.sum_congr rfl
  intro q _
  unfold mergedRate
  simp only [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro e he
  obtain rfl := (Finset.mem_filter.mp he).2
  rw [A.reaction_vector, realMonomial_mul_pos A.hD hx]
  change f e = k e / _ * realMonomial A.D (-e.val.2.2) *
    (realMonomial A.D e.val.2.2 * realMonomial x e.val.2.2) * _
  calc f e = f e * (realMonomial A.D (-e.val.2.2) * realMonomial A.D e.val.2.2) := by
         rw [realMonomial_neg_mul, mul_one]
       _ = _ := by unfold f; field_simp [(A.hα (A.cls e)).ne']

private theorem dot_affine (r y : Fin d → ℝ) (l : L) :
    dot r (fun i => A.α l * (A.D i * y i) + A.c l i) =
      A.α l * dot (fun i => A.D i * r i) y + dot r (A.c l) := by
  simp only [dot, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

theorem lowerEndotactic (h : IsClasswiseLowerEndotactic G A.cls) : IsLowerEndotactic A.network := by
  apply isLowerEndotactic_iff_witness.mpr
  intro r hr q hq
  obtain ⟨e, rfl⟩ := A.reaction_surjective q
  let w i := A.D i * r i
  have hv (j : GMASReaction G) : dot r (rxnVec (A.reaction j)) =
      A.α (A.cls j) * dot w (fun i => j.val.2.1 i - j.val.1 i) := by
    simp only [dot, A.reaction_vector, Finset.mul_sum, w]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hs (j : GMASReaction G) : dot r (A.reaction j).val.1 =
      A.α (A.cls j) * dot w j.val.1 + dot r (A.c (A.cls j)) := by
    change dot r j.val.2.2 = _
    rw [A.hkin j, A.dot_affine]
  rw [hv] at hq
  obtain ⟨j, hj, hpos, hlt⟩ := h _ w (fun i => mul_nonneg (A.hD i).le (hr i)) e rfl
    (neg_of_mul_neg_right hq (A.hα _).le)
  refine ⟨A.reaction j, hv j ▸ mul_pos (A.hα _) hpos, ?_⟩
  rw [hs, hs, hj]
  exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hlt (A.hα _)) le_rfl

/-- Diagonal scaling identifies the two integral solution equations on forward time. -/
theorem solution_iff {κ : ℝ → GMASReaction G → ℝ} {x₀ : Fin d → ℝ} {x : ℝ → Fin d → ℝ} :
    IsGMASCaratheodorySolution G κ x₀ x ↔
      IsCaratheodorySolution A.network (fun t => A.mergedRate (κ t))
        (fun i => A.D i * x₀ i) (fun t i => A.D i * x t i) := by
  let v t i := gmasMassAction G (κ t) (x t) i
  let u t i := realMassAction A.network (A.mergedRate (κ t)) (fun j => A.D j * x t j) i
  have hv {t} (hp : PositiveState (x t)) (i) : A.D i * v t i = u t i :=
    A.massAction_eq _ hp i
  have hint (hp : ∀ t, 0 ≤ t → PositiveState (x t)) (T) (hT : 0 ≤ T) (i) :
      (∫ t in (0 : ℝ)..T, u t i) = A.D i * ∫ t in (0 : ℝ)..T, v t i := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun t ht => (hv (hp t (Set.uIcc_of_le hT ▸ ht).1) i).symm
  constructor
  · rintro ⟨h₀, hp, hi, he⟩
    refine ⟨by simp only [h₀], fun t ht i => mul_pos (A.hD _) (hp t ht i), ?_, ?_⟩
    · intro T hT i
      exact ((hi T hT i).const_mul (A.D i)).congr_uIoo
        fun t ht => hv (hp t (Set.uIoo_of_le hT ▸ ht).1.le) i
    · intro t ht i
      change A.D i * x t i = A.D i * x₀ i + ∫ τ in (0 : ℝ)..t, u τ i
      rw [hint hp t ht i, ← mul_add]
      exact congrArg (A.D i * ·) (he t ht i)
  · rintro ⟨h₀, hp, hi, he⟩
    have hp' (t) (ht : 0 ≤ t) (i) : 0 < x t i :=
      pos_of_mul_pos_right (hp t ht i) (A.hD i).le
    refine ⟨funext fun i => mul_left_cancel₀ (A.hD i).ne' (congrFun h₀ i), hp', ?_, ?_⟩
    · intro T hT i
      apply ((hi T hT i).const_mul (A.D i)⁻¹).congr_uIoo
      intro t ht
      change (A.D i)⁻¹ * u t i = v t i
      rw [← hv (hp' t (Set.uIoo_of_le hT ▸ ht).1.le) i, inv_mul_cancel_left₀ (A.hD i).ne']
    · intro t ht i
      have h := he t ht i
      change A.D i * x t i = A.D i * x₀ i + ∫ τ in (0 : ℝ)..t, u τ i at h
      rw [hint hp' t ht i, ← mul_add] at h
      exact mul_left_cancel₀ (A.hD i).ne' h

end Regime2A

/-- The same lower bound works for all admissible rate histories and bounded trajectories. -/
theorem gmas_regime2A_linkage_persistence (hd : 0 < d) (G : GMASNetwork d)
    (D : Fin d → ℝ) (cls : GMASReaction G → L) (α : L → ℝ) (c : L → Fin d → ℝ)
    (hD : PositiveState D) (hα : ∀ l, 0 < α l)
    (hkin : ∀ e : GMASReaction G, e.val.2.2 = fun i => α (cls e) * (D i * e.val.1 i) + c (cls e) i)
    (hcls : IsClasswiseLowerEndotactic G cls) {kmin kmax M δ₀ : ℝ}
    (hkmin : 0 < kmin) (hk : kmin ≤ kmax) (hM : 0 < M) (hδ₀ : 0 < δ₀) (hδM : δ₀ ≤ M) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (κ : ℝ → GMASReaction G → ℝ) (x₀ : Fin d → ℝ) (x : ℝ → Fin d → ℝ),
      IsAdmissibleGMASRateHistory G kmin kmax κ → (∀ i, δ₀ ≤ x₀ i ∧ x₀ i ≤ M) →
      IsGMASCaratheodorySolution G κ x₀ x → (∀ t, 0 ≤ t → ∀ i, x t i ≤ M) →
      ∀ t, 0 ≤ t → ∀ i, ε ≤ x t i := by
  let A : Regime2A G L := ⟨D, cls, α, c, hD, hα, hkin⟩
  obtain ⟨lo, hi, hlo, hlh, hrate⟩ := A.admissible_rate_box hkmin hk
  obtain ⟨m, B, hm, hmB, hbox⟩ := finite_positive_bounds D hD
  have hB := hm.trans_le hmB
  obtain ⟨η, hη, hbound⟩ := uniform_persistence_of_lowerEndotactic_caratheodory hd A.network
    (A.lowerEndotactic hcls) hlo hlh (mul_pos hB hM) (mul_pos hm hδ₀)
    (mul_le_mul hmB hδM hδ₀.le hB.le)
  refine ⟨η / B, div_pos hη hB, ?_⟩
  intro κ x₀ x hκ h₀ hx hupper t ht i
  have hz := hbound _ _ _ (hrate κ hκ)
    (fun j => ⟨mul_le_mul (hbox j).1 (h₀ j).1 hδ₀.le (hD j).le,
      mul_le_mul (hbox j).2 (h₀ j).2 (hδ₀.le.trans (h₀ j).1) hB.le⟩)
    (A.solution_iff.mp hx)
    (fun s hs j => mul_le_mul (hbox j).2 (hupper s hs j) (hx.2.1 s hs j).le hB.le) t ht i
  apply (div_le_iff₀ hB).mpr
  rw [mul_comm]
  exact hz.trans (mul_le_mul_of_nonneg_right (hbox i).2 (hx.2.1 t ht i).le)

theorem gmas_regime2A_global_persistence (hd : 0 < d) (G : GMASNetwork d)
    (D : Fin d → ℝ) (α : ℝ) (c : Fin d → ℝ) (hD : PositiveState D) (hα : 0 < α)
    (hkin : ∀ e : GMASReaction G, e.val.2.2 = fun i => α * (D i * e.val.1 i) + c i)
    (hG : IsLowerEndotactic G.stoichiometricNetwork) {kmin kmax M δ₀ : ℝ}
    (hkmin : 0 < kmin) (hk : kmin ≤ kmax) (hM : 0 < M) (hδ₀ : 0 < δ₀) (hδM : δ₀ ≤ M) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (κ : ℝ → GMASReaction G → ℝ) (x₀ : Fin d → ℝ) (x : ℝ → Fin d → ℝ),
      IsAdmissibleGMASRateHistory G kmin kmax κ → (∀ i, δ₀ ≤ x₀ i ∧ x₀ i ≤ M) →
      IsGMASCaratheodorySolution G κ x₀ x → (∀ t, 0 ≤ t → ∀ i, x t i ≤ M) →
      ∀ t, 0 ≤ t → ∀ i, ε ≤ x t i :=
  gmas_regime2A_linkage_persistence hd G D (fun _ => ()) (fun _ => α) (fun _ => c)
    hD (fun _ => hα) hkin (isClasswiseLowerEndotactic_of_single_class hG) hkmin hk hM hδ₀ hδM

namespace Inhibitory3D

def source : Fin 5 → Fin 3 → ℝ :=
  ![![1, 0, 0], ![2, 0, 0], ![1, 1, 0], ![1, 0, 1], ![0, 1, 2]]

/-- Indices 0,1,2 form the directed triangle and 3,4 the reversible pair. -/
def nextIndex : Fin 5 → Fin 5 := ![1, 2, 0, 4, 3]

def linkage : Fin 5 → Fin 2 := ![0, 0, 0, 1, 1]

def diagonal : Fin 3 → ℝ := ![3/2, 7/10, 2]
def scale : Fin 2 → ℝ := ![1/2, 9/5]
def shift : Fin 2 → Fin 3 → ℝ := ![![0, 0, -2/5], ![3/10, -1/5, 0]]

def edgeData (n : Fin 5) : GMASReactionData 3 :=
  (source n, source (nextIndex n), fun i =>
    scale (linkage n) * (diagonal i * source n i) + shift (linkage n) i)

def network : GMASNetwork 3 where
  reactions := by classical exact Finset.univ.image edgeData
  stoich_src_ne_tgt := by
    intro a ha h
    obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp ha
    change source n = source (nextIndex n) at h
    have hX := congrFun h 0
    have hY := congrFun h 1
    fin_cases n
    · norm_num [source, nextIndex] at hX
    · norm_num [source, nextIndex] at hX
    · norm_num [source, nextIndex] at hY
    · norm_num [source, nextIndex] at hX
    · norm_num [source, nextIndex] at hX

def reaction (n : Fin 5) : GMASReaction network :=
  ⟨edgeData n, Finset.mem_image_of_mem _ (Finset.mem_univ n)⟩

private theorem reaction_surjective : Function.Surjective reaction := by
  rintro ⟨_, h⟩
  obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp h
  exact ⟨n, rfl⟩

def cls (e : GMASReaction network) : Fin 2 := if e.val.1 2 = 0 then 0 else 1

private theorem cls_reaction (n : Fin 5) : cls (reaction n) = linkage n := by
  fin_cases n <;> norm_num [cls, reaction, edgeData, source, linkage]

/-- Actual kinetic orders are negative in Z on the first cycle and in Y on the second. -/
theorem inhibitory_orders :
    (reaction 0).val.2.2 2 = -2/5 ∧ (reaction 0).val.2.2 2 < 0 ∧
    (reaction 3).val.2.2 1 = -1/5 ∧ (reaction 3).val.2.2 1 < 0 := by
  norm_num [reaction, edgeData, source, diagonal, scale, linkage, shift]

/-- Along either directed cycle a descending edge has an ascending edge below its source. -/
theorem classwiseLowerEndotactic : IsClasswiseLowerEndotactic network cls := by
  intro l w _ e hl he
  obtain ⟨n, rfl⟩ := reaction_surjective e
  subst l
  let height (j : Fin 5) := dot w (source j)
  have drift (j : Fin 5) :
      dot w (fun i => (reaction j).val.2.1 i - (reaction j).val.1 i) =
        height (nextIndex j) - height j := by
    simp [reaction, edgeData, height, dot, mul_sub, Finset.sum_sub_distrib]
  rw [drift] at he
  suffices h : ∃ j, linkage j = linkage n ∧
      height j < height (nextIndex j) ∧ height j < height n by
    obtain ⟨j, hj, hup, hlt⟩ := h
    exact ⟨reaction j, by simpa only [cls_reaction] using hj, drift j ▸ sub_pos.mpr hup, hlt⟩
  have triangle (a b c : Fin 5) (hb : height b < height a)
      (h₁ : nextIndex b = c) (h₂ : nextIndex c = a)
      (hl₁ : linkage b = linkage a) (hl₂ : linkage c = linkage a) :
      ∃ j, linkage j = linkage a ∧ height j < height (nextIndex j) ∧ height j < height a := by
    by_cases hbc : height b < height c
    · exact ⟨b, hl₁, h₁ ▸ hbc, hb⟩
    · have hca := (le_of_not_gt hbc).trans_lt hb
      exact ⟨c, hl₂, h₂ ▸ hca, hca⟩
  fin_cases n
  · exact triangle 0 1 2 (sub_neg.mp he) rfl rfl rfl rfl
  · exact triangle 1 2 0 (sub_neg.mp he) rfl rfl rfl rfl
  · exact triangle 2 0 1 (sub_neg.mp he) rfl rfl rfl rfl
  · exact ⟨4, rfl, sub_neg.mp he, sub_neg.mp he⟩
  · exact ⟨3, rfl, sub_neg.mp he, sub_neg.mp he⟩

end Inhibitory3D

open Inhibitory3D in
theorem gmas_regime2A_3D_example {kmin kmax M δ₀ : ℝ}
    (hkmin : 0 < kmin) (hk : kmin ≤ kmax) (hM : 0 < M) (hδ₀ : 0 < δ₀) (hδM : δ₀ ≤ M) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (κ : ℝ → GMASReaction network → ℝ) (x₀ : Fin 3 → ℝ) (x : ℝ → Fin 3 → ℝ),
      IsAdmissibleGMASRateHistory network kmin kmax κ → (∀ i, δ₀ ≤ x₀ i ∧ x₀ i ≤ M) →
      IsGMASCaratheodorySolution network κ x₀ x → (∀ t, 0 ≤ t → ∀ i, x t i ≤ M) →
      ∀ t, 0 ≤ t → ∀ i, ε ≤ x t i := by
  apply gmas_regime2A_linkage_persistence (by decide) network diagonal cls scale shift
    _ _ _ classwiseLowerEndotactic hkmin hk hM hδ₀ hδM
  · intro i
    fin_cases i <;> norm_num [diagonal]
  · intro l
    fin_cases l <;> norm_num [scale]
  · intro e
    obtain ⟨n, rfl⟩ := Inhibitory3D.reaction_surjective e
    rw [Inhibitory3D.cls_reaction]
    rfl

end

end LowerEndotacticPersistence
