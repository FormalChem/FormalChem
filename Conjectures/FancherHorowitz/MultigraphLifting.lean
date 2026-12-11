import Conjectures.FancherHorowitz.CactusClosure
import Conjectures.FancherHorowitz.DetailedBalance
import Conjectures.FancherHorowitz.N4Complete
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Parallel-channel lifting for the rooted-tree response formulas.
See the rate aggregation in
arXiv:2607.12096v1. As in `Defs`, rates are indexed by source first. -/

open scoped BigOperators

namespace FancherHorowitz

structure MultiDigraph (N : ℕ) (C : Type*) [Fintype C] [DecidableEq C] where
  src : C → Fin N
  tgt : C → Fin N
  loopless : ∀ c, src c ≠ tgt c

variable {N : ℕ} {C : Type*} [Fintype C] [DecidableEq C]
variable {M : MultiDigraph N C} {r : Fin N}

namespace MultiDigraph

def underlying (M : MultiDigraph N C) (u v : Fin N) : Prop :=
  ∃ c, M.src c = u ∧ M.tgt c = v

instance (M : MultiDigraph N C) : DecidableRel M.underlying := fun u v =>
  inferInstanceAs (Decidable (∃ c, M.src c = u ∧ M.tgt c = v))

theorem underlying_loopless (M : MultiDigraph N C) (u : Fin N) : ¬ M.underlying u u := by
  rintro ⟨c, hs, ht⟩
  exact M.loopless c (hs.trans ht.symm)

def channels (M : MultiDigraph N C) (u v : Fin N) : Finset C :=
  Finset.univ.filter fun c => M.src c = u ∧ M.tgt c = v

@[simp] theorem mem_channels {u v : Fin N} {c : C} :
    c ∈ M.channels u v ↔ M.src c = u ∧ M.tgt c = v := by
  simp [channels]

abbrev Channel (M : MultiDigraph N C) (u v : Fin N) :=
  {c // c ∈ M.channels u v}

noncomputable def aggRate (M : MultiDigraph N C) (W : C → ℝ) (u v : Fin N) : ℝ :=
  ∑ c ∈ M.channels u v, W c

theorem aggRate_pos {W : C → ℝ} (hW : ∀ c, 0 < W c) {u v : Fin N}
    (h : M.underlying u v) : 0 < M.aggRate W u v := by
  obtain ⟨c, hs, ht⟩ := h
  exact Finset.sum_pos (fun c _ => hW c) ⟨c, mem_channels.mpr ⟨hs, ht⟩⟩

private theorem sum_channel {u v : Fin N} (W : C → ℝ) :
    (∑ c : M.Channel u v, W c) = M.aggRate W u v :=
  Finset.sum_coe_sort _ _

end MultiDigraph

/-- A rooted simple tree with a channel chosen for each of its nonroot vertices. -/
structure MultiRootedTree (M : MultiDigraph N C) (r : Fin N) where
  toRootedTree : RootedTree M.underlying r
  channel : ∀ v : {v : Fin N // v ≠ r}, M.Channel v.val (toRootedTree.parent v.val)

namespace MultiRootedTree

def outChan (T : MultiRootedTree M r) (v : {v : Fin N // v ≠ r}) : C :=
  T.channel v

theorem src_outChan (T : MultiRootedTree M r) (v : {v : Fin N // v ≠ r}) :
    M.src (T.outChan v) = v :=
  (MultiDigraph.mem_channels.mp (T.channel v).property).1

theorem tgt_outChan (T : MultiRootedTree M r) (v : {v : Fin N // v ≠ r}) :
    M.tgt (T.outChan v) = T.toRootedTree.parent v :=
  (MultiDigraph.mem_channels.mp (T.channel v).property).2

@[ext] theorem ext {T U : MultiRootedTree M r} (h : ∀ v, T.outChan v = U.outChan v) : T = U := by
  have hp : T.toRootedTree = U.toRootedTree := by
    apply RootedTree.ext
    funext v
    by_cases hv : v = r
    · subst v
      rw [T.toRootedTree.root_fixed, U.toRootedTree.root_fixed]
    · rw [← T.tgt_outChan ⟨v, hv⟩, ← U.tgt_outChan ⟨v, hv⟩, h]
  cases T with
  | mk T t =>
    cases U with
    | mk U u =>
      change T = U at hp
      subst U
      have htu : t = u := funext fun v => Subtype.ext (h v)
      cases htu
      rfl

instance : DecidableEq (MultiRootedTree M r) := fun T U =>
  decidable_of_iff (T.outChan = U.outChan) ⟨fun h => ext (congrFun h), congrArg outChan⟩

def equivSigma (M : MultiDigraph N C) (r : Fin N) :
    MultiRootedTree M r ≃
      Σ T : RootedTree M.underlying r,
        ∀ v : {v : Fin N // v ≠ r}, M.Channel v.val (T.parent v.val) where
  toFun T := ⟨T.toRootedTree, T.channel⟩
  invFun T := ⟨T.1, T.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Fintype (MultiRootedTree M r) :=
  Fintype.ofEquiv _ (equivSigma M r).symm

def multiUsesChan (T : MultiRootedTree M r) (c : C) : Bool :=
  if h : M.src c ≠ r then decide (T.outChan ⟨M.src c, h⟩ = c) else false

@[simp] theorem multiUsesChan_root {c : C} (T : MultiRootedTree M (M.src c)) :
    T.multiUsesChan c = false := by
  simp [multiUsesChan]

@[simp] theorem multiUsesChan_outChan (T : MultiRootedTree M r)
    (v : {v : Fin N // v ≠ r}) : T.multiUsesChan (T.outChan v) = true := by
  obtain ⟨v, hv⟩ := v
  simp [multiUsesChan, T.src_outChan ⟨v, hv⟩, hv]

theorem multiUsesChan_iff {T : MultiRootedTree M r} {c : C} :
    T.multiUsesChan c = true ↔ ∃ v, T.outChan v = c := by
  constructor
  · intro h
    by_cases hr : M.src c ≠ r
    · exact ⟨⟨_, hr⟩, by simpa [multiUsesChan, hr] using h⟩
    · simp [multiUsesChan, hr] at h
  · rintro ⟨v, rfl⟩
    exact T.multiUsesChan_outChan v

end MultiRootedTree

abbrev MultiTreeFamily (M : MultiDigraph N C) := ∀ r, MultiRootedTree M r

def multiEdgeMultiset (σ : MultiTreeFamily M) (c : C) : ℕ :=
  (Finset.univ.filter fun r => (σ r).multiUsesChan c).card

def MultiIsUniquelyConstructable (M : MultiDigraph N C) (α : MultiTreeFamily M) : Prop :=
  ∀ σ : MultiTreeFamily M, multiEdgeMultiset σ = multiEdgeMultiset α → σ = α

noncomputable section

def multiTreeWeight (W : C → ℝ) (T : MultiRootedTree M r) : ℝ :=
  ∏ v, W (T.outChan v)

def multiTreeSum (M : MultiDigraph N C) (W : C → ℝ) (r : Fin N) : ℝ :=
  ∑ T : MultiRootedTree M r, multiTreeWeight W T

def multiP_mat (M : MultiDigraph N C) (W : C → ℝ) (r : Fin N) (c : C) : ℝ :=
  (∑ T : MultiRootedTree M r, if T.multiUsesChan c then multiTreeWeight W T else 0) /
    multiTreeSum M W r

def MultiM_mat (σ : MultiTreeFamily M) (r : Fin N) (c : C) : ℝ :=
  if (σ r).multiUsesChan c then 1 else 0

def MultiG_factor (d : C → ℝ) (σ : MultiTreeFamily M) (r : Fin N) : ℝ :=
  ∑ c, MultiM_mat σ r c * d c

def MultiF_vec (M : MultiDigraph N C) (W d : C → ℝ) (r : Fin N) : ℝ :=
  ∑ c, multiP_mat M W r c * d c

def multiSteadyState (M : MultiDigraph N C) (W : C → ℝ) (r : Fin N) : ℝ :=
  multiTreeSum M W r / ∑ k, multiTreeSum M W k

def MultiLogResponse (M : MultiDigraph N C) (W d : C → ℝ) (r : Fin N) : ℝ :=
  MultiF_vec M W d r - ∑ k, multiSteadyState M W k * MultiF_vec M W d k

def MultiUniqueWeights (M : MultiDigraph N C) (θ : MultiTreeFamily M → ℝ) : Prop :=
  (∀ σ, 0 ≤ θ σ) ∧ (∀ σ, ¬ MultiIsUniquelyConstructable M σ → θ σ = 0) ∧ (∑ σ, θ σ = 1)

def MultiConjectureA (M : MultiDigraph N C) (W : C → ℝ) : Prop :=
  ∃ θ : MultiTreeFamily M → ℝ, MultiUniqueWeights M θ ∧
    ∀ r c, multiP_mat M W r c = ∑ σ, θ σ * MultiM_mat σ r c

def MultiConjectureB (M : MultiDigraph N C) (W : C → ℝ) : Prop :=
  ∃ θ : MultiTreeFamily M → ℝ, MultiUniqueWeights M θ ∧
    ∀ d r, MultiLogResponse M W d r =
      ∑ σ, θ σ * (MultiG_factor d σ r - ∑ k, multiSteadyState M W k * MultiG_factor d σ k)

def MultiConjectureC (M : MultiDigraph N C) (W d : C → ℝ) : Prop :=
  ∃ θ : MultiTreeFamily M → ℝ, MultiUniqueWeights M θ ∧
    ∀ r, MultiLogResponse M W d r =
      ∑ σ, θ σ * (MultiG_factor d σ r - ∑ k, multiSteadyState M W k * MultiG_factor d σ k)

def MultiIsDominant (M : MultiDigraph N C) (α : MultiTreeFamily M) : Prop :=
  ∃ W : C → ℝ, (∀ c, 0 < W c) ∧
    ∀ r (T : MultiRootedTree M r), T ≠ α r → multiTreeWeight W T < multiTreeWeight W (α r)

def MultiConjectureADom (M : MultiDigraph N C) (W : C → ℝ) : Prop :=
  ∃ θ : MultiTreeFamily M → ℝ, (∀ α, 0 ≤ θ α) ∧
    (∀ α, ¬ MultiIsDominant M α → θ α = 0) ∧ (∑ α, θ α = 1) ∧
    ∀ r c, multiP_mat M W r c = ∑ α, θ α * MultiM_mat α r c

private theorem treeWeight_eq_prod_subtype {V : Fin N → Fin N → ℝ}
    (T : RootedTree M.underlying r) :
    treeWeight V T = ∏ v : {v : Fin N // v ≠ r}, V v (T.parent v) :=
  Finset.prod_subtype _ (by simp) _

/-- Summing the independent channel choices recovers the simple tree sum. -/
theorem multiTreeSum_eq_agg (M : MultiDigraph N C) (W : C → ℝ) (r : Fin N) :
    multiTreeSum M W r = treeSum M.underlying (M.aggRate W) r := by
  unfold multiTreeSum treeSum
  rw [← (MultiRootedTree.equivSigma M r).symm.sum_comp, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro T _
  change (∑ s : ∀ v : {v : Fin N // v ≠ r}, M.Channel v.val (T.parent v.val),
    ∏ v, W (s v)) = treeWeight (M.aggRate W) T
  rw [← Fintype.prod_sum (fun (v : {v : Fin N // v ≠ r})
    (c : M.Channel v.val (T.parent v.val)) => W c), treeWeight_eq_prod_subtype]
  simp only [MultiDigraph.sum_channel]

/-- In a product of finite weights, fixing one coordinate replaces its sum by
the weight of the fixed value. -/
private theorem sum_pi_eq_coordinate {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K : ι → Type*} [∀ i, Fintype (K i)] (w : ∀ i, K i → ℝ) (a : ι) (c : K a)
    [DecidableEq (K a)] :
    (∑ s : ∀ i, K i, if s a = c then ∏ i, w i (s i) else 0) =
      w a c * ∏ i ∈ Finset.univ.erase a, ∑ x, w i x := by
  classical
  let f (i : ι) (x : K i) : ℝ :=
    if h : i = a then if (h ▸ x : K a) = c then w i x else 0 else w i x
  have hrest (s : ∀ i, K i) :
      (∏ i ∈ Finset.univ.erase a, f i (s i)) =
        ∏ i ∈ Finset.univ.erase a, w i (s i) :=
    Finset.prod_congr rfl fun i hi => dite_eq_right (Finset.mem_erase.mp hi).1
  have hs (s : ∀ i, K i) : (if s a = c then ∏ i, w i (s i) else 0) = ∏ i, f i (s i) := by
    rw [← Finset.mul_prod_erase _ (fun i => w i (s i)) (Finset.mem_univ a),
      ← Finset.mul_prod_erase _ (fun i => f i (s i)) (Finset.mem_univ a), hrest]
    by_cases h : s a = c <;> simp [f, h]
  simp_rw [hs]
  rw [← Fintype.prod_sum f, ← Finset.mul_prod_erase _ _ (Finset.mem_univ a)]
  have ha : (∑ x, f a x) = w a c := by simp [f]
  rw [ha]
  congr 1
  exact Finset.prod_congr rfl fun i hi => by simp [f, (Finset.mem_erase.mp hi).1]

theorem multiP_mat_eq_agg (M : MultiDigraph N C) (W : C → ℝ) (hW : ∀ c, 0 < W c)
    (r : Fin N) (c : C) :
    multiP_mat M W r c = (W c / M.aggRate W (M.src c) (M.tgt c)) *
      P_mat M.underlying (M.aggRate W) r (M.src c, M.tgt c) := by
  classical
  by_cases hr : M.src c = r
  · subst r
    simp [multiP_mat, P_mat]
  let a : {v : Fin N // v ≠ r} := ⟨M.src c, hr⟩
  let q := W c / M.aggRate W (M.src c) (M.tgt c)
  have hq : q * M.aggRate W (M.src c) (M.tgt c) = W c :=
    div_mul_cancel₀ _ (M.aggRate_pos hW ⟨c, rfl, rfl⟩).ne'
  unfold multiP_mat P_mat
  rw [multiTreeSum_eq_agg, ← mul_div_assoc, Finset.mul_sum,
    ← (MultiRootedTree.equivSigma M r).symm.sum_comp, Fintype.sum_sigma]
  congr 1
  apply Finset.sum_congr rfl
  intro T _
  by_cases ht : T.parent (M.src c) = M.tgt c
  · let d : M.Channel a.val (T.parent a.val) :=
      ⟨c, MultiDigraph.mem_channels.mpr ⟨rfl, ht.symm⟩⟩
    have indicator (s : ∀ v : {v : Fin N // v ≠ r}, M.Channel v.val (T.parent v.val)) :
        (MultiRootedTree.mk T s).multiUsesChan c = decide (s a = d) := by
      simp [MultiRootedTree.multiUsesChan, MultiRootedTree.outChan, hr, a, d, Subtype.ext_iff]
      rfl
    simp only [MultiRootedTree.equivSigma, Equiv.coe_fn_symm_mk, indicator,
      decide_eq_true_eq, multiTreeWeight, MultiRootedTree.outChan,
      RootedTree.usesEdge, ht]
    rw [sum_pi_eq_coordinate (fun (v : {v : Fin N // v ≠ r})
      (x : M.Channel v.val (T.parent v.val)) => W x.val) a d, treeWeight_eq_prod_subtype,
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ a)]
    simp only [MultiDigraph.sum_channel, and_true, ite_eq_left hr]
    change W c * _ = q * (M.aggRate W (M.src c) (T.parent (M.src c)) * _)
    rw [ht, ← mul_assoc, hq]
  · have hfalse (s : ∀ v : {v : Fin N // v ≠ r}, M.Channel v.val (T.parent v.val)) :
        (MultiRootedTree.mk T s).multiUsesChan c = false := by
      have hc := (MultiDigraph.mem_channels.mp (s a).property).2
      have hn : (s a).val ≠ c := fun h => ht (hc.symm.trans (congrArg M.tgt h))
      simp only [MultiRootedTree.multiUsesChan, dite_eq_left hr, decide_eq_false_iff_not]
      exact hn
    simp [MultiRootedTree.equivSigma, hfalse, RootedTree.usesEdge, ht]

namespace MultiDigraph

abbrev Arc (M : MultiDigraph N C) := {e : Fin N × Fin N // M.underlying e.1 e.2}

def channelArc (M : MultiDigraph N C) (c : C) : M.Arc :=
  ⟨(M.src c, M.tgt c), c, rfl, rfl⟩

abbrev ChannelSelection (M : MultiDigraph N C) :=
  ∀ a : M.Arc, M.Channel a.val.1 a.val.2

end MultiDigraph

private def treeArc (T : RootedTree M.underlying r) (v : {v : Fin N // v ≠ r}) : M.Arc :=
  ⟨(v.val, T.parent v), T.valid_edge v v.property⟩

def liftTree (T : RootedTree M.underlying r) (sel : M.ChannelSelection) : MultiRootedTree M r :=
  ⟨T, fun v => sel (treeArc T v)⟩

/-- Every occurrence of a given arc uses the same channel across all roots. -/
def liftFamily (α : TreeFamily M.underlying) (sel : M.ChannelSelection) : MultiTreeFamily M :=
  fun r => liftTree (α r) sel

private theorem channelArc_outChan (T : MultiRootedTree M r) (v : {v : Fin N // v ≠ r}) :
    M.channelArc (T.outChan v) = treeArc T.toRootedTree v :=
  Subtype.ext (Prod.ext (T.src_outChan v) (T.tgt_outChan v))

private theorem selected_liftTree (T : RootedTree M.underlying r) (sel : M.ChannelSelection)
    (v : {v : Fin N // v ≠ r}) :
    (sel (M.channelArc ((liftTree T sel).outChan v))).val = (liftTree T sel).outChan v := by
  rw [channelArc_outChan]
  rfl

private theorem usesChan_liftTree_iff (T : RootedTree M.underlying r) (sel : M.ChannelSelection)
    (c : C) : (liftTree T sel).multiUsesChan c = true ↔
      T.usesEdge (M.src c, M.tgt c) = true ∧ (sel (M.channelArc c)).val = c := by
  constructor
  · intro hc
    obtain ⟨v, hv⟩ := MultiRootedTree.multiUsesChan_iff.mp hc
    constructor
    · have ha := channelArc_outChan (liftTree T sel) v
      rw [hv] at ha
      have hs : M.src c = v.val := congrArg (fun e : M.Arc => e.val.1) ha
      have ht : M.tgt c = T.parent v := congrArg (fun e : M.Arc => e.val.2) ha
      simp [RootedTree.usesEdge, hs, ht, v.property]
    · have he : (liftTree T sel).outChan v = c := hv
      calc
        _ = (sel (M.channelArc ((liftTree T sel).outChan v))).val :=
          congrArg (fun c => (sel (M.channelArc c)).val) he.symm
        _ = (liftTree T sel).outChan v := selected_liftTree T sel v
        _ = c := he
  · rintro ⟨he, hc⟩
    have h : M.src c ≠ r ∧ T.parent (M.src c) = M.tgt c := by
      simpa [RootedTree.usesEdge] using he
    let v : {v : Fin N // v ≠ r} := ⟨M.src c, h.1⟩
    have ha : treeArc T v = M.channelArc c := Subtype.ext (Prod.ext rfl h.2)
    refine MultiRootedTree.multiUsesChan_iff.mpr ⟨v, ?_⟩
    change (sel (treeArc T v)).val = c
    rw [ha, hc]

private theorem sum_channels_used (T : MultiRootedTree M r) (u v : Fin N) :
    (∑ c ∈ M.channels u v, if T.multiUsesChan c then (1 : ℕ) else 0) =
      if T.toRootedTree.usesEdge (u, v) then 1 else 0 := by
  by_cases hu : u = r
  · subst u
    simp only [RootedTree.usesEdge_root, Bool.false_eq_true, ite_false]
    apply Finset.sum_eq_zero
    intro c hc
    have hs := (MultiDigraph.mem_channels.mp hc).1
    simp [MultiRootedTree.multiUsesChan, hs]
  · let a : {v : Fin N // v ≠ r} := ⟨u, hu⟩
    have hs (c : C) (hc : c ∈ M.channels u v) : T.multiUsesChan c = decide (T.outChan a = c) := by
      simp [MultiRootedTree.multiUsesChan, (MultiDigraph.mem_channels.mp hc).1, hu]
      rfl
    calc
      _ = ∑ c ∈ M.channels u v, if T.outChan a = c then (1 : ℕ) else 0 :=
        Finset.sum_congr rfl fun c hc => by simp only [hs c hc, decide_eq_true_eq]
      _ = _ := by
        simp [Finset.sum_ite_eq, T.src_outChan a, T.tgt_outChan a, a, RootedTree.usesEdge, hu]

private theorem edgeMultiset_project (σ : MultiTreeFamily M) (u v : Fin N) :
    edgeMultiset (fun r => (σ r).toRootedTree) (u, v) =
      ∑ c ∈ M.channels u v, multiEdgeMultiset σ c := by
  calc
    _ = ∑ r, (if (σ r).toRootedTree.usesEdge (u, v) then (1 : ℕ) else 0) :=
      (Finset.sum_boole _ _).symm
    _ = ∑ r, ∑ c ∈ M.channels u v, (if (σ r).multiUsesChan c then (1 : ℕ) else 0) :=
      Finset.sum_congr rfl fun r _ => (sum_channels_used (σ r) u v).symm
    _ = _ := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun c _ => Finset.sum_boole _ _

theorem liftFamily_isUniquelyConstructable {α : TreeFamily M.underlying}
    (hα : IsUniquelyConstructable M.underlying α) (sel : M.ChannelSelection) :
    MultiIsUniquelyConstructable M (liftFamily α sel) := by
  intro σ hmult
  have hproj : (fun r => (σ r).toRootedTree) = α := by
    apply hα
    funext e
    obtain ⟨u, v⟩ := e
    rw [edgeMultiset_project, hmult, ← edgeMultiset_project]
    rfl
  funext r
  apply MultiRootedTree.ext
  intro v
  let c := (σ r).outChan v
  have hc : 0 < multiEdgeMultiset σ c := Finset.card_pos.mpr
    ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (σ r).multiUsesChan_outChan v⟩⟩
  rw [hmult] at hc
  obtain ⟨k, hk⟩ := Finset.card_pos.mp hc
  have hsel := (usesChan_liftTree_iff (α k) sel c).mp (Finset.mem_filter.mp hk).2
  have ha : M.channelArc c = treeArc (α r) v := by
    exact (channelArc_outChan (σ r) v).trans (congrArg (fun T => treeArc T v) (congrFun hproj r))
  change c = (sel (treeArc (α r) v)).val
  rw [← ha, hsel.2]

private theorem multiFamilyWeight_edgeMultiset (W : C → ℝ) (σ : MultiTreeFamily M) :
    (∏ r, multiTreeWeight W (σ r)) = ∏ c, W c ^ multiEdgeMultiset σ c := by
  have htree (r : Fin N) : multiTreeWeight W (σ r) =
      ∏ c ∈ Finset.univ.filter (fun c => (σ r).multiUsesChan c), W c := by
    unfold multiTreeWeight
    refine Finset.prod_bij (fun v _ => (σ r).outChan v) (by simp) ?_ ?_ (by simp)
    · intro v _ u _ h
      exact Subtype.ext (((σ r).src_outChan v).symm.trans
        ((congrArg M.src h).trans ((σ r).src_outChan u)))
    · intro c hc
      obtain ⟨v, hv⟩ := MultiRootedTree.multiUsesChan_iff.mp (Finset.mem_filter.mp hc).2
      exact ⟨v, Finset.mem_univ _, hv⟩
  simp_rw [htree, Finset.prod_filter]
  rw [Finset.prod_comm]
  simp only [← Finset.prod_filter, Finset.prod_const, multiEdgeMultiset]

theorem multiIsDominant_implies_unique {α : MultiTreeFamily M} (hα : MultiIsDominant M α) :
    MultiIsUniquelyConstructable M α := by
  classical
  obtain ⟨W, hW, hmax⟩ := hα
  intro σ hmult
  by_contra hne
  have hex : ∃ r, σ r ≠ α r := by simpa only [funext_iff, not_forall] using hne
  have hlt : (∏ r, multiTreeWeight W (σ r)) < ∏ r, multiTreeWeight W (α r) := by
    refine Finset.prod_lt_prod₀ (fun r _ => Finset.prod_pos fun _ _ => hW _) ?_ ?_
    · intro r _
      by_cases h : σ r = α r
      · rw [h]
      · exact (hmax r _ h).le
    · obtain ⟨r, hr⟩ := hex
      exact ⟨r, Finset.mem_univ _, hmax r _ hr⟩
  rw [multiFamilyWeight_edgeMultiset, multiFamilyWeight_edgeMultiset, hmult] at hlt
  exact (lt_irrefl _) hlt

theorem liftFamily_isDominant {α : TreeFamily M.underlying} (hα : IsDominant M.underlying α)
    (sel : M.ChannelSelection) : MultiIsDominant M (liftFamily α sel) := by
  classical
  obtain ⟨V, hV, hmax⟩ := hα
  let W (c : C) : ℝ :=
    if (sel (M.channelArc c)).val = c then V (M.src c) (M.tgt c) else V (M.src c) (M.tgt c) / 2
  have hp (c : C) : 0 < V (M.src c) (M.tgt c) := hV _ _ ⟨c, rfl, rfl⟩
  have hw (c : C) : 0 < W c := by
    unfold W
    split
    · exact hp c
    · exact half_pos (hp c)
  have le_arc (c : C) : W c ≤ V (M.src c) (M.tgt c) := by
    unfold W
    split
    · exact le_rfl
    · exact (half_lt_self (hp c)).le
  have lift_weight {r : Fin N} (T : RootedTree M.underlying r) :
      multiTreeWeight W (liftTree T sel) = treeWeight V T := by
    rw [treeWeight_eq_prod_subtype]
    apply Finset.prod_congr rfl
    intro v _
    let U := liftTree T sel
    change W (U.outChan v) = V v (T.parent v)
    dsimp only [W]
    rw [ite_eq_left (selected_liftTree T sel v), U.src_outChan v, U.tgt_outChan v]
    rfl
  refine ⟨W, hw, fun r T hT => ?_⟩
  change T ≠ liftTree (α r) sel at hT
  change multiTreeWeight W T < multiTreeWeight W (liftTree (α r) sel)
  rw [lift_weight]
  have hle (v : {v : Fin N // v ≠ r}) : W (T.outChan v) ≤ V v (T.toRootedTree.parent v) := by
    simpa only [T.src_outChan, T.tgt_outChan] using le_arc (T.outChan v)
  by_cases hproj : T.toRootedTree = α r
  · have hv : ∃ v, T.outChan v ≠ (liftTree (α r) sel).outChan v := by
      by_contra! h
      exact hT (MultiRootedTree.ext h)
    obtain ⟨v, hv⟩ := hv
    have ht : (sel (M.channelArc (T.outChan v))).val ≠ T.outChan v := by
      rw [channelArc_outChan, hproj]
      exact Ne.symm hv
    rw [← hproj, treeWeight_eq_prod_subtype]
    refine Finset.prod_lt_prod₀ (fun v _ => hw _) (fun v _ => hle v) ⟨v, Finset.mem_univ _, ?_⟩
    dsimp only [W]
    rw [ite_eq_right ht, T.src_outChan v, T.tgt_outChan v]
    exact half_lt_self (hV _ _ (T.toRootedTree.valid_edge v v.property))
  · refine lt_of_le_of_lt ?_ (hmax r _ hproj)
    rw [treeWeight_eq_prod_subtype]
    exact Finset.prod_le_prod₀ (fun v _ => (hw _).le) (fun v _ => hle v)

private theorem centered_multiMixture (π : Fin N → ℝ) (θ : MultiTreeFamily M → ℝ)
    (H : MultiTreeFamily M → Fin N → ℝ) (r : Fin N) :
    (∑ σ, θ σ * H σ r) - (∑ k, π k * ∑ σ, θ σ * H σ k) =
      ∑ σ, θ σ * (H σ r - ∑ k, π k * H σ k) := by
  simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun k _ => by ring

theorem multiConjectureA_iff_multiConjectureB (M : MultiDigraph N C) (W : C → ℝ) :
    MultiConjectureA M W ↔ MultiConjectureB M W := by
  constructor
  · rintro ⟨θ, hθ, hP⟩
    refine ⟨θ, hθ, fun d r => ?_⟩
    have hF (k : Fin N) : MultiF_vec M W d k = ∑ σ, θ σ * MultiG_factor d σ k := by
      simp only [MultiF_vec, MultiG_factor, hP, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun c _ => by ring
    simpa only [MultiLogResponse, hF] using
      centered_multiMixture (multiSteadyState M W) θ (MultiG_factor d) r
  · rintro ⟨θ, hθ, hB⟩
    refine ⟨θ, hθ, fun r c => ?_⟩
    let d : C → ℝ := fun e => if e = c then 1 else 0
    have hr := hB d r
    have hs := hB d (M.src c)
    rw [MultiLogResponse, ← centered_multiMixture] at hr hs
    have hF (k : Fin N) : MultiF_vec M W d k = multiP_mat M W k c := by
      simp [MultiF_vec, d, mul_ite]
    have hG (σ : MultiTreeFamily M) (k : Fin N) : MultiG_factor d σ k = MultiM_mat σ k c := by
      simp [MultiG_factor, d, mul_ite]
    have hP : multiP_mat M W (M.src c) c = 0 := by simp [multiP_mat]
    have hM (σ : MultiTreeFamily M) : MultiM_mat σ (M.src c) c = 0 := by simp [MultiM_mat]
    simp only [hF, hG] at hr hs
    simp only [hP, hM, mul_zero, Finset.sum_const_zero] at hs
    linarith only [hr, hs]

theorem multiConjectureADom_to_A {W : C → ℝ} (h : MultiConjectureADom M W) :
    MultiConjectureA M W := by
  obtain ⟨θ, hn, hs, ht, hm⟩ := h
  exact ⟨θ, ⟨hn, fun α hα => hs α fun hd => hα (multiIsDominant_implies_unique hd), ht⟩, hm⟩

theorem multiConjectureA_to_C {W : C → ℝ} (h : MultiConjectureA M W) (d : C → ℝ) :
    MultiConjectureC M W d := by
  obtain ⟨θ, hθ, hm⟩ := (multiConjectureA_iff_multiConjectureB M W).mp h
  exact ⟨θ, hθ, hm d⟩

private theorem multiConjectures_of_A {W : C → ℝ} (h : MultiConjectureA M W) :
    MultiConjectureA M W ∧ MultiConjectureB M W ∧ ∀ d, MultiConjectureC M W d :=
  ⟨h, (multiConjectureA_iff_multiConjectureB M W).mp h, multiConjectureA_to_C h⟩

private def channelMass (W : C → ℝ) (a : M.Arc) (c : M.Channel a.val.1 a.val.2) : ℝ :=
  W c / M.aggRate W a.val.1 a.val.2

private theorem sum_channelMass {W : C → ℝ} (hW : ∀ c, 0 < W c) (a : M.Arc) :
    (∑ c, channelMass W a c) = 1 := by
  simp only [channelMass, ← Finset.sum_div, MultiDigraph.sum_channel]
  exact div_self (M.aggRate_pos hW a.property).ne'

private def selectionMass (W : C → ℝ) (sel : M.ChannelSelection) : ℝ :=
  ∏ a, channelMass W a (sel a)

private theorem selectionMass_nonneg {W : C → ℝ} (hW : ∀ c, 0 < W c)
    (sel : M.ChannelSelection) : 0 ≤ selectionMass W sel :=
  Finset.prod_nonneg fun a _ => div_nonneg (hW _).le (M.aggRate_pos hW a.property).le

private theorem sum_selectionMass {W : C → ℝ} (hW : ∀ c, 0 < W c) :
    (∑ sel : M.ChannelSelection, selectionMass W sel) = 1 := by
  classical
  simp only [selectionMass, ← Fintype.prod_sum (channelMass W), sum_channelMass hW,
    Finset.prod_const_one]

private theorem selectionMass_marginal {W : C → ℝ} (hW : ∀ c, 0 < W c) (c : C) :
    (∑ sel : M.ChannelSelection, if (sel (M.channelArc c)).val = c then selectionMass W sel else 0) =
      W c / M.aggRate W (M.src c) (M.tgt c) := by
  classical
  let a := M.channelArc c
  let x : M.Channel a.val.1 a.val.2 := ⟨c, MultiDigraph.mem_channels.mpr ⟨rfl, rfl⟩⟩
  have h (sel : M.ChannelSelection) : (sel a).val = c ↔ sel a = x := by
    change (sel a).val = x.val ↔ sel a = x
    exact Subtype.ext_iff.symm
  calc
    _ = ∑ sel : M.ChannelSelection, if sel a = x then ∏ i, channelMass W i (sel i) else 0 := by
      apply Finset.sum_congr rfl
      intro sel _
      change (if (sel a).val = c then selectionMass W sel else 0) = _
      simp only [h sel, selectionMass]
    _ = _ := by
      rw [sum_pi_eq_coordinate (channelMass W) a x]
      simp only [sum_channelMass hW, Finset.prod_const_one, mul_one]
      rfl

private theorem selectionMass_lift_marginal {W : C → ℝ} (hW : ∀ c, 0 < W c)
    (α : TreeFamily M.underlying) (r : Fin N) (c : C) :
    (∑ sel : M.ChannelSelection, selectionMass W sel * MultiM_mat (liftFamily α sel) r c) =
      (W c / M.aggRate W (M.src c) (M.tgt c)) * M_mat α r (M.src c, M.tgt c) := by
  by_cases h : (α r).usesEdge (M.src c, M.tgt c) = true
  · simpa only [MultiM_mat, liftFamily, usesChan_liftTree_iff, h, true_and, mul_ite, mul_one,
      mul_zero, M_mat, ite_true] using (selectionMass_marginal hW c)
  · simp [MultiM_mat, liftFamily, usesChan_liftTree_iff, h, M_mat]

/-- Push a simple-tree mixture and independent channel selections through the family lift. -/
private theorem lift_mixture {W : C → ℝ} (hW : ∀ c, 0 < W c)
    (S : MultiTreeFamily M → Prop) (θ : TreeFamily M.underlying → ℝ)
    (hn : ∀ α, 0 ≤ θ α) (ht : ∑ α, θ α = 1)
    (hs : ∀ α, θ α ≠ 0 → ∀ sel, S (liftFamily α sel))
    (hm : ∀ r e, P_mat M.underlying (M.aggRate W) r e = ∑ α, θ α * M_mat α r e) :
    ∃ Θ : MultiTreeFamily M → ℝ, (∀ σ, 0 ≤ Θ σ) ∧
      (∀ σ, ¬ S σ → Θ σ = 0) ∧ (∑ σ, Θ σ = 1) ∧
      ∀ r c, multiP_mat M W r c = ∑ σ, Θ σ * MultiM_mat σ r c := by
  classical
  let I := TreeFamily M.underlying × M.ChannelSelection
  let F (i : I) := liftFamily i.1 i.2
  let w (i : I) := θ i.1 * selectionMass W i.2
  let Θ (σ : MultiTreeFamily M) := ∑ i : I, if F i = σ then w i else 0
  have push (f : MultiTreeFamily M → ℝ) : (∑ σ, Θ σ * f σ) = ∑ i : I, w i * f (F i) := by
    simp only [Θ, Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => by simp
  refine ⟨Θ, fun σ => Finset.sum_nonneg fun i _ => ?_, fun σ hσ => ?_, ?_, fun r c => ?_⟩
  · split
    · exact mul_nonneg (hn i.1) (selectionMass_nonneg hW _)
    · exact le_rfl
  · apply Finset.sum_eq_zero
    intro i _
    split
    · rename_i he
      have hz : θ i.1 = 0 := by
        by_contra hne
        exact hσ (he ▸ hs i.1 hne i.2)
      simp [w, hz]
    · rfl
  · have hmass := push (fun _ => 1)
    simp only [mul_one] at hmass
    rw [hmass, Fintype.sum_prod_type]
    simpa only [w, ← Finset.mul_sum, sum_selectionMass hW, mul_one] using ht
  · rw [push, Fintype.sum_prod_type, multiP_mat_eq_agg M W hW, hm, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro α _
    simp only [F, w, mul_assoc, ← Finset.mul_sum, selectionMass_lift_marginal hW]
    ring

/-- Conjecture A lifts through parallel channels, giving the two response conjectures as well. -/
theorem multiConjectureA_of_underlying (M : MultiDigraph N C) (W : C → ℝ) (hW : ∀ c, 0 < W c)
    (h : ConjectureA M.underlying (M.aggRate W)) :
    MultiConjectureA M W ∧ MultiConjectureB M W ∧ ∀ d, MultiConjectureC M W d := by
  obtain ⟨θ, ⟨hn, hs, ht⟩, hm⟩ := h
  obtain ⟨Θ, hΘn, hΘs, hΘt, hΘm⟩ := lift_mixture hW (MultiIsUniquelyConstructable M)
    θ hn ht (fun α hα sel => liftFamily_isUniquelyConstructable (by
      by_contra hu
      exact hα (hs α hu)) sel) hm
  exact multiConjectures_of_A ⟨Θ, ⟨hΘn, hΘs, hΘt⟩, hΘm⟩

/-- The dominant mixture property is preserved by replacing arcs with parallel channels. -/
theorem multiConjectureADom_of_underlying (M : MultiDigraph N C) (W : C → ℝ)
    (hW : ∀ c, 0 < W c) (h : ConjectureADom M.underlying (M.aggRate W)) :
    MultiConjectureADom M W := by
  obtain ⟨θ, hn, hs, ht, hm⟩ := h
  exact lift_mixture hW (MultiIsDominant M) θ hn ht (fun α hα sel =>
    liftFamily_isDominant (by
      by_contra hd
      exact hα (hs α hd)) sel) hm

theorem multiConjectures_three_state_all_multigraphs (M : MultiDigraph 3 C) (W : C → ℝ)
    (hW : ∀ c, 0 < W c) (hc : ∀ u v, Relation.ReflTransGen M.underlying u v) :
    MultiConjectureA M W ∧ MultiConjectureB M W ∧ ∀ d, MultiConjectureC M W d :=
  multiConjectureA_of_underlying M W hW
    (conjectures_three_state_of_strongly_connected M.underlying_loopless hc
      (fun _ _ => M.aggRate_pos hW)).1

theorem multiConjectures_four_state_all_multigraphs (M : MultiDigraph 4 C) (W : C → ℝ)
    (hW : ∀ c, 0 < W c) (hc : ∀ u v, Relation.ReflTransGen M.underlying u v) :
    MultiConjectureA M W ∧ MultiConjectureB M W ∧ ∀ d, MultiConjectureC M W d :=
  multiConjectureA_of_underlying M W hW
    (conjectures_four_state_of_strongly_connected M.underlying M.underlying_loopless hc
      (M.aggRate W) (fun _ _ => M.aggRate_pos hW)).1

theorem multiConjectures_at_most_four_states (M : MultiDigraph N C) (hN : N ≤ 4) (W : C → ℝ)
    (hW : ∀ c, 0 < W c) (hc : ∀ u v, Relation.ReflTransGen M.underlying u v) :
    MultiConjectureA M W ∧ MultiConjectureB M W ∧ ∀ d, MultiConjectureC M W d :=
  multiConjectureA_of_underlying M W hW
    (((sharp_dimension_threshold_AB N).1.mp hN) M.underlying M.underlying_loopless hc
      (M.aggRate W) (fun _ _ => M.aggRate_pos hW)).1

theorem multiConjectures_bidirCycle_all_multigraphs (M : MultiDigraph N C) (hN : 3 ≤ N)
    (e : Equiv.Perm (Fin N)) (hCycle : M.underlying = relabelDigraph e (bidirCycle N))
    (W : C → ℝ) (hW : ∀ c, 0 < W c) :
    MultiConjectureA M W ∧ MultiConjectureB M W ∧ ∀ d, MultiConjectureC M W d := by
  have hb : BuiltFromCactusBlocks M.underlying :=
    hCycle.symm ▸ BuiltFromCactusBlocks.relabel e (.cycle N hN)
  exact multiConjectures_of_A (multiConjectureADom_to_A (multiConjectureADom_of_underlying M W hW
    (conjectureADom_of_cactus_blocks hb (M.aggRate W) (fun _ _ => M.aggRate_pos hW))))

/-- The underlying digraph may omit arcs of the bidirected cactus block construction. -/
theorem multiConjectures_cactus_all_multigraphs (M : MultiDigraph N C)
    {G : Fin N → Fin N → Prop} [DecidableRel G] (hCactus : BuiltFromCactusBlocks G)
    (hSub : ∀ u v, M.underlying u v → G u v) (W : C → ℝ) (hW : ∀ c, 0 < W c)
    (hc : ∀ u v, Relation.ReflTransGen M.underlying u v) :
    MultiConjectureA M W ∧ MultiConjectureB M W ∧ ∀ d, MultiConjectureC M W d :=
  multiConjectureA_of_underlying M W hW
    (conjectures_cactus_spanning_subgraph hCactus M.underlying hSub hc
      (M.aggRate W) (fun _ _ => M.aggRate_pos hW)).1

theorem multiConjectures_detailedBalance_all_multigraphs (M : MultiDigraph N C) (W : C → ℝ)
    (hW : ∀ c, 0 < W c) (hc : ∀ u v, Relation.ReflTransGen M.underlying u v)
    (hdb : DetailedBalance M.underlying (M.aggRate W)) :
    MultiConjectureA M W ∧ MultiConjectureB M W ∧ ∀ d, MultiConjectureC M W d := by
  have ha (u v : Fin N) : M.underlying u v → 0 < M.aggRate W u v := M.aggRate_pos hW
  have hsym (u v : Fin N) (huv : M.underlying u v) : M.underlying v u := by
    by_contra hvu
    have hz : M.aggRate W v u = 0 := by
      apply Finset.sum_eq_zero
      intro c hc
      exact (hvu ⟨c, MultiDigraph.mem_channels.mp hc⟩).elim
    obtain ⟨π, hπ, hflux⟩ := hdb
    have h := hflux u v huv
    rw [hz, mul_zero] at h
    exact (mul_pos (hπ u) (ha u v huv)).ne' h
  have hsum (r : Fin N) : 0 < treeSum M.underlying (M.aggRate W) r := by
    obtain ⟨T⟩ := trees_of_strongly_connected hc r
    exact Finset.sum_pos (fun U _ => Finset.prod_pos fun v hv =>
      ha v _ (U.valid_edge v (Finset.mem_erase.mp hv).1)) ⟨T, Finset.mem_univ _⟩
  exact multiConjectures_of_A (multiConjectureADom_to_A (multiConjectureADom_of_underlying M W hW
    (conjectureADom_detailedBalance hsym M.underlying_loopless ha hdb hsum)))

end

end FancherHorowitz
