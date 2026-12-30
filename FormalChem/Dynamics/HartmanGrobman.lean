module

public import Mathlib.Analysis.ODE.Gronwall
public import FormalChem.Dynamics.HartmanGrobman.Conjugacy

/-!
# Hartman–Grobman linearization

The product norm is the maximum of the stable and unstable norms. The stable
correction is propagated forward and the unstable correction backward. Banach
uniqueness gives inverse conjugacies for invertible discrete perturbations.
For a local vector field, coordinate truncation makes the remainder bounded
and globally Lipschitz. Grönwall estimates control its time-one map and its
displacement at intermediate times. Each contracting linear factor is
parametrized by its unique crossing of the unit sphere.

Reference: L. Perko, *Differential Equations and Dynamical Systems*, 3rd ed.,
§2.8 (2001).

## Physical Scope
- Quantities use the units and types declared by this module.
- Positivity and regularity hypotheses mark its admissible regime.
- Equations follow the stated coordinates and constitutive conventions.
- Results cover the finite or asymptotic regime in their hypotheses.
- Behavior outside those hypotheses is not inferred by these results.
-/

@[expose] public section

namespace FormalChem.Dynamics.HartmanGrobman

noncomputable section

open Set Filter Function
open scoped Topology

open scoped Matrix Matrix.Norms.Operator
open NormedSpace

private theorem block_contracts {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] {A : Matrix m m ℝ} {B : Matrix n n ℝ} (a : HyperbolicSplitting A B) :
    Contracts (matrixFlow A) a.rate ∧ Contracts (matrixFlow B).reverse a.rate := by
  constructor
  · exact ⟨a.rate_pos, fun t ht x => (Matrix.linfty_opNorm_mulVec _ _).trans
      (mul_le_mul_of_nonneg_right (a.stable t ht) (norm_nonneg x))⟩
  · exact ⟨a.rate_pos, fun t ht x => (Matrix.linfty_opNorm_mulVec _ _).trans
      (mul_le_mul_of_nonneg_right (a.unstable t ht) (norm_nonneg x))⟩

/-- Stable and unstable dimensions determine the time-preserving conjugacy class
of a real hyperbolic linear flow presented in split coordinates. -/
theorem conjugate_of_split_dimensions {m n p q : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]
    {A : Matrix m m ℝ} {B : Matrix n n ℝ} {C : Matrix p p ℝ} {D : Matrix q q ℝ}
    (a : HyperbolicSplitting A B) (b : HyperbolicSplitting C D)
    (hs : Fintype.card m = Fintype.card p) (hu : Fintype.card n = Fintype.card q) :
    ∃ h, Conjugates (productFlow (matrixFlow A) (matrixFlow B))
      (productFlow (matrixFlow C) (matrixFlow D)) h := by
  obtain ⟨s, h₁⟩ := conjugate_of_contracts (block_contracts a).1 (block_contracts b).1
    (by simpa using hs)
  obtain ⟨u, h₂⟩ := conjugate_of_contracts (block_contracts a).2 (block_contracts b).2
    (by simpa using hu)
  refine ⟨s.prodCongr u, fun t x => Prod.ext (h₁ t x.1) ?_⟩
  change u (matrixFlow B t x.2) = matrixFlow D t (u x.2)
  simpa using h₂ (-t) x.2

section Local

open BoundedContinuousFunction
open scoped BoundedContinuousFunction NNReal

variable {m n : Type*} [Fintype m] [Fintype n]
local notation "P" => (m → ℝ) × (n → ℝ)

/-- Coordinate truncation to a closed ball in the finite product sup norm. -/
private def clip {i : Type*} (r : ℝ) (x : i → ℝ) : i → ℝ :=
  fun j => min r (max (-r) (x j))

private theorem clip_lipschitz {i : Type*} [Fintype i] (r : ℝ) : LipschitzWith 1 (@clip i r) := by
  apply LipschitzWith.mk_one
  intro x y
  apply (dist_pi_le_iff dist_nonneg).mpr
  intro j
  have h := ((LipschitzWith.id.const_max (-r)).const_min r).dist_le_mul (x j) (y j)
  exact (by simpa [clip] using h : dist (clip r x j) (clip r y j) ≤ dist (x j) (y j)).trans
    (dist_le_pi_dist x y j)

private theorem clip_norm {i : Type*} [Fintype i] {r : ℝ} (hr : 0 ≤ r) (x : i → ℝ) :
    ‖clip r x‖ ≤ r := by
  apply (pi_norm_le_iff_of_nonneg hr).mpr
  intro j
  exact abs_le.mpr ⟨le_min (by linarith) (le_max_left _ _), min_le_left _ _⟩

private theorem clip_eq {i : Type*} [Fintype i] {r : ℝ} (hr : 0 ≤ r) {x : i → ℝ}
    (hx : ‖x‖ ≤ r) : clip r x = x := by
  funext j
  have h := abs_le.mp ((pi_norm_le_iff_of_nonneg hr).mp hx j : |x j| ≤ r)
  simp [clip, max_eq_right h.1, min_eq_right h.2]

/-- A local small Lipschitz remainder at the origin extends to a globally
bounded Lipschitz remainder of the same constant by coordinate truncation. -/
theorem bounded_cutoff {f : P → P} {k : ℝ≥0} {s : Set P} (hs : s ∈ 𝓝 0)
    (hf : LipschitzOnWith k f s) :
    ∃ (g : P →ᵇ P), LipschitzWith k g ∧ f =ᶠ[𝓝 0] g := by
  obtain ⟨r, hr, hrs⟩ := Metric.mem_nhds_iff.mp hs
  let b := r / 2
  have hb : 0 < b := half_pos hr
  let p (x : P) : P := (clip b x.1, clip b x.2)
  have hp (x : P) : ‖p x‖ ≤ b := max_le (clip_norm hb.le _) (clip_norm hb.le _)
  have mem (x : P) : p x ∈ s := by
    apply hrs
    simpa [Metric.mem_ball] using (hp x).trans_lt (half_lt_self hr)
  have lip : LipschitzWith 1 p := LipschitzWith.mk_one fun x y =>
    max_le_max ((clip_lipschitz b).dist_le_mul x.1 y.1 |>.trans_eq (one_mul _))
      ((clip_lipschitz b).dist_le_mul x.2 y.2 |>.trans_eq (one_mul _))
  have lip' : LipschitzWith k (f ∘ p) := LipschitzWith.of_dist_le_mul fun x y =>
    (hf.dist_le_mul _ (mem x) _ (mem y)).trans (mul_le_mul_of_nonneg_left (lip.dist_le_mul x y
      |>.trans_eq (one_mul _)) k.val_nonneg)
  have near (x : P) (hx : ‖x‖ ≤ b) : p x = x :=
    Prod.ext (clip_eq hb.le ((norm_fst_le _).trans hx)) (clip_eq hb.le ((norm_snd_le _).trans hx))
  have hzero : (0 : P) ∈ s := mem_of_mem_nhds hs
  let g := ofNormedAddCommGroup (f ∘ p) lip'.continuous (k * b + ‖f 0‖) fun x =>
    calc ‖f (p x)‖ ≤ dist (f (p x)) (f 0) + ‖f 0‖ := norm_le_norm_sub_add _ _
         _ ≤ k * b + ‖f 0‖ := by
            apply add_le_add_left
            exact (hf.dist_le_mul _ (mem x) _ hzero).trans (by
              rw [dist_zero_right]; exact mul_le_mul_of_nonneg_left (hp x) k.val_nonneg)
  refine ⟨g, lip', ?_⟩
  filter_upwards [Metric.ball_mem_nhds (0 : P) hb] with x hx
  change f x = f (p x)
  rw [near x (le_of_lt (by simpa [Metric.mem_ball] using hx))]

/-- For the split linear map with multipliers one quarter and four, a perturbation
of Lipschitz constant one quarter can collapse an interval. The stable block and
the inverse unstable block each have norm one quarter. -/
theorem noninjective_perturbation :
    ∃ g : (ℝ × ℝ) →ᵇ (ℝ × ℝ), LipschitzWith (1 / 4) g ∧
      ¬ Injective (fun x : ℝ × ℝ => (x.1 / 4, 4 * x.2) + g x) := by
  let c (x : ℝ) := min 1 (max (-1) x)
  have hc : LipschitzWith 1 c := (LipschitzWith.id.const_max _).const_min _
  let f (x : ℝ × ℝ) : ℝ × ℝ := ((-1 / 4) * c x.1, 0)
  have hf : LipschitzWith (1 / 4) f := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    change dist ((-1 / 4 : ℝ) * c x.1, (0 : ℝ)) ((-1 / 4 : ℝ) * c y.1, 0) ≤ _
    rw [dist_prod_same_right, Real.dist_eq, ← mul_sub, abs_mul]
    norm_num only [abs_of_neg (by norm_num : (-1 / 4 : ℝ) < 0), neg_div,
      neg_neg, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact ((hc.dist_le_mul _ _).trans_eq (one_mul _)).trans (le_max_left _ _)
  let g := ofNormedAddCommGroup f hf.continuous 1 (fun x => by
    have hc' : |c x.1| ≤ 1 := abs_le.mpr ⟨le_min (by norm_num) (le_max_left _ _), min_le_left _ _⟩
    change max ‖(-1 / 4 : ℝ) * c x.1‖ ‖(0 : ℝ)‖ ≤ 1
    rw [max_le_iff, Real.norm_eq_abs, abs_mul, norm_zero]
    norm_num
    linarith)
  refine ⟨g, hf, fun hinj => ?_⟩
  have he : ((0, 0) : ℝ × ℝ) = (1, 0) := hinj (by
    change ((0 / 4, 4 * 0) : ℝ × ℝ) + f (0, 0) = (1 / 4, 4 * 0) + f (1, 0)
    apply Prod.ext <;> norm_num [f, c])
  norm_num at he

private theorem unique_zero {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {q : ℝ≥0} (hq : q < 1) (A : W ≃L[ℝ] W) (hnorm : ‖A.toContinuousLinearMap‖ ≤ q)
    {x : W} (hx : A x = x) :
    x = 0 := by
  by_contra hne
  have small : (q : ℝ) < 1 := by exact_mod_cast hq
  have hh := (A.toContinuousLinearMap.le_opNorm x).trans_lt
      (mul_lt_of_lt_one_left (norm_pos_iff.mpr hne) (hnorm.trans_lt small))
  exact (lt_irrefl _ (hx ▸ hh))

/-- Local discrete linearization at a fixed point. Strict differentiability follows
from continuous differentiability near the point. -/
theorem local_discrete_conjugacy (S : (m → ℝ) ≃L[ℝ] (m → ℝ)) (U : (n → ℝ) ≃L[ℝ] (n → ℝ))
    (T : P → P) (fixed : T 0 = 0) (smooth : ContDiffAt ℝ 1 T 0)
    (deriv : HasFDerivAt T (S.prodCongr U).toContinuousLinearMap 0)
    (q : ℝ≥0) (hs : ‖S.toContinuousLinearMap‖ ≤ q) (hu : ‖U.symm.toContinuousLinearMap‖ ≤ q)
    (hq : q < 1) :
    ∃ h : P ≃ₜ P, h 0 = 0 ∧ ∀ᶠ x in 𝓝 0, h (T x) = S.prodCongr U (h x) := by
  let L := S.prodCongr U
  rcases L.subsingleton_or_nnNorm_symm_pos with hsub | hn
  · exact ⟨Homeomorph.refl _, rfl, Eventually.of_forall fun _ => hsub.elim _ _⟩
  obtain ⟨k, hk, hk'⟩ := exists_between (lt_min (tsub_pos_of_lt hq) (inv_pos.mpr hn))
  have hqk : q + k < 1 := by
    have h := (lt_min_iff.mp hk').1
    rw [lt_tsub_iff_left] at h
    exact h
  obtain ⟨s, hsn, happ⟩ := (smooth.hasStrictFDerivAt deriv one_ne_zero).approximates_deriv_on_nhds
    (Or.inr hk)
  obtain ⟨g, hg, hagree⟩ := bounded_cutoff hsn happ.lipschitzOnWith
  let H (x : P) := L x + g x
  obtain ⟨h, _, _, _, _, hc⟩ := discrete_conjugacy_of_small_lipschitz S U g q k hs hu hg hqk
    (lt_min_iff.mp hk').2
  change Semiconj h H L at hc
  have agrees : ∀ᶠ x in 𝓝 0, T x = H x := by
    filter_upwards [hagree] with x hx
    change T x - L x = g x at hx
    change T x = L x + g x
    rw [← hx]; abel
  have hfix : L (h 0) = h 0 := by
    rw [← hc.eq, ← agrees.self_of_nhds, fixed]
  have hu' : U (h 0).2 = (h 0).2 := congrArg Prod.snd hfix
  refine ⟨h, Prod.ext (unique_zero hq S hs (congrArg Prod.fst hfix))
    (unique_zero hq U.symm hu ((congrArg U.symm hu').symm.trans (U.symm_apply_apply _))), ?_⟩
  filter_upwards [agrees] with x hx
  rw [hx, hc.eq]

/-- Grönwall on the segment joining zero and either sign of time. -/
private theorem symmetric_bound {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f d : ℝ → V} {t K ε : ℝ}
    (hd : ∀ s, |s| ≤ |t| → HasDerivAt f (d s) s)
    (hb : ∀ s, |s| ≤ |t| → ‖d s‖ ≤ K * ‖f s‖ + ε) :
    ‖f t‖ ≤ gronwallBound ‖f 0‖ K ε |t| := by
  have forward (a : ℝ) (ha : 0 ≤ a) (u v : ℝ → V)
      (hu : ∀ s ∈ Icc 0 a, HasDerivAt u (v s) s)
      (hv : ∀ s ∈ Icc 0 a, ‖v s‖ ≤ K * ‖u s‖ + ε) :
      ‖u a‖ ≤ gronwallBound ‖u 0‖ K ε a := by
    simpa using norm_le_gronwallBound_of_norm_deriv_right_le
      (HasDerivAt.continuousOn hu)
      (fun s hs => (hu s (Ico_subset_Icc_self hs)).hasDerivWithinAt)
      le_rfl (fun s hs => hv s (Ico_subset_Icc_self hs)) a ⟨ha, le_rfl⟩
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht]
    have h s (hs : s ∈ Icc 0 t) : |s| ≤ |t| := by
      simpa [abs_of_nonneg hs.1, abs_of_nonneg ht] using hs.2
    exact forward t ht f d (fun s hs => hd s (h s hs)) (fun s hs => hb s (h s hs))
  · have h s (hs : s ∈ Icc 0 (-t)) : |-s| ≤ |t| := by
      simpa [abs_of_nonneg hs.1, abs_of_nonpos ht] using hs.2
    have he := forward (-t) (neg_nonneg.mpr ht) (fun s => f (-s)) (fun s => -d (-s))
      (fun s hs => by simpa [Function.comp_def] using (hd _ (h s hs)).scomp s (hasDerivAt_neg s))
      (fun s hs => by simpa using hb _ (h s hs))
    simpa [abs_of_nonpos ht] using he

private theorem solution_on_interval (v : P → P) (K : ℝ≥0) (lip : LipschitzWith K v)
    (zero : v 0 = 0) (x : P) (T : ℝ) (hT : 0 < T) :
    ∃ y : ℝ → P, y 0 = x ∧ ∀ t ∈ Ioo (-T) T, HasDerivAt y (v (y t)) t := by
  let b := ‖x‖ * Real.exp (K * T) + 1
  have hb : 0 < b := by dsimp [b]; positivity
  let p (z : P) : P := (clip b z.1, clip b z.2)
  have hp (z : P) : ‖p z‖ ≤ b := max_le (clip_norm hb.le _) (clip_norm hb.le _)
  have near (z : P) (hz : ‖z‖ ≤ b) : p z = z :=
    Prod.ext (clip_eq hb.le ((norm_fst_le _).trans hz)) (clip_eq hb.le ((norm_snd_le _).trans hz))
  have plip : LipschitzWith 1 p := LipschitzWith.mk_one fun z w =>
    max_le_max ((clip_lipschitz b).dist_le_mul z.1 w.1 |>.trans_eq (one_mul _))
      ((clip_lipschitz b).dist_le_mul z.2 w.2 |>.trans_eq (one_mul _))
  have vlip : LipschitzWith K (v ∘ p) := by simpa using lip.comp plip
  have vn (z : P) : ‖v z‖ ≤ K * ‖z‖ := by simpa [zero] using lip.dist_le_mul z 0
  have pn (z : P) : ‖p z‖ ≤ ‖z‖ := by
    simpa [near 0 (by simpa using hb.le)] using plip.dist_le_mul z 0
  let L : ℝ≥0 := ⟨K * b, mul_nonneg K.val_nonneg hb.le⟩
  let τ : Icc (-T) T := ⟨0, by constructor <;> linarith⟩
  have pic : IsPicardLindelof (fun _ => v ∘ p) τ x (L * T.toNNReal) 0 L K := by
    refine ⟨fun _ _ => vlip.lipschitzOnWith, fun _ _ => continuousOn_const,
      fun _ _ z _ => (vn _).trans (mul_le_mul_of_nonneg_left (hp z) K.val_nonneg), ?_⟩
    simp [τ, Real.toNNReal_of_nonneg hT.le]
  obtain ⟨y, hy, hdy⟩ := pic.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  have der (t : ℝ) (ht : t ∈ Ioo (-T) T) : HasDerivAt y (v (p (y t))) t :=
    (hdy t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  refine ⟨y, hy, fun t ht => ?_⟩
  have habs : |t| < T := abs_lt.mpr ht
  have he := symmetric_bound (t := t) (K := K) (ε := 0)
    (fun s hs => der s (abs_lt.mp (hs.trans_lt habs)))
    (fun s _ => by simpa using (vn (p (y s))).trans (mul_le_mul_of_nonneg_left (pn _) K.val_nonneg))
  rw [gronwallBound_ε0, show y 0 = x from hy] at he
  have hbound : ‖y t‖ ≤ b := by
    apply he.trans
    calc ‖x‖ * Real.exp (K * |t|) ≤ ‖x‖ * Real.exp (K * T) := by gcongr
         _ ≤ _ := by dsimp [b]; linarith
  simpa [near _ hbound] using der t ht

private theorem global_trajectory (v : P → P) (K : ℝ≥0) (lip : LipschitzWith K v)
    (zero : v 0 = 0) (x : P) :
    ∃ y : ℝ → P, y 0 = x ∧ ∀ t, HasDerivAt y (v (y t)) t := by
  have h (r : ℝ) := solution_on_interval v K lip zero x (|r| + 1) (by positivity)
  choose y init der using h
  let I (r : ℝ) := Ioo (-(|r| + 1)) (|r| + 1)
  have mem (r : ℝ) : r ∈ I r := abs_lt.mp (by linarith : |r| < |r| + 1)
  have agree (r s t : ℝ) (hr : t ∈ I r) (hs : t ∈ I s) : y r t = y s t := by
    let a := min (|r| + 1) (|s| + 1)
    have pos : 0 < a := lt_min (by positivity) (by positivity)
    have sub₁ : Ioo (-a) a ⊆ I r := Ioo_subset_Ioo (neg_le_neg (min_le_left ..)) (min_le_left ..)
    have sub₂ : Ioo (-a) a ⊆ I s := Ioo_subset_Ioo (neg_le_neg (min_le_right ..)) (min_le_right ..)
    exact ODE_solution_unique_of_mem_Ioo (s := fun _ => univ)
      (fun _ _ => lip.lipschitzOnWith) (show 0 ∈ Ioo (-a) a from ⟨neg_lt_zero.mpr pos, pos⟩)
      (fun z hz => ⟨der r z (sub₁ hz), trivial⟩) (fun z hz => ⟨der s z (sub₂ hz), trivial⟩)
      ((init r).trans (init s).symm) (abs_lt.mp (lt_min (abs_lt.mpr hr) (abs_lt.mpr hs)))
  refine ⟨fun t => y t t, init 0, fun t => ?_⟩
  apply (der t t (mem t)).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds (mem t)] with z hz
  exact agree z t z (mem z) hz

private theorem global_flow (v : P → P) (K : ℝ≥0) (lip : LipschitzWith K v) (zero : v 0 = 0) :
    ∃ Φ : Flow ℝ P, ∀ x t, HasDerivAt (Φ · x) (v (Φ t x)) t := by
  choose y init der using global_trajectory v K lip zero
  have law (a b : ℝ) (x : P) : y x (a + b) = y (y x b) a := by
    have he := ODE_solution_unique_univ (s := fun _ => univ) (v := fun _ => v)
      (t₀ := 0) (f := fun s => y x (s + b)) (g := y (y x b))
      (fun _ => lip.lipschitzOnWith)
      (fun t => ⟨by simpa [Function.comp_def] using
        (der x (t + b)).scomp t ((hasDerivAt_id t).add_const b), trivial⟩)
      (fun t => ⟨der _ t, trivial⟩) (by simp [init])
    exact congrFun he a
  have distLE (x z : P) (t : ℝ) :
      dist (y x t) (y z t) ≤ Real.exp (K * |t|) * dist x z := by
    have he := symmetric_bound (f := fun t => y x t - y z t) (K := K) (ε := 0)
      (fun s _ => (der x s).sub (der z s))
      (fun s _ => by simpa [dist_eq_norm] using lip.dist_le_mul (y x s) (y z s)) (t := t)
    simpa [dist_eq_norm, init, gronwallBound_ε0, mul_comm] using he
  refine ⟨⟨fun t x => y x t, ?_, law, init⟩, der⟩
  apply continuous_iff_continuousAt.mpr
  rintro ⟨t, x⟩
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  have hc : Continuous (fun z : ℝ × P => Real.exp (K * |z.1|) * dist z.2 x +
      dist (y x z.1) (y x t)) := by
    have cy : Continuous (y x) := continuous_iff_continuousAt.mpr fun s => (der x s).continuousAt
    fun_prop
  change Tendsto (fun z : ℝ × P => dist (y z.2 z.1) (y x t)) (𝓝 (t, x)) (𝓝 0)
  apply squeeze_zero (fun _ => dist_nonneg) (fun z : ℝ × P =>
    (dist_triangle (y z.2 z.1) (y x z.1) (y x t)).trans
      (add_le_add_left (distLE _ _ _) _))
  simpa using hc.continuousAt (x := (t, x)) |>.tendsto

private def growthFactor (K : ℝ≥0) : ℝ≥0 :=
  ⟨Real.exp K / K * (Real.exp K - 1), by
    apply mul_nonneg (by positivity)
    exact sub_nonneg.mpr (Real.one_le_exp K.val_nonneg)⟩

private theorem cutoff_flow_estimates (A : P →L[ℝ] P) (Ψ : Flow ℝ P)
    (lin : ∀ x t, HasDerivAt (Ψ · x) (A (Ψ t x)) t)
    (g : P →ᵇ P) {k K : ℝ≥0} (hg : LipschitzWith k g) (hK : 0 < K)
    (ha : ‖A‖ ≤ K) (hv : LipschitzWith K (fun x => A x + g x))
    (Φ : Flow ℝ P) (sol : ∀ x t, HasDerivAt (Φ · x) (A (Φ t x) + g (Φ t x)) t) :
    (∀ t, ∃ C : ℝ, ∀ x, ‖Φ t x - Ψ t x‖ ≤ C) ∧
    LipschitzWith (k * growthFactor K) (fun x => Φ 1 x - Ψ 1 x) := by
  have operator (z : P) : ‖A z‖ ≤ K * ‖z‖ := (A.le_opNorm z).trans
    (mul_le_mul_of_nonneg_right ha (norm_nonneg z))
  constructor
  · intro t
    refine ⟨gronwallBound 0 K ‖g‖ |t|, fun x => ?_⟩
    have he := symmetric_bound (f := fun s => Φ s x - Ψ s x) (K := K) (ε := ‖g‖) (t := t)
      (fun s _ => (sol x s).sub (lin x s)) (fun s _ => by
        rw [add_sub_right_comm, ← map_sub]
        exact norm_add_le_of_le (operator _) (g.norm_coe_le_norm _))
    simpa using he
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    have bound (s : ℝ) (hs : |s| ≤ 1) : dist (Φ s x) (Φ s y) ≤ Real.exp K * dist x y := by
      have he := symmetric_bound (f := fun s => Φ s x - Φ s y) (t := s) (K := K) (ε := 0)
        (fun t _ => (sol x t).sub (sol y t)) (fun t _ => by
          simpa only [add_zero, ← dist_eq_norm] using hv.dist_le_mul (Φ t x) (Φ t y))
      rw [gronwallBound_ε0, Flow.map_zero_apply, Flow.map_zero_apply, ← dist_eq_norm,
        ← dist_eq_norm, mul_comm] at he
      exact he.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by
        simpa using mul_le_mul_of_nonneg_left hs K.val_nonneg)) dist_nonneg)
    let d (s : ℝ) := (Φ s x - Ψ s x) - (Φ s y - Ψ s y)
    have hd (s : ℝ) : HasDerivAt d (A (d s) + (g (Φ s x) - g (Φ s y))) s := by
      convert ((sol x s).sub (lin x s)).sub ((sol y s).sub (lin y s)) using 1
      dsimp [d]; simp only [map_sub]; abel
    have he := symmetric_bound (t := 1) (K := K) (ε := k * (Real.exp K * dist x y))
      (fun s _ => hd s) (fun s hs => norm_add_le_of_le (operator _) (by
        rw [← dist_eq_norm]
        exact (hg.dist_le_mul _ _).trans
          (mul_le_mul_of_nonneg_left (bound s (by simpa using hs)) k.val_nonneg)))
    have h₀ : d 0 = 0 := by simp [d]
    rw [h₀, norm_zero, gronwallBound_of_K_ne_0 (NNReal.coe_ne_zero.mpr hK.ne'), abs_one] at he
    change ‖d 1‖ ≤ (k : ℝ) * _ * dist x y
    calc ‖d 1‖ ≤ _ := he
         _ = _ := by simp [growthFactor]; ring

private theorem extended_flow (v : P → P) (A : P →L[ℝ] P) (Ψ : Flow ℝ P)
    (lin : ∀ x t, HasDerivAt (Ψ · x) (A (Ψ t x)) t)
    (linear : ∀ t, ∃ R : P →L[ℝ] P, ∀ x, Ψ t x = R x)
    (S : (m → ℝ) ≃L[ℝ] (m → ℝ)) (U : (n → ℝ) ≃L[ℝ] (n → ℝ))
    (one : ∀ x, Ψ 1 x = S.prodCongr U x) (q : ℝ≥0) (hq : q < 1)
    (hs : ‖S.toContinuousLinearMap‖ ≤ q) (hu : ‖U.symm.toContinuousLinearMap‖ ≤ q)
    (zero : v 0 = 0) (smooth : ContDiffAt ℝ 1 v 0) (deriv : HasFDerivAt v A 0) :
    ∃ (Φ : Flow ℝ P) (h : P ≃ₜ P) (N : Set P) (w : P → P) (K : ℝ≥0),
      Conjugates Φ Ψ h ∧ IsOpen N ∧ 0 ∈ N ∧ EqOn v w N ∧ LipschitzWith K w ∧
      (∀ x t, HasDerivAt (Φ · x) (w (Φ t x)) t) := by
  let K := ‖A‖₊ + 1
  let C := growthFactor K
  have hp : 0 < C + 1 := by positivity
  obtain ⟨k, hk, hk'⟩ := exists_between (lt_min zero_lt_one (div_pos (tsub_pos_of_lt hq) hp))
  have hsmall : q + k * C < 1 := by
    apply lt_tsub_iff_left.mp
    exact (mul_le_mul_of_nonneg_left (le_self_add : C ≤ C + 1) k.val_nonneg).trans_lt
      ((lt_div_iff₀ hp).mp (lt_min_iff.mp hk').2)
  obtain ⟨s, hsn, happ⟩ := (smooth.hasStrictFDerivAt deriv one_ne_zero).approximates_deriv_on_nhds
    (Or.inr hk)
  obtain ⟨g, hg, agree⟩ := bounded_cutoff hsn happ.lipschitzOnWith
  let w (x : P) := A x + g x
  have near : v =ᶠ[𝓝 0] w := by
    filter_upwards [agree] with x hx
    change v x - A x = g x at hx
    change v x = A x + g x
    rw [← hx]; abel
  have lip : LipschitzWith K w := by
    exact (A.lipschitzWith.add hg).weaken (add_le_add_right (lt_min_iff.mp hk').1.le _)
  obtain ⟨Φ, sol⟩ := global_flow w K lip (near.self_of_nhds.symm.trans zero)
  obtain ⟨bd, small⟩ := cutoff_flow_estimates A Ψ lin g hg (by dsimp [K]; positivity)
    (show ‖A‖ ≤ (K : ℝ) by dsimp [K]; simp) lip Φ sol
  obtain ⟨M, hM⟩ := bd 1
  let f := ofNormedAddCommGroup (fun x => Φ 1 x - Ψ 1 x) small.continuous M hM
  choose R hR using linear
  obtain ⟨h, hc, _⟩ := flow_conjugacy S U Φ Ψ R hR one f (fun x => by
    change Φ 1 x = S.prodCongr U x + (Φ 1 x - Ψ 1 x)
    rw [← one]; abel) (fun t _ => bd t) q (k * C) hs hu small hsmall
  obtain ⟨N, hNs, hN, h0⟩ := mem_nhds_iff.mp near
  exact ⟨Φ, h, N, w, K, hc, hN, h0, fun x hx => hNs hx, lip, sol⟩

private def matrixTimeEquiv {i : Type*} [Fintype i] [DecidableEq i] (A : Matrix i i ℝ) (t : ℝ) :
    (i → ℝ) ≃L[ℝ] (i → ℝ) :=
  { (matrixFlow A).toHomeomorph t with
    map_add' := Matrix.mulVec_add _
    map_smul' := fun c x => Matrix.mulVec_smul _ c x }

/-- The derivative of the vector field in invariant stable and unstable coordinates. -/
def splitGenerator (A : Matrix m m ℝ) (B : Matrix n n ℝ) : P →L[ℝ] P :=
  A.mulVecLin.toContinuousLinearMap.prodMap B.mulVecLin.toContinuousLinearMap

/-- Local Hartman–Grobman at the origin of a continuously differentiable vector field
with an exponentially hyperbolic splitting. The conjugacy sends every solution segment
in the neighborhood to the linear solution with the same time parameter. Conversely,
the inverse image of each linear trajectory solves the original ODE while in the neighborhood. -/
theorem local_flow_conjugacy [DecidableEq m] [DecidableEq n]
    (A : Matrix m m ℝ) (B : Matrix n n ℝ) (a : HyperbolicSplitting A B)
    (v : P → P) (zero : v 0 = 0) (smooth : ContDiffAt ℝ 1 v 0)
    (deriv : HasFDerivAt v (splitGenerator A B) 0) :
    let Ψ := productFlow (matrixFlow A) (matrixFlow B)
    ∃ (h : P ≃ₜ P) (N : Set P), IsOpen N ∧ 0 ∈ N ∧ h 0 = 0 ∧
      (∀ (γ : ℝ → P) (l r s t : ℝ), s ∈ Ioo l r → t ∈ Ioo l r →
        (∀ b ∈ Ioo l r, γ b ∈ N ∧ HasDerivAt γ (v (γ b)) b) →
        h (γ t) = Ψ (t - s) (h (γ s))) ∧
      (∀ (x : P) (t : ℝ), h.symm (Ψ t x) ∈ N →
        HasDerivAt (fun b => h.symm (Ψ b x)) (v (h.symm (Ψ t x))) t) := by
  let Ψ := productFlow (matrixFlow A) (matrixFlow B)
  let S := matrixTimeEquiv A 1
  let U := matrixTimeEquiv B 1
  let q : ℝ≥0 := ⟨Real.exp (-a.rate), (Real.exp_pos _).le⟩
  have hq : q < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr a.rate_pos)
  have hs : ‖S.toContinuousLinearMap‖ ≤ q := by
    apply S.toContinuousLinearMap.opNorm_le_bound q.val_nonneg
    intro x
    change ‖matrixFlow A 1 x‖ ≤ Real.exp (-a.rate) * ‖x‖
    simpa using (block_contracts a).1.2 1 zero_le_one x
  have hu : ‖U.symm.toContinuousLinearMap‖ ≤ q := by
    apply U.symm.toContinuousLinearMap.opNorm_le_bound q.val_nonneg
    intro x
    change ‖matrixFlow B (-1) x‖ ≤ Real.exp (-a.rate) * ‖x‖
    simpa using (block_contracts a).2.2 1 zero_le_one x
  have lin (x : P) (t : ℝ) : HasDerivAt (Ψ · x) (splitGenerator A B (Ψ t x)) t :=
    (Chemlib.Dynamics.LinearSystems.trajectory_hasDerivAt A x.1 t).prodMk
      (Chemlib.Dynamics.LinearSystems.trajectory_hasDerivAt B x.2 t)
  obtain ⟨Φ, h, N, w, K, hc, hN, h₀, agree, lip, sol⟩ := extended_flow v (splitGenerator A B) Ψ
    lin (fun t => ⟨((matrixTimeEquiv A t).prodCongr (matrixTimeEquiv B t)).toContinuousLinearMap,
      fun _ => rfl⟩) S U (fun _ => rfl) q hq hs hu zero smooth deriv
  have origin : ∀ t, Φ t 0 = 0 := by
    have hw : w 0 = 0 := (agree h₀).symm.trans zero
    have he := ODE_solution_unique_univ (s := fun _ => univ) (v := fun _ => w)
      (f := (Φ · 0)) (g := fun _ => 0) (t₀ := 0) (fun _ => lip.lipschitzOnWith)
      (fun t => ⟨sol 0 t, trivial⟩)
        (fun t => ⟨by simpa only [hw] using hasDerivAt_const t (0 : P), trivial⟩)
      (Φ.map_zero_apply 0)
    exact congrFun he
  have hfixed : S.prodCongr U (h 0) = h 0 := by
    change Ψ 1 (h 0) = h 0
    rw [← hc, origin]
  have uf : U (h 0).2 = (h 0).2 := congrArg Prod.snd hfixed
  have invf : U.symm (h 0).2 = (h 0).2 := (congrArg U.symm uf).symm.trans (U.symm_apply_apply _)
  refine ⟨h, N, hN, h₀, Prod.ext (unique_zero hq S hs (congrArg Prod.fst hfixed))
    (unique_zero hq U.symm hu invf), ?_, ?_⟩
  · intro γ l r s t hsl htl seg
    have d (b : ℝ) : HasDerivAt (fun b => Φ (b - s) (γ s)) (w (Φ (b - s) (γ s))) b := by
      simpa [Function.comp_def] using (sol (γ s) (b - s)).scomp b ((hasDerivAt_id b).sub_const s)
    have he := ODE_solution_unique_of_mem_Ioo (v := fun _ => w) (s := fun _ => univ)
      (fun _ _ => lip.lipschitzOnWith) hsl (f := γ) (g := fun b => Φ (b - s) (γ s))
      (fun b hb => ⟨(agree (seg b hb).1) ▸ (seg b hb).2, trivial⟩)
      (fun b _ => ⟨d b, trivial⟩) (by simp) htl
    exact (congrArg h he).trans (hc _ _)
  · intro x t ht
    have he (b : ℝ) : h.symm (Ψ b x) = Φ b (h.symm x) := hc.symm b x
    change h.symm (Ψ t x) ∈ N at ht
    change HasDerivAt (fun b => h.symm (Ψ b x)) (v (h.symm (Ψ t x))) t
    simp_rw [he] at ht ⊢
    rw [agree ht]
    exact sol _ _

end Local

end

end FormalChem.Dynamics.HartmanGrobman
