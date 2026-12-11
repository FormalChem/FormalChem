import Conjectures.LowerEndotacticPersistence.Defs
import Conjectures.LowerEndotacticPersistence.LowerEndotactic
import Conjectures.LowerEndotacticPersistence.CaratheodoryMono
import GAC.Persistence.Approximation.Gluing.FullExistence
import GAC.Persistence.Approximation.Uniform.FromFullCertificates
import GAC.Persistence.Asymptotics.SignMargins
import GAC.Persistence.Barrier.ConstantBranch
import GAC.Persistence.Barrier.Construction

namespace LowerEndotacticPersistence

open MeasureTheory Filter Set
open GAC.Persistence (dot PositiveState AffineActive)
open GAC.Persistence.Affine
open GAC.Persistence.Barrier (coordinateDirection dot_coordinateDirection)
open scoped Topology

noncomputable section

variable {d : ℕ}

private def rateFactor {N : RealReactionNetwork d} (S : ℝ) (e : Reaction N) : ℝ :=
  S ^ ((∑ i, e.val.1 i) - 1)

private theorem scaled_rate_box (N : RealReactionNetwork d) {S a b : ℝ}
    (hS : 0 < S) (ha : 0 < a) (hab : a ≤ b) :
    ∃ lo hi : ℝ, 0 < lo ∧ lo ≤ hi ∧ ∀ κ, IsAdmissibleRateHistory N a b κ →
      IsAdmissibleRateHistory N lo hi (fun t e => κ t e * rateFactor S e) := by
  classical
  let f := rateFactor (N := N) S
  let s := insert 1 (Finset.univ.image f)
  have hs : s.Nonempty := Finset.insert_nonempty _ _
  have hmem (e : Reaction N) : f e ∈ s :=
    Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ e))
  have hpos (z) (hz : z ∈ s) : 0 < z := by
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact zero_lt_one
    obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hz
    exact Real.rpow_pos_of_pos hS _
  have hmin := hpos _ (s.min'_mem hs)
  have hle := mul_le_mul hab (s.min'_le_max' hs) hmin.le (ha.le.trans hab)
  refine ⟨a * s.min' hs, b * s.max' hs, mul_pos ha hmin, hle, fun κ hκ =>
    ⟨mul_pos ha hmin, hle, fun e => (hκ.2.2.1 e).mul_const _, ?_⟩⟩
  filter_upwards [hκ.2.2.2] with t ht ht₀ e
  obtain ⟨hl, hu⟩ := ht ht₀ e
  exact ⟨mul_le_mul hl (s.min'_le _ (hmem e)) hmin.le (ha.le.trans hl),
    mul_le_mul hu (s.le_max' _ (hmem e)) (hpos _ (hmem e)).le (ha.le.trans hab)⟩

private theorem scaled_solution {N : RealReactionNetwork d} {S : ℝ} (hS : 0 < S)
    {κ : ℝ → Reaction N → ℝ} {x₀ : Fin d → ℝ} {x : ℝ → Fin d → ℝ}
    (hx : IsCaratheodorySolution N κ x₀ x) :
    IsCaratheodorySolution N (fun t e => κ t e * rateFactor S e)
      (fun i => x₀ i / S) (fun t i => x t i / S) := by
  let w t := realMassAction N (fun e => κ t e * rateFactor S e) (fun i => x t i / S)
  have hw (t : ℝ) (ht : 0 ≤ t) (i : Fin d) : w t i = realMassAction N (κ t) (x t) i / S := by
    unfold w realMassAction
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro e _
    change κ t e * S ^ ((∑ j, e.val.1 j) - 1) * _ * _ = _
    rw [realMonomial_div_const (hx.2.1 t ht) hS e.val.1, Real.rpow_sub hS, Real.rpow_one]
    ring
  refine ⟨by simp only [hx.1], fun t ht i => div_pos (hx.2.1 t ht i) hS, ?_, ?_⟩
  · intro T hT i
    apply ((hx.2.2.1 T hT i).div_const S).congr_uIoo
    intro t ht
    exact (hw t (uIoo_of_le hT ▸ ht).1.le i).symm
  · intro t ht i
    change x t i / S = x₀ i / S + ∫ τ in (0 : ℝ)..t, w τ i
    rw [intervalIntegral.integral_congr (g := fun τ => realMassAction N (κ τ) (x τ) i / S)
      (fun τ hτ => hw τ (uIcc_of_le ht ▸ hτ).1 i), intervalIntegral.integral_div,
      ← add_div, ← hx.2.2.2 t ht i]

/-- Coordinate comparisons detect a nonzero slope. Source comparisons control monomial ratios. -/
def comparisonDirections (N : RealReactionNetwork d) : Finset (Fin d → ℝ) := by
  classical
  exact Finset.univ.image coordinateDirection ∪
    ((complexes N).product (complexes N)).image (fun yz => yz.1 - yz.2)

private theorem coordinate_mem (N : RealReactionNetwork d) (i : Fin d) :
    coordinateDirection i ∈ comparisonDirections N := by
  classical
  exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))

private theorem source_diff_mem {N : RealReactionNetwork d} (e f : Reaction N) :
    e.val.1 - f.val.1 ∈ comparisonDirections N := by
  classical
  have hsrc (j : Reaction N) : j.val.1 ∈ complexes N :=
    Finset.mem_union_left _ (Finset.mem_image_of_mem Prod.fst j.property)
  exact Finset.mem_union_right _ (Finset.mem_image.mpr
    ⟨(e.val.1, f.val.1), Finset.mem_product.mpr ⟨hsrc e, hsrc f⟩, rfl⟩)

private theorem dot_field (N : RealReactionNetwork d) (k : Reaction N → ℝ) (x r : Fin d → ℝ) :
    dot r (realMassAction N k x) = ∑ e, k e * realMonomial x e.val.1 * dot r (rxnVec e) := by
  simp only [dot, realMassAction, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun i _ => by ring

/-- A single favorable reaction covers the sum of all adverse fluxes at this slope. -/
private theorem exists_drift_ratio {N : RealReactionNetwork d} (hN : IsLowerEndotactic N)
    {r : Fin d → ℝ} (hr : ∀ i, 0 ≤ r i) {lo hi : ℝ} (hlo : 0 < lo) (hlh : lo ≤ hi) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : Fin d → ℝ) (k : Reaction N → ℝ) (q : ℝ),
      (∀ e, lo ≤ k e ∧ k e ≤ hi) → q ≤ C →
      (∀ e f : Reaction N, dot r f.val.1 < dot r e.val.1 →
        realMonomial x e.val.1 ≤ q * realMonomial x f.val.1) →
      0 ≤ dot r (realMassAction N k x) := by
  classical
  let a (e : Reaction N) := dot r (rxnVec e)
  by_cases hadv : ∃ e, a e < 0
  · obtain ⟨w, hw, hwmin⟩ := exists_single_strict_witness_of_lowerEndotactic hN hr hadv
    let bad := Finset.univ.filter (fun e => a e < 0)
    let good := Finset.univ.filter (fun e => ¬ a e < 0)
    have bad_neg {e} (he : e ∈ bad) : a e < 0 := (Finset.mem_filter.mp he).2
    have good_nn {e} (he : e ∈ good) : 0 ≤ a e := le_of_not_gt (Finset.mem_filter.mp he).2
    have hbad : bad.Nonempty := by
      obtain ⟨e, he⟩ := hadv
      exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩⟩
    let B := ∑ e ∈ bad, hi * (-a e)
    have hB : 0 < B := Finset.sum_pos (fun e he =>
      mul_pos (hlo.trans_le hlh) (neg_pos.mpr (bad_neg he))) hbad
    refine ⟨lo * a w / B, div_pos (mul_pos hlo hw) hB, ?_⟩
    intro x k q hk hq horder
    let m (e : Reaction N) := realMonomial x e.val.1
    let flux (e : Reaction N) := k e * m e * a e
    have hm e : 0 < m e := realMonomial_pos _ _
    have hwgood : w ∈ good := Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mpr hw.le⟩
    have hgood : lo * a w * m w ≤ ∑ e ∈ good, flux e := calc
      lo * a w * m w ≤ flux w := by
        dsimp only [flux]
        rw [mul_right_comm lo]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hk w).1 (hm w).le) hw.le
      _ ≤ _ := Finset.single_le_sum (fun e he =>
        mul_nonneg (mul_nonneg (hlo.le.trans (hk e).1) (hm e).le) (good_nn he)) hwgood
    have hbadflux : -(∑ e ∈ bad, flux e) ≤ B * (q * m w) := by
      rw [← Finset.sum_neg_distrib]
      unfold B
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro e he
      have hmon : m e ≤ q * m w := horder e w (hwmin e (bad_neg he))
      calc
        -flux e = (k e * (-a e)) * m e := by dsimp only [flux]; ring
        _ ≤ (hi * (-a e)) * (q * m w) :=
          mul_le_mul (mul_le_mul_of_nonneg_right (hk e).2 (neg_nonneg.mpr (bad_neg he).le))
            hmon (hm e).le (mul_nonneg (hlo.le.trans hlh) (neg_nonneg.mpr (bad_neg he).le))
    have hbudget := mul_le_mul_of_nonneg_right ((le_div_iff₀ hB).mp hq) (hm w).le
    rw [dot_field]
    change 0 ≤ ∑ e, flux e
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun e => a e < 0)]
    change 0 ≤ (∑ e ∈ bad, flux e) + ∑ e ∈ good, flux e
    linarith only [hbadflux, hbudget, hgood]
  · refine ⟨1, zero_lt_one, ?_⟩
    intro x k _ hk _ _
    rw [dot_field]
    exact Finset.sum_nonneg fun e _ => mul_nonneg
      (mul_nonneg (hlo.le.trans (hk e).1) (realMonomial_pos _ _).le)
      (le_of_not_gt fun he => hadv ⟨e, he⟩)

private theorem active_iff_subtype (s : Finset (Label d)) (j : ↥s) (h : ℝ) (x : Fin d → ℝ) :
    Active s j.val h x ↔ AffineActive (fun k : ↥s => k.val.slope)
      (fun k => k.val.offset h) x j :=
  ⟨fun ha k => ha.2 k.val k.property,
   fun ha => ⟨j.property, fun L hL => ha ⟨L, hL⟩⟩⟩

/-- The first time some coordinate reaches the lower face, all coordinates still
lie above or on that face throughout the preceding closed interval. -/
private theorem first_lower_touch {u : ℝ → Fin d → ℝ} {h T : ℝ} (hT : 0 ≤ T)
    (hc : ContinuousOn u (Icc 0 T)) (hstart : ∀ i, h < u 0 i)
    (hfinal : ∃ i, u T i ≤ h) :
    ∃ τ ∈ Ioc 0 T, (∀ t ∈ Icc 0 τ, ∀ i, h ≤ u t i) ∧ ∃ i, u τ i = h := by
  let A := Icc 0 T ∩ u ⁻¹' {z | ∃ i : Fin d, z i ≤ h}
  have hclosed : IsClosed A := by
    apply hc.preimage_isClosed_of_isClosed isClosed_Icc
    rw [show {z : Fin d → ℝ | ∃ i, z i ≤ h} = ⋃ i : Fin d, {z | z i ≤ h} by ext; simp]
    exact isClosed_iUnion_of_finite fun i => isClosed_le (continuous_apply i) continuous_const
  have hne : A.Nonempty := ⟨T, ⟨hT, le_rfl⟩, hfinal⟩
  let τ := sInf A
  obtain ⟨hτ, hleast⟩ := hclosed.isLeast_csInf hne (show BddBelow A from ⟨0, fun t ht => ht.1.1⟩)
  have htime : τ ∈ Icc 0 T := hτ.1
  obtain ⟨i, hi⟩ : ∃ i, u τ i ≤ h := hτ.2
  have hτpos : 0 < τ := lt_of_le_of_ne htime.1 (fun he => (he ▸ hstart i).not_ge hi)
  let B := Ici (fun _ : Fin d => h)
  have hgood : Ico 0 τ ⊆ Icc 0 T ∩ u ⁻¹' B := by
    intro t ht
    have htT : t ∈ Icc 0 T := ⟨ht.1, ht.2.le.trans htime.2⟩
    refine ⟨htT, fun j => ?_⟩
    by_contra! hbad
    exact ht.2.not_ge (hleast (show t ∈ A from ⟨htT, j, hbad.le⟩))
  have hsegment : Icc 0 τ ⊆ Icc 0 T ∩ u ⁻¹' B := by
    rw [← closure_Ico hτpos.ne]
    exact closure_minimal hgood (hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici)
  exact ⟨τ, ⟨hτpos, htime.2⟩, fun _ ht => (hsegment ht).2,
    i, le_antisymm hi ((hsegment (right_mem_Icc.mpr hτpos.le)).2 i)⟩

/-- A constant branch minimizing at time zero also minimizes at the endpoint,
provided the active branches have nonnegative drift along this segment. -/
private theorem constant_active_at_end {ι : Type*} [Fintype ι] [Nonempty ι]
    {N : RealReactionNetwork d} {κ : ℝ → Reaction N → ℝ} {u₀ : Fin d → ℝ}
    {u : ℝ → Fin d → ℝ} (hu : IsCaratheodorySolution N κ u₀ u)
    {r : ι → Fin d → ℝ} {c : ι → ℝ} {j₀ : ι} (hz : r j₀ = 0)
    (hstart : AffineActive r c (u 0) j₀) {τ : ℝ} (hτ : 0 ≤ τ)
    (hactive : ∀ᵐ t ∂volume, t ∈ Ioo 0 τ → ∀ j, AffineActive r c (u t) j →
      0 ≤ dot (r j) (realMassAction N (κ t) (u t))) : AffineActive r c (u τ) j₀ := by
  classical
  let F (t : ℝ) := Finset.univ.inf' Finset.univ_nonempty (fun j => dot (r j) (u t) + c j)
  have hF (t : ℝ) (j : ι) : F t ≤ dot (r j) (u t) + c j :=
    Finset.inf'_le _ (Finset.mem_univ j)
  have hmono : F 0 ≤ F τ := by
    apply caratheodory_affineMinimum_le_end hτ Finset.univ_nonempty (hu.2.2.1 τ hτ)
    · intro t ht i
      simpa only [hu.1] using hu.2.2.2 t ht.1 i
    · filter_upwards [hactive] with t ha ht j _ hj
      exact ha ht j (fun k => hj.trans_le (hF t k))
  have hinit : dot (r j₀) (u 0) + c j₀ ≤ F 0 := Finset.le_inf' _ _ (fun j _ => hstart j)
  intro k
  simpa only [hz, dot, Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add] using
    (hinit.trans (hmono.trans (hF τ k)))

/-- One choice of the lower face works for every normalized trajectory in the
rate box starting above δ and staying below one half. -/
private theorem normalized_persistence (N : RealReactionNetwork d) (hN : IsLowerEndotactic N)
    {lo hi δ : ℝ} (hlo : 0 < lo) (hlh : lo ≤ hi) (hδ : 0 < δ) :
    ∃ h : ℝ, 0 < h ∧ ∀ (κ : ℝ → Reaction N → ℝ) (u₀ : Fin d → ℝ) (u : ℝ → Fin d → ℝ),
      IsAdmissibleRateHistory N lo hi κ → IsCaratheodorySolution N κ u₀ u →
      (∀ i, δ ≤ u 0 i) → (∀ t, 0 ≤ t → ∀ i, u t i ≤ 1 / 2) →
      ∀ t, 0 ≤ t → ∀ i, h ≤ u t i := by
  classical
  let D := comparisonDirections N
  obtain ⟨E, hE, hmargin⟩ := GAC.Persistence.exists_sign_margin_function D
  obtain ⟨C⟩ := exists_full_certificate d 0 1 E (by norm_num) (fun r _ => (hE r).1)
  let ι := ↥C.labels
  let r := fun j : ι => j.val.slope
  let : Nonempty ι := C.nonempty.coe_sort
  obtain ⟨h₀, hh₀, hactivity⟩ := C.uniform_activity_bound
  obtain ⟨H, hH, hHone, hgap⟩ :=
    GAC.Persistence.exists_uniform_sign_gap (C.labels.image Label.slope) D
  have hratio (j : ι) := exists_drift_ratio hN (fun i => (C.slopes j.val j.property i).1) hlo hlh
  choose ratio hratio_pos hdrift using hratio
  obtain ⟨Cmin, hmin, _, hratios⟩ := GAC.Persistence.finite_positive_lower_bound
    Finset.univ ratio (fun j _ => hratio_pos j)
  let offset (h : ℝ) (j : ι) := j.val.offset h
  have happ {h : ℝ} (hh : 0 < h) (hh₀' : h < h₀) (p) (hp : Cube 0 1 p) (j : ι)
      (ha : AffineActive r (offset h) (powerPoint h p) j) :
      ∀ i, |p i - r j i| < E (r j) :=
    (pi_norm_lt_iff (hE (r j)).1).mp (hactivity h hh hh₀' p hp j.val j.property
      ((active_iff_subtype C.labels j h _).mpr ha))
  have hcontrol {h : ℝ} (hh : 0 < h) (hh₀' : h < h₀) (p) (hp : Cube 0 1 p) (j : ι)
      (ha : AffineActive r (offset h) (powerPoint h p) j) (v) (hv : v ∈ D)
      (hne : dot (r j) v ≠ 0) :
      (0 < dot p v ↔ 0 < dot (r j) v) ∧ H < |dot p v| := by
    have hm := hmargin (r j) p (happ hh hh₀' p hp j ha) v hv hne
    exact ⟨hm.1, (hgap (r j) (Finset.mem_image_of_mem _ j.property) v hv hne).trans_lt hm.2.2⟩
  have hinward {h : ℝ} (hh : 0 < h) (hsmall : h < min h₀ 1) (hq : h ^ H ≤ Cmin)
      (p) (hp : Cube 0 1 p) (j : ι) (ha : AffineActive r (offset h) (powerPoint h p) j)
      (k : Reaction N → ℝ) (hk : ∀ e, lo ≤ k e ∧ k e ≤ hi) :
      0 ≤ dot (r j) (realMassAction N k (powerPoint h p)) := by
    obtain ⟨hh₀', hh1⟩ := lt_min_iff.mp hsmall
    apply hdrift j _ k (h ^ H) hk (hq.trans (hratios j (Finset.mem_univ j)))
    intro e f hef
    have hrv : 0 < dot (r j) (e.val.1 - f.val.1) := by
      simpa [dot, mul_sub, Finset.sum_sub_distrib] using sub_pos.mpr hef
    obtain ⟨hsign, habs⟩ := hcontrol hh hh₀' p hp j ha _ (source_diff_mem e f) hrv.ne'
    rw [abs_of_pos (hsign.mpr hrv)] at habs
    change H < dot p (fun i => e.val.1 i - f.val.1 i) at habs
    exact realMonomial_le_of_exponent_gap hh hh1.le p f.val.1 e.val.1 habs.le
  have hpow : Tendsto (fun h : ℝ => h ^ H) (𝓝[>] 0) (𝓝 0) :=
    GAC.Persistence.tendsto_positive_rpow_nhdsGT_zero hH
  have hsmall : ∀ᶠ h : ℝ in 𝓝[>] 0, h < min h₀ 1 :=
    nhdsWithin_le_nhds (Iio_mem_nhds (lt_min hh₀ zero_lt_one))
  obtain ⟨h, hh, hsmall, hpowsmall⟩ := ((show ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h from
    self_mem_nhdsWithin).and (hsmall.and (hpow.eventually_lt_const (lt_min hmin hδ)))).exists
  obtain ⟨hh₀', hh1⟩ := lt_min_iff.mp hsmall
  obtain ⟨hq, hδq⟩ := lt_min_iff.mp hpowsmall
  let c := offset h
  refine ⟨h, hh, ?_⟩
  intro κ u₀ u hκ hu hinit hupper
  let p (t : ℝ) (i : Fin d) := Real.logb h (u t i)
  have hrec (t : ℝ) (ht : 0 ≤ t) : powerPoint h (p t) = u t :=
    funext fun i => Real.rpow_logb hh hh1.ne (hu.2.1 t ht i)
  have hpPos (t : ℝ) (ht : 0 ≤ t) (i : Fin d) : 0 < p t i :=
    Real.logb_pos_of_base_lt_one hh hh1 (hu.2.1 t ht i) ((hupper t ht i).trans_lt (by norm_num))
  have hpInit (i : Fin d) : p 0 i < H :=
    (Real.logb_lt_iff_lt_rpow_of_base_lt_one hh hh1 (hu.2.1 0 le_rfl i)).mpr
      (hδq.trans_le (hinit i))
  have hcube₀ : Cube 0 1 (p 0) := fun i => ⟨(hpPos 0 le_rfl i).le, (hpInit i).le.trans hHone⟩
  obtain ⟨j₀, ha₀⟩ := GAC.Persistence.exists_affineActive r c (u 0)
  have hz : r j₀ = 0 := by
    apply GAC.Persistence.affineActive_slope_eq_zero r c (u 0) (p 0) (H := H) _ _ ha₀
    · intro i
      simpa only [abs_of_pos (hpPos 0 le_rfl i)] using hpInit i
    · intro j hj i hne
      rw [← hrec 0 le_rfl] at hj
      have hc := hcontrol hh hh₀' (p 0) hcube₀ j hj _ (coordinate_mem N i) (by simpa using hne)
      simpa using hc.2.le
  have hstart (i : Fin d) : h < u 0 i := by
    have hlt := Real.rpow_lt_rpow_of_exponent_gt hh hh1 ((hpInit i).trans_le hHone)
    simpa only [Real.rpow_one, show h ^ p 0 i = u 0 i from congrFun (hrec 0 le_rfl) i] using hlt
  intro T hT i
  apply le_of_lt
  by_contra! hbad
  obtain ⟨τ, hτ, hseg, iStar, htouch⟩ :=
    first_lower_touch hT (hu.continuousOn hT) hstart ⟨i, hbad⟩
  have hcube (t : ℝ) (ht : t ∈ Icc 0 τ) : Cube 0 1 (p t) := by
    intro l
    refine ⟨(hpPos t ht.1 l).le,
      (Real.logb_le_iff_le_rpow_of_base_lt_one hh hh1 (hu.2.1 t ht.1 l)).mpr ?_⟩
    simpa using hseg t ht l
  have hend : AffineActive r c (u τ) j₀ := by
    apply constant_active_at_end hu hz ha₀ hτ.1.le
    filter_upwards [hκ.2.2.2] with t hkt ht j hj
    rw [← hrec t ht.1.le] at hj ⊢
    exact hinward hh hsmall hq.le (p t) (hcube t (Ioo_subset_Icc_self ht)) j hj _ (hkt ht.1.le)
  rw [← hrec τ hτ.1.le] at hend
  apply GAC.Persistence.constant_branch_not_active_on_boundary r c (powerPoint h) E
    (hE 0).2 hz (p := p τ) _ (happ hh hh₀' _ (hcube τ ⟨hτ.1.le, le_rfl⟩) j₀) hend
  exact ⟨iStar, by simp [p, htouch, Real.logb, (Real.log_neg hh hh1).ne]⟩

/-- A uniform lower face for the original, unscaled trajectories. -/
theorem uniform_persistence_of_lowerEndotactic_caratheodory_aux
    (N : RealReactionNetwork d) (hN : IsLowerEndotactic N) {kmin kmax M δ₀ : ℝ}
    (hkmin : 0 < kmin) (hk : kmin ≤ kmax) (hM : 0 < M) (hδ₀ : 0 < δ₀) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ (κ : ℝ → Reaction N → ℝ) (x₀ : Fin d → ℝ) (x : ℝ → Fin d → ℝ),
        IsAdmissibleRateHistory N kmin kmax κ →
        (∀ i, δ₀ ≤ x₀ i ∧ x₀ i ≤ M) → IsCaratheodorySolution N κ x₀ x →
        (∀ t : ℝ, 0 ≤ t → ∀ i : Fin d, x t i ≤ M) →
        ∀ t : ℝ, 0 ≤ t → ∀ i : Fin d, ε ≤ x t i := by
  classical
  by_cases hempty : N.reactions = ∅
  · have : IsEmpty (Reaction N) := ⟨fun e => by simpa [hempty] using e.property⟩
    refine ⟨δ₀, hδ₀, ?_⟩
    intro κ x₀ x _ hinit hx _ t ht i
    simpa [hx.2.2.2 t ht i, realMassAction] using (hinit i).1
  let S := 2 * M
  have hS : 0 < S := mul_pos (by norm_num) hM
  obtain ⟨lo, hi, hlo, hlh, hbox⟩ := scaled_rate_box N hS hkmin hk
  obtain ⟨h, hh, hbound⟩ := normalized_persistence N hN hlo hlh (div_pos hδ₀ hS)
  refine ⟨h * S, mul_pos hh hS, ?_⟩
  intro κ x₀ x hκ hinit hx hxM t ht i
  apply (le_div_iff₀ hS).mp
  apply hbound _ _ _ (hbox κ hκ) (scaled_solution hS hx) _ _ t ht i
  · intro l
    simpa only [hx.1] using div_le_div_of_nonneg_right (hinit l).1 hS.le
  · intro s hs l
    apply (div_le_iff₀ hS).mpr
    simpa [S] using hxM s hs l

end

end LowerEndotacticPersistence
